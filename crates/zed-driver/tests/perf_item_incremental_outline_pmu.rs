//! 4-way differential parity, `< 1 MB` stripped standalone ELF audit,
//! Core-0 hardware-PMU `1x -> 8x` scaling (`O(1)` unchanged-item invalidation
//! and `O(N)` outline scan with `0 B` extra allocs on unchanged cache hits),
//! and 3 fail-closed negative controls for `outline_scan` + `item_incremental`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, ItemIncrementalCache, ItemIncrementalError, LocalEditOutcome,
    LocalEditRejectReason, OracleConfig, RunConfig, SyntaxMode, build_aot, compile_source, run_jit,
    verify_differential_with_mode,
};
use zed_span::FileId;
use zed_syntax::outline_scan::{OutlineScan, RelSpan, scan_outline_into};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const BEFORE_EDIT_SRC: &str = r#"
top_helper(x: int) -> int = {
    t = x + 1;
    t
};

sib_scale(x: int) -> int = {
    a = x * 3;
    a + 7
};

sib_mix(a: int, b: int) -> int = {
    t = b * 2;
    a + t
};

main() -> int = {
    v0 = top_helper(10);
    v1 = sib_scale(v0);
    sib_mix(v0, v1)
};
"#;

const AFTER_EDIT_SRC: &str = r#"
// Inserted multi-line header comment shifting every downstream byte offset.
// Sibling items below must retain 100% identical content hashes and RelSpans.
top_helper(x: int) -> int = {
    t = x + 5;
    t * 2
};

sib_scale(x: int) -> int = {
    a = x * 3;
    a + 7
};

sib_mix(a: int, b: int) -> int = {
    t = b * 2;
    a + t
};

main() -> int = {
    v0 = top_helper(10);
    v1 = sib_scale(v0);
    sib_mix(v0, v1)
};
"#;

fn gen_module(n_items: usize, top_body_val: usize) -> String {
    let mut s = String::with_capacity(n_items * 64);
    let _ = writeln!(s, "f0(x: int) -> int = {{ x + {top_body_val} }};");
    for i in 1..n_items {
        let _ = writeln!(
            s,
            "f{i}(x: int) -> int = {{ a = x + {i}; b = a * 2; b - 1 }};"
        );
    }
    s
}

fn check_o1_report(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[perf_item_incremental_outline_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    rep.assert_bytes(bytes)?;
    Ok(())
}

fn check_linear_report(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[perf_item_incremental_outline_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio <= WORK_CAP,
        "{}: work {:.2}x > {WORK_CAP:.2}x",
        rep.name,
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn four_way_parity_before_and_after_top_edit_invariant_siblings() -> TestRes {
    let mut cache = ItemIncrementalCache::with_capacity(8);
    let s1 = cache
        .update_source(BEFORE_EDIT_SRC)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(s1.total_items, 4);
    let sib_before: Vec<_> = cache.entries()[1..].to_vec();

    let s2 = cache
        .update_source(AFTER_EDIT_SRC)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(s2.total_items, 4);
    assert_eq!(s2.unchanged_count, 3);
    assert_eq!(s2.body_dirty_count, 1);
    assert_eq!(s2.sig_dirty_count, 0);
    assert!(s2.serial_green_fast_path);

    for (before, after) in sib_before.iter().zip(cache.entries()[1..].iter()) {
        assert!(after.base_offset > before.base_offset);
        assert_eq!(after.name_rel, before.name_rel);
        assert_eq!(after.header_rel, before.header_rel);
        assert_eq!(after.body_rel, before.body_rel);
        assert_eq!(after.fingerprint, before.fingerprint);
        assert_eq!(after.revision, before.revision);
    }

    for (name, src) in [
        ("item_inc_before_edit", BEFORE_EDIT_SRC),
        ("item_inc_after_edit", AFTER_EDIT_SRC),
    ] {
        let rep = verify_differential_with_mode(
            name,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(
            rep.kernel_canonical, rep.jit_pre_pe_canonical,
            "[{name}] kernel != Pre-PE JIT"
        );
        assert_eq!(
            rep.kernel_canonical, rep.jit_post_pe_canonical,
            "[{name}] kernel != Post-PE JIT"
        );
        let unit = compile_source(name, src, CompileConfig::default())?;
        assert!(!unit.has_errors());
        let jit = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(jit.live_objects, 0, "[{name}] JIT leaked objects");

        let out_dir = std::env::temp_dir().join(format!("zed_inc_{name}_{}", std::process::id()));
        std::fs::create_dir_all(&out_dir)?;
        let exe = out_dir.join(name);
        let aot = build_aot(&unit, &BuildConfig::new(&exe))?;
        let elf = std::fs::read(&aot.binary.path)?;
        let audit = check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
        assert!(audit.total_bytes < 1_000_000);
        assert_eq!(audit.debug_bytes, 0);
        let out = Command::new(&aot.binary.path).output()?;
        assert!(out.status.success(), "[{name}] AOT binary failed");
        assert_eq!(
            String::from_utf8(out.stdout)?.trim(),
            rep.kernel_canonical,
            "[{name}] AOT != kernel"
        );
        let _ = std::fs::remove_dir_all(&out_dir);
    }
    Ok(())
}

#[test]
fn pmu_o1_invalidation_and_on_outline_scan_scaling() -> TestRes {
    let small_n = 128usize;
    let large_n = small_n * 8;
    let src_small = gen_module(small_n, 1);
    let src_large = gen_module(large_n, 1);
    let src_small_alt = gen_module(small_n, 999);
    let src_large_alt = gen_module(large_n, 999);

    let unchanged_f0 = "f0(x: int) -> int = { x + 1 };";
    let edited_f0_a = "f0(x: int) -> int = { x + 100000 };";
    let edited_f0_b = "f0(x: int) -> int = { x + 42 };";

    // 1. O(1) unchanged-item cache hit + O(1) span resolution with 0 B heap allocs.
    let rep_hit = check_scaling(
        "item_inc_o1_unchanged_cache_hit_128_to_1024",
        small_n,
        7,
        |n| {
            let src = if n == small_n { &src_small } else { &src_large };
            let mut cache = ItemIncrementalCache::with_capacity(n + 4);
            let _ = cache.update_source(src);
            (RefCell::new(cache), n - 1)
        },
        |(cache_cell, last_idx)| {
            let mut cache = cache_cell.borrow_mut();
            let mut acc = 0u64;
            for _ in 0..256 {
                let out = cache.apply_local_item_edit(0, black_box(unchanged_f0));
                if let LocalEditOutcome::Unchanged { epoch, .. } = out {
                    acc = acc.wrapping_add(epoch);
                }
                if let Some(sp) = cache.resolve_file_span(FileId(0), *last_idx, RelSpan::new(0, 4))
                {
                    acc = acc.wrapping_add(u64::from(sp.start.0));
                }
            }
            black_box(acc)
        },
    )?;
    check_o1_report(&rep_hit, BytesExpectation::ExpectZero)?;

    // 2. O(1) single-item body-only invalidation with 0 B heap allocs.
    let rep_body = check_scaling(
        "item_inc_o1_body_invalidation_128_to_1024",
        small_n,
        7,
        |n| {
            let src = if n == small_n { &src_small } else { &src_large };
            let mut cache = ItemIncrementalCache::with_capacity(n + 4);
            let _ = cache.update_source(src);
            (RefCell::new(cache), n - 1)
        },
        |(cache_cell, last_idx)| {
            let mut cache = cache_cell.borrow_mut();
            let mut acc = 0u64;
            for i in 0..128 {
                let edit = if (i & 1) == 0 {
                    edited_f0_a
                } else {
                    edited_f0_b
                };
                if let LocalEditOutcome::BodyOnlyDirty { epoch, .. } =
                    cache.apply_local_item_edit(0, black_box(edit))
                {
                    acc = acc.wrapping_add(epoch);
                }
                if let Some(sp) = cache.resolve_file_span(FileId(0), *last_idx, RelSpan::new(0, 4))
                {
                    acc = acc.wrapping_add(u64::from(sp.start.0));
                }
            }
            black_box(acc)
        },
    )?;
    check_o1_report(&rep_body, BytesExpectation::ExpectZero)?;

    // 3. O(N) outline scan speed (1x -> 8x, 0 B extra allocs on reused OutlineScan).
    let rep_scan = check_scaling(
        "outline_scan_linear_128_to_1024",
        small_n,
        7,
        |n| {
            let src = if n == small_n {
                src_small.as_str()
            } else {
                src_large.as_str()
            };
            (src, RefCell::new(OutlineScan::with_capacity(n + 8)))
        },
        |(src, buf_cell)| {
            let mut buf = buf_cell.borrow_mut();
            scan_outline_into(black_box(*src), &mut buf);
            black_box(buf.items.len())
        },
    )?;
    check_linear_report(&rep_scan, BytesExpectation::ExpectZero)?;

    // 4. O(N) full-file incremental update (N-1 unchanged cache hits, 0 B extra allocs).
    let rep_full = check_scaling(
        "item_inc_full_update_linear_128_to_1024",
        small_n,
        7,
        |n| {
            let (s0, s1) = if n == small_n {
                (src_small.as_str(), src_small_alt.as_str())
            } else {
                (src_large.as_str(), src_large_alt.as_str())
            };
            let mut cache = ItemIncrementalCache::with_capacity(n + 8);
            let _ = cache.update_source(s0);
            (RefCell::new((cache, false)), s0, s1)
        },
        |(state_cell, s0, s1)| {
            let mut state = state_cell.borrow_mut();
            let next = if state.1 { *s0 } else { *s1 };
            state.1 = !state.1;
            let sum = state.0.update_source(black_box(next));
            black_box(sum.map(|s| s.unchanged_count).unwrap_or(0))
        },
    )?;
    check_linear_report(&rep_full, BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn fail_closed_three_negative_controls() -> TestRes {
    let base = gen_module(16, 1);
    let mut cache = ItemIncrementalCache::with_capacity(20);
    let init = cache.update_source(&base).map_err(|e| format!("{e:?}"))?;
    assert_eq!(init.total_items, 16);

    // Negative Control 1: Unbalanced delimiter / unterminated string fails closed.
    let bad_full = cache.update_source("f0(x: int) -> int = { x + \"unterminated\n;");
    assert!(matches!(
        bad_full,
        Err(ItemIncrementalError::UnbalancedOutline { .. })
    ));
    assert_eq!(cache.epoch(), init.epoch);
    assert_eq!(
        cache.apply_local_item_edit(0, "f0(x: int) -> int = { (x + 1 };"),
        LocalEditOutcome::FallbackFullScanRequired(LocalEditRejectReason::UnbalancedOutline)
    );

    // Negative Control 2: Signature edit must NOT take serial-green body-only fast path.
    let sig_local = cache.apply_local_item_edit(0, "f0(x: int, y: int) -> int = { x + y };");
    assert!(matches!(
        sig_local,
        LocalEditOutcome::SignatureDirty { item_idx: 0, .. }
    ));
    let mut sig_src = base.clone();
    sig_src = sig_src.replacen("f1(x: int)", "f1(x: int, z: int)", 1);
    let sig_full = cache
        .update_source(&sig_src)
        .map_err(|e| format!("{e:?}"))?;
    assert!(!sig_full.serial_green_fast_path);
    assert!(sig_full.sig_dirty_count >= 1);

    // Negative Control 3: Item split/merge inside local edit fails closed to full scan.
    assert_eq!(
        cache.apply_local_item_edit(
            0,
            "f0(x: int) -> int = { x + 1 }; extra(y: int) -> int = { y };"
        ),
        LocalEditOutcome::FallbackFullScanRequired(LocalEditRejectReason::ItemCountChanged)
    );
    Ok(())
}
