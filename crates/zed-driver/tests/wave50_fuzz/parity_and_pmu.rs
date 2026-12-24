//! Wave 50 4-Way Differential Parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//! AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes, `0` RPATHs, `ZED_RT_ASSERT_UNIQUE=1`,
//! `live_objects() == 0`, `unique_poison_trips() == 0`) and Core-0 Hardware-PMU `1x -> 8x`
//! scaling (`small_n >= 64`) + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, PREFERRED_RATIO, ScalingReport, WorkExpectation, WorkMetric,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;

use crate::harness::{SelfhostJit, TestRes, link_selfhost_driver, temp_path};

const FOUR_WAY_DRIVERS: [(&str, &str); 3] = [
    (
        "w50_kernel_pseq_cpw_4way",
        r###"
import kernel.coll_part_win_prims.{dedup_ints, is_sorted_ints, kmp_index_of, window_count};
import kernel.pseq.{pseq_arena_new, pseq_concat, pseq_len, pseq_push, pseq_split, pseq_to_vec};

main() -> int {
  st = loop i {
    initial .a = pseq_arena_new(4);
    initial .r = -1;
    while i < 12;
    (a1, r1) = pseq_push(a, r, i * 3);
    a' = a1;
    r' = r1;
  };
  (a2, l, r) = pseq_split(st.a, st.r, 5);
  (a3, rot) = pseq_concat(a2, r, l);
  ok_seq = pseq_len(a3, rot) == 12 && pseq_to_vec(a3, rot).len == 12;
  ok_cpw = kmp_index_of([1, 2, 1, 2, 3], [1, 2, 3]) == 2
    && is_sorted_ints([1, 2, 2, 5])
    && dedup_ints([1, 1, 2, 2, 3]).len == 3
    && window_count(10, 4) == 7;
  if ok_seq && ok_cpw then 0 else 1
}
"###,
    ),
    (
        "w50_rt_maps_small_4way",
        r###"
import hash.fast_map.{fast_map_get, fast_map_insert, fast_map_len, fast_map_new, fast_map_remove};
import rt.map_fast.{flat_map_empty, flat_map_get, flat_map_insert, flat_map_remove};
import rt.word.{word_as_int, word_int};
import rt.word_small.{word_is_small_bytes, word_small_bytes, word_small_len};

main() -> int {
  fm0 = flat_map_insert(flat_map_insert(flat_map_empty(), word_int(1), word_int(11)), word_int(2), word_int(22));
  fm1 = flat_map_remove(fm0, word_int(1));
  ok_fm = fm1.len == 1 && match flat_map_get(fm1, word_int(2)) {
    #none -> false,
    w -> match word_as_int(w) { #none -> false, v -> v == 22 },
  };
  hm0 = fast_map_insert(fast_map_insert(fast_map_new(), "a", 10), "b", 20);
  hm1 = fast_map_insert(fast_map_remove(hm0, "a"), "c", 30);
  ok_hm = fast_map_len(hm1) == 2 && match fast_map_get(hm1, "c") { #notFound -> false, v -> v == 30 };
  ok_sw = match word_small_bytes([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]) {
    #none -> false,
    w -> word_is_small_bytes(w) && word_small_len(w) == 14,
  };
  ok_ov = match word_small_bytes([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]) {
    #none -> true,
    _ -> false,
  };
  if ok_fm && ok_hm && ok_sw && ok_ov then 0 else 1
}
"###,
    ),
    (
        "w50_rt_zset_4way",
        r###"
import rt.word.{Word, word_int};
import rt.zset.{zbatch_from_unsorted, zbatch_weight_of};
import rt.zset_ops.{
  zbatch_add,
  zbatch_distinct_batch,
  zbatch_negate,
  zbatch_positive_part,
  zbatch_scale,
  zbatch_sub,
};
import rt.zset_types.{ZEntry, zbatch_empty};

main() -> int {
  e1 = [
    ZEntry(key: word_int(1), val: word_int(10), weight: 3),
    ZEntry(key: word_int(2), val: word_int(20), weight: -2),
    ZEntry(key: word_int(1), val: word_int(10), weight: 2),
  ];
  e2 = [
    ZEntry(key: word_int(2), val: word_int(20), weight: 2),
    ZEntry(key: word_int(3), val: word_int(30), weight: 4),
  ];
  b1 = match zbatch_from_unsorted(e1) { #zsetErr(_) -> zbatch_empty(), z -> z };
  b2 = match zbatch_from_unsorted(e2) { #zsetErr(_) -> zbatch_empty(), z -> z };
  sum = match zbatch_add(b1, b2) { #zsetErr(_) -> zbatch_empty(), z -> z };
  diff = match zbatch_sub(sum, b2) { #zsetErr(_) -> zbatch_empty(), z -> z };
  neg = match zbatch_negate(b1) { #zsetErr(_) -> zbatch_empty(), z -> z };
  zero = match zbatch_add(b1, neg) { #zsetErr(_) -> zbatch_empty(), z -> z };
  sc = match zbatch_scale(sum, 2) { #zsetErr(_) -> zbatch_empty(), z -> z };
  pos = zbatch_positive_part(sc);
  dist = zbatch_distinct_batch(sum);
  ok = sum.entries.len == 2
    && diff.entries.len == b1.entries.len
    && zero.entries.len == 0
    && pos.entries.len == 2
    && dist.entries.len == 2
    && zbatch_weight_of(sum, word_int(1), word_int(10)) == 5
    && zbatch_weight_of(sum, word_int(2), word_int(20)) == 0;
  if ok then 0 else 4
}
"###,
    ),
];

pub fn verify_four_way_stripped_elf_parity() -> TestRes {
    for (tag, drv_src) in FOUR_WAY_DRIVERS {
        let linked = link_selfhost_driver(tag, drv_src)?;
        let report = verify_differential_with_mode(
            tag,
            &linked,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(report.max_check_executions, 1);
        assert_eq!(
            (
                report.kernel_canonical.as_str(),
                report.jit_pre_pe_canonical.as_str(),
                report.jit_post_pe_canonical.as_str(),
                report.aot_canonical.as_str(),
            ),
            ("int:0", "int:0", "int:0", "int:0"),
            "[{tag}] 4-way canonical parity mismatch"
        );

        let unit = compile_source_with_mode(
            tag,
            &linked,
            CompileConfig::at(MiddleEndLevel::Release),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "[{tag}] compile errors: {}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
        let elf_path = temp_path(tag, "elf");
        let built = build_aot(&unit, &BuildConfig::new(&elf_path))?;
        let bytes = fs::read(&built.binary.path)?;
        let audit = check_standalone_elf(
            &bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        assert_eq!(audit.debug_bytes, 0, "[{tag}] leaked debug bytes");
        assert_eq!(
            extract_elf_rpaths(&bytes),
            Ok(Vec::new()),
            "[{tag}] leaked RPATH"
        );
        assert!(inspect_elf64(&bytes)?.text_bytes > 0);

        let run = Command::new(&built.binary.path)
            .env("ZED_RT_ASSERT_UNIQUE", "1")
            .output()?;
        let _ = fs::remove_file(&built.binary.path);
        assert!(
            run.status.success() && String::from_utf8(run.stdout)?.trim() == "int:0",
            "[{tag}] stripped ELF execution failed"
        );
        eprintln!(
            "[wave50_4way] {tag}: 4-way=int:0, stripped_elf={} B (< 1 MB), debug=0, rpath=0",
            bytes.len()
        );
    }
    Ok(())
}

const PMU_BENCH_SRC: &str = r###"
import hash.fast_map.{fast_set_insert, fast_set_len, fast_set_new, fast_set_remove};
import kernel.coll_part_win_prims.{dedup_ints, kmp_index_of, window_count};
import kernel.pseq.{pseq_arena_new, pseq_build_from_vec, pseq_len, pseq_slice};
import rt.heap.{heap_new, heap_release_live, rt_heap_live_objects};
import rt.heap_raw.{RtHeap};
import rt.map_fast.{flat_map_empty, flat_map_insert, flat_map_remove};
import rt.pvec.{heap_alloc_pvec, heap_pvec_set};
import rt.pvec_push.{heap_pvec_push};
import rt.word.{Word, word_int};
import rt.word_small.{word_is_small_bytes, word_small_len};
import rt.zset_ops.{zbatch_add, zbatch_distinct_batch, zbatch_positive_part, zbatch_scale};
import rt.zset_types.{ZBatch, ZEntry, zbatch_empty};

local w50_rel_old(h: RtHeap, old: Word, next: Word) -> RtHeap =
  if old.tag == next.tag && old.payload == next.payload then h else heap_release_live(h, old);

w50_bench_pseq(n: int) -> int {
  xs = loop i {
    initial .acc: [int] = [];
    while i < n;
    acc' = acc.push(i);
  }.acc;
  (a1, r1) = pseq_build_from_vec(pseq_arena_new(4), xs);
  (a2, sl) = pseq_slice(a1, r1, 1, n - 1);
  pseq_len(a2, sl)
}

w50_bench_cpw(n: int) -> int {
  hay = loop i {
    initial .acc: [int] = [];
    while i < n;
    acc' = acc.push(i mod 4);
  }.acc;
  idx = kmp_index_of(hay, [1, 2, 3, 0]);
  ded = dedup_ints(hay);
  ded.len + idx
}

w50_bench_flat_map(n: int) -> int {
  st = loop i {
    initial .tbl = flat_map_empty();
    while i < n;
    t1 = flat_map_insert(tbl, word_int(i), word_int(i * 3));
    tbl' = if i mod 4 == 0 then flat_map_remove(t1, word_int(i)) else t1;
  };
  st.tbl.len
}

w50_bench_fast_set_tombstone(n: int) -> int {
  st = loop i {
    initial .s = fast_set_new();
    while i < n;
    s1 = fast_set_insert(s, i);
    s' = if i mod 2 == 0 then fast_set_remove(s1, i) else s1;
  };
  fast_set_len(st.s)
}

w50_bench_pvec(n: int) -> int {
  ws = loop i {
    initial .acc: [Word] = [];
    while i < n;
    acc' = acc.push(word_int(i));
  }.acc;
  match heap_alloc_pvec(heap_new(), ws) {
    #rtErr(_) -> -1,
    (h0, v0) -> match heap_pvec_push(h0, v0, word_int(n)) {
      #rtErr(_) -> -2,
      (h1, v1) -> {
        h2 = w50_rel_old(h1, v0, v1);
        match heap_pvec_set(h2, v1, n div 2, word_int(999)) {
          #rtErr(_) -> -3,
          (h3, v3) -> {
            hf = heap_release_live(w50_rel_old(h3, v1, v3), v3);
            if rt_heap_live_objects(hf) == 0 then n + 1 else -4
          },
        }
      },
    },
  }
}

w50_bench_zset(n: int) -> int {
  es = loop i {
    initial .acc: [ZEntry] = [];
    while i < n;
    acc' = acc.push(ZEntry(key: word_int(i), val: word_int(i mod 7), weight: 1));
  }.acc;
  b = ZBatch(entries: es);
  s1 = match zbatch_add(b, b) { #zsetErr(_) -> zbatch_empty(), z -> z };
  s2 = match zbatch_scale(s1, 3) { #zsetErr(_) -> zbatch_empty(), z -> z };
  p1 = zbatch_positive_part(s2);
  d1 = zbatch_distinct_batch(p1);
  d1.entries.len
}

w50_bench_small_word_o1(n: int) -> int {
  w = word_int(n);
  sl = word_small_len(w);
  wc = window_count(n, 4);
  if word_is_small_bytes(w) then -1 else (if sl >= 0 && wc > 0 then 1 else -2)
}

main() -> int = 0;
"###;

struct RtIntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl RtIntFixture {
    fn new(n: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        ctx.heap.set_assert_unique_poison(true);
        Self {
            ctx: RefCell::new(ctx),
            arg: OwnedWord::int(n as i64),
        }
    }
}

fn assert_pmu_scaling(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    work: WorkExpectation,
    hard_cap: f64,
) -> TestRes {
    eprintln!(
        "[wave50_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").is_ok_and(|v| v == "1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_bytes(bytes)?;
    rep.assert_work(work)?;
    assert!(
        rep.work_ratio < hard_cap,
        "{}: work {:.2}x >= {hard_cap:.2}x cap",
        rep.name,
        rep.work_ratio
    );
    if matches!(work, WorkExpectation::Linear { .. }) && rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[wave50_pmu] note: {} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.name, rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br < hard_cap,
            "{}: bytes {br:.2}x >= {hard_cap:.2}x cap",
            rep.name
        );
    }
    Ok(())
}

pub fn run_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let compiled = SelfhostJit::compile("wave50_pmu_bench", PMU_BENCH_SRC)?;

    // All heap-allocating benchmarks use small_n >= 64 to clear FlatSlab BUCKET_POOL_LIMIT=64.
    let linear_benches: [(&str, usize); 6] = [
        ("w50_bench_pseq", 1024),
        ("w50_bench_cpw", 256),
        ("w50_bench_flat_map", 128),
        ("w50_bench_fast_set_tombstone", 512),
        ("w50_bench_pvec", 256),
        ("w50_bench_zset", 512),
    ];
    for (fn_name, small_n) in linear_benches {
        let sym = compiled
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing `{fn_name}`"))?;
        let rep = check_scaling(fn_name, small_n, 3, RtIntFixture::new, |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let res = compiled.jit.call_by_name_owned(sym, &mut ctx, &[&fx.arg]);
            assert!(res.is_ok(), "JIT call `{fn_name}` failed: {res:?}");
            let Ok(out) = res else { unreachable!() };
            let v = out
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert!(v > 0, "[{fn_name}] unexpected non-positive result {v}");
            assert_eq!(ctx.heap.live_objects(), 0);
            assert_eq!(ctx.heap.unique_poison_trips(), 0);
            black_box(v)
        })?;
        assert_pmu_scaling(
            &rep,
            BytesExpectation::MustAllocate,
            WorkExpectation::Linear { min_ratio: 4.0 },
            10.5,
        )?;
    }

    // O(1) SmallBytes inline check (<= 1.5x work ratio).
    let o1_sym = compiled
        .interner
        .get("w50_bench_small_word_o1")
        .ok_or("missing `w50_bench_small_word_o1`")?;
    let o1_rep = check_scaling("w50_bench_small_word_o1", 64, 5, RtIntFixture::new, |fx| {
        let mut ctx = fx.ctx.borrow_mut();
        let res = compiled
            .jit
            .call_by_name_owned(o1_sym, &mut ctx, &[&fx.arg]);
        assert!(res.is_ok(), "JIT call failed: {res:?}");
        let Ok(out) = res else { unreachable!() };
        let v = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(-1);
        let _ = ctx.heap.release(out);
        assert_eq!(v, 1);
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
        black_box(v)
    })?;
    assert_pmu_scaling(
        &o1_rep,
        BytesExpectation::ExpectZero,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        1.5,
    )?;

    // Fail-closed negative control 1: O(n^2) quadratic loop must fail with WorkLimitExceeded.
    let quad = check_scaling(
        "wave50_neg_ctrl_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |data| {
            let mut acc = 0_u64;
            for &a in data {
                for &b in data {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "O(n^2) negative control must fail with WorkLimitExceeded, got: {quad:?}"
    );

    // Fail-closed negative control 2: ExpectZero on an allocating closure must fail closed.
    let alloc_rep = check_scaling(
        "wave50_neg_ctrl_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control must fail with UnexpectedAllocation"
    );

    Ok(())
}
