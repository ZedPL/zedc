//! Pure-Zed test port harness for `zed/tests/port_rust_suites/lsp_incremental_edits/**`:
//! 1. Hygiene & 0-drift `CanonFmt(DotAssign)` verification across all pure-Zed suite files.
//! 2. Native Cranelift JIT execution of all inline `test { ... }` blocks (`run_tests_file`).
//! 3. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `0` compiler symbols/DWARF/RPATH, `live_objects() == 0`, `unique_poison_trips() == 0`).
//! 4. Live Rust `LspWorkspaceSession` oracle agreement (cutoff tiers, hover, goto-def, tokens).
//! 5. Core-0 hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative
//!    controls for dirty-cone chain, semantic-token deltas, rename apply, `O(log n)` span lookup,
//!    and `O(1)` version-rank checks.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::lsp_session::{EditCutoffKind, LspSessionConfig, LspWorkspaceSession};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, SyntaxMode,
    build_aot, compile_source_with_mode, inspect_elf64, run_tests_file,
    verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_FILES: &[(&str, &str)] = &[
    ("t01_dirty_cone_invalidation.zed", "int:5"),
    ("t02_incremental_edits_and_cutoff.zed", "int:5"),
    ("t03_hover_and_goto_definition.zed", "int:5"),
    ("t04_rename_and_capture_safety.zed", "int:5"),
    ("t05_semantic_tokens_and_delta.zed", "int:5"),
    ("t06_lsp_pmu_scaling_kernels.zed", "int:5"),
];

fn suite_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/tests/port_rust_suites/lsp_incremental_edits")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_port_lsp_inc_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want, "{name} kernel mismatch");
    assert_eq!(
        report.jit_pre_pe_canonical, report.kernel_canonical,
        "{name} pre-PE JIT != kernel"
    );
    assert_eq!(
        report.jit_post_pe_canonical, report.kernel_canonical,
        "{name} post-PE JIT != kernel"
    );
    assert_eq!(
        report.aot_canonical, report.kernel_canonical,
        "{name} AOT != kernel"
    );

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "{name} compile errors");
    let res = unit.residual().ok_or("missing residual")?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx.heap.set_assert_unique_poison(true);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0, "{name} leaked heap objects");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "{name} tripped unique poison"
    );

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[port_lsp_inc_4way] {name}: 4-way={}, stripped_elf={} B (< 1 MB), live_objects=0",
        report.kernel_canonical,
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_lsp_inc_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

fn call_i64(jit: &JitModule, sym: SymId, ctx: &mut RtContext, arg: &OwnedWord) -> i64 {
    let mut ans = 0_i64;
    if let Ok(out) = jit.call_by_name_owned(sym, ctx, &[arg]) {
        ans = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = ctx.heap.release(out);
    }
    ans
}

fn run_jit_fresh_kernel(
    jit: &JitModule,
    fn_sym: SymId,
    label: &str,
    n_small: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let rep = check_scaling_fresh(
        label,
        n_small,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            ctx.heap.set_assert_unique_poison(true);
            (ctx, OwnedWord::int(n as i64))
        },
        |(mut ctx, arg)| {
            let v = call_i64(jit, fn_sym, &mut ctx, &arg);
            debug_assert_eq!(ctx.heap.live_objects(), 0);
            debug_assert_eq!(ctx.heap.unique_poison_trips(), 0);
            black_box(v);
        },
    )?;
    Ok(rep)
}

#[test]
fn port_suite_lsp_incremental_hygiene_and_canon_fmt() -> TestRes {
    let dir = suite_dir();
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    for &(file, _) in SUITE_FILES {
        let src = fs::read_to_string(dir.join(file))?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(!src.is_empty() && lines.len() <= 500, "{file}: LOC limit");
        for (idx, line) in lines.iter().enumerate() {
            let bad = line.chars().count() > 110
                || line.contains(".filter(")
                || line.contains(concat!("/", "home/"));
            assert!(!bad, "hygiene violation at {file}:{}", idx + 1);
        }
        assert!(src.contains("test {"), "{file}: missing inline test block");
        let fmt = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)
            .map_err(|e| format!("{file}: CanonFmt error: {e:?}"))?;
        assert_eq!(fmt.formatted, src, "CanonFmt drift in {file}");
    }
    Ok(())
}

#[test]
fn port_suite_lsp_incremental_pure_zed_test_blocks() -> TestRes {
    let dir = suite_dir();
    let cfg = RunConfig::default();
    let mut total_passed = 0usize;
    for &(file, _) in SUITE_FILES {
        let rep = run_tests_file(&dir.join(file), &cfg)?;
        assert_eq!(rep.failed, 0, "{file} had failing test cases: {rep:?}");
        assert!(rep.passed > 0, "{file} ran 0 test cases");
        total_passed += rep.passed;
        eprintln!("[port_lsp_inc_tests] {file}: passed={}", rep.passed);
    }
    assert!(
        total_passed >= 26,
        "expected >= 26 pure-Zed test cases, got {total_passed}"
    );
    Ok(())
}

#[test]
fn port_suite_lsp_incremental_4way_and_stripped_elf_parity() -> TestRes {
    let dir = suite_dir();
    for &(file, want) in SUITE_FILES {
        let src = fs::read_to_string(dir.join(file))?;
        let tag = file.trim_end_matches(".zed");
        audit_4way_and_stripped_elf(tag, &src, want)?;
    }
    Ok(())
}

#[test]
fn port_suite_lsp_incremental_rust_oracle_agreement() -> TestRes {
    let cfg = LspSessionConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..Default::default()
    };
    let mut sess = LspWorkspaceSession::new(cfg);

    let uri_a = "file:///oracle_a.zed";
    let uri_b = "file:///oracle_b.zed";
    let src_a1 = "inc(x: int) -> int = x + 1;\n";
    let src_a2 = "inc(x: int) -> int = x + 2;\n";
    let src_a3 = "inc(x: int, y: int) -> int = x + y;\n";
    let src_b = "use_inc(n: int) -> int = n + 1;\n";

    let r_open = sess.open_unit(uri_a, src_a1, &[])?;
    assert_eq!(r_open.cutoff, EditCutoffKind::InitialOpen);
    assert_eq!(r_open.lld_invocations, 0);
    let _ = sess.open_unit(uri_b, src_b, &[uri_a])?;

    let r_same = sess.apply_unit_edit(uri_a, src_a1)?;
    assert_eq!(r_same.cutoff, EditCutoffKind::SourceIdentical);
    assert_eq!(r_same.units_recompiled, 0);

    let r_body = sess.apply_unit_edit(uri_a, src_a2)?;
    assert_eq!(r_body.cutoff, EditCutoffKind::InterfaceEarlyCutoff);
    assert_eq!(r_body.units_recompiled, 1);
    assert!(r_body.downstream_recompiled.is_empty());

    let r_sig = sess.apply_unit_edit(uri_a, src_a3)?;
    assert_eq!(r_sig.cutoff, EditCutoffKind::DirtyConePropagated);
    assert_eq!(r_sig.units_recompiled, 2);
    assert_eq!(r_sig.downstream_recompiled, vec![uri_b.to_owned()]);
    assert_eq!(r_sig.lld_invocations, 0);

    assert!(sess.hover(uri_a, 0, 1).is_some(), "expected hover on `inc`");
    assert!(
        sess.goto_definition(uri_a, 0, 1).is_some(),
        "expected goto_definition on `inc`"
    );
    assert!(
        !sess.semantic_tokens(uri_a).is_empty(),
        "expected non-empty semantic tokens"
    );
    assert!(sess.close_unit(uri_b));
    assert!(sess.close_unit(uri_a));
    assert_eq!(sess.open_unit_count(), 0);
    Ok(())
}

#[test]
fn pmu_lsp_incremental_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let src = fs::read_to_string(suite_dir().join("t06_lsp_pmu_scaling_kernels.zed"))?;
    let unit = compile_source_with_mode(
        "t06_lsp_pmu_scaling_kernels",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    for (fn_name, label, n_small) in [
        ("bench_dirty_cone_chain_linear", "lsp_dirty_cone_chain", 256),
        (
            "bench_semantic_tokens_delta_linear",
            "lsp_sem_tokens_delta",
            256,
        ),
        (
            "bench_rename_sites_apply_linear",
            "lsp_rename_sites_apply",
            256,
        ),
    ] {
        let sym = unit.interner.get(fn_name).ok_or(fn_name)?;
        let rep = run_jit_fresh_kernel(&jit, sym, label, n_small)?;
        assert_scaling(
            &rep,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
            HARD_LIMIT_RATIO,
        );
    }

    let rt = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt.borrow_mut().heap.set_assert_unique_poison(true);
    let run_zero =
        |fn_name: &str, label: &str, n_small: usize| -> Result<ScalingReport, Box<dyn Error>> {
            let sym = unit.interner.get(fn_name).ok_or(fn_name)?;
            let rep = check_scaling(
                label,
                n_small,
                5,
                |n| OwnedWord::int(n as i64),
                |arg| {
                    let v = call_i64(&jit, sym, &mut rt.borrow_mut(), arg);
                    black_box(v);
                },
            )?;
            Ok(rep)
        };

    let rep_log = run_zero("bench_span_lookup_log_n", "lsp_span_lookup_log_n", 4_096)?;
    assert_scaling(&rep_log, BytesExpectation::ExpectZero, 2.0, 1.0);

    let rep_o1 = run_zero("bench_rank_check_o1", "lsp_rank_check_o1", 4_096)?;
    assert_scaling(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.0);
    assert_eq!(rt.borrow().heap.live_objects(), 0);
    assert_eq!(rt.borrow().heap.unique_poison_trips(), 0);

    verify_negative_controls(&rep_o1)?;
    Ok(())
}

fn verify_negative_controls(zero_rep: &ScalingReport) -> TestRes {
    let quad = check_scaling(
        "lsp_inc_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5),
        "quadratic trap must fail closed with WorkLimitExceeded > 10.5x (got {quad:?})"
    );

    let alloc_trap = check_scaling_allocating(
        "lsp_inc_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            keep(&v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_trap.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero trap must reject allocating closure"
    );

    assert!(
        matches!(
            zero_rep.assert_bytes(BytesExpectation::MustAllocate),
            Err(BenchError::UnexpectedZeroBytes { .. })
        ),
        "MustAllocate trap must reject zero-alloc closure"
    );
    Ok(())
}
