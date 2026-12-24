//! Pure-Zed test port harness for `zed/tests/port_rust_suites/recursion_closures_sroa/**`:
//! 1. Native Cranelift JIT execution of all inline `test { ... }` blocks (`run_tests_file`).
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `0` compiler symbols, `0` DWARF debug bytes, `0` RPATH, `live_objects() == 0`,
//!    `unique_poison_trips() == 0`) plus `contify_sccs_fused >= 1` verification.
//! 3. Core-0 hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) for `ExpectZero`
//!    defunctionalized + SROA'd + mutual-TCO + `inst*.method()` hot loops, `MustAllocate` COW
//!    & indexed `*.` kernels, `O(1)` direct dispatch, and fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64, run_tests_file,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const SUITE_FILES: &[(&str, &str, bool)] = &[
    ("t01_mutual_tail_recursion_scc.zed", "int:40", true),
    ("t02_closure_defunctionalization.zed", "int:235", false),
    ("t03_nested_record_theta_sroa.zed", "int:179", false),
    ("t04_loop_gen_dot_assign_stardot.zed", "int:571", false),
    (
        "t05_recursion_closures_sroa_scaling_kernels.zed",
        "int:89",
        true,
    ),
];

struct RtFixture {
    n: i64,
    ctx: RefCell<RtContext>,
}

impl RtFixture {
    fn new(n: usize) -> Self {
        Self {
            n: n as i64,
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        }
    }
}

fn suite_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/tests/port_rust_suites/recursion_closures_sroa")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_port_rec_clos_sroa_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str, expect_scc: bool) -> TestRes {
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

    let cfg = CompileConfig {
        middle_end: MiddleEndLevel::Release,
        ..CompileConfig::default()
    };
    let unit = compile_source_with_mode(name, src, cfg, SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "{name} compile errors");
    if expect_scc {
        let me = unit
            .middle_end
            .as_ref()
            .ok_or("missing middle-end report")?;
        assert!(
            me.contify_sccs_fused >= 1,
            "{name} expected contify_sccs_fused >= 1, got {}",
            me.contify_sccs_fused
        );
    }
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
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0, "{name} leaked heap objects");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "{name} tripped unique poison"
    );

    let elf_path = temp_elf_path(name);
    let mut bcfg = BuildConfig::new(&elf_path);
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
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
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    eprintln!(
        "[port_rec_clos_sroa_4way] {name}: 4-way={}, stripped_elf={} B (< 1 MB), live_objects=0",
        report.kernel_canonical,
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_rec_clos_sroa_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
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

fn run_jit_kernel(
    jit: &JitModule,
    fn_sym: zed_intern::SymId,
    label: &str,
    n_small: usize,
    allocating: bool,
) -> Result<ScalingReport, Box<dyn Error>> {
    let body = |fx: &RtFixture| {
        let mut ctx = fx.ctx.borrow_mut();
        let arg = OwnedWord::int(fx.n);
        if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
            let bits = out
                .as_int()
                .map_or_else(|| out.as_f64().unwrap_or(0.0).to_bits(), |v| v as u64);
            let clean = ctx.heap.release(out).is_ok()
                && ctx.heap.live_objects() == 0
                && ctx.heap.unique_poison_trips() == 0;
            assert!(clean);
            keep(&bits);
        } else {
            assert!(ctx.heap.live_objects() == u64::MAX, "jit call failed");
        }
    };
    let rep = if allocating {
        check_scaling_allocating(label, n_small, 5, RtFixture::new, body)?
    } else {
        check_scaling(label, n_small, 5, RtFixture::new, body)?
    };
    Ok(rep)
}

#[test]
fn port_suite_recursion_closures_sroa_pure_zed_test_blocks() -> TestRes {
    let dir = suite_dir();
    let cfg = RunConfig::default();
    let mut total_passed = 0usize;
    for &(file, _, _) in SUITE_FILES {
        let path = dir.join(file);
        let rep = run_tests_file(&path, &cfg)?;
        assert_eq!(rep.failed, 0, "{file} had failing test cases: {rep:?}");
        assert!(rep.passed > 0, "{file} ran 0 test cases");
        total_passed += rep.passed;
        eprintln!("[port_rec_clos_sroa_tests] {file}: passed={}", rep.passed);
    }
    assert!(total_passed >= 50, "expected >= 50 pure-Zed test cases");
    Ok(())
}

#[test]
fn port_suite_recursion_closures_sroa_4way_and_stripped_elf_parity() -> TestRes {
    let dir = suite_dir();
    for &(file, want, expect_scc) in SUITE_FILES {
        let src = fs::read_to_string(dir.join(file))?;
        let tag = file.trim_end_matches(".zed");
        audit_4way_and_stripped_elf(tag, &src, want, expect_scc)?;
    }
    Ok(())
}

#[test]
fn port_suite_recursion_closures_sroa_hygiene_and_line_limits() -> TestRes {
    let dir = suite_dir();
    assert!(dir.join("zed.manifest").is_file(), "missing zed.manifest");
    for &(file, _, _) in SUITE_FILES {
        let src = fs::read_to_string(dir.join(file))?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{file} exceeds 500 LOC ({loc})");
        assert!(!src.contains(".filter("), "{file} uses .filter(");
        let forbidden_prefix = concat!("/", "home", "/");
        assert!(
            !src.contains(forbidden_prefix),
            "{file} contains forbidden host path"
        );
        assert!(src.contains("test {"), "{file} missing inline test block");
    }
    Ok(())
}

#[test]
fn pmu_recursion_closures_sroa_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let src =
        fs::read_to_string(suite_dir().join("t05_recursion_closures_sroa_scaling_kernels.zed"))?;
    let cfg = CompileConfig {
        middle_end: MiddleEndLevel::Release,
        ..CompileConfig::default()
    };
    let unit = compile_source_with_mode(
        "t05_recursion_closures_sroa_scaling_kernels",
        &src,
        cfg,
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let me = unit
        .middle_end
        .as_ref()
        .ok_or("missing middle-end report")?;
    assert!(
        me.contify_sccs_fused >= 1,
        "expected >= 1 fused SCC in t05 scaling kernels"
    );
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

    let zero_alloc_cases = [
        (
            "bench_mutual_tco_3way_zero_alloc",
            "mutual_tco_3way_zero_alloc_256_to_2048",
            256,
        ),
        (
            "bench_closure_defunc_affine_zero_alloc",
            "closure_defunc_affine_zero_alloc_256_to_2048",
            256,
        ),
        (
            "bench_nested_record_sroa_zero_alloc",
            "nested_record_sroa_zero_alloc_256_to_2048",
            256,
        ),
        (
            "bench_stardot_sroa_zero_alloc",
            "stardot_sroa_zero_alloc_256_to_2048",
            256,
        ),
    ];
    for (fn_name, label, n_small) in zero_alloc_cases {
        let sym = unit.interner.get(fn_name).ok_or(fn_name)?;
        let rep = run_jit_kernel(&jit, sym, label, n_small, false)?;
        assert_scaling(&rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP, 1.5);
    }

    let must_alloc_cases = [
        (
            "bench_escaping_record_cow_alloc",
            "escaping_record_cow_alloc_256_to_2048",
            256,
        ),
        (
            "bench_stardot_indexed_alloc",
            "stardot_indexed_alloc_256_to_2048",
            256,
        ),
    ];
    for (fn_name, label, n_small) in must_alloc_cases {
        let sym = unit.interner.get(fn_name).ok_or(fn_name)?;
        let rep = run_jit_kernel(&jit, sym, label, n_small, true)?;
        assert_scaling(&rep, BytesExpectation::MustAllocate, LINEAR_WORK_CAP, 10.5);
    }

    let sym_o1 = unit
        .interner
        .get("bench_o1_direct_dispatch")
        .ok_or("missing bench_o1_direct_dispatch")?;
    let rep_o1 = run_jit_kernel(&jit, sym_o1, "o1_direct_dispatch_64_to_512", 64, false)?;
    assert_scaling(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.5);

    verify_negative_controls()?;
    Ok(())
}

fn verify_negative_controls() -> TestRes {
    let quad = check_scaling(
        "rec_clos_sroa_neg_quadratic_trap",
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

    let alloc_violation = check_scaling_allocating(
        "rec_clos_sroa_neg_expect_zero_trap",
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
            alloc_violation.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero trap must fail closed on allocating closure"
    );

    let zero_violation = check_scaling(
        "rec_clos_sroa_neg_must_alloc_trap",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                s = s.wrapping_add(black_box(i as u64));
            }
            keep(&s);
        },
    )?;
    assert!(
        zero_violation
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "MustAllocate trap must fail closed on zero-allocation closure"
    );

    let neg_sub = check_scaling(
        "rec_clos_sroa_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "sublinear LCG trap must fail closed with SublinearLimitExceeded (got {neg_sub:?})"
    );
    Ok(())
}
