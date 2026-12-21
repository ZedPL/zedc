//! Pure-Zed Test Port Harness (`zed/tests/port_rust_suites/ml_tensor_quant/**`):
//! hygiene, `CanonFmt(DotAssign)`, 0-warning workspace tests, `expect-reject:`, compiler-pushdown
//! pass verification (`quant_gemm_fuse`, `online_reduce_fuse`, `vmap_batch_lift`,
//! `plan_scan_checkpoints`), 4-way `< 1 MB` stripped ELF parity, and Core-0 PMU `1x -> 8x` scaling.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::Severity;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_source_with_mode, compile_workspace_file,
    discover_zed_files, inspect_elf64, run_tests_file_with_mode, verify_differential_with_mode,
};
use zed_opt::online_reduce_fuse::{ReduceFuseConfig, plan_reduce_fusion};
use zed_opt::quant_gemm_fuse::{QuantFuseConfig, plan_quant_kernels};
use zed_opt::vmap_batch_lift::{BatchLiftConfig, plan_batch_lifts, plan_scan_checkpoints};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::ml_kernel::ReduceChainKind;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_rust_suites/ml_tensor_quant";
const MAX_HARD_WORK_RATIO: f64 = 10.5;
const POSITIVE_PARITY_CASES: &[(&str, &str)] = &[
    ("tensor_shape_stride_test.zed", "int:5"),
    ("quant_gemv_gemm_test.zed", "int:4"),
    ("online_softmax_fuse_test.zed", "int:4"),
    ("checkpointed_ad_kernels_test.zed", "int:5"),
    ("pmu_scaling_kernels.zed", "int:1"),
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn suite_dir() -> PathBuf {
    repo_root().join(SUITE_REL)
}

fn jit_cfg(unit: &CompiledUnit) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    }
}

fn extract_expect_reject(src: &str) -> Option<String> {
    src.lines()
        .take(12)
        .filter_map(|l| l.split("expect-reject:").nth(1))
        .filter_map(|rest| rest.split_whitespace().next())
        .find(|c| !c.is_empty())
        .map(str::to_owned)
}

fn verify_file_hygiene(root: &Path, path: &Path) -> TestRes {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let src = fs::read_to_string(path)?;
    assert!(!src.is_empty(), "ZERO_BYTE: {}", rel.display());
    let lines: Vec<&str> = src.lines().collect();
    assert!(lines.len() <= 500, "OVER_500: {}", rel.display());
    for (idx, line) in lines.iter().enumerate() {
        let loc = format!("{}:{}", rel.display(), idx + 1);
        assert!(line.chars().count() <= 110, "OVER_110: {loc}");
        assert!(!line.contains(".filter("), "STALE_FILTER: {loc}");
        assert!(
            !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
            "{loc}"
        );
        assert!(!line.contains(concat!("/", "home/")), "HOST_PATH: {loc}");
    }
    let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{}: CanonFmt: {e:?}", rel.display()))?;
    assert_eq!(fmt.formatted, src, "CanonFmt drift: {}", rel.display());
    Ok(())
}

fn audit_four_way_elf_and_poison(label: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential_with_mode(label, src, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("{label} (4-way): {e}"))?;
    assert_eq!(rep.max_check_executions, 1, "{label}: duplicate check");
    assert_eq!(
        (
            rep.kernel_canonical.as_str(),
            rep.jit_pre_pe_canonical.as_str(),
            rep.jit_post_pe_canonical.as_str(),
            rep.aot_canonical.as_str(),
        ),
        (want, want, want, want),
        "{label}: 4-way mismatch"
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(label, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{label}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let res = unit.residual().ok_or("missing residual")?;
    let jcfg = jit_cfg(&unit);
    for (stage, m, rc) in [
        ("pre_pe", &elab.module, &elab.rc_plan),
        ("post_pe", &res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(m, rc, jcfg).map_err(|e| format!("{label} ({stage}): {e}"))?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        let canon = format_word_canonical(&rt, out.as_ref(&rt.heap)?);
        rt.heap.release(out)?;
        assert_eq!(canon, want, "{label} ({stage})");
        assert_eq!(
            (rt.heap.unique_poison_trips(), rt.heap.live_objects()),
            (0, 0)
        );
    }

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf = std::env::temp_dir().join(format!("zed_ml_{label}_{}_{seq}.elf", std::process::id()));
    let mut bcfg = BuildConfig::new(elf);
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty() && inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[port-ml-4way] {label}: 4-way={want}, elf={} B, live=0, poison=0",
        audit.total_bytes
    );
    Ok(())
}

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port-ml-pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(rep.assert_bytes(bytes).is_ok(), "{}: {rep:?}", rep.name);
    assert!(
        rep.work_ratio <= max_work,
        "{}: {:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "{}: bytes {br:.2}x", rep.name);
    }
}

fn run_jit_pmu(
    unit: &CompiledUnit,
    jit: &JitModule,
    fn_name: &str,
    bench_name: &str,
    bounds: (usize, usize),
    bytes: BytesExpectation,
    limits: (f64, f64),
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing {fn_name}"))?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx.heap.set_assert_unique_poison(true);
    let run_once = |n: usize, ctx: &mut RtContext| {
        let res = jit.call_by_name_owned(sym, ctx, &[&OwnedWord::int(n as i64)]);
        assert!(res.is_ok(), "{fn_name}: {res:?}");
        if let Ok(out) = res {
            let bits = out.payload_bits();
            assert!(ctx.heap.release(out).is_ok());
            keep(&bits);
        }
    };
    let rep = match bytes {
        BytesExpectation::ExpectZero => check_scaling(
            bench_name,
            bounds.0,
            bounds.1,
            |n| n,
            |&n| run_once(n, &mut ctx),
        )?,
        BytesExpectation::MustAllocate => check_scaling_allocating(
            bench_name,
            bounds.0,
            bounds.1,
            |n| n,
            |&n| run_once(n, &mut ctx),
        )?,
    };
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    assert_pmu(&rep, bytes, limits.0, limits.1);
    Ok(rep)
}

#[test]
fn test_01_hygiene_canon_fmt_zedc_test_and_reject_fixtures() -> TestRes {
    let root = repo_root();
    let all_files = discover_zed_files(&suite_dir())?;
    assert_eq!(all_files.len(), 15, "expected 5 positive + 10 reject");

    let (mut pos, mut rej, mut cases) = (0usize, 0usize, 0usize);
    let pkg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    for path in &all_files {
        verify_file_hygiene(&root, path)?;
        let rel = path.strip_prefix(&root).unwrap_or(path);
        if path.components().any(|c| c.as_os_str() == "reject") {
            let src = fs::read_to_string(path)?;
            let want = extract_expect_reject(&src).ok_or("missing expect-reject")?;
            let unit = compile_source_with_mode(
                &rel.display().to_string(),
                &src,
                CompileConfig::default(),
                DotAssign,
            )?;
            assert!(unit.has_errors(), "{}: expected `{want}`", rel.display());
            let codes: Vec<&str> = unit
                .diagnostics
                .as_slice()
                .iter()
                .map(|d| d.code.as_str())
                .collect();
            assert!(
                codes.contains(&want.as_str()),
                "{}: want `{want}`, got {codes:?}",
                rel.display()
            );
            rej += 1;
        } else {
            let cw = compile_workspace_file(path, pkg)?;
            assert!(
                !cw.has_errors(),
                "{}:\n{}",
                rel.display(),
                cw.render_diagnostics(DiagFormat::Plain)
            );
            let warns = cw
                .diagnostics
                .as_slice()
                .iter()
                .filter(|d| d.severity == Severity::Warning)
                .count();
            assert_eq!(warns, 0, "{}: warnings", rel.display());
            assert_eq!(cw.require_compiled()?.metrics().max_check_executions, 1);
            let rep = run_tests_file_with_mode(path, &RunConfig::default(), DotAssign)?;
            assert_eq!(rep.failed, 0, "{}: {:?}", rel.display(), rep.cases);
            assert!(rep.passed >= 1);
            cases += rep.passed;
            pos += 1;
        }
    }
    assert_eq!((pos, rej), (POSITIVE_PARITY_CASES.len(), 10));
    assert!(cases >= 19, "expected >= 19 cases, got {cases}");
    eprintln!("[port-ml-hygiene] pos={pos}, rej={rej}, cases={cases}, drift=0");
    Ok(())
}

#[test]
fn test_02_compiler_pushdown_passes_and_four_way_elf_parity() -> TestRes {
    let dir = suite_dir();
    let q_src = fs::read_to_string(dir.join("quant_gemv_gemm_test.zed"))?;
    let q_u = compile_source_with_mode("quant_pass", &q_src, CompileConfig::default(), DotAssign)?;
    let q_rep = plan_quant_kernels(
        &q_u.elaborated().ok_or("quant elab")?.module,
        &QuantFuseConfig::default(),
    )?;
    assert!(q_rep.kernels.len() >= 8, "got {}", q_rep.kernels.len());

    let s_src = fs::read_to_string(dir.join("online_softmax_fuse_test.zed"))?;
    let s_u = compile_source_with_mode("soft_pass", &s_src, CompileConfig::default(), DotAssign)?;
    let s_m = &s_u.elaborated().ok_or("soft elab")?.module;
    let s_rep = plan_reduce_fusion(s_m, Some(&s_u.interner), &ReduceFuseConfig::default())?;
    assert!(
        s_rep
            .plans
            .iter()
            .any(|p| p.kind == ReduceChainKind::SoftmaxWeighted && p.buffer_eliminated)
    );
    assert!(
        s_rep
            .plans
            .iter()
            .any(|p| p.kind == ReduceChainKind::EpilogueNorm)
    );

    let t_src = fs::read_to_string(dir.join("tensor_shape_stride_test.zed"))?;
    let t_u = compile_source_with_mode("ten_pass", &t_src, CompileConfig::default(), DotAssign)?;
    let t_m = &t_u.elaborated().ok_or("ten elab")?.module;
    let t_rep = plan_batch_lifts(t_m, &BatchLiftConfig::default())?;
    assert!(!t_rep.plans.is_empty(), "expected >= 1 vmap batch lift");

    let a_src = fs::read_to_string(dir.join("checkpointed_ad_kernels_test.zed"))?;
    let a_u = compile_source_with_mode("ad_pass", &a_src, CompileConfig::default(), DotAssign)?;
    let a_m = &a_u.elaborated().ok_or("ad elab")?.module;
    let a_rep = plan_scan_checkpoints(a_m, &BatchLiftConfig::default(), &[])?;
    assert!(
        !a_rep.plans.is_empty(),
        "expected >= 1 scan checkpoint plan"
    );

    for &(file, want) in POSITIVE_PARITY_CASES {
        let src = fs::read_to_string(dir.join(file))?;
        audit_four_way_elf_and_poison(file.trim_end_matches(".zed"), &src, want)?;
    }
    Ok(())
}

#[test]
fn test_03_pmu_1x_to_8x_scaling() -> TestRes {
    let compile_rep = check_scaling_allocating(
        "port_ml_compile_scaling",
        32,
        3,
        |n| {
            let mut out = String::with_capacity(n * 36 + 96);
            out.push_str("ml_chain(x: f64, s: f64) -> f64 {\n  v0 = x;\n");
            for i in 1..=n {
                out.push_str(&format!("  v{i} = v{} * s + {i}.0;\n", i - 1));
            }
            out.push_str(&format!("  v{n}\n}}\nmain() -> int = 1;\n"));
            out
        },
        |src| {
            let u =
                compile_source_with_mode("pmu_ml_c.zed", src, CompileConfig::default(), DotAssign);
            assert!(u.is_ok());
            if let Ok(unit) = u {
                assert!(!unit.has_errors());
                keep(&unit.metrics().max_check_executions);
            }
        },
    )?;
    assert_pmu(
        &compile_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        MAX_HARD_WORK_RATIO,
    );

    let src = fs::read_to_string(suite_dir().join("pmu_scaling_kernels.zed"))?;
    let unit = compile_source_with_mode("ml_pmu", &src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jit_cfg(&unit))?;

    run_jit_pmu(
        &unit,
        &jit,
        "bench_o1_tensor_stride_index",
        "port_ml_o1_tensor_stride",
        (512, 3),
        BytesExpectation::ExpectZero,
        (1.5, 1.0),
    )?;
    for (f, b) in [
        ("bench_zero_quant_i4_dot", "port_ml_zero_quant_i4_dot"),
        (
            "bench_zero_online_softmax_scan",
            "port_ml_zero_online_softmax",
        ),
        ("bench_zero_jvp_ad_step", "port_ml_zero_jvp_ad_step"),
    ] {
        let rep = run_jit_pmu(
            &unit,
            &jit,
            f,
            b,
            (1_024, 3),
            BytesExpectation::ExpectZero,
            (PREFERRED_RATIO, 1.0),
        )?;
        assert!(rep.work_ratio > 1.5, "{b}: {:.2}x <= 1.5x", rep.work_ratio);
        assert!(matches!(
            rep.assert_bytes(BytesExpectation::MustAllocate),
            Err(BenchError::UnexpectedZeroBytes { .. })
        ));
    }
    for (f, b) in [
        ("bench_alloc_quant_gemv_out", "port_ml_alloc_quant_gemv"),
        ("bench_alloc_online_norm_buf", "port_ml_alloc_online_norm"),
    ] {
        run_jit_pmu(
            &unit,
            &jit,
            f,
            b,
            (300, 3),
            BytesExpectation::MustAllocate,
            (PREFERRED_RATIO, PREFERRED_RATIO),
        )?;
    }
    run_jit_pmu(
        &unit,
        &jit,
        "bench_revolve_ssm_grad",
        "port_ml_revolve_ssm_grad",
        (64, 3),
        BytesExpectation::MustAllocate,
        (MAX_HARD_WORK_RATIO, PREFERRED_RATIO),
    )?;
    Ok(())
}

#[test]
fn test_04_pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "port_ml_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let bad_alloc = check_scaling_allocating(
        "port_ml_neg_ctrl_alloc",
        128,
        3,
        |n| n,
        |&n| keep(&vec![1_u64; n]),
    )?;
    assert!(matches!(
        bad_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let bad_zero = check_scaling_allocating(
        "port_ml_neg_ctrl_zero",
        128,
        3,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n {
                s = s.wrapping_add(black_box(i as u64));
            }
            keep(&s);
        },
    );
    assert!(matches!(
        bad_zero,
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
