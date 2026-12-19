//! Pure-Zed Test Port Harness (`zed/tests/port_rust_suites/ad_revolve_vjp_hvp/**`):
//! - Hygiene (`ZERO_BYTE=0`, `OVER_500=0`, `OVER_110=0`, `STALE_FILTER=0`, `CanonFmt` 0-drift).
//! - Zero-warning compile + `run_tests_file_with_mode` (`0` failures) + `expect-reject:` fixtures.
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `0` compiler symbols, `0` debug bytes, `0` RPATHs, `live_objects() == 0`, `unique_poison_trips() == 0`).
//! - Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) for compile + execution
//!   (`ExpectZero`, `MustAllocate`, and Revolve `O(log T)` memory) plus fail-closed negative controls.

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
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, build_aot, compile_source_with_mode,
    compile_workspace_file, discover_zed_files, inspect_elf64, run_tests_file_with_mode,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const MAX_HARD_WORK_RATIO: f64 = 10.5;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn suite_dir() -> PathBuf {
    repo_root().join("zed/tests/port_rust_suites/ad_revolve_vjp_hvp")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_port_ad_rev_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn extract_expect_reject(src: &str) -> Option<String> {
    src.lines()
        .take(12)
        .filter_map(|l| l.split("expect-reject:").nth(1))
        .filter_map(|rest| rest.split_whitespace().next())
        .find(|c| !c.is_empty())
        .map(str::to_owned)
}

fn compile_jit_source(label: &str, src: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let unit =
        compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{label}: compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((unit, jit))
}

fn audit_source_4way_and_stripped_elf(label: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(label, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "{label}: duplicate check");
    assert_eq!(rep.kernel_canonical, want, "{label}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{label}: Pre-PE mismatch");
    assert_eq!(rep.jit_post_pe_canonical, want, "{label}: Post-PE mismatch");
    assert_eq!(rep.aot_canonical, want, "{label}: AOT ELF mismatch");

    let (unit, jit) = compile_jit_source(label, src)?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0, "{label}: heap leak");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "{label}: unique poison trips"
    );

    let elf_path = temp_elf_path(label);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(
        (bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "{label}: stripped ELF {} B >= 1 MB",
        bytes.len()
    );
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "{label}: nonzero DWARF debug bytes");
    assert_eq!(
        extract_elf_rpaths(&bytes),
        Ok(Vec::new()),
        "{label}: unexpected ELF RPATH/RUNPATH"
    );
    assert!(inspect_elf64(&bytes)?.text_bytes > 0, "{label}: empty text");
    eprintln!(
        "[port_ad_revolve_4way] {label}: 4-way={want}, stripped_elf={} B (< 1 MB), live=0, poison=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_ad_revolve_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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

struct KernelSpec {
    fn_name: &'static str,
    bench_name: &'static str,
    small: usize,
    large: usize,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
}

fn run_jit_pmu_kernel(unit: &CompiledUnit, jit: &JitModule, spec: KernelSpec) -> TestRes {
    let sym = unit
        .interner
        .get(spec.fn_name)
        .ok_or_else(|| format!("missing {}", spec.fn_name))?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let run_once = |n: usize, ctx: &mut RtContext| {
        let res = jit.call_by_name_owned(sym, ctx, &[&OwnedWord::int(n as i64)]);
        assert!(res.is_ok(), "{} failed: {res:?}", spec.fn_name);
        if let Ok(out) = res {
            let bits = out.payload_bits();
            assert!(ctx.heap.release(out).is_ok());
            keep(&bits);
        }
    };
    let rep = match spec.bytes {
        BytesExpectation::ExpectZero => check_scaling(
            spec.bench_name,
            spec.small,
            spec.large,
            |n| n,
            |&n| run_once(n, &mut ctx),
        )?,
        BytesExpectation::MustAllocate => check_scaling_allocating(
            spec.bench_name,
            spec.small,
            spec.large,
            |n| n,
            |&n| run_once(n, &mut ctx),
        )?,
    };
    assert_eq!(ctx.heap.live_objects(), 0, "{}: heap leak", spec.fn_name);
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "{}: unique poison trips",
        spec.fn_name
    );
    assert_scaling(&rep, spec.bytes, spec.max_work, spec.max_bytes);
    Ok(())
}

fn audit_single_zed_hygiene(rel: &Path, text: &str) -> TestRes {
    assert!(!text.is_empty(), "ZERO_BYTE: {}", rel.display());
    let lines: Vec<&str> = text.lines().collect();
    assert!(lines.len() <= 500, "OVER_500: {}", rel.display());
    for (idx, line) in lines.iter().enumerate() {
        assert!(
            line.chars().count() <= 110,
            "OVER_110: {}:{}",
            rel.display(),
            idx + 1
        );
        assert!(
            !line.contains(".filter("),
            "STALE_FILTER: {}:{}",
            rel.display(),
            idx + 1
        );
        assert!(
            !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
            "legacy brand in {}:{}",
            rel.display(),
            idx + 1
        );
        assert!(
            !line.contains(concat!("/", "home", "/")),
            "home path in {}:{}",
            rel.display(),
            idx + 1
        );
    }
    let canon = format_source_canonical_with_mode(FileId(0), text, SyntaxMode::DotAssign)?;
    assert_eq!(canon.formatted, text, "FMT_DRIFT: {}", rel.display());
    Ok(())
}

#[test]
fn port_suite_hygiene_tests_and_reject_fixtures() -> TestRes {
    let root = repo_root();
    let files = discover_zed_files(&suite_dir())?;
    assert_eq!(files.len(), 16, "expected 16 .zed files");

    let (mut positive_count, mut reject_count, mut total_cases) = (0usize, 0usize, 0usize);
    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        audit_single_zed_hygiene(rel, &text)?;

        if path.components().any(|c| c.as_os_str() == "reject") {
            let want = extract_expect_reject(&text)
                .ok_or_else(|| format!("{}: missing expect-reject", rel.display()))?;
            let unit = compile_source_with_mode(
                &rel.display().to_string(),
                &text,
                CompileConfig::default(),
                SyntaxMode::DotAssign,
            )?;
            assert!(unit.has_errors(), "{}: expected `{want}`", rel.display());
            let diag = unit.render_diagnostics(DiagFormat::Plain);
            assert!(
                diag.contains(&want),
                "{}: want `{want}`, got:\n{diag}",
                rel.display()
            );
            reject_count += 1;
        } else {
            let cw = compile_workspace_file(
                path,
                PackageConfig {
                    syntax_mode: SyntaxMode::DotAssign,
                    ..PackageConfig::default()
                },
            )?;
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
            assert_eq!(warns, 0, "{}: warnings found", rel.display());
            assert_eq!(cw.require_compiled()?.metrics().max_check_executions, 1);
            let rep = run_tests_file_with_mode(path, &RunConfig::default(), SyntaxMode::DotAssign)?;
            assert_eq!(rep.failed, 0, "{}: {:?}", rel.display(), rep.cases);
            assert!(rep.passed >= 1, "{}: 0 passed", rel.display());
            total_cases += rep.passed;
            positive_count += 1;
        }
    }
    assert_eq!((positive_count, reject_count), (6, 10));
    assert!(total_cases >= 54, "expected >= 54 cases, got {total_cases}");
    eprintln!(
        "[port_ad_revolve_hygiene] {positive_count} positive ({total_cases} cases) + {reject_count} reject verified"
    );
    Ok(())
}

#[test]
fn port_suite_four_way_parity_and_stripped_elf() -> TestRes {
    let dir = suite_dir();
    let cases = [
        ("ad_jvp_vjp_grad_hvp", "ad_jvp_vjp_grad_hvp.zed", "int:6"),
        ("ad_unit_preserving", "ad_unit_preserving.zed", "int:6"),
        ("ad_kinks_policies", "ad_kinks_policies.zed", "int:6"),
        (
            "ad_revolve_checkpointing",
            "ad_revolve_checkpointing.zed",
            "int:6",
        ),
        (
            "ad_finite_diff_oracle",
            "ad_finite_diff_oracle.zed",
            "int:6",
        ),
        ("pmu_scaling_kernels", "pmu_scaling_kernels.zed", "int:1"),
    ];
    for (label, file, want) in cases {
        let src = fs::read_to_string(dir.join(file))?;
        audit_source_4way_and_stripped_elf(label, &src, want)?;
    }
    Ok(())
}

#[test]
fn pmu_scaling_compile_exec_and_revolve_log_mem() -> TestRes {
    let compile_rep = check_scaling_allocating(
        "port_ad_revolve_compile",
        8,
        64,
        |n| {
            let mut src = String::from("p0(x: f64) -> f64 = x * x * x + 2.0 * x - 1.0;\n");
            for i in 1..=n {
                src.push_str(&format!(
                    "f{i}(x: f64) -> f64 {{ g = grad(p0, x); h = hvp(p0, x, 1.0); g + h }}\n"
                ));
            }
            src
        },
        |src| {
            let unit = compile_source_with_mode(
                "pmu_compile_gen.zed",
                src,
                CompileConfig::default(),
                SyntaxMode::DotAssign,
            );
            assert!(unit.is_ok(), "compile failed: {unit:?}");
            if let Ok(u) = unit {
                assert!(!u.has_errors());
                keep(&u.metrics().max_check_executions);
            }
        },
    )?;
    assert_scaling(
        &compile_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        MAX_HARD_WORK_RATIO,
    );

    let src = fs::read_to_string(suite_dir().join("pmu_scaling_kernels.zed"))?;
    let (unit, jit) = compile_jit_source("pmu_scaling_kernels", &src)?;
    run_jit_pmu_kernel(
        &unit,
        &jit,
        KernelSpec {
            fn_name: "bench_zero_jvp_hvp_kink",
            bench_name: "port_exec_zero_jvp_hvp_kink",
            small: 256,
            large: 2048,
            bytes: BytesExpectation::ExpectZero,
            max_work: PREFERRED_RATIO,
            max_bytes: 1.0,
        },
    )?;
    run_jit_pmu_kernel(
        &unit,
        &jit,
        KernelSpec {
            fn_name: "bench_alloc_vjp_grad_array",
            bench_name: "port_exec_alloc_vjp_grad_array",
            small: 256,
            large: 2048,
            bytes: BytesExpectation::MustAllocate,
            max_work: PREFERRED_RATIO,
            max_bytes: MAX_HARD_WORK_RATIO,
        },
    )?;
    run_jit_pmu_kernel(
        &unit,
        &jit,
        KernelSpec {
            fn_name: "bench_revolve_grad_horizon",
            bench_name: "port_exec_revolve_log_mem",
            small: 64,
            large: 512,
            bytes: BytesExpectation::MustAllocate,
            max_work: MAX_HARD_WORK_RATIO,
            max_bytes: PREFERRED_RATIO,
        },
    )?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() {
    let quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control must fail closed with WorkLimitExceeded, got {quad:?}"
    );

    let zero_fail = check_scaling(
        "neg_ctrl_expect_zero_but_allocs",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v.len());
        },
    );
    let zero_res = zero_fail.and_then(|r| r.assert_bytes(BytesExpectation::ExpectZero));
    assert!(
        matches!(zero_res, Err(BenchError::UnexpectedAllocation { .. })),
        "allocating ExpectZero control must fail closed, got {zero_res:?}"
    );

    let alloc_fail = check_scaling_allocating(
        "neg_ctrl_must_alloc_but_zero",
        64,
        512,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                s = s.wrapping_add(black_box(i as u64));
            }
            keep(&s);
        },
    );
    let alloc_res = alloc_fail.and_then(|r| r.assert_bytes(BytesExpectation::MustAllocate));
    assert!(
        matches!(alloc_res, Err(BenchError::UnexpectedZeroBytes { .. })),
        "zero-alloc MustAllocate control must fail closed, got {alloc_res:?}"
    );
}
