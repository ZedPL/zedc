//! Pure-Zed `xtask` (`check-dag`, `check-mathjax`, `check-lean-gate`, `OVER_500`),
//! `zed-doc` docstring/link validation, and `json_depth`/`split_assert` lint test port harness
//! (`zed/tests/port_rust_suites/selfhost_xtask_lint_doc/**`):
//! - Hygiene (`<= 500` LOC, `<= 110` cols, zero `.filter(`, zero host paths, `CanonFmt(DotAssign)`
//!   0-drift), `compile_workspace_file` (0 warnings, `max_check_executions == 1`), and
//!   `run_tests_file_with_mode`.
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs), poisoned-heap uniqueness oracle
//!   (`unique_poison_trips() == 0`, `live_objects() == 0`), and fail-closed ELF security controls.
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls.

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
use zed_diag::Severity;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_source_with_mode, compile_workspace_file,
    discover_zed_files, inspect_elf64, run_tests_file_with_mode, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_rust_suites/selfhost_xtask_lint_doc";
const BENCH_FILE: &str = "selfhost_xtask_lint_doc_pmu_bench.zed";

const POSITIVE_PARITY_CASES: &[(&str, &str)] = &[
    ("xtask_check_dag_hygiene.zed", "int:4123"),
    ("xtask_check_mathjax.zed", "int:789"),
    ("xtask_check_lean_gate.zed", "int:1234"),
    ("zed_doc_validation.zed", "int:345"),
    ("lint_json_depth_split_assert.zed", "int:678"),
    ("selfhost_xtask_lint_doc_pmu_bench.zed", "int:387"),
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn suite_dir() -> PathBuf {
    repo_root().join(SUITE_REL)
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "zed_xtask_lint_doc_port_{tag}_{}_{seq}.elf",
        std::process::id()
    ))
}

fn verify_file_hygiene(root: &Path, path: &Path) -> TestRes {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let src = fs::read_to_string(path)?;
    assert!(!src.is_empty(), "empty file: {}", rel.display());
    let lines: Vec<&str> = src.lines().collect();
    assert!(lines.len() <= 500, "OVER_500: {}", rel.display());
    for (idx, line) in lines.iter().enumerate() {
        let loc = format!("{}:{}", rel.display(), idx + 1);
        assert!(line.chars().count() <= 110, "OVER_110: {loc}");
        assert!(!line.contains(".filter("), "STALE_FILTER: {loc}");
        assert!(!line.contains(concat!("/", "home/")), "HOST_PATH: {loc}");
    }
    let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{}: CanonFmt error: {e:?}", rel.display()))?;
    assert_eq!(fmt.formatted, src, "CanonFmt drift in {}", rel.display());
    Ok(())
}

fn audit_four_way_elf_and_poison(
    label: &str,
    src: &str,
    want: &str,
) -> Result<(CompiledUnit, Vec<u8>), Box<dyn Error>> {
    let rep = verify_differential_with_mode(label, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, want, "{label}: kernel");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{label}: pre-PE JIT");
    assert_eq!(rep.jit_post_pe_canonical, want, "{label}: post-PE JIT");
    assert_eq!(rep.aot_canonical, want, "{label}: AOT ELF");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(label, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{label}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let res = unit.residual().ok_or("missing residual unit")?;
    for (stage, module, rc_plan) in [
        ("pre_pe", &elab.module, &elab.rc_plan),
        ("post_pe", &res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(
            module,
            rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        let canon = format_word_canonical(&rt, out.as_ref(&rt.heap)?);
        rt.heap.release(out)?;
        assert_eq!(canon, want, "{label} ({stage}): canonical");
        assert_eq!(rt.heap.unique_poison_trips(), 0, "{label} ({stage})");
        assert_eq!(rt.heap.live_objects(), 0, "{label} ({stage})");
    }

    let elf_path = temp_elf_path(label);
    let mut bcfg = BuildConfig::new(&elf_path);
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "{label}: debug bytes");
    assert!(extract_elf_rpaths(&bytes)?.is_empty(), "{label}: ELF RPATH");
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[port-xtask-lint-doc-4way] {label}: 4-way={want}, elf={} B, poison=0, live=0",
        audit.total_bytes
    );
    Ok((unit, bytes))
}

fn verify_elf_security_negative_controls(stripped_bytes: &[u8]) {
    assert!(check_standalone_elf(stripped_bytes, COMPILER_SYMBOL_DENYLIST, Some(16)).is_err());
    assert!(
        check_standalone_elf(
            stripped_bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(stripped_bytes.len() as u64),
        )
        .is_err()
    );
    assert!(check_standalone_elf(b"not-an-elf", COMPILER_SYMBOL_DENYLIST, None).is_err());
}

fn compile_bench_jit() -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let src = fs::read_to_string(suite_dir().join(BENCH_FILE))?;
    let unit = compile_source_with_mode(
        "selfhost_xtask_lint_doc_pmu",
        &src,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(!unit.has_errors(), "bench compile errors");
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

fn call_i64_arg(jit: &JitModule, sym: SymId, rt: &mut RtContext, arg: &OwnedWord) -> i64 {
    let mut ans = 0_i64;
    if let Ok(out) = jit.call_by_name_owned(sym, rt, &[arg]) {
        ans = out
            .as_ref(&rt.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = rt.heap.release(out);
    }
    ans
}

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port-xtask-lint-doc-pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
        "bytes {bytes:?} failed for `{}`: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "bytes {br:.2}x > {max_bytes:.2}x");
    }
}

fn run_pmu_negative_controls(rep_zlin: &ScalingReport) -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let bad_alloc = check_scaling_allocating(
        "neg_ctrl_unexpected_alloc",
        128,
        5,
        |n| n,
        |&n| keep(&vec![1_u64; n]),
    )?;
    assert!(matches!(
        bad_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        rep_zlin.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    assert!(rep_zlin.work_ratio > 1.5, "linear work ratio <= 1.5x");
    Ok(())
}

#[test]
fn test_01_hygiene_canon_fmt_and_zedc_test() -> TestRes {
    let root = repo_root();
    let manifest = fs::read_to_string(suite_dir().join("zed.manifest"))?;
    assert!(manifest.contains("version = \"0.1.0\";"));

    let all_files = discover_zed_files(&suite_dir())?;
    assert_eq!(all_files.len(), POSITIVE_PARITY_CASES.len());
    let mut total_cases = 0usize;
    let pkg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    for path in &all_files {
        verify_file_hygiene(&root, path)?;
        let cw = compile_workspace_file(path, pkg)?;
        assert!(
            !cw.has_errors(),
            "{}: {}",
            path.display(),
            cw.render_diagnostics(DiagFormat::Plain)
        );
        let warns = cw
            .diagnostics
            .as_slice()
            .iter()
            .filter(|d| d.severity == Severity::Warning)
            .count();
        assert_eq!(warns, 0, "{}: unexpected warnings", path.display());
        assert_eq!(cw.require_compiled()?.metrics().max_check_executions, 1);
        let report = run_tests_file_with_mode(path, &RunConfig::default(), DotAssign)?;
        assert_eq!(report.failed, 0, "{}: {:?}", path.display(), report.cases);
        assert!(report.passed >= 1, "{}: no test cases", path.display());
        total_cases += report.passed;
    }
    assert!(total_cases >= 25, "expected >= 25 cases, got {total_cases}");
    eprintln!(
        "[port-xtask-lint-doc-hygiene] files={}, cases={total_cases}, drift=0",
        all_files.len()
    );
    Ok(())
}

#[test]
fn test_02_four_way_parity_under_1mb_elf_and_poisoned_heap_oracle() -> TestRes {
    let dir = suite_dir();
    for &(file, want) in POSITIVE_PARITY_CASES {
        let src = fs::read_to_string(dir.join(file))?;
        let (_unit, bytes) =
            audit_four_way_elf_and_poison(file.trim_end_matches(".zed"), &src, want)?;
        if file == "xtask_check_dag_hygiene.zed" {
            verify_elf_security_negative_controls(&bytes);
        }
    }
    Ok(())
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let (unit, jit) = compile_bench_jit()?;
    let sym = |name: &str| -> Result<SymId, Box<dyn Error>> {
        unit.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    };
    let s_o1 = sym("bench_o1_over500_hygiene")?;
    let s_dag = sym("bench_linear_dag_topo_zero_alloc")?;
    let s_json = sym("bench_linear_json_depth_zero_alloc")?;
    let s_mj = sym("bench_linear_mathjax_balance_alloc")?;
    let s_doc = sym("bench_linear_doc_link_scan_alloc")?;

    let rt_cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt_cell.borrow_mut().heap.set_assert_unique_poison(true);

    let rep_o1 = check_scaling(
        "port_xtask_lint_doc_o1_over500_hygiene",
        512,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| black_box(call_i64_arg(&jit, s_o1, &mut rt_cell.borrow_mut(), arg)),
    )?;
    assert_pmu(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.0);

    let rep_dag = check_scaling(
        "port_xtask_lint_doc_linear_dag_topo_zero_alloc",
        2_048,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| black_box(call_i64_arg(&jit, s_dag, &mut rt_cell.borrow_mut(), arg)),
    )?;
    assert_pmu(&rep_dag, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);

    let rep_json = check_scaling(
        "port_xtask_lint_doc_linear_json_depth_zero_alloc",
        2_048,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| black_box(call_i64_arg(&jit, s_json, &mut rt_cell.borrow_mut(), arg)),
    )?;
    assert_pmu(
        &rep_json,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    );
    assert_eq!(rt_cell.borrow().heap.live_objects(), 0);
    assert_eq!(rt_cell.borrow().heap.unique_poison_trips(), 0);

    for (name, s, expect) in [
        (
            "port_xtask_lint_doc_linear_mathjax_balance_zero_alloc",
            s_mj,
            BytesExpectation::ExpectZero,
        ),
        (
            "port_xtask_lint_doc_linear_doc_link_scan_zero_alloc",
            s_doc,
            BytesExpectation::ExpectZero,
        ),
    ] {
        let rep = check_scaling_fresh(
            name,
            256,
            5,
            |n| {
                let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
                rt.heap.set_assert_unique_poison(true);
                (rt, OwnedWord::int(n as i64))
            },
            |(mut rt, arg)| {
                let v = call_i64_arg(&jit, s, &mut rt, &arg);
                debug_assert_eq!(rt.heap.live_objects(), 0);
                debug_assert_eq!(rt.heap.unique_poison_trips(), 0);
                black_box(v)
            },
        )?;
        assert_pmu(&rep, expect, PREFERRED_RATIO, HARD_LIMIT_RATIO);
    }

    run_pmu_negative_controls(&rep_dag)
}
