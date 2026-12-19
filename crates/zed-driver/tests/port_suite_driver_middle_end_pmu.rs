//! Pure-Zed `zed-driver` middle-end, CompileDag, workspace linking, and diagnostics port harness
//! (`zed/tests/port_rust_suites/driver_middle_end/**`): hygiene & `CanonFmt`, 4-way `< 1 MB`
//! stripped ELF parity (`live=0`, `poison=0`), `zed/selfhost/driver/**` mirror parity, and
//! Core-0 Hardware-PMU `1x -> 8x` scaling with fail-closed negative controls.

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
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, PackageConfig, RunConfig, build_aot, compile_source_with_mode,
    compile_workspace_file, derive_workspace_runtime_policy, discover_zed_files, inspect_elf64,
    run_tests_file_with_mode, verify_unit_differential,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, StdPortHost};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_rust_suites/driver_middle_end";
const BENCH_FILE: &str = "t05_driver_middle_end_pmu_kernels.zed";
const POSITIVE_CASES: &[(&str, &str)] = &[
    ("ws_math_leaf.zed", "int:73"),
    ("ws_mid_bridge.zed", "int:79"),
    ("t01_workspace_import_linking.zed", "int:1122"),
    ("t02_compile_dag_cycle_rejection.zed", "int:1500"),
    ("t03_middle_end_pass_ordering.zed", "int:2045"),
    ("t04_pipeline_diagnostics_format.zed", "int:3456"),
    ("t05_driver_middle_end_pmu_kernels.zed", "int:1095"),
];
const REJECT_FILE_COUNT: usize = 7;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}
fn suite_dir() -> PathBuf {
    repo_root().join(SUITE_REL)
}
fn pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "zed_port_driver_me_{tag}_{}_{seq}.elf",
        std::process::id()
    ))
}

fn extract_expect_reject(src: &str) -> Option<String> {
    src.lines()
        .take(12)
        .filter_map(|l| l.split("expect-reject:").nth(1).map(str::trim))
        .find(|c| !c.is_empty())
        .map(str::to_owned)
}

fn verify_file_hygiene(root: &Path, path: &Path) -> Result<String, Box<dyn Error>> {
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
        assert!(
            !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
            "BRAND: {loc}"
        );
    }
    let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{}: CanonFmt error: {e:?}", rel.display()))?;
    assert_eq!(fmt.formatted, src, "CanonFmt drift in {}", rel.display());
    Ok(src)
}

fn audit_workspace_4way_and_elf(
    label: &str,
    path: &Path,
    want: &str,
) -> Result<Vec<u8>, Box<dyn Error>> {
    let cw = compile_workspace_file(path, pkg_cfg())?;
    assert!(
        !cw.has_errors(),
        "{label}:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let policy = derive_workspace_runtime_policy(&cw);
    let mut unit = cw.compiled.ok_or("missing compiled unit")?;
    let ocfg = OracleConfig {
        port_caps: policy.port_caps.clone(),
        ..OracleConfig::default()
    };
    let rep = verify_unit_differential(label, &mut unit, &ocfg)?;
    assert_eq!(rep.max_check_executions, 1, "{label}: duplicate check");
    assert_eq!(
        [
            rep.kernel_canonical.as_str(),
            rep.jit_pre_pe_canonical.as_str(),
            rep.jit_post_pe_canonical.as_str(),
            rep.aot_canonical.as_str(),
        ],
        [want; 4],
        "{label}: 4-way mismatch"
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let res = unit.residual().ok_or("missing residual unit")?;
    for (stage, module, rc_plan) in [
        ("pre_pe", &elab.module, &elab.rc_plan),
        ("post_pe", &res.residual_module, &res.residual_rc_plan),
    ] {
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(module, rc_plan, cfg)?;
        let host = Box::new(StdPortHost::new(policy.port_caps.clone()));
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT).with_ports(host);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        let canon = format_word_canonical(&rt, out.as_ref(&rt.heap)?);
        rt.heap.release(out)?;
        assert_eq!(canon, want, "{label} ({stage}): canonical");
        assert_eq!(rt.heap.unique_poison_trips(), 0, "{label} ({stage})");
        assert_eq!(rt.heap.live_objects(), 0, "{label} ({stage})");
    }

    let mut bcfg = BuildConfig::new(temp_elf_path(label));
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
        "[port-driver-me-4way] {label}: 4-way={want}, elf={} B, poison=0, live=0",
        audit.total_bytes
    );
    Ok(bytes)
}

fn verify_elf_security_negative_controls(stripped_bytes: &[u8]) {
    let deny = COMPILER_SYMBOL_DENYLIST;
    assert!(check_standalone_elf(stripped_bytes, deny, Some(16)).is_err());
    assert!(check_standalone_elf(stripped_bytes, deny, Some(stripped_bytes.len() as u64)).is_err());
    assert!(check_standalone_elf(b"not-an-elf", deny, None).is_err());
}

fn compile_bench_jit() -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let src = fs::read_to_string(suite_dir().join(BENCH_FILE))?;
    let unit = compile_source_with_mode(
        "port_driver_me_pmu",
        &src,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(!unit.has_errors(), "bench compile errors");
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
    Ok((unit, jit))
}

fn call_i64_arg(jit: &JitModule, sym: SymId, rt: &mut RtContext, arg: &OwnedWord) -> i64 {
    jit.call_by_name_owned(sym, rt, &[arg]).map_or(0, |out| {
        let ans = out
            .as_ref(&rt.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = rt.heap.release(out);
        ans
    })
}

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!("[port-driver-me-pmu] {rep:?}");
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes {bytes:?} failed: {rep:?}"
    );
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x",
        rep.work_ratio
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
fn test_01_hygiene_canon_fmt_workspace_compile_and_rejects() -> TestRes {
    let root = repo_root();
    let dir = suite_dir();
    let manifest = fs::read_to_string(dir.join("zed.manifest"))?;
    assert!(manifest.contains("version = \"0.1.0\";"));

    let all_files = discover_zed_files(&dir)?;
    assert_eq!(all_files.len(), POSITIVE_CASES.len() + REJECT_FILE_COUNT);
    let mut total_cases = 0usize;
    let mut reject_checked = 0usize;
    for path in &all_files {
        let src = verify_file_hygiene(&root, path)?;
        if path.components().any(|c| c.as_os_str() == "reject") {
            let expected = extract_expect_reject(&src)
                .ok_or_else(|| format!("{}: missing expect-reject header", path.display()))?;
            let cw = compile_workspace_file(path, pkg_cfg())?;
            assert!(cw.has_errors(), "{}: reject compiled!", path.display());
            let (plain, json) = (
                cw.render_diagnostics(DiagFormat::Plain),
                cw.render_diagnostics(DiagFormat::Json),
            );
            assert!(
                plain.contains(&expected) && json.contains(&expected),
                "{}: plain={plain}",
                path.display()
            );
            reject_checked += 1;
            continue;
        }
        let cw = compile_workspace_file(path, pkg_cfg())?;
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
    assert_eq!(reject_checked, REJECT_FILE_COUNT);
    assert!(total_cases >= 30, "expected >= 30 cases, got {total_cases}");
    eprintln!(
        "[port-driver-me-hygiene] files={}, positive={}, rejects={reject_checked}, cases={total_cases}",
        all_files.len(),
        POSITIVE_CASES.len()
    );
    Ok(())
}

#[test]
fn test_02_four_way_parity_under_1mb_elf_middle_end_levels_and_poison() -> TestRes {
    let dir = suite_dir();
    for &(file, want) in POSITIVE_CASES {
        let bytes =
            audit_workspace_4way_and_elf(file.trim_end_matches(".zed"), &dir.join(file), want)?;
        if file == "t01_workspace_import_linking.zed" {
            verify_elf_security_negative_controls(&bytes);
        }
    }
    let me_src = fs::read_to_string(dir.join("t03_middle_end_pass_ordering.zed"))?;
    for (lvl, want_applied) in [
        (MiddleEndLevel::Off, false),
        (MiddleEndLevel::Debug, true),
        (MiddleEndLevel::Release, true),
    ] {
        let unit =
            compile_source_with_mode("t03_me_level", &me_src, CompileConfig::at(lvl), DotAssign)?;
        assert!(!unit.has_errors());
        let me = unit
            .middle_end
            .as_ref()
            .ok_or("missing middle_end report")?;
        assert_eq!(me.applied, want_applied, "level {lvl:?}");
        if lvl == MiddleEndLevel::Off {
            assert_eq!(me.skipped, Some("disabled"));
        }
        let res = unit.residual().ok_or("missing residual")?;
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        let canon = format_word_canonical(&rt, out.as_ref(&rt.heap)?);
        rt.heap.release(out)?;
        assert_eq!(
            (
                canon.as_str(),
                rt.heap.live_objects(),
                rt.heap.unique_poison_trips()
            ),
            ("int:2045", 0, 0)
        );
    }
    Ok(())
}

#[test]
fn test_03_selfhost_driver_mirror_parity_against_rust_driver() -> TestRes {
    let root = repo_root();
    let parity_path = root.join("zed/selfhost/driver/driver_parity_driver.zed");
    audit_workspace_4way_and_elf("selfhost_driver_parity_driver", &parity_path, "int:31")?;

    let mut check_cfg = PackageConfig {
        middle_end: MiddleEndLevel::Off,
        ..pkg_cfg()
    };
    check_cfg.stage_limits.mem_limit_bytes = 512 * 1024 * 1024;
    for rel in [
        "zed/selfhost/driver/middle_end/guard.zed",
        "zed/selfhost/driver/workspace_diags.zed",
        "zed/selfhost/driver/diag_bridge.zed",
        "zed/selfhost/driver/pipeline.zed",
    ] {
        let cw = compile_workspace_file(&root.join(rel), check_cfg)?;
        assert!(
            !cw.has_errors(),
            "{rel}: {}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
        assert_eq!(cw.require_compiled()?.metrics().max_check_executions, 1);
    }

    let cyc = compile_workspace_file(&suite_dir().join("reject/mutual_cycle_a.zed"), check_cfg)?;
    assert!(cyc.has_errors());
    let (plain, ansi, json) = (
        cyc.render_diagnostics(DiagFormat::Plain),
        cyc.render_diagnostics(DiagFormat::Ansi),
        cyc.render_diagnostics(DiagFormat::Json),
    );
    assert!(
        plain.contains("E_RES_CYCLE") && plain.contains("mutual_cycle_a -> reject.mutual_cycle_b")
    );
    assert!(ansi.contains("\x1b[") && ansi.contains("E_RES_CYCLE"));
    assert!(json.starts_with('[') && json.contains("\"E_RES_CYCLE\""));
    Ok(())
}

#[test]
fn test_04_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let (unit, jit) = compile_bench_jit()?;
    let sym = |k: &str| unit.interner.get(k).ok_or_else(|| format!("missing `{k}`"));
    let (s_o1, s_dag, s_pass, s_diag, s_link) = (
        sym("bench_o1_strategy_schedule")?,
        sym("bench_linear_dag_kahn_zero_alloc")?,
        sym("bench_linear_pass_order_zero_alloc")?,
        sym("bench_linear_diag_escape_alloc")?,
        sym("bench_linear_unit_mangle_alloc")?,
    );

    let mut rt_cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt_cell.get_mut().heap.set_assert_unique_poison(true);
    let mut rep_dag = None;
    for (name, s, n0, cap) in [
        ("port_driver_me_o1_strategy_schedule", s_o1, 512, 1.5),
        (
            "port_driver_me_linear_dag_kahn_zero_alloc",
            s_dag,
            2_048,
            PREFERRED_RATIO,
        ),
        (
            "port_driver_me_linear_pass_order_zero_alloc",
            s_pass,
            2_048,
            PREFERRED_RATIO,
        ),
    ] {
        let rep = check_scaling(
            name,
            n0,
            5,
            |n| OwnedWord::int(n as i64),
            |arg| black_box(call_i64_arg(&jit, s, &mut rt_cell.borrow_mut(), arg)),
        )?;
        assert_pmu(&rep, BytesExpectation::ExpectZero, cap, 1.0);
        if name.contains("dag_kahn") {
            rep_dag = Some(rep);
        }
    }
    let rep_dag = rep_dag.ok_or("missing rep_dag")?;
    for (name, s) in [
        ("port_driver_me_linear_diag_escape_alloc", s_diag),
        ("port_driver_me_linear_unit_mangle_alloc", s_link),
    ] {
        let rep = check_scaling_fresh(
            name,
            512,
            5,
            |n| {
                let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
                rt.heap.set_assert_unique_poison(true);
                (rt, OwnedWord::int(n as i64))
            },
            |(mut rt, arg)| {
                let ans = call_i64_arg(&jit, s, &mut rt, &arg);
                assert_eq!(rt.heap.live_objects() + rt.heap.unique_poison_trips(), 0);
                (black_box(ans), rt)
            },
        )?;
        assert_pmu(
            &rep,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
            HARD_LIMIT_RATIO,
        );
    }
    assert_eq!(
        rt_cell.borrow().heap.live_objects() + rt_cell.borrow().heap.unique_poison_trips(),
        0
    );
    run_pmu_negative_controls(&rep_dag)
}
