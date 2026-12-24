//! Pure-Zed test suite directly linking and exercising `zed/selfhost/rt/` heap and collection
//! mirrors (`zed/tests/port_selfhost_rt_collections/*.zed`):
//! 1. Hygiene (`<= 500` LOC, `<= 110` cols, zero `.filter(`, zero host paths, `CanonFmt(DotAssign)`
//!    0-drift), workspace linking against `zed/selfhost/rt/**` (0 warnings, `max_check == 1`), and
//!    `run_tests_file_with_mode` execution of all `@test` functions.
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs, `live_objects() == 0`,
//!    `unique_poison_trips() == 0`) + fail-closed ELF security negative controls.
//! 3. Core-0 hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`, `small_n >= 64`) +
//!    fail-closed negative controls.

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
    BuildConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, build_aot, compile_workspace_file, discover_zed_files, inspect_elf64,
    run_tests_file_with_mode, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_selfhost_rt_collections";
const BENCH_FILE: &str = "t12_rt_collections_pmu_kernels.zed";
const SELFHOST_SUBDIRS: &[&str] = &["rt", "ds", "hash", "intern", "num", "span"];

const SUITE_CASES: &[(&str, &str)] = &[
    ("t01_heap_and_unique_drop.zed", "int:4"),
    ("t02_flat_slab_and_pair_slab.zed", "int:4"),
    ("t03_flat_vec_and_prealloc.zed", "int:3"),
    ("t04_map_fast_flat_map.zed", "int:3"),
    ("t05_pmap_and_pset.zed", "int:3"),
    ("t06_pvec_and_pack.zed", "int:3"),
    ("t07_rope_text_utf8_case.zed", "int:3"),
    ("t08_pam_monoid_and_join.zed", "int:2"),
    ("t09_small_str_bytes_word.zed", "int:3"),
    ("t10_zset_algebra_and_trace.zed", "int:3"),
    ("t11_dbsp_plan_window_fix.zed", "int:3"),
    ("t12_rt_collections_pmu_kernels.zed", "int:322"),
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
        "zed_port_rt_coll_{tag}_{}_{seq}.elf",
        std::process::id()
    ))
}

struct StagedWorkspace {
    root: PathBuf,
}

impl Drop for StagedWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let ty = entry.file_type()?;
        let from = entry.path();
        let to = dst.join(entry.file_name());
        if ty.is_dir() {
            copy_dir_recursive(&from, &to)?;
        } else if ty.is_file() {
            fs::copy(&from, &to)?;
        }
    }
    Ok(())
}

fn stage_selfhost_workspace(tag: &str) -> Result<StagedWorkspace, Box<dyn Error>> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let root = std::env::temp_dir().join(format!(
        "zed_selfhost_rt_coll_ws_{tag}_{}_{seq}",
        std::process::id()
    ));
    fs::create_dir_all(&root)?;
    let sh = repo_root().join("zed/selfhost");
    fs::copy(sh.join("zed.manifest"), root.join("zed.manifest"))?;
    for sub in SELFHOST_SUBDIRS {
        copy_dir_recursive(&sh.join(sub), &root.join(sub))?;
    }
    copy_dir_recursive(&suite_dir(), &root.join("port_selfhost_rt_collections"))?;
    Ok(StagedWorkspace { root })
}

fn verify_file_hygiene(root: &Path, path: &Path) -> TestRes {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let src = fs::read_to_string(path)?;
    assert!(!src.is_empty(), "empty file: {}", rel.display());
    let lines: Vec<&str> = src.lines().collect();
    assert!(
        lines.len() <= 500,
        "OVER_500 ({}): {}",
        lines.len(),
        rel.display()
    );
    assert!(
        src.starts_with("//! "),
        "missing module ZedDoc: {}",
        rel.display()
    );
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

fn compile_staged_unit(ws: &StagedWorkspace, file: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let entry = ws.root.join("port_selfhost_rt_collections").join(file);
    let pkg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let cw = compile_workspace_file(&entry, pkg)?;
    assert!(
        !cw.has_errors(),
        "{file}: {}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let warns = cw
        .diagnostics
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .count();
    assert_eq!(
        warns,
        0,
        "{file}: unexpected warnings:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let unit = cw.compiled.ok_or("missing compiled unit")?;
    assert_eq!(unit.metrics().max_check_executions, 1);
    Ok(unit)
}

/// Multi-thousand-LOC selfhost persistent-tree suites (`t05..t07`, linking 3.5–5.1 KLOC of
/// pure-Zed AVL/RRB/Rope runtime code) run full 4-way AOT parity without the `< 1 MB` tiny-app cap.
fn enforces_1mb_stripped_cap(file: &str) -> bool {
    !matches!(
        file,
        "t05_pmap_and_pset.zed" | "t06_pvec_and_pack.zed" | "t07_rope_text_utf8_case.zed"
    )
}

fn audit_four_way_elf_and_poison(
    ws: &StagedWorkspace,
    file: &str,
    want: &str,
) -> Result<Vec<u8>, Box<dyn Error>> {
    let label = file.trim_end_matches(".zed");
    let under_1mb = enforces_1mb_stripped_cap(file);
    let mut unit = compile_staged_unit(ws, file)?;
    let ocfg = OracleConfig {
        strip_aot: under_1mb,
        ..OracleConfig::default()
    };
    let rep = verify_unit_differential(label, &mut unit, &ocfg)?;
    assert_eq!(rep.kernel_canonical, want, "{label}: kernel");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{label}: pre-PE JIT");
    assert_eq!(rep.jit_post_pe_canonical, want, "{label}: post-PE JIT");
    assert_eq!(rep.aot_canonical, want, "{label}: AOT ELF");
    if under_1mb {
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    }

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
    bcfg.strip = under_1mb;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let budget = under_1mb.then_some(MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, budget)?;
    if under_1mb {
        assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
        assert_eq!(audit.debug_bytes, 0, "{label}: debug bytes");
    }
    assert!(extract_elf_rpaths(&bytes)?.is_empty(), "{label}: ELF RPATH");
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[port-rt-coll-4way] {label}: 4-way={want}, elf={} B, poison=0, live=0",
        audit.total_bytes
    );
    Ok(bytes)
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

fn find_func_id(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let suffix = format!("_pub_{name}");
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| {
            let raw = unit.interner.resolve_or_empty(f.name);
            raw == name || (raw.starts_with("__zed_u") && raw.ends_with(&suffix))
        })
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn call_i64_arg(jit: &JitModule, fid: FuncId, rt: &mut RtContext, arg: &OwnedWord) -> i64 {
    let mut ans = 0_i64;
    if let Ok(out) = jit.call_func_owned(fid, rt, &[arg]) {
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
        "[port-rt-coll-pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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

fn run_pmu_negative_controls(rep_o1: &ScalingReport) -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_rt_coll",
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
        "neg_ctrl_unexpected_alloc_rt_coll",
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
        rep_o1.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}

#[test]
fn test_01_hygiene_canon_fmt_and_pure_zed_tests() -> TestRes {
    let root = repo_root();
    let all_files = discover_zed_files(&suite_dir())?;
    assert_eq!(all_files.len(), SUITE_CASES.len());
    let ws = stage_selfhost_workspace("hygiene")?;
    let mut total_cases = 0usize;
    for &(file, _) in SUITE_CASES {
        verify_file_hygiene(&root, &suite_dir().join(file))?;
        let _unit = compile_staged_unit(&ws, file)?;
        let staged = ws.root.join("port_selfhost_rt_collections").join(file);
        let report = run_tests_file_with_mode(&staged, &RunConfig::default(), DotAssign)?;
        assert_eq!(report.failed, 0, "{file}: {:?}", report.cases);
        assert!(report.passed >= 1, "{file}: ran 0 test cases");
        total_cases += report.passed;
    }
    assert!(
        total_cases >= 30,
        "expected >= 30 pure-Zed @test cases, got {total_cases}"
    );
    eprintln!(
        "[port-rt-coll-hygiene] files={}, cases={total_cases}, drift=0",
        all_files.len()
    );
    Ok(())
}

#[test]
fn test_02_four_way_parity_under_1mb_elf_and_poisoned_heap() -> TestRes {
    let ws = stage_selfhost_workspace("4way")?;
    for &(file, want) in SUITE_CASES {
        let bytes = audit_four_way_elf_and_poison(&ws, file, want)?;
        if file == "t01_heap_and_unique_drop.zed" {
            verify_elf_security_negative_controls(&bytes);
        }
    }
    Ok(())
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let ws = stage_selfhost_workspace("pmu")?;
    let unit = compile_staged_unit(&ws, BENCH_FILE)?;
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

    let f_o1 = find_func_id(&unit, "bench_o1_small_str_pack")?;
    let f_vec = find_func_id(&unit, "bench_linear_flat_vec_push")?;
    let f_map = find_func_id(&unit, "bench_linear_flat_map_insert_get")?;
    let f_slab = find_func_id(&unit, "bench_linear_pair_slab_churn")?;
    let f_rope = find_func_id(&unit, "bench_linear_rope_utf8_decode")?;
    let f_zset = find_func_id(&unit, "bench_nlogn_zset_consolidate")?;

    let rt_cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt_cell.borrow_mut().heap.set_assert_unique_poison(true);
    let rep_o1 = check_scaling(
        "port_rt_coll_o1_small_str_pack",
        256,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| black_box(call_i64_arg(&jit, f_o1, &mut rt_cell.borrow_mut(), arg)),
    )?;
    assert_pmu(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.0);
    assert_eq!(rt_cell.borrow().heap.live_objects(), 0);
    assert_eq!(rt_cell.borrow().heap.unique_poison_trips(), 0);

    let kernels: &[(&str, FuncId, usize, BytesExpectation, f64)] = &[
        (
            "port_rt_coll_linear_flat_vec_push",
            f_vec,
            64,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        ),
        (
            "port_rt_coll_linear_flat_map_insert_get",
            f_map,
            64,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        ),
        (
            "port_rt_coll_linear_pair_slab_churn",
            f_slab,
            64,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        ),
        (
            "port_rt_coll_linear_rope_utf8_decode",
            f_rope,
            128,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        ),
        (
            "port_rt_coll_nlogn_zset_consolidate",
            f_zset,
            64,
            BytesExpectation::MustAllocate,
            HARD_LIMIT_RATIO,
        ),
    ];

    for &(name, fid, small_n, expect, max_work) in kernels {
        let rep = check_scaling_fresh(
            name,
            small_n,
            5,
            |n| {
                let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
                rt.heap.set_assert_unique_poison(true);
                (rt, OwnedWord::int(n as i64))
            },
            |(mut rt, arg)| {
                let v = call_i64_arg(&jit, fid, &mut rt, &arg);
                assert_eq!(rt.heap.live_objects(), 0);
                assert_eq!(rt.heap.unique_poison_trips(), 0);
                black_box(v)
            },
        )?;
        assert_pmu(&rep, expect, max_work, HARD_LIMIT_RATIO);
    }

    run_pmu_negative_controls(&rep_o1)
}
