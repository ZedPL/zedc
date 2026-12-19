//! Idiomatic zero-magic, constant-map/BiMap, RC=1, and docstring audit for `zed/selfhost/stage/**`:
//! - Full-tree hygiene across all in-scope `zed/selfhost/stage/**` files (`OVER_500 = 0`,
//!   `OVER_110 = 0`, `0` `.filter(`, `0` `: int = <lit>`, `0` `RC=2` `.pop()` fallback traps,
//!   `0` `CanonFmt(DotAssign)` drift, `0` hardcoded user paths or legacy brand strings).
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, `0` compiler symbols, `0` RPATHs, `live_objects() == 0`,
//!   `unique_poison_trips() == 0`) on `audit_stage_parity_pmu.zed` and `prelude_zedi_cache_tests.zed`.
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, black_box, check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, SyntaxMode,
    build_aot, compile_workspace_file, discover_zed_files, inspect_elf64, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const EXCLUDED_FILES: [&str; 4] = [
    "grammar_mix_project_emit.zed",
    "mix_spec_call_fanout_gate.zed",
    "spec_dedup_emit.zed",
    "spec_dedup_fold_proj.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_idiom_stage_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn is_excluded(path: &Path) -> bool {
    path.file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|name| EXCLUDED_FILES.contains(&name))
}

fn has_widened_int_lit(line: &str) -> bool {
    let trimmed = line.trim();
    if trimmed.starts_with("//") {
        return false;
    }
    let Some(idx) = trimmed.find(": int = ") else {
        return false;
    };
    let rest = trimmed[idx + 8..].trim_start();
    let mut chars = rest.chars();
    match chars.next() {
        Some(c) if c.is_ascii_digit() => true,
        Some('-') => chars.next().is_some_and(|c| c.is_ascii_digit()),
        _ => false,
    }
}

fn audit_workspace_4way_and_elf(label: &str, rel_path: &str, want: &str) -> TestRes {
    let full = repo_root().join(rel_path);
    let ws = compile_workspace_file(&full, PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "{label}: compile errors: {:?}",
        ws.diagnostics
    );
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;

    let report = verify_unit_differential(label, &mut unit, &OracleConfig::default())?;
    assert_eq!(report.kernel_canonical, want, "{label}: kernel mismatch");
    assert_eq!(
        report.jit_pre_pe_canonical, want,
        "{label}: pre-PE JIT mismatch"
    );
    assert_eq!(
        report.jit_post_pe_canonical, want,
        "{label}: post-PE JIT mismatch"
    );
    assert_eq!(report.aot_canonical, want, "{label}: AOT mismatch");

    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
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
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "{label}: heap leak after main()"
    );
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "{label}: unique poison trips after main()"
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
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    eprintln!(
        "[idiom_stage_4way] {label}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0, poison=0",
        bytes.len()
    );
    Ok(())
}

fn compile_jit_file(rel_path: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let full = repo_root().join(rel_path);
    let ws = compile_workspace_file(&full, PackageConfig::default())?;
    assert!(!ws.has_errors(), "{rel_path}: {:?}", ws.diagnostics);
    let unit = ws.compiled.ok_or("missing compiled unit")?;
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

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[idiom_stage_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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

#[test]
fn idiom_selfhost_stage_hygiene_and_bimap_audit() -> TestRes {
    let root = repo_root();
    let files: Vec<PathBuf> = discover_zed_files(&root.join("zed/selfhost/stage"))?
        .into_iter()
        .filter(|p| !is_excluded(p))
        .collect();
    assert!(
        files.len() >= 215,
        "expected >= 215 in-scope .zed files in stage, found {}",
        files.len()
    );

    let mut over_500 = 0usize;
    let mut over_110 = 0usize;
    let mut stale_filter = 0usize;
    let mut widened_int = 0usize;
    let mut fmt_drift = 0usize;

    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        let lines: Vec<&str> = text.lines().collect();
        if lines.len() > 500 {
            over_500 += 1;
            eprintln!("OVER_500: {} ({} lines)", rel.display(), lines.len());
        }
        for (idx, line) in lines.iter().enumerate() {
            if line.chars().count() > 110 {
                over_110 += 1;
                eprintln!("OVER_110: {}:{}", rel.display(), idx + 1);
            }
            if line.contains(".filter(") {
                stale_filter += 1;
            }
            if has_widened_int_lit(line) {
                widened_int += 1;
            }
            assert!(
                !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
                "legacy brand token in {}:{}",
                rel.display(),
                idx + 1
            );
            assert!(
                !line.contains(concat!("/", "home", "/")),
                "hardcoded user path in {}:{}",
                rel.display(),
                idx + 1
            );
        }
        let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
        if canon.formatted != text {
            fmt_drift += 1;
            eprintln!("FMT_DRIFT: {}", rel.display());
        }
    }

    // Verify RC=2 `.pop()` fallback traps are eliminated in eval_ops.zed & eval_r1_call.zed.
    let eval_ops = fs::read_to_string(root.join("zed/selfhost/stage/eval_ops.zed"))?;
    assert!(!eval_ops.contains("else #empty -> (sf.env_stack"));
    assert!(!eval_ops.contains("else #empty -> (sf.frame_bytes"));
    let eval_r1_call = fs::read_to_string(root.join("zed/selfhost/stage/eval_r1_call.zed"))?;
    assert!(!eval_r1_call.contains("else #empty -> (rs,"));

    // Verify BiMaps and grouped constant maps are active across refactored modules.
    let ast_util = fs::read_to_string(root.join("zed/selfhost/stage/p2_core/ast_util.zed"))?;
    assert!(ast_util.contains("local AST_ESCAPE = { 110 <-> 10"));
    let bta_types = fs::read_to_string(root.join("zed/selfhost/stage/bta/types.zed"))?;
    assert!(bta_types.contains("local SHAPE_READ_TAG = { #shape <-> 1"));
    assert!(bta_types.contains("local HINT_FACET_TAG = { #cost <-> 0"));
    let dag = fs::read_to_string(root.join("zed/selfhost/stage/dag.zed"))?;
    assert!(dag.contains("local EDGE_KIND_TAG = { #hardDep <-> 0"));
    let planner = fs::read_to_string(root.join("zed/selfhost/stage/reactive/planner.zed"))?;
    assert!(planner.contains("local PLAN_COST = {"));
    let rhash = fs::read_to_string(root.join("zed/selfhost/stage/reactive/hash.zed"))?;
    assert!(rhash.contains("local ACTION_TAG = {"));

    assert_eq!(over_500, 0, "files exceeding 500 LOC");
    assert_eq!(over_110, 0, "lines exceeding 110 columns");
    assert_eq!(stale_filter, 0, "stale .filter( calls");
    assert_eq!(widened_int, 0, "widened : int = <lit> bindings");
    assert_eq!(fmt_drift, 0, "CanonFmt(DotAssign) format drift");
    eprintln!(
        "[idiom_stage_hygiene] {} files verified: OVER_500=0, OVER_110=0, FILTER=0, WIDENED=0, FMT_DRIFT=0",
        files.len()
    );
    Ok(())
}

#[test]
fn idiom_selfhost_stage_four_way_parity_and_elf() -> TestRes {
    audit_workspace_4way_and_elf(
        "idiom_stage_core_const",
        "zed/selfhost/stage/tests/audit_stage_parity_pmu.zed",
        "int:222222",
    )?;
    audit_workspace_4way_and_elf(
        "idiom_stage_prelude_zedi",
        "zed/selfhost/stage/prelude_zedi_cache_tests.zed",
        "int:920920",
    )?;
    Ok(())
}

#[test]
fn pmu_scaling_stage_core_const_zero_alloc() -> TestRes {
    let (unit, jit) = compile_jit_file("zed/selfhost/stage/tests/audit_stage_parity_pmu.zed")?;
    let bench_sym = unit
        .interner
        .get("bench_core_const_zero_alloc")
        .ok_or("missing bench_core_const_zero_alloc")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    let rep = check_scaling(
        "idiom_stage_core_const_zero_alloc",
        512,
        4096,
        |n| n,
        |&n| {
            let res = jit.call_by_name_owned(bench_sym, &mut ctx, &[&OwnedWord::int(n as i64)]);
            assert!(res.is_ok(), "bench_core_const_zero_alloc failed: {res:?}");
            if let Ok(out) = res {
                let acc = out.payload_bits();
                assert!(ctx.heap.release(out).is_ok());
                keep(&acc);
            }
        },
    )?;

    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_scaling(&rep, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
    Ok(())
}

#[test]
fn pmu_scaling_prelude_zedi_lru_linear() -> TestRes {
    let (unit, jit) = compile_jit_file("zed/selfhost/stage/prelude_zedi_cache_tests.zed")?;
    let bench_sym = unit
        .interner
        .get("bench_lru_evict_linear")
        .ok_or("missing bench_lru_evict_linear")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    let rep = check_scaling_allocating(
        "idiom_stage_prelude_zedi_lru_linear",
        64,
        512,
        |n| n,
        |&n| {
            let res = jit.call_by_name_owned(bench_sym, &mut ctx, &[&OwnedWord::int(n as i64)]);
            assert!(res.is_ok(), "bench_lru_evict_linear failed: {res:?}");
            if let Ok(out) = res {
                let acc = out.payload_bits();
                assert!(ctx.heap.release(out).is_ok());
                keep(&acc);
            }
        },
    )?;

    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_scaling(
        &rep,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    );
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad_res = check_scaling(
        "idiom_stage_neg_ctrl_quadratic_work",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0x9e37_79b9_7f4a_7c15u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add(black_box((i as u64) ^ (j as u64)));
                }
            }
            keep(&acc);
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded for O(n^2) negative control, got {quad_res:?}"
    );

    let alloc_rep = check_scaling_allocating(
        "idiom_stage_neg_ctrl_unexpected_alloc",
        128,
        1024,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            keep(&v.len());
        },
    )?;
    let bytes_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(bytes_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation under ExpectZero, got {bytes_err:?}"
    );
    Ok(())
}
