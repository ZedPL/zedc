//! Shared helpers for `port_suite_stage_pe_spec_dedup_pmu.rs`:
//! hygiene, `FuelLimits` extraction, ZIR map-folding telemetry, 4-way parity + stripped ELF audit,
//! JIT compilation/invocation, and Hardware-PMU assertion + negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, ScalingReport, black_box, check_scaling,
    check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, FuelLimits, FuelSccPlan, JitConfig, JitModule, OptLevel,
    check_standalone_elf,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    build_aot, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_stage::PublishedEndingVerdict;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::{FuncId, NodeKind, PrimOp, ZirModule};

pub type TestRes = Result<(), Box<dyn Error>>;

pub const SUITE_REL: &str = "zed/tests/port_rust_suites/stage_pe_spec_dedup";
pub const BENCH_FILE: &str = "stage_pe_pmu_bench.zed";

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn suite_dir() -> PathBuf {
    repo_root().join(SUITE_REL)
}

pub fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "zed_stage_pe_port_{tag}_{}_{seq}.elf",
        std::process::id()
    ))
}

pub fn is_reject_path(path: &Path) -> bool {
    path.components().any(|c| c.as_os_str() == "reject")
}

pub fn extract_expect_reject(src: &str) -> Option<String> {
    src.lines()
        .take(12)
        .find_map(|l| l.split("expect-reject:").nth(1))
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
}

pub fn verify_file_hygiene(root: &Path, path: &Path) -> TestRes {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let src = fs::read_to_string(path)?;
    assert!(!src.is_empty(), "empty file: {}", rel.display());
    let lines: Vec<&str> = src.lines().collect();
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
            "LEGACY_BRAND: {}:{}",
            rel.display(),
            idx + 1
        );
        assert!(
            !line.contains(concat!("/", "home/")),
            "HOST_PATH: {}:{}",
            rel.display(),
            idx + 1
        );
    }
    let formatted = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{}: CanonFmt error: {e:?}", rel.display()))?;
    assert_eq!(
        formatted.formatted,
        src,
        "CanonFmt(DotAssign) drift in {}",
        rel.display()
    );
    Ok(())
}

pub fn extract_unit_fuel_limits(unit: &CompiledUnit, use_residual: bool) -> FuelLimits {
    let Some(elab) = unit.elaborated() else {
        return FuelLimits::new();
    };
    let mut limits = FuelLimits::new();
    for (&def_id, eff) in &unit.staged.rec_effects.defs {
        let fuel = match eff.ending {
            PublishedEndingVerdict::FuelBounded { fuel, .. } => Some(fuel),
            _ => unit
                .staged
                .typed
                .termination_verdict(def_id)
                .and_then(|v| v.fuel_limit),
        };
        if let Some(lim) = fuel
            && let Some(&fid) = elab.func_ids.get(def_id)
        {
            limits.insert(fid, lim);
        }
    }
    if limits.is_empty() {
        return limits;
    }
    let plan = FuelSccPlan::build(&elab.module, &limits);
    let base = limits.with_scc_plan(&plan);
    if use_residual
        && let Some(res) = unit.residual()
        && res.tree_shake_stats.funcs_removed > 0
    {
        base.remap(&res.tree_shake_stats.func_remap)
    } else {
        base
    }
}

pub fn resolve_residual_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    for (fid, f) in res.residual_module.funcs.iter_enumerated() {
        if unit.interner.resolve(f.name) == Some(name) {
            return Ok(fid);
        }
    }
    Err(format!("missing residual function `{name}`").into())
}

pub fn count_fn_map_prims(module: &ZirModule, fid: FuncId) -> usize {
    let Some(func) = module.funcs.get(fid) else {
        return 0;
    };
    let mut stack = vec![func.body];
    let mut hits = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Prim(
                    PrimOp::MapMake
                    | PrimOp::MapSet
                    | PrimOp::MapRemove
                    | PrimOp::MapGet
                    | PrimOp::MapContains
                    | PrimOp::MapLen,
                ) => {
                    hits += 1;
                }
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => stack.push(body),
                _ => {}
            }
        }
    }
    hits
}

pub fn audit_four_way_elf_and_poison(
    label: &str,
    src: &str,
    want: &str,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let rep = verify_differential_with_mode(label, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "{label}: duplicate check");
    assert_eq!(rep.kernel_canonical, want, "{label}: kernel");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{label}: pre-PE JIT");
    assert_eq!(rep.jit_post_pe_canonical, want, "{label}: post-PE JIT");
    assert_eq!(rep.aot_canonical, want, "{label}: AOT ELF");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{label}: ELF >= 1 MB"
    );

    let unit = compile_source_with_mode(label, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{label}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let res = unit.residual().ok_or("missing residual unit")?;
    for (stage, use_res, module, rc_plan) in [
        ("pre_pe", false, &elab.module, &elab.rc_plan),
        ("post_pe", true, &res.residual_module, &res.residual_rc_plan),
    ] {
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        };
        let fuel = extract_unit_fuel_limits(&unit, use_res);
        let jit = if fuel.is_empty() {
            JitModule::compile(module, rc_plan, jcfg)?
        } else {
            JitModule::compile_with_fuel(module, rc_plan, jcfg, &fuel)?
        };
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        let canon = format_word_canonical(&rt, out.as_ref(&rt.heap)?);
        rt.heap.release(out)?;
        assert_eq!(canon, want, "{label} ({stage}): canonical");
        assert_eq!(
            rt.heap.unique_poison_trips(),
            0,
            "{label} ({stage}): poison trips"
        );
        assert_eq!(rt.heap.live_objects(), 0, "{label} ({stage}): live_objects");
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
        "[port-stage-pe-4way] {label}: 4-way={want}, elf={} B, poison=0, live=0",
        audit.total_bytes
    );
    Ok(unit)
}

pub fn compile_bench_jit() -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let src = fs::read_to_string(suite_dir().join(BENCH_FILE))?;
    let unit = compile_source_with_mode(
        "stage_pe_pmu_bench",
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

pub fn call_fid_i64(jit: &JitModule, fid: FuncId, rt: &mut RtContext, arg: &OwnedWord) -> i64 {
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

pub fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port-stage-pe-pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
        assert!(
            br <= max_bytes,
            "bytes {br:.2}x > {max_bytes:.2}x for `{}`",
            rep.name
        );
    }
}

pub fn run_pmu_negative_controls(rep_zlin: &ScalingReport) -> TestRes {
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
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "got {quad:?}"
    );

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
    assert!(
        rep_zlin.work_ratio > 1.5,
        "linear work ratio {:.2}x <= 1.5x",
        rep_zlin.work_ratio
    );
    Ok(())
}
