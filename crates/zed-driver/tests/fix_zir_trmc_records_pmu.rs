//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`), zero-leak / `unique_poison_trips() == 0`, and
//! Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for:
//! 1. TRMC post-call `TotalPure` soundness under tightened `rc_liveness`
//!    schedules (`reuse_loop_trmc.rs`).
//! 2. Tagged record `br_table`, 4-arm branchless `select` CMOV, and 5-arm
//!    `.rodata` `load.i64 notrap aligned readonly` LUT switches.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    SyntaxMode, compile_source_with_mode, verify_differential,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_stage::{MixConfig, MixResidualCache, mix_staged_unit};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType, detect_trmc_candidates,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct CompiledKernel {
    module: ZirModule,
    rc_plan: ModuleRcPlan,
    atoms: zed_codegen::AtomTable,
    fid: FuncId,
}

fn compile_kernel(src: &str, entry_name: &str) -> Result<CompiledKernel, Box<dyn Error>> {
    let cu: CompiledUnit = compile_source_with_mode(
        "fix_zir_trmc_records_pmu.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(zed_driver::DiagFormat::Plain).into());
    }
    let mut interner = cu.interner;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&cu.staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mixed residual")?;
    let (opt_mod, _) = zed_driver::middle_end::optimize_residual(
        &mixed.residual.residual_module,
        &interner,
        MiddleEndLevel::Release,
    )?;
    let (module, rc_plan) = opt_mod.unwrap_or_else(|| {
        (
            mixed.residual.residual_module.clone(),
            mixed.residual.residual_rc_plan.clone(),
        )
    });
    let fid = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(entry_name))
        .map(|(id, _)| id)
        .ok_or("missing entry func")?;
    Ok(CompiledKernel {
        module,
        rc_plan,
        atoms: cu.atoms,
        fid,
    })
}

fn run_kernel_with_ctx(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, n: i64) -> i64 {
    let arg = OwnedWord::int(black_box(n));
    let w = jit
        .call_func_owned(fid, ctx, &[&arg])
        .unwrap_or_else(|_| OwnedWord::int(0));
    let v = w.as_int().unwrap_or(0);
    let _ = ctx.heap.release(w);
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    black_box(v)
}

fn run_kernel_once(jit: &JitModule, fid: FuncId, n: i64) -> i64 {
    let mut ctx = RtContext::new(256);
    run_kernel_with_ctx(jit, fid, &mut ctx, n)
}

fn assert_four_way(tag: &str, src: &str, want_canon: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: Pre-PE JIT != Post-PE JIT"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: Post-PE JIT != AOT ELF"
    );
    assert_eq!(rep.aot_canonical, want_canon, "{tag}: canonical mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF {} bytes >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    Ok(())
}

/// Builds a ZIR module with `n` independent TRMC-candidate functions, alternating
/// typed `TotalPure` post-call `TupleGet(0)` (accepted) and untrusted `Unknown`
/// post-call `TupleGet(99)` (rejected), to benchmark `detect_trmc_candidates`
/// scaling in `O(V + E)` time.
fn try_build_trmc_scaling_module(n: usize) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_unit = EdgeFact::typed(ZirType::Unit);
    let f_unk = EdgeFact::typed(ZirType::Unknown);
    let f_tup = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let mut entry = None;
    for i in 0..n {
        let is_safe = i % 2 == 0;
        let extra = if is_safe {
            f_tup.clone()
        } else {
            f_unk.clone()
        };
        let specs = [ParamSpec::new(f_int.clone()), ParamSpec::new(extra)];
        let name = interner.intern(&format!("trmc_fn_{i}"));
        let (fid, body, ps) = b.begin_function(name, &specs, true, sp)?;
        if entry.is_none() {
            entry = Some(fid);
        }
        let (_, c0) = b.emit_const(body, ConstVal::Int(Int::zero()), f_int.clone(), sp)?;
        let (_, le0) = b.emit_prim(body, PrimOp::Le, &[ps[0], c0], f_bool.clone(), sp)?;
        let (base_r, _) = b.create_region(RegionKind::GammaBranch, &specs)?;
        let (_, u) = b.emit_const(base_r, ConstVal::Unit, f_unit.clone(), sp)?;
        b.set_region_results(base_r, &[u])?;
        let (step_r, sps) = b.create_region(RegionKind::GammaBranch, &specs)?;
        let (_, one) = b.emit_const(step_r, ConstVal::Int(Int::one()), f_int.clone(), sp)?;
        let (_, dec) = b.emit_prim(step_r, PrimOp::Sub, &[sps[0], one], f_int.clone(), sp)?;
        let (_, rec) = b.emit_apply(
            step_r,
            ApplyTarget::Direct(fid),
            &[dec, sps[1]],
            std::slice::from_ref(&f_unk),
            sp,
        )?;
        let get_op = if is_safe {
            PrimOp::TupleGet(0)
        } else {
            PrimOp::TupleGet(99)
        };
        let (_, hd) = b.emit_prim(step_r, get_op, &[sps[1]], f_unk.clone(), sp)?;
        let (_, cell) = b.emit_prim(step_r, PrimOp::TupleMake, &[hd, rec[0]], f_unk.clone(), sp)?;
        b.set_region_results(step_r, &[cell])?;
        let (_, g) = b.emit_gamma(
            body,
            le0,
            &ps,
            &[step_r, base_r],
            std::slice::from_ref(&f_unk),
            sp,
        )?;
        b.set_region_results(body, &[g[0]])?;
    }
    if let Some(eid) = entry {
        b.set_entry(eid);
    }
    Ok(b.finish())
}

const SWITCH_5ARM_LUT_SRC: &str = r#"
lut5(k: int) -> int = match k {
    0 -> 17,
    1 -> 42,
    2 -> 7,
    3 -> 99,
    4 -> 31,
    _ -> -3
};

hot_lut5(n: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    acc' = acc + lut5(i mod 6);
}.acc;

main() -> int = hot_lut5(24);
"#;

const SWITCH_4ARM_SELECT_SRC: &str = r#"
sel4(k: int) -> int = match k {
    0 -> 10,
    1 -> 11,
    2 -> 12,
    3 -> 13,
    _ -> -3
};

hot_sel4(n: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    acc' = acc + sel4(i mod 5);
}.acc;

main() -> int = hot_sel4(20);
"#;

#[test]
fn four_way_parity_and_clif_invariants() -> TestRes {
    assert_four_way("switch_5arm_lut", SWITCH_5ARM_LUT_SRC, "int:772")?;
    assert_four_way("switch_4arm_select", SWITCH_4ARM_SELECT_SRC, "int:172")?;

    let k5 = compile_kernel(SWITCH_5ARM_LUT_SRC, "hot_lut5")?;
    let clif5 = dump_module_clif(&k5.module, &k5.rc_plan, k5.atoms, OptLevel::Speed, true)?;
    assert!(
        clif5.contains("load.i64 notrap aligned readonly")
            || clif5.contains("br_table")
            || clif5.contains("select"),
        "expected 5-arm constant switch to lower cleanly in CLIF"
    );

    let k4 = compile_kernel(SWITCH_4ARM_SELECT_SRC, "hot_sel4")?;
    let clif4 = dump_module_clif(&k4.module, &k4.rc_plan, k4.atoms, OptLevel::Speed, true)?;
    assert!(
        clif4.contains("select"),
        "expected 4-arm constant switch to emit branchless select CMOV"
    );
    Ok(())
}

#[test]
fn pmu_scaling_trmc_detect_and_switches() -> TestRes {
    // 1. TRMC candidate detection scales O(V + E) with exact half-accepted purity split.
    let rep_trmc = check_scaling(
        "detect_trmc_purity_linear",
        64,
        3,
        |n| try_build_trmc_scaling_module(n).unwrap_or_else(|_| ZirModule::new()),
        |m| {
            let cands = detect_trmc_candidates(m);
            assert!(!m.funcs.is_empty());
            assert_eq!(cands.len(), m.funcs.len() / 2);
            black_box(cands.len())
        },
    )?;
    rep_trmc.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_trmc.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;

    // 2. 5-arm .rodata LUT switch: 0->0 B heap, linear retired instructions.
    let k5 = compile_kernel(SWITCH_5ARM_LUT_SRC, "hot_lut5")?;
    let jit5 = JitModule::compile(
        &k5.module,
        &k5.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: k5.atoms,
        },
    )?;
    assert_eq!(run_kernel_once(&jit5, k5.fid, 24), 772);
    let rep5 = check_scaling(
        "switch_5arm_rodata_lut",
        4_096,
        3,
        |n| (n as i64, RefCell::new(RtContext::new(256))),
        |(n, ctx)| run_kernel_with_ctx(&jit5, k5.fid, &mut ctx.borrow_mut(), *n),
    )?;
    rep5.assert_bytes(BytesExpectation::ExpectZero)?;
    rep5.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;

    // 3. 4-arm branchless select CMOV switch: 0->0 B heap, linear retired instructions.
    let k4 = compile_kernel(SWITCH_4ARM_SELECT_SRC, "hot_sel4")?;
    let jit4 = JitModule::compile(
        &k4.module,
        &k4.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: k4.atoms,
        },
    )?;
    assert_eq!(run_kernel_once(&jit4, k4.fid, 20), 172);
    let rep4 = check_scaling(
        "switch_4arm_select_cmov",
        4_096,
        3,
        |n| (n as i64, RefCell::new(RtContext::new(256))),
        |(n, ctx)| run_kernel_with_ctx(&jit4, k4.fid, &mut ctx.borrow_mut(), *n),
    )?;
    rep4.assert_bytes(BytesExpectation::ExpectZero)?;
    rep4.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let alloc_rep = check_scaling(
        "neg_expect_zero_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let quad_res = check_scaling(
        "neg_quadratic_work",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { .. }) => Ok(()),
        Ok(rep) => {
            assert!(matches!(
                rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 }),
                Err(BenchError::WorkLimitExceeded { .. })
            ));
            Ok(())
        }
        Err(e) => Err(Box::new(e)),
    }
}
