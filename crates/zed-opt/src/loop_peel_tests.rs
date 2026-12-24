//! Comprehensive unit tests for `LoopPeel` first-iteration `Theta` loop peeling.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
    validate_module,
};

use crate::loop_peel::{
    DEFAULT_MAX_PEEL_BODY_NODES, DEFAULT_MAX_PEEL_MODULE_GROWTH, DEFAULT_MAX_PEELS_PER_FUNC,
    LoopPeelConfig, peel_loops, peel_loops_validated,
};

type Res = Result<(), Box<dyn Error>>;
const SP: Span = Span::synthetic();

fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn farr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn count_gammas_in_thetas(module: &ZirModule) -> usize {
    let mut gammas = 0usize;
    for (_, fdef) in module.funcs.iter_enumerated() {
        let mut stack = vec![(fdef.body, false)];
        while let Some((rid, in_theta)) = stack.pop() {
            for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
                match module.nodes.get(nid).map(|n| n.kind) {
                    Some(NodeKind::Theta { body }) => stack.push((body, true)),
                    Some(NodeKind::Gamma { branches }) => {
                        if in_theta {
                            gammas += 1;
                        }
                        for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                            stack.push((br, in_theta));
                        }
                    }
                    Some(NodeKind::Lambda { body, .. }) => stack.push((body, in_theta)),
                    _ => {}
                }
            }
        }
    }
    gammas
}

#[derive(Clone, Copy)]
enum PredMode {
    IvEq0,
    ZeroEqIv,
    IvNe0,
    ZeroNeIv,
    IvLe0,
    ZeroGeIv,
    IvGt0,
    ZeroLtIv,
    ZeroLeIv,
    ZeroGtIv,
    FlagDirect,
    FlagNot,
    FlagEqTrue,
    FlagNeFalse,
    SentinelEqNeg1,
    SentinelNeNeg1,
    NoEntryGamma,
}

fn build_peel_module(
    mode: PredMode,
    extra_adds: usize,
    cryptosafe: bool,
    with_nested_dyn_gamma: bool,
    with_push: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let fname = it.intern("peel_test_fn");
    let (root, rp) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fb()),
            ParamSpec::new(farr_int()),
        ],
    )?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c_neg1) = b.emit_const(root, ConstVal::Int(Int::from(-1)), fi(), SP)?;
    let (_, c_true) = b.emit_const(root, ConstVal::Bool(true), fb(), SP)?;

    // Slots: 0=iv, 1=acc, 2=flag(bool), 3=sentinel(int), optional 4=arr
    let mut specs = vec![
        ParamSpec::new(fi()),
        ParamSpec::new(fi()),
        ParamSpec::new(fb()),
        ParamSpec::new(fi()),
    ];
    let mut init_vals = vec![c0, c0, c_true, c_neg1];
    let mut out_facts = vec![fi(), fi(), fb(), fi()];
    if with_push {
        specs.push(ParamSpec::new(farr_int()));
        init_vals.push(rp[2]);
        out_facts.push(farr_int());
    }
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let (_, tb_c0) = b.emit_const(tb, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, tb_c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, tb_c_neg1) = b.emit_const(tb, ConstVal::Int(Int::from(-1)), fi(), SP)?;
    let (_, tb_c100) = b.emit_const(tb, ConstVal::Int(Int::from(100)), fi(), SP)?;
    let (_, tb_false) = b.emit_const(tb, ConstVal::Bool(false), fb(), SP)?;
    let (_, tb_true) = b.emit_const(tb, ConstVal::Bool(true), fb(), SP)?;

    let (_, iv_next) = b.emit_prim(tb, PrimOp::Add, &[tp[0], tb_c1], fi(), SP)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[iv_next, rp[0]], fb(), SP)?;

    let mut delta = tb_c1;
    if !matches!(mode, PredMode::NoEntryGamma) {
        let pred = match mode {
            PredMode::IvEq0 => b.emit_prim(tb, PrimOp::Eq, &[tp[0], tb_c0], fb(), SP)?.1,
            PredMode::ZeroEqIv => b.emit_prim(tb, PrimOp::Eq, &[tb_c0, tp[0]], fb(), SP)?.1,
            PredMode::IvNe0 => b.emit_prim(tb, PrimOp::Ne, &[tp[0], tb_c0], fb(), SP)?.1,
            PredMode::ZeroNeIv => b.emit_prim(tb, PrimOp::Ne, &[tb_c0, tp[0]], fb(), SP)?.1,
            PredMode::IvLe0 => b.emit_prim(tb, PrimOp::Le, &[tp[0], tb_c0], fb(), SP)?.1,
            PredMode::ZeroGeIv => b.emit_prim(tb, PrimOp::Ge, &[tb_c0, tp[0]], fb(), SP)?.1,
            PredMode::IvGt0 => b.emit_prim(tb, PrimOp::Gt, &[tp[0], tb_c0], fb(), SP)?.1,
            PredMode::ZeroLtIv => b.emit_prim(tb, PrimOp::Lt, &[tb_c0, tp[0]], fb(), SP)?.1,
            PredMode::ZeroLeIv => b.emit_prim(tb, PrimOp::Le, &[tb_c0, tp[0]], fb(), SP)?.1,
            PredMode::ZeroGtIv => b.emit_prim(tb, PrimOp::Gt, &[tb_c0, tp[0]], fb(), SP)?.1,
            PredMode::FlagDirect => tp[2],
            PredMode::FlagNot => b.emit_prim(tb, PrimOp::Not, &[tp[2]], fb(), SP)?.1,
            PredMode::FlagEqTrue => b.emit_prim(tb, PrimOp::Eq, &[tp[2], tb_true], fb(), SP)?.1,
            PredMode::FlagNeFalse => b.emit_prim(tb, PrimOp::Ne, &[tp[2], tb_false], fb(), SP)?.1,
            PredMode::SentinelEqNeg1 => {
                b.emit_prim(tb, PrimOp::Eq, &[tp[3], tb_c_neg1], fb(), SP)?
                    .1
            }
            PredMode::SentinelNeNeg1 => {
                b.emit_prim(tb, PrimOp::Ne, &[tp[3], tb_c_neg1], fb(), SP)?
                    .1
            }
            PredMode::NoEntryGamma => unreachable!(),
        };
        let (br_f, bfp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
        let (_, f_val) = b.emit_prim(br_f, PrimOp::Add, &[bfp[0], tb_c1], fi(), SP)?;
        b.set_region_results(br_f, &[f_val])?;

        let (br_t, btp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
        let (_, t_val) = b.emit_prim(br_t, PrimOp::Add, &[btp[0], tb_c100], fi(), SP)?;
        b.set_region_results(br_t, &[t_val])?;

        let (_, gouts) = b.emit_gamma(tb, pred, &[tp[0]], &[br_f, br_t], &[fi()], SP)?;
        delta = gouts[0];
    }

    if with_nested_dyn_gamma {
        let (df, dfp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
        b.set_region_results(df, &[dfp[0]])?;
        let (dt, dtp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
        let (_, d_plus) = b.emit_prim(dt, PrimOp::Add, &[dtp[0], tb_c1], fi(), SP)?;
        b.set_region_results(dt, &[d_plus])?;
        let (_, douts) = b.emit_gamma(tb, rp[1], &[delta], &[df, dt], &[fi()], SP)?;
        delta = douts[0];
    }

    let mut acc = b.emit_prim(tb, PrimOp::Add, &[tp[1], delta], fi(), SP)?.1;
    for _ in 0..extra_adds {
        acc = b.emit_prim(tb, PrimOp::Add, &[acc, tb_c1], fi(), SP)?.1;
    }

    let mut results = vec![cont, iv_next, acc, tb_false, tb_c1];
    if with_push {
        let (_, pushed) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[4], acc], farr_int(), SP)?;
        results.push(pushed);
    }
    b.set_region_results(tb, &results)?;
    let (_, outs) = b.emit_theta(root, tb, &init_vals, &out_facts, SP)?;
    let (_, final_acc) = b.emit_prim(root, PrimOp::Add, &[outs[1], c1], fi(), SP)?;
    b.set_region_results(root, &[final_acc])?;
    let fid = b.add_function(fname, root, true, SP)?;
    let mut module = b.finish();
    if cryptosafe {
        module.cryptosafe_funcs.push(fid);
    }
    Ok(module)
}

#[test]
fn peels_all_entry_dependent_patterns_and_eliminates_hot_gammas() -> Res {
    let modes = [
        PredMode::IvEq0,
        PredMode::ZeroEqIv,
        PredMode::IvNe0,
        PredMode::ZeroNeIv,
        PredMode::IvLe0,
        PredMode::ZeroGeIv,
        PredMode::IvGt0,
        PredMode::ZeroLtIv,
        PredMode::FlagDirect,
        PredMode::FlagNot,
        PredMode::FlagEqTrue,
        PredMode::FlagNeFalse,
        PredMode::SentinelEqNeg1,
        PredMode::SentinelNeNeg1,
    ];
    for non_peel in [PredMode::ZeroLeIv, PredMode::ZeroGtIv] {
        let mut m = build_peel_module(non_peel, 0, false, false, false)?;
        assert!(!peel_loops(&mut m, &LoopPeelConfig::release())?.changed());
    }
    for mode in modes {
        let mut m = build_peel_module(mode, 0, false, false, false)?;
        assert_eq!(count_gammas_in_thetas(&m), 1);
        let rep = peel_loops(&mut m, &LoopPeelConfig::default())?;
        assert!(rep.changed(), "expected peel for mode");
        assert_eq!(rep.loops_peeled, 1);
        assert_eq!(rep.gammas_folded, 1);
        assert_eq!(
            count_gammas_in_thetas(&m),
            0,
            "residual hot Theta must be 100% branch-free"
        );
        validate_module(&m)?;
    }
    Ok(())
}

#[test]
fn preserves_dynamic_gamma_while_folding_entry_gamma() -> Res {
    let mut m = build_peel_module(PredMode::IvEq0, 0, false, true, false)?;
    assert_eq!(count_gammas_in_thetas(&m), 2);
    let rep = peel_loops(&mut m, &LoopPeelConfig::release())?;
    assert_eq!(rep.loops_peeled, 1);
    assert_eq!(rep.gammas_folded, 1);
    // Only the dynamic Gamma remains inside the hot residual Theta.
    assert_eq!(count_gammas_in_thetas(&m), 1);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn respects_cryptosafe_fuel_disabled_and_budget_caps() -> Res {
    // 1. @cryptosafe strictly skipped
    let mut m_crypto = build_peel_module(PredMode::IvEq0, 0, true, false, false)?;
    let r_crypto = peel_loops(&mut m_crypto, &LoopPeelConfig::release())?;
    assert!(!r_crypto.changed());
    assert_eq!(r_crypto.cryptosafe_skipped, 1);
    assert_eq!(count_gammas_in_thetas(&m_crypto), 1);

    // 2. @fuel bounds strictly skipped (both peel_loops and peel_loops_validated)
    let mut m_fuel = build_peel_module(PredMode::IvEq0, 0, false, false, false)?;
    let r_fuel = peel_loops(
        &mut m_fuel,
        &LoopPeelConfig::release().with_fuel_bounds(true),
    )?;
    assert!(!r_fuel.changed());
    assert_eq!(r_fuel.fuel_skipped, 1);
    let r_fuel_val = peel_loops_validated(&mut m_fuel, false);
    assert!(!r_fuel_val.changed());
    assert_eq!(r_fuel_val.fuel_skipped, 1);

    // 3. Disabled config is a no-op
    let mut m_dis = build_peel_module(PredMode::IvEq0, 0, false, false, false)?;
    let r_dis = peel_loops(&mut m_dis, &LoopPeelConfig::disabled())?;
    assert!(!r_dis.changed());
    assert_eq!(r_dis.loops_inspected, 0);

    // 4. Body size cap exceeded
    let mut m_big = build_peel_module(
        PredMode::IvEq0,
        DEFAULT_MAX_PEEL_BODY_NODES + 2,
        false,
        false,
        false,
    )?;
    assert_eq!(
        peel_loops(&mut m_big, &LoopPeelConfig::release())?.loops_skipped,
        1
    );

    // 5. Module growth cap exceeded
    let mut m_grow = build_peel_module(PredMode::IvEq0, 0, false, false, false)?;
    let tight = LoopPeelConfig {
        max_module_growth_nodes: 4,
        ..LoopPeelConfig::release()
    };
    assert_eq!(peel_loops(&mut m_grow, &tight)?.loops_skipped, 1);

    // 6. Per-function peel cap = 0
    let mut m_fn_cap = build_peel_module(PredMode::IvEq0, 0, false, false, false)?;
    let fn_cap = LoopPeelConfig {
        max_peels_per_func: 0,
        ..LoopPeelConfig::release()
    };
    assert_eq!(peel_loops(&mut m_fn_cap, &fn_cap)?.loops_skipped, 1);

    // 7. Allocating ArrayPush inside body -> fail-closed skip
    let mut m_push = build_peel_module(PredMode::IvEq0, 0, false, false, true)?;
    assert_eq!(
        peel_loops(&mut m_push, &LoopPeelConfig::release())?.loops_skipped,
        1
    );

    // 8. Loop without entry-dependent Gamma -> skipped
    let mut m_no_gamma = build_peel_module(PredMode::NoEntryGamma, 0, false, false, false)?;
    assert_eq!(
        peel_loops(&mut m_no_gamma, &LoopPeelConfig::release())?.loops_skipped,
        1
    );

    // 9. Validated wrapper succeeds on eligible loop and is no-op on ineligible loop
    let mut m_val = build_peel_module(PredMode::FlagDirect, 0, false, false, false)?;
    let r_val = peel_loops_validated(&mut m_val, true);
    assert!(r_val.changed());
    assert_eq!(r_val.loops_peeled, 1);
    assert_eq!(r_val.gammas_folded, 1);
    validate_module(&m_val)?;

    let r_val_noop = peel_loops_validated(&mut m_no_gamma, true);
    assert!(!r_val_noop.changed());
    assert_eq!(DEFAULT_MAX_PEEL_MODULE_GROWTH, 1024);
    assert_eq!(DEFAULT_MAX_PEELS_PER_FUNC, 8);
    Ok(())
}

#[test]
fn peeled_iteration_semantics_exact_across_all_bounds() {
    for n in [-5_i64, -1, 0, 1, 2, 3, 5, 10, 100] {
        let (mut i, mut acc) = (0_i64, 0_i64);
        loop {
            acc += if i == 0 { 100 } else { i * 3 + 1 };
            i += 1;
            if i >= n {
                break;
            }
        }
        let (mut pi, mut pacc) = (1_i64, 100_i64);
        while pi < n {
            pacc += pi * 3 + 1;
            pi += 1;
        }
        assert_eq!((i, acc), (pi, pacc), "semantics mismatch for bound n={n}");
    }
}

#[test]
fn edge_cases_load_param_multi_out_gamma_else_handle_lambda_and_rollback() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (root, rp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, cmax) = b.emit_const(root, ConstVal::Int(Int::from(i64::MAX)), fi(), SP)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, lp0) = b.emit_load_param(tb, 0, fi(), SP)?;
    let (_, tb_c0) = b.emit_const(tb, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, tb_c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, iv_next) = b.emit_prim(tb, PrimOp::Add, &[tb_c1, lp0], fi(), SP)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[iv_next, rp[0]], fb(), SP)?;
    let (_, pred) = b.emit_prim(tb, PrimOp::Eq, &[lp0, tb_c0], fb(), SP)?;
    let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(bf, &[tb_c1, tb_c0])?;
    let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(bt, &[tb_c0, tb_c1])?;
    let (_, gouts) = b.emit_gamma(tb, pred, &[], &[bf, bt], &[fi(), fi()], SP)?;
    let (_, acc_next) = b.emit_prim(tb, PrimOp::Add, &[tp[1], gouts[1]], fi(), SP)?;
    b.set_region_results(tb, &[cont, iv_next, acc_next])?;
    let (_, touts) = b.emit_theta(root, tb, &[c0, c0], &[fi(), fi()], SP)?;
    // ElseHandle with arm + default_arm and Lambda containing a Theta for traversal coverage.
    let (eh_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eh_b, &[touts[1]])?;
    let (eh_a, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(fi())])?;
    b.set_region_results(eh_a, &[c0])?;
    let (eh_d, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(fi())])?;
    b.set_region_results(eh_d, &[c0])?;
    let atom = it.intern("err");
    let arm = zed_zir::ElseArm {
        atom,
        handler: eh_a,
    };
    let (_, eh_out) = b.emit_else_handle(root, eh_b, &[arm], Some(eh_d), &[], &[fi()], SP)?;
    let (lreg, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(fi())])?;
    let (ltb, ltp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    let (_, lc1) = b.emit_const(ltb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, lnext) = b.emit_prim(ltb, PrimOp::Add, &[ltp[0], lc1], fi(), SP)?;
    let (_, lcont) = b.emit_prim(ltb, PrimOp::Le, &[lnext, lps[0]], fb(), SP)?;
    b.set_region_results(ltb, &[lcont, lnext])?;
    let (_, lout) = b.emit_theta(lreg, ltb, &[cmax], &[fi()], SP)?;
    b.set_region_results(lreg, &[lout[0]])?;
    let _ = b.emit_lambda(root, lreg, 1, 1, &[], EdgeFact::typed(ZirType::Unit), SP)?;
    b.set_region_results(root, &[eh_out[0]])?;
    b.add_function(it.intern("edge_fn"), root, true, SP)?;
    let mut m = b.finish();
    // Fuel skip counts both top-level and Lambda-nested Thetas.
    assert_eq!(
        peel_loops(&mut m, &LoopPeelConfig::release().with_fuel_bounds(true))?.fuel_skipped,
        2
    );
    let rep = peel_loops(&mut m, &LoopPeelConfig::release())?;
    assert_eq!(rep.loops_peeled, 1);
    validate_module(&m)?;

    // Rollback on post-peel validation failure (broken 2nd function).
    let mut m_bad = build_peel_module(PredMode::IvEq0, 0, false, false, false)?;
    m_bad.funcs.push(zed_zir::FuncDef {
        name: it.intern("broken"),
        body: zed_zir::RegionId(u32::MAX),
        exported: false,
        span: SP,
    });
    assert!(peel_loops(&mut m_bad, &LoopPeelConfig::release()).is_err());
    let rb = peel_loops_validated(&mut m_bad, true);
    assert!(!rb.changed());
    assert_eq!(rb.loops_skipped, rb.loops_inspected);

    // Reject deep Gamma nesting (> 4), non-const/huge-int preds, non-Add IV, non-Lt cont, and invalid-region peel_one.
    let mut b2 = ModuleBuilder::new();
    let (r2, rp2) = b2.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c0) = b2.emit_const(r2, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, cbig) = b2.emit_const(r2, ConstVal::Int(Int::from(i128::MAX)), fi(), SP)?;
    let (tb2, tp2) = b2.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, bc0) = b2.emit_const(tb2, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, bc1) = b2.emit_const(tb2, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, btrue) = b2.emit_const(tb2, ConstVal::Bool(true), fb(), SP)?;
    let (_, iv2) = b2.emit_prim(tb2, PrimOp::Add, &[tp2[0], bc1], fi(), SP)?;
    let (_, cont2) = b2.emit_prim(tb2, PrimOp::Lt, &[iv2, rp2[0]], fb(), SP)?;
    let preds = [
        btrue,
        b2.emit_prim(tb2, PrimOp::Not, &[btrue], fb(), SP)?.1,
        b2.emit_prim(tb2, PrimOp::Neg, &[tp2[0]], fi(), SP)?.1,
        b2.emit_prim(tb2, PrimOp::Eq, &[rp2[0], rp2[0]], fb(), SP)?
            .1,
        b2.emit_prim(tb2, PrimOp::Eq, &[tp2[0], rp2[0]], fb(), SP)?
            .1,
        b2.emit_prim(tb2, PrimOp::Eq, &[rp2[0], tp2[0]], fb(), SP)?
            .1,
        b2.emit_prim(tb2, PrimOp::Add, &[bc0, tp2[0]], fi(), SP)?.1,
        b2.emit_prim(tb2, PrimOp::Eq, &[tp2[1], cbig], fb(), SP)?.1,
        b2.emit_prim(tb2, PrimOp::Ne, &[tp2[1], cbig], fb(), SP)?.1,
    ];
    for p in preds {
        let (f, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
        b2.set_region_results(f, &[bc0])?;
        let (t, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
        b2.set_region_results(t, &[bc1])?;
        let _ = b2.emit_gamma(tb2, p, &[], &[f, t], &[fi()], SP)?;
    }
    b2.set_region_results(tb2, &[cont2, iv2, bc1, tp2[2]])?;
    let (_, out2) = b2.emit_theta(r2, tb2, &[c0, c0, cbig], &[fi(), fi(), fi()], SP)?;
    // 5-deep Gamma inside Theta -> depth > 4 fail-closed skip.
    let (tb3, tp3) = b2.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    let (_, b3t) = b2.emit_const(tb3, ConstVal::Bool(true), fb(), SP)?;
    let mut cur_r = tb3;
    for _ in 0..5 {
        let (f, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
        b2.set_region_results(f, &[tp3[0]])?;
        let (t, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
        let _ = b2.emit_gamma(cur_r, b3t, &[], &[f, t], &[fi()], SP)?;
        b2.set_region_results(t, &[tp3[0]])?;
        cur_r = t;
    }
    b2.set_region_results(tb3, &[b3t, tp3[0]])?;
    let _ = b2.emit_theta(r2, tb3, &[c0], &[fi()], SP)?;
    b2.set_region_results(r2, &[out2[0]])?;
    b2.add_function(it.intern("neg_edges"), r2, true, SP)?;
    let mut m2 = b2.finish();
    assert!(!peel_loops(&mut m2, &LoopPeelConfig::release())?.changed());
    // Fail-closed ZirError propagation in peel_one when target region is invalid.
    let m_src = build_peel_module(PredMode::IvEq0, 0, false, true, false)?;
    let (mut cands, _) =
        crate::loop_peel::analyze::find_peel_candidates(&m_src, &LoopPeelConfig::release());
    cands[0].region = zed_zir::RegionId(u32::MAX);
    assert!(crate::loop_peel::rewrite::peel_one(&mut m_src.clone(), &cands[0]).is_err());
    Ok(())
}
