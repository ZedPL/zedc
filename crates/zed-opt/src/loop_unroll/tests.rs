//! Unit tests for profitability-guided counted `Theta` loop unrolling (`2x`/`4x`),
//! including GammaBranch `LoadParam`, outer `ThetaBody`-captured values, multi-output
//! `Gamma`, nested `Gamma`, and fail-closed analysis guards.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
    validate_module,
};

use super::{LoopUnrollConfig, unroll_counted_loops, unroll_counted_loops_validated};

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

fn build_counted_sum_module(
    extra_adds: usize,
    stride: i64,
    with_push: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let fname = it.intern("counted_sum");
    let (root, rp) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(fi()), ParamSpec::new(farr_int())],
    )?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;

    let specs = if with_push {
        vec![
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(farr_int()),
        ]
    } else {
        vec![ParamSpec::new(fi()), ParamSpec::new(fi())]
    };
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let (_, cstep) = b.emit_const(tb, ConstVal::Int(Int::from(stride)), fi(), SP)?;
    let (_, iv_next) = b.emit_prim(tb, PrimOp::Add, &[tp[0], cstep], fi(), SP)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[iv_next, rp[0]], fb(), SP)?;
    let mut acc = tp[1];
    let (_, elem) = b.emit_prim(tb, PrimOp::ArrayGet, &[rp[1], tp[0]], fi(), SP)?;
    acc = b.emit_prim(tb, PrimOp::Add, &[acc, elem], fi(), SP)?.1;
    for _ in 0..extra_adds {
        acc = b.emit_prim(tb, PrimOp::Add, &[acc, cstep], fi(), SP)?.1;
    }
    if with_push {
        let (_, pushed) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[2], acc], farr_int(), SP)?;
        b.set_region_results(tb, &[cont, iv_next, acc, pushed])?;
        let (_, outs) = b.emit_theta(root, tb, &[c0, c0, rp[1]], &[fi(), fi(), farr_int()], SP)?;
        b.set_region_results(root, &[outs[1]])?;
    } else {
        b.set_region_results(tb, &[cont, iv_next, acc])?;
        let (_, outs) = b.emit_theta(root, tb, &[c0, c0], &[fi(), fi()], SP)?;
        b.set_region_results(root, &[outs[1]])?;
    }
    b.add_function(fname, root, true, SP)?;
    Ok(b.finish())
}

/// Builds a counted `Theta` exercising all 3 P0 Gamma bugs simultaneously:
/// 1. `GammaBranch` uses `LoadParam { index: 1 }` (distinct from `ThetaBody` param 1).
/// 2. `GammaBranch` directly references `outer_val` defined in `ThetaBody` before `Gamma`.
/// 3. Multi-output `Gamma` returning 2 loop accumulators `(acc1, acc2)` plus a nested `Gamma`.
fn build_gamma_all_three_bugs_module() -> Result<ZirModule, Box<dyn Error>> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let fname = it.intern("gamma_three_bugs");
    let (root, rp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;

    let specs = vec![
        ParamSpec::new(fi()), // 0: i
        ParamSpec::new(fi()), // 1: acc1
        ParamSpec::new(fi()), // 2: acc2
        ParamSpec::new(fi()), // 3: invariant bound n
    ];
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let (_, lp_i) = b.emit_load_param(tb, 0, fi(), SP)?;
    let (_, lp_n) = b.emit_load_param(tb, 3, fi(), SP)?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c3) = b.emit_const(tb, ConstVal::Int(Int::from(3)), fi(), SP)?;
    let (_, outer_val) = b.emit_prim(tb, PrimOp::Mul, &[lp_i, c3], fi(), SP)?;
    let (_, bit) = b.emit_prim(tb, PrimOp::BitAnd, &[lp_i, c1], fi(), SP)?;
    let (_, cond) = b.emit_prim(tb, PrimOp::Eq, &[bit, c1], fb(), SP)?;

    // False branch: uses GammaBranch LoadParam { index: 0 } and outer_val, returns 2 outputs.
    let (br_f, bfp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, bf_lp0) = b.emit_load_param(br_f, 0, fi(), SP)?;
    let (_, bf_a1) = b.emit_prim(br_f, PrimOp::Add, &[bf_lp0, outer_val], fi(), SP)?;
    let (_, bf_a2) = b.emit_prim(br_f, PrimOp::Add, &[bfp[1], c1], fi(), SP)?;
    b.set_region_results(br_f, &[bf_a1, bf_a2])?;

    // True branch: uses GammaBranch LoadParam { index: 1 } AND a nested Gamma.
    let (br_t, btp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, bt_lp1) = b.emit_load_param(br_t, 1, fi(), SP)?;
    let (_, c2) = b.emit_const(br_t, ConstVal::Int(Int::from(2)), fi(), SP)?;
    let (_, ncond) = b.emit_prim(br_t, PrimOp::Lt, &[outer_val, c2], fb(), SP)?;

    let (nbr_f, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    let (_, nbf_lp0) = b.emit_load_param(nbr_f, 0, fi(), SP)?;
    let (_, nbf_res) = b.emit_prim(nbr_f, PrimOp::Add, &[nbf_lp0, outer_val], fi(), SP)?;
    b.set_region_results(nbr_f, &[nbf_res])?;

    let (nbr_t, ntp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    let (_, nbt_res) = b.emit_prim(nbr_t, PrimOp::Sub, &[ntp[0], c2], fi(), SP)?;
    b.set_region_results(nbr_t, &[nbt_res])?;

    let (_, inner_outs) = b.emit_gamma(br_t, ncond, &[bt_lp1], &[nbr_f, nbr_t], &[fi()], SP)?;
    let (_, bt_a1) = b.emit_prim(br_t, PrimOp::Add, &[btp[0], inner_outs[0]], fi(), SP)?;
    b.set_region_results(br_t, &[bt_a1, inner_outs[0]])?;

    let (_, g_outs) = b.emit_gamma(tb, cond, &[tp[1], tp[2]], &[br_f, br_t], &[fi(), fi()], SP)?;
    let (_, iv_next) = b.emit_prim(tb, PrimOp::Add, &[lp_i, c1], fi(), SP)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[iv_next, lp_n], fb(), SP)?;
    b.set_region_results(tb, &[cont, iv_next, g_outs[0], g_outs[1], lp_n])?;

    let (_, t_outs) = b.emit_theta(
        root,
        tb,
        &[c0, c0, c0, rp[0]],
        &[fi(), fi(), fi(), fi()],
        SP,
    )?;
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[t_outs[1], t_outs[2]], fi(), SP)?;
    b.set_region_results(root, &[sum])?;
    b.add_function(fname, root, true, SP)?;
    Ok(b.finish())
}

#[test]
fn unrolls_gamma_load_param_outer_capture_multi_output_and_nested_gamma() -> Res {
    let mut m = build_gamma_all_three_bugs_module()?;
    validate_module(&m)?;
    let rep = unroll_counted_loops(&mut m, &LoopUnrollConfig::release())?;
    assert!(rep.changed());
    assert_eq!(rep.loops_unrolled_2x + rep.loops_unrolled_4x, 1);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn unrolls_small_body_4x_and_medium_body_2x() -> Res {
    let mut m4 = build_counted_sum_module(0, 1, false)?;
    let rep4 = unroll_counted_loops(&mut m4, &LoopUnrollConfig::release())?;
    assert!(rep4.changed());
    assert_eq!(rep4.loops_unrolled_4x, 1);
    assert_eq!(rep4.loops_unrolled_2x, 0);
    validate_module(&m4)?;

    // 22 extra adds + 5 base nodes = 27 nodes -> in (20..=40) -> 2x unroll
    let mut m2 = build_counted_sum_module(22, 1, false)?;
    let rep2 = unroll_counted_loops(&mut m2, &LoopUnrollConfig::release())?;
    assert!(rep2.changed());
    assert_eq!(rep2.loops_unrolled_4x, 0);
    assert_eq!(rep2.loops_unrolled_2x, 1);
    validate_module(&m2)?;
    Ok(())
}

#[test]
fn fail_closed_on_large_body_non_unit_stride_alloc_and_growth_cap() -> Res {
    let mut m_big = build_counted_sum_module(40, 1, false)?;
    let r_big = unroll_counted_loops(&mut m_big, &LoopUnrollConfig::release())?;
    assert!(!r_big.changed());
    assert_eq!(r_big.loops_skipped, 1);

    let mut m_stride = build_counted_sum_module(0, 2, false)?;
    let r_stride = unroll_counted_loops(&mut m_stride, &LoopUnrollConfig::release())?;
    assert!(!r_stride.changed());
    assert_eq!(r_stride.loops_skipped, 1);

    let mut m_push = build_counted_sum_module(0, 1, true)?;
    let r_push = unroll_counted_loops(&mut m_push, &LoopUnrollConfig::release())?;
    assert!(!r_push.changed());
    assert_eq!(r_push.loops_skipped, 1);

    let mut m_cap = build_counted_sum_module(0, 1, false)?;
    let cap_cfg = LoopUnrollConfig {
        max_module_growth_nodes: 10,
        ..LoopUnrollConfig::release()
    };
    let r_cap = unroll_counted_loops(&mut m_cap, &cap_cfg)?;
    assert!(!r_cap.changed());
    assert_eq!(r_cap.loops_skipped, 1);

    let mut m_dis = build_counted_sum_module(0, 1, false)?;
    let r_dis = unroll_counted_loops(&mut m_dis, &LoopUnrollConfig::disabled())?;
    assert!(!r_dis.changed());
    assert_eq!(r_dis.loops_inspected, 0);

    let mut m_val = build_counted_sum_module(0, 1, false)?;
    let r_val = unroll_counted_loops_validated(&mut m_val);
    assert_eq!(r_val.loops_unrolled_4x, 1);
    validate_module(&m_val)?;
    Ok(())
}

#[test]
fn fail_closed_on_cryptosafe_inner_bound_and_deep_nested_gamma() -> Res {
    // 1. @cryptosafe function is skipped completely.
    let mut m_cs = build_counted_sum_module(0, 1, false)?;
    if let Some(fid) = m_cs.funcs.iter_enumerated().next().map(|(f, _)| f) {
        m_cs.cryptosafe_funcs.push(fid);
    }
    let r_cs = unroll_counted_loops(&mut m_cs, &LoopUnrollConfig::release())?;
    assert!(!r_cs.changed());
    assert_eq!(r_cs.loops_inspected, 0);

    // 2. Bound defined inside ThetaBody (not loop-invariant) -> skipped.
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let fname = it.intern("inner_bound");
    let (root, rp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, iv_next) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi(), SP)?;
    let (_, dyn_bound) = b.emit_prim(tb, PrimOp::Add, &[rp[0], tp[1]], fi(), SP)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[iv_next, dyn_bound], fb(), SP)?;
    b.set_region_results(tb, &[cont, iv_next, tp[1]])?;
    let (_, outs) = b.emit_theta(root, tb, &[c0, c0], &[fi(), fi()], SP)?;
    b.set_region_results(root, &[outs[1]])?;
    b.add_function(fname, root, true, SP)?;
    let mut m_ib = b.finish();
    let r_ib = unroll_counted_loops(&mut m_ib, &LoopUnrollConfig::release())?;
    assert!(!r_ib.changed());
    assert_eq!(r_ib.loops_skipped, 1);
    Ok(())
}

#[test]
fn unrolled_bulk_plus_epilogue_iteration_count_is_exact_for_all_bounds() {
    let bounds: &[i64] = &[-5, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 1000];
    for &u in &[2_i64, 4_i64] {
        for &n in bounds {
            let orig_iters = {
                let mut i = 0_i64;
                let mut steps = 0_i64;
                loop {
                    steps += 1;
                    i += 1;
                    if !(i < n) {
                        break;
                    }
                }
                (steps, i)
            };
            let unrolled_iters = {
                let mut i = 0_i64;
                let mut steps = 0_i64;
                let has_bulk = i + u <= n;
                if has_bulk {
                    loop {
                        steps += u;
                        i += u;
                        if !(i + u <= n) {
                            break;
                        }
                    }
                }
                let need_rem = !has_bulk || i < n;
                if need_rem {
                    loop {
                        steps += 1;
                        i += 1;
                        if !(i < n) {
                            break;
                        }
                    }
                }
                (steps, i)
            };
            assert_eq!(orig_iters, unrolled_iters, "mismatch for u={u}, n={n}");
        }
    }
}

#[test]
fn unrolls_theta_in_gamma_and_lambda_and_rewrites_else_handle() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let fname = it.intern("nested_enclosures");
    let tag = it.intern("err");
    let (root, rp) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(fb()), ParamSpec::new(fi())],
    )?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;

    // Lambda containing a counted Theta with reversed `1 + i` step and iv_slot == 1.
    let (lam, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(fi())])?;
    let (_, lc0) = b.emit_const(lam, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (ltb, ltp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, lc1) = b.emit_const(ltb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, l_iv) = b.emit_prim(ltb, PrimOp::Add, &[lc1, ltp[1]], fi(), SP)?;
    let (_, l_acc) = b.emit_prim(ltb, PrimOp::Add, &[ltp[0], ltp[1]], fi(), SP)?;
    let (_, l_cont) = b.emit_prim(ltb, PrimOp::Lt, &[l_iv, lp[0]], fb(), SP)?;
    b.set_region_results(ltb, &[l_cont, l_acc, l_iv])?;
    let (_, l_outs) = b.emit_theta(lam, ltb, &[lc0, lc0], &[fi(), fi()], SP)?;
    b.set_region_results(lam, &[l_outs[0]])?;
    let (_, _) = b.emit_lambda(root, lam, 1, 1, &[], EdgeFact::default(), SP)?;

    // Gamma branch containing a counted Theta whose output feeds an ElseHandle.
    let (gf, gfp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    b.set_region_results(gf, &[gfp[0]])?;
    let (gt, gtp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    let (_, gc0) = b.emit_const(gt, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (gtb, gp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, gc1) = b.emit_const(gtb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, g_iv) = b.emit_prim(gtb, PrimOp::Add, &[gp[0], gc1], fi(), SP)?;
    let (_, g_acc) = b.emit_prim(gtb, PrimOp::Add, &[gp[1], gp[0]], fi(), SP)?;
    let (_, g_cont) = b.emit_prim(gtb, PrimOp::Lt, &[g_iv, gtp[0]], fb(), SP)?;
    b.set_region_results(gtb, &[g_cont, g_iv, g_acc])?;
    let (_, g_outs) = b.emit_theta(gt, gtb, &[gc0, gc0], &[fi(), fi()], SP)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, e_res) = b.emit_prim(eb, PrimOp::Add, &[g_outs[1], gc0], fi(), SP)?;
    b.set_region_results(eb, &[e_res])?;
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(fi())])?;
    b.set_region_results(eh, &[g_outs[1]])?;
    let (ed, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(fi())])?;
    b.set_region_results(ed, &[g_outs[1]])?;
    let (_, e_out) = b.emit_else_handle(
        gt,
        eb,
        &[ElseArm {
            atom: tag,
            handler: eh,
        }],
        Some(ed),
        &[],
        &[fi()],
        SP,
    )?;
    b.set_region_results(gt, &[e_out[0]])?;

    let (_, gres) = b.emit_gamma(root, rp[0], &[rp[1]], &[gf, gt], &[fi()], SP)?;
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[gres[0], c0], fi(), SP)?;
    b.set_region_results(root, &[sum])?;
    b.add_function(fname, root, true, SP)?;
    let mut m = b.finish();
    let rep = unroll_counted_loops(&mut m, &LoopUnrollConfig::release())?;
    assert_eq!(rep.loops_unrolled_4x, 2);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn fail_closed_on_nested_theta_deep_gamma_and_bad_predicate_shapes() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let fname = it.intern("rejects");
    let (root, rp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;

    // 1. Nested Theta inside ThetaBody -> count_region_nodes rejects.
    let (tb1, tp1) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    let (inner, ip) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    let (_, ic1) = b.emit_const(inner, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, i_next) = b.emit_prim(inner, PrimOp::Add, &[ip[0], ic1], fi(), SP)?;
    let (_, i_lt) = b.emit_prim(inner, PrimOp::Lt, &[i_next, rp[0]], fb(), SP)?;
    b.set_region_results(inner, &[i_lt, i_next])?;
    let (_, i_out) = b.emit_theta(tb1, inner, &[tp1[0]], &[fi()], SP)?;
    let (_, o_lt) = b.emit_prim(tb1, PrimOp::Lt, &[i_out[0], rp[0]], fb(), SP)?;
    b.set_region_results(tb1, &[o_lt, i_out[0]])?;
    let (_, t1) = b.emit_theta(root, tb1, &[c0], &[fi()], SP)?;

    // 2. Non-Lt predicate (Le) + 3. Non-Add step (Sub) + 4. Non-const step + 5. Mutated bound.
    for mode in 0..4u8 {
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )?;
        let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), fi(), SP)?;
        let next = match mode {
            1 => b.emit_prim(tb, PrimOp::Sub, &[tp[0], c1], fi(), SP)?.1,
            2 => b.emit_prim(tb, PrimOp::Add, &[tp[0], rp[0]], fi(), SP)?.1,
            _ => b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi(), SP)?.1,
        };
        let pred_op = if mode == 0 { PrimOp::Le } else { PrimOp::Lt };
        let bnd = if mode == 3 { tp[1] } else { rp[0] };
        let (_, cont) = b.emit_prim(tb, pred_op, &[next, bnd], fb(), SP)?;
        let next_bnd = if mode == 3 {
            b.emit_prim(tb, PrimOp::Add, &[tp[1], c1], fi(), SP)?.1
        } else {
            tp[1]
        };
        b.set_region_results(tb, &[cont, next, next_bnd])?;
        let (_, _) = b.emit_theta(root, tb, &[c0, rp[0]], &[fi(), fi()], SP)?;
    }

    // 6. Deep nested Gamma (depth > 4) inside ThetaBody -> rejected.
    let (tbd, tpd) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    let (_, dc1) = b.emit_const(tbd, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, dcond) = b.emit_prim(tbd, PrimOp::Lt, &[tpd[0], rp[0]], fb(), SP)?;
    let mut parent = tbd;
    for _ in 0..5 {
        let (bf, bfp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
        b.set_region_results(bf, &[bfp[0]])?;
        let (bt, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
        let (_, g) = b.emit_gamma(parent, dcond, &[tpd[0]], &[bf, bt], &[fi()], SP)?;
        if parent != tbd {
            b.set_region_results(parent, &[g[0]])?;
        }
        parent = bt;
    }
    b.set_region_results(parent, &[tpd[0]])?;
    let (_, dnext) = b.emit_prim(tbd, PrimOp::Add, &[tpd[0], dc1], fi(), SP)?;
    let (_, dlt) = b.emit_prim(tbd, PrimOp::Lt, &[dnext, rp[0]], fb(), SP)?;
    b.set_region_results(tbd, &[dlt, dnext])?;
    let (_, _) = b.emit_theta(root, tbd, &[c0], &[fi()], SP)?;

    b.set_region_results(root, &[t1[0]])?;
    b.add_function(fname, root, true, SP)?;
    let mut m = b.finish();
    let rep = unroll_counted_loops(&mut m, &LoopUnrollConfig::release())?;
    assert!(!rep.changed());
    assert_eq!(rep.loops_skipped, 6);
    Ok(())
}
