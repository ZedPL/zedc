//! Targeted guard and edge-case coverage tests for [`crate::small_array_sroa`],
//! `unroll`, and `flatmap`.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind,
    ZirError, ZirModule, ZirType,
};

use super::{flatten_replacements, sroa_small_arrays, sroa_small_arrays_validated};

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn finish_fn(mut b: ModuleBuilder, body: RegionId, name: &str) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let fid = b.add_function(interner.intern(name), body, true, sp())?;
    b.set_entry(fid);
    Ok(b.finish())
}

#[test]
fn covers_direct_helpers_unknown_array_and_cycle_flatten() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_bool())],
    )?;
    let mut cyc = FastHashMap::default();
    cyc.insert(ps[0], ps[1]);
    cyc.insert(ps[1], ps[0]);
    let flat = flatten_replacements(&cyc);
    assert_eq!(flat.len(), 2);
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, a0) = b.emit_prim(body, PrimOp::ArrayMake, &[ps[0]], EdgeFact::unknown(), sp())?;
    let (_, a1) = b.emit_prim(body, PrimOp::ArrayMake, &[c1], f_arr_int(), sp())?;
    let (_, cat) = b.emit_prim(
        body,
        PrimOp::ArrayConcat,
        &[a0, a1],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (_, g_bool) = b.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[a1, ps[1]],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (_, pair) = b.emit_prim(
        body,
        PrimOp::TupleMake,
        &[cat, g_bool],
        EdgeFact::unknown(),
        sp(),
    )?;
    b.set_region_results(body, &[pair])?;
    let mut m = finish_fn(b, body, "direct_cov")?;
    let rep = sroa_small_arrays_validated(&mut m);
    assert_eq!(rep.concats_unrolled, 1);
    Ok(())
}

#[test]
fn covers_unroll_rejection_guards_and_else_handle_mismatch() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c2) = b.emit_const(body, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, arr2) = b.emit_prim(body, PrimOp::ArrayMake, &[ps[0], c1], f_arr_int(), sp())?;
    let (_, arr5) = b.emit_prim(
        body,
        PrimOp::ArrayMake,
        &[c0, c1, c2, ps[0], c1],
        f_arr_int(),
        sp(),
    )?;

    // 1. Theta with non-Add step (Sub) and non-Lt/Gt cond (Eq)
    let (t1, p1) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, dec) = b.emit_prim(t1, PrimOp::Sub, &[p1[0], c1], f_int(), sp())?;
    let (_, eq) = b.emit_prim(t1, PrimOp::Eq, &[dec, c2], f_bool(), sp())?;
    b.set_region_results(t1, &[eq, dec])?;
    let (_, o1) = b.emit_theta(body, t1, &[c0], &[f_int()], sp())?;

    // 2. Theta with step != 1 (Add by 2)
    let (t2, p2) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, add2) = b.emit_prim(t2, PrimOp::Add, &[p2[0], c2], f_int(), sp())?;
    let (_, lt2) = b.emit_prim(t2, PrimOp::Lt, &[add2, c2], f_bool(), sp())?;
    b.set_region_results(t2, &[lt2, add2])?;
    let (_, o2) = b.emit_theta(body, t2, &[c0], &[f_int()], sp())?;

    // 3. Theta with ArrayGet on arr5 (len > 4) + Eq cond on arr2
    let (t3, p3) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, g5) = b.emit_prim(t3, PrimOp::ArrayGet, &[arr5, p3[0]], f_int(), sp())?;
    let (_, s3) = b.emit_prim(t3, PrimOp::Add, &[p3[1], g5], f_int(), sp())?;
    let (_, i3) = b.emit_prim(t3, PrimOp::Add, &[p3[0], c1], f_int(), sp())?;
    let (_, lt3) = b.emit_prim(t3, PrimOp::Lt, &[i3, c2], f_bool(), sp())?;
    b.set_region_results(t3, &[lt3, i3, s3])?;
    let (_, o3) = b.emit_theta(body, t3, &[c0, c0], &[f_int(), f_int()], sp())?;

    // 4. Theta with ElseHandle whose body is Add (not ArrayGet), and escaping arr2
    let (t4, p4) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    let (_, eadd) = b.emit_prim(eb, PrimOp::Add, &[ep[0], c1], f_int(), sp())?;
    b.set_region_results(eb, &[eadd])?;
    let (dh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_int()), ParamSpec::new(EdgeFact::unknown())],
    )?;
    b.set_region_results(dh, &[c0])?;
    let (_, _) = b.emit_else_handle(t4, eb, &[], Some(dh), &[p4[0]], &[f_int()], sp())?;
    let (_, i4) = b.emit_prim(t4, PrimOp::Add, &[p4[0], c1], f_int(), sp())?;
    let (_, lt4) = b.emit_prim(t4, PrimOp::Lt, &[i4, c2], f_bool(), sp())?;
    b.set_region_results(t4, &[lt4, i4])?;
    let (_, o4) = b.emit_theta(body, t4, &[c0], &[f_int()], sp())?;

    // 5. Theta with ArrayGet on unknown array param `ps[1]`
    let (t5, p5) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, gu) = b.emit_prim(t5, PrimOp::ArrayGet, &[ps[1], p5[0]], f_int(), sp())?;
    let (_, s5) = b.emit_prim(t5, PrimOp::Add, &[p5[1], gu], f_int(), sp())?;
    let (_, i5) = b.emit_prim(t5, PrimOp::Add, &[p5[0], c1], f_int(), sp())?;
    let (_, lt5) = b.emit_prim(t5, PrimOp::Lt, &[i5, c2], f_bool(), sp())?;
    b.set_region_results(t5, &[lt5, i5, s5])?;
    let (_, o5) = b.emit_theta(body, t5, &[c0, c0], &[f_int(), f_int()], sp())?;

    // 6. Theta with mismatched Lt bound (bound 99 != len 2) and non-Lt cond (Eq)
    let (_, c99) = b.emit_const(body, ConstVal::Int(Int::from(99)), f_int(), sp())?;
    let (t6, p6) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, g2) = b.emit_prim(t6, PrimOp::ArrayGet, &[arr2, p6[0]], f_int(), sp())?;
    let (_, s6) = b.emit_prim(t6, PrimOp::Add, &[p6[1], g2], f_int(), sp())?;
    let (_, i6) = b.emit_prim(t6, PrimOp::Add, &[p6[0], c1], f_int(), sp())?;
    let (_, lt6) = b.emit_prim(t6, PrimOp::Lt, &[i6, c99], f_bool(), sp())?;
    b.set_region_results(t6, &[lt6, i6, s6])?;
    let (_, o6) = b.emit_theta(body, t6, &[c0, c0], &[f_int(), f_int()], sp())?;

    // 7. Theta with Eq cond over arr2
    let (t7, p7) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, g7) = b.emit_prim(t7, PrimOp::ArrayGet, &[arr2, p7[0]], f_int(), sp())?;
    let (_, s7) = b.emit_prim(t7, PrimOp::Add, &[p7[1], g7], f_int(), sp())?;
    let (_, i7) = b.emit_prim(t7, PrimOp::Add, &[p7[0], c1], f_int(), sp())?;
    let (_, eq7) = b.emit_prim(t7, PrimOp::Eq, &[i7, c2], f_bool(), sp())?;
    b.set_region_results(t7, &[eq7, i7, s7])?;
    let (_, o7) = b.emit_theta(body, t7, &[c0, c0], &[f_int(), f_int()], sp())?;

    let (_, res) = b.emit_prim(
        body,
        PrimOp::TupleMake,
        &[o1[0], o2[0], o3[1], o4[0], o5[1], o6[1], o7[1], arr2, arr5],
        EdgeFact::unknown(),
        sp(),
    )?;
    b.set_region_results(body, &[res])?;
    let mut m = finish_fn(b, body, "unroll_guards")?;
    let rep = sroa_small_arrays(&mut m)?;
    assert_eq!(rep.theta_loops_unrolled, 0);
    Ok(())
}

#[test]
fn covers_flatmap_and_lambda_guards_and_const_body() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(f_int()), ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;

    // Lambda with Const node inside body -> exercises NodeKind::Const in beta-reduction
    let (lam_c, lcp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, k7) = b.emit_const(lam_c, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, larr) = b.emit_prim(lam_c, PrimOp::ArrayMake, &[lcp[0], k7], f_arr_int(), sp())?;
    b.set_region_results(lam_c, &[larr])?;
    let (_, lam_cv) = b.emit_lambda(body, lam_c, 1, 1, &[], EdgeFact::unknown(), sp())?;
    let (_, call_c) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[lam_cv, ps[0]],
        &[f_arr_int()],
        sp(),
    )?;

    // Lambda returning param directly (not NodeOutput)
    let (lam_p, lpp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lam_p, &[lpp[0]])?;
    let (_, lam_pv) = b.emit_lambda(body, lam_p, 1, 1, &[], EdgeFact::unknown(), sp())?;
    let (_, call_p) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[lam_pv, ps[0]],
        &[f_int()],
        sp(),
    )?;

    // Lambda returning Add (not ArrayMake)
    let (lam_a, lap) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, ladd) = b.emit_prim(lam_a, PrimOp::Add, &[lap[0], c1], f_int(), sp())?;
    b.set_region_results(lam_a, &[ladd])?;
    let (_, lam_av) = b.emit_lambda(body, lam_a, 1, 1, &[], EdgeFact::unknown(), sp())?;
    let (_, call_a) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[lam_av, ps[0]],
        &[f_int()],
        sp(),
    )?;

    // Indirect call to non-Lambda param and non-Lambda node
    let (_, call_u1) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[ps[1], ps[0]],
        &[EdgeFact::unknown()],
        sp(),
    )?;
    let (_, call_u2) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[c0, ps[0]],
        &[EdgeFact::unknown()],
        sp(),
    )?;

    // Theta with SeqMake acc where next_acc is param (not NodeOutput), non-SeqConcat,
    // swapped SeqConcat, and SeqConcat with param rhs / non-ArrayMake rhs
    let (_, s1) = b.emit_prim(body, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (_, s2) = b.emit_prim(body, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (_, s3) = b.emit_prim(body, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (_, s4) = b.emit_prim(body, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (th, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_arr_int()),
        ],
    )?;
    let (_, ni) = b.emit_prim(th, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, ap) = b.emit_prim(th, PrimOp::ArrayPush, &[tp[2], tp[0]], f_arr_int(), sp())?;
    let (_, sw) = b.emit_prim(th, PrimOp::SeqConcat, &[ps[1], tp[3]], f_arr_int(), sp())?;
    let (_, tup) = b.emit_prim(th, PrimOp::TupleMake, &[tp[0]], EdgeFact::unknown(), sp())?;
    let (_, bad_rhs) = b.emit_prim(th, PrimOp::SeqConcat, &[tp[4], tup], f_arr_int(), sp())?;
    let (_, cond) = b.emit_prim(th, PrimOp::Lt, &[ni, ps[0]], f_bool(), sp())?;
    b.set_region_results(th, &[cond, ni, tp[1], ap, sw, bad_rhs])?;
    let (_, to) = b.emit_theta(
        body,
        th,
        &[c0, s1, s2, s3, s4],
        &[f_int(), f_arr_int(), f_arr_int(), f_arr_int(), f_arr_int()],
        sp(),
    )?;

    let (_, res) = b.emit_prim(
        body,
        PrimOp::TupleMake,
        &[
            call_c[0], call_p[0], call_a[0], call_u1[0], call_u2[0], to[1], to[2], to[3], to[4],
        ],
        EdgeFact::unknown(),
        sp(),
    )?;
    b.set_region_results(body, &[res])?;
    let mut m = finish_fn(b, body, "fm_guards")?;
    let rep = sroa_small_arrays_validated(&mut m);
    assert_eq!(rep.lambdas_inlined, 1);
    assert_eq!(rep.concats_unrolled, 0);
    Ok(())
}

#[test]
fn covers_gamma_in_theta_and_lambda_and_param_rhs_guards() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_arr_int()),
        ],
    )?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c2) = b.emit_const(body, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, arr2) = b.emit_prim(body, PrimOp::ArrayMake, &[ps[0], c1], f_arr_int(), sp())?;

    // Theta with param next_idx + param cond -> hits match_inc_by_one / match_lt_bound else
    let (tp_r, tpp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    b.set_region_results(tp_r, &[ps[1], tpp[0]])?;
    let (_, to_p) = b.emit_theta(body, tp_r, &[c0], &[f_int()], sp())?;

    // Theta containing Gamma + ElseHandle with 2 nodes + SeqConcat with param rhs
    let (_, seq0) = b.emit_prim(body, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (tg, tgp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br0, &[c0])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br1, &[c1])?;
    let (_, _) = b.emit_gamma(tg, ps[1], &[], &[br0, br1], &[f_int()], sp())?;
    let (eb2, ep2) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    let (_, e1) = b.emit_prim(eb2, PrimOp::Add, &[ep2[0], c1], f_int(), sp())?;
    let (_, e2) = b.emit_prim(eb2, PrimOp::Add, &[e1, c1], f_int(), sp())?;
    b.set_region_results(eb2, &[e2])?;
    let (dh2, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_int()), ParamSpec::new(EdgeFact::unknown())],
    )?;
    b.set_region_results(dh2, &[c0])?;
    let (_, _) = b.emit_else_handle(tg, eb2, &[], Some(dh2), &[tgp[0]], &[f_int()], sp())?;
    let (_, sc_param) = b.emit_prim(tg, PrimOp::SeqConcat, &[tgp[1], ps[2]], f_arr_int(), sp())?;
    let (_, ni) = b.emit_prim(tg, PrimOp::Add, &[tgp[0], c1], f_int(), sp())?;
    let (_, lt) = b.emit_prim(tg, PrimOp::Lt, &[ni, c2], f_bool(), sp())?;
    b.set_region_results(tg, &[lt, ni, sc_param])?;
    let (_, to_g) = b.emit_theta(body, tg, &[c0, seq0], &[f_int(), f_arr_int()], sp())?;

    // Lambda containing a Gamma -> hits non-const/prim node rejection in match_small_array_lambda
    let (lg, lgp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (lb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(lb0, &[lgp[0]])?;
    let (lb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(lb1, &[c1])?;
    let (_, lgo) = b.emit_gamma(lg, ps[1], &[], &[lb0, lb1], &[f_int()], sp())?;
    let (_, lga) = b.emit_prim(lg, PrimOp::ArrayMake, &[lgo[0]], f_arr_int(), sp())?;
    b.set_region_results(lg, &[lga])?;
    let (_, lgv) = b.emit_lambda(body, lg, 1, 1, &[], EdgeFact::unknown(), sp())?;
    let (_, call_lg) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[lgv, ps[0]],
        &[f_arr_int()],
        sp(),
    )?;

    // Lambda with > 16 nodes -> hits MAX_LAMBDA_BODY_NODES rejection
    let (lbig, lbp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let mut acc = lbp[0];
    for _ in 0..17 {
        let (_, nx) = b.emit_prim(lbig, PrimOp::Add, &[acc, c1], f_int(), sp())?;
        acc = nx;
    }
    let (_, lba) = b.emit_prim(lbig, PrimOp::ArrayMake, &[acc], f_arr_int(), sp())?;
    b.set_region_results(lbig, &[lba])?;
    let (_, lbv) = b.emit_lambda(body, lbig, 1, 1, &[], EdgeFact::unknown(), sp())?;
    let (_, call_lb) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[lbv, ps[0]],
        &[f_arr_int()],
        sp(),
    )?;

    // Apply(Indirect) with 2 outputs -> hits &[out_vid] rejection
    let (l2, l2p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(l2, &[l2p[0], l2p[0]])?;
    let (_, l2v) = b.emit_lambda(body, l2, 1, 2, &[], EdgeFact::unknown(), sp())?;
    let (_, call_l2) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[l2v, ps[0]],
        &[f_int(), f_int()],
        sp(),
    )?;

    let (_, res) = b.emit_prim(
        body,
        PrimOp::TupleMake,
        &[to_p[0], to_g[1], call_lg[0], call_lb[0], call_l2[0], arr2],
        EdgeFact::unknown(),
        sp(),
    )?;
    b.set_region_results(body, &[res])?;
    let mut m = finish_fn(b, body, "extra_guards")?;
    let rep = sroa_small_arrays_validated(&mut m);
    assert!(!rep.changed());
    Ok(())
}

#[test]
fn covers_crypto_flatmap_repr_conflict_and_large_theta_guards()
-> Result<(), Box<dyn std::error::Error>> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, arr1) = b.emit_prim(body, PrimOp::ArrayMake, &[ps[0]], f_arr_int(), sp())?;
    // ArrayConcat with repr_conflict (Array input, Int output) -> hits unroll.rs repr_conflict
    let (_, bad_cat) = b.emit_prim(body, PrimOp::ArrayConcat, &[ps[1], arr1], f_int(), sp())?;
    // Theta with > MAX_THETA_BODY_NODES -> hits unroll.rs size guard
    let (tbig, tbp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let mut cur = tbp[0];
    for _ in 0..17 {
        let (_, nx) = b.emit_prim(tbig, PrimOp::Add, &[cur, c1], f_int(), sp())?;
        cur = nx;
    }
    let (_, lt) = b.emit_prim(tbig, PrimOp::Lt, &[cur, c1], f_bool(), sp())?;
    b.set_region_results(tbig, &[lt, cur])?;
    let (_, to_big) = b.emit_theta(body, tbig, &[c0], &[f_int()], sp())?;
    // Flatmap Theta + small-array Lambda tested under in_crypto=true -> hits flatmap.rs crypto guards
    let (_, s0) = b.emit_prim(body, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (tc, tcp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_arr_int())])?;
    let (_, bfalse) = b.emit_const(tc, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, sc) = b.emit_prim(tc, PrimOp::SeqConcat, &[tcp[0], arr1], f_arr_int(), sp())?;
    b.set_region_results(tc, &[bfalse, sc])?;
    let (_, to_cs) = b.emit_theta(body, tc, &[s0], &[f_arr_int()], sp())?;
    let (lc, lcp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, lca) = b.emit_prim(lc, PrimOp::ArrayMake, &[lcp[0]], f_arr_int(), sp())?;
    b.set_region_results(lc, &[lca])?;
    let (_, lcv) = b.emit_lambda(body, lc, 1, 1, &[], EdgeFact::unknown(), sp())?;
    let (_, lco) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[lcv, ps[0]],
        &[f_arr_int()],
        sp(),
    )?;
    let (_, out) = b.emit_prim(
        body,
        PrimOp::TupleMake,
        &[bad_cat, to_big[0], to_cs[0], lco[0], arr1],
        EdgeFact::unknown(),
        sp(),
    )?;
    b.set_region_results(body, &[out])?;
    let mut m = finish_fn(b, body, "crypto_and_size_guards")?;
    let mut rep = super::SmallArraySroaReport::default();
    let all_crypto = vec![true; m.regions.len()];
    let mut ucid = None;
    super::flatmap::promote_flatmap_seq_thetas_in_region(&mut m, body, &all_crypto, &mut rep);
    super::flatmap::beta_reduce_small_array_lambdas_in_region(
        &mut m,
        body,
        &all_crypto,
        &mut ucid,
        &mut rep,
    );
    assert!(!rep.changed());
    let _ = sroa_small_arrays_validated(&mut m);
    Ok(())
}
