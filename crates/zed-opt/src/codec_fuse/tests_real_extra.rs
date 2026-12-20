//! Additional targeted coverage tests for `fold_norm`, `inline_stage`, and `scan_real`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirType,
};

use crate::codec_fuse::cert::CarrierKind;
use crate::codec_fuse::fold_norm::normalize_array_fold_concat;
use crate::codec_fuse::scan_real::{extract_consumer_branch_theta, str_ascii_codepoint_elem};
use crate::codec_fuse::{CodecFuseConfig, fuse_codec_pipelines};

const SP: Span = Span::synthetic();
fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn fbytes() -> EdgeFact {
    EdgeFact::typed(ZirType::Bytes)
}
fn fstr() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}
fn farr(elem: ZirType) -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(elem)))
}

#[test]
fn fold_norm_lambda_wraparound_const_mod_and_demote_param_arity()
-> Result<(), Box<dyn std::error::Error>> {
    use crate::codec_fuse::cert::CarrierKind;
    use crate::codec_fuse::fold_norm::is_concat_lambda;
    use crate::codec_fuse::inline_stage::demote_dead_else_to_gamma;
    use crate::codec_fuse::scan_real::str_ascii_codepoint_elem;

    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let a_oob = interner.intern("oob");
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (c0_n, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c26) = b.emit_const(mr, ConstVal::Int(Int::from(26)), fi(), SP)?;
    let (cond_n, _) = b.emit_prim(mr, PrimOp::Lt, &[c0, mp[0]], fb(), SP)?;

    // 0-param and 2-param ElseHandle handlers for demote_dead_else_to_gamma
    let (eb0, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb0, &[c0])?;
    let (eh0, _) = b.create_region(RegionKind::ElseHandler, &[])?;
    b.set_region_results(eh0, &[c1])?;
    let (el0_n, _) = b.emit_else_handle(
        mr,
        eb0,
        &[ElseArm {
            atom: a_oob,
            handler: eh0,
        }],
        None,
        &[],
        &[fi()],
        SP,
    )?;
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb2, &[c0])?;
    let (eh2, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    b.set_region_results(eh2, &[c1])?;
    let (el2_n, _) = b.emit_else_handle(
        mr,
        eb2,
        &[ElseArm {
            atom: a_oob,
            handler: eh2,
        }],
        None,
        &[],
        &[fi()],
        SP,
    )?;

    // Wrong-arity lambda and wrong-op lambda for is_concat_lambda
    let (l1_b, l1_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(fi())])?;
    b.set_region_results(l1_b, &[l1_p[0]])?;
    let (lam_1p, _) = b.emit_lambda(mr, l1_b, 1, 1, &[], EdgeFact::default(), SP)?;
    let (l2_b, l2_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, sub_r) = b.emit_prim(l2_b, PrimOp::Sub, &[l2_p[0], l2_p[1]], fi(), SP)?;
    b.set_region_results(l2_b, &[sub_r])?;
    let (lam_sub, _) = b.emit_lambda(mr, l2_b, 2, 1, &[], EdgeFact::default(), SP)?;

    // Theta with direct-const wraparound (c26), non-const wraparound (mp[0]), and non-Gamma backedge
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, inc0) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi(), SP)?;
    let (_, eq0) = b.emit_prim(tb, PrimOp::Eq, &[inc0, c26], fb(), SP)?;
    let (rf0, rfp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    b.set_region_results(rf0, &[rfp0[0]])?;
    let (rt0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    let (_, rz0) = b.emit_const(rt0, ConstVal::Int(Int::from(0)), fi(), SP)?;
    b.set_region_results(rt0, &[rz0])?;
    let (_, rn0) = b.emit_gamma(tb, eq0, &[inc0], &[rf0, rt0], &[fi()], SP)?;

    let (_, inc1) = b.emit_prim(tb, PrimOp::Add, &[tp[1], c1], fi(), SP)?;
    let (_, eq1) = b.emit_prim(tb, PrimOp::Eq, &[inc1, mp[0]], fb(), SP)?;
    let (rf1, rfp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    b.set_region_results(rf1, &[rfp1[0]])?;
    let (rt1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    let (_, rz1) = b.emit_const(rt1, ConstVal::Int(Int::from(0)), fi(), SP)?;
    b.set_region_results(rt1, &[rz1])?;
    let (_, rn1) = b.emit_gamma(tb, eq1, &[inc1], &[rf1, rt1], &[fi()], SP)?;

    let (_, inc2) = b.emit_prim(tb, PrimOp::Add, &[tp[2], c1], fi(), SP)?;
    let (_, sc0) = b.emit_prim(tb, PrimOp::StrFromCodepoint, &[tp[0]], fstr(), SP)?;
    let (_, sc1) = b.emit_prim(tb, PrimOp::StrFromCodepoint, &[tp[1]], fstr(), SP)?;
    let (_, sc2) = b.emit_prim(tb, PrimOp::StrFromCodepoint, &[tp[2]], fstr(), SP)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[inc2, mp[0]], fb(), SP)?;
    b.set_region_results(tb, &[cont, rn0[0], rn1[0], inc2])?;
    let (_, _) = b.emit_theta(mr, tb, &[c0, c0, c0], &[fi(), fi(), fi()], SP)?;
    b.set_region_results(mr, &[c0])?;
    b.add_function(f_main, mr, true, SP)?;
    let mut m = b.finish();

    assert!(str_ascii_codepoint_elem(&m, sc0).is_some());
    assert!(str_ascii_codepoint_elem(&m, sc1).is_none());
    assert!(str_ascii_codepoint_elem(&m, sc2).is_none());
    assert!(!is_concat_lambda(&m, c0_n, CarrierKind::Bytes));
    assert!(!is_concat_lambda(&m, lam_1p, CarrierKind::Bytes));
    assert!(!is_concat_lambda(&m, lam_sub, CarrierKind::Bytes));
    demote_dead_else_to_gamma(&mut m, el2_n, Some(cond_n));
    demote_dead_else_to_gamma(&mut m, el0_n, Some(cond_n));
    Ok(())
}

#[test]
fn scan_real_bounds_extract_and_fold_norm_rejections() -> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let a_oob = interner.intern("oob");
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(fi()), ParamSpec::new(fbytes())],
    )?;
    let (_, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c127) = b.emit_const(mr, ConstVal::Int(Int::from(127)), fi(), SP)?;
    let (_, cbool) = b.emit_const(mr, ConstVal::Bool(true), fb(), SP)?;

    // EdgeFact with Domain::interval(0..=100), BitAnd both orders, Sub (unsupported), and depth > 6
    let mut iv_ef = fi();
    iv_ef.domain = Some(DomainSummary {
        interval: Some(IntInterval {
            lo: Some(Int::from(0)),
            hi: Some(Int::from(100)),
        }),
        ..DomainSummary::default()
    });
    let (_, iv_v) = b.emit_prim(mr, PrimOp::Add, &[mp[0], c0], iv_ef, SP)?;
    let (_, s_iv) = b.emit_prim(mr, PrimOp::StrFromCodepoint, &[iv_v], fstr(), SP)?;
    let (_, ba_r) = b.emit_prim(mr, PrimOp::BitAnd, &[mp[0], c127], fi(), SP)?;
    let (_, s_bar) = b.emit_prim(mr, PrimOp::StrFromCodepoint, &[ba_r], fstr(), SP)?;
    let (_, ba_l) = b.emit_prim(mr, PrimOp::BitAnd, &[c127, mp[0]], fi(), SP)?;
    let (_, s_bal) = b.emit_prim(mr, PrimOp::StrFromCodepoint, &[ba_l], fstr(), SP)?;
    let (_, sub_v) = b.emit_prim(mr, PrimOp::Sub, &[mp[0], c1], fi(), SP)?;
    let (_, s_sub) = b.emit_prim(mr, PrimOp::StrFromCodepoint, &[sub_v], fstr(), SP)?;
    let (_, s_bool) = b.emit_prim(mr, PrimOp::StrFromCodepoint, &[cbool], fstr(), SP)?;
    let mut deep = c1;
    for _ in 0..8 {
        deep = b.emit_prim(mr, PrimOp::Add, &[deep, c1], fi(), SP)?.1;
    }
    let (_, s_deep) = b.emit_prim(mr, PrimOp::StrFromCodepoint, &[deep], fstr(), SP)?;

    // Theta with non-ArrayPush use of Array (rejects fold_norm verify_array_push_only)
    let (_, arr0) = b.emit_prim(mr, PrimOp::ArrayMake, &[], farr(ZirType::Bytes), SP)?;
    let (atb, atp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(farr(ZirType::Bytes))],
    )?;
    let (_, alen) = b.emit_prim(atb, PrimOp::ArrayLen, &[atp[0]], fi(), SP)?;
    let (_, alt) = b.emit_prim(atb, PrimOp::Lt, &[alen, c1], fb(), SP)?;
    b.set_region_results(atb, &[alt, atp[0]])?;
    let (_, _ato) = b.emit_theta(mr, atb, &[arr0], &[farr(ZirType::Bytes)], SP)?;

    // Consumer branch with Const + duplicate Len / duplicate Theta (tests extract_consumer_branch_theta)
    let (tb_dup_len, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _k) = b.emit_const(tb_dup_len, ConstVal::Int(Int::from(7)), fi(), SP)?;
    let (_, _l1) = b.emit_prim(tb_dup_len, PrimOp::BytesLen, &[mp[1]], fi(), SP)?;
    let (_, _l2) = b.emit_prim(tb_dup_len, PrimOp::BytesLen, &[mp[1]], fi(), SP)?;
    b.set_region_results(tb_dup_len, &[c0])?;

    let (tb_dup_th, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (dt1, dp1) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    b.set_region_results(dt1, &[cbool, dp1[0]])?;
    let (dt2, dp2) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    b.set_region_results(dt2, &[cbool, dp2[0]])?;
    let (_, _) = b.emit_theta(tb_dup_th, dt1, &[c0], &[fi()], SP)?;
    let (_, _) = b.emit_theta(tb_dup_th, dt2, &[c0], &[fi()], SP)?;
    b.set_region_results(tb_dup_th, &[c0])?;

    // Duplicate ElseHandle BytesGet inside ThetaBody (tests find_single_elem_get_or_else duplicate)
    let (eb_bad, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, _g1) = b.emit_prim(eb_bad, PrimOp::BytesGet, &[mp[1], c0], fi(), SP)?;
    let (_, g2) = b.emit_prim(eb_bad, PrimOp::BytesGet, &[mp[1], c0], fi(), SP)?;
    b.set_region_results(eb_bad, &[g2])?;
    let (eh_b, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    b.set_region_results(eh_b, &[c0])?;
    let (tb_eg, tbp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    let (ni_n, ni_v) = b.emit_prim(tb_eg, PrimOp::Add, &[tbp[0], c1], fi(), SP)?;
    let (_, _) = b.emit_else_handle(
        tb_eg,
        eb_bad,
        &[ElseArm {
            atom: a_oob,
            handler: eh_b,
        }],
        None,
        &[],
        &[fi()],
        SP,
    )?;
    b.set_region_results(tb_eg, &[cbool, ni_v])?;
    let (_, _) = b.emit_theta(mr, tb_eg, &[c0], &[fi()], SP)?;

    b.set_region_results(mr, &[c0])?;
    b.add_function(f_main, mr, true, SP)?;
    let mut m = b.finish();

    assert!(str_ascii_codepoint_elem(&m, s_iv).is_some());
    assert!(str_ascii_codepoint_elem(&m, s_bar).is_some());
    assert!(str_ascii_codepoint_elem(&m, s_bal).is_some());
    assert!(str_ascii_codepoint_elem(&m, s_sub).is_none());
    assert!(str_ascii_codepoint_elem(&m, s_bool).is_none());
    assert!(str_ascii_codepoint_elem(&m, s_deep).is_none());
    assert!(extract_consumer_branch_theta(&m, tb_dup_len, mp[1], CarrierKind::Bytes).is_none());
    assert!(extract_consumer_branch_theta(&m, tb_dup_th, mp[1], CarrierKind::Bytes).is_none());
    assert!(
        super::scan::find_single_elem_get(&m, tb_eg, mp[1], tbp[0], ni_n, CarrierKind::Bytes)
            .is_none()
    );
    assert!(normalize_array_fold_concat(&mut m, mr, false).is_none());
    use crate::codec_fuse::fold_norm::find_concat_step_node;
    assert!(find_concat_step_node(&m, atb, CarrierKind::Bytes).is_none());
    Ok(())
}

#[test]
fn unroll_undo_collapses_unrolled_pipeline_and_reconciles_else() -> Result<(), Box<dyn Error>> {
    use crate::codec_fuse::scan_real::collect_else_atom_sequence;
    use crate::codec_fuse::unroll_undo::{
        collapse_unrolled_thetas_in_func, reconcile_unrolled_else_atoms,
    };
    use crate::loop_nest_opt::unroll_inner_counted_thetas;
    use zed_zir::FuncId;

    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let a_oob = interner.intern("outOfBounds");
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fbytes())])?;
    let (_, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, dlen) = b.emit_prim(mr, PrimOp::BytesLen, &[mp[0]], fi(), SP)?;
    let (_, pcond) = b.emit_prim(mr, PrimOp::Lt, &[c0, dlen], fb(), SP)?;
    let (_, b0) = b.emit_prim(mr, PrimOp::BytesMake, &[], fbytes(), SP)?;
    let (pf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(pf, &[b0])?;
    let (pt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fbytes())],
    )?;
    let (peb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, pbyte) = b.emit_prim(peb, PrimOp::BytesGet, &[mp[0], ptp[0]], fi(), SP)?;
    b.set_region_results(peb, &[pbyte])?;
    let (peh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    b.set_region_results(peh, &[c0])?;
    let (_, pgot) = b.emit_else_handle(
        ptb,
        peb,
        &[ElseArm {
            atom: a_oob,
            handler: peh,
        }],
        None,
        &[],
        &[fi()],
        SP,
    )?;
    let (_, pchunk) = b.emit_prim(ptb, PrimOp::BytesMake, &[pgot[0]], fbytes(), SP)?;
    let (_, pout) = b.emit_prim(ptb, PrimOp::BytesConcat, &[ptp[1], pchunk], fbytes(), SP)?;
    let (_, pni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], c1], fi(), SP)?;
    let (_, pgo) = b.emit_prim(ptb, PrimOp::Lt, &[pni, dlen], fb(), SP)?;
    b.set_region_results(ptb, &[pgo, pni, pout])?;
    let (_, pto) = b.emit_theta(pt, ptb, &[c0, b0], &[fi(), fbytes()], SP)?;
    b.set_region_results(pt, &[pto[1]])?;
    let (_, prod_g) = b.emit_gamma(mr, pcond, &[], &[pf, pt], &[fbytes()], SP)?;
    let buf = prod_g[0];

    let (_, blen) = b.emit_prim(mr, PrimOp::BytesLen, &[buf], fi(), SP)?;
    let (_, ccond) = b.emit_prim(mr, PrimOp::Lt, &[c0, blen], fb(), SP)?;
    let (cf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(cf, &[c0])?;
    let (ct, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (ctb, ctp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (ceb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, cbyte) = b.emit_prim(ceb, PrimOp::BytesGet, &[buf, ctp[0]], fi(), SP)?;
    b.set_region_results(ceb, &[cbyte])?;
    let (ceh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    b.set_region_results(ceh, &[c0])?;
    let (_, cgot) = b.emit_else_handle(
        ctb,
        ceb,
        &[ElseArm {
            atom: a_oob,
            handler: ceh,
        }],
        None,
        &[],
        &[fi()],
        SP,
    )?;
    let (_, nacc) = b.emit_prim(ctb, PrimOp::Add, &[ctp[1], cgot[0]], fi(), SP)?;
    let (_, cni) = b.emit_prim(ctb, PrimOp::Add, &[ctp[0], c1], fi(), SP)?;
    let (_, cgo) = b.emit_prim(ctb, PrimOp::Lt, &[cni, blen], fb(), SP)?;
    b.set_region_results(ctb, &[cgo, cni, nacc])?;
    let (_, cto) = b.emit_theta(ct, ctb, &[c0, c0], &[fi(), fi()], SP)?;
    b.set_region_results(ct, &[cto[1]])?;
    let (_, cons_g) = b.emit_gamma(mr, ccond, &[], &[cf, ct], &[fi()], SP)?;
    b.set_region_results(mr, &[cons_g[0]])?;
    b.add_function(f_main, mr, true, SP)?;
    let mut m = b.finish();

    assert_eq!(collapse_unrolled_thetas_in_func(&mut m, FuncId(999)), 0);
    assert_eq!(collapse_unrolled_thetas_in_func(&mut m, FuncId(0)), 0);
    assert!(unroll_inner_counted_thetas(&mut m)? >= 2);
    let pre_else =
        collect_else_atom_sequence(&m, m.funcs.get(FuncId(0)).ok_or("missing func")?.body);
    assert!(pre_else.len() >= 12);

    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::default())?;
    assert!(res.report.stages_fused >= 1);
    assert!(res.report.buffers_eliminated >= 1);
    let post_else =
        collect_else_atom_sequence(&m, m.funcs.get(FuncId(0)).ok_or("missing func")?.body);
    assert_eq!(post_else, pre_else);

    let root = m.funcs.get(FuncId(0)).ok_or("missing func")?.body;
    assert!(reconcile_unrolled_else_atoms(&mut m, root, &post_else));
    let mut extended = post_else.clone();
    extended.push(a_oob);
    assert!(reconcile_unrolled_else_atoms(&mut m, root, &extended));
    assert!(!reconcile_unrolled_else_atoms(&mut m, root, &[]));
    Ok(())
}

#[test]
fn unroll_undo_rejects_malformed_gammas() -> Result<(), Box<dyn Error>> {
    use crate::codec_fuse::unroll_undo::collapse_unrolled_thetas_in_func;
    use zed_zir::FuncId;

    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c3) = b.emit_const(mr, ConstVal::Int(Int::from(3)), fi(), SP)?;
    let (_, gt) = b.emit_prim(mr, PrimOp::Gt, &[mp[0], c3], fb(), SP)?;
    let (_, lm3) = b.emit_prim(mr, PrimOp::Sub, &[mp[0], c3], fi(), SP)?;
    let (_, lt) = b.emit_prim(mr, PrimOp::Lt, &[c0, lm3], fb(), SP)?;
    let (_, bad_and) = b.emit_prim(mr, PrimOp::And, &[gt, gt], fb(), SP)?;
    let (_, ok_and) = b.emit_prim(mr, PrimOp::And, &[gt, lt], fb(), SP)?;

    // 1. Non-And cond
    let (b1a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b1a, &[c0])?;
    let (b1b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b1b, &[c0])?;
    let _ = b.emit_gamma(mr, gt, &[], &[b1a, b1b], &[fi()], SP)?;

    // 2. And(Gt, Gt)
    let (b2a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b2a, &[c0])?;
    let (b2b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b2b, &[c0])?;
    let _ = b.emit_gamma(mr, bad_and, &[], &[b2a, b2b], &[fi()], SP)?;

    // 3. ok_and but br_scalar has non-Theta node
    let (b3a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, k3) = b.emit_const(b3a, ConstVal::Int(Int::from(9)), fi(), SP)?;
    b.set_region_results(b3a, &[k3])?;
    let (b3b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b3b, &[c0])?;
    let _ = b.emit_gamma(mr, ok_and, &[], &[b3a, b3b], &[fi()], SP)?;

    // 4. ok_and, br_scalar has Theta, br_quad has wrong node count
    let (b4a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb4, tp4) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    b.set_region_results(tb4, &[gt, tp4[0]])?;
    let (_, to4) = b.emit_theta(b4a, tb4, &[c0], &[fi()], SP)?;
    b.set_region_results(b4a, &[to4[0]])?;
    let (b4b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b4b, &[c0])?;
    let _ = b.emit_gamma(mr, ok_and, &[], &[b4a, b4b], &[fi()], SP)?;

    // 5. ok_and, br_scalar has Theta, br_quad has 3 nodes but wrong 2nd/3rd
    let (b5a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb5, tp5) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    b.set_region_results(tb5, &[gt, tp5[0]])?;
    let (_, to5) = b.emit_theta(b5a, tb5, &[c0], &[fi()], SP)?;
    b.set_region_results(b5a, &[to5[0]])?;
    let (b5b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb5q, tp5q) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    b.set_region_results(tb5q, &[gt, tp5q[0]])?;
    let (_, to5q) = b.emit_theta(b5b, tb5q, &[c0], &[fi()], SP)?;
    let (_, cmp5) = b.emit_prim(b5b, PrimOp::Lt, &[to5q[0], mp[0]], fb(), SP)?;
    let (_, add5) = b.emit_prim(b5b, PrimOp::Add, &[to5q[0], c0], fi(), SP)?;
    let _ = cmp5;
    b.set_region_results(b5b, &[add5])?;
    let _ = b.emit_gamma(mr, ok_and, &[], &[b5a, b5b], &[fi()], SP)?;
    // 6. 3-branch Gamma, 7. empty br_scalar, 8. mismatched br_scalar result
    let (b6a, b6b, b6c) = (
        b.create_region(RegionKind::GammaBranch, &[])?.0,
        b.create_region(RegionKind::GammaBranch, &[])?.0,
        b.create_region(RegionKind::GammaBranch, &[])?.0,
    );
    for r in [b6a, b6b, b6c] {
        b.set_region_results(r, &[c0])?;
    }
    let _ = b.emit_gamma(mr, ok_and, &[], &[b6a, b6b, b6c], &[fi()], SP)?;
    let _ = b.emit_gamma(mr, ok_and, &[], &[b6a, b6b], &[fi()], SP)?;
    let (b8a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb8, tp8) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    b.set_region_results(tb8, &[gt, tp8[0]])?;
    let _ = b.emit_theta(b8a, tb8, &[c0], &[fi()], SP)?;
    b.set_region_results(b8a, &[c0])?;
    let _ = b.emit_gamma(mr, ok_and, &[], &[b8a, b6b], &[fi()], SP)?;
    // 9. br_quad with 2nd node Add (not Lt); 10. br_quad with 3-branch tail Gamma
    let (b9b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb9, tp9) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    b.set_region_results(tb9, &[gt, tp9[0]])?;
    let (_, to9) = b.emit_theta(b9b, tb9, &[c0], &[fi()], SP)?;
    let (_, n9) = b.emit_prim(b9b, PrimOp::Add, &[to9[0], c0], fi(), SP)?;
    let _ = b.emit_prim(b9b, PrimOp::Add, &[n9, c0], fi(), SP)?;
    b.set_region_results(b9b, &[to9[0]])?;
    let _ = b.emit_gamma(mr, ok_and, &[], &[b5a, b9b], &[fi()], SP)?;
    let (b10b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb10, tp10) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    b.set_region_results(tb10, &[gt, tp10[0]])?;
    let (_, to10) = b.emit_theta(b10b, tb10, &[c0], &[fi()], SP)?;
    let (_, lt10) = b.emit_prim(b10b, PrimOp::Lt, &[to10[0], mp[0]], fb(), SP)?;
    let (_, g10) = b.emit_gamma(b10b, lt10, &[], &[b6a, b6b, b6c], &[fi()], SP)?;
    b.set_region_results(b10b, &[g10[0]])?;
    let _ = b.emit_gamma(mr, ok_and, &[], &[b5a, b10b], &[fi()], SP)?;

    b.set_region_results(mr, &[c0])?;
    b.add_function(f_main, mr, true, SP)?;
    let mut m = b.finish();
    assert_eq!(collapse_unrolled_thetas_in_func(&mut m, FuncId(0)), 0);
    Ok(())
}
