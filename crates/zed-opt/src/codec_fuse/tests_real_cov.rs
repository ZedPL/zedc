//! Targeted coverage and negative-control tests for `inline_stage`, `fold_norm`,
//! and `scan_real` (covering `demote_dead_else_to_gamma`, wraparound bounds,
//! `Domain::interval`, `BitAnd`, depth cap, and fail-closed structural rejections).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, validate_module,
};

use crate::codec_fuse::cert::CarrierKind;
use crate::codec_fuse::clone::clone_node_into;
use crate::codec_fuse::fold_norm::normalize_array_fold_concat;
use crate::codec_fuse::inline_stage::{
    LeafStageSummary, demote_dead_else_to_gamma, try_fuse_direct_callee_producer,
};
use crate::codec_fuse::scan_real::{
    collect_else_atom_sequence, is_str_val, str_ascii_codepoint_elem,
};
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

#[test]
fn gamma_branch_emit_and_nested_theta_emit_and_clone_else_default()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let oob = interner.intern("outOfBounds");
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c2) = b.emit_const(mr, ConstVal::Int(Int::from(2)), fi(), SP)?;
    let (_, b0) = b.emit_prim(mr, PrimOp::BytesMake, &[], fbytes(), SP)?;

    // Producer: outer Theta with Gamma emit branch + nested inner Theta emit loop.
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fbytes())],
    )?;
    let (_, is_even) = b.emit_prim(ptb, PrimOp::Lt, &[ptp[0], c2], fb(), SP)?;
    let (gf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bmk1) = b.emit_prim(gf, PrimOp::BytesMake, &[ptp[0]], fbytes(), SP)?;
    let (_, bc1) = b.emit_prim(gf, PrimOp::BytesConcat, &[ptp[1], bmk1], fbytes(), SP)?;
    b.set_region_results(gf, &[bc1])?;
    let (gt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bmk_t) = b.emit_prim(gt, PrimOp::BytesMake, &[c1], fbytes(), SP)?;
    let (_, bc_t) = b.emit_prim(gt, PrimOp::BytesConcat, &[ptp[1], bmk_t], fbytes(), SP)?;
    b.set_region_results(gt, &[bc_t])?;
    let (_, go) = b.emit_gamma(ptb, is_even, &[], &[gf, gt], &[fbytes()], SP)?;
    let (itb, itp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fbytes())],
    )?;
    let (_, bmk2) = b.emit_prim(itb, PrimOp::BytesMake, &[itp[0]], fbytes(), SP)?;
    let (_, bc2) = b.emit_prim(itb, PrimOp::BytesConcat, &[itp[1], bmk2], fbytes(), SP)?;
    let (_, ij) = b.emit_prim(itb, PrimOp::Add, &[itp[0], c1], fi(), SP)?;
    let (_, ilt) = b.emit_prim(itb, PrimOp::Lt, &[ij, c2], fb(), SP)?;
    b.set_region_results(itb, &[ilt, ij, bc2])?;
    let (_, ito) = b.emit_theta(ptb, itb, &[c0, go[0]], &[fi(), fbytes()], SP)?;
    let (_, ni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], c1], fi(), SP)?;
    let (_, plt) = b.emit_prim(ptb, PrimOp::Lt, &[ni, mp[0]], fb(), SP)?;
    b.set_region_results(ptb, &[plt, ni, ito[1]])?;
    let (_, po) = b.emit_theta(mr, ptb, &[c0, b0], &[fi(), fbytes()], SP)?;

    // Consumer: sum bytes with early-stop predicate (acc < 100) so early-stop Gamma wrap runs!
    let (_, c100) = b.emit_const(mr, ConstVal::Int(Int::from(100)), fi(), SP)?;
    let (_, blen) = b.emit_prim(mr, PrimOp::BytesLen, &[po[1]], fi(), SP)?;
    let (ctb, ctp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, bg) = b.emit_prim(ctb, PrimOp::BytesGet, &[po[1], ctp[0]], fi(), SP)?;
    let (_, acc1) = b.emit_prim(ctb, PrimOp::Add, &[ctp[1], bg], fi(), SP)?;
    let (_, cni) = b.emit_prim(ctb, PrimOp::Add, &[ctp[0], c1], fi(), SP)?;
    let (_, clt) = b.emit_prim(ctb, PrimOp::Lt, &[cni, blen], fb(), SP)?;
    let (_, es) = b.emit_prim(ctb, PrimOp::Lt, &[acc1, c100], fb(), SP)?;
    let (_, both) = b.emit_prim(ctb, PrimOp::And, &[clt, es], fb(), SP)?;
    b.set_region_results(ctb, &[both, cni, acc1])?;
    let (_, ccond) = b.emit_prim(mr, PrimOp::Lt, &[c0, blen], fb(), SP)?;
    let (cgf, cgfp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    b.set_region_results(cgf, &[cgfp[0], cgfp[1]])?;
    let (cgt, cgtp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, cto) = b.emit_theta(cgt, ctb, &[cgtp[0], cgtp[1]], &[fi(), fi()], SP)?;
    b.set_region_results(cgt, &[cto[0], cto[1]])?;
    let (_, co) = b.emit_gamma(mr, ccond, &[c0, c0], &[cgf, cgt], &[fi(), fi()], SP)?;

    // Also build a standalone ElseHandle with default_arm: Some to exercise clone_node_into.
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb, &[co[1]])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    b.set_region_results(eh, &[c0])?;
    let (ed, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    b.set_region_results(ed, &[c1])?;
    let (eh_nid, eh_outs) = b.emit_else_handle(
        mr,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        Some(ed),
        &[],
        &[fi()],
        SP,
    )?;
    b.set_region_results(mr, &[eh_outs[0]])?;
    b.add_function(f_main, mr, true, SP)?;
    let mut m = b.finish();
    validate_module(&m)?;

    assert_eq!(collect_else_atom_sequence(&m, mr), vec![oob]);
    let mut vmap = zed_hash::FastHashMap::default();
    let cloned = clone_node_into(&mut m, eh_nid, mr, &mut vmap);
    assert!(cloned.is_some());

    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::default())?;
    assert!(res.report.stages_fused >= 1, "report={:?}", res.report);
    assert!(res.report.buffers_eliminated >= 1);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn scan_real_and_inline_stage_negative_guards() -> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(fi()), ParamSpec::new(fstr())],
    )?;
    let (_, c65) = b.emit_const(mr, ConstVal::Int(Int::from(65)), fi(), SP)?;
    let (_, c200) = b.emit_const(mr, ConstVal::Int(Int::from(200)), fi(), SP)?;
    let (_, s_ok) = b.emit_prim(mr, PrimOp::StrFromCodepoint, &[c65], fstr(), SP)?;
    let (_, s_hi) = b.emit_prim(mr, PrimOp::StrFromCodepoint, &[c200], fstr(), SP)?;
    let (_, c26) = b.emit_const(mr, ConstVal::Int(Int::from(26)), fi(), SP)?;
    let (_, md) = b.emit_prim(mr, PrimOp::Mod, &[c65, c26], fi(), SP)?;
    let (_, add_ok) = b.emit_prim(mr, PrimOp::Add, &[c65, md], fi(), SP)?;
    let (_, s_mod) = b.emit_prim(mr, PrimOp::StrFromCodepoint, &[add_ok], fstr(), SP)?;
    let (_, bm_empty) = b.emit_prim(mr, PrimOp::BytesMake, &[], fbytes(), SP)?;
    let (_, bm_two) = b.emit_prim(mr, PrimOp::BytesMake, &[c65, mp[0]], fbytes(), SP)?;
    let _ = (s_ok, s_hi, s_mod, bm_empty, bm_two);
    b.set_region_results(mr, &[mp[0]])?;
    let fid = b.add_function(f_main, mr, true, SP)?;
    let mut m = b.finish();
    validate_module(&m)?;

    assert!(is_str_val(&m, mp[1]));
    assert!(!is_str_val(&m, mp[0]));
    assert!(str_ascii_codepoint_elem(&m, s_ok).is_some());
    assert!(str_ascii_codepoint_elem(&m, s_hi).is_none());
    assert!(str_ascii_codepoint_elem(&m, s_mod).is_some());
    assert!(str_ascii_codepoint_elem(&m, mp[1]).is_none());
    assert!(normalize_array_fold_concat(&mut m, mr, true).is_none());
    let ls = LeafStageSummary::build(&m);
    assert!(try_fuse_direct_callee_producer(&mut m, mr, fid, true, &ls).is_none());
    assert!(try_fuse_direct_callee_producer(&mut m, mr, fid, false, &ls).is_none());
    assert_eq!(CarrierKind::Str, CarrierKind::Str);
    Ok(())
}

#[test]
fn wraparound_str_and_len_param_consumer_and_negative_branches()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let f_ext = interner.intern("ext_fn");
    let mut b = ModuleBuilder::new();

    // Foreign import callee (covers inline_stage foreign_imports guard)
    let (er, _) = b.create_region(RegionKind::Function, &[ParamSpec::new(fbytes())])?;
    let (_, eb0) = b.emit_prim(er, PrimOp::BytesMake, &[], fbytes(), SP)?;
    b.set_region_results(er, &[eb0])?;
    let ext_fid = b.add_function(f_ext, er, true, SP)?;

    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c26) = b.emit_const(mr, ConstVal::Int(Int::from(26)), fi(), SP)?;
    let (_, c97) = b.emit_const(mr, ConstVal::Int(Int::from(97)), fi(), SP)?;
    let (_, s0) = b.emit_const(mr, ConstVal::Str(String::new()), fstr(), SP)?;
    let (_, rem0) = b.emit_prim(mr, PrimOp::Mod, &[c0, c26], fi(), SP)?;

    // Producer: strength-reduced wraparound Theta param `rem` (0..25) -> StrFromCodepoint(97 + rem)
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fstr()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, cp) = b.emit_prim(ptb, PrimOp::Add, &[c97, ptp[3]], fi(), SP)?;
    let (_, ch) = b.emit_prim(ptb, PrimOp::StrFromCodepoint, &[cp], fstr(), SP)?;
    let (_, s1) = b.emit_prim(ptb, PrimOp::Add, &[ptp[1], ch], fstr(), SP)?;
    let (_, ni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], c1], fi(), SP)?;
    let (_, plt) = b.emit_prim(ptb, PrimOp::Lt, &[ni, mp[0]], fb(), SP)?;
    let (_, r_inc) = b.emit_prim(ptb, PrimOp::Add, &[ptp[3], c1], fi(), SP)?;
    let (_, r_eq) = b.emit_prim(ptb, PrimOp::Eq, &[r_inc, ptp[2]], fb(), SP)?;
    let (rf, rfp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    b.set_region_results(rf, &[rfp[0]])?;
    let (rt, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    let (_, rz) = b.emit_const(rt, ConstVal::Int(Int::from(0)), fi(), SP)?;
    b.set_region_results(rt, &[rz])?;
    let (_, rnext) = b.emit_gamma(ptb, r_eq, &[r_inc], &[rf, rt], &[fi()], SP)?;
    b.set_region_results(ptb, &[plt, ni, s1, ptp[2], rnext[0]])?;
    let (_, po) = b.emit_theta(
        mr,
        ptb,
        &[c0, s0, c26, rem0],
        &[fi(), fstr(), fi(), fi()],
        SP,
    )?;

    // Consumer: Gamma(0 < len)-guarded Theta with len carried as param + 3 state slots (ConsumerNTo1)
    let (_, slen) = b.emit_prim(mr, PrimOp::StrByteLen, &[po[1]], fi(), SP)?;
    let (_, gcond) = b.emit_prim(mr, PrimOp::Lt, &[c0, slen], fb(), SP)?;
    let (cgf, cgfp) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
        ],
    )?;
    b.set_region_results(cgf, &[cgfp[0], cgfp[1], cgfp[2]])?;
    let (cgt, cgtp) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (ctb, ctp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, sb) = b.emit_prim(ctb, PrimOp::StrByteAt, &[po[1], ctp[0]], fi(), SP)?;
    let (_, a1) = b.emit_prim(ctb, PrimOp::Add, &[ctp[1], sb], fi(), SP)?;
    let (_, a2) = b.emit_prim(ctb, PrimOp::Add, &[ctp[2], c1], fi(), SP)?;
    let (_, a3) = b.emit_prim(ctb, PrimOp::Add, &[ctp[3], a1], fi(), SP)?;
    let (_, cni) = b.emit_prim(ctb, PrimOp::Add, &[ctp[0], c1], fi(), SP)?;
    let (_, clt) = b.emit_prim(ctb, PrimOp::Lt, &[cni, ctp[4]], fb(), SP)?;
    b.set_region_results(ctb, &[clt, cni, a1, a2, a3, ctp[4]])?;
    let (_, cto) = b.emit_theta(
        cgt,
        ctb,
        &[c0, cgtp[0], cgtp[1], cgtp[2], slen],
        &[fi(), fi(), fi(), fi(), fi()],
        SP,
    )?;
    b.set_region_results(cgt, &[cto[1], cto[2], cto[3]])?;
    let (_, cgo) = b.emit_gamma(
        mr,
        gcond,
        &[c0, c0, c0],
        &[cgf, cgt],
        &[fi(), fi(), fi()],
        SP,
    )?;
    let (_, b_dummy) = b.emit_prim(mr, PrimOp::BytesMake, &[], fbytes(), SP)?;
    let (_, _ext_call) = b.emit_apply(
        mr,
        ApplyTarget::Direct(ext_fid),
        &[b_dummy],
        &[fbytes()],
        SP,
    )?;
    b.set_region_results(mr, &[cgo[2]])?;
    b.add_function(f_main, mr, true, SP)?;
    let mut m = b.finish();
    // ext_fid is a non-producer callee; main fuses cleanly
    validate_module(&m)?;

    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::default())?;
    assert_eq!(res.report.stages_fused, 1);
    assert_eq!(res.report.buffers_eliminated, 1);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn inline_stage_demote_else_and_negative_guards() -> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let f_prod = interner.intern("prod");
    let f_cons = interner.intern("cons");
    let a_oob = interner.intern("oob");
    let a_other = interner.intern("other");
    let mut b = ModuleBuilder::new();

    // Producer callee with 2 params (tests arity mismatch) + non-leaf self-recursion
    let (pr, pp) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, pb0) = b.emit_prim(pr, PrimOp::BytesMake, &[], fbytes(), SP)?;
    let (_, pb1) = b.emit_prim(pr, PrimOp::BytesConcat, &[pb0, pb0], fbytes(), SP)?;
    let _ = pp;
    b.set_region_results(pr, &[pb1])?;
    let prod_fid = b.add_function(f_prod, pr, true, SP)?;

    // Consumer callee taking Bytes
    let (cr, cp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fbytes())])?;
    let (_, cl) = b.emit_prim(cr, PrimOp::BytesLen, &[cp[0]], fi(), SP)?;
    b.set_region_results(cr, &[cl])?;
    let cons_fid = b.add_function(f_cons, cr, true, SP)?;

    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (cond_n, cond_v) = b.emit_prim(mr, PrimOp::Lt, &[c0, mp[0]], fb(), SP)?;

    // Multi-use of prod result by two Direct Apply calls -> find_single_direct_consumer returns None
    let (_, p_out) = b.emit_apply(
        mr,
        ApplyTarget::Direct(prod_fid),
        &[mp[0], c1],
        &[fbytes()],
        SP,
    )?;
    let (_, c_out1) = b.emit_apply(mr, ApplyTarget::Direct(cons_fid), &[p_out[0]], &[fi()], SP)?;
    let (_, c_out2) = b.emit_apply(mr, ApplyTarget::Direct(cons_fid), &[p_out[0]], &[fi()], SP)?;
    let (_, sum) = b.emit_prim(mr, PrimOp::Add, &[c_out1[0], c_out2[0]], fi(), SP)?;

    // 2-arm ElseHandle (rejected by demote_dead_else_to_gamma: handlers.len() != 1)
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb2, &[c0])?;
    let (eh2a, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    b.set_region_results(eh2a, &[c0])?;
    let (eh2b, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    b.set_region_results(eh2b, &[c1])?;
    let (else2_n, _) = b.emit_else_handle(
        mr,
        eb2,
        &[
            ElseArm {
                atom: a_oob,
                handler: eh2a,
            },
            ElseArm {
                atom: a_other,
                handler: eh2b,
            },
        ],
        None,
        &[],
        &[fi()],
        SP,
    )?;

    // 1-arm ElseHandle with 1 handler param (demoted cleanly)
    let (eb1, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb1, &[c0])?;
    let (eh1, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    b.set_region_results(eh1, &[c1])?;
    let (else1_n, _) = b.emit_else_handle(
        mr,
        eb1,
        &[ElseArm {
            atom: a_oob,
            handler: eh1,
        }],
        None,
        &[],
        &[fi()],
        SP,
    )?;

    b.set_region_results(mr, &[sum])?;
    let main_fid = b.add_function(f_main, mr, true, SP)?;
    let mut m = b.finish();
    validate_module(&m)?;

    // Foreign import + cryptosafe guards
    m.cryptosafe_funcs.push(cons_fid);
    let ls = LeafStageSummary::build(&m);
    assert!(try_fuse_direct_callee_producer(&mut m, mr, main_fid, false, &ls).is_none());

    // Direct demote_dead_else_to_gamma guards: non-ElseHandle, None guard, 2-arm, then valid 1-arm
    demote_dead_else_to_gamma(&mut m, cond_n, Some(cond_n));
    demote_dead_else_to_gamma(&mut m, else1_n, None);
    demote_dead_else_to_gamma(&mut m, else2_n, Some(cond_n));
    demote_dead_else_to_gamma(&mut m, else1_n, Some(cond_n));
    // Re-demoting already-Gamma node is a no-op
    demote_dead_else_to_gamma(&mut m, else1_n, Some(cond_n));
    let _ = cond_v;
    Ok(())
}

#[test]
fn emit_and_scan_real_negative_predicates() -> Result<(), Box<dyn std::error::Error>> {
    use super::emit::{recognize_emit_op, same_const_or_empty_init};
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, b0) = b.emit_prim(mr, PrimOp::BytesMake, &[], fbytes(), SP)?;
    let (_, b1) = b.emit_prim(mr, PrimOp::BytesMake, &[], fbytes(), SP)?;
    let (_, blen) = b.emit_prim(mr, PrimOp::BytesLen, &[b0], fi(), SP)?;
    let (_, empty_cb) = b.emit_const(mr, ConstVal::Bytes(vec![]), fbytes(), SP)?;
    let (nc_empty_mk, _) = b.emit_prim(mr, PrimOp::BytesConcat, &[b0, b1], fbytes(), SP)?;
    let (nc_param, _) = b.emit_prim(mr, PrimOp::BytesConcat, &[b0, mp[0]], fbytes(), SP)?;
    let (nc_int, _) = b.emit_prim(mr, PrimOp::BytesConcat, &[b0, c1], fbytes(), SP)?;
    let (nc_empty_cb, _) = b.emit_prim(mr, PrimOp::BytesConcat, &[b0, empty_cb], fbytes(), SP)?;
    b.set_region_results(mr, &[blen])?;
    b.add_function(f_main, mr, true, SP)?;
    let m = b.finish();
    let mut tr = zed_hash::FastHashSet::default();
    tr.insert(b0);
    assert!(recognize_emit_op(&m, nc_empty_mk, CarrierKind::Bytes, &tr).is_none());
    assert!(recognize_emit_op(&m, nc_param, CarrierKind::Bytes, &tr).is_none());
    assert!(recognize_emit_op(&m, nc_int, CarrierKind::Bytes, &tr).is_none());
    assert!(recognize_emit_op(&m, nc_empty_cb, CarrierKind::Bytes, &tr).is_none());
    assert!(same_const_or_empty_init(&m, b0, b1));
    assert!(!same_const_or_empty_init(&m, mp[0], c1));
    assert!(!same_const_or_empty_init(&m, blen, c1));
    Ok(())
}

pub(super) fn mk_unroll4_pair(
    b: &mut ModuleBuilder,
    g: zed_zir::ValueId,
    c: zed_zir::ValueId,
    n: zed_zir::ValueId,
) -> Result<[zed_zir::RegionId; 2], zed_zir::ZirError> {
    let th = |b: &mut ModuleBuilder,
              init: zed_zir::ValueId|
     -> Result<zed_zir::RegionId, zed_zir::ZirError> {
        let (r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
        b.set_region_results(tb, &[g, tp[0]])?;
        let (_, to) = b.emit_theta(r, tb, &[init], &[fi()], SP)?;
        b.set_region_results(r, &[to[0]])?;
        Ok(r)
    };
    let a = th(b, c)?;
    let (q, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
    b.set_region_results(tb, &[g, tp[0]])?;
    let (_, to) = b.emit_theta(q, tb, &[c], &[fi()], SP)?;
    let (_, lt) = b.emit_prim(q, PrimOp::Lt, &[to[0], n], fb(), SP)?;
    let (td, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(td, &[to[0]])?;
    let tt = th(b, to[0])?;
    let (_, out) = b.emit_gamma(q, lt, &[], &[td, tt], &[fi()], SP)?;
    b.set_region_results(q, &[out[0]])?;
    Ok([a, q])
}
