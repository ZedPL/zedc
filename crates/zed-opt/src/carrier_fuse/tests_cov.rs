//! Targeted branch-closure unit tests for UMP-8A `carrier_fuse`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PortOp, PrimOp,
    RegionId, RegionKind, ValueId, ZirError, ZirModule, ZirType,
};

use super::analysis::{
    EscapeVerdict, UseDefIndex, bounded_int_range, check_non_escaping, const_int_of,
    is_ascii_known, is_pure_region,
};
use super::rewrite::ZirEmit;
use super::{CarrierFuseConfig, SkipReason, fuse_carriers};

type Res = Result<(), Box<dyn Error>>;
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
fn mod_fixed_point_break_and_zir_emit_error_path() -> Res {
    let mut b = ModuleBuilder::new();
    let mut interner = Interner::new();
    let name = interner.intern("noop");
    let (root, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    b.set_region_results(root, &[ps[0]])?;
    b.add_function(name, root, true, SP)?;
    let mut m = b.finish();

    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::default())?;
    assert!(!rep.stats.changed());

    let mut e = ZirEmit::from_module(&mut m);
    let _ = e.c_const(RegionId::from_u32(999), ConstVal::Unit, fi(), SP);
    assert!(e.finish_into(&mut m).is_err());
    Ok(())
}

#[test]
fn analysis_escape_purity_ascii_and_bounded_int_branches() -> Res {
    let mut b = ModuleBuilder::new();
    let mut interner = Interner::new();
    let port = interner.intern("sink_port");
    let main_name = interner.intern("analysis_edges");
    let interval_fact = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(0), Int::from(127))),
            ..DomainSummary::default()
        }),
        ..EdgeFact::default()
    };
    let (root, ps) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(fstr()),
            ParamSpec::new(interval_fact),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, b_true) = b.emit_const(root, ConstVal::Bool(true), fb(), SP)?;
    let (_, c_200) = b.emit_const(root, ConstVal::Int(Int::from(200)), fi(), SP)?;
    let (_, c_64) = b.emit_const(root, ConstVal::Int(Int::from(64)), fi(), SP)?;
    let (_, s_non_ascii) = b.emit_prim(root, PrimOp::StrFromCodepoint, &[c_200], fstr(), SP)?;
    let (_, s_mod_pos) = b.emit_prim(root, PrimOp::Mod, &[ps[1], c_64], fi(), SP)?;
    let (_, s_mod_unk) = b.emit_prim(root, PrimOp::Mod, &[ps[2], c_64], fi(), SP)?;
    let (_, buf_ret) = b.emit_const(root, ConstVal::Bytes(vec![]), fbytes(), SP)?;
    let (_, buf_call) = b.emit_const(root, ConstVal::Bytes(vec![]), fbytes(), SP)?;
    let _ = b.emit_port_call(root, port, PortOp::Sync, &[buf_call], &[fbytes()], SP)?;

    let (gf, pf) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    b.set_region_results(gf, &[pf[0]])?;
    let (gt, pt) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi())])?;
    b.set_region_results(gt, &[pt[0]])?;
    let _ = b.emit_gamma(root, b_true, &[c_64], &[gf, gt], &[fi()], SP)?;
    b.set_region_results(root, &[buf_ret])?;
    b.add_function(main_name, root, true, SP)?;
    let m = b.finish();
    let idx = UseDefIndex::build(&m, root);

    assert_eq!(const_int_of(&m, &idx, b_true), None);
    assert!(!is_ascii_known(&m, &idx, ps[0]));
    assert!(!is_ascii_known(&m, &idx, s_non_ascii));
    assert!(!is_ascii_known(&m, &idx, b_true));
    assert_eq!(bounded_int_range(&m, &idx, ps[1]), Some((0, 127)));
    assert_eq!(bounded_int_range(&m, &idx, s_mod_pos), Some((0, 63)));
    assert_eq!(bounded_int_range(&m, &idx, s_mod_unk), None);
    assert_eq!(
        check_non_escaping(&m, &idx, buf_ret, &[]),
        EscapeVerdict::Escapes(SkipReason::CarrierEscapes)
    );
    assert_eq!(
        check_non_escaping(&m, &idx, buf_call, &[]),
        EscapeVerdict::Escapes(SkipReason::ImpureOrUnknownUse)
    );
    assert!(!is_pure_region(&m, root));
    assert!(is_pure_region(&m, gf));
    Ok(())
}

#[test]
fn algebraic_inverted_bounds_and_mismatched_ops() -> Res {
    let mut b = ModuleBuilder::new();
    let mut interner = Interner::new();
    let name = interner.intern("alg_edges");
    let (root, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(fbytes()), ParamSpec::new(fb())],
    )?;
    let (_, c5) = b.emit_const(root, ConstVal::Int(Int::from(5)), fi(), SP)?;
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), fi(), SP)?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, bs1) = b.emit_prim(root, PrimOp::BytesSlice, &[ps[0], c5, c2], fbytes(), SP)?;
    let (_, bs2) = b.emit_prim(root, PrimOp::BytesSlice, &[bs1, c0, c2], fbytes(), SP)?;
    let (_, bg) = b.emit_prim(root, PrimOp::BytesGet, &[bs1, c0], fi(), SP)?;
    let (_, bad_sl) = b.emit_prim(root, PrimOp::BytesSlice, &[bs1, ps[1], c2], fbytes(), SP)?;
    let (_, bad_get1) = b.emit_prim(root, PrimOp::ArrayGet, &[bs1, c0], fi(), SP)?;
    let (_, bad_get2) = b.emit_prim(root, PrimOp::BytesGet, &[bs1, ps[1]], fi(), SP)?;
    let (_, len_bs2) = b.emit_prim(root, PrimOp::BytesLen, &[bs2], fi(), SP)?;
    let (_, len_bad) = b.emit_prim(root, PrimOp::BytesLen, &[bad_sl], fi(), SP)?;
    let (_, s1) = b.emit_prim(root, PrimOp::Add, &[len_bs2, len_bad], fi(), SP)?;
    let (_, s2) = b.emit_prim(root, PrimOp::Add, &[s1, bg], fi(), SP)?;
    let (_, s3) = b.emit_prim(root, PrimOp::Add, &[s2, bad_get1], fi(), SP)?;
    let (_, s4) = b.emit_prim(root, PrimOp::Add, &[s3, bad_get2], fi(), SP)?;
    b.set_region_results(root, &[s4])?;
    b.add_function(name, root, true, SP)?;
    let mut m = b.finish();

    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::default())?;
    assert!(rep.stats.nested_slices_collapsed >= 1);
    assert!(rep.stats.indexed_slices_projected >= 1);
    Ok(())
}

#[test]
fn hoist_negative_pattern_rejections_cover_all_guards() -> Res {
    let mut b = ModuleBuilder::new();
    let mut interner = Interner::new();
    let port = interner.intern("impure_port");
    let main_n = interner.intern("hoist_negatives");
    let fst = EdgeFact::typed(ZirType::State(port));
    let (root, ps) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fstr()),
            ParamSpec::new(fst.clone()),
        ],
    )?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), fi(), SP)?;
    let (_, eb) = b.emit_const(root, ConstVal::Bytes(vec![]), fbytes(), SP)?;
    let (_, es) = b.emit_const(root, ConstVal::Str(String::new()), fstr(), SP)?;

    // 1. Theta with non-Lt condition (Le).
    let (tb1, tp1) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, t1_one) = b.emit_const(tb1, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, t1_iv) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], t1_one], fi(), SP)?;
    let (_, t1_le) = b.emit_prim(tb1, PrimOp::Le, &[t1_iv, tp1[1]], fb(), SP)?;
    b.set_region_results(tb1, &[t1_le, t1_iv, tp1[1]])?;
    let (_, th1) = b.emit_theta(root, tb1, &[c0, ps[0]], &[fi(), fi()], SP)?;

    // 2. Theta with non-zero initial slot before IV + step +2 (not +1).
    let (tb2, tp2) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, t2_two) = b.emit_const(tb2, ConstVal::Int(Int::from(2)), fi(), SP)?;
    let (_, t2_iv) = b.emit_prim(tb2, PrimOp::Add, &[tp2[1], t2_two], fi(), SP)?;
    let (_, t2_lt) = b.emit_prim(tb2, PrimOp::Lt, &[t2_iv, tp2[2]], fb(), SP)?;
    b.set_region_results(tb2, &[t2_lt, tp2[0], t2_iv, tp2[2]])?;
    let (_, th2) = b.emit_theta(root, tb2, &[c1, c0, ps[0]], &[fi(), fi(), fi()], SP)?;

    // 3. Producer with BytesConcat(buf, param_bytes) + Add_Str(buf, param_str).
    let (tb3, tp3) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fstr()),
            ParamSpec::new(fstr()),
        ],
    )?;
    let (_, t3_one) = b.emit_const(tb3, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, t3_iv) = b.emit_prim(tb3, PrimOp::Add, &[tp3[0], t3_one], fi(), SP)?;
    let (_, t3_lt) = b.emit_prim(tb3, PrimOp::Lt, &[t3_iv, tp3[1]], fb(), SP)?;
    let (_, t3_bc) = b.emit_prim(tb3, PrimOp::BytesConcat, &[tp3[2], tp3[3]], fbytes(), SP)?;
    let (_, t3_sc) = b.emit_prim(tb3, PrimOp::Add, &[tp3[4], tp3[5]], fstr(), SP)?;
    b.set_region_results(tb3, &[t3_lt, t3_iv, tp3[1], t3_bc, tp3[3], t3_sc, tp3[5]])?;
    let (_, th3) = b.emit_theta(
        root,
        tb3,
        &[c0, ps[0], eb, ps[1], es, ps[2]],
        &[fi(), fi(), fbytes(), fbytes(), fstr(), fstr()],
        SP,
    )?;

    // 4. Valid Bytes producer feeding an IMPURE consumer Theta (PortCall).
    let prod_buf = emit_valid_bytes_producer(&mut b, root, c0, ps[0], eb)?;
    let (_, p_len) = b.emit_prim(root, PrimOp::BytesLen, &[prod_buf], fi(), SP)?;
    let (cb, cp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fi()),
            ParamSpec::new(fst.clone()),
        ],
    )?;
    let (_, c_one) = b.emit_const(cb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c_iv) = b.emit_prim(cb, PrimOp::Add, &[cp[0], c_one], fi(), SP)?;
    let (_, c_lt) = b.emit_prim(cb, PrimOp::Lt, &[c_iv, cp[1]], fb(), SP)?;
    let (_, c_g) = b.emit_prim(cb, PrimOp::BytesGet, &[cp[2], cp[0]], fi(), SP)?;
    let (_, c_call) = b.emit_port_call(
        cb,
        port,
        PortOp::Sync,
        &[cp[4], c_g],
        &[fst.clone(), fi()],
        SP,
    )?;
    let (_, c_acc) = b.emit_prim(cb, PrimOp::Add, &[cp[3], c_call[1]], fi(), SP)?;
    b.set_region_results(cb, &[c_lt, c_iv, cp[1], cp[2], c_acc, c_call[0]])?;
    let (_, c_out) = b.emit_theta(
        root,
        cb,
        &[c0, p_len, prod_buf, c0, ps[3]],
        &[fi(), fi(), fbytes(), fi(), fst],
        SP,
    )?;

    // 5. Valid Bytes producer whose only use is BytesLen (non-bridge).
    let prod_buf2 = emit_valid_bytes_producer(&mut b, root, c0, ps[0], eb)?;
    let (_, p2_len) = b.emit_prim(root, PrimOp::BytesLen, &[prod_buf2], fi(), SP)?;

    // 6. Valid Bytes producer feeding consumer with wrong index (c2 instead of iv).
    let prod_buf3 = emit_valid_bytes_producer(&mut b, root, c0, ps[0], eb)?;
    let (_, p3_len) = b.emit_prim(root, PrimOp::BytesLen, &[prod_buf3], fi(), SP)?;
    let (cb3, cp3) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
        ],
    )?;
    let (_, c3_one) = b.emit_const(cb3, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, c3_iv) = b.emit_prim(cb3, PrimOp::Add, &[cp3[0], c3_one], fi(), SP)?;
    let (_, c3_lt) = b.emit_prim(cb3, PrimOp::Lt, &[c3_iv, cp3[1]], fb(), SP)?;
    let (_, c3_g) = b.emit_prim(cb3, PrimOp::BytesGet, &[cp3[2], cp3[4]], fi(), SP)?;
    let (_, c3_acc) = b.emit_prim(cb3, PrimOp::Add, &[cp3[3], c3_g], fi(), SP)?;
    b.set_region_results(cb3, &[c3_lt, c3_iv, cp3[1], cp3[2], c3_acc, cp3[4]])?;
    let (_, c3_out) = b.emit_theta(
        root,
        cb3,
        &[c0, p3_len, prod_buf3, c0, c2],
        &[fi(), fi(), fbytes(), fi(), fi()],
        SP,
    )?;

    let (_, r1) = b.emit_prim(root, PrimOp::Add, &[th1[0], th2[1]], fi(), SP)?;
    let (_, r2) = b.emit_prim(root, PrimOp::Add, &[r1, th3[0]], fi(), SP)?;
    let (_, r3) = b.emit_prim(root, PrimOp::Add, &[r2, c_out[3]], fi(), SP)?;
    let (_, r4) = b.emit_prim(root, PrimOp::Add, &[r3, p2_len], fi(), SP)?;
    let (_, r5) = b.emit_prim(root, PrimOp::Add, &[r4, c3_out[3]], fi(), SP)?;
    b.set_region_results(root, &[r5, c_out[4]])?;
    b.add_function(main_n, root, true, SP)?;
    let mut m: ZirModule = b.finish();

    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::default())?;
    assert_eq!(rep.stats.bytes_streams_fused, 0);
    assert_eq!(rep.stats.str_streams_fused, 0);
    Ok(())
}

pub(super) fn emit_valid_bytes_producer(
    b: &mut ModuleBuilder,
    root: RegionId,
    c0: ValueId,
    n: ValueId,
    eb: ValueId,
) -> Result<ValueId, ZirError> {
    let (pb, pp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(fbytes()),
        ],
    )?;
    let (_, one) = b.emit_const(pb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, iv) = b.emit_prim(pb, PrimOp::Add, &[pp[0], one], fi(), SP)?;
    let (_, lt) = b.emit_prim(pb, PrimOp::Lt, &[iv, pp[1]], fb(), SP)?;
    let (_, sg) = b.emit_prim(pb, PrimOp::BytesMake, &[pp[0]], fbytes(), SP)?;
    let (_, nb) = b.emit_prim(pb, PrimOp::BytesConcat, &[pp[2], sg], fbytes(), SP)?;
    b.set_region_results(pb, &[lt, iv, pp[1], nb])?;
    let (_, out) = b.emit_theta(root, pb, &[c0, n, eb], &[fi(), fi(), fbytes()], SP)?;
    Ok(out[2])
}

#[test]
fn guarded_slice_get_on_heap_rc_element_preserves_valid_gamma_boundary_repr()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let main_n = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let arr_str = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let pi = ParamSpec::new(fi());
    let ps = [ParamSpec::new(arr_str.clone()), pi.clone(), pi.clone(), pi];
    let (root, params) = b.create_region(RegionKind::Function, &ps)?;
    let (_, sl) = b.emit_prim(root, PrimOp::ArraySlice, &params[0..3], arr_str, SP)?;
    let (_, got) = b.emit_prim(root, PrimOp::ArrayGet, &[sl, params[3]], fstr(), SP)?;
    b.set_region_results(root, &[got])?;
    b.add_function(main_n, root, true, SP)?;
    let mut m = b.finish();
    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::default())?;
    assert!(rep.stats.indexed_slices_projected >= 1);
    zed_zir::validate_module(&m)?;
    Ok(())
}

#[test]
fn analysis_bitand_ascii_and_cryptosafe_skip_recording() -> Result<(), Box<dyn std::error::Error>> {
    use crate::carrier_fuse::analysis::is_ascii_codepoint_expr;
    let mut interner = Interner::new();
    let (main_n, e_oob) = (
        interner.intern("crypto_main"),
        interner.intern("outOfBounds"),
    );
    let mut b = ModuleBuilder::new();
    let ai = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let ps = [fi(), fbytes(), fstr(), ai].map(ParamSpec::new);
    let (root, rp) = b.create_region(RegionKind::Function, &ps)?;
    let (_, c64) = b.emit_const(root, ConstVal::Int(Int::from(64)), fi(), SP)?;
    let (_, c63) = b.emit_const(root, ConstVal::Int(Int::from(63)), fi(), SP)?;
    let (_, c200) = b.emit_const(root, ConstVal::Int(Int::from(200)), fi(), SP)?;
    let (_, m1) = b.emit_prim(root, PrimOp::BitAnd, &[rp[0], c63], fi(), SP)?;
    let (_, m2) = b.emit_prim(root, PrimOp::BitAnd, &[c63, rp[0]], fi(), SP)?;
    let (_, m3) = b.emit_prim(root, PrimOp::BitAnd, &[rp[0], c200], fi(), SP)?;
    let (_, a1) = b.emit_prim(root, PrimOp::Add, &[c64, m1], fi(), SP)?;
    let (_, a2) = b.emit_prim(root, PrimOp::Add, &[m2, c64], fi(), SP)?;
    let (_, a3) = b.emit_prim(root, PrimOp::Add, &[c64, m3], fi(), SP)?;
    let (_, s_add) = b.emit_prim(root, PrimOp::Add, &[rp[2], rp[2]], fstr(), SP)?;
    let (_, sq) = b.emit_prim(root, PrimOp::SeqMake, &[], EdgeFact::default(), SP)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, bmk) = b.emit_prim(eb, PrimOp::BytesMake, &[a1], fbytes(), SP)?;
    b.set_region_results(eb, &[bmk])?;
    let pd = [ParamSpec::new(EdgeFact::default())];
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &pd)?;
    b.set_region_results(eh, &[rp[1]])?;
    let (ed, _) = b.create_region(RegionKind::ElseHandler, &pd)?;
    b.set_region_results(ed, &[rp[1]])?;
    let arm = [zed_zir::ElseArm {
        atom: e_oob,
        handler: eh,
    }];
    let (_, eh_outs) = b.emit_else_handle(root, eb, &arm, Some(ed), &[], &[fbytes()], SP)?;
    let _ = (a2, a3, s_add, sq, eh_outs);
    b.set_region_results(root, &[a1])?;
    let fid = b.add_function(main_n, root, true, SP)?;
    let mut m: ZirModule = b.finish();
    m.cryptosafe_funcs.push(fid);
    let idx = UseDefIndex::build(&m, root);
    for (v, ok) in [
        (m1, true),
        (m2, true),
        (a1, true),
        (a2, true),
        (m3, false),
        (a3, false),
    ] {
        assert_eq!(is_ascii_codepoint_expr(&m, &idx, v), ok);
    }
    assert_eq!(bounded_int_range(&m, &idx, m1), Some((0, 63)));
    assert_eq!(bounded_int_range(&m, &idx, m3), None);
    let rep = fuse_carriers(&mut m, &mut interner, CarrierFuseConfig::default())?;
    assert!(rep.stats.sites_skipped > 0);
    Ok(())
}

#[test]
fn codec_fuse_str_join_and_hoisted_consts() -> Result<(), Box<dyn std::error::Error>> {
    use crate::codec_fuse::{CodecFuseConfig, cert::CarrierKind, fold_norm, fuse_codec_pipelines};
    use std::slice::from_ref;
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let (fs, fa) = (
        EdgeFact::typed(ZirType::Str),
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str))),
    );
    let (pi, pfa) = (ParamSpec::new(fi()), ParamSpec::new(fa.clone()));
    for (sep, expect) in [("", true), (",", false)] {
        let mut b = ModuleBuilder::new();
        let (mr, mp) = b.create_region(RegionKind::Function, from_ref(&pi))?;
        let (_, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), fi(), SP)?;
        let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1)), fi(), SP)?;
        let (_, c65) = b.emit_const(mr, ConstVal::Int(Int::from(65)), fi(), SP)?;
        let (_, csep) = b.emit_const(mr, ConstVal::Str(sep.into()), fs.clone(), SP)?;
        let (_, a0) = b.emit_prim(mr, PrimOp::ArrayMake, &[], fa.clone(), SP)?;
        let (_, pc) = b.emit_prim(mr, PrimOp::Lt, &[c0, mp[0]], fb(), SP)?;
        let (pf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(pf, &[a0])?;
        let (pt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (ptb, ptp) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pfa.clone()])?;
        let (_, ch) = b.emit_prim(ptb, PrimOp::StrFromCodepoint, &[c65], fs.clone(), SP)?;
        let (_, a2) = b.emit_prim(ptb, PrimOp::ArrayPush, &[ptp[1], ch], fa.clone(), SP)?;
        let (_, ni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], c1], fi(), SP)?;
        let (_, pgo) = b.emit_prim(ptb, PrimOp::Lt, &[ni, mp[0]], fb(), SP)?;
        b.set_region_results(ptb, &[pgo, ni, a2])?;
        let (_, pto) = b.emit_theta(pt, ptb, &[c0, a0], &[fi(), fa.clone()], SP)?;
        b.set_region_results(pt, &[pto[1]])?;
        let (_, pg) = b.emit_gamma(mr, pc, &[], &[pf, pt], from_ref(&fa), SP)?;
        let (_, s) = b.emit_prim(mr, PrimOp::StrJoin, &[pg[0], csep], fs.clone(), SP)?;
        let (_, slen) = b.emit_prim(mr, PrimOp::StrLen, &[s], fi(), SP)?;
        let (_, cc) = b.emit_prim(mr, PrimOp::Lt, &[c0, slen], fb(), SP)?;
        let (cf, _) = b.create_region(RegionKind::GammaBranch, from_ref(&pi))?;
        b.set_region_results(cf, &[c0])?;
        let (ct, brp) = b.create_region(RegionKind::GammaBranch, from_ref(&pi))?;
        let (_, hc) = b.emit_const(ct, ConstVal::Int(Int::from(1)), fi(), SP)?;
        let _ = b.emit_const(ct, ConstVal::Int(Int::from(2)), fi(), SP)?;
        let (ctb, ctp) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone()])?;
        let (_, bv) = b.emit_prim(ctb, PrimOp::StrByteAt, &[s, ctp[0]], fi(), SP)?;
        let (_, t) = b.emit_prim(ctb, PrimOp::Add, &[bv, brp[0]], fi(), SP)?;
        let (_, acc) = b.emit_prim(ctb, PrimOp::Add, &[ctp[1], t], fi(), SP)?;
        let (_, nj) = b.emit_prim(ctb, PrimOp::Add, &[ctp[0], hc], fi(), SP)?;
        let (_, cgo) = b.emit_prim(ctb, PrimOp::Lt, &[nj, slen], fb(), SP)?;
        b.set_region_results(ctb, &[cgo, nj, acc])?;
        let (_, cto) = b.emit_theta(ct, ctb, &[c0, c0], &[fi(), fi()], SP)?;
        b.set_region_results(ct, &[cto[1]])?;
        let (_, cg) = b.emit_gamma(mr, cc, &[c1], &[cf, ct], &[fi()], SP)?;
        b.set_region_results(mr, &[cg[0]])?;
        b.add_function(f_main, mr, true, SP)?;
        let mut m = b.finish();
        let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::default())?;
        assert_eq!(res.report.stages_fused > 0, expect);
    }
    let (mut b, pfb) = (ModuleBuilder::new(), ParamSpec::new(fbytes()));
    let (cr, cp) = b.create_region(RegionKind::Function, &[pfb.clone(), pfb.clone()])?;
    let (_, co) = b.emit_prim(cr, PrimOp::BytesConcat, &[cp[0], cp[1]], fbytes(), SP)?;
    b.set_region_results(cr, &[co])?;
    let fid = b.add_function(interner.intern("cat"), cr, false, SP)?;
    let (mr, mp) = b.create_region(RegionKind::Function, from_ref(&pfb))?;
    let (_, bt) = b.emit_const(mr, ConstVal::Bool(true), fb(), SP)?;
    let (r1, p1) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pfb.clone()])?;
    let (_, d1) = b.emit_apply(
        r1,
        zed_zir::ApplyTarget::Direct(fid),
        &[p1[1], mp[0]],
        &[fbytes()],
        SP,
    )?;
    b.set_region_results(r1, &[bt, p1[0], d1[0]])?;
    let (r2, p2) = b.create_region(RegionKind::ThetaBody, &[pi, pfb])?;
    let (_, d2) = b.emit_prim(r2, PrimOp::BytesConcat, &[p2[1], mp[0]], fbytes(), SP)?;
    b.set_region_results(r2, &[bt, p2[0], d2])?;
    b.set_region_results(mr, &[mp[0]])?;
    b.add_function(f_main, mr, true, SP)?;
    let m = b.finish();
    assert!(fold_norm::find_concat_step_node(&m, r1, CarrierKind::Bytes).is_some());
    assert!(fold_norm::find_concat_step_node(&m, r2, CarrierKind::Bytes).is_some());
    Ok(())
}
