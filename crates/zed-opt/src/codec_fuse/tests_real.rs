//! Real-ZIR multi-stage carrier/codec fusion unit tests covering `fold_norm`,
//! `inline_stage`, `scan_real`, `Bytes` multi-byte `BytesConcat`, `Utf8String`
//! ASCII `StrFromCodepoint`, `ElseHandle` demotion, `Gamma` + nested `Theta`
//! emit sites, and fail-closed rejection guards.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirError, ZirModule, ZirType, validate_module,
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
fn farr(elem: ZirType) -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(elem)))
}

fn emit_bytes_get_else(
    b: &mut ModuleBuilder,
    rid: RegionId,
    data: ValueId,
    idx: ValueId,
    oob: zed_intern::SymId,
) -> Result<ValueId, ZirError> {
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, bg) = b.emit_prim(eb, PrimOp::BytesGet, &[data, idx], fi(), SP)?;
    b.set_region_results(eb, &[bg])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    let (_, z) = b.emit_const(eh, ConstVal::Int(Int::from(0)), fi(), SP)?;
    b.set_region_results(eh, &[z])?;
    let (_, outs) = b.emit_else_handle(
        rid,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        None,
        &[],
        &[fi()],
        SP,
    )?;
    Ok(outs[0])
}

/// Builds a realistic `[Bytes]` push-loop + `.fold(Bytes(), (a, x) -> a.concat(x))`
/// callee (`expand_fold`), a `sum_stage` callee, and `bench(data)` calling both.
fn build_bytes_fold_and_cross_fn(
    interner: &mut Interner,
    with_outer_guard: bool,
    str_carrier: bool,
) -> Result<ZirModule, ZirError> {
    let oob = interner.intern("outOfBounds");
    let f_prod = interner.intern("expand_fold");
    let f_cons = interner.intern("sum_stage");
    let f_bench = interner.intern("bench");
    let mut b = ModuleBuilder::new();
    let car_ty = if str_carrier {
        ZirType::Str
    } else {
        ZirType::Bytes
    };
    let fcar = EdgeFact::typed(car_ty.clone());

    // 1. Producer callee `expand_fold(data: Bytes) -> Bytes | Str`
    let (pr, pp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fbytes())])?;
    let (_, c0) = b.emit_const(pr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(pr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, dlen) = b.emit_prim(pr, PrimOp::BytesLen, &[pp[0]], fi(), SP)?;
    let (_, arr0) = b.emit_prim(pr, PrimOp::ArrayMake, &[], farr(car_ty.clone()), SP)?;

    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(farr(car_ty.clone()))],
    )?;
    let byte_v = if with_outer_guard {
        emit_bytes_get_else(&mut b, ptb, pp[0], ptp[0], oob)?
    } else {
        b.emit_prim(ptb, PrimOp::BytesGet, &[pp[0], ptp[0]], fi(), SP)?
            .1
    };
    let chunk = if str_carrier {
        let (_, m63) = b.emit_const(ptb, ConstVal::Int(Int::from(63)), fi(), SP)?;
        let (_, masked) = b.emit_prim(ptb, PrimOp::BitAnd, &[byte_v, m63], fi(), SP)?;
        let (_, c32) = b.emit_const(ptb, ConstVal::Int(Int::from(32)), fi(), SP)?;
        let (_, cp) = b.emit_prim(ptb, PrimOp::Add, &[c32, masked], fi(), SP)?;
        b.emit_prim(ptb, PrimOp::StrFromCodepoint, &[cp], fstr(), SP)?
            .1
    } else {
        b.emit_prim(ptb, PrimOp::BytesMake, &[byte_v, byte_v], fbytes(), SP)?
            .1
    };
    let (_, arr1) = b.emit_prim(
        ptb,
        PrimOp::ArrayPush,
        &[ptp[1], chunk],
        farr(car_ty.clone()),
        SP,
    )?;
    let (_, ni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], c1], fi(), SP)?;
    let (_, cont) = b.emit_prim(ptb, PrimOp::Lt, &[ni, dlen], fb(), SP)?;
    b.set_region_results(ptb, &[cont, ni, arr1])?;

    let chunks_val = if with_outer_guard {
        let (_, cond) = b.emit_prim(pr, PrimOp::Lt, &[c0, dlen], fb(), SP)?;
        let (gf, gfp) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(fi()), ParamSpec::new(farr(car_ty.clone()))],
        )?;
        b.set_region_results(gf, &[gfp[0], gfp[1]])?;
        let (gt, gtp) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(fi()), ParamSpec::new(farr(car_ty.clone()))],
        )?;
        let (_, to) = b.emit_theta(
            gt,
            ptb,
            &[gtp[0], gtp[1]],
            &[fi(), farr(car_ty.clone())],
            SP,
        )?;
        b.set_region_results(gt, &[to[0], to[1]])?;
        let (_, go) = b.emit_gamma(
            pr,
            cond,
            &[c0, arr0],
            &[gf, gt],
            &[fi(), farr(car_ty.clone())],
            SP,
        )?;
        go[1]
    } else {
        let (_, to) = b.emit_theta(pr, ptb, &[c0, arr0], &[fi(), farr(car_ty.clone())], SP)?;
        to[1]
    };

    // Build `.fold(empty, (a, x) -> concat(a, x))` shape:
    let (_, init_car) = if str_carrier {
        b.emit_const(pr, ConstVal::Str(String::new()), fstr(), SP)?
    } else {
        b.emit_prim(pr, PrimOp::BytesMake, &[], fbytes(), SP)?
    };
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(fcar.clone()), ParamSpec::new(fcar.clone())],
    )?;
    let (_, cat) = if str_carrier {
        b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], fstr(), SP)?
    } else {
        b.emit_prim(lr, PrimOp::BytesConcat, &[lp[0], lp[1]], fbytes(), SP)?
    };
    b.set_region_results(lr, &[cat])?;
    let lam_ty = EdgeFact::typed(ZirType::Function {
        params: vec![car_ty.clone(), car_ty.clone()],
        results: vec![car_ty.clone()],
    });
    let (_, lam_v) = b.emit_lambda(pr, lr, 2, 1, &[], lam_ty, SP)?;
    let (_, is_a) = b.emit_prim(pr, PrimOp::IsAnyAtom, &[chunks_val], fb(), SP)?;
    let (fg_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, is_l) = b.emit_prim(fg_f, PrimOp::IsAnyAtom, &[lam_v], fb(), SP)?;
    let (ig_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, seqv) = b.emit_prim(
        ig_f,
        PrimOp::SeqOrderedValues,
        &[chunks_val],
        EdgeFact::default(),
        SP,
    )?;
    let (_, slen) = b.emit_prim(ig_f, PrimOp::ArrayLen, &[seqv], fi(), SP)?;
    let (_, zf) = b.emit_const(ig_f, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, ltf) = b.emit_prim(ig_f, PrimOp::Lt, &[zf, slen], fb(), SP)?;
    let (ef, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ef, &[init_car])?;
    let (nf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (ftb, ftp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fcar.clone())],
    )?;
    let (_, elem) = b.emit_prim(ftb, PrimOp::ArrayGet, &[seqv, ftp[0]], fcar.clone(), SP)?;
    let (_, app) = b.emit_apply(
        ftb,
        ApplyTarget::Indirect,
        &[lam_v, ftp[1], elem],
        std::slice::from_ref(&fcar),
        SP,
    )?;
    let (_, f1) = b.emit_const(ftb, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, fni) = b.emit_prim(ftb, PrimOp::Add, &[ftp[0], f1], fi(), SP)?;
    let (_, flt) = b.emit_prim(ftb, PrimOp::Lt, &[fni, slen], fb(), SP)?;
    b.set_region_results(ftb, &[flt, fni, app[0]])?;
    let (_, fto) = b.emit_theta(nf, ftb, &[zf, init_car], &[fi(), fcar.clone()], SP)?;
    b.set_region_results(nf, &[fto[1]])?;
    let (_, ego) = b.emit_gamma(ig_f, ltf, &[], &[ef, nf], std::slice::from_ref(&fcar), SP)?;
    b.set_region_results(ig_f, &[ego[0]])?;
    let (ig_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ig_t, &[init_car])?;
    let (_, igo) = b.emit_gamma(
        fg_f,
        is_l,
        &[],
        &[ig_f, ig_t],
        std::slice::from_ref(&fcar),
        SP,
    )?;
    b.set_region_results(fg_f, &[igo[0]])?;
    let (fg_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(fg_t, &[init_car])?;
    let (_, fgo) = b.emit_gamma(
        pr,
        is_a,
        &[],
        &[fg_f, fg_t],
        std::slice::from_ref(&fcar),
        SP,
    )?;
    b.set_region_results(pr, &[fgo[0]])?;
    let prod_fid = b.add_function(f_prod, pr, true, SP)?;

    // 2. Consumer callee `sum_stage(buf: Bytes | Str) -> int`
    let (cr, cp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fcar.clone())])?;
    let (_, cz) = b.emit_const(cr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c_one) = b.emit_const(cr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let len_op = if str_carrier {
        PrimOp::StrByteLen
    } else {
        PrimOp::BytesLen
    };
    let get_op = if str_carrier {
        PrimOp::StrByteAt
    } else {
        PrimOp::BytesGet
    };
    let (_, blen) = b.emit_prim(cr, len_op, &[cp[0]], fi(), SP)?;
    let cons_res = if true {
        let (_, ccond) = b.emit_prim(cr, PrimOp::Lt, &[cz, blen], fb(), SP)?;
        let (cgf, cgfp) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )?;
        b.set_region_results(cgf, &[cgfp[0], cgfp[1]])?;
        let (cgt, cgtp) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )?;
        let (_, inner_len) = b.emit_prim(cgt, len_op, &[cp[0]], fi(), SP)?;
        let (ctb, ctp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )?;
        let (ceb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, cg) = b.emit_prim(ceb, get_op, &[cp[0], ctp[0]], fi(), SP)?;
        b.set_region_results(ceb, &[cg])?;
        let (ceh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::default())],
        )?;
        let (_, czh) = b.emit_const(ceh, ConstVal::Int(Int::from(0)), fi(), SP)?;
        b.set_region_results(ceh, &[czh])?;
        let (_, ceo) = b.emit_else_handle(
            ctb,
            ceb,
            &[ElseArm {
                atom: oob,
                handler: ceh,
            }],
            None,
            &[],
            &[fi()],
            SP,
        )?;
        let (_, acc1) = b.emit_prim(ctb, PrimOp::Add, &[ctp[1], ceo[0]], fi(), SP)?;
        let (_, cni) = b.emit_prim(ctb, PrimOp::Add, &[ctp[0], c_one], fi(), SP)?;
        let (_, ccont) = b.emit_prim(ctb, PrimOp::Lt, &[cni, inner_len], fb(), SP)?;
        b.set_region_results(ctb, &[ccont, cni, acc1])?;
        let (_, cto) = b.emit_theta(cgt, ctb, &[cgtp[0], cgtp[1]], &[fi(), fi()], SP)?;
        b.set_region_results(cgt, &[cto[0], cto[1]])?;
        let (_, cgo) = b.emit_gamma(cr, ccond, &[cz, cz], &[cgf, cgt], &[fi(), fi()], SP)?;
        cgo[1]
    } else {
        let (ctb, ctp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )?;
        let (ceb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, cg) = b.emit_prim(ceb, get_op, &[cp[0], ctp[0]], fi(), SP)?;
        b.set_region_results(ceb, &[cg])?;
        let (ceh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::default())],
        )?;
        let (_, czh) = b.emit_const(ceh, ConstVal::Int(Int::from(0)), fi(), SP)?;
        b.set_region_results(ceh, &[czh])?;
        let (_, ceo) = b.emit_else_handle(
            ctb,
            ceb,
            &[ElseArm {
                atom: oob,
                handler: ceh,
            }],
            None,
            &[],
            &[fi()],
            SP,
        )?;
        let (_, acc1) = b.emit_prim(ctb, PrimOp::Add, &[ctp[1], ceo[0]], fi(), SP)?;
        let (_, cni) = b.emit_prim(ctb, PrimOp::Add, &[ctp[0], c_one], fi(), SP)?;
        let (_, ccont) = b.emit_prim(ctb, PrimOp::Lt, &[cni, blen], fb(), SP)?;
        b.set_region_results(ctb, &[ccont, cni, acc1])?;
        let (_, cto) = b.emit_theta(cr, ctb, &[cz, cz], &[fi(), fi()], SP)?;
        cto[1]
    };
    b.set_region_results(cr, &[cons_res])?;
    let cons_fid = b.add_function(f_cons, cr, true, SP)?;

    // 3. Caller `bench(data: Bytes) -> int`
    let (br, bp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fbytes())])?;
    let (_, mid) = b.emit_apply(br, ApplyTarget::Direct(prod_fid), &[bp[0]], &[fcar], SP)?;
    if with_outer_guard {
        // Guarded consumer with ElseHandle exercises demote_dead_else_to_gamma.
        let (_, b0) = b.emit_const(br, ConstVal::Int(Int::from(0)), fi(), SP)?;
        let (_, b1) = b.emit_const(br, ConstVal::Int(Int::from(1)), fi(), SP)?;
        let (_, mlen) = b.emit_prim(br, len_op, &[mid[0]], fi(), SP)?;
        let (_, mcond) = b.emit_prim(br, PrimOp::Lt, &[b0, mlen], fb(), SP)?;
        let (mgf, mgfp) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )?;
        b.set_region_results(mgf, &[mgfp[0], mgfp[1]])?;
        let (mgt, mgtp) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )?;
        let (_, milen) = b.emit_prim(mgt, len_op, &[mid[0]], fi(), SP)?;
        let (mtb, mtp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )?;
        let (meb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, mg) = b.emit_prim(meb, get_op, &[mid[0], mtp[0]], fi(), SP)?;
        b.set_region_results(meb, &[mg])?;
        let (meh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::default())],
        )?;
        let (_, mzh) = b.emit_const(meh, ConstVal::Int(Int::from(0)), fi(), SP)?;
        b.set_region_results(meh, &[mzh])?;
        let (_, meo) = b.emit_else_handle(
            mtb,
            meb,
            &[ElseArm {
                atom: oob,
                handler: meh,
            }],
            None,
            &[],
            &[fi()],
            SP,
        )?;
        let (_, macc) = b.emit_prim(mtb, PrimOp::Add, &[mtp[1], meo[0]], fi(), SP)?;
        let (_, mni) = b.emit_prim(mtb, PrimOp::Add, &[mtp[0], b1], fi(), SP)?;
        let (_, mlt) = b.emit_prim(mtb, PrimOp::Lt, &[mni, milen], fb(), SP)?;
        b.set_region_results(mtb, &[mlt, mni, macc])?;
        let (_, mto) = b.emit_theta(mgt, mtb, &[mgtp[0], mgtp[1]], &[fi(), fi()], SP)?;
        b.set_region_results(mgt, &[mto[0], mto[1]])?;
        let (_, mgo) = b.emit_gamma(br, mcond, &[b0, b0], &[mgf, mgt], &[fi(), fi()], SP)?;
        b.set_region_results(br, &[mgo[1]])?;
    } else {
        // Direct(prod) -> Direct(cons) exercises find_single_direct_consumer.
        let (_, out) = b.emit_apply(br, ApplyTarget::Direct(cons_fid), &[mid[0]], &[fi()], SP)?;
        b.set_region_results(br, &[out[0]])?;
    }
    b.add_function(f_bench, br, true, SP)?;
    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn bytes_and_str_fold_norm_and_cross_fn_inline_fuse_both_guarded_and_bare()
-> Result<(), Box<dyn std::error::Error>> {
    for (guarded, str_car) in [(true, false), (false, false), (true, true), (false, true)] {
        let mut interner = Interner::new();
        let mut m = build_bytes_fold_and_cross_fn(&mut interner, guarded, str_car)?;
        let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::default())?;
        validate_module(&m)?;
        assert!(
            res.report.stages_fused >= 2,
            "guarded={guarded} str={str_car}: expected fold_norm + cross_fn fusion, got {:?}",
            res.report
        );
        assert!(res.cert.is_some());
    }
    Ok(())
}

#[test]
fn unrolled_bytes_fold_hits_try_collapse_array_fold_concat()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let mut m = build_bytes_fold_and_cross_fn(&mut interner, true, false)?;
    let unrolled = crate::loop_nest_opt::unroll_tile::unroll_inner_counted_thetas(&mut m)?;
    assert!(unrolled >= 1);
    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::default())?;
    assert!(res.report.stages_fused >= 1);
    assert!(res.report.buffers_eliminated >= 1);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn default_else_consumer_fuses_and_preserves_used_init() -> Result<(), Box<dyn std::error::Error>> {
    use super::cert::CarrierKind;
    use super::emit::ensure_init_in_enclosing;
    use super::scan_real::extract_consumer_branch_theta;
    let mut interner = Interner::new();
    let f_main = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, b0) = b.emit_prim(mr, PrimOp::BytesMake, &[], fbytes(), SP)?;
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fbytes())],
    )?;
    let (_, bm) = b.emit_prim(ptb, PrimOp::BytesMake, &[ptp[0]], fbytes(), SP)?;
    let (_, bc) = b.emit_prim(ptb, PrimOp::BytesConcat, &[ptp[1], bm], fbytes(), SP)?;
    let (_, ni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], c1], fi(), SP)?;
    let (_, plt) = b.emit_prim(ptb, PrimOp::Lt, &[ni, mp[0]], fb(), SP)?;
    b.set_region_results(ptb, &[plt, ni, bc])?;
    let (p_th, po) = b.emit_theta(mr, ptb, &[c0, b0], &[fi(), fbytes()], SP)?;
    let (_, blen) = b.emit_prim(mr, PrimOp::BytesLen, &[po[1]], fi(), SP)?;
    let (_, gcond) = b.emit_prim(mr, PrimOp::Lt, &[c0, blen], fb(), SP)?;
    let (cgf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(cgf, &[c0])?;
    let (cgt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, tb_b) = b.emit_prim(cgt, PrimOp::BytesMake, &[], fbytes(), SP)?;
    let (_, tb_a) = b.emit_prim(
        cgt,
        PrimOp::ArrayMake,
        &[],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
        SP,
    )?;
    let (_, tb_s) = b.emit_const(cgt, ConstVal::Str(String::new()), fstr(), SP)?;
    let (ctb, ctp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, bg) = b.emit_prim(eb, PrimOp::BytesGet, &[po[1], ctp[0]], fi(), SP)?;
    b.set_region_results(eb, &[bg])?;
    let (ed, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::default())],
    )?;
    b.set_region_results(ed, &[c0])?;
    let (_, eh) = b.emit_else_handle(ctb, eb, &[], Some(ed), &[], &[fi()], SP)?;
    let (_, acc) = b.emit_prim(ctb, PrimOp::Add, &[ctp[1], eh[0]], fi(), SP)?;
    let (_, cni) = b.emit_prim(ctb, PrimOp::Add, &[ctp[0], c1], fi(), SP)?;
    let (_, clt) = b.emit_prim(ctb, PrimOp::Lt, &[cni, blen], fb(), SP)?;
    b.set_region_results(ctb, &[clt, cni, acc])?;
    let (_, cto) = b.emit_theta(cgt, ctb, &[c0, c0], &[fi(), fi()], SP)?;
    b.set_region_results(cgt, &[cto[1]])?;
    let (_, cgo) = b.emit_gamma(mr, gcond, &[], &[cgf, cgt], &[fi()], SP)?;
    b.set_region_results(mr, &[cgo[0], b0])?;
    b.add_function(f_main, mr, true, SP)?;
    let mut m = b.finish();
    assert!(extract_consumer_branch_theta(&m, cgt, po[1], CarrierKind::Bytes).is_some());
    assert!(ensure_init_in_enclosing(&mut m, mr, cgt, p_th, tb_b).is_some());
    assert!(ensure_init_in_enclosing(&mut m, mr, cgt, p_th, tb_a).is_some());
    assert!(ensure_init_in_enclosing(&mut m, mr, cgt, p_th, tb_s).is_some());
    assert!(ensure_init_in_enclosing(&mut m, mr, cgt, p_th, cto[0]).is_none());
    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::default())?;
    assert_eq!(res.report.stages_fused, 1);
    Ok(())
}
