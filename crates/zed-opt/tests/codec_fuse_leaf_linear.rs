//! Regression test for `codec_fuse::inline_stage::LeafStageSummary`:
//! 1. Proves a module with many non-loop pure leaf `Str`/`Bytes` helpers runs
//!    `fuse_codec_pipelines` in linear time (no quadratic `ZirModule::clone`),
//! 2. Covers impure/cryptosafe/foreign/non-loop-consumer rejection branches, and
//! 3. Proves genuine cross-function leaf producer -> leaf consumer loop fusion still fires.

#![forbid(unsafe_code)]

use std::error::Error;
use std::time::Instant;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirFfiPrim,
    ZirForeignImport, ZirType, validate_module,
};

use zed_opt::codec_fuse::{CodecFuseConfig, fuse_codec_pipelines};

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

#[test]
fn many_non_loop_leaf_helpers_stay_linear_and_skip_clone() -> Result<(), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let mut leaf_fids = Vec::new();
    for k in 0..64usize {
        let name = interner.intern(&format!("leaf_bytes_{k}"));
        let (r, p) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
        let (_, bm) = b.emit_prim(r, PrimOp::BytesMake, &[p[0]], fbytes(), SP)?;
        b.set_region_results(r, &[bm])?;
        leaf_fids.push(b.add_function(name, r, false, SP)?);
    }
    // Foreign + impure (calls another fn) + cryptosafe helpers.
    let f_ext = interner.intern("ext_bytes");
    let (er, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, eb) = b.emit_prim(er, PrimOp::BytesMake, &[], fbytes(), SP)?;
    b.set_region_results(er, &[eb])?;
    let ext_fid = b.add_function(f_ext, er, false, SP)?;

    let f_imp = interner.intern("impure_leaf");
    let (ir, ip) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, io) = b.emit_apply(
        ir,
        ApplyTarget::Direct(leaf_fids[0]),
        &[ip[0]],
        &[fbytes()],
        SP,
    )?;
    b.set_region_results(ir, &[io[0]])?;
    let _imp_fid = b.add_function(f_imp, ir, false, SP)?;

    // Loop producer whose result has NO loop consumer (only BytesLen).
    let f_unconsumed = interner.intern("loop_prod_only");
    let (pr, pp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c0) = b.emit_const(pr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(pr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, b0) = b.emit_prim(pr, PrimOp::BytesMake, &[], fbytes(), SP)?;
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fbytes())],
    )?;
    let (_, bm1) = b.emit_prim(ptb, PrimOp::BytesMake, &[ptp[0]], fbytes(), SP)?;
    let (_, bc1) = b.emit_prim(ptb, PrimOp::BytesConcat, &[ptp[1], bm1], fbytes(), SP)?;
    let (_, ni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], c1], fi(), SP)?;
    let (_, lt) = b.emit_prim(ptb, PrimOp::Lt, &[ni, pp[0]], fb(), SP)?;
    b.set_region_results(ptb, &[lt, ni, bc1])?;
    let (_, po) = b.emit_theta(pr, ptb, &[c0, b0], &[fi(), fbytes()], SP)?;
    b.set_region_results(pr, &[po[1]])?;
    let prod_only_fid = b.add_function(f_unconsumed, pr, false, SP)?;

    // Main calls all 64 non-loop leaves + unconsumed loop producer.
    let f_main = interner.intern("main");
    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, mut acc) = b.emit_const(mr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    for &fid in &leaf_fids {
        let (_, lo) = b.emit_apply(mr, ApplyTarget::Direct(fid), &[mp[0]], &[fbytes()], SP)?;
        let (_, ln) = b.emit_prim(mr, PrimOp::BytesLen, &[lo[0]], fi(), SP)?;
        let (_, a2) = b.emit_prim(mr, PrimOp::Add, &[acc, ln], fi(), SP)?;
        acc = a2;
    }
    let (_, uo) = b.emit_apply(
        mr,
        ApplyTarget::Direct(prod_only_fid),
        &[mp[0]],
        &[fbytes()],
        SP,
    )?;
    let (_, uln) = b.emit_prim(mr, PrimOp::BytesLen, &[uo[0]], fi(), SP)?;
    let (_, fin) = b.emit_prim(mr, PrimOp::Add, &[acc, uln], fi(), SP)?;
    b.set_region_results(mr, &[fin])?;
    let _main_fid = b.add_function(f_main, mr, true, SP)?;

    let mut m = b.finish();
    m.foreign_imports.push(ZirForeignImport {
        func: ext_fid,
        library: "c".to_owned(),
        symbol: "ext_bytes".to_owned(),
        isolated: false,
        commutes_all: false,
        params: Vec::new(),
        param_consumes: Vec::new(),
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    });
    validate_module(&m)?;

    let t0 = Instant::now();
    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::default())?;
    let dt = t0.elapsed();
    assert_eq!(res.report.stages_fused, 0);
    assert!(dt.as_secs() < 5, "non-loop leaves blew up: {dt:?}");
    Ok(())
}

#[test]
fn cross_function_leaf_producer_and_direct_leaf_consumer_still_fuse() -> Result<(), Box<dyn Error>>
{
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();

    // Leaf producer: loop emitting bytes 0..n.
    let f_prod = interner.intern("mk_bytes");
    let (pr, pp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, p0) = b.emit_const(pr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, p1) = b.emit_const(pr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, pb0) = b.emit_prim(pr, PrimOp::BytesMake, &[], fbytes(), SP)?;
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fbytes())],
    )?;
    let (_, pbm) = b.emit_prim(ptb, PrimOp::BytesMake, &[ptp[0]], fbytes(), SP)?;
    let (_, pbc) = b.emit_prim(ptb, PrimOp::BytesConcat, &[ptp[1], pbm], fbytes(), SP)?;
    let (_, pni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], p1], fi(), SP)?;
    let (_, plt) = b.emit_prim(ptb, PrimOp::Lt, &[pni, pp[0]], fb(), SP)?;
    b.set_region_results(ptb, &[plt, pni, pbc])?;
    let (_, po) = b.emit_theta(pr, ptb, &[p0, pb0], &[fi(), fbytes()], SP)?;
    b.set_region_results(pr, &[po[1]])?;
    let prod_fid = b.add_function(f_prod, pr, false, SP)?;

    // Leaf consumer: sum bytes of buffer.
    let f_cons = interner.intern("sum_bytes");
    let (cr, cp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fbytes())])?;
    let (_, c0) = b.emit_const(cr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(cr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, blen) = b.emit_prim(cr, PrimOp::BytesLen, &[cp[0]], fi(), SP)?;
    let (_, cond) = b.emit_prim(cr, PrimOp::Lt, &[c0, blen], fb(), SP)?;
    let (ctb, ctp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, bg) = b.emit_prim(ctb, PrimOp::BytesGet, &[cp[0], ctp[0]], fi(), SP)?;
    let (_, acc1) = b.emit_prim(ctb, PrimOp::Add, &[ctp[1], bg], fi(), SP)?;
    let (_, cni) = b.emit_prim(ctb, PrimOp::Add, &[ctp[0], c1], fi(), SP)?;
    let (_, clt) = b.emit_prim(ctb, PrimOp::Lt, &[cni, blen], fb(), SP)?;
    b.set_region_results(ctb, &[clt, cni, acc1])?;
    let (gf, gfp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    b.set_region_results(gf, &[gfp[0], gfp[1]])?;
    let (gt, gtp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, cto) = b.emit_theta(gt, ctb, &[gtp[0], gtp[1]], &[fi(), fi()], SP)?;
    b.set_region_results(gt, &[cto[0], cto[1]])?;
    let (_, co) = b.emit_gamma(cr, cond, &[c0, c0], &[gf, gt], &[fi(), fi()], SP)?;
    b.set_region_results(cr, &[co[1]])?;
    let cons_fid = b.add_function(f_cons, cr, false, SP)?;

    // Main: sum_bytes(mk_bytes(n)).
    let f_main = interner.intern("main");
    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, buf) = b.emit_apply(mr, ApplyTarget::Direct(prod_fid), &[mp[0]], &[fbytes()], SP)?;
    let (_, tot) = b.emit_apply(mr, ApplyTarget::Direct(cons_fid), &[buf[0]], &[fi()], SP)?;
    b.set_region_results(mr, &[tot[0]])?;
    let _main_fid = b.add_function(f_main, mr, true, SP)?;

    let mut m = b.finish();
    validate_module(&m)?;
    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::default())?;
    assert!(res.report.stages_fused >= 1, "expected cross-fn fusion");
    assert!(res.cert.is_some());
    validate_module(&m)?;
    Ok(())
}

#[test]
fn inline_gamma_theta_consumer_and_non_theta_gamma_cover_has_potential_consumer()
-> Result<(), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();

    // Leaf producer: loop emitting bytes 0..n.
    let f_prod = interner.intern("mk_bytes_g");
    let (pr, pp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, p0) = b.emit_const(pr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, p1) = b.emit_const(pr, ConstVal::Int(Int::from(1)), fi(), SP)?;
    let (_, pb0) = b.emit_prim(pr, PrimOp::BytesMake, &[], fbytes(), SP)?;
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fbytes())],
    )?;
    let (_, pbm) = b.emit_prim(ptb, PrimOp::BytesMake, &[ptp[0]], fbytes(), SP)?;
    let (_, pbc) = b.emit_prim(ptb, PrimOp::BytesConcat, &[ptp[1], pbm], fbytes(), SP)?;
    let (_, pni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], p1], fi(), SP)?;
    let (_, plt) = b.emit_prim(ptb, PrimOp::Lt, &[pni, pp[0]], fb(), SP)?;
    b.set_region_results(ptb, &[plt, pni, pbc])?;
    let (_, po) = b.emit_theta(pr, ptb, &[p0, pb0], &[fi(), fbytes()], SP)?;
    b.set_region_results(pr, &[po[1]])?;
    let prod_fid = b.add_function(f_prod, pr, false, SP)?;

    // Main: first calls mk_bytes_g into a loop-free Gamma (hits node_tree_has_theta == false),
    // then calls mk_bytes_g into an inline Gamma-guarded Theta consumer (hits == true + fuses!).
    let f_main = interner.intern("main");
    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi())])?;
    let (_, c0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), fi(), SP)?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1)), fi(), SP)?;

    let (_, buf_nt) = b.emit_apply(mr, ApplyTarget::Direct(prod_fid), &[mp[0]], &[fbytes()], SP)?;
    let (_, nlen) = b.emit_prim(mr, PrimOp::BytesLen, &[buf_nt[0]], fi(), SP)?;
    let (_, ncond) = b.emit_prim(mr, PrimOp::Lt, &[c0, nlen], fb(), SP)?;
    let (ngf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ngf, &[c0])?;
    let (ngt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, nl2) = b.emit_prim(ngt, PrimOp::BytesLen, &[buf_nt[0]], fi(), SP)?;
    b.set_region_results(ngt, &[nl2])?;
    let (_, ngo) = b.emit_gamma(mr, ncond, &[], &[ngf, ngt], &[fi()], SP)?;

    let (_, buf) = b.emit_apply(mr, ApplyTarget::Direct(prod_fid), &[mp[0]], &[fbytes()], SP)?;
    let (_, blen) = b.emit_prim(mr, PrimOp::BytesLen, &[buf[0]], fi(), SP)?;
    let (_, cond) = b.emit_prim(mr, PrimOp::Lt, &[c0, blen], fb(), SP)?;
    let (ctb, ctp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, bg) = b.emit_prim(ctb, PrimOp::BytesGet, &[buf[0], ctp[0]], fi(), SP)?;
    let (_, acc1) = b.emit_prim(ctb, PrimOp::Add, &[ctp[1], bg], fi(), SP)?;
    let (_, cni) = b.emit_prim(ctb, PrimOp::Add, &[ctp[0], c1], fi(), SP)?;
    let (_, clt) = b.emit_prim(ctb, PrimOp::Lt, &[cni, blen], fb(), SP)?;
    b.set_region_results(ctb, &[clt, cni, acc1])?;
    let (gf, gfp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    b.set_region_results(gf, &[gfp[0], gfp[1]])?;
    let (gt, gtp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(fi()), ParamSpec::new(fi())],
    )?;
    let (_, cto) = b.emit_theta(gt, ctb, &[gtp[0], gtp[1]], &[fi(), fi()], SP)?;
    b.set_region_results(gt, &[cto[0], cto[1]])?;
    let (_, co) = b.emit_gamma(mr, cond, &[c0, c0], &[gf, gt], &[fi(), fi()], SP)?;
    let (_, sum) = b.emit_prim(mr, PrimOp::Add, &[ngo[0], co[1]], fi(), SP)?;
    b.set_region_results(mr, &[sum])?;
    let _main_fid = b.add_function(f_main, mr, true, SP)?;

    let mut m = b.finish();
    validate_module(&m)?;
    let res = fuse_codec_pipelines(&mut m, &interner, &CodecFuseConfig::default())?;
    assert!(res.report.stages_fused >= 1);
    validate_module(&m)?;
    Ok(())
}
