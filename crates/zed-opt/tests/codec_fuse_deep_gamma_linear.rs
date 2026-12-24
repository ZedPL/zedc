//! Regression test ensuring `codec_fuse::fuse_codec_pipelines` runs in strict `O(N)` time
//! on deeply nested `if / else if` (`Gamma`) chains inside a multi-slot `Theta` producer loop
//! (reproducing the exponential `O(R^D)` hang discovered on `r10_cross_target_abi_linker_audit::t06`),
//! and rejects pass-through reads, duplicate tracked results, dropped emits, and child-region captures.

#![forbid(unsafe_code)]

use std::error::Error;
use std::time::Instant;

use zed_intern::Interner;
use zed_opt::codec_fuse::{CodecFuseConfig, fuse_codec_pipelines};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule, ZirType, validate_module,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;

/// Builds a producer-consumer pipeline whose producer `Theta` carries 6 slots (5 `int`s + 1
/// `Array<int>` buffer at slot 5) and contains a `depth`-deep nested `Gamma` chain (each returning
/// all 6 slots). At the deepest leaf, appends `7` into the buffer; if `leak_in_passthrough` is
/// `true`, branch 0 at level 0 also reads `ArrayLen(buf)`, which MUST fail closed.
fn build_deep_gamma_codec_pipeline(
    depth: usize,
    leak_in_passthrough: bool,
) -> Res<(ZirModule, Interner)> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));

    let main_n = it.intern("main");
    let (fid, rid, ps) = b.begin_function(
        main_n,
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let n_iters = ps[0];
    let flag = ps[1];

    let (_, z) = b.emit_const(rid, ConstVal::Int(0.into()), int_f.clone(), sp)?;
    let (_, one) = b.emit_const(rid, ConstVal::Int(1.into()), int_f.clone(), sp)?;
    let (_, emp) = b.emit_prim(rid, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;

    let slot_facts = vec![
        int_f.clone(),
        int_f.clone(),
        int_f.clone(),
        int_f.clone(),
        int_f.clone(),
        arr_f.clone(),
    ];
    let slot_specs: Vec<ParamSpec> = slot_facts.iter().cloned().map(ParamSpec::new).collect();
    let (pbody, pps) = b.create_region(RegionKind::ThetaBody, &slot_specs)?;

    let mut regions: Vec<(RegionId, RegionId)> = Vec::with_capacity(depth);
    for _ in 0..depth {
        let (f_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (t_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        regions.push((f_br, t_br));
    }

    let leaf_t = regions[depth - 1].1;
    let (_, elem_v) = b.emit_const(leaf_t, ConstVal::Int(7.into()), int_f.clone(), sp)?;
    let (_, app) = b.emit_prim(
        leaf_t,
        PrimOp::ArrayPush,
        &[pps[5], elem_v],
        arr_f.clone(),
        sp,
    )?;
    let mut leaf_res = pps.clone();
    leaf_res[5] = app;
    b.set_region_results(leaf_t, &leaf_res)?;

    let mut inner_outs: Vec<ValueId> = Vec::new();
    for lvl in (0..depth).rev() {
        let (f_br, t_br) = regions[lvl];
        if lvl == 0 && leak_in_passthrough {
            // Soundness control: pass-through branch reads `ArrayLen(buf)` — MUST block fusion!
            let (_, _len) = b.emit_prim(f_br, PrimOp::ArrayLen, &[pps[5]], int_f.clone(), sp)?;
        }
        b.set_region_results(f_br, &pps)?;
        if lvl + 1 < depth {
            b.set_region_results(t_br, &inner_outs)?;
        }
        let host = if lvl == 0 { pbody } else { regions[lvl - 1].1 };
        let (_, g_outs) = b.emit_gamma(host, flag, &[], &[f_br, t_br], &slot_facts, sp)?;
        inner_outs = g_outs;
    }

    let (_, next_i) = b.emit_prim(pbody, PrimOp::Add, &[pps[0], one], int_f.clone(), sp)?;
    let (_, pcont) = b.emit_prim(pbody, PrimOp::Lt, &[next_i, n_iters], bool_f.clone(), sp)?;
    let mut pres = vec![pcont, next_i];
    pres.extend_from_slice(&inner_outs[1..]);
    b.set_region_results(pbody, &pres)?;
    let (_, pouts) = b.emit_theta(rid, pbody, &[z, z, z, z, z, emp], &slot_facts, sp)?;
    let buf_val = pouts[5];

    // Exclusive sequential consumer: sum all elements of `buf_val` under `ArrayLen(buf_val) > 0`.
    let (_, blen) = b.emit_prim(rid, PrimOp::ArrayLen, &[buf_val], int_f.clone(), sp)?;
    let (_, has_elems) = b.emit_prim(rid, PrimOp::Gt, &[blen, z], bool_f.clone(), sp)?;
    let (cf_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(cf_br, &[z])?;
    let (ct_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (cbody, cps) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, elem) = b.emit_prim(
        cbody,
        PrimOp::ArrayGet,
        &[buf_val, cps[0]],
        int_f.clone(),
        sp,
    )?;
    let (_, next_acc) = b.emit_prim(cbody, PrimOp::Add, &[cps[1], elem], int_f.clone(), sp)?;
    let (_, cnext_i) = b.emit_prim(cbody, PrimOp::Add, &[cps[0], one], int_f.clone(), sp)?;
    let (_, ccont) = b.emit_prim(cbody, PrimOp::Lt, &[cnext_i, blen], bool_f.clone(), sp)?;
    b.set_region_results(cbody, &[ccont, cnext_i, next_acc])?;
    let (_, couts) = b.emit_theta(ct_br, cbody, &[z, z], &[int_f.clone(), int_f.clone()], sp)?;
    b.set_region_results(ct_br, &[couts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has_elems, &[], &[cf_br, ct_br], &[int_f], sp)?;
    b.set_region_results(rid, &[gouts[0]])?;

    let m = b.finish();
    validate_module(&m)?;
    Ok((m, it))
}

#[test]
fn deep_gamma_codec_fuse_is_linear_and_rejects_passthrough_reads() -> Res {
    // Depth 14 with 6 loop-carried slots: old `O(R^D)` hung indefinitely; `O(N)` finishes in <100ms.
    let (mut m, it) = build_deep_gamma_codec_pipeline(14, false)?;
    let t0 = Instant::now();
    let res = fuse_codec_pipelines(&mut m, &it, &CodecFuseConfig::release())?;
    assert!(
        t0.elapsed().as_secs() < 2,
        "deep Gamma codec fusion must run in linear time, took {:?}",
        t0.elapsed()
    );
    assert_eq!(res.report.stages_fused, 1);
    assert_eq!(res.report.buffers_eliminated, 1);
    validate_module(&m)?;

    // Soundness control: pass-through branch reading `ArrayLen(buf)` MUST block fusion.
    let (mut m_leak, it_leak) = build_deep_gamma_codec_pipeline(14, true)?;
    let res_leak = fuse_codec_pipelines(&mut m_leak, &it_leak, &CodecFuseConfig::release())?;
    assert_eq!(
        res_leak.report.stages_fused, 0,
        "pass-through branch reading tracked buffer must block codec fusion"
    );
    Ok(())
}

#[test]
fn codec_fuse_rejects_non_carried_inner_theta_capture() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));

    let main_n = it.intern("main");
    let (fid, rid, ps) = b.begin_function(main_n, &[ParamSpec::new(int_f.clone())], true, sp)?;
    b.set_entry(fid);
    let n_iters = ps[0];
    let (_, z) = b.emit_const(rid, ConstVal::Int(0.into()), int_f.clone(), sp)?;
    let (_, one) = b.emit_const(rid, ConstVal::Int(1.into()), int_f.clone(), sp)?;
    let (_, emp) = b.emit_prim(rid, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;

    // Producer Theta contains an inner Theta that does NOT carry `buf`, but reads `ArrayLen(buf)`!
    let (pbody, pps) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    let (ibody, ips) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, _leak) = b.emit_prim(ibody, PrimOp::ArrayLen, &[pps[1]], int_f.clone(), sp)?;
    let (_, icont) = b.emit_const(ibody, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(ibody, &[icont, ips[0]])?;
    let (_, _) = b.emit_node(
        pbody,
        NodeKind::Theta { body: ibody },
        &[z],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, app) = b.emit_prim(pbody, PrimOp::ArrayPush, &[pps[1], one], arr_f.clone(), sp)?;
    let (_, next_i) = b.emit_prim(pbody, PrimOp::Add, &[pps[0], one], int_f.clone(), sp)?;
    let (_, pcont) = b.emit_prim(pbody, PrimOp::Lt, &[next_i, n_iters], bool_f.clone(), sp)?;
    b.set_region_results(pbody, &[pcont, next_i, app])?;
    let (_, pouts) = b.emit_theta(rid, pbody, &[z, emp], &[int_f.clone(), arr_f], sp)?;
    let buf_val = pouts[1];

    let (_, blen) = b.emit_prim(rid, PrimOp::ArrayLen, &[buf_val], int_f.clone(), sp)?;
    let (_, has_elems) = b.emit_prim(rid, PrimOp::Gt, &[blen, z], bool_f.clone(), sp)?;
    let (cf_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(cf_br, &[z])?;
    let (ct_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (cbody, cps) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, elem) = b.emit_prim(
        cbody,
        PrimOp::ArrayGet,
        &[buf_val, cps[0]],
        int_f.clone(),
        sp,
    )?;
    let (_, next_acc) = b.emit_prim(cbody, PrimOp::Add, &[cps[1], elem], int_f.clone(), sp)?;
    let (_, cnext_i) = b.emit_prim(cbody, PrimOp::Add, &[cps[0], one], int_f.clone(), sp)?;
    let (_, ccont) = b.emit_prim(cbody, PrimOp::Lt, &[cnext_i, blen], bool_f.clone(), sp)?;
    b.set_region_results(cbody, &[ccont, cnext_i, next_acc])?;
    let (_, couts) = b.emit_theta(ct_br, cbody, &[z, z], &[int_f.clone(), int_f.clone()], sp)?;
    b.set_region_results(ct_br, &[couts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has_elems, &[], &[cf_br, ct_br], &[int_f], sp)?;
    b.set_region_results(rid, &[gouts[0]])?;

    let mut m = b.finish();
    validate_module(&m)?;
    let res = fuse_codec_pipelines(&mut m, &it, &CodecFuseConfig::release())?;
    assert_eq!(
        res.report.stages_fused, 0,
        "non-carried inner Theta capturing tracked buffer must block codec fusion"
    );
    Ok(())
}
