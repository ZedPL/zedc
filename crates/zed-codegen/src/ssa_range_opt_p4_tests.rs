//! Targeted unit tests for `ssa_range_opt`, `ssa_pvec_fast`, `ssa_o15b_fast`,
//! and `ssa_o15b_push` guards, UMP `Unique` elision, and `Range` scalarization.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_num::Int;
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan,
    NodeId, ParamSpec, PrimOp, RcOp, RegionId, RegionKind, ShareRoots, ShellRefill, ValueId,
    ZirModule, ZirType, plan_module_rc,
};

use crate::abi_map::{SsaVal, ValRepr, declare_rt_symbols, make_sig};
use crate::proof_opts::{NodeOptInfo, analyze_module_opts};
use crate::ssa_lower::{FuncLowerCtx, FuncValMap, LowerModuleCtx};
use crate::ssa_pvec_fast::{has_scalarizable_ranges, scalarize_non_escaping_ranges};
use crate::ssa_range_opt::{
    BitIdiom, classify_bit_idiom, fuse_range_bounds, is_congruent_zero_bitmask,
    is_redundant_bitmask, lea_scale_factor, region_const_bool, shl_const_fits_i64,
    try_emit_gamma_range_check as gamma_opt, try_emit_i64_superopt as i64_opt,
    try_emit_nested_select_gamma as select_opt, try_emit_range_check_fusion as range_opt,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn i64_f(lo: i64, hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(lo), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

fn with_fl_ctx(
    zir: &ZirModule,
    roots: Option<&ShareRoots>,
    mutate: impl FnOnce(&mut ModuleRcPlan) -> TestRes,
    run: impl FnOnce(&mut FuncLowerCtx<'_, '_, ObjectModule>),
) -> TestRes {
    let mut rc = plan_module_rc(zir)?;
    let opt = analyze_module_opts(zir, &rc, true);
    mutate(&mut rc)?;
    let isa = crate::host_isa(crate::OptLevel::Fast)?;
    let mut clif = ObjectModule::new(ObjectBuilder::new(isa, "p4", default_libcall_names())?);
    let rt = declare_rt_symbols(&mut clif)?;
    let share = crate::ssa_share::ShareLowerIndex::build(zir, roots, false)?;
    let mut fctx = clif.make_context();
    fctx.func.signature = make_sig(&clif, &[types::I64], &[types::I64]);
    let mut mctx = LowerModuleCtx {
        wavefront_2d_families: Default::default(),
        ct_rc_scopes: crate::ssa_flat_mut::CtRcScopeIndex::default(),
        zir,
        rc: &rc,
        opt: &opt,
        share,
        clif: &mut clif,
        rt,
        atoms: Default::default(),
        atoms_ptr: 0,
        atoms_data: None,
        funcs: Default::default(),
        rest_funcs: Default::default(),
        lambdas: Default::default(),
        blobs: Default::default(),
        names: None,
        record_debug: false,
        span_table: Vec::new(),
        debug_funcs: Vec::new(),
        val_uses: vec![0; zir.values.len()],
        clif_dump: None,
        inspect_capture: None,
        tail_calls_lowered: 0,
        loop_gen_thetas_lowered: 0,
        linalg_kernels_lowered: 0,
        val_map_scratch: FuncValMap::with_len(zir.values.len()),
        ext: Default::default(),
        par_bool: Default::default(),
        slp: Default::default(),
    };
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut fctx.func, &mut fb_ctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let ctx_val = builder.block_params(entry)[0];
    let mut fl = FuncLowerCtx {
        mctx: &mut mctx,
        builder,
        ctx_val,
        val_map: FuncValMap::with_len(zir.values.len()),
        tail_loop: None,
        restitute_mask: None,
        rc_ledger: Default::default(),
    };
    run(&mut fl);
    fl.builder.ins().return_(&[ctx_val]);
    fl.builder.finalize(fl.mctx.clif.target_config());
    Ok(())
}

#[test]
fn gamma_purity_and_region_guards() -> TestRes {
    let sp = zed_span::Span::synthetic();
    let (mut it, mut b) = (zed_intern::Interner::new(), ModuleBuilder::new());
    let (fb, gb) = (EdgeFact::typed(ZirType::Bool), RegionKind::GammaBranch);
    let at_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let ps_f = [i64_f(-100, 100), at_f.clone(), fb.clone()];
    let (_, root, ps) = b.begin_function(it.intern("g"), &ps_f.map(ParamSpec::new), true, sp)?;
    let (x, arr, bp) = (ps[0], ps[1], ps[2]);
    let (_, c10) = b.emit_const(root, ConstVal::Int(Int::from(10)), i64_f(10, 10), sp)?;
    let (_, ge10) = b.emit_prim(root, PrimOp::Ge, &[x, c10], fb.clone(), sp)?;
    let (mut r, mut ns) = (Vec::with_capacity(10), Vec::with_capacity(4));
    for _ in 0..4 {
        let (rid, _) = b.create_region(gb, &[])?;
        let (n, v) = b.emit_const(rid, ConstVal::Bool(false), fb.clone(), sp)?;
        b.set_region_results(rid, &[v])?;
        r.push(rid);
        ns.push(n);
    }
    for _ in 0..6 {
        let (rid, _) = b.create_region(gb, &[])?;
        b.set_region_results(rid, &[bp])?;
        r.push(rid);
    }
    b.emit_gamma(root, x, &[], &r, std::slice::from_ref(&fb), sp)?;
    let (r_np, _) = b.create_region(gb, &[])?;
    let (n_pr, vlen) = b.emit_prim(r_np, PrimOp::ArrayLen, &[arr], i64_f(0, 1000), sp)?;
    b.set_region_results(r_np, &[vlen])?;
    b.emit_gamma(root, bp, &[], &[r_np], &[i64_f(0, 1000)], sp)?;
    let (r_two, _) = b.create_region(gb, &[])?;
    b.set_region_results(r_two, &[bp, bp])?;
    b.emit_gamma(root, bp, &[], &[r_two], &[fb.clone(), fb], sp)?;
    let (r_ep, _) = b.create_region(gb, &[])?;
    b.set_region_results(r_ep, &[arr])?;
    let (_, g_ep) = b.emit_gamma(root, bp, &[], &[r_ep], &[at_f], sp)?;
    b.set_region_results(root, &[g_ep[0]])?;
    let zir = b.finish();
    let roots = ShareRoots::new()
        .with_parallel_region(r_ep)
        .with_parallel_node(n_pr);
    let mutate = |m: &mut ModuleRcPlan| -> TestRes {
        let (rs, nm, bad_n) = (&mut m.regions, &mut m.node_ops, NodeId(u32::MAX));
        rs.get_mut(r[3]).ok_or("r")?.exit_ops.push(RcOp::Drop(arr));
        rs.get_mut(r[5]).ok_or("r")?.entry_ops.push(RcOp::Drop(arr));
        rs.get_mut(r[6]).ok_or("r")?.exit_ops.push(RcOp::Dup(arr));
        rs.remove(r[8]);
        rs.get_mut(r[9]).ok_or("r")?.node_order.push(bad_n);
        rs.get_mut(r_ep).ok_or("r")?.exit_ops.clear();
        nm.get_mut(ns[1]).ok_or("n")?.pre.push(RcOp::Dup(arr));
        nm.get_mut(ns[2]).ok_or("n")?.post.push(RcOp::Drop(arr));
        nm.remove(n_pr);
        let rf = ShellRefill {
            agg: arr,
            value: arr,
            field_name: None,
            field_index: 0,
            slot_mask: 1,
        };
        m.refill_sites.insert(r[7], vec![rf]);
        Ok(())
    };
    with_fl_ctx(&zir, Some(&roots), mutate, |fl| {
        fl.mctx.ext.o15b.borrowed_tuple_gets.insert(arr);
        assert_eq!(region_const_bool(fl, r[3]), Some(false));
        fl.mctx.ext.o15b.borrowed_tuple_gets.clear();
        assert_eq!(region_const_bool(fl, r[3]), None);
        let ub = &[ValRepr::UnboxedBool];
        assert!(gamma_opt(fl, ge10, &[r[0]], &[], ub).is_none());
        assert!(gamma_opt(fl, ge10, &[r[0], r[0]], &[], &[ValRepr::UnboxedI64]).is_none());
        for bad in [RegionId(u32::MAX), r[8], r_two, r[5], r[6], r[7], r_ep] {
            assert!(gamma_opt(fl, ge10, &[bad, r[0]], &[], ub).is_none());
        }
        for bad in [r[1], r[2], r_np, r[9], r[4]] {
            assert!(gamma_opt(fl, ge10, &[r[0], bad], &[], ub).is_none());
        }
        assert!(gamma_opt(fl, bp, &[r[0], r[0]], &[], ub).is_none());
        assert!(gamma_opt(fl, ge10, &[r[4], r[4]], &[], ub).is_none());
        assert_eq!(region_const_bool(fl, RegionId(u32::MAX)), None);
        let cond = fl.builder.ins().iconst(types::I8, 1);
        assert!(matches!(
            select_opt(
                fl,
                cond,
                RegionId(u32::MAX),
                r[0],
                &[],
                ValRepr::UnboxedBool
            ),
            Ok(None)
        ));
        assert!(matches!(
            select_opt(fl, cond, r[9], r[0], &[], ValRepr::UnboxedBool),
            Ok(None)
        ));
    })
}

#[test]
fn congruence_nonneg_fusion_and_superopt_guards() -> TestRes {
    assert!(fuse_range_bounds(true, PrimOp::Gt, i64::MAX, PrimOp::Lt, i64::MAX).is_none());
    assert!(is_congruent_zero_bitmask(7, 0, 8) && !is_congruent_zero_bitmask(7, 1, 8));
    assert!(
        !is_congruent_zero_bitmask(7, 0, 1) && !is_congruent_zero_bitmask(7, 0, (1i128 << 63) + 1)
    );
    assert!(!is_congruent_zero_bitmask(7, 0, 6) && !is_congruent_zero_bitmask(8, 0, 8));
    let sp = zed_span::Span::synthetic();
    let (mut it, mut b) = (zed_intern::Interner::new(), ModuleBuilder::new());
    let (fi, fb, bi) = (
        i64_f(-100, 100),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::Int),
    );
    let cong = |rem, modulus| {
        bi.clone().with_domain(DomainSummary {
            congruence: Some(Congruence { rem, modulus }),
            ..Default::default()
        })
    };
    let ps_f = [
        fi.clone(),
        bi.clone(),
        bi.clone().with_domain(DomainSummary::bottom()),
        cong(Int::pow2(130), Int::from(0)),
        cong(Int::from(0), Int::pow2(130)),
        i64_f(0, i64::MAX),
        i64_f(i64::MIN, 0),
        cong(Int::from(0), Int::from(8)),
        i64_f(0, 500),
    ];
    let (_, root, ps) = b.begin_function(it.intern("s"), &ps_f.map(ParamSpec::new), true, sp)?;
    let mut cs = Vec::with_capacity(6);
    for k in [-1, 0, 2, 7, 10, 64, 9] {
        cs.push(
            b.emit_const(root, ConstVal::Int(Int::from(k)), i64_f(k, k), sp)?
                .1,
        );
    }
    let (_, ge0) = b.emit_prim(root, PrimOp::Ge, &[ps[0], cs[1]], fb.clone(), sp)?;
    let (_, lt0) = b.emit_prim(root, PrimOp::Lt, &[ps[0], cs[1]], fb.clone(), sp)?;
    let (_, lt_n) = b.emit_prim(root, PrimOp::Lt, &[ps[0], ps[8]], fb.clone(), sp)?;
    let (_, n_ge_x) = b.emit_prim(root, PrimOp::Ge, &[ps[8], ps[0]], fb.clone(), sp)?;
    let (_, ge_n) = b.emit_prim(root, PrimOp::Ge, &[ps[0], ps[8]], fb.clone(), sp)?;
    let (_, gt_n) = b.emit_prim(root, PrimOp::Gt, &[ps[0], ps[8]], fb.clone(), sp)?;
    let (_, ge10) = b.emit_prim(root, PrimOp::Ge, &[ps[0], cs[4]], fb.clone(), sp)?;
    let (_, not_b) = b.emit_prim(root, PrimOp::Not, &[ge10], fb.clone(), sp)?;
    let (_, bx_lt) = b.emit_prim(root, PrimOp::Lt, &[ps[1], cs[4]], fb.clone(), sp)?;
    let (_, c_lt_bx) = b.emit_prim(root, PrimOp::Lt, &[cs[4], ps[1]], fb.clone(), sp)?;
    let (_, lt64) = b.emit_prim(root, PrimOp::Lt, &[ps[0], cs[5]], fb.clone(), sp)?;
    let (_, lt10) = b.emit_prim(root, PrimOp::Lt, &[ps[0], cs[4]], fb.clone(), sp)?;
    let (_, ge64) = b.emit_prim(root, PrimOp::Ge, &[ps[0], cs[5]], fb.clone(), sp)?;
    let (_, le10) = b.emit_prim(root, PrimOp::Le, &[ps[0], cs[4]], fb.clone(), sp)?;
    let (_, gt10) = b.emit_prim(root, PrimOp::Gt, &[ps[0], cs[4]], fb.clone(), sp)?;
    let (_, c0_le_x) = b.emit_prim(root, PrimOp::Le, &[cs[1], ps[0]], fb, sp)?;
    let (_, mul2) = b.emit_prim(root, PrimOp::Mul, &[ps[0], cs[2]], fi.clone(), sp)?;
    let (_, mul9) = b.emit_prim(root, PrimOp::Mul, &[ps[0], cs[6]], fi, sp)?;
    b.set_region_results(root, &[cs[2]])?;
    let zir = b.finish();
    with_fl_ctx(
        &zir,
        None,
        |_| Ok(()),
        |fl| {
            let va = fl.builder.ins().iconst(types::I64, 5);
            let no_e = NodeOptInfo::default();
            let elide = NodeOptInfo {
                elide_overflow: true,
                ..no_e
            };
            assert!(range_opt(fl, PrimOp::And, &[ge10, ge10]).is_none());
            assert!(i64_opt(fl, PrimOp::Add, &[mul2, ps[5]], va, va, elide).is_none());
            fl.set_val(ps[0], SsaVal::I64(va));
            assert!(range_opt(fl, PrimOp::And, &[ge0, lt_n]).is_none());
            fl.set_val(ps[8], SsaVal::I64(va));
            assert!(range_opt(fl, PrimOp::And, &[ge0, lt_n]).is_some());
            assert!(range_opt(fl, PrimOp::And, &[n_ge_x, ge0]).is_some());
            assert!(range_opt(fl, PrimOp::Or, &[lt0, ge_n]).is_some());
            assert!(range_opt(fl, PrimOp::Or, &[gt_n, lt0]).is_some());
            assert!(range_opt(fl, PrimOp::And, &[ge10, lt_n]).is_none());
            assert!(range_opt(fl, PrimOp::And, &[lt_n, n_ge_x]).is_none());
            assert!(range_opt(fl, PrimOp::And, &[ge10]).is_none());
            for bad in [ValueId(u32::MAX), not_b, bx_lt, c_lt_bx] {
                assert!(range_opt(fl, PrimOp::And, &[bad, ge10]).is_none());
            }
            for bad in [ps[1], ps[2], ps[3], ps[4], ValueId(u32::MAX)] {
                assert!(i64_opt(fl, PrimOp::BitAnd, &[bad, cs[3]], va, va, no_e).is_none());
            }
            assert!(i64_opt(fl, PrimOp::BitAnd, &[ps[7], cs[3]], va, va, no_e).is_some());
            assert!(i64_opt(fl, PrimOp::BitOr, &[cs[0], ps[0]], va, va, no_e).is_some());
            assert!(i64_opt(fl, PrimOp::Add, &[ps[0], ps[0]], va, va, no_e).is_none());
            assert!(i64_opt(fl, PrimOp::Shr, &[ps[5], cs[5]], va, va, no_e).is_none());
            assert_eq!(shl_const_fits_i64(fl, ps[5], cs[2], false), None);
            assert_eq!(shl_const_fits_i64(fl, ps[6], cs[2], false), None);
            assert_eq!(shl_const_fits_i64(fl, ps[5], cs[5], true), None);
            assert!(range_opt(fl, PrimOp::And, &[lt64, ge10]).is_some());
            assert!(range_opt(fl, PrimOp::Or, &[ge64, lt10]).is_some());
            assert!(range_opt(fl, PrimOp::And, &[c0_le_x, le10]).is_some());
            assert!(range_opt(fl, PrimOp::Or, &[lt0, gt10]).is_some());
            assert!(i64_opt(fl, PrimOp::Add, &[mul9, ps[0]], va, va, elide).is_some());
            for op in [PrimOp::Sub, PrimOp::BitXor, PrimOp::BitAnd, PrimOp::BitOr] {
                assert!(i64_opt(fl, op, &[ps[0], ps[0]], va, va, no_e).is_some());
            }
            assert!(i64_opt(fl, PrimOp::BitOr, &[ps[0], cs[1]], va, va, no_e).is_some());
            assert!(i64_opt(fl, PrimOp::BitOr, &[cs[1], ps[0]], va, va, no_e).is_some());
            assert!(i64_opt(fl, PrimOp::BitAnd, &[ps[0], cs[0]], va, va, no_e).is_some());
        },
    )
}

#[test]
fn select_reprs_rotl32_bit_idioms_and_range_scalarizer() -> TestRes {
    let sp = zed_span::Span::synthetic();
    let (mut it, mut b) = (zed_intern::Interner::new(), ModuleBuilder::new());
    let (fi, fb, ff32, ff64) = (
        i64_f(0, 100),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::F32),
        EdgeFact::typed(ZirType::F64),
    );
    let fa = EdgeFact::typed(ZirType::Atom(Some(it.intern("ok"))));
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let pspecs = [fi.clone(), fb.clone(), ff32.clone(), ff64.clone(), fa].map(ParamSpec::new);
    let (_, r, ps) = b.begin_function(it.intern("all_cov"), &pspecs, true, sp)?;
    let mut ci = |v: i64, f: EdgeFact| {
        b.emit_const(r, ConstVal::Int(Int::from(v)), f, sp)
            .map(|x| x.1)
    };
    let (c1, c2) = (ci(1, i64_f(1, 1))?, ci(2, i64_f(2, 2))?);
    let (c5, c20) = (ci(5, i64_f(5, 5))?, ci(20, i64_f(20, 20))?);
    let fu = i64_f(0, 0xFFFF_FFFF);
    let (cm, ck7, ck25) = (
        ci(0xFFFF_FFFF, fu.clone())?,
        ci(7, i64_f(7, 7))?,
        ci(25, i64_f(25, 25))?,
    );
    let mut mk_br = |op: Option<(PrimOp, ValueId, ValueId, EdgeFact)>,
                     fb_v: ValueId|
     -> Result<RegionId, Box<dyn std::error::Error>> {
        let (rg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let v = match op {
            Some((o, a, c, f)) => b.emit_prim(rg, o, &[a, c], f, sp)?.1,
            None => fb_v,
        };
        b.set_region_results(rg, &[v])?;
        Ok(rg)
    };
    let r_shl = mk_br(Some((PrimOp::Shl, ps[0], c2, fi.clone())), c1)?;
    let r_shr = mk_br(Some((PrimOp::Shr, ps[0], c2, fi.clone())), c1)?;
    let r_bad = mk_br(Some((PrimOp::Div, ps[0], c2, fi.clone())), c1)?;
    let r_f32 = mk_br(Some((PrimOp::Add, ps[2], ps[2], ff32)), c1)?;
    let (r_f64, r_a) = (mk_br(None, ps[3])?, mk_br(None, ps[4])?);
    let (r_ci, r_ci2) = (mk_br(None, c1)?, mk_br(None, c1)?);
    let unk = [EdgeFact::unknown()];
    for brs in [[r_shl, r_shr], [r_bad, r_f64], [r_f32, r_a], [r_ci, r_ci2]] {
        let _ = b.emit_gamma(r, ps[1], &[], &brs, &unk, sp)?;
    }
    let shl7 = b
        .emit_prim(r, PrimOp::Shl, &[ps[0], ck7], fu.clone(), sp)?
        .1;
    let shr25 = b
        .emit_prim(r, PrimOp::Shr, &[ps[0], ck25], fu.clone(), sp)?
        .1;
    let m_r = b
        .emit_prim(r, PrimOp::BitAnd, &[shl7, cm], fu.clone(), sp)?
        .1;
    let m_l = b
        .emit_prim(r, PrimOp::BitAnd, &[cm, shl7], fu.clone(), sp)?
        .1;
    let xm1 = b.emit_prim(r, PrimOp::Sub, &[ps[0], c1], fi.clone(), sp)?.1;
    let m_bad = b.emit_prim(r, PrimOp::BitAnd, &[xm1, cm], fu, sp)?.1;
    let negx = b
        .emit_prim(r, PrimOp::Neg, &[ps[0]], EdgeFact::typed(ZirType::Int), sp)?
        .1;
    let hi_add = b
        .emit_prim(r, PrimOp::Add, &[ps[0], c20], fi.clone(), sp)?
        .1;
    let (rm_t, rm_f, f200) = (
        PrimOp::RangeMake { inclusive: true },
        PrimOp::RangeMake { inclusive: false },
        i64_f(0, 200),
    );
    let r_ok = b.emit_prim(r, rm_t, &[c5, hi_add], rng_f.clone(), sp)?.1;
    let sl_hi = b.emit_prim(r, PrimOp::Add, &[c5, ps[0]], fi, sp)?.1;
    let r_sl = b
        .emit_prim(r, PrimOp::RangeSlice, &[r_ok, c1, sl_hi], rng_f.clone(), sp)?
        .1;
    let r_len = b
        .emit_prim(r, PrimOp::RangeLen, &[r_sl], f200.clone(), sp)?
        .1;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f200.clone())])?;
    let _ = b.emit_prim(tb, PrimOp::RangeGet, &[r_sl, tp[0]], f200.clone(), sp)?;
    let nxt = b
        .emit_prim(tb, PrimOp::Add, &[tp[0], c1], f200.clone(), sp)?
        .1;
    let cond = b
        .emit_prim(tb, PrimOp::Lt, &[nxt, r_len], fb.clone(), sp)?
        .1;
    b.set_region_results(tb, &[cond, nxt])?;
    let _ = b.emit_theta(r, tb, &[c1], std::slice::from_ref(&f200), sp)?;
    let r_esc = b.emit_prim(r, rm_f, &[c1, c5], rng_f.clone(), sp)?.1;
    let r_esc_sl = b
        .emit_prim(r, PrimOp::RangeSlice, &[r_esc, c1, c5], rng_f.clone(), sp)?
        .1;
    let _ = b.emit_prim(r, PrimOp::RangeGet, &[r_esc_sl, c1], f200.clone(), sp)?;
    let p200 = [ParamSpec::new(f200.clone())];
    let (t0, tp0) = b.create_region(RegionKind::GammaBranch, &p200)?;
    let _ = b.emit_prim(t0, PrimOp::RangeGet, &[r_esc_sl, tp0[0]], f200.clone(), sp)?;
    let (r_emp, _) = b.create_region(RegionKind::GammaBranch, &p200)?;
    let _ = b.emit_gamma(r, ps[1], &[c1], &[t0, r_emp], &[], sp)?;
    for m in 0..2u8 {
        let (t, p) = b.create_region(RegionKind::ThetaBody, &p200)?;
        let _ = b.emit_prim(t, PrimOp::RangeGet, &[r_esc_sl, p[0]], f200.clone(), sp)?;
        let cond = if m == 0 {
            ps[1]
        } else {
            b.emit_prim(t, PrimOp::Not, &[ps[1]], fb.clone(), sp)?.1
        };
        b.set_region_results(t, &[cond, p[0]])?;
        let _ = b.emit_theta(r, t, &[c1], std::slice::from_ref(&f200), sp)?;
    }

    let v2 = b.emit_prim(r, PrimOp::Add, &[ps[0], ps[0]], f200, sp)?.1;
    for (a, hi) in [(c20, c5), (c1, v2), (c1, xm1)] {
        let _ = b.emit_prim(r, rm_f, &[a, hi], rng_f.clone(), sp)?;
    }
    b.set_region_results(r, &[r_len, r_esc])?;
    let mut zir = b.finish();
    assert!(has_scalarizable_ranges(&zir));
    with_fl_ctx(
        &zir,
        None,
        |_| Ok(()),
        |fl| {
            let (vb, vi, vc2) = (
                fl.builder.ins().iconst(types::I8, 1),
                fl.builder.ins().iconst(types::I64, 4),
                fl.builder.ins().iconst(types::I64, 2),
            );
            let (vf32, vf64) = (
                fl.builder.ins().f32const(1.0),
                fl.builder.ins().f64const(1.0),
            );
            fl.set_val(ps[0], SsaVal::I64(vi));
            fl.set_val(c1, SsaVal::I64(vc2));
            fl.set_val(c2, SsaVal::I64(vc2));
            fl.set_val(ps[1], SsaVal::Bool(vb));
            fl.set_val(ps[2], SsaVal::F32(vf32));
            fl.set_val(ps[3], SsaVal::F64(vf64));
            fl.set_val(ps[4], SsaVal::Atom(vi));
            let no_e = NodeOptInfo::default();
            assert!(i64_opt(fl, PrimOp::BitOr, &[m_r, shr25], vi, vi, no_e).is_some());
            assert!(i64_opt(fl, PrimOp::BitOr, &[shr25, m_l], vi, vi, no_e).is_some());
            assert!(i64_opt(fl, PrimOp::BitOr, &[m_bad, shr25], vi, vi, no_e).is_none());
            assert!(i64_opt(fl, PrimOp::BitOr, &[m_r, xm1], vi, vi, no_e).is_none());
            fl.set_val(ps[0], SsaVal::Bool(vb));
            assert!(i64_opt(fl, PrimOp::BitOr, &[m_r, shr25], vi, vi, no_e).is_none());
            fl.set_val(ps[0], SsaVal::I64(vi));
            assert!(
                region_const_bool(fl, r_emp).is_none() && region_const_bool(fl, r_ci).is_none()
            );
            assert_eq!(
                classify_bit_idiom(fl, ps[0], xm1),
                Some(BitIdiom::Blsr(ps[0]))
            );
            assert_eq!(
                classify_bit_idiom(fl, negx, ps[0]),
                Some(BitIdiom::Blsi(ps[0]))
            );
            for (t_r, f_r, repr, ok) in [
                (r_shl, r_shr, ValRepr::UnboxedI64, true),
                (r_bad, r_shr, ValRepr::UnboxedI64, false),
                (r_f32, r_f32, ValRepr::UnboxedF32, true),
                (r_f64, r_f64, ValRepr::UnboxedF64, true),
                (r_a, r_a, ValRepr::UnboxedAtom, true),
            ] {
                assert_eq!(
                    matches!(select_opt(fl, vb, t_r, f_r, &[], repr), Ok(Some(_))),
                    ok
                );
            }
        },
    )?;
    assert!(is_redundant_bitmask(7, 0, 7) && !is_redundant_bitmask(7, -1, 7));
    assert!(
        [2, 3, 4, 5, 8, 9]
            .into_iter()
            .all(|k| lea_scale_factor(k).is_some())
            && lea_scale_factor(7).is_none()
    );
    assert_eq!(scalarize_non_escaping_ranges(&mut zir), 2);
    assert_eq!(scalarize_non_escaping_ranges(&mut zir), 0);
    Ok(())
}
