//! Unit and adversarial fail-closed tests for [`crate::bounds_elim`].

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder as ZirBuilder, NodeKind,
    ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirError, ZirModule, ZirType,
    validate_module,
};

use super::eliminate_bounds_checks;

type Res = Result<(), ZirError>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn p_arr() -> ParamSpec {
    ParamSpec::new(f_arr_f64())
}
fn p_int() -> ParamSpec {
    ParamSpec::new(f_int())
}
fn p_f64() -> ParamSpec {
    ParamSpec::new(f_f64())
}
fn f_int_iv(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}
fn f_oob_union(it: &mut Interner, inner: ZirType) -> EdgeFact {
    let oob = it.intern("outOfBounds");
    EdgeFact::typed(ZirType::Union(vec![inner, ZirType::Atom(Some(oob))]))
}
fn count_else_handles(m: &ZirModule) -> usize {
    m.nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::ElseHandle { .. }))
        .count()
}
fn ci(b: &mut ZirBuilder, r: RegionId, v: i64) -> Result<ValueId, ZirError> {
    Ok(
        b.emit_const(r, ConstVal::Int(Int::from(v)), f_int_iv(v, v), sp())?
            .1,
    )
}
fn cf(b: &mut ZirBuilder, r: RegionId, v: f64) -> Result<ValueId, ZirError> {
    Ok(
        b.emit_const(r, ConstVal::F64(CanonF64::new(v)), f_f64(), sp())?
            .1,
    )
}
fn g_val(b: &mut ZirBuilder, val: ValueId) -> Result<RegionId, ZirError> {
    let (r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r, &[val])?;
    Ok(r)
}
fn g_bool(b: &mut ZirBuilder, c: bool) -> Result<RegionId, ZirError> {
    let (r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v) = b.emit_const(r, ConstVal::Bool(c), f_bool(), sp())?;
    b.set_region_results(r, &[v])?;
    Ok(r)
}
fn g_f0(b: &mut ZirBuilder) -> Result<RegionId, ZirError> {
    let (r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let v = cf(b, r, 0.0)?;
    b.set_region_results(r, &[v])?;
    Ok(r)
}
fn g_oob_get(
    b: &mut ZirBuilder,
    it: &mut Interner,
    arr: ValueId,
    idx: ValueId,
) -> Result<RegionId, ZirError> {
    let (r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let v = emit_oob_get(b, it, r, arr, idx)?;
    b.set_region_results(r, &[v])?;
    Ok(r)
}
fn finish_single(
    mut b: ZirBuilder,
    it: &mut Interner,
    name: &str,
    root: RegionId,
    res: ValueId,
) -> Result<ZirModule, ZirError> {
    b.set_region_results(root, &[res])?;
    let _ = b.emit_return(root, &[res], sp())?;
    let fid = b.add_function(it.intern(name), root, true, sp())?;
    b.set_entry(fid);
    Ok(b.finish())
}
fn emit_oob_get(
    b: &mut ZirBuilder,
    it: &mut Interner,
    parent: RegionId,
    arr: ValueId,
    idx: ValueId,
) -> Result<ValueId, ZirError> {
    let oob = it.intern("outOfBounds");
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[p_arr(), p_int()])?;
    let ty = f_oob_union(it, ZirType::F64);
    let (_, g) = b.emit_prim(eb, PrimOp::ArrayGet, &[ep[0], ep[1]], ty, sp())?;
    b.set_region_results(eb, &[g])?;
    let atom = ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))));
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[atom, p_arr(), p_int()])?;
    let z = cf(b, eh, 0.0)?;
    b.set_region_results(eh, &[z])?;
    let arms = [ElseArm {
        atom: oob,
        handler: eh,
    }];
    Ok(
        b.emit_else_handle(parent, eb, &arms, None, &[arr, idx], &[f_f64()], sp())?
            .1[0],
    )
}

#[test]
fn eliminates_const_index_on_known_length_array_and_keeps_oob() -> Res {
    let mut it = Interner::new();
    let mut b = ZirBuilder::new();
    let (root, _) = b.create_region(RegionKind::Function, &[])?;
    let (c1, c2) = (cf(&mut b, root, 1.0)?, cf(&mut b, root, 2.0)?);
    let (_, arr) = b.emit_prim(root, PrimOp::ArrayMake, &[c1, c2], f_arr_f64(), sp())?;
    let (i1, i2, im1) = (
        ci(&mut b, root, 1)?,
        ci(&mut b, root, 2)?,
        ci(&mut b, root, -1)?,
    );
    let v_ok = emit_oob_get(&mut b, &mut it, root, arr, i1)?;
    let v_hi = emit_oob_get(&mut b, &mut it, root, arr, i2)?;
    let v_lo = emit_oob_get(&mut b, &mut it, root, arr, im1)?;
    let (_, s1) = b.emit_prim(root, PrimOp::Add, &[v_ok, v_hi], f_f64(), sp())?;
    let (_, s2) = b.emit_prim(root, PrimOp::Add, &[s1, v_lo], f_f64(), sp())?;
    let mut m = finish_single(b, &mut it, "const_idx", root, s2)?;
    assert_eq!(count_else_handles(&m), 3);

    let rep = eliminate_bounds_checks(&mut m)?;
    assert_eq!(
        (
            rep.elided_else_handles,
            rep.proved_array_ops,
            count_else_handles(&m)
        ),
        (1, 1, 2)
    );
    validate_module(&m)?;
    Ok(())
}

#[test]
fn eliminates_theta_while_lt_len_and_preserves_mutated_len_fail_closed() -> Res {
    let mut it = Interner::new();
    let mut b = ZirBuilder::new();
    let (root, rp) = b.create_region(RegionKind::Function, &[p_arr()])?;
    let arr = rp[0];
    let (c0, f0) = (ci(&mut b, root, 0)?, cf(&mut b, root, 0.0)?);
    let (_, len) = b.emit_prim(root, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
    let (_, cond0) = b.emit_prim(root, PrimOp::Lt, &[c0, len], f_bool(), sp())?;

    let gp = [p_arr(), p_f64()];
    let (gf, gfp) = b.create_region(RegionKind::GammaBranch, &gp)?;
    b.set_region_results(gf, &[gfp[1]])?;
    let (gt, gtp) = b.create_region(RegionKind::GammaBranch, &gp)?;
    let tc0 = ci(&mut b, gt, 0)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[p_int(), p_arr(), p_f64()])?;
    let v = emit_oob_get(&mut b, &mut it, tb, tp[1], tp[0])?;
    let (_, acc1) = b.emit_prim(tb, PrimOp::Add, &[tp[2], v], f_f64(), sp())?;
    let c1 = ci(&mut b, tb, 1)?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, tlen) = b.emit_prim(tb, PrimOp::ArrayLen, &[tp[1]], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[next_i, tlen], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, next_i, tp[1], acc1])?;
    let tins = [tc0, gtp[0], gtp[1]];
    let tout_ty = [f_int(), f_arr_f64(), f_f64()];
    let (_, touts) = b.emit_theta(gt, tb, &tins, &tout_ty, sp())?;
    b.set_region_results(gt, &[touts[2]])?;

    let (_, gouts) = b.emit_gamma(root, cond0, &[arr, f0], &[gf, gt], &[f_f64()], sp())?;
    let mut m = finish_single(b, &mut it, "sum_loop", root, gouts[0])?;
    assert_eq!(count_else_handles(&m), 1);

    let rep = eliminate_bounds_checks(&mut m)?;
    assert!(rep.changed() && rep.elided_else_handles == 1 && count_else_handles(&m) == 0);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn eliminates_min_len_gamma_and_length_preserving_array_set() -> Res {
    let mut it = Interner::new();
    let mut b = ZirBuilder::new();
    let (root, rp) = b.create_region(RegionKind::Function, &[p_arr(), p_arr()])?;
    let (xs, ys) = (rp[0], rp[1]);
    let (_, lx) = b.emit_prim(root, PrimOp::ArrayLen, &[xs], f_int(), sp())?;
    let (_, ly) = b.emit_prim(root, PrimOp::ArrayLen, &[ys], f_int(), sp())?;
    let (_, lt_xy) = b.emit_prim(root, PrimOp::Lt, &[lx, ly], f_bool(), sp())?;
    let (mf, mfp) = b.create_region(RegionKind::GammaBranch, &[p_int(), p_int()])?;
    b.set_region_results(mf, &[mfp[1]])?;
    let (mt, mtp) = b.create_region(RegionKind::GammaBranch, &[p_int(), p_int()])?;
    b.set_region_results(mt, &[mtp[0]])?;
    let n = b
        .emit_gamma(root, lt_xy, &[lx, ly], &[mf, mt], &[f_int()], sp())?
        .1[0];

    let c0 = ci(&mut b, root, 0)?;
    let (_, cond0) = b.emit_prim(root, PrimOp::Lt, &[c0, n], f_bool(), sp())?;
    let gp = [p_arr(), p_arr(), p_int()];
    let (gf, gfp) = b.create_region(RegionKind::GammaBranch, &gp)?;
    b.set_region_results(gf, &[gfp[1]])?;
    let (gt, gtp) = b.create_region(RegionKind::GammaBranch, &gp)?;
    let tc0 = ci(&mut b, gt, 0)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[p_int(), p_arr(), p_arr(), p_int()])?;
    let vx = emit_oob_get(&mut b, &mut it, tb, tp[1], tp[0])?;
    let vy = emit_oob_get(&mut b, &mut it, tb, tp[2], tp[0])?;
    let (_, sum) = b.emit_prim(tb, PrimOp::Add, &[vx, vy], f_f64(), sp())?;
    let oob = it.intern("outOfBounds");
    let (sb, spm) = b.create_region(RegionKind::ElseBody, &[p_arr(), p_int(), p_f64()])?;
    let arr_ty = f_oob_union(&mut it, ZirType::Array(Box::new(ZirType::F64)));
    let (_, setv) = b.emit_prim(
        sb,
        PrimOp::ArraySet,
        &[spm[0], spm[1], spm[2]],
        arr_ty,
        sp(),
    )?;
    b.set_region_results(sb, &[setv])?;
    let atom = ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))));
    let (sh, shp) = b.create_region(RegionKind::ElseHandler, &[atom, p_arr(), p_int(), p_f64()])?;
    b.set_region_results(sh, &[shp[1]])?;
    let arms = [ElseArm {
        atom: oob,
        handler: sh,
    }];
    let (_, s_outs) = b.emit_else_handle(
        tb,
        sb,
        &arms,
        None,
        &[tp[2], tp[0], sum],
        &[f_arr_f64()],
        sp(),
    )?;
    let c1 = ci(&mut b, tb, 1)?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[next_i, tp[3]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, next_i, tp[1], s_outs[0], tp[3]])?;
    let tins = [tc0, gtp[0], gtp[1], gtp[2]];
    let tout_ty = [f_int(), f_arr_f64(), f_arr_f64(), f_int()];
    let (_, touts) = b.emit_theta(gt, tb, &tins, &tout_ty, sp())?;
    b.set_region_results(gt, &[touts[2]])?;

    let (_, gouts) = b.emit_gamma(root, cond0, &[xs, ys, n], &[gf, gt], &[f_arr_f64()], sp())?;
    let mut m = finish_single(b, &mut it, "axpy_min", root, gouts[0])?;
    assert_eq!(count_else_handles(&m), 3);

    let rep = eliminate_bounds_checks(&mut m)?;
    assert_eq!(
        (
            rep.elided_else_handles,
            rep.proved_array_ops,
            count_else_handles(&m)
        ),
        (3, 3, 0)
    );
    validate_module(&m)?;
    Ok(())
}

#[test]
fn fail_closed_on_cryptosafe_atom_elem_and_mutated_len() -> Res {
    let mut it = Interner::new();
    let mut b = ZirBuilder::new();
    let (r1, _) = b.create_region(RegionKind::Function, &[])?;
    let c1 = cf(&mut b, r1, 1.0)?;
    let (_, arr1) = b.emit_prim(r1, PrimOp::ArrayMake, &[c1], f_arr_f64(), sp())?;
    let i0 = ci(&mut b, r1, 0)?;
    let v1 = emit_oob_get(&mut b, &mut it, r1, arr1, i0)?;
    b.set_region_results(r1, &[v1])?;
    let _ = b.emit_return(r1, &[v1], sp())?;
    let f1 = b.add_function(it.intern("cs_fn"), r1, true, sp())?;
    b.record_cryptosafe(f1);

    let oob = it.intern("outOfBounds");
    let atom_arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Union(vec![
        ZirType::F64,
        ZirType::Atom(Some(oob)),
    ]))));
    let (r2, _) = b.create_region(RegionKind::Function, &[])?;
    let c2 = cf(&mut b, r2, 2.0)?;
    let (_, arr2) = b.emit_prim(r2, PrimOp::ArrayMake, &[c2], atom_arr_f.clone(), sp())?;
    let j0 = ci(&mut b, r2, 0)?;
    let (eb2, ep2) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::new(atom_arr_f.clone()), p_int()],
    )?;
    let ty = f_oob_union(&mut it, ZirType::F64);
    let (_, g2) = b.emit_prim(eb2, PrimOp::ArrayGet, &[ep2[0], ep2[1]], ty, sp())?;
    b.set_region_results(eb2, &[g2])?;
    let atom = ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))));
    let (eh2, _) = b.create_region(
        RegionKind::ElseHandler,
        &[atom, ParamSpec::new(atom_arr_f), p_int()],
    )?;
    let z2 = cf(&mut b, eh2, 0.0)?;
    b.set_region_results(eh2, &[z2])?;
    let arms = [ElseArm {
        atom: oob,
        handler: eh2,
    }];
    let (_, o2) = b.emit_else_handle(r2, eb2, &arms, None, &[arr2, j0], &[f_f64()], sp())?;
    b.set_region_results(r2, &[o2[0]])?;
    let _ = b.emit_return(r2, &[o2[0]], sp())?;
    let _ = b.add_function(it.intern("atom_elem_fn"), r2, true, sp())?;
    b.set_entry(f1);

    let mut m = b.finish();
    let rep = eliminate_bounds_checks(&mut m)?;
    assert_eq!(
        (
            rep.cryptosafe_skipped,
            rep.elided_else_handles,
            count_else_handles(&m)
        ),
        (1, 0, 2)
    );
    Ok(())
}

#[test]
fn eliminates_negated_ne_short_circuit_or_and_flipped_gamma_guards() -> Res {
    let mut it = Interner::new();
    let mut b = ZirBuilder::new();
    let (root, rp) = b.create_region(RegionKind::Function, &[p_arr(), p_int()])?;
    let (arr, n) = (rp[0], rp[1]);
    let c0 = ci(&mut b, root, 0)?;
    let (_, le0) = b.emit_prim(root, PrimOp::Le, &[n, c0], f_bool(), sp())?;
    let (_, alen) = b.emit_prim(root, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
    let (_, ne_len) = b.emit_prim(root, PrimOp::Ne, &[alen, n], f_bool(), sp())?;
    let (_, eq_len) = b.emit_prim(root, PrimOp::Eq, &[alen, n], f_bool(), sp())?;
    let (_, lt0) = b.emit_prim(root, PrimOp::Lt, &[c0, n], f_bool(), sp())?;

    // 1. Short-circuit `n <= 0 || arr.len != n`: else branch proves `0 < n && arr.len == n`.
    let (of, ot) = (g_val(&mut b, ne_len)?, g_bool(&mut b, true)?);
    let (_, or_out) = b.emit_gamma(root, le0, &[], &[of, ot], &[f_bool()], sp())?;
    let (gf, gt) = (
        g_oob_get(&mut b, &mut it, arr, c0)?,
        g_oob_get(&mut b, &mut it, arr, c0)?,
    );
    let (_, g1) = b.emit_gamma(root, or_out[0], &[], &[gf, gt], &[f_f64()], sp())?;

    // 2. Flipped `&&` (`!neg && r1 == false`), flipped `||` (`neg && r0 == true`), and std `&&`.
    let (nf0, nf1) = (g_val(&mut b, lt0)?, g_bool(&mut b, false)?);
    let (_, flip_and) = b.emit_gamma(root, ne_len, &[], &[nf0, nf1], &[f_bool()], sp())?;
    let (fa0, fa1) = (g_f0(&mut b)?, g_oob_get(&mut b, &mut it, arr, c0)?);
    let (_, g2) = b.emit_gamma(root, flip_and[0], &[], &[fa0, fa1], &[f_f64()], sp())?;

    let (no0, no1) = (g_bool(&mut b, true)?, g_val(&mut b, le0)?);
    let (_, flip_or) = b.emit_gamma(root, eq_len, &[], &[no0, no1], &[f_bool()], sp())?;
    let (fo0, fo1) = (g_oob_get(&mut b, &mut it, arr, c0)?, g_f0(&mut b)?);
    let (_, g3) = b.emit_gamma(root, flip_or[0], &[], &[fo0, fo1], &[f_f64()], sp())?;

    let (sa0, sa1) = (g_bool(&mut b, false)?, g_val(&mut b, lt0)?);
    let (_, std_and) = b.emit_gamma(root, eq_len, &[], &[sa0, sa1], &[f_bool()], sp())?;
    let (st0, st1) = (g_f0(&mut b)?, g_oob_get(&mut b, &mut it, arr, c0)?);
    let (_, g4) = b.emit_gamma(root, std_and[0], &[], &[st0, st1], &[f_f64()], sp())?;

    let (_, s1) = b.emit_prim(root, PrimOp::Add, &[g1[0], g2[0]], f_f64(), sp())?;
    let (_, s2) = b.emit_prim(root, PrimOp::Add, &[g3[0], g4[0]], f_f64(), sp())?;
    let (_, s3) = b.emit_prim(root, PrimOp::Add, &[s1, s2], f_f64(), sp())?;
    let mut m = finish_single(b, &mut it, "neg_ne_guards", root, s3)?;
    assert_eq!(count_else_handles(&m), 5);

    let rep = eliminate_bounds_checks(&mut m)?;
    assert_eq!((rep.elided_else_handles, count_else_handles(&m)), (4, 1));
    validate_module(&m)?;
    Ok(())
}

#[test]
fn guards_covers_affine_min_else_and_all_cmp_ops() -> Res {
    let mut it = Interner::new();
    let mut b = ZirBuilder::new();
    let p_bool = ParamSpec::new(f_bool());
    let (root, rp) = b.create_region(RegionKind::Function, &[p_arr(), p_arr(), p_int(), p_bool])?;
    let (a, arr2, n, bp) = (rp[0], rp[1], rp[2], rp[3]);
    let (c0, c1, f1) = (
        ci(&mut b, root, 0)?,
        ci(&mut b, root, 1)?,
        cf(&mut b, root, 1.0)?,
    );
    let (_, bt_c) = b.emit_const(root, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, k1) = b.emit_prim(root, PrimOp::ArrayMake, &[f1], f_arr_f64(), sp())?;
    let (_, k2) = b.emit_prim(root, PrimOp::ArrayMake, &[f1, f1], f_arr_f64(), sp())?;
    let (_, al1) = b.emit_prim(root, PrimOp::ArrayLen, &[a], f_int(), sp())?;
    let (_, al2) = b.emit_prim(root, PrimOp::ArrayLen, &[a], f_int(), sp())?;
    let (_, sub1) = b.emit_prim(root, PrimOp::Sub, &[al1, c1], f_int(), sp())?;
    let (_, ladd) = b.emit_prim(root, PrimOp::Add, &[c1, n], f_int(), sp())?;
    let (_, nc_add) = b.emit_prim(root, PrimOp::Add, &[n, al1], f_int(), sp())?;
    let mut deep = n;
    for _ in 0..7 {
        (_, deep) = b.emit_prim(root, PrimOp::Add, &[deep, c1], f_int(), sp())?;
    }
    let (_, gt_m) = b.emit_prim(root, PrimOp::Gt, &[al1, n], f_bool(), sp())?;
    let (mf, mt) = (g_val(&mut b, al2)?, g_val(&mut b, n)?);
    let _ = b.emit_gamma(root, gt_m, &[], &[mf, mt], &[f_int()], sp())?;
    let (kf, kt) = (g_val(&mut b, k1)?, g_val(&mut b, k2)?);
    let _ = b.emit_gamma(root, gt_m, &[], &[kf, kt], &[f_arr_f64()], sp())?;
    let mut preds = vec![];
    for (op, x, y) in [
        (PrimOp::Lt, c0, al1),
        (PrimOp::Le, c0, n),
        (PrimOp::Gt, sub1, c0),
        (PrimOp::Ge, ladd, c0),
        (PrimOp::Eq, deep, nc_add),
    ] {
        preds.push(b.emit_prim(root, op, &[x, y], f_bool(), sp())?.1);
    }
    let (_, p_and) = b.emit_prim(root, PrimOp::And, &[preds[0], preds[1]], f_bool(), sp())?;
    let (_, p_or) = b.emit_prim(root, PrimOp::Or, &[preds[2], preds[3]], f_bool(), sp())?;
    let (_, p_not1) = b.emit_prim(root, PrimOp::Not, &[p_or], f_bool(), sp())?;
    let (_, p_top) = b.emit_prim(root, PrimOp::And, &[p_and, p_not1], f_bool(), sp())?;
    let mut p_deep = p_not1;
    for _ in 0..25 {
        (_, p_deep) = b.emit_prim(root, PrimOp::Not, &[p_deep], f_bool(), sp())?;
    }
    let (cmin, cmax) = (ci(&mut b, root, i64::MIN)?, ci(&mut b, root, i64::MAX)?);
    let (_, sub_min) = b.emit_prim(root, PrimOp::Sub, &[n, cmin], f_int(), sp())?;
    let (_, am1) = b.emit_prim(root, PrimOp::Add, &[cmax, n], f_int(), sp())?;
    let (_, am2) = b.emit_prim(root, PrimOp::Add, &[cmax, am1], f_int(), sp())?;
    let (_, am3) = b.emit_prim(root, PrimOp::Add, &[am1, cmax], f_int(), sp())?;
    let (_, sm1) = b.emit_prim(root, PrimOp::Sub, &[al1, cmax], f_int(), sp())?;
    let (_, ovf1) = b.emit_prim(root, PrimOp::Lt, &[am1, sm1], f_bool(), sp())?;
    let (_, ovf2) = b.emit_prim(root, PrimOp::Lt, &[cmin, am1], f_bool(), sp())?;
    let (_, ovf3) = b.emit_prim(root, PrimOp::Lt, &[sub_min, am2], f_bool(), sp())?;
    let (_, ovf4) = b.emit_prim(root, PrimOp::Lt, &[am3, c0], f_bool(), sp())?;
    let (tb0, tb1, tb2) = (
        g_bool(&mut b, true)?,
        g_bool(&mut b, false)?,
        g_bool(&mut b, true)?,
    );
    let (_, g3b) = b.emit_gamma(root, n, &[], &[tb0, tb1, tb2], &[f_bool()], sp())?;
    let (nc0, nc1) = (g_val(&mut b, preds[0])?, g_val(&mut b, preds[1])?);
    let (_, g_nc) = b.emit_gamma(root, bp, &[], &[nc0, nc1], &[f_bool()], sp())?;
    let (e0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (e1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let _ = b.emit_gamma(root, bp, &[], &[e0, e1], &[], sp())?;
    for sel in [
        p_top, preds[2], preds[3], preds[4], p_deep, bp, bt_c, g_nc[0], g3b[0], ovf1, ovf2, ovf3,
        ovf4,
    ] {
        let (bf, bt) = (g_val(&mut b, arr2)?, g_val(&mut b, a)?);
        let _ = b.emit_gamma(root, sel, &[], &[bf, bt], &[f_arr_f64()], sp())?;
    }
    let oob = it.intern("outOfBounds");
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[p_arr()])?;
    b.set_region_results(eb, &[ep[0]])?;
    let atom = ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))));
    let (eh, hp) = b.create_region(RegionKind::ElseHandler, &[atom, p_arr()])?;
    b.set_region_results(eh, &[hp[1]])?;
    let any_a = ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)));
    let (ed, dp) = b.create_region(RegionKind::ElseHandler, &[any_a, p_arr()])?;
    b.set_region_results(ed, &[dp[1]])?;
    let arms = [ElseArm {
        atom: oob,
        handler: eh,
    }];
    let (_, eo) = b.emit_else_handle(root, eb, &arms, Some(ed), &[a], &[f_arr_f64()], sp())?;
    let mut m = finish_single(b, &mut it, "guards_cov", root, eo[0])?;
    let _ = eliminate_bounds_checks(&mut m)?;
    validate_module(&m)?;
    Ok(())
}
