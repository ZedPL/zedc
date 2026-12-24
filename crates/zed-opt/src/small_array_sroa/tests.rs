//! Unit tests for [`crate::small_array_sroa`] covering direct `ArrayLen` / `ArrayGet`
//! folding, `#outOfBounds` preservation, escaping arrays, `@cryptosafe` isolation,
//! `ArrayConcat` unrolling, `flatMap` `SeqConcat` promotion, and counted `0..k` `Theta` unrolling.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId,
    RegionKind, ZirError, ZirModule, ZirType,
};

use super::{sroa_small_arrays, sroa_small_arrays_validated};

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

fn count_op(module: &ZirModule, target: PrimOp) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| n.kind == NodeKind::Prim(target))
        .count()
}

#[test]
fn folds_array_len_and_in_bounds_get_and_eliminates_make() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(f_int())])?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c2) = b.emit_const(body, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, x1) = b.emit_prim(body, PrimOp::Add, &[ps[0], c1], f_int(), sp())?;
    let (_, arr) = b.emit_prim(body, PrimOp::ArrayMake, &[ps[0], x1, c2], f_arr_int(), sp())?;
    let (_, len) = b.emit_prim(body, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
    let (_, g0) = b.emit_prim(body, PrimOp::ArrayGet, &[arr, c0], f_int(), sp())?;
    let (_, g1) = b.emit_prim(body, PrimOp::ArrayGet, &[arr, c1], f_int(), sp())?;
    let (_, s0) = b.emit_prim(body, PrimOp::Add, &[g0, g1], f_int(), sp())?;
    let (_, res) = b.emit_prim(body, PrimOp::Add, &[s0, len], f_int(), sp())?;
    b.set_region_results(body, &[res])?;
    let mut m = finish_fn(b, body, "f")?;

    let rep = sroa_small_arrays(&mut m)?;
    assert_eq!(rep.array_lens_folded, 1);
    assert_eq!(rep.array_gets_folded, 2);
    assert_eq!(rep.array_makes_eliminated, 1);
    assert_eq!(count_op(&m, PrimOp::ArrayMake), 0);
    assert_eq!(count_op(&m, PrimOp::ArrayLen), 0);
    assert_eq!(count_op(&m, PrimOp::ArrayGet), 0);
    Ok(())
}

#[test]
fn preserves_out_of_bounds_and_escaping_and_large_arrays() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(f_int())])?;
    let (_, c5) = b.emit_const(body, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, cm1) = b.emit_const(body, ConstVal::Int(Int::from(-1)), f_int(), sp())?;
    let (_, arr) = b.emit_prim(body, PrimOp::ArrayMake, &[ps[0], c5], f_arr_int(), sp())?;
    let (_, oob_hi) = b.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[arr, c5],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (_, oob_lo) = b.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[arr, cm1],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (_, dyn_g) = b.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[arr, ps[0]],
        EdgeFact::unknown(),
        sp(),
    )?;
    let nine = [ps[0]; 9];
    let (_, big) = b.emit_prim(body, PrimOp::ArrayMake, &nine, f_arr_int(), sp())?;
    let (_, blen) = b.emit_prim(body, PrimOp::ArrayLen, &[big], f_int(), sp())?;
    let (_, s0) = b.emit_prim(
        body,
        PrimOp::Add,
        &[oob_hi, oob_lo],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (_, s1) = b.emit_prim(body, PrimOp::Add, &[s0, dyn_g], EdgeFact::unknown(), sp())?;
    let (_, res) = b.emit_prim(body, PrimOp::Add, &[s1, blen], EdgeFact::unknown(), sp())?;
    b.set_region_results(body, &[res])?;
    let mut m = finish_fn(b, body, "g")?;

    let rep = sroa_small_arrays(&mut m)?;
    assert!(!rep.changed());
    assert_eq!(count_op(&m, PrimOp::ArrayMake), 2);
    assert_eq!(count_op(&m, PrimOp::ArrayGet), 3);
    Ok(())
}

#[test]
fn skips_cryptosafe_functions() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(f_int())])?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, arr) = b.emit_prim(body, PrimOp::ArrayMake, &[ps[0], c0], f_arr_int(), sp())?;
    let (_, g0) = b.emit_prim(body, PrimOp::ArrayGet, &[arr, c0], f_int(), sp())?;
    b.set_region_results(body, &[g0])?;
    let mut m = finish_fn(b, body, "ct")?;
    if let Some(fid) = m.entry {
        m.cryptosafe_funcs.push(fid);
    }

    let rep = sroa_small_arrays(&mut m)?;
    assert!(!rep.changed());
    assert_eq!(count_op(&m, PrimOp::ArrayMake), 1);
    Ok(())
}

#[test]
fn unrolls_array_concat_and_eliminates_temp_make() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
    )?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, x1) = b.emit_prim(body, PrimOp::Add, &[ps[1], c1], f_int(), sp())?;
    let (_, tmp) = b.emit_prim(body, PrimOp::ArrayMake, &[ps[1], x1], f_arr_int(), sp())?;
    let (_, cat) = b.emit_prim(body, PrimOp::ArrayConcat, &[ps[0], tmp], f_arr_int(), sp())?;
    let (_, empty) = b.emit_prim(body, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, cat2) = b.emit_prim(body, PrimOp::ArrayConcat, &[cat, empty], f_arr_int(), sp())?;
    b.set_region_results(body, &[cat2])?;
    let mut m = finish_fn(b, body, "concat_fn")?;

    let rep = sroa_small_arrays(&mut m)?;
    assert_eq!(rep.concats_unrolled, 2);
    assert_eq!(rep.array_makes_eliminated, 2);
    assert_eq!(count_op(&m, PrimOp::ArrayConcat), 0);
    assert_eq!(count_op(&m, PrimOp::ArrayPush), 2);
    Ok(())
}

#[test]
fn unrolls_counted_theta_over_small_array_make() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
    )?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c10) = b.emit_const(body, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, c20) = b.emit_const(body, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    let (_, arr) = b.emit_prim(
        body,
        PrimOp::ArrayMake,
        &[ps[1], c10, c20],
        f_arr_int(),
        sp(),
    )?;
    let (_, len) = b.emit_prim(body, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
    let (th, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, el) = b.emit_prim(th, PrimOp::ArrayGet, &[arr, tp[0]], f_int(), sp())?;
    let (_, next_acc) = b.emit_prim(th, PrimOp::ArrayPush, &[tp[1], el], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(th, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, next_i) = b.emit_prim(th, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cond) = b.emit_prim(th, PrimOp::Lt, &[next_i, len], f_bool(), sp())?;
    b.set_region_results(th, &[cond, next_i, next_acc])?;
    let (_, outs) = b.emit_theta(body, th, &[c0, ps[0]], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(body, &[outs[1]])?;
    let mut m = finish_fn(b, body, "theta_fn")?;

    let rep = sroa_small_arrays(&mut m)?;
    assert_eq!(rep.array_lens_folded, 1);
    assert_eq!(rep.theta_loops_unrolled, 1);
    assert_eq!(rep.array_makes_eliminated, 1);
    assert_eq!(count_op(&m, PrimOp::ArrayMake), 0);
    assert_eq!(count_op(&m, PrimOp::ArrayPush), 3);
    assert_eq!(count_op(&m, PrimOp::ArrayGet), 0);
    Ok(())
}

#[test]
fn promotes_flatmap_seq_theta_to_array_push() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(f_int())])?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, init_seq) = b.emit_prim(body, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (th, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, one) = b.emit_const(th, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, next_i) = b.emit_prim(th, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, sub_arr) = b.emit_prim(th, PrimOp::ArrayMake, &[tp[0], next_i], f_arr_int(), sp())?;
    let (_, sub_seq) = b.emit_prim(th, PrimOp::SeqOrderedValues, &[sub_arr], f_arr_int(), sp())?;
    let (_, next_acc) = b.emit_prim(th, PrimOp::SeqConcat, &[tp[1], sub_seq], f_arr_int(), sp())?;
    let (_, cond) = b.emit_prim(th, PrimOp::Lt, &[next_i, ps[0]], f_bool(), sp())?;
    b.set_region_results(th, &[cond, next_i, next_acc])?;
    let (_, outs) = b.emit_theta(body, th, &[c0, init_seq], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(body, &[outs[1]])?;
    let mut m = finish_fn(b, body, "fm")?;

    let rep = sroa_small_arrays_validated(&mut m);
    assert!(rep.changed());
    assert_eq!(count_op(&m, PrimOp::SeqConcat), 0);
    assert_eq!(count_op(&m, PrimOp::ArrayPush), 2);
    assert_eq!(count_op(&m, PrimOp::ArrayMake), 1);
    Ok(())
}

#[test]
fn unrolls_gamma_nested_counted_theta_and_gt_bound() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
    )?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, x1) = b.emit_prim(body, PrimOp::Add, &[ps[1], c1], f_int(), sp())?;
    let (_, sub) = b.emit_prim(body, PrimOp::ArrayMake, &[ps[1], x1], f_arr_int(), sp())?;
    let (_, len) = b.emit_prim(body, PrimOp::ArrayLen, &[sub], f_int(), sp())?;
    let (_, has_any) = b.emit_prim(body, PrimOp::Lt, &[c0, len], f_bool(), sp())?;
    let (br_skip, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_skip, &[ps[0]])?;
    let (br_run, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (th, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, el) = b.emit_prim(
        th,
        PrimOp::ArrayGet,
        &[sub, tp[0]],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (_, next_acc) = b.emit_prim(th, PrimOp::ArrayPush, &[tp[1], el], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(th, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, next_i) = b.emit_prim(th, PrimOp::Add, &[one, tp[0]], f_int(), sp())?;
    let (_, cond) = b.emit_prim(th, PrimOp::Gt, &[len, next_i], f_bool(), sp())?;
    b.set_region_results(th, &[cond, next_i, next_acc])?;
    let (_, outs) = b.emit_theta(br_run, th, &[c0, ps[0]], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(br_run, &[outs[1]])?;
    let (_, g_out) = b.emit_gamma(body, has_any, &[], &[br_skip, br_run], &[f_arr_int()], sp())?;
    b.set_region_results(body, &[g_out[0]])?;
    let mut m = finish_fn(b, body, "gamma_theta_fn")?;

    let rep = sroa_small_arrays(&mut m)?;
    assert_eq!(rep.array_lens_folded, 1);
    assert_eq!(rep.theta_loops_unrolled, 1);
    assert_eq!(rep.array_makes_eliminated, 1);
    assert_eq!(count_op(&m, PrimOp::ArrayMake), 0);
    assert_eq!(count_op(&m, PrimOp::ArrayPush), 2);
    Ok(())
}

#[test]
fn handles_seq_ordered_values_chained_gets_and_singleton_domain_idx() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(super::singleton_int_fact(0)),
            ParamSpec::new(f_int()),
        ],
    )?;
    let (_, inner) = b.emit_prim(body, PrimOp::ArrayMake, &[ps[1], ps[0]], f_arr_int(), sp())?;
    let (_, g0) = b.emit_prim(body, PrimOp::ArrayGet, &[inner, ps[0]], f_int(), sp())?;
    let (_, outer) = b.emit_prim(body, PrimOp::ArrayMake, &[g0, ps[1]], f_arr_int(), sp())?;
    let (_, g1) = b.emit_prim(body, PrimOp::ArrayGet, &[outer, ps[0]], f_int(), sp())?;
    let (_, seq_ov) = b.emit_prim(
        body,
        PrimOp::SeqOrderedValues,
        &[outer],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (_, sum) = b.emit_prim(body, PrimOp::Add, &[g1, ps[1]], f_int(), sp())?;
    let (_, pair) = b.emit_prim(
        body,
        PrimOp::TupleMake,
        &[sum, seq_ov],
        EdgeFact::unknown(),
        sp(),
    )?;
    b.set_region_results(body, &[pair])?;
    let mut m = finish_fn(b, body, "chain_fn")?;

    let rep = sroa_small_arrays(&mut m)?;
    assert_eq!(rep.array_gets_folded, 2);
    assert_eq!(count_op(&m, PrimOp::SeqOrderedValues), 0);
    assert_eq!(count_op(&m, PrimOp::SeqMake), 1);
    Ok(())
}

#[test]
fn rejects_unsafe_concats_thetas_and_flatmap_barriers() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::unknown()), ParamSpec::new(f_int())],
    )?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, five) = b.emit_prim(
        body,
        PrimOp::ArrayMake,
        &[ps[1], ps[1], ps[1], ps[1], ps[1]],
        f_arr_int(),
        sp(),
    )?;
    let (_, dyn_arr) = b.emit_prim(body, PrimOp::ArrayMake, &[ps[1]], EdgeFact::unknown(), sp())?;
    let (_, cat_big) = b.emit_prim(
        body,
        PrimOp::ArrayConcat,
        &[dyn_arr, five],
        f_arr_int(),
        sp(),
    )?;
    let (_, cat_unk) = b.emit_prim(
        body,
        PrimOp::ArrayConcat,
        &[ps[0], dyn_arr],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (_, shared_seq) = b.emit_prim(body, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (_, direct_seq) = b.emit_prim(body, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (th, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_arr_int()),
        ],
    )?;
    let (_, one) = b.emit_const(th, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, next_i) = b.emit_prim(th, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, sub_ok) = b.emit_prim(th, PrimOp::ArrayMake, &[tp[0]], f_arr_int(), sp())?;
    let (_, acc1) = b.emit_prim(th, PrimOp::SeqConcat, &[tp[1], sub_ok], f_arr_int(), sp())?;
    let (_, acc2) = b.emit_prim(th, PrimOp::SeqConcat, &[tp[2], sub_ok], f_arr_int(), sp())?;
    let (_, cond) = b.emit_prim(th, PrimOp::Lt, &[next_i, ps[1]], f_bool(), sp())?;
    b.set_region_results(th, &[cond, next_i, acc1, acc2])?;
    let (_, outs) = b.emit_theta(
        body,
        th,
        &[c0, shared_seq, direct_seq],
        &[f_int(), f_arr_int(), f_arr_int()],
        sp(),
    )?;
    let (_, leak) = b.emit_prim(
        body,
        PrimOp::TupleMake,
        &[cat_big, cat_unk, shared_seq, outs[1], outs[2]],
        EdgeFact::unknown(),
        sp(),
    )?;
    b.set_region_results(body, &[leak])?;
    let mut m = finish_fn(b, body, "barrier_fn")?;

    let rep = sroa_small_arrays_validated(&mut m);
    assert_eq!(rep.concats_unrolled, 2);
    assert_eq!(count_op(&m, PrimOp::ArrayConcat), 2);
    assert_eq!(count_op(&m, PrimOp::SeqConcat), 1);
    assert_eq!(count_op(&m, PrimOp::ArrayPush), 1);
    Ok(())
}

#[test]
fn beta_reduces_small_array_lambda_and_unrolls_flatmap_loop() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(f_int())])?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (lam_r, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, lx1) = b.emit_prim(lam_r, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
    let (_, larr) = b.emit_prim(lam_r, PrimOp::ArrayMake, &[lp[0], lx1], f_arr_int(), sp())?;
    b.set_region_results(lam_r, &[larr])?;
    let (_, lam_v) = b.emit_lambda(body, lam_r, 1, 1, &[c1], EdgeFact::unknown(), sp())?;
    let (_, sub) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[lam_v, ps[0]],
        &[EdgeFact::unknown()],
        sp(),
    )?;
    let (_, sub_len) = b.emit_prim(body, PrimOp::ArrayLen, &[sub[0]], f_int(), sp())?;
    let (_, acc0) = b.emit_prim(body, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (th, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, item) = b.emit_prim(
        th,
        PrimOp::ArrayGet,
        &[sub[0], tp[0]],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (_, acc1) = b.emit_prim(th, PrimOp::ArrayPush, &[tp[1], item], f_arr_int(), sp())?;
    let (_, j1) = b.emit_prim(th, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cond) = b.emit_prim(th, PrimOp::Lt, &[j1, sub_len], f_bool(), sp())?;
    b.set_region_results(th, &[cond, j1, acc1])?;
    let (_, th_out) = b.emit_theta(body, th, &[c0, acc0], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(body, &[th_out[1]])?;
    let mut m = finish_fn(b, body, "fm_lam")?;

    let rep = sroa_small_arrays(&mut m)?;
    assert_eq!(rep.lambdas_inlined, 1);
    assert_eq!(rep.array_lens_folded, 1);
    assert_eq!(rep.theta_loops_unrolled, 1);
    assert_eq!(rep.array_makes_eliminated, 1);
    assert_eq!(count_op(&m, PrimOp::ArrayPush), 2);
    Ok(())
}

#[test]
fn unrolls_else_handle_theta_with_invariant_arr_param() -> Result<(), ZirError> {
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(f_int())])?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c2) = b.emit_const(body, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, arr) = b.emit_prim(body, PrimOp::ArrayMake, &[ps[0], c1], f_arr_int(), sp())?;
    let (th, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_arr_int()),
        ],
    )?;
    let (eb, ep) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
    )?;
    let (_, gv) = b.emit_prim(eb, PrimOp::ArrayGet, &[ep[0], ep[1]], f_int(), sp())?;
    b.set_region_results(eb, &[gv])?;
    let (dh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(EdgeFact::unknown()),
        ],
    )?;
    b.set_region_results(dh, &[c0])?;
    let (_, ev) = b.emit_else_handle(th, eb, &[], Some(dh), &[tp[2], tp[0]], &[f_int()], sp())?;
    let (_, s1) = b.emit_prim(th, PrimOp::Add, &[tp[1], ev[0]], f_int(), sp())?;
    let (_, j1) = b.emit_prim(th, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cond) = b.emit_prim(th, PrimOp::Lt, &[j1, c2], f_bool(), sp())?;
    b.set_region_results(th, &[cond, j1, s1, tp[2]])?;
    let (_, to) = b.emit_theta(
        body,
        th,
        &[c0, c0, arr],
        &[f_int(), f_int(), f_arr_int()],
        sp(),
    )?;
    b.set_region_results(body, &[to[1]])?;
    let mut m = finish_fn(b, body, "eh_th")?;
    let rep = sroa_small_arrays(&mut m)?;
    assert_eq!(
        (rep.theta_loops_unrolled, rep.array_makes_eliminated),
        (1, 1)
    );
    Ok(())
}
