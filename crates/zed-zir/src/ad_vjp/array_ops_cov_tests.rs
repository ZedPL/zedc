//! Unit coverage tests for empty-array union cotangent normalization,
//! bounds-guarded `ArraySet` pullback capture, `Pow` output capture in
//! `Gamma`, and nested array cotangent normalization across tuples and records.

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;

use super::{elem_ty_of, normalize_cotan_type};
use crate::ad_vjp::{VjpConfig, vjp_module};
use crate::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
    validate_module,
};

#[test]
fn normalize_cotan_type_and_elem_ty_of_cover_all_union_and_fallback_arms() {
    let mut interner = Interner::new();
    let f_a = interner.intern("a");
    let f_b = interner.intern("b");
    let oob = interner.intern("outOfBounds");

    let arr_f64 = ZirType::Array(Box::new(ZirType::F64));
    let arr_unk = ZirType::Array(Box::new(ZirType::Unknown));
    let arr_rat = ZirType::Array(Box::new(ZirType::Rat));
    let empty_union = ZirType::Union(vec![arr_f64.clone(), arr_unk.clone()]);
    assert_eq!(normalize_cotan_type(empty_union.clone()), arr_f64);

    // Heterogeneous element union stays a union.
    let hetero = ZirType::Union(vec![arr_f64.clone(), arr_rat]);
    assert_eq!(normalize_cotan_type(hetero.clone()), hetero);

    // Mixed array + atom union stays a union, and elem_ty_of still extracts F64.
    let with_atom = ZirType::Union(vec![arr_f64.clone(), ZirType::Atom(Some(oob))]);
    assert_eq!(normalize_cotan_type(with_atom.clone()), with_atom);
    assert_eq!(elem_ty_of(&with_atom, &ZirType::F32), ZirType::F64);
    assert_eq!(elem_ty_of(&arr_unk, &ZirType::F64), ZirType::F64);
    assert_eq!(elem_ty_of(&ZirType::Int, &ZirType::F64), ZirType::F64);
    assert_eq!(
        elem_ty_of(
            &ZirType::Union(vec![arr_unk.clone(), ZirType::Atom(Some(oob))]),
            &ZirType::F64
        ),
        ZirType::F64
    );

    // Nested Tuple and Record array-union normalization.
    let tup = ZirType::Tuple(vec![empty_union.clone(), ZirType::F64]);
    assert_eq!(
        normalize_cotan_type(tup),
        ZirType::Tuple(vec![arr_f64.clone(), ZirType::F64])
    );
    let rec = ZirType::Record(vec![(f_a, empty_union), (f_b, ZirType::F64)]);
    assert_eq!(
        normalize_cotan_type(rec),
        ZirType::Record(vec![(f_a, arr_f64), (f_b, ZirType::F64)])
    );
}

#[test]
fn vjp_gamma_else_handle_array_set_pow_and_nested_cotan_norm()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let f_main = interner.intern("bset_tuple_rec");
    let f_a = interner.intern("a");
    let f_b = interner.intern("b");
    let oob = interner.intern("outOfBounds");
    let nd = interner.intern("notDifferentiable");
    let sp = Span::synthetic();

    let arr_f64 = ZirType::Array(Box::new(ZirType::F64));
    let arr_unk = ZirType::Array(Box::new(ZirType::Unknown));
    let union_ty = ZirType::Union(vec![arr_f64.clone(), arr_unk.clone()]);
    let tup_ty = ZirType::Tuple(vec![arr_f64.clone(), ZirType::F64]);
    let rec_ty = ZirType::Record(vec![(f_a, arr_f64.clone()), (f_b, ZirType::F64)]);

    let mut mb = ModuleBuilder::new();
    let (fid, body, ps) = mb.begin_function(
        f_main,
        &[
            ParamSpec::typed(None, tup_ty),
            ParamSpec::typed(None, rec_ty),
            ParamSpec::typed(None, ZirType::Unit),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let (_, arr) = mb.emit_prim(
        body,
        PrimOp::TupleGet(0),
        &[ps[0]],
        EdgeFact::typed(arr_f64.clone()),
        sp,
    )?;
    let (_, v) = mb.emit_prim(
        body,
        PrimOp::TupleGet(1),
        &[ps[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, rec_arr) = mb.emit_prim(
        body,
        PrimOp::RecordGet(f_a),
        &[ps[1]],
        EdgeFact::typed(arr_f64.clone()),
        sp,
    )?;
    let (_, rec_v) = mb.emit_prim(
        body,
        PrimOp::RecordGet(f_b),
        &[ps[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;

    let g_specs = [
        ParamSpec::typed(None, arr_f64.clone()),
        ParamSpec::typed(None, ZirType::F64),
        ParamSpec::typed(None, ZirType::Unit),
    ];
    let (br_else, ep) = mb.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (_, c1_e) = mb.emit_const(
        br_else,
        ConstVal::Int(Int::from(1_i64)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c2_f) = mb.emit_const(
        br_else,
        ConstVal::F64(zed_num::CanonF64::new(2.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, p_v) = mb.emit_prim(
        br_else,
        PrimOp::Pow,
        &[ep[1], c2_f],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, c0_e) = mb.emit_const(
        br_else,
        ConstVal::Int(Int::from(0_i64)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, e_arr) = mb.emit_prim(
        br_else,
        PrimOp::ArraySet,
        &[ep[0], c0_e, p_v],
        EdgeFact::typed(arr_f64.clone()),
        sp,
    )?;
    mb.set_region_results(br_else, &[e_arr, c1_e])?;

    let (br_then, tp) = mb.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (eh_body, ebp) = mb.create_region(RegionKind::ElseBody, &g_specs)?;
    let (_, c0) = mb.emit_const(
        eh_body,
        ConstVal::Int(Int::from(0_i64)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, set_v) = mb.emit_prim(
        eh_body,
        PrimOp::ArraySet,
        &[ebp[0], c0, ebp[1]],
        EdgeFact::typed(arr_f64.clone()),
        sp,
    )?;
    mb.set_region_results(eh_body, &[set_v])?;

    let (eh_arm, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(Some(oob))),
            ParamSpec::typed(None, arr_f64),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Unit),
        ],
    )?;
    let (_, empty_arr) =
        mb.emit_prim(eh_arm, PrimOp::ArrayMake, &[], EdgeFact::typed(arr_unk), sp)?;
    mb.set_region_results(eh_arm, &[empty_arr])?;
    let (_, eh_out) = mb.emit_else_handle(
        br_then,
        eh_body,
        &[ElseArm {
            atom: oob,
            handler: eh_arm,
        }],
        None,
        &[tp[0], tp[1], tp[2]],
        &[EdgeFact::typed(union_ty.clone())],
        sp,
    )?;
    let (_, c2_t) = mb.emit_const(
        br_then,
        ConstVal::Int(Int::from(2_i64)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mb.set_region_results(br_then, &[eh_out[0], c2_t])?;

    let (_, gam_out) = mb.emit_gamma(
        body,
        ps[3],
        &[arr, v, ps[2]],
        &[br_else, br_then],
        &[EdgeFact::typed(union_ty), EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    let (_, c0_main) = mb.emit_const(
        body,
        ConstVal::Int(Int::from(0_i64)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, y0) = mb.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[gam_out[0], c0_main],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, y1) = mb.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[rec_arr, c0_main],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, sum) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[y0, y1],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, total) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[sum, rec_v],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(body, &[total])?;
    mb.set_entry(fid);
    let m = mb.finish();

    let vjp_out = vjp_module(&m, &VjpConfig::strict_ieee(nd))?;
    validate_module(&vjp_out.module)?;
    assert!(vjp_out.func_map.contains_key(fid));
    Ok(())
}
