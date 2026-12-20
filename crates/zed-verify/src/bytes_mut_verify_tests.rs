//! Unit tests for `bytes_mut_verify`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, plan_module_rc, plan_static_memory};

use super::*;
use crate::memory_plan_check::{build_memory_plan_cert, verify_memory_plan_cert};

const SP: Span = Span::synthetic();

fn ef(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

#[test]
fn unique_bytes_builder_chain_certifies_cow_elision_and_rejects_forgery()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let f_sym = interner.intern("bytes_builder");
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f_sym, &[], true, SP)?;
    let (_, c32) = b.emit_const(r0, ConstVal::Int(Int::from(32)), ef(ZirType::Int), SP)?;
    let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::from(0)), ef(ZirType::Int), SP)?;
    let (_, c1) = b.emit_const(r0, ConstVal::Int(Int::from(1)), ef(ZirType::Int), SP)?;
    let (_, c4) = b.emit_const(r0, ConstVal::Int(Int::from(4)), ef(ZirType::Int), SP)?;
    let (_, b0) = b.emit_prim(r0, PrimOp::BytesWithCap, &[c32], ef(ZirType::Bytes), SP)?;
    let (n_p1, b1) = b.emit_prim(r0, PrimOp::BytesPush, &[b0, c1], ef(ZirType::Bytes), SP)?;
    let (n_p2, b2) = b.emit_prim(
        r0,
        PrimOp::BytesPushU32Le,
        &[b1, c32],
        ef(ZirType::Bytes),
        SP,
    )?;
    let (n_p3, b3) = b.emit_prim(
        r0,
        PrimOp::BytesPushU64Le,
        &[b2, c32],
        ef(ZirType::Bytes),
        SP,
    )?;
    let (_, src) = b.emit_prim(r0, PrimOp::BytesMake, &[c1, c4], ef(ZirType::Bytes), SP)?;
    let (n_app, b4) = b.emit_prim(
        r0,
        PrimOp::BytesAppendSlice,
        &[b3, src, c0, c1],
        ef(ZirType::Bytes),
        SP,
    )?;
    let (n_set, b5) = b.emit_prim(
        r0,
        PrimOp::BytesSetAt,
        &[b4, c0, c4],
        ef(ZirType::Bytes),
        SP,
    )?;
    let (n_sh, b6) = b.emit_prim(
        r0,
        PrimOp::BytesShiftRange,
        &[b5, c1, c0, c4],
        ef(ZirType::Bytes),
        SP,
    )?;
    let (n_g4, v4) = b.emit_prim(r0, PrimOp::BytesGetU32Le, &[b6, c0], ef(ZirType::Int), SP)?;
    let (_, v8) = b.emit_prim(r0, PrimOp::BytesGetU64Le, &[b6, c0], ef(ZirType::Int), SP)?;
    let (_, sum) = b.emit_prim(r0, PrimOp::Add, &[v4, v8], ef(ZirType::Int), SP)?;
    b.set_region_results(r0, &[sum])?;
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    let plan = plan_static_memory(&module, &rc)?;
    let cert = build_memory_plan_cert(&module, &interner, &plan)?;
    verify_memory_plan_cert(&module, &interner, &rc, &plan, &cert)?;
    assert_eq!(verify_bytes_mut_module(&module, Some(&rc), Some(&plan))?, 9);
    for nid in [n_p1, n_p2, n_p3, n_app, n_set, n_sh] {
        assert!(plan.node_elision(nid).elide_cow_check);
    }
    assert!(!plan.node_elision(n_g4).elide_cow_check);
    let mut forged = plan;
    forged
        .node_elisions
        .get_mut(n_g4)
        .ok_or("missing n_g4")?
        .elide_cow_check = true;
    let err = verify_bytes_mut_module(&module, Some(&rc), Some(&forged));
    assert!(err.is_err());
    if let Err(e) = err {
        assert!(e.to_string().contains("non-mutating"));
    }
    Ok(())
}

#[test]
fn shared_bytes_blocks_cow_elision_and_rejects_bad_types_and_arities()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let f_sym = interner.intern("shared_bytes");
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f_sym, &[], true, SP)?;
    let (_, c32) = b.emit_const(r0, ConstVal::Int(Int::from(32)), ef(ZirType::Int), SP)?;
    let (_, c1) = b.emit_const(r0, ConstVal::Int(Int::from(1)), ef(ZirType::Int), SP)?;
    let (_, b0) = b.emit_prim(r0, PrimOp::BytesWithCap, &[c32], ef(ZirType::Bytes), SP)?;
    let (n_p1, b1) = b.emit_prim(r0, PrimOp::BytesPush, &[b0, c1], ef(ZirType::Bytes), SP)?;
    let (_, b2) = b.emit_prim(r0, PrimOp::BytesPush, &[b0, c1], ef(ZirType::Bytes), SP)?;
    let (_, l0) = b.emit_prim(r0, PrimOp::BytesLen, &[b2], ef(ZirType::Int), SP)?;
    let (_, l1) = b.emit_prim(r0, PrimOp::BytesLen, &[b1], ef(ZirType::Int), SP)?;
    let (_, sum) = b.emit_prim(r0, PrimOp::Add, &[l0, l1], ef(ZirType::Int), SP)?;
    b.set_region_results(r0, &[sum])?;
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    let plan = plan_static_memory(&module, &rc)?;
    assert!(!plan.node_elision(n_p1).elide_cow_check);
    let mut forged = plan;
    forged
        .node_elisions
        .get_mut(n_p1)
        .ok_or("missing n_p1")?
        .elide_cow_check = true;
    let cert = build_memory_plan_cert(&module, &interner, &forged)?;
    assert!(verify_memory_plan_cert(&module, &interner, &rc, &forged, &cert).is_err());

    // Type error negative control: Bool into BytesWithCap + Union + wrong arity
    let mut b2 = ModuleBuilder::new();
    let (_, r2, _) = b2.begin_function(f_sym, &[], true, SP)?;
    let (_, bt) = b2.emit_const(r2, ConstVal::Bool(true), ef(ZirType::Bool), SP)?;
    let (_, bad) = b2.emit_prim(r2, PrimOp::BytesWithCap, &[bt], ef(ZirType::Bytes), SP)?;
    b2.set_region_results(r2, &[bad])?;
    let m2 = b2.finish();
    assert!(verify_bytes_mut_module(&m2, None, None).is_err());

    assert!(ty_allows_bytes(&ZirType::Union(vec![
        ZirType::Bool,
        ZirType::Bytes
    ])));
    assert!(!ty_allows_bytes(&ZirType::Bool));
    assert!(ty_allows_int(&ZirType::Union(vec![
        ZirType::Bool,
        ZirType::Int
    ])));
    assert!(!ty_allows_int(&ZirType::Bool));
    assert!(check_bytes_mut_node(&m2, zed_zir::NodeId(0), PrimOp::Add, &[], &[], None).is_ok());
    assert!(
        check_bytes_mut_node(&m2, zed_zir::NodeId(0), PrimOp::BytesPush, &[], &[], None).is_err()
    );
    Ok(())
}
