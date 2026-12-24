//! Unit tests for `ssa_bytes_mut` lowering and UMP CoW elision.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ZirType, plan_module_rc};

use super::*;
use crate::{AtomTable, JitConfig, JitModule, OptLevel};

const SP: Span = Span::synthetic();

fn ef(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

#[test]
fn jit_lowers_all_9_bytes_mut_primops_with_unique_cow_elision()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let main_sym = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (fid, r0, _) = b.begin_function(main_sym, &[], true, SP)?;
    b.set_entry(fid);
    let (_, c64) = b.emit_const(r0, ConstVal::Int(Int::from(64)), ef(ZirType::Int), SP)?;
    let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::from(0)), ef(ZirType::Int), SP)?;
    let (_, c1) = b.emit_const(r0, ConstVal::Int(Int::from(1)), ef(ZirType::Int), SP)?;
    let (_, c2) = b.emit_const(r0, ConstVal::Int(Int::from(2)), ef(ZirType::Int), SP)?;
    let (_, c4) = b.emit_const(r0, ConstVal::Int(Int::from(4)), ef(ZirType::Int), SP)?;
    let (_, c5) = b.emit_const(r0, ConstVal::Int(Int::from(5)), ef(ZirType::Int), SP)?;
    let (_, u32v) = b.emit_const(
        r0,
        ConstVal::Int(Int::from(0x0403_0201i64)),
        ef(ZirType::Int),
        SP,
    )?;
    let (_, u64v) = b.emit_const(
        r0,
        ConstVal::Int(Int::from(0x0102_0304_0506_0708i64)),
        ef(ZirType::Int),
        SP,
    )?;
    let (_, b0) = b.emit_prim(r0, PrimOp::BytesWithCap, &[c64], ef(ZirType::Bytes), SP)?;
    let (_, b1) = b.emit_prim(r0, PrimOp::BytesPush, &[b0, c5], ef(ZirType::Bytes), SP)?;
    let (_, b2) = b.emit_prim(
        r0,
        PrimOp::BytesPushU32Le,
        &[b1, u32v],
        ef(ZirType::Bytes),
        SP,
    )?;
    let (_, b3) = b.emit_prim(
        r0,
        PrimOp::BytesPushU64Le,
        &[b2, u64v],
        ef(ZirType::Bytes),
        SP,
    )?;
    let (_, src) = b.emit_prim(r0, PrimOp::BytesMake, &[c1, c2, c4], ef(ZirType::Bytes), SP)?;
    let (_, b4) = b.emit_prim(
        r0,
        PrimOp::BytesAppendSlice,
        &[b3, src, c0, c2],
        ef(ZirType::Bytes),
        SP,
    )?;
    let (_, b5) = b.emit_prim(
        r0,
        PrimOp::BytesSetAt,
        &[b4, c0, c4],
        ef(ZirType::Bytes),
        SP,
    )?;
    let (_, b6) = b.emit_prim(
        r0,
        PrimOp::BytesShiftRange,
        &[b5, c1, c1, c4],
        ef(ZirType::Bytes),
        SP,
    )?;
    let (_, g4) = b.emit_prim(r0, PrimOp::BytesGetU32Le, &[b6, c1], ef(ZirType::Int), SP)?;
    let (_, g8) = b.emit_prim(r0, PrimOp::BytesGetU64Le, &[b6, c5], ef(ZirType::Int), SP)?;
    let (_, sum) = b.emit_prim(r0, PrimOp::Add, &[g4, g8], ef(ZirType::Int), SP)?;
    b.set_region_results(r0, &[sum])?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&zir, &rc, jcfg)?;
    let mut ctx = RtContext::new(256);
    ctx.heap.set_assert_unique_poison(true);
    let out = jit.call_entry(&mut ctx)?;
    assert_eq!(
        out.as_int(),
        Some(0x0403_0201i64 + 0x0102_0304_0506_0708i64)
    );
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert!(is_bytes_mut_prim(PrimOp::BytesWithCap));
    assert!(!is_bytes_mut_prim(PrimOp::Add));
    assert_eq!(sym_spec(PrimOp::Add), ("zed_rt_bytes_with_cap_w", 1, false));
    Ok(())
}
