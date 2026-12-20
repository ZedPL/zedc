//! Regression tests for `ssa_slp/else_load.rs` + `ssa_slp/schedule.rs`:
//! outer-region captured constant indices and fallback values inside
//! `ElseHandle(ArrayGet)` must be scheduled before the `VecLoad` pack so cold
//! fallbacks on boxed arrays and OOB handlers never observe `SsaVal::Unit`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::slice::from_ref as sref;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ValueId, ZirType,
    plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn else_load_outer_captured_const_indices_work_on_boxed_fallback() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let i64_f = EdgeFact::typed(ZirType::Int);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let sym = interner.intern("else_outer_cap_boxed");
    let (_, rid, ps) = b.begin_function(
        sym,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
        true,
        sp,
    )?;
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), i64_f.clone(), sp)?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), i64_f, sp)?;
    let (_, c_fb) = b.emit_const(rid, ConstVal::F64(CanonF64::new(3.0)), f64_f.clone(), sp)?;
    let mut mk_else = |arr: ValueId, idx: ValueId| -> Result<ValueId, Box<dyn Error>> {
        let (bd, bp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
        let (_, g) = b.emit_prim(bd, PrimOp::ArrayGet, &[bp[0], idx], f64_f.clone(), sp)?;
        b.set_region_results(bd, &[g])?;
        let (arm, _) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::default()),
                ParamSpec::new(arr_f.clone()),
            ],
        )?;
        b.set_region_results(arm, &[c_fb])?;
        let (_, outs) = b.emit_else_handle(rid, bd, &[], Some(arm), &[arr], sref(&f64_f), sp)?;
        Ok(outs[0])
    };
    let a0 = mk_else(ps[0], c0)?;
    let a1 = mk_else(ps[0], c1)?;
    let b0 = mk_else(ps[1], c0)?;
    let b1 = mk_else(ps[1], c1)?;
    let (_, m0) = b.emit_prim(rid, PrimOp::Mul, &[a0, b0], f64_f.clone(), sp)?;
    let (_, m1) = b.emit_prim(rid, PrimOp::Mul, &[a1, b1], f64_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[m0, m1], f64_f, sp)?;
    b.set_region_results(rid, &[sum])?;
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let clif = dump_module_clif(&module, &rc, atoms, OptLevel::Speed, true)?;
    assert!(clif.contains("load.f64x2"), "expected VecLoad:\n{clif}");
    let jit = JitModule::compile(
        &module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;

    let mut ctx = RtContext::new(4096);
    let w0 = OwnedWord::from_scalar(Word::f64(1.25))?;
    let w1 = OwnedWord::from_scalar(Word::f64(2.75))?;
    let w2 = OwnedWord::from_scalar(Word::f64(4.0))?;
    let w3 = OwnedWord::from_scalar(Word::f64(2.0))?;
    let boxed_a = ctx.heap.alloc_array_owned(&[&w0, &w1])?;
    let boxed_b = ctx.heap.alloc_array_owned(&[&w2, &w3])?;
    let res = jit.call_by_name_owned(sym, &mut ctx, &[&boxed_a, &boxed_b])?;
    assert_eq!(res.as_f64(), Some(10.5));
    let empty_a = ctx.heap.alloc_array_owned(&[])?;
    let res_oob = jit.call_by_name_owned(sym, &mut ctx, &[&empty_a, &boxed_b])?;
    assert_eq!(res_oob.as_f64(), Some(18.0));
    for w in [res, res_oob, boxed_a, boxed_b, empty_a, w0, w1, w2, w3] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
