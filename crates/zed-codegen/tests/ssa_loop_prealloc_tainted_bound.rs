//! Regression and soundness tests for guarded `ssa_loop_prealloc` when the
//! invariant loop bound or induction start is an atom-tainted `ZirType::Int`
//! `Word` (e.g. extracted from a tuple/record returned by a guarded call).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    AtomTable, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel, inspect_module_codegen,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
    plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_tainted_bound_module(intern: &mut Interner) -> Result<zed_zir::ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));

    // Recursive helper so `proof_taint` marks its return (and thus `n` in `fill_from_call`)
    // `atom_tainted = true` (it carries a `#stackOverflow` guard).
    let (h_id, hr, hp) = b.begin_function(
        intern.intern("rec_id"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, z0) = b.emit_const(hr, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, one) = b.emit_const(hr, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, le0) = b.emit_prim(hr, PrimOp::Le, &[hp[0], z0], bool_f.clone(), sp)?;
    let (gb_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sub1) = b.emit_prim(gb_rec, PrimOp::Sub, &[hp[0], one], int_f.clone(), sp)?;
    let (_, rec_v) = b.emit_apply(
        gb_rec,
        ApplyTarget::Direct(h_id),
        &[sub1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, add1) = b.emit_prim(gb_rec, PrimOp::Add, &[rec_v[0], one], int_f.clone(), sp)?;
    b.set_region_results(gb_rec, &[add1])?;
    let (gb_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb_base, &[hp[0]])?;
    let (_, h_out) = b.emit_gamma(
        hr,
        le0,
        &[],
        &[gb_rec, gb_base],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(hr, &[h_out[0]])?;

    // Main builder: calls guarded `rec_id(n)` to get an atom-tainted `ZirType::Int` bound `nb`,
    // then builds an array of length `nb` in a Theta loop (preallocated with `vt == tag::INT` guard).
    let (_, mr, mp) = b.begin_function(
        intern.intern("fill_tainted"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, nb) = b.emit_apply(
        mr,
        ApplyTarget::Direct(h_id),
        &[mp[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, m0) = b.emit_const(mr, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, empty) = b.emit_prim(mr, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    let (_, c_lt) = b.emit_prim(mr, PrimOp::Lt, &[m0, nb[0]], bool_f.clone(), sp)?;
    let (gf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gf, &[empty])?;
    let (gt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    let (_, t1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], t1], int_f.clone(), sp)?;
    let (_, pushed) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], tp[0]], arr_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[next_i, nb[0]], bool_f, sp)?;
    b.set_region_results(tb, &[cont, next_i, pushed])?;
    let (_, to) = b.emit_theta(gt, tb, &[m0, empty], &[int_f, arr_f.clone()], sp)?;
    b.set_region_results(gt, &[to[1]])?;
    let (_, out) = b.emit_gamma(mr, c_lt, &[], &[gf, gt], &[arr_f], sp)?;
    b.set_region_results(mr, &[out[0]])?;

    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn tainted_int_bound_emits_guarded_prealloc_and_handles_atom_fallback() -> TestRes {
    let mut intern = Interner::new();
    let m = build_tainted_bound_module(&mut intern)?;
    let rc = plan_module_rc(&m)?;
    let clifs = inspect_module_codegen(
        &m,
        &rc,
        AtomTable::default(),
        None,
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: true,
        },
    )?;
    let fill_clif = &clifs[1].clif;
    assert!(
        fill_clif.contains("icmp") && fill_clif.contains("select"),
        "expected runtime tag::INT guarded preallocation in CLIF:\n{fill_clif}"
    );
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym = intern.get("fill_tainted").ok_or("missing fill_tainted")?;

    // Normal inline i64 bound (`17`, non-power-of-two): proves exact preallocated cap == 17
    // (doubling push would yield cap == 32) with zero leaks.
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(sym, &mut ctx, &[&OwnedWord::int(17)])?;
    let hdr = ctx.heap.inspect_header(out.as_ref(&ctx.heap)?)?;
    assert_eq!(hdr.len, 17);
    assert_eq!(
        hdr.cap, 17,
        "expected exact preallocated capacity == 17 (not power-of-2 growth), got {}",
        hdr.cap
    );
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // Non-positive bound (0) and tight stack limit (`#stackOverflow` runtime atom from `rec_id`):
    // guarded prealloc safely falls back to cap=0 without crashing or leaking.
    let zout = jit.call_by_name_owned(sym, &mut ctx, &[&OwnedWord::int(0)])?;
    assert_eq!(ctx.heap.inspect_header(zout.as_ref(&ctx.heap)?)?.len, 0);
    ctx.heap.release(zout)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let mut tight = RtContext::new(2);
    let overflow = jit.call_by_name_owned(sym, &mut tight, &[&OwnedWord::int(16)])?;
    assert!(
        overflow.as_ref(&tight.heap)?.as_word().is_atom(),
        "expected #stackOverflow atom under tight stack limit"
    );
    tight.heap.release(overflow)?;
    assert_eq!(tight.heap.live_objects(), 0);
    Ok(())
}
