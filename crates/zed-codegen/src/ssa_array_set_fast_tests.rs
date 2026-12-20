//! Unit tests for `ssa_array_set_fast` covering `FlatI64`/`FlatF64` unique fast paths,
//! boxed scalar stores, loop-hoisted `Theta` chains, `RC >= 2` CoW, `#outOfBounds`,
//! `@cryptosafe` bypass, `enable_proof_opts = false`, and non-scalar fallback.

#![forbid(unsafe_code)]

use crate::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::CanonF64;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ValueId, ZirModule, ZirType, plan_module_rc,
};

fn i_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        (-100).into(),
        100.into(),
    )))
}
fn f_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn b_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn box_f() -> EdgeFact {
    EdgeFact::default()
}
fn ai_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn af_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn ab_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)))
}

fn compile_jit(zir: &ZirModule, atoms: AtomTable, proof_opts: bool) -> JitModule {
    let rc = plan_module_rc(zir).expect("rc");
    JitModule::compile(
        zir,
        &rc,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: proof_opts,
        },
    )
    .expect("jit")
}

fn run_i64(jit: &JitModule, name: zed_intern::SymId, args: &[&OwnedWord]) -> i64 {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let res = jit.call_by_name_owned(name, &mut ctx, args).expect("call");
    let out = res.as_int().expect("expected int");
    ctx.heap.release(res).expect("release");
    assert_eq!(ctx.heap.live_objects(), 0);
    out
}

fn emit_i64_array(mb: &mut ModuleBuilder, r: zed_zir::RegionId, sp: Span) -> ValueId {
    let (_, c10) = mb
        .emit_const(r, ConstVal::Int(10.into()), i_f(), sp)
        .expect("c10");
    let (_, c20) = mb
        .emit_const(r, ConstVal::Int(20.into()), i_f(), sp)
        .expect("c20");
    let (_, a) = mb
        .emit_prim(r, PrimOp::ArrayMake, &[c10, c20], ai_f(), sp)
        .expect("am");
    a
}

#[test]
fn flat_i64_and_f64_direct_and_boxed_set_fast_paths() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (_, r, ps) = mb
        .begin_function(
            it.intern("direct_and_boxed"),
            &[ParamSpec::new(box_f()), ParamSpec::new(box_f())],
            false,
            sp,
        )
        .expect("fn");
    let (_, c0) = mb
        .emit_const(r, ConstVal::Int(0.into()), i_f(), sp)
        .expect("c0");
    let (_, c1) = mb
        .emit_const(r, ConstVal::Int(1.into()), i_f(), sp)
        .expect("c1");
    let (_, c99) = mb
        .emit_const(r, ConstVal::Int(99.into()), i_f(), sp)
        .expect("c99");
    let a0 = emit_i64_array(&mut mb, r, sp);
    let (_, a1) = mb
        .emit_prim(r, PrimOp::ArraySet, &[a0, c0, c99], ai_f(), sp)
        .expect("set_i64_direct");
    let (_, a2) = mb
        .emit_prim(r, PrimOp::ArraySet, &[a1, c1, ps[0]], ai_f(), sp)
        .expect("set_i64_boxed");
    let (_, g0) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[a2, c0], i_f(), sp)
        .expect("g0");
    let (_, g1) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[a2, c1], i_f(), sp)
        .expect("g1");
    let (_, sum_i) = mb
        .emit_prim(r, PrimOp::Add, &[g0, g1], i_f(), sp)
        .expect("sum_i");

    let (_, f1) = mb
        .emit_const(r, ConstVal::F64(CanonF64::new(1.5)), f_f(), sp)
        .expect("f1");
    let (_, f2) = mb
        .emit_const(r, ConstVal::F64(CanonF64::new(2.5)), f_f(), sp)
        .expect("f2");
    let (_, f7) = mb
        .emit_const(r, ConstVal::F64(CanonF64::new(7.0)), f_f(), sp)
        .expect("f7");
    let (_, af0) = mb
        .emit_prim(r, PrimOp::ArrayMake, &[f1, f2], af_f(), sp)
        .expect("af0");
    let (_, af1) = mb
        .emit_prim(r, PrimOp::ArraySet, &[af0, c0, f7], af_f(), sp)
        .expect("set_f64_direct");
    let (_, af2) = mb
        .emit_prim(r, PrimOp::ArraySet, &[af1, c1, ps[1]], af_f(), sp)
        .expect("set_f64_boxed");
    let (_, gf0) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[af2, c0], f_f(), sp)
        .expect("gf0");
    let (_, gf1) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[af2, c1], f_f(), sp)
        .expect("gf1");
    let (_, sum_f) = mb
        .emit_prim(r, PrimOp::Add, &[gf0, gf1], f_f(), sp)
        .expect("sum_f");
    let (_, sum_fi) = mb
        .emit_prim(r, PrimOp::CastToInt, &[sum_f], i_f(), sp)
        .expect("cast");
    let (_, tot) = mb
        .emit_prim(r, PrimOp::Add, &[sum_i, sum_fi], i_f(), sp)
        .expect("tot");
    mb.set_region_results(r, &[tot]).expect("res");

    let zir = mb.finish();
    let atoms = AtomTable::from_interner(&mut it);
    for proof_opts in [true, false] {
        let jit = compile_jit(&zir, atoms, proof_opts);
        let out = run_i64(
            &jit,
            it.intern("direct_and_boxed"),
            &[&OwnedWord::int(41), &OwnedWord::f64(3.0)],
        );
        assert_eq!(out, 99 + 41 + 10);
    }
}

#[test]
fn cow_shared_oob_and_cryptosafe_bypass_preserve_semantics() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();

    // 1. Shared RC >= 2 CoW + OOB check
    let (_, r, ps) = mb
        .begin_function(it.intern("cow_test"), &[ParamSpec::new(i_f())], false, sp)
        .expect("cow");
    let (_, c0) = mb
        .emit_const(r, ConstVal::Int(0.into()), i_f(), sp)
        .expect("c0");
    let (_, c77) = mb
        .emit_const(r, ConstVal::Int(77.into()), i_f(), sp)
        .expect("c77");
    let a = emit_i64_array(&mut mb, r, sp);
    // Keep `a` live after `ArraySet` so RC == 2 triggers CoW in `slow_blk`.
    let (_, b) = mb
        .emit_prim(r, PrimOp::ArraySet, &[a, ps[0], c77], ai_f(), sp)
        .expect("cow_set");
    let (_, ga) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[a, c0], i_f(), sp)
        .expect("ga");
    let (_, gb) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[b, c0], box_f(), sp)
        .expect("gb");
    let (_, out) = mb
        .emit_prim(r, PrimOp::Add, &[ga, gb], box_f(), sp)
        .expect("out");
    mb.set_region_results(r, &[out]).expect("res");

    // 2. @cryptosafe function bypasses inline fast path
    let (cs_fid, rcs, _) = mb
        .begin_function(it.intern("cs_set"), &[], false, sp)
        .expect("cs");
    mb.record_cryptosafe(cs_fid);
    let (_, cz) = mb
        .emit_const(rcs, ConstVal::Int(0.into()), i_f(), sp)
        .expect("cz");
    let (_, c55) = mb
        .emit_const(rcs, ConstVal::Int(55.into()), i_f(), sp)
        .expect("c55");
    let ac = emit_i64_array(&mut mb, rcs, sp);
    let (_, ac2) = mb
        .emit_prim(rcs, PrimOp::ArraySet, &[ac, cz, c55], ai_f(), sp)
        .expect("ac2");
    let (_, gc) = mb
        .emit_prim(rcs, PrimOp::ArrayGet, &[ac2, cz], i_f(), sp)
        .expect("gc");
    mb.set_region_results(rcs, &[gc]).expect("cs_res");

    // 3. Non-scalar array (`[bool]`), unknown array, and mismatched element fallback
    let (_, rfb, _) = mb
        .begin_function(it.intern("fallback_paths"), &[], false, sp)
        .expect("fb");
    let (_, fz) = mb
        .emit_const(rfb, ConstVal::Int(0.into()), i_f(), sp)
        .expect("fz");
    let (_, bt) = mb
        .emit_const(rfb, ConstVal::Bool(true), b_f(), sp)
        .expect("bt");
    let (_, bf) = mb
        .emit_const(rfb, ConstVal::Bool(false), b_f(), sp)
        .expect("bf");
    let (_, ab0) = mb
        .emit_prim(rfb, PrimOp::ArrayMake, &[bt], ab_f(), sp)
        .expect("ab0");
    let _ = mb
        .emit_prim(rfb, PrimOp::ArraySet, &[ab0, fz, bf], ab_f(), sp)
        .expect("ab_set");
    let (_, au0) = mb
        .emit_prim(rfb, PrimOp::ArrayMake, &[fz], box_f(), sp)
        .expect("au0");
    let _ = mb
        .emit_prim(rfb, PrimOp::ArraySet, &[au0, fz, fz], box_f(), sp)
        .expect("au_set");
    let ai_m = emit_i64_array(&mut mb, rfb, sp);
    let _ = mb
        .emit_prim(rfb, PrimOp::ArraySet, &[ai_m, fz, bt], box_f(), sp)
        .expect("mismatch_set");
    mb.set_region_results(rfb, &[fz]).expect("fb_res");

    let zir = mb.finish();
    let atoms = AtomTable::from_interner(&mut it);
    let jit = compile_jit(&zir, atoms, true);
    // In-bounds CoW: original `a[0]` remains 10, mutated `b[0]` becomes 77.
    assert_eq!(
        run_i64(&jit, it.intern("cow_test"), &[&OwnedWord::int(0)]),
        87
    );
    // OOB index (-1 and 9) hits cold fallback and returns `#outOfBounds` atom.
    for oob in [-1_i64, 9] {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let res = jit
            .call_by_name_owned(it.intern("cow_test"), &mut ctx, &[&OwnedWord::int(oob)])
            .expect("oob_call");
        assert!(res.as_int().is_none(), "OOB must return error atom");
        ctx.heap.release(res).expect("release");
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    assert_eq!(run_i64(&jit, it.intern("cs_set"), &[]), 55);
    assert_eq!(run_i64(&jit, it.intern("fallback_paths"), &[]), 0);
}

#[test]
fn theta_hoisted_mut_flat_set_and_f64_nan_canonicalization() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (_, r, ps) = mb
        .begin_function(
            it.intern("hoisted_loop"),
            &[ParamSpec::new(i_f())],
            false,
            sp,
        )
        .expect("fn");
    let (_, c0) = mb
        .emit_const(r, ConstVal::Int(0.into()), i_f(), sp)
        .expect("c0");
    let (_, c1) = mb
        .emit_const(r, ConstVal::Int(1.into()), i_f(), sp)
        .expect("c1");
    let a0 = emit_i64_array(&mut mb, r, sp);

    let (tb, tps) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(i_f()), ParamSpec::new(ai_f())],
        )
        .expect("tb");
    let (_, t1) = mb
        .emit_const(tb, ConstVal::Int(1.into()), i_f(), sp)
        .expect("t1");
    let (_, t2) = mb
        .emit_const(tb, ConstVal::Int(2.into()), i_f(), sp)
        .expect("t2");
    let (_, next_a) = mb
        .emit_prim(tb, PrimOp::ArraySet, &[tps[1], tps[0], ps[0]], ai_f(), sp)
        .expect("loop_set");
    let (_, next_i) = mb
        .emit_prim(tb, PrimOp::Add, &[tps[0], t1], i_f(), sp)
        .expect("next_i");
    let (_, cont) = mb
        .emit_prim(tb, PrimOp::Lt, &[next_i, t2], b_f(), sp)
        .expect("cont");
    mb.set_region_results(tb, &[cont, next_i, next_a])
        .expect("tb_res");
    let (_, t_outs) = mb
        .emit_theta(r, tb, &[c0, a0], &[i_f(), ai_f()], sp)
        .expect("theta");
    let (_, g0) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[t_outs[1], c0], i_f(), sp)
        .expect("g0");
    let (_, g1) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[t_outs[1], c1], i_f(), sp)
        .expect("g1");
    let (_, sum) = mb
        .emit_prim(r, PrimOp::Add, &[g0, g1], i_f(), sp)
        .expect("sum");
    mb.set_region_results(r, &[sum]).expect("res");

    // Second function verifying F64 NaN canonicalization on inline store.
    let (_, rnan, _) = mb
        .begin_function(it.intern("f64_nan_set"), &[], false, sp)
        .expect("nan");
    let (_, nc0) = mb
        .emit_const(rnan, ConstVal::Int(0.into()), i_f(), sp)
        .expect("nc0");
    let (_, fz) = mb
        .emit_const(rnan, ConstVal::F64(CanonF64::new(0.0)), f_f(), sp)
        .expect("fz");
    let (_, nan_v) = mb
        .emit_prim(rnan, PrimOp::Div, &[fz, fz], f_f(), sp)
        .expect("div_nan");
    let (_, af0) = mb
        .emit_prim(rnan, PrimOp::ArrayMake, &[fz], af_f(), sp)
        .expect("af0");
    let (_, af1) = mb
        .emit_prim(rnan, PrimOp::ArraySet, &[af0, nc0, nan_v], af_f(), sp)
        .expect("af1");
    let (_, got) = mb
        .emit_prim(rnan, PrimOp::ArrayGet, &[af1, nc0], f_f(), sp)
        .expect("got");
    mb.set_region_results(rnan, &[got]).expect("nan_res");

    let zir = mb.finish();
    let atoms = AtomTable::from_interner(&mut it);
    let jit = compile_jit(&zir, atoms, true);
    assert_eq!(
        run_i64(&jit, it.intern("hoisted_loop"), &[&OwnedWord::int(21)]),
        42
    );

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let res = jit
        .call_by_name_owned(it.intern("f64_nan_set"), &mut ctx, &[])
        .expect("nan_call");
    let f = res.as_f64().expect("f64");
    assert_eq!(f.to_bits(), CanonF64::new(f64::NAN).to_bits());
    ctx.heap.release(res).expect("release");
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn theta_hoisted_f64_direct_boxed_and_store_mismatch_fallback() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let unk = EdgeFact::unknown();
    for (nm, p_fact) in [("hoisted_f64_dir", f_f()), ("hoisted_f64_box", unk)] {
        let (_, r, ps) = mb
            .begin_function(it.intern(nm), &[ParamSpec::new(p_fact)], false, sp)
            .expect("fn");
        let (_, c0) = mb
            .emit_const(r, ConstVal::Int(0.into()), i_f(), sp)
            .expect("c0");
        let (_, c1) = mb
            .emit_const(r, ConstVal::Int(1.into()), i_f(), sp)
            .expect("c1");
        let (_, f0) = mb
            .emit_const(r, ConstVal::F64(CanonF64::new(0.0)), f_f(), sp)
            .expect("f0");
        let (_, af0) = mb
            .emit_prim(r, PrimOp::ArrayMake, &[f0, f0], af_f(), sp)
            .expect("af0");
        let (tb, tps) = mb
            .create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(i_f()), ParamSpec::new(af_f())],
            )
            .expect("tb");
        let (_, t1) = mb
            .emit_const(tb, ConstVal::Int(1.into()), i_f(), sp)
            .expect("t1");
        let (_, t2) = mb
            .emit_const(tb, ConstVal::Int(2.into()), i_f(), sp)
            .expect("t2");
        let (_, na) = mb
            .emit_prim(tb, PrimOp::ArraySet, &[tps[1], tps[0], ps[0]], af_f(), sp)
            .expect("set");
        let (_, ni) = mb
            .emit_prim(tb, PrimOp::Add, &[tps[0], t1], i_f(), sp)
            .expect("ni");
        let (_, ct) = mb
            .emit_prim(tb, PrimOp::Lt, &[ni, t2], b_f(), sp)
            .expect("ct");
        mb.set_region_results(tb, &[ct, ni, na]).expect("tb_res");
        let (_, to) = mb
            .emit_theta(r, tb, &[c0, af0], &[i_f(), af_f()], sp)
            .expect("th");
        let (_, g) = mb
            .emit_prim(r, PrimOp::ArrayGet, &[to[1], c1], f_f(), sp)
            .expect("g");
        mb.set_region_results(r, &[g]).expect("r_res");
    }
    let (_, r3, _) = mb
        .begin_function(it.intern("mismatch_fb"), &[], false, sp)
        .expect("fn3");
    let (_, m0) = mb
        .emit_const(r3, ConstVal::Int(0.into()), i_f(), sp)
        .expect("m0");
    let (_, m1) = mb
        .emit_const(r3, ConstVal::Int(1.into()), i_f(), sp)
        .expect("m1");
    let (_, bt) = mb
        .emit_const(r3, ConstVal::Bool(true), b_f(), sp)
        .expect("bt");
    let ma = emit_i64_array(&mut mb, r3, sp);
    let (_, ma2) = mb
        .emit_prim(r3, PrimOp::ArraySet, &[ma, m0, bt], ai_f(), sp)
        .expect("mset");
    let (_, mg) = mb
        .emit_prim(r3, PrimOp::ArrayGet, &[ma2, m1], i_f(), sp)
        .expect("mget");
    mb.set_region_results(r3, &[mg]).expect("r3_res");

    let zir = mb.finish();
    let atoms = AtomTable::from_interner(&mut it);
    let jit = compile_jit(&zir, atoms, true);
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    for (nm, val) in [("hoisted_f64_dir", 3.5), ("hoisted_f64_box", 4.25)] {
        let v = jit
            .call_by_name_owned(it.intern(nm), &mut ctx, &[&OwnedWord::f64(val)])
            .expect("call");
        assert_eq!(v.as_f64(), Some(val));
        ctx.heap.release(v).expect("rel");
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(run_i64(&jit, it.intern("mismatch_fb"), &[]), 20);
}
