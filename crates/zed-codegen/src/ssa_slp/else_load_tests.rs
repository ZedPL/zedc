//! Targeted unit tests sealing `>= 95.00%` unrounded R/F/L coverage on
//! `ssa_slp/else_load.rs`, `ssa_slp/mem.rs`, `ssa_slp/seed.rs`, and `ssa_slp.rs`.

#![forbid(unsafe_code)]

use std::slice::from_ref as sref;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, Purity,
    RegionId, RegionKind, ValueId, ZirType, plan_module_rc,
};

use crate::{AtomTable, EmitKind, InspectConfig, OptLevel, inspect_module_codegen};

fn inspect_clif(b: ModuleBuilder, interner: &Interner) -> String {
    let m = b.finish();
    let rc = plan_module_rc(&m).expect("rc");
    let cfg = InspectConfig {
        opt_level: OptLevel::Speed,
        emit: EmitKind::Clif,
        enable_proof_opts: true,
    };
    let funcs =
        inspect_module_codegen(&m, &rc, AtomTable::default(), Some(interner), cfg).expect("cg");
    assert_eq!(funcs.len(), 1);
    funcs[0].clif.clone()
}

fn pnamed(interner: &mut Interner, name: &str, fact: EdgeFact) -> ParamSpec {
    ParamSpec {
        name: Some(interner.intern(name)),
        fact,
    }
}

fn np(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn mk_default_arm(b: &mut ModuleBuilder, ins: &[EdgeFact], out: &EdgeFact) -> RegionId {
    let sp = Span::synthetic();
    let mut specs = vec![np(EdgeFact::default())];
    specs.extend(
        ins.iter()
            .cloned()
            .map(|fact| ParamSpec { name: None, fact }),
    );
    let (arm, _) = b
        .create_region(RegionKind::ElseHandler, &specs)
        .expect("else arm");
    let (_, z) = b
        .emit_const(arm, ConstVal::F64(CanonF64::new(0.0)), out.clone(), sp)
        .expect("arm zero");
    b.set_region_results(arm, &[z]).expect("fin arm");
    arm
}

#[expect(clippy::too_many_arguments, reason = "test fixture builder")]
fn emit_else_rel_load(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arr: ValueId,
    idx: ValueId,
    off: i64,
    f_arr: &EdgeFact,
    f_idx: &EdgeFact,
    f_f64: &EdgeFact,
) -> ValueId {
    let sp = Span::synthetic();
    let (body, bp) = b
        .create_region(
            RegionKind::ElseBody,
            &[np(f_arr.clone()), np(f_idx.clone())],
        )
        .expect("rel body");
    let idx_in = if off == 0 {
        bp[1]
    } else {
        let (_, c) = b
            .emit_const(body, ConstVal::Int(Int::from(off)), f_idx.clone(), sp)
            .expect("off const");
        let (_, s) = b
            .emit_prim(body, PrimOp::Add, &[bp[1], c], f_idx.clone(), sp)
            .expect("idx add");
        s
    };
    let (_, g) = b
        .emit_prim(body, PrimOp::ArrayGet, &[bp[0], idx_in], f_f64.clone(), sp)
        .expect("rel get");
    b.set_region_results(body, &[g]).expect("fin rel body");
    let arm = mk_default_arm(b, &[f_arr.clone(), f_idx.clone()], f_f64);
    let (_, outs) = b
        .emit_else_handle(rid, body, &[], Some(arm), &[arr, idx], sref(f_f64), sp)
        .expect("else rel");
    outs[0]
}

#[expect(
    clippy::too_many_arguments,
    reason = "test helper for ElseHandle Sum index load"
)]
fn emit_else_sum_load(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arr: ValueId,
    i0: ValueId,
    i1: ValueId,
    off: i64,
    f_arr: &EdgeFact,
    f_idx: &EdgeFact,
    f_f64: &EdgeFact,
) -> ValueId {
    let sp = Span::synthetic();
    let (body, bp) = b
        .create_region(
            RegionKind::ElseBody,
            &[np(f_arr.clone()), np(f_idx.clone()), np(f_idx.clone())],
        )
        .expect("sum body");
    let (_, sum) = b
        .emit_prim(body, PrimOp::Add, &[bp[1], bp[2]], f_idx.clone(), sp)
        .expect("sum add");
    let idx_in = if off == 0 {
        sum
    } else {
        let (_, c) = b
            .emit_const(body, ConstVal::Int(Int::from(off)), f_idx.clone(), sp)
            .expect("sum off");
        let (_, s) = b
            .emit_prim(body, PrimOp::Add, &[sum, c], f_idx.clone(), sp)
            .expect("sum add off");
        s
    };
    let (_, g) = b
        .emit_prim(body, PrimOp::ArrayGet, &[bp[0], idx_in], f_f64.clone(), sp)
        .expect("sum get");
    b.set_region_results(body, &[g]).expect("fin sum body");
    let arm = mk_default_arm(b, &[f_arr.clone(), f_idx.clone(), f_idx.clone()], f_f64);
    let (_, outs) = b
        .emit_else_handle(rid, body, &[], Some(arm), &[arr, i0, i1], sref(f_f64), sp)
        .expect("else sum");
    outs[0]
}

#[test]
fn else_load_rel_sum_and_boxed_index_emit() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_i64 = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(100)),
    ));
    let f_boxed_int = EdgeFact::typed(ZirType::Int);

    let fname = interner.intern("else_rel_sum_boxed");
    let (_, rid, params) = b
        .begin_function(
            fname,
            &[
                pnamed(&mut interner, "a", f_arr.clone()),
                pnamed(&mut interner, "k", f_i64.clone()),
                pnamed(&mut interner, "r", f_i64.clone()),
                pnamed(&mut interner, "kb", f_boxed_int.clone()),
                pnamed(&mut interner, "s", f_f64.clone()),
            ],
            true,
            sp,
        )
        .expect("begin_function");
    let (a, k, r, kb, s) = (params[0], params[1], params[2], params[3], params[4]);

    // Pair 1: IndexBase::Rel(k), off=0,1 (unboxed I64, off == 0)
    let r0 = emit_else_rel_load(&mut b, rid, a, k, 0, &f_arr, &f_i64, &f_f64);
    let r1 = emit_else_rel_load(&mut b, rid, a, k, 1, &f_arr, &f_i64, &f_f64);
    // Pair 2: IndexBase::Rel(k), off=2,3 (unboxed I64, off != 0)
    let r2 = emit_else_rel_load(&mut b, rid, a, k, 2, &f_arr, &f_i64, &f_f64);
    let r3 = emit_else_rel_load(&mut b, rid, a, k, 3, &f_arr, &f_i64, &f_f64);
    // Pair 3: IndexBase::Sum(k, r), off=0,1 (triggers sadd_overflow + slow_blk guard)
    let s0 = emit_else_sum_load(&mut b, rid, a, k, r, 0, &f_arr, &f_i64, &f_f64);
    let s1 = emit_else_sum_load(&mut b, rid, a, k, r, 1, &f_arr, &f_i64, &f_f64);
    // Pair 4: IndexBase::Rel(kb), off=0,1 (boxed Int -> unbox_i64_guarded SsaVal::Word)
    let b0 = emit_else_rel_load(&mut b, rid, a, kb, 0, &f_arr, &f_boxed_int, &f_f64);
    let b1 = emit_else_rel_load(&mut b, rid, a, kb, 1, &f_arr, &f_boxed_int, &f_f64);
    // Pair 5: IndexBase::Sum(kb, k), off=0,1 (boxed lhs in Sum -> unbox_i64_guarded None arm)
    let sb0 = emit_else_sum_load(&mut b, rid, a, kb, k, 0, &f_arr, &f_boxed_int, &f_f64);
    let sb1 = emit_else_sum_load(&mut b, rid, a, kb, k, 1, &f_arr, &f_boxed_int, &f_f64);

    // Keep `a` alive past all pairs via a trailing load.
    let (_, c0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0)), f_i64, sp)
        .expect("c0");
    let (_, tail_a) = b
        .emit_prim(rid, PrimOp::ArrayGet, &[a, c0], f_f64.clone(), sp)
        .expect("tail_a");

    // Seed arithmetic on all 4 pairs so every VecLoad pack is profitable.
    let mut acc = tail_a;
    for (x, y) in [(r0, r1), (r2, r3), (s0, s1), (b0, b1), (sb0, sb1)] {
        let (_, m0) = b
            .emit_prim(rid, PrimOp::Mul, &[x, s], f_f64.clone(), sp)
            .expect("m0");
        let (_, m1) = b
            .emit_prim(rid, PrimOp::Mul, &[y, s], f_f64.clone(), sp)
            .expect("m1");
        let (_, p) = b
            .emit_prim(rid, PrimOp::Add, &[m0, m1], f_f64.clone(), sp)
            .expect("p");
        let (_, next) = b
            .emit_prim(rid, PrimOp::Add, &[acc, p], f_f64.clone(), sp)
            .expect("acc");
        acc = next;
    }
    b.set_region_results(rid, &[acc]).expect("fin");

    let clif = inspect_clif(b, &interner);
    assert!(
        clif.contains("load.f64x2"),
        "expected load.f64x2 for ElseHandle Rel/Sum/Boxed loads"
    );
    assert!(
        clif.contains("sadd_overflow"),
        "expected sadd_overflow guard for IndexBase::Sum"
    );
}

#[test]
fn else_load_rejects_seed_filters_and_blob_intern() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_f32 = EdgeFact::typed(ZirType::F32);
    let f_i64 = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(16)),
    ));
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_str = EdgeFact::typed(ZirType::Str);

    let fname = interner.intern("else_reject_and_seed_misc");
    let (_, rid, params) = b
        .begin_function(
            fname,
            &[
                pnamed(&mut interner, "a", f_arr.clone()),
                pnamed(&mut interner, "x", f_f32.clone()),
                pnamed(&mut interner, "n", f_int.clone()),
                pnamed(&mut interner, "s", f_f64.clone()),
            ],
            true,
            sp,
        )
        .expect("begin_function");
    let (a, x, n, s) = (params[0], params[1], params[2], params[3]);

    // 1. ElseHandle with 2 results -> else_load.rs `reg.results.len() != 1`
    let (b_two, bp_two) = b
        .create_region(RegionKind::ElseBody, &[np(f_f64.clone())])
        .expect("b_two");
    b.set_region_results(b_two, &[bp_two[0], bp_two[0]])
        .expect("fin b_two");
    let (arm_two, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[np(f_f64.clone()), np(EdgeFact::default())],
        )
        .expect("arm_two");
    let (_, z0) = b
        .emit_const(
            arm_two,
            ConstVal::F64(CanonF64::new(0.0)),
            f_f64.clone(),
            sp,
        )
        .expect("z0");
    b.set_region_results(arm_two, &[z0, z0])
        .expect("fin arm_two");
    let (_, e_two) = b
        .emit_else_handle(
            rid,
            b_two,
            &[],
            Some(arm_two),
            &[s],
            &[f_f64.clone(), f_f64.clone()],
            sp,
        )
        .expect("e_two");

    // 2. Impure ArrayGet -> mem.rs `!pure_ok` (line 116)
    let (_, c0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0)), f_i64.clone(), sp)
        .expect("c0");
    let (_, c1) = b
        .emit_const(rid, ConstVal::Int(Int::from(1)), f_i64.clone(), sp)
        .expect("c1");
    let (_, c2) = b
        .emit_const(rid, ConstVal::Int(Int::from(2)), f_i64, sp)
        .expect("c2");
    let mut f_impure_f64 = f_f64.clone();
    f_impure_f64.purity = Purity::Impure;
    let (_, g_imp) = b
        .emit_prim(rid, PrimOp::ArrayGet, &[a, c2], f_impure_f64, sp)
        .expect("g_imp");

    // 3. Contiguous pure ArrayGet a[0], a[1] + F32 op (carrier.lanes() != 2) + unproved I64 Add
    let (_, a0) = b
        .emit_prim(rid, PrimOp::ArrayGet, &[a, c0], f_f64.clone(), sp)
        .expect("a0");
    let (_, a1) = b
        .emit_prim(rid, PrimOp::ArrayGet, &[a, c1], f_f64.clone(), sp)
        .expect("a1");
    let (_, f32_c) = b
        .emit_const(rid, ConstVal::F32(CanonF32::new(2.0)), f_f32.clone(), sp)
        .expect("f32_c");
    let (_, _f32_sum) = b
        .emit_prim(rid, PrimOp::Add, &[x, f32_c], f_f32, sp)
        .expect("f32_sum");
    let (_, _unproved_i64) = b
        .emit_prim(rid, PrimOp::Add, &[n, n], f_int, sp)
        .expect("unproved_i64");
    // 4. Long string constant -> exercises FuncLowerCtx::intern_blob_val (ssa_slp.rs line 481)
    let (_, _blob_s) = b
        .emit_const(
            rid,
            ConstVal::Str(String::from(
                "zed_slp_blob_intern_coverage_probe_longer_than_small_const",
            )),
            f_str,
            sp,
        )
        .expect("blob_s");

    let (_, m0) = b
        .emit_prim(rid, PrimOp::Mul, &[a0, s], f_f64.clone(), sp)
        .expect("m0");
    let (_, m1) = b
        .emit_prim(rid, PrimOp::Mul, &[a1, s], f_f64.clone(), sp)
        .expect("m1");
    let (_, t0) = b
        .emit_prim(rid, PrimOp::Add, &[m0, m1], f_f64.clone(), sp)
        .expect("t0");
    let (_, t1) = b
        .emit_prim(rid, PrimOp::Add, &[t0, e_two[0]], f_f64.clone(), sp)
        .expect("t1");
    let (_, out) = b
        .emit_prim(rid, PrimOp::Add, &[t1, g_imp], f_f64, sp)
        .expect("out");
    b.set_region_results(rid, &[out]).expect("fin");

    let clif = inspect_clif(b, &interner);
    assert!(clif.contains("load.f64x2"));
}

#[test]
fn mem_hoisted_noncontig_nonflat_store_and_else_guards() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let f_barr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)));
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_i64 = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(16)),
    ));

    let fname = interner.intern("mem_hoisted_and_guards");
    let (_, rid, params) = b
        .begin_function(
            fname,
            &[
                pnamed(&mut interner, "a", f_arr.clone()),
                pnamed(&mut interner, "ba", f_barr.clone()),
                pnamed(&mut interner, "s", f_f64.clone()),
            ],
            true,
            sp,
        )
        .expect("begin_function");
    let (a, ba, s) = (params[0], params[1], params[2]);

    let (_, c0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0)), f_i64.clone(), sp)
        .expect("c0");
    let (_, c1) = b
        .emit_const(rid, ConstVal::Int(Int::from(1)), f_i64.clone(), sp)
        .expect("c1");
    let (_, c2) = b
        .emit_const(rid, ConstVal::Int(Int::from(2)), f_i64.clone(), sp)
        .expect("c2");
    let (_, c3) = b
        .emit_const(rid, ConstVal::Int(Int::from(3)), f_i64.clone(), sp)
        .expect("c3");
    let (_, bt) = b
        .emit_const(rid, ConstVal::Bool(true), f_bool.clone(), sp)
        .expect("bt");

    // 1. Scalar a[0] populates hoisted_flat_vecs; non-contig gap skips to VecLoad a[2], a[3].
    let (_, a0) = b
        .emit_prim(rid, PrimOp::ArrayGet, &[a, c0], f_f64.clone(), sp)
        .expect("a0");
    let (_, a2) = b
        .emit_prim(rid, PrimOp::ArrayGet, &[a, c2], f_f64.clone(), sp)
        .expect("a2");
    let (_, a3) = b
        .emit_prim(rid, PrimOp::ArrayGet, &[a, c3], f_f64.clone(), sp)
        .expect("a3");
    let (_, m0) = b
        .emit_prim(rid, PrimOp::Mul, &[a2, s], f_f64.clone(), sp)
        .expect("m0");
    let (_, m1) = b
        .emit_prim(rid, PrimOp::Mul, &[a3, s], f_f64.clone(), sp)
        .expect("m1");

    // 2. Adjacent ArraySet storing Bool -> mem.rs non-flat carrier rejection (L269).
    let (_, ba1) = b
        .emit_prim(rid, PrimOp::ArraySet, &[ba, c0, bt], f_barr.clone(), sp)
        .expect("ba1");
    let (_, _ba2) = b
        .emit_prim(rid, PrimOp::ArraySet, &[ba1, c1, bt], f_barr, sp)
        .expect("ba2");

    // 3. ElseHandle with unused array param -> non-empty entry_ops drop (else_load.rs L148).
    let (b_drop, bp_drop) = b
        .create_region(
            RegionKind::ElseBody,
            &[np(f_arr.clone()), np(f_f64.clone())],
        )
        .expect("b_drop");
    b.set_region_results(b_drop, &[bp_drop[1]])
        .expect("fin b_drop");
    let arm_drop = mk_default_arm(&mut b, &[f_arr.clone(), f_f64.clone()], &f_f64);
    let (_, e_drop) = b
        .emit_else_handle(rid, b_drop, &[], Some(arm_drop), &[a, s], sref(&f_f64), sp)
        .expect("e_drop");

    // 4. ElseHandle with local Const as ArrayGet target -> !is_outer(arr_vid) (else_load.rs L175)
    //    and dead/const-fold prefix Const (else_load.rs L98).
    let (b_loc, bp_loc) = b
        .create_region(RegionKind::ElseBody, &[np(f_i64.clone())])
        .expect("b_loc");
    let (_, lc0) = b
        .emit_const(b_loc, ConstVal::Int(Int::from(0)), f_i64.clone(), sp)
        .expect("lc0");
    let (_, _lc1) = b
        .emit_const(b_loc, ConstVal::Int(Int::from(0)), f_i64.clone(), sp)
        .expect("lc1");
    let (_, lg) = b
        .emit_prim(
            b_loc,
            PrimOp::ArrayGet,
            &[lc0, bp_loc[0]],
            f_f64.clone(),
            sp,
        )
        .expect("lg");
    b.set_region_results(b_loc, &[lg]).expect("fin b_loc");
    let arm_loc = mk_default_arm(&mut b, &[f_i64], &f_f64);
    let (_, e_loc) = b
        .emit_else_handle(rid, b_loc, &[], Some(arm_loc), &[c0], sref(&f_f64), sp)
        .expect("e_loc");

    let (_, t0) = b
        .emit_prim(rid, PrimOp::Add, &[m0, m1], f_f64.clone(), sp)
        .expect("t0");
    let (_, t1) = b
        .emit_prim(rid, PrimOp::Add, &[t0, a0], f_f64.clone(), sp)
        .expect("t1");
    let (_, t2) = b
        .emit_prim(rid, PrimOp::Add, &[t1, e_drop[0]], f_f64.clone(), sp)
        .expect("t2");
    let (_, out) = b
        .emit_prim(rid, PrimOp::Add, &[t2, e_loc[0]], f_f64, sp)
        .expect("out");
    b.set_region_results(rid, &[out]).expect("fin");

    let clif = inspect_clif(b, &interner);
    assert!(clif.contains("load.f64x2"));
}
