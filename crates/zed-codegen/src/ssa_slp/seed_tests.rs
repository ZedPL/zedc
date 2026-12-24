//! Targeted unit tests sealing `>= 95.00%` unrounded R/F/L coverage on
//! `ssa_slp.rs`, `ssa_slp/seed.rs`, `ssa_slp/else_load.rs`, and `ssa_slp/mem.rs`.

#![forbid(unsafe_code)]

use std::slice::from_ref as sref;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ValueId, ZirType,
    plan_module_rc,
};

use super::super::else_load::resolve_in_else;
use super::super::{SlpCarrier, SlpCgOp, resolve_const_bits, same_pack_lanes};
use super::{IndexBase, classify_index};
use crate::{AtomTable, EmitKind, InspectConfig, OptLevel, inspect_module_codegen};

#[test]
fn slp_op_mem_costs_and_f32_const_bits_covered() {
    assert_eq!(SlpCgOp::VecLoad.arity(), 2);
    assert_eq!(SlpCgOp::VecStore.arity(), 3);
    assert_eq!(SlpCgOp::VecLoad.scalar_cost(), 5);
    assert_eq!(SlpCgOp::VecStore.scalar_cost(), 6);

    let mut v2p: FastHashMap<ValueId, (usize, usize)> = FastHashMap::default();
    v2p.insert(ValueId(0), (0, 0));
    assert_eq!(same_pack_lanes(&[ValueId(0), ValueId(99)], &v2p), None);

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f32_fact = EdgeFact::typed(ZirType::F32);
    let (_, rid, _) = b
        .begin_function(interner.intern("f32c"), &[], true, sp)
        .expect("begin_function");
    let cv = ConstVal::F32(CanonF32::new(1.5));
    let (_, c) = b.emit_const(rid, cv, f32_fact, sp).expect("const");
    b.set_region_results(rid, &[c]).expect("fin");
    let m = b.finish();
    assert_eq!(
        resolve_const_bits(&m, c, SlpCarrier::F32X4),
        Some(u64::from(1.5f32.to_bits()))
    );
    assert_eq!(resolve_const_bits(&m, c, SlpCarrier::F64X2), None);
}

#[test]
fn classify_index_edge_and_overflow_cases() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let (_, rid, params) = b
        .begin_function(
            interner.intern("idx_cases"),
            &[
                ParamSpec {
                    name: Some(interner.intern("k")),
                    fact: f_int.clone(),
                },
                ParamSpec {
                    name: Some(interner.intern("r")),
                    fact: f_int.clone(),
                },
            ],
            true,
            sp,
        )
        .expect("begin_function");
    let (k, r) = (params[0], params[1]);
    let (_, c1) = b
        .emit_const(rid, ConstVal::Int(Int::from(1)), f_int.clone(), sp)
        .expect("c1");
    let (_, cmax) = b
        .emit_const(rid, ConstVal::Int(Int::from(i64::MAX)), f_int.clone(), sp)
        .expect("cmax");
    // 1. Const + i64::MAX overflow in peel_const_offset_ctx (line 57)
    let (_, ov_const) = b
        .emit_prim(rid, PrimOp::Add, &[cmax, c1], f_int.clone(), sp)
        .expect("ov_const");
    // 2. Unary op (Neg) -> non-binary inputs (line 68)
    let (_, neg_k) = b
        .emit_prim(rid, PrimOp::Neg, &[k], f_int.clone(), sp)
        .expect("neg_k");
    // 3. (k + i64::MAX) + 1 -> delta overflow (line 87)
    let (_, k_max) = b
        .emit_prim(rid, PrimOp::Add, &[k, cmax], f_int.clone(), sp)
        .expect("k_max");
    let (_, k_ov) = b
        .emit_prim(rid, PrimOp::Add, &[k_max, c1], f_int.clone(), sp)
        .expect("k_ov");
    // 4. (k + i64::MAX) + (r + 1) -> Sum offset overflow (line 115)
    let (_, r_1) = b
        .emit_prim(rid, PrimOp::Add, &[r, c1], f_int.clone(), sp)
        .expect("r_1");
    let (_, sum_ov) = b
        .emit_prim(rid, PrimOp::Add, &[k_max, r_1], f_int.clone(), sp)
        .expect("sum_ov");
    // 5. Sub and LHS-const Add
    let (_, sub1) = b
        .emit_prim(rid, PrimOp::Sub, &[k, c1], f_int.clone(), sp)
        .expect("sub1");
    let (_, lhs_add) = b
        .emit_prim(rid, PrimOp::Add, &[c1, k], f_int.clone(), sp)
        .expect("lhs_add");
    b.set_region_results(rid, &[lhs_add]).expect("fin");
    let m = b.finish();

    assert_eq!(classify_index(&m, ov_const), (IndexBase::Rel(cmax), 1));
    assert_eq!(classify_index(&m, neg_k), (IndexBase::Rel(neg_k), 0));
    assert_eq!(classify_index(&m, k_ov), (IndexBase::Rel(k_max), 1));
    assert_eq!(classify_index(&m, sum_ov), (IndexBase::Rel(sum_ov), 0));
    assert_eq!(classify_index(&m, sub1), (IndexBase::Rel(k), -1));
    assert_eq!(classify_index(&m, lhs_add), (IndexBase::Rel(k), 1));
}

#[test]
fn resolve_in_else_load_param_and_bounds() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let (_, rid, params) = b
        .begin_function(
            interner.intern("res_else"),
            &[ParamSpec {
                name: Some(interner.intern("x")),
                fact: f_int.clone(),
            }],
            true,
            sp,
        )
        .expect("begin_function");
    let x = params[0];
    let (body, bparams) = b
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec {
                name: None,
                fact: f_int.clone(),
            }],
        )
        .expect("body");
    let (_, lp0) = b.emit_load_param(body, 0, f_int.clone(), sp).expect("lp0");
    let (_, lp9) = b.emit_load_param(body, 9, f_int.clone(), sp).expect("lp9");
    b.set_region_results(body, &[lp0]).expect("fin body");
    b.set_region_results(rid, &[x]).expect("fin");
    let m = b.finish();

    assert_eq!(resolve_in_else(&m, Some((body, &[x])), lp0), x);
    assert_eq!(resolve_in_else(&m, Some((body, &[x])), lp9), lp9);
    assert_eq!(resolve_in_else(&m, Some((body, &[x])), bparams[0]), x);
    assert_eq!(
        resolve_in_else(&m, Some((body, &[])), bparams[0]),
        bparams[0]
    );
    assert_eq!(resolve_in_else(&m, None, lp0), lp0);
}

#[test]
fn else_load_rejection_paths_and_seed_self_use_splat() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));

    // Helper: empty handler arm returning 0.0
    let mk_arm = |b: &mut ModuleBuilder, in_facts: &[EdgeFact], f_f64: &EdgeFact| {
        let mut ps: Vec<ParamSpec> = in_facts
            .iter()
            .cloned()
            .map(|fact| ParamSpec { name: None, fact })
            .collect();
        ps.push(ParamSpec {
            name: None,
            fact: EdgeFact::default(),
        });
        let (arm, _) = b.create_region(RegionKind::ElseHandler, &ps).expect("arm");
        let (_, z) = b
            .emit_const(arm, ConstVal::F64(CanonF64::new(0.0)), f_f64.clone(), sp)
            .expect("z");
        b.set_region_results(arm, &[z]).expect("fin arm");
        arm
    };

    let (_, rid, params) = b
        .begin_function(
            interner.intern("else_reject_and_splat"),
            &[
                ParamSpec {
                    name: Some(interner.intern("a")),
                    fact: f_arr.clone(),
                },
                ParamSpec {
                    name: Some(interner.intern("k")),
                    fact: f_int.clone(),
                },
                ParamSpec {
                    name: Some(interner.intern("s")),
                    fact: f_f64.clone(),
                },
            ],
            true,
            sp,
        )
        .expect("begin_function");
    let (a, k, s) = (params[0], params[1], params[2]);

    // Case A: ElseHandle ending in non-ArrayGet (Add) -> else_load line 135
    let (b_add, bp_add) = b
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec {
                name: None,
                fact: f_f64.clone(),
            }],
        )
        .expect("b_add");
    let (_, sum_v) = b
        .emit_prim(
            b_add,
            PrimOp::Add,
            &[bp_add[0], bp_add[0]],
            f_f64.clone(),
            sp,
        )
        .expect("sum_v");
    b.set_region_results(b_add, &[sum_v]).expect("fin b_add");
    let arm_a = mk_arm(&mut b, sref(&f_f64), &f_f64);
    let (_, e_add) = b
        .emit_else_handle(rid, b_add, &[], Some(arm_a), &[s], sref(&f_f64), sp)
        .expect("e_add");

    // Case B: ElseHandle with impure prefix (Mul before ArrayGet) -> line 100 / 137
    let (b_mul, bp_mul) = b
        .create_region(
            RegionKind::ElseBody,
            &[
                ParamSpec {
                    name: None,
                    fact: f_arr.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: f_int.clone(),
                },
            ],
        )
        .expect("b_mul");
    let (_, c2) = b
        .emit_const(b_mul, ConstVal::Int(Int::from(2)), f_int.clone(), sp)
        .expect("c2");
    let (_, idx_mul) = b
        .emit_prim(b_mul, PrimOp::Mul, &[bp_mul[1], c2], f_int.clone(), sp)
        .expect("idx_mul");
    let (_, g_mul) = b
        .emit_prim(
            b_mul,
            PrimOp::ArrayGet,
            &[bp_mul[0], idx_mul],
            f_f64.clone(),
            sp,
        )
        .expect("g_mul");
    b.set_region_results(b_mul, &[g_mul]).expect("fin b_mul");
    let arm_b = mk_arm(&mut b, &[f_arr.clone(), f_int.clone()], &f_f64);
    let (_, e_mul) = b
        .emit_else_handle(rid, b_mul, &[], Some(arm_b), &[a, k], sref(&f_f64), sp)
        .expect("e_mul");

    // Case C: ElseHandle with offset > MAX_ELSE_CONST_OFFSET (2000) -> line 172
    let (b_big, bp_big) = b
        .create_region(
            RegionKind::ElseBody,
            &[
                ParamSpec {
                    name: None,
                    fact: f_arr.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: f_int.clone(),
                },
            ],
        )
        .expect("b_big");
    let (_, c2000) = b
        .emit_const(b_big, ConstVal::Int(Int::from(2000)), f_int.clone(), sp)
        .expect("c2000");
    let (_, idx_big) = b
        .emit_prim(b_big, PrimOp::Add, &[bp_big[1], c2000], f_int.clone(), sp)
        .expect("idx_big");
    let (_, g_big) = b
        .emit_prim(
            b_big,
            PrimOp::ArrayGet,
            &[bp_big[0], idx_big],
            f_f64.clone(),
            sp,
        )
        .expect("g_big");
    b.set_region_results(b_big, &[g_big]).expect("fin b_big");
    let arm_c = mk_arm(&mut b, &[f_arr.clone(), f_int.clone()], &f_f64);
    let (_, e_big) = b
        .emit_else_handle(rid, b_big, &[], Some(arm_c), &[a, k], sref(&f_f64), sp)
        .expect("e_big");

    // Case D: ElseHandle where last_out != reg.results[0] -> line 153
    let (b_res, bp_res) = b
        .create_region(
            RegionKind::ElseBody,
            &[
                ParamSpec {
                    name: None,
                    fact: f_arr.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: f_int.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: f_f64.clone(),
                },
            ],
        )
        .expect("b_res");
    let (_, _g_unused) = b
        .emit_prim(
            b_res,
            PrimOp::ArrayGet,
            &[bp_res[0], bp_res[1]],
            f_f64.clone(),
            sp,
        )
        .expect("g_unused");
    b.set_region_results(b_res, &[bp_res[2]])
        .expect("fin b_res");
    let arm_d = mk_arm(
        &mut b,
        &[f_arr.clone(), f_int.clone(), f_f64.clone()],
        &f_f64,
    );
    let (_, e_res) = b
        .emit_else_handle(rid, b_res, &[], Some(arm_d), &[a, k, s], sref(&f_f64), sp)
        .expect("e_res");

    // Case E: Contiguous bare ArrayGet a[0], a[1] + self-use (a0 * a1) + splat (a0 * s, a1 * s)
    let f_i64 = EdgeFact::typed(ZirType::Int).with_domain(zed_zir::DomainSummary::from_interval(
        zed_zir::IntInterval::closed(Int::from(0), Int::from(16)),
    ));
    let (_, c0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0)), f_i64.clone(), sp)
        .expect("c0");
    let (_, c1) = b
        .emit_const(rid, ConstVal::Int(Int::from(1)), f_i64.clone(), sp)
        .expect("c1");
    let (_, c2) = b
        .emit_const(rid, ConstVal::Int(Int::from(2)), f_i64, sp)
        .expect("c2");
    let (_, a0) = b
        .emit_prim(rid, PrimOp::ArrayGet, &[a, c0], f_f64.clone(), sp)
        .expect("a0");
    let (_, a1) = b
        .emit_prim(rid, PrimOp::ArrayGet, &[a, c1], f_f64.clone(), sp)
        .expect("a1");
    // Keep `a` live past `a1` so Drop(a) attaches to `a2` rather than `a1`.
    let (_, a2) = b
        .emit_prim(rid, PrimOp::ArrayGet, &[a, c2], f_f64.clone(), sp)
        .expect("a2");
    // Self-use: both inputs from same VecLoad pack -> hits seed.rs `i0 == i1`
    let (_, self_mul) = b
        .emit_prim(rid, PrimOp::Mul, &[a0, a1], f_f64.clone(), sp)
        .expect("self_mul");
    // Splat operand: both lanes multiply by `s` -> hits ssa_slp.rs splat fast-path
    let (_, m0) = b
        .emit_prim(rid, PrimOp::Mul, &[a0, s], f_f64.clone(), sp)
        .expect("m0");
    let (_, m1) = b
        .emit_prim(rid, PrimOp::Mul, &[a1, s], f_f64.clone(), sp)
        .expect("m1");
    let (_, n0) = b
        .emit_prim(rid, PrimOp::Mul, &[m0, s], f_f64.clone(), sp)
        .expect("n0");
    let (_, n1) = b
        .emit_prim(rid, PrimOp::Mul, &[m1, s], f_f64.clone(), sp)
        .expect("n1");
    let (_, p0) = b
        .emit_prim(rid, PrimOp::Add, &[n0, s], f_f64.clone(), sp)
        .expect("p0");
    let (_, p1) = b
        .emit_prim(rid, PrimOp::Add, &[n1, s], f_f64.clone(), sp)
        .expect("p1");
    let (_, t0) = b
        .emit_prim(rid, PrimOp::Add, &[p0, p1], f_f64.clone(), sp)
        .expect("t0");
    let (_, t1) = b
        .emit_prim(rid, PrimOp::Add, &[t0, self_mul], f_f64.clone(), sp)
        .expect("t1");
    let (_, t2) = b
        .emit_prim(rid, PrimOp::Add, &[t1, e_add[0]], f_f64.clone(), sp)
        .expect("t2");
    let (_, t3) = b
        .emit_prim(rid, PrimOp::Add, &[t2, e_mul[0]], f_f64.clone(), sp)
        .expect("t3");
    let (_, t4) = b
        .emit_prim(rid, PrimOp::Add, &[t3, e_big[0]], f_f64.clone(), sp)
        .expect("t4");
    let (_, t5) = b
        .emit_prim(rid, PrimOp::Add, &[t4, e_res[0]], f_f64.clone(), sp)
        .expect("t5");
    let (_, out) = b
        .emit_prim(rid, PrimOp::Add, &[t5, a2], f_f64, sp)
        .expect("out");
    b.set_region_results(rid, &[out]).expect("fin");

    let m = b.finish();
    let rc = plan_module_rc(&m).expect("rc");
    let atoms = AtomTable::default();
    let cfg = InspectConfig {
        opt_level: OptLevel::Speed,
        emit: EmitKind::Clif,
        enable_proof_opts: true,
    };
    let funcs = inspect_module_codegen(&m, &rc, atoms, Some(&interner), cfg).expect("inspect");
    assert_eq!(funcs.len(), 1);
    assert!(
        funcs[0].clif.contains("load.f64x2"),
        "expected VecLoad on contiguous a[0], a[1]"
    );
    assert!(
        funcs[0].clif.contains("splat.f64x2"),
        "expected splat.f64x2 for broadcast scalar operand `s`"
    );
}
