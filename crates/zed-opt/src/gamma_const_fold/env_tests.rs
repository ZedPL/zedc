//! Focused unit tests for [`super::env`] covering every `ScopedEnv` rollback,
//! constant/negated fact evaluation, and `Gamma` branch-predicate extraction path.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, Purity, ZirType};

use super::env::{
    ArmFact, KnownFact, NegFact, ScopedEnv, const_to_fact, eval_prim_with_env,
    extract_gamma_arm_facts, static_gamma_arm,
};

#[test]
fn env_rollback_static_gamma_and_eval_prim_cover_all_arms() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let sym_a = it.intern("ok");
    let sym_b = it.intern("err");

    let mut b = ModuleBuilder::new();
    let (fid, fr, fp) = b
        .begin_function(
            it.intern("f"),
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
                ParamSpec::new(EdgeFact::typed(ZirType::Int)),
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
                ParamSpec::new(EdgeFact::typed(ZirType::F64)),
                ParamSpec::new(EdgeFact::typed(ZirType::Bool).with_purity(Purity::Impure)),
            ],
            true,
            sp,
        )
        .expect("begin_function");
    b.set_entry(fid);
    b.set_region_results(fr, &[fp[0]]).expect("results");
    let m = b.finish();

    let mut env = ScopedEnv::default();
    assert!(env.set_fact(fp[0], KnownFact::Bool(true)));
    assert!(!env.set_fact(fp[0], KnownFact::Bool(true)));
    let mark = env.mark();
    assert!(env.set_fact(fp[0], KnownFact::Bool(false)));
    assert!(env.add_neg(fp[1], NegFact::NotInt(7)));
    assert!(!env.add_neg(fp[1], NegFact::NotInt(7)));
    assert!(env.add_neg(fp[1], NegFact::NotInt(8)));
    assert!(env.apply_arm_fact(ArmFact::Pos(fp[2], KnownFact::Atom(sym_a))));
    assert!(env.apply_arm_fact(ArmFact::Neg(fp[2], NegFact::NotAtomTag(sym_b))));
    env.copy_from(fp[0], fp[4]);
    assert_eq!(env.get_fact(fp[4]), Some(KnownFact::Bool(false)));
    env.copy_from(fp[1], fp[3]);
    assert!(env.has_neg(fp[3], NegFact::NotInt(7)));
    env.rollback(mark);
    assert_eq!(env.get_fact(fp[0]), Some(KnownFact::Bool(true)));
    assert!(!env.has_neg(fp[1], NegFact::NotInt(7)));
    assert!(env.get_fact(fp[2]).is_none());

    assert_eq!(
        const_to_fact(&ConstVal::Bool(true)),
        Some(KnownFact::Bool(true))
    );
    assert_eq!(
        const_to_fact(&ConstVal::Int(Int::from(5))),
        Some(KnownFact::Int(5))
    );
    assert_eq!(
        const_to_fact(&ConstVal::Atom(sym_a)),
        Some(KnownFact::Atom(sym_a))
    );
    assert_eq!(const_to_fact(&ConstVal::Unit), None);

    assert_eq!(static_gamma_arm(&env, fp[1], 1), Some(0));
    assert_eq!(static_gamma_arm(&env, fp[0], 2), Some(1));
    env.set_fact(fp[1], KnownFact::Int(2));
    assert_eq!(static_gamma_arm(&env, fp[1], 4), Some(2));
    assert_eq!(static_gamma_arm(&env, fp[1], 2), None);
    env.set_fact(fp[2], KnownFact::Atom(sym_a));
    assert_eq!(static_gamma_arm(&env, fp[2], 2), None);
    env.set_fact(fp[2], KnownFact::AtomTag(sym_a));
    assert_eq!(static_gamma_arm(&env, fp[2], 2), None);

    // `eval_prim_with_env`: Not, And, Or, Eq, Ne, Lt/Le/Gt/Ge, AtomTag, AtomIs, IsAnyAtom.
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::Not, &[fp[0]]),
        Some(ConstVal::Bool(false))
    );
    assert_eq!(eval_prim_with_env(&m, &env, PrimOp::Not, &[fp[1]]), None);
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::And, &[fp[0], fp[0]]),
        Some(ConstVal::Bool(true))
    );
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::Or, &[fp[0], fp[1]]),
        Some(ConstVal::Bool(true))
    );
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::Or, &[fp[1], fp[0]]),
        Some(ConstVal::Bool(true))
    );
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::Or, &[fp[0], fp[4]]),
        None
    );
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::And, &[fp[0], fp[3]]),
        None
    );

    // Self-equality on exact vs non-exact (`F64`) types.
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::Eq, &[fp[0], fp[0]]),
        Some(ConstVal::Bool(true))
    );
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::Ne, &[fp[0], fp[0]]),
        Some(ConstVal::Bool(false))
    );
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::Eq, &[fp[3], fp[3]]),
        None
    );

    // Ordering ops on Int facts + fallback on non-Int.
    for (op, expect) in [
        (PrimOp::Lt, false),
        (PrimOp::Le, true),
        (PrimOp::Gt, false),
        (PrimOp::Ge, true),
    ] {
        assert_eq!(
            eval_prim_with_env(&m, &env, op, &[fp[1], fp[1]]),
            Some(ConstVal::Bool(expect))
        );
    }
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::Lt, &[fp[0], fp[1]]),
        None
    );

    // AtomTag, AtomIs, IsAnyAtom positive + negative + non-atom fallback.
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::AtomTag, &[fp[2]]),
        Some(ConstVal::Atom(sym_a))
    );
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::AtomTag, &[fp[1]]),
        None
    );
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::AtomIs(sym_a), &[fp[2]]),
        Some(ConstVal::Bool(true))
    );
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::IsAnyAtom, &[fp[2]]),
        Some(ConstVal::Bool(true))
    );
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::IsAnyAtom, &[fp[1]]),
        None
    );
    assert_eq!(
        eval_prim_with_env(&m, &env, PrimOp::Add, &[fp[1], fp[1]]),
        None
    );

    // Negated disequalities for Bool, Int, Atom in both operand orders.
    let mut e2 = ScopedEnv::default();
    e2.set_fact(fp[0], KnownFact::Bool(true));
    e2.add_neg(fp[4], NegFact::NotBool(true));
    assert_eq!(
        eval_prim_with_env(&m, &e2, PrimOp::Eq, &[fp[4], fp[0]]),
        Some(ConstVal::Bool(false))
    );
    assert_eq!(
        eval_prim_with_env(&m, &e2, PrimOp::Ne, &[fp[0], fp[4]]),
        Some(ConstVal::Bool(true))
    );

    e2.set_fact(fp[1], KnownFact::Int(9));
    e2.add_neg(fp[3], NegFact::NotInt(9));
    assert_eq!(
        eval_prim_with_env(&m, &e2, PrimOp::Eq, &[fp[3], fp[1]]),
        Some(ConstVal::Bool(false))
    );
    assert_eq!(
        eval_prim_with_env(&m, &e2, PrimOp::Eq, &[fp[1], fp[3]]),
        Some(ConstVal::Bool(false))
    );

    e2.set_fact(fp[2], KnownFact::Atom(sym_a));
    e2.add_neg(fp[3], NegFact::NotAtom(sym_a));
    assert_eq!(
        eval_prim_with_env(&m, &e2, PrimOp::Eq, &[fp[3], fp[2]]),
        Some(ConstVal::Bool(false))
    );
    assert_eq!(
        eval_prim_with_env(&m, &e2, PrimOp::Eq, &[fp[2], fp[3]]),
        Some(ConstVal::Bool(false))
    );
    assert_eq!(
        eval_prim_with_env(&m, &e2, PrimOp::AtomIs(sym_a), &[fp[3]]),
        Some(ConstVal::Bool(false))
    );
    assert_eq!(
        eval_prim_with_env(&m, &e2, PrimOp::AtomIs(sym_b), &[fp[3]]),
        None
    );

    // Equal pairs for Bool, Int, Atom.
    let mut e3 = ScopedEnv::default();
    e3.set_fact(fp[0], KnownFact::Bool(true));
    e3.set_fact(fp[4], KnownFact::Bool(false));
    assert_eq!(
        eval_prim_with_env(&m, &e3, PrimOp::Eq, &[fp[0], fp[4]]),
        Some(ConstVal::Bool(false))
    );
    e3.set_fact(fp[1], KnownFact::Int(3));
    e3.set_fact(fp[3], KnownFact::Int(4));
    assert_eq!(
        eval_prim_with_env(&m, &e3, PrimOp::Ne, &[fp[1], fp[3]]),
        Some(ConstVal::Bool(true))
    );
    e3.set_fact(fp[2], KnownFact::Atom(sym_a));
    e3.set_fact(fp[3], KnownFact::Atom(sym_b));
    assert_eq!(
        eval_prim_with_env(&m, &e3, PrimOp::Eq, &[fp[2], fp[3]]),
        Some(ConstVal::Bool(false))
    );
}

#[test]
fn extract_gamma_arm_facts_covers_int_bool_compound_and_step_cap() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let sym_a = it.intern("a");
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = EdgeFact::typed(ZirType::Int);
    let atom_f = EdgeFact::typed(ZirType::Atom(None));
    let dyn_f = EdgeFact::typed(ZirType::Union(vec![ZirType::Bool, ZirType::Int]));

    let mut b = ModuleBuilder::new();
    let (fid, fr, fp) = b
        .begin_function(
            it.intern("preds"),
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(atom_f.clone()),
                ParamSpec::new(dyn_f),
            ],
            true,
            sp,
        )
        .expect("begin");
    b.set_entry(fid);
    let (_, c_true) = b
        .emit_const(fr, ConstVal::Bool(true), bool_f.clone(), sp)
        .expect("c");
    let (_, c_42) = b
        .emit_const(fr, ConstVal::Int(Int::from(42)), int_f, sp)
        .expect("c");
    let (_, c_atom) = b
        .emit_const(fr, ConstVal::Atom(sym_a), atom_f, sp)
        .expect("c");
    let (_, eq_b) = b
        .emit_prim(fr, PrimOp::Eq, &[fp[0], c_true], bool_f.clone(), sp)
        .expect("eq");
    let (_, eq_dyn) = b
        .emit_prim(fr, PrimOp::Eq, &[c_true, fp[3]], bool_f.clone(), sp)
        .expect("eq");
    let (_, ne_i) = b
        .emit_prim(fr, PrimOp::Ne, &[fp[1], c_42], bool_f.clone(), sp)
        .expect("ne");
    let (_, eq_a) = b
        .emit_prim(fr, PrimOp::Eq, &[fp[2], c_atom], bool_f.clone(), sp)
        .expect("eq");
    let (_, is_a) = b
        .emit_prim(fr, PrimOp::AtomIs(sym_a), &[fp[2]], bool_f.clone(), sp)
        .expect("is");
    let (_, and1) = b
        .emit_prim(fr, PrimOp::And, &[eq_b, ne_i], bool_f.clone(), sp)
        .expect("and");
    let (_, or1) = b
        .emit_prim(fr, PrimOp::Or, &[eq_a, is_a], bool_f.clone(), sp)
        .expect("or");
    let (_, not1) = b
        .emit_prim(fr, PrimOp::Not, &[or1], bool_f.clone(), sp)
        .expect("not");
    let (_, deep0) = b
        .emit_prim(fr, PrimOp::And, &[and1, not1], bool_f.clone(), sp)
        .expect("and");
    // Build a chain > MAX_PRED_EXTRACT_STEPS (32) to hit the step cap.
    let mut cur = deep0;
    for _ in 0..35 {
        let (_, nxt) = b
            .emit_prim(fr, PrimOp::Not, &[cur], bool_f.clone(), sp)
            .expect("not");
        cur = nxt;
    }
    b.set_region_results(fr, &[cur]).expect("res");
    let m = b.finish();

    let mut env = ScopedEnv::default();
    env.set_fact(c_true, KnownFact::Bool(true));
    env.set_fact(c_42, KnownFact::Int(42));
    env.set_fact(c_atom, KnownFact::Atom(sym_a));

    let int_arms = extract_gamma_arm_facts(&m, &env, fp[1], 3);
    assert_eq!(int_arms.len(), 3);
    assert_eq!(int_arms[2], vec![ArmFact::Pos(fp[1], KnownFact::Int(2))]);

    let dyn_arms = extract_gamma_arm_facts(&m, &env, eq_dyn, 2);
    assert!(dyn_arms[0].contains(&ArmFact::Neg(fp[3], NegFact::NotBool(true))));
    assert!(dyn_arms[1].contains(&ArmFact::Pos(fp[3], KnownFact::Bool(true))));

    let bool_arms = extract_gamma_arm_facts(&m, &env, eq_b, 2);
    assert!(bool_arms[0].contains(&ArmFact::Pos(fp[0], KnownFact::Bool(false))));

    let or_arms = extract_gamma_arm_facts(&m, &env, or1, 2);
    assert!(or_arms[0].contains(&ArmFact::Neg(fp[2], NegFact::NotAtom(sym_a))));
    assert!(or_arms[0].contains(&ArmFact::Neg(fp[2], NegFact::NotAtomTag(sym_a))));

    let deep_arms = extract_gamma_arm_facts(&m, &env, cur, 2);
    assert_eq!(deep_arms.len(), 2);
    assert!(deep_arms[1].len() <= 40);

    // Cover non-Int `br_count != 2` arm and `KnownFact::AtomTag` disequality fallback.
    assert_eq!(extract_gamma_arm_facts(&m, &env, fp[0], 3).len(), 3);
    env.set_fact(c_atom, KnownFact::AtomTag(sym_a));
    assert_eq!(extract_gamma_arm_facts(&m, &env, eq_a, 2).len(), 2);
}
