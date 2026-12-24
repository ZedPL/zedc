use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, NodeId, OwnershipMode, ParamSpec, PrimOp, RcOp,
    RegionKind, StaticCard, StaticPlacement, ZirType, plan_module_rc, plan_static_memory,
};

use crate::Grade;
use crate::memory_plan_check::{build_memory_plan_cert, verify_memory_plan_cert};
use crate::outcome_disjoint_verify::{OutcomeDisjointVerifyError, verify_outcome_disjoint_plan};

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(1))
}

fn arr_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)))
}

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn build_else_set(
    interner: &mut Interner,
    use_default: bool,
    forwarded: bool,
    shared_param: bool,
) -> (zed_zir::ZirModule, NodeId, zed_zir::RegionId) {
    let oob = interner.intern("outOfBounds");
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let set_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Bool)),
        ZirType::Atom(Some(oob)),
    ]));
    let mut b = ModuleBuilder::new();
    let params = if shared_param {
        vec![
            ParamSpec::new(arr_f()),
            ParamSpec::new(int_f()),
            ParamSpec::new(bool_f()),
        ]
    } else {
        vec![ParamSpec::new(int_f()), ParamSpec::new(bool_f())]
    };
    let (_, fr, fp) = b
        .begin_function(interner.intern("f"), &params, true, sp())
        .expect("fn");
    let (xs, idx, val) = if shared_param {
        (fp[0], fp[1], fp[2])
    } else {
        let (_, c0) = b
            .emit_const(fr, ConstVal::Bool(true), bool_f(), sp())
            .expect("c0");
        let (_, a) = b
            .emit_prim(fr, PrimOp::ArrayMake, &[c0], arr_f(), sp())
            .expect("arr");
        (a, fp[0], fp[1])
    };

    let (eb, eb_p) = if forwarded {
        b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f())])
            .expect("eb")
    } else {
        b.create_region(RegionKind::ElseBody, &[]).expect("eb")
    };
    let xs_b = if forwarded { eb_p[0] } else { xs };
    let (_, sv) = b
        .emit_prim(eb, PrimOp::ArraySet, &[xs_b, idx, val], set_f, sp())
        .expect("set");
    b.set_region_results(eb, &[sv]).expect("eb_res");

    let (hr, hr_p) = if forwarded {
        b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(oob_f), ParamSpec::new(arr_f())],
        )
        .expect("hr")
    } else {
        b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])
            .expect("hr")
    };
    let xs_h = if forwarded { hr_p[1] } else { xs };
    b.set_region_results(hr, &[xs_h]).expect("hr_res");

    let (arms, def_arm) = if use_default {
        (Vec::new(), Some(hr))
    } else {
        (
            vec![ElseArm {
                atom: oob,
                handler: hr,
            }],
            None,
        )
    };
    let eh_in = if forwarded { vec![xs] } else { Vec::new() };
    let (eh_nid, eh_out) = b
        .emit_else_handle(fr, eb, &arms, def_arm, &eh_in, &[arr_f()], sp())
        .expect("eh");
    b.set_region_results(fr, &[eh_out[0]]).expect("fr_res");
    (b.finish(), eh_nid, hr)
}

#[test]
fn verifies_valid_explicit_default_and_memory_plan_cert() {
    for (use_default, forwarded) in [(false, false), (false, true), (true, false), (true, true)] {
        let mut interner = Interner::new();
        let (module, _, _) = build_else_set(&mut interner, use_default, forwarded, false);
        let rc = plan_module_rc(&module).expect("plan_module_rc");
        let plan = plan_static_memory(&module, &rc).expect("plan_static_memory");
        let rep = verify_outcome_disjoint_plan(&module, &rc, Some(&plan)).expect("verify");
        assert_eq!(rep.grade, Grade::Proved);
        assert_eq!(rep.edges_verified, 1);
        assert_eq!(rep.default_arms_verified, usize::from(use_default));
        assert_eq!(rep.explicit_arms_verified, usize::from(!use_default));
        assert_eq!(rep.unique_restitutions_verified, 1);

        let cert = build_memory_plan_cert(&module, &interner, &plan).expect("cert");
        let audit = verify_memory_plan_cert(&module, &interner, &rc, &plan, &cert).expect("audit");
        assert_eq!(audit.outcome_disjoint_verified, 1);
        if !use_default && !forwarded {
            let mut bad_p = plan.clone();
            if let Some((_, slot)) = bad_p
                .value_placement
                .iter_mut()
                .find(|(_, p)| matches!(p, StaticPlacement::Heap))
            {
                *slot = StaticPlacement::Register;
            }
            let bad_c = build_memory_plan_cert(&module, &interner, &bad_p).expect("bad_c");
            assert!(verify_memory_plan_cert(&module, &interner, &rc, &bad_p, &bad_c).is_err());
            let mut bad_p2 = plan.clone();
            if let Some((_, slot)) = bad_p2
                .value_placement
                .iter_mut()
                .find(|(_, p)| matches!(p, StaticPlacement::Register))
            {
                *slot = StaticPlacement::Heap;
            }
            let bad_c2 = build_memory_plan_cert(&module, &interner, &bad_p2).expect("bad_c2");
            assert!(verify_memory_plan_cert(&module, &interner, &rc, &bad_p2, &bad_c2).is_err());
            let mut bad_rc = rc.clone();
            let f_body = module.funcs.iter_enumerated().next().expect("f").1.body;
            let any_v = module.values.iter_enumerated().next().expect("v").0;
            if let Some(rp) = bad_rc.regions.get_mut(f_body) {
                rp.entry_ops.push(RcOp::Dup(any_v));
            }
            assert!(verify_memory_plan_cert(&module, &interner, &bad_rc, &plan, &cert).is_err());
            let mut bad_m = module.clone();
            if let Some(reg) = bad_m.regions.get_mut(f_body) {
                reg.results.push(zed_zir::ValueId(9999));
            }
            assert!(verify_memory_plan_cert(&bad_m, &interner, &rc, &plan, &cert).is_err());
            // Exercise walk.rs missing-region / missing-node guards on corrupted module.
            let mut corrupt = module.clone();
            if let Some(reg) = corrupt.regions.get_mut(f_body) {
                reg.nodes.push(NodeId(9999));
            }
            let _ = verify_outcome_disjoint_plan(&corrupt, &rc, None);
            assert!(!crate::outcome_disjoint_verify::walk::node_subtree_uses(
                &corrupt,
                NodeId(9999),
                any_v,
            ));
        }
    }
}

#[test]
fn rejects_forged_restitute_and_forged_unique_on_shared_param() {
    let mut interner = Interner::new();
    let (module, eh_nid, hr) = build_else_set(&mut interner, false, true, true);
    let rc = plan_module_rc(&module).expect("plan_module_rc");
    let mut plan = plan_static_memory(&module, &rc).expect("plan");

    let rep = verify_outcome_disjoint_plan(&module, &rc, Some(&plan)).expect("valid_dyn");
    assert_eq!(rep.edges_verified, 1);
    assert_eq!(rep.unique_restitutions_verified, 0);

    let h_val = module.regions.get(hr).expect("hr").params[1];
    if let Some(slot) = plan.value_card.get_mut(h_val) {
        *slot = StaticCard::Unique;
    }
    let err = verify_outcome_disjoint_plan(&module, &rc, Some(&plan)).expect_err("forged_unique");
    assert!(matches!(
        err,
        OutcomeDisjointVerifyError::UnsoundUniqueRestitution { .. }
    ));

    let mut rc_bad_src = rc.clone();
    if let Some(rp) = rc_bad_src.regions.get_mut(hr)
        && let Some(RcOp::Restitute { source_node, .. }) = rp.entry_ops.first_mut()
    {
        *source_node = eh_nid;
    }
    assert!(matches!(
        verify_outcome_disjoint_plan(&module, &rc_bad_src, None),
        Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge { .. })
    ));

    let mut rc_bad_tag = rc.clone();
    let other = interner.intern("otherErr");
    if let Some(rp) = rc_bad_tag.regions.get_mut(hr)
        && let Some(RcOp::Restitute { tag, .. }) = rp.entry_ops.first_mut()
    {
        *tag = other;
    }
    assert!(matches!(
        verify_outcome_disjoint_plan(&module, &rc_bad_tag, None),
        Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge { .. })
    ));

    let mut rc_duped = rc.clone();
    let parent_xs = module.node_inputs(eh_nid).expect("ins")[0];
    if let Some(nops) = rc_duped.node_ops.get_mut(eh_nid) {
        nops.pre.push(RcOp::Dup(parent_xs));
    }
    assert!(matches!(
        verify_outcome_disjoint_plan(&module, &rc_duped, None),
        Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge { .. })
    ));

    // Also test bad default-arm tag, idx-0 param, dup on call_nid, and borrowed call slot.
    let (m_def, _, hr_def) = build_else_set(&mut interner, true, true, false);
    let rc_def = plan_module_rc(&m_def).expect("rc_def");
    let call_nid = rc_def
        .region(hr_def)
        .and_then(|rp| rp.entry_ops.first())
        .and_then(|op| match op {
            RcOp::Restitute { source_node, .. } => Some(*source_node),
            _ => None,
        })
        .expect("expected restitute");
    let v_body = m_def.node_inputs(call_nid).expect("cins")[0];

    let mut rc_def_tag = rc_def.clone();
    if let Some(rp) = rc_def_tag.regions.get_mut(hr_def)
        && let Some(RcOp::Restitute { tag, .. }) = rp.entry_ops.first_mut()
    {
        *tag = other;
    }
    assert!(matches!(
        verify_outcome_disjoint_plan(&m_def, &rc_def_tag, None),
        Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge { .. })
    ));

    let mut rc_idx0 = rc_def.clone();
    let p0 = m_def.regions.get(hr_def).expect("hr_def").params[0];
    if let Some(rp) = rc_idx0.regions.get_mut(hr_def)
        && let Some(RcOp::Restitute { value, .. }) = rp.entry_ops.first_mut()
    {
        *value = p0;
    }
    assert!(matches!(
        verify_outcome_disjoint_plan(&m_def, &rc_idx0, None),
        Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge { .. })
    ));

    let mut rc_dup_call = rc_def.clone();
    if let Some(nops) = rc_dup_call.node_ops.get_mut(call_nid) {
        nops.pre.push(RcOp::Dup(v_body));
    }
    assert!(matches!(
        verify_outcome_disjoint_plan(&m_def, &rc_dup_call, None),
        Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge { .. })
    ));

    let mut rc_borrow = rc_def;
    if let Some(nops) = rc_borrow.node_ops.get_mut(call_nid) {
        nops.input_modes[0] = OwnershipMode::Borrowed;
    }
    assert!(matches!(
        verify_outcome_disjoint_plan(&m_def, &rc_borrow, None),
        Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge { .. })
    ));
}

#[path = "outcome_disjoint_verify_extra_tests.rs"]
mod extra;
