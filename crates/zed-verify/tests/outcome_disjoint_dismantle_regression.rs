//! Regression test ensuring `verify_outcome_disjoint_plan` accepts valid §2.4.2
//! `DismantleTake` + §2.4.1 `ElseHandle` `Restitute` edges (e.g.,
//! `state with { xs = state.xs.set(i, v) else #outOfBounds -> state.xs }`,
//! reproducing `libzed::sys_eventloop_audit_test`) while failing closed when
//! the dismantled field or failure tag is tampered.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_verify::{OutcomeDisjointVerifyError, verify_outcome_disjoint_plan};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RcOp, RegionKind, ZirType,
    plan_module_rc, plan_static_memory,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;

#[test]
fn verify_outcome_disjoint_accepts_else_dismantle_take_shell_restitute_and_rejects_tamper() -> Res {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let oob = it.intern("outOfBounds");
    let bad_atom = it.intern("otherErr");
    let f_xs = it.intern("xs");
    let f_n = it.intern("n");
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let rec_ty = ZirType::Record(vec![(f_xs, arr_ty.clone()), (f_n, ZirType::Int)]);
    let set_ty = ZirType::Union(vec![arr_ty.clone(), ZirType::Atom(Some(oob))]);

    let int_f = EdgeFact::typed(ZirType::Int);
    let arr_f = EdgeFact::typed(arr_ty);
    let rec_f = EdgeFact::typed(rec_ty);
    let set_f = EdgeFact::typed(set_ty);
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));

    let mut b = ModuleBuilder::new();
    let fname = it.intern("update_rec_xs");
    let (fid, fr, fp) = b.begin_function(
        fname,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);

    // Construct owned unique record `st = { xs: [i], n: v }`.
    let (_, a0) = b.emit_prim(fr, PrimOp::ArrayMake, &[fp[0]], arr_f.clone(), sp)?;
    let (_, k_xs) = b.emit_const(
        fr,
        ConstVal::Atom(f_xs),
        EdgeFact::typed(ZirType::Atom(Some(f_xs))),
        sp,
    )?;
    let (_, k_n) = b.emit_const(
        fr,
        ConstVal::Atom(f_n),
        EdgeFact::typed(ZirType::Atom(Some(f_n))),
        sp,
    )?;
    let (_, st) = b.emit_prim(
        fr,
        PrimOp::RecordMake,
        &[k_xs, a0, k_n, fp[1]],
        rec_f.clone(),
        sp,
    )?;

    // ElseHandle body: `st.xs.set(fp[0], fp[1])` (dismantles `st.xs` via `DismantleTake`!).
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, take_xs) = b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
    let (_, set_v) = b.emit_prim(eb, PrimOp::ArraySet, &[take_xs, fp[0], fp[1]], set_f, sp)?;
    b.set_region_results(eb, &[set_v])?;

    // ElseHandle arm `#outOfBounds`: refills `st.xs` and returns it.
    let (hr, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    let (_, h_xs) = b.emit_prim(hr, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
    b.set_region_results(hr, &[h_xs])?;

    let (_, eh_out) = b.emit_else_handle(
        fr,
        eb,
        &[ElseArm {
            atom: oob,
            handler: hr,
        }],
        None,
        &[],
        &[arr_f],
        sp,
    )?;
    // Parent RecordWith refills `st` with the resulting `xs`.
    let (_, st2) = b.emit_prim(fr, PrimOp::RecordWith(f_xs), &[st, eh_out[0]], rec_f, sp)?;
    b.set_region_results(fr, &[st2])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    // Confirm the Perceus planner actually emitted `DismantleTake` + `Restitute` on `take_xs`.
    let has_dismantle_take = m
        .regions
        .get(eb)
        .into_iter()
        .flat_map(|r| r.nodes.iter())
        .any(|&nid| {
            rc.node(nid).is_some_and(|n| {
                n.pre
                    .iter()
                    .any(|op| matches!(op, RcOp::DismantleTake { dst, .. } if *dst == take_xs))
            })
        });
    assert!(
        has_dismantle_take,
        "expected Perceus planner to emit DismantleTake in ElseBody"
    );
    let has_restitute = rc.region(hr).is_some_and(|rp| {
        rp.entry_ops
            .iter()
            .any(|op| matches!(op, RcOp::Restitute { value, .. } if *value == take_xs))
    });
    assert!(
        has_restitute,
        "expected Perceus planner to emit Restitute on dismantled field"
    );

    let mp = plan_static_memory(&m, &rc)?;
    let rep = verify_outcome_disjoint_plan(&m, &rc, Some(&mp))?;
    // 2 verified edges: dismantled shell field `take_xs` + owned outer `Int` value `fp[1]`.
    assert_eq!(rep.edges_verified, 2);

    // Negative control 1: strip `DismantleTake` -> verifier MUST reject with `missing owned parent`.
    let mut forged_rc = rc.clone();
    if let Some(breg) = m.regions.get(eb) {
        for &nid in &breg.nodes {
            if let Some(n) = forged_rc.node_ops.get_mut(nid) {
                n.pre.clear();
            }
        }
    }
    let err1 = verify_outcome_disjoint_plan(&m, &forged_rc, Some(&mp))
        .expect_err("forged Restitute without DismantleTake must fail closed");
    assert!(
        matches!(
            err1,
            OutcomeDisjointVerifyError::InvalidRestitutionEdge { .. }
        ),
        "unexpected error: {err1:?}"
    );

    // Negative control 1b: if `agg` is also in `moved_outer` (contradicting outer shell dismantle),
    // `find_dismantled_shell_agg` must skip it and reject fail-closed.
    let mut moved_agg_rc = rc.clone();
    let eh_nid = m
        .nodes
        .iter_enumerated()
        .find_map(|(nid, n)| matches!(n.kind, zed_zir::NodeKind::ElseHandle { .. }).then_some(nid))
        .ok_or("missing ElseHandle")?;
    moved_agg_rc.moved_outer.entry(eh_nid).or_default().push(st);
    assert!(
        verify_outcome_disjoint_plan(&m, &moved_agg_rc, Some(&mp)).is_err(),
        "DismantleTake on moved_outer agg must fail closed"
    );

    // Negative control 1c: inject `Dup(take_xs)` before `call_nid` -> `check_body_disjoint` rejects.
    let call_nid = m
        .regions
        .get(eb)
        .and_then(|r| {
            r.nodes.iter().copied().find(|&nid| {
                matches!(
                    m.nodes.get(nid).map(|n| n.kind),
                    Some(zed_zir::NodeKind::Prim(PrimOp::ArraySet))
                )
            })
        })
        .ok_or("missing ArraySet in ElseBody")?;
    let mut dup_body_rc = rc.clone();
    dup_body_rc
        .node_ops
        .get_mut(call_nid)
        .ok_or("missing node_ops for ArraySet")?
        .pre
        .push(RcOp::Dup(take_xs));
    assert!(
        verify_outcome_disjoint_plan(&m, &dup_body_rc, Some(&mp)).is_err(),
        "Dup on dismantled body target must fail closed"
    );

    // Negative control 1d: mark `call_nid` input slot Borrowed -> `check_body_disjoint` rejects.
    let mut borrow_body_rc = rc.clone();
    if let Some(nops) = borrow_body_rc.node_ops.get_mut(call_nid) {
        nops.input_modes.fill(zed_zir::OwnershipMode::Borrowed);
    }
    assert!(
        verify_outcome_disjoint_plan(&m, &borrow_body_rc, Some(&mp)).is_err(),
        "Borrowed slot on dismantled body target must fail closed"
    );

    // Negative control 2: tamper failure tag on Restitute -> verifier MUST reject fail-closed.
    let mut bad_tag_rc = rc;
    if let Some(rp) = bad_tag_rc.regions.get_mut(hr) {
        for op in &mut rp.entry_ops {
            if let RcOp::Restitute { tag, .. } = op {
                *tag = bad_atom;
            }
        }
    }
    let err2 = verify_outcome_disjoint_plan(&m, &bad_tag_rc, Some(&mp))
        .expect_err("mismatched tag on dismantled Restitute must fail closed");
    assert!(
        matches!(
            err2,
            OutcomeDisjointVerifyError::InvalidRestitutionEdge { .. }
        ),
        "unexpected error: {err2:?}"
    );

    // Negative controls 3a/3b: body with 0 results or non-NodeOutput result -> `body_result_node` None.
    let mut m_empty_res = m.clone();
    if let Some(r) = m_empty_res.regions.get_mut(eb) {
        r.results.clear();
    }
    assert!(
        verify_outcome_disjoint_plan(&m_empty_res, &bad_tag_rc, Some(&mp)).is_err(),
        "ElseBody with empty results must fail closed"
    );
    let mut m_param_res = m.clone();
    if let Some(r) = m_param_res.regions.get_mut(eb) {
        r.results = vec![fp[0]];
    }
    assert!(
        verify_outcome_disjoint_plan(&m_param_res, &bad_tag_rc, Some(&mp)).is_err(),
        "ElseBody returning outer RegionParam must fail closed"
    );

    // Negative control 4: ElseBody with a post-`ArraySet` node using `take_xs` and a pre-`ArraySet`
    // node owning `take_xs` -> covers `check_body_disjoint` pre/post-use rejection lines.
    let mut b2 = ModuleBuilder::new();
    let arr_t2 = ZirType::Array(Box::new(ZirType::Int));
    let set_t2 = ZirType::Union(vec![arr_t2.clone(), ZirType::Atom(Some(oob))]);
    let af2 = EdgeFact::typed(arr_t2);
    let if2 = EdgeFact::typed(ZirType::Int);
    let sf2 = EdgeFact::typed(set_t2);
    let of2 = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let (f2, fr2, fp2) = b2.begin_function(
        it.intern("body_post_use"),
        &[ParamSpec::new(if2.clone()), ParamSpec::new(if2.clone())],
        true,
        sp,
    )?;
    b2.set_entry(f2);
    let (_, a_in) = b2.emit_prim(fr2, PrimOp::ArrayMake, &[fp2[0]], af2.clone(), sp)?;
    let (eb2, ebp2) = b2.create_region(RegionKind::ElseBody, &[ParamSpec::new(af2.clone())])?;
    let (_, _pre_len) = b2.emit_prim(eb2, PrimOp::ArrayLen, &[ebp2[0]], if2.clone(), sp)?;
    let (set_n2, set_v2) =
        b2.emit_prim(eb2, PrimOp::ArraySet, &[ebp2[0], fp2[0], fp2[1]], sf2, sp)?;
    let (_, _post_len) = b2.emit_prim(eb2, PrimOp::ArrayLen, &[ebp2[0]], if2, sp)?;
    b2.set_region_results(eb2, &[set_v2])?;
    let (hr2, hrp2) = b2.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(of2), ParamSpec::new(af2.clone())],
    )?;
    b2.set_region_results(hr2, &[hrp2[1]])?;
    let (_, eh_o2) = b2.emit_else_handle(
        fr2,
        eb2,
        &[ElseArm {
            atom: oob,
            handler: hr2,
        }],
        None,
        &[a_in],
        &[af2],
        sp,
    )?;
    b2.set_region_results(fr2, &[eh_o2[0]])?;
    let m2 = b2.finish();
    let mut rc2 = plan_module_rc(&m2)?;
    let eh2_nid = m2
        .nodes
        .iter_enumerated()
        .find_map(|(nid, n)| matches!(n.kind, zed_zir::NodeKind::ElseHandle { .. }).then_some(nid))
        .ok_or("missing ElseHandle in m2")?;
    if let Some(nops) = rc2.node_ops.get_mut(eh2_nid) {
        nops.pre.clear();
    }
    if let Some(nops) = rc2.node_ops.get_mut(set_n2) {
        nops.pre.clear();
        nops.input_modes[0] = zed_zir::OwnershipMode::Owned;
    }
    if let Some(rplan) = rc2.regions.get_mut(hr2) {
        rplan.entry_ops.clear();
        rplan.entry_ops.push(RcOp::Restitute {
            value: hrp2[1],
            source_node: set_n2,
            tag: oob,
        });
    }
    let res4 = verify_outcome_disjoint_plan(&m2, &rc2, None);
    assert!(
        matches!(
            res4,
            Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge {
                reason: "body mutator not uniquely consuming",
                ..
            })
        ),
        "Restitute with post-ArraySet read of v_body in ElseBody must fail closed, got {res4:?}"
    );

    // Negative controls 5 & 6: `is_duped(rc, call_nid, v_body)` and non-owned slot (`!slot_owned`)
    // inside `check_body_disjoint` -> must fail closed.
    let mut rc_dup = rc2.clone();
    if let Some(nops) = rc_dup.node_ops.get_mut(set_n2) {
        nops.pre.push(RcOp::Dup(ebp2[0]));
    }
    let res5 = verify_outcome_disjoint_plan(&m2, &rc_dup, None);
    assert!(
        matches!(
            res5,
            Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge {
                reason: "body mutator not uniquely consuming",
                ..
            })
        ),
        "Restitute when v_body is duped before call_nid must fail closed, got {res5:?}"
    );
    let mut rc_bor = rc2.clone();
    if let Some(nops) = rc_bor.node_ops.get_mut(set_n2) {
        nops.input_modes[0] = zed_zir::OwnershipMode::Borrowed;
    }
    let res6 = verify_outcome_disjoint_plan(&m2, &rc_bor, None);
    assert!(
        matches!(
            res6,
            Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge {
                reason: "body mutator not uniquely consuming",
                ..
            })
        ),
        "Restitute when v_body input slot is Borrowed must fail closed, got {res6:?}"
    );

    // Negative control 7: `Restitute` targeting handler param index 0 (failure atom) ->
    // `resolve_parent` rejects (`index.checked_sub(1)` == None).
    let mut rc_atom_p = rc2.clone();
    if let Some(rplan) = rc_atom_p.regions.get_mut(hr2) {
        for op in &mut rplan.entry_ops {
            if let RcOp::Restitute { value, .. } = op {
                *value = hrp2[0];
            }
        }
    }
    let res7 = verify_outcome_disjoint_plan(&m2, &rc_atom_p, None);
    assert!(
        matches!(
            res7,
            Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge {
                reason: "missing owned parent",
                ..
            })
        ),
        "Restitute targeting failure-atom param 0 must fail closed, got {res7:?}"
    );

    // Negative control 8: `a_in` ALSO returned in enclosing region results (`has_dup_or_post_use`
    // rejects post-ElseHandle escape of parent value).
    let mut m2_esc = m2.clone();
    if let Some(freg) = m2_esc.regions.get_mut(fr2) {
        freg.results.push(a_in);
    }
    let res8 = verify_outcome_disjoint_plan(&m2_esc, &rc2, None);
    assert!(
        matches!(
            res8,
            Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge {
                reason: "parent duplicated or live after ElseHandle",
                ..
            })
        ),
        "Restitute when parent value escapes via region results must fail closed, got {res8:?}"
    );

    // Negative control 9: duplicate `v_body` in two input slots of `call_nid` -> `check_body_disjoint`
    // rejects (`slot.is_some()`).
    let mut m2_dup_slot = m2.clone();
    if let Some(n) = m2_dup_slot.nodes.get(set_n2) {
        let s = n.inputs.start as usize;
        if s + 1 < m2_dup_slot.value_pool.len() {
            m2_dup_slot.value_pool[s + 1] = ebp2[0];
        }
    }
    let res9 = verify_outcome_disjoint_plan(&m2_dup_slot, &rc2, None);
    assert!(
        matches!(
            res9,
            Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge {
                reason: "body mutator not uniquely consuming",
                ..
            })
        ),
        "Restitute when v_body appears in multiple call input slots must fail closed, got {res9:?}"
    );

    // Negative control 10: missing `eh_nid` in parent `node_order` -> `has_dup_or_post_use` fails closed.
    let mut rc2_no_ord = rc2.clone();
    if let Some(rp) = rc2_no_ord.regions.get_mut(fr2) {
        rp.node_order.clear();
    }
    let res10 = verify_outcome_disjoint_plan(&m2, &rc2_no_ord, None);
    assert!(
        matches!(
            res10,
            Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge {
                reason: "parent duplicated or live after ElseHandle",
                ..
            })
        ),
        "Restitute with missing parent node_order entry must fail closed, got {res10:?}"
    );

    // Negative control 11: body `params` cleared -> `slot OOB` error path.
    let mut m2_oob = m2.clone();
    if let Some(r) = m2_oob.regions.get_mut(eb2) {
        r.params.clear();
    }
    let res11 = verify_outcome_disjoint_plan(&m2_oob, &rc2, None);
    assert!(
        matches!(
            res11,
            Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge {
                reason: "slot OOB",
                ..
            })
        ),
        "Restitute when ElseBody params are missing must fail closed with slot OOB, got {res11:?}"
    );

    // Edge case 12: handler region absent from `ModuleRcPlan::regions` -> skipped cleanly (`0` edges).
    let mut rc2_empty = rc2;
    rc2_empty.regions.clear();
    let empty_rep = verify_outcome_disjoint_plan(&m2, &rc2_empty, None)?;
    assert_eq!(empty_rep.edges_verified, 0);
    Ok(())
}
