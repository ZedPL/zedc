use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, OwnershipMode, ParBoolOp, ParamSpec, PrimOp, RcOp,
    RegionKind, StaticCard, ZirType, plan_module_rc, plan_static_memory,
};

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

#[test]
fn rejects_post_subtree_use_par_region_and_outer_theta_unique() {
    let mut interner = Interner::new();
    let oob = interner.intern("outOfBounds");
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let set_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Bool)),
        ZirType::Atom(Some(oob)),
    ]));

    // 1. Post-ElseHandle Gamma subtree mentioning parent `xs` -> InvalidRestitutionEdge.
    for as_res in [false, true] {
        let mut b = ModuleBuilder::new();
        let (_, fr, fp) = b
            .begin_function(
                interner.intern("f_sub"),
                &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
                true,
                sp(),
            )
            .expect("fn");
        let (_, c0) = b
            .emit_const(fr, ConstVal::Bool(true), bool_f(), sp())
            .expect("c0");
        let (_, xs) = b
            .emit_prim(fr, PrimOp::ArrayMake, &[c0], arr_f(), sp())
            .expect("arr");
        let (eb, eb_p) = b
            .create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f())])
            .expect("eb");
        let (set_nid, sv) = b
            .emit_prim(
                eb,
                PrimOp::ArraySet,
                &[eb_p[0], fp[0], fp[1]],
                set_f.clone(),
                sp(),
            )
            .expect("set");
        b.set_region_results(eb, &[sv]).expect("eb_res");
        let (hr, hr_p) = b
            .create_region(
                RegionKind::ElseHandler,
                &[ParamSpec::new(oob_f.clone()), ParamSpec::new(arr_f())],
            )
            .expect("hr");
        b.set_region_results(hr, &[hr_p[1]]).expect("hr_res");
        let (eh_sub_nid, eh_out) = b
            .emit_else_handle(fr, eb, &[], Some(hr), &[xs], &[arr_f()], sp())
            .expect("eh");
        let (bg0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("bg0");
        let (bg1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("bg1");
        b.set_region_results(bg0, &[fp[0]]).expect("bg0r");
        b.set_region_results(bg1, &[fp[0]]).expect("bg1r");
        let _ = b
            .emit_gamma(fr, fp[1], &[], &[bg0, bg1], &[int_f()], sp())
            .expect("bg");

        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
        if as_res {
            b.set_region_results(g0, &[xs]).expect("g0r");
            b.set_region_results(g1, &[eh_out[0]]).expect("g1r");
            let (_, gout) = b
                .emit_gamma(fr, fp[1], &[], &[g0, g1], &[arr_f()], sp())
                .expect("gamma");
            b.set_region_results(fr, &[gout[0]]).expect("fr_res");
        } else {
            let (_, l0) = b
                .emit_prim(g0, PrimOp::ArrayLen, &[xs], int_f(), sp())
                .expect("l0");
            let (ig0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ig0");
            let (ig1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ig1");
            let (_, il0) = b
                .emit_prim(ig0, PrimOp::ArrayLen, &[eh_out[0]], int_f(), sp())
                .expect("il0");
            let (_, il1) = b
                .emit_prim(ig1, PrimOp::ArrayLen, &[eh_out[0]], int_f(), sp())
                .expect("il1");
            b.set_region_results(ig0, &[il0]).expect("ig0r");
            b.set_region_results(ig1, &[il1]).expect("ig1r");
            let (_, ig_out) = b
                .emit_gamma(g1, fp[1], &[], &[ig0, ig1], &[int_f()], sp())
                .expect("ig");
            b.set_region_results(g0, &[l0]).expect("g0r");
            b.set_region_results(g1, &[ig_out[0]]).expect("g1r");
            let (_, gout) = b
                .emit_gamma(fr, fp[1], &[], &[g0, g1], &[int_f()], sp())
                .expect("gamma");
            b.set_region_results(fr, &[gout[0]]).expect("fr_res");
        }
        let m = b.finish();
        let mut rc = plan_module_rc(&m).expect("rc");
        if let Some(nops) = rc.node_ops.get_mut(eh_sub_nid) {
            nops.pre.clear();
        }
        if let Some(rp) = rc.regions.get_mut(hr) {
            rp.entry_ops.push(RcOp::Restitute {
                value: hr_p[1],
                source_node: set_nid,
                tag: oob,
            });
        }
        assert!(matches!(
            verify_outcome_disjoint_plan(&m, &rc, None),
            Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge { .. })
        ));
    }

    // 2. ElseHandle inside ParFork + Theta outer-parent + Lambda sibling exercises RegionIndex.
    let mut bp = ModuleBuilder::new();
    let (_, fr, fp) = bp
        .begin_function(
            interner.intern("f_par_theta"),
            &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
            true,
            sp(),
        )
        .expect("fn");
    let (_, c0) = bp
        .emit_const(fr, ConstVal::Bool(true), bool_f(), sp())
        .expect("c0");
    let (_, xs_outer) = bp
        .emit_prim(fr, PrimOp::ArrayMake, &[c0], arr_f(), sp())
        .expect("arr");
    let (_, xs_loop) = bp
        .emit_prim(fr, PrimOp::ArrayMake, &[c0], arr_f(), sp())
        .expect("arr_loop");
    let (lam_r, lam_p) = bp
        .create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])
        .expect("lam");
    bp.set_region_results(lam_r, &[lam_p[0]]).expect("lam_res");
    let _ = bp
        .emit_lambda(fr, lam_r, 1, 1, &[], EdgeFact::unknown(), sp())
        .expect("emit_lam");

    let (pb, _) = bp
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("pb");
    let (_, c1) = bp
        .emit_const(pb, ConstVal::Bool(true), bool_f(), sp())
        .expect("c1");
    let (_, xs_par) = bp
        .emit_prim(pb, PrimOp::ArrayMake, &[c1], arr_f(), sp())
        .expect("arr_p");
    let (eb, eb_p) = bp
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f())])
        .expect("eb");
    let (_, sv) = bp
        .emit_prim(
            eb,
            PrimOp::ArraySet,
            &[eb_p[0], fp[0], fp[1]],
            set_f.clone(),
            sp(),
        )
        .expect("set");
    bp.set_region_results(eb, &[sv]).expect("eb_res");
    let (hr_par, hr_par_p) = bp
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(oob_f.clone()), ParamSpec::new(arr_f())],
        )
        .expect("hr");
    bp.set_region_results(hr_par, &[hr_par_p[1]])
        .expect("hr_res");
    let (_, eh_par) = bp
        .emit_else_handle(pb, eb, &[], Some(hr_par), &[xs_par], &[arr_f()], sp())
        .expect("eh_par");
    let _ = eh_par;
    let (_, b_true) = bp
        .emit_const(pb, ConstVal::Bool(true), bool_f(), sp())
        .expect("bt");
    bp.set_region_results(pb, &[b_true]).expect("pb_res");
    let (pb2, _) = bp
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("pb2");
    let (_, b_true2) = bp
        .emit_const(pb2, ConstVal::Bool(true), bool_f(), sp())
        .expect("bt2");
    bp.set_region_results(pb2, &[b_true2]).expect("pb2_res");
    let _ = bp
        .emit_par_bool(fr, ParBoolOp::And, false, &[], &[pb, pb2], bool_f(), sp())
        .expect("pb_node");

    let (tb, tb_p) = bp
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr_f())])
        .expect("tb");
    let (eb_t, eb_tp) = bp
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f())])
        .expect("eb_t");
    let (set_t_nid, sv_t) = bp
        .emit_prim(
            eb_t,
            PrimOp::ArraySet,
            &[eb_tp[0], fp[0], fp[1]],
            set_f,
            sp(),
        )
        .expect("set_t");
    bp.set_region_results(eb_t, &[sv_t]).expect("eb_t_res");
    let (hr_t, hr_tp) = bp
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(oob_f), ParamSpec::new(arr_f())],
        )
        .expect("hr_t");
    bp.set_region_results(hr_t, &[hr_tp[1]]).expect("hr_t_res");
    let (eh_t_nid, eh_t) = bp
        .emit_else_handle(tb, eb_t, &[], Some(hr_t), &[xs_outer], &[arr_f()], sp())
        .expect("eh_t");
    let (_, done) = bp
        .emit_const(tb, ConstVal::Bool(false), bool_f(), sp())
        .expect("done");
    bp.set_region_results(tb, &[done, eh_t[0]]).expect("tb_res");
    let _ = tb_p;
    let (_, th_out) = bp
        .emit_theta(fr, tb, &[xs_loop], &[arr_f()], sp())
        .expect("theta");
    bp.set_region_results(fr, &[th_out[0]]).expect("fr_res");

    let m_pt = bp.finish();
    let mut rc_pt = plan_module_rc(&m_pt).expect("rc_pt");
    let mut mp_pt = plan_static_memory(&m_pt, &rc_pt).expect("mp_pt");
    if let Some(rp) = rc_pt.regions.get_mut(hr_t)
        && !rp
            .entry_ops
            .iter()
            .any(|op| matches!(op, RcOp::Restitute { .. }))
    {
        rp.entry_ops.push(RcOp::Restitute {
            value: hr_tp[1],
            source_node: set_t_nid,
            tag: oob,
        });
    }
    if let Some(nops) = rc_pt.node_ops.get_mut(eh_t_nid) {
        nops.pre.clear();
    }
    if let Some(nops) = rc_pt.node_ops.get_mut(set_t_nid) {
        nops.pre.clear();
        if let Some(m) = nops.input_modes.first_mut() {
            *m = OwnershipMode::Owned;
        }
    }

    // Forge Unique on hr_par_p[1] inside ParFork -> UnsoundUniqueRestitution.
    if let Some(s) = mp_pt.value_card.get_mut(hr_par_p[1]) {
        *s = StaticCard::Unique;
    }
    assert!(matches!(
        verify_outcome_disjoint_plan(&m_pt, &rc_pt, Some(&mp_pt)),
        Err(OutcomeDisjointVerifyError::UnsoundUniqueRestitution { .. })
    ));

    // Clear ParFork forge and forge Unique on hr_tp[1] + xs_outer inside Theta -> outer-Theta rejection.
    if let Some(s) = mp_pt.value_card.get_mut(hr_par_p[1]) {
        *s = StaticCard::Dynamic;
    }
    if let Some(s) = mp_pt.value_card.get_mut(xs_outer) {
        *s = StaticCard::Unique;
    }
    if let Some(s) = mp_pt.value_card.get_mut(hr_tp[1]) {
        *s = StaticCard::Unique;
    }
    let res = verify_outcome_disjoint_plan(&m_pt, &rc_pt, Some(&mp_pt));
    assert!(
        matches!(
            res,
            Err(OutcomeDisjointVerifyError::UnsoundUniqueRestitution { .. })
        ),
        "expected UnsoundUniqueRestitution, got {res:?}"
    );

    // 3. Valid inner-Theta Unique restitution (is_ancestor == true) + body_result_node None + post-call use.
    let mut b3 = ModuleBuilder::new();
    let (_, fr3, fp3) = b3
        .begin_function(
            interner.intern("f_inner_th"),
            &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
            true,
            sp(),
        )
        .expect("fn3");
    let (tb3, _) = b3
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])
        .expect("tb3");
    let (_, c3) = b3
        .emit_const(tb3, ConstVal::Bool(true), bool_f(), sp())
        .expect("c3");
    let (_, xs3) = b3
        .emit_prim(tb3, PrimOp::ArrayMake, &[c3], arr_f(), sp())
        .expect("xs3");
    let (eb3, eb3_p) = b3
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f())])
        .expect("eb3");
    let (pre3, _) = b3
        .emit_prim(eb3, PrimOp::ArrayLen, &[eb3_p[0]], int_f(), sp())
        .expect("pre3");
    let (set3, sv3) = b3
        .emit_prim(
            eb3,
            PrimOp::ArraySet,
            &[eb3_p[0], fp3[0], fp3[1]],
            EdgeFact::typed(ZirType::Union(vec![
                ZirType::Array(Box::new(ZirType::Bool)),
                ZirType::Atom(Some(oob)),
            ])),
            sp(),
        )
        .expect("set3");
    let (_, _) = b3
        .emit_prim(eb3, PrimOp::ArrayLen, &[eb3_p[0]], int_f(), sp())
        .expect("post3");
    b3.set_region_results(eb3, &[sv3]).expect("eb3r");
    let (hr3, hr3_p) = b3
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob)))),
                ParamSpec::new(arr_f()),
            ],
        )
        .expect("hr3");
    let (_, hc3) = b3
        .emit_const(hr3, ConstVal::Bool(false), bool_f(), sp())
        .expect("hc3");
    b3.set_region_results(hr3, &[hr3_p[1]]).expect("hr3r");
    let (_, eh3) = b3
        .emit_else_handle(tb3, eb3, &[], Some(hr3), &[xs3], &[arr_f()], sp())
        .expect("eh3");
    let (_, d3) = b3
        .emit_const(tb3, ConstVal::Bool(false), bool_f(), sp())
        .expect("d3");
    let (_, l3) = b3
        .emit_prim(tb3, PrimOp::ArrayLen, &[eh3[0]], int_f(), sp())
        .expect("l3");
    b3.set_region_results(tb3, &[d3, l3]).expect("tb3r");
    let (_, th3) = b3
        .emit_theta(fr3, tb3, &[fp3[0]], &[int_f()], sp())
        .expect("th3");
    b3.set_region_results(fr3, &[th3[0]]).expect("fr3r");
    let mut m3 = b3.finish();
    let mut rc3 = plan_module_rc(&m3).expect("rc3");
    if let Some(rp) = rc3.regions.get_mut(hr3) {
        rp.entry_ops.push(RcOp::Restitute {
            value: hr3_p[1],
            source_node: set3,
            tag: oob,
        });
    }
    if let Some(nops) = rc3.node_ops.get_mut(set3) {
        nops.pre.clear();
        if let Some(m) = nops.input_modes.first_mut() {
            *m = OwnershipMode::Owned;
        }
    }
    // Post-call use in body fails check_body_disjoint (L372-375).
    assert!(verify_outcome_disjoint_plan(&m3, &rc3, None).is_err());
    if let Some(nops) = rc3.node_ops.get_mut(pre3) {
        nops.input_modes = vec![OwnershipMode::Owned];
    }
    assert!(verify_outcome_disjoint_plan(&m3, &rc3, None).is_err());
    // Non-NodeOutput body result fails body_result_node (L285), empty fails L280.
    m3.regions.get_mut(eb3).expect("eb3").results = vec![eb3_p[0]];
    assert!(verify_outcome_disjoint_plan(&m3, &rc3, None).is_err());
    m3.regions.get_mut(eb3).expect("eb3").results.clear();
    assert!(verify_outcome_disjoint_plan(&m3, &rc3, None).is_err());
    // Empty parent node_order hits has_dup_or_post_use L330.
    m3.regions.get_mut(eb3).expect("eb3").results = vec![sv3];
    let mut rc3_no_ord = rc3.clone();
    if let Some(rp) = rc3_no_ord.regions.get_mut(tb3) {
        rp.node_order.clear();
    }
    assert!(verify_outcome_disjoint_plan(&m3, &rc3_no_ord, None).is_err());
    for bad_v in [hc3, d3] {
        if let Some(rp) = rc3.regions.get_mut(hr3)
            && let Some(RcOp::Restitute { value, .. }) = rp.entry_ops.last_mut()
        {
            *value = bad_v;
        }
        assert!(verify_outcome_disjoint_plan(&m3, &rc3, None).is_err());
    }
}

#[test]
fn verifies_valid_inner_theta_unique_restitution_crossing_parent_walk() {
    let mut interner = Interner::new();
    let oob = interner.intern("outOfBounds");
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let set_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Bool)),
        ZirType::Atom(Some(oob)),
    ]));
    let mut b = ModuleBuilder::new();
    let (_, fr, fp) = b
        .begin_function(
            interner.intern("f_valid_inner_th"),
            &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
            true,
            sp(),
        )
        .expect("fn");
    let (tb, _) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])
        .expect("tb");
    // Put xs inside a Gamma branch inside ThetaBody so is_ancestor(tb, g0) walks cur = p -> true!
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    let (_, c0) = b
        .emit_const(g0, ConstVal::Bool(true), bool_f(), sp())
        .expect("c0");
    let (_, xs0) = b
        .emit_prim(g0, PrimOp::ArrayMake, &[c0], arr_f(), sp())
        .expect("xs0");
    let (eb, eb_p) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f())])
        .expect("eb");
    let (_, sv) = b
        .emit_prim(eb, PrimOp::ArraySet, &[eb_p[0], fp[0], fp[1]], set_f, sp())
        .expect("set");
    b.set_region_results(eb, &[sv]).expect("ebr");
    let (hr, hr_p) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(oob_f), ParamSpec::new(arr_f())],
        )
        .expect("hr");
    b.set_region_results(hr, &[hr_p[1]]).expect("hrr");
    let (_, eh_out) = b
        .emit_else_handle(g0, eb, &[], Some(hr), &[xs0], &[arr_f()], sp())
        .expect("eh");
    let (_, l0) = b
        .emit_prim(g0, PrimOp::ArrayLen, &[eh_out[0]], int_f(), sp())
        .expect("l0");
    b.set_region_results(g0, &[l0]).expect("g0r");

    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    b.set_region_results(g1, &[fp[0]]).expect("g1r");
    let (_, gout) = b
        .emit_gamma(tb, fp[1], &[], &[g0, g1], &[int_f()], sp())
        .expect("gamma");
    let (_, done) = b
        .emit_const(tb, ConstVal::Bool(false), bool_f(), sp())
        .expect("done");
    b.set_region_results(tb, &[done, gout[0]]).expect("tbr");
    let (_, th_out) = b
        .emit_theta(fr, tb, &[fp[0]], &[int_f()], sp())
        .expect("th");
    b.set_region_results(fr, &[th_out[0]]).expect("frr");

    let m = b.finish();
    let rc = plan_module_rc(&m).expect("rc");
    let mp = plan_static_memory(&m, &rc).expect("mp");
    let rep = verify_outcome_disjoint_plan(&m, &rc, Some(&mp)).expect("valid_inner_theta");
    assert_eq!(rep.edges_verified, 1);
    assert_eq!(rep.unique_restitutions_verified, 1);
}
