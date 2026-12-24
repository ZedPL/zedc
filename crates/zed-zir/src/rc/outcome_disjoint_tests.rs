use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};

use crate::OwnershipMode;
use crate::builder::{ModuleBuilder, ParamSpec};
use crate::ir::{ConstVal, ElseArm, PrimOp, RegionKind};
use crate::memory_plan::{StaticCard, plan_static_memory};
use crate::rc::outcome_disjoint::{
    OutcomeDisjointSummary, analyze_outcome_disjoint, can_restitute_default_arm,
};
use crate::rc_insert::plan_module_rc;
use crate::rc_reuse::RcOp;
use crate::{EdgeFact, ZirType};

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

fn build_array_set_else(
    interner: &mut Interner,
    use_default: bool,
    forwarded: bool,
    post_use_parent: bool,
) -> (crate::ir::ZirModule, crate::ir::NodeId, crate::ir::RegionId) {
    let oob = interner.intern("outOfBounds");
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let set_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Bool)),
        ZirType::Atom(Some(oob)),
    ]));
    let mut b = ModuleBuilder::new();
    let (_, fr, fp) = b
        .begin_function(
            interner.intern("f"),
            &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
            true,
            sp(),
        )
        .expect("begin_function");
    let (_, c0) = b
        .emit_const(fr, ConstVal::Bool(true), bool_f(), sp())
        .expect("const");
    let (_, xs) = b
        .emit_prim(fr, PrimOp::ArrayMake, &[c0], arr_f(), sp())
        .expect("arr");
    let (eb, eb_p) = if forwarded {
        b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f())])
            .expect("eb")
    } else {
        b.create_region(RegionKind::ElseBody, &[]).expect("eb")
    };
    let xs_body = if forwarded { eb_p[0] } else { xs };
    let (_, set_v) = b
        .emit_prim(eb, PrimOp::ArraySet, &[xs_body, fp[0], fp[1]], set_f, sp())
        .expect("set");
    b.set_region_results(eb, &[set_v]).expect("eb_res");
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
    if post_use_parent {
        b.set_region_results(fr, &[eh_out[0], xs]).expect("fr_res");
    } else {
        b.set_region_results(fr, &[eh_out[0]]).expect("fr_res");
    }
    (b.finish(), eh_nid, hr)
}

#[test]
fn summary_algebra_and_default_gate_match_lean_spec() {
    let mut interner = Interner::new();
    let a1 = interner.intern("outOfBounds");
    let a2 = interner.intern("invalidKey");
    let a3 = interner.intern("consumed");
    let empty = OutcomeDisjointSummary::empty();
    assert!(empty.possible_atoms.is_empty());
    assert!(!empty.may_return_unknown);
    assert!(empty.can_restitute_default(&[], &[]));
    let s1 = OutcomeDisjointSummary::from_parts(vec![a2, a1, a1], false);
    let s2 = OutcomeDisjointSummary::from_parts(vec![a3], false);
    let joined = s1.join(&s2);
    assert_eq!(joined.possible_atoms.len(), 3);
    assert!(!joined.may_return_unknown);
    assert!(joined.can_restitute_default(&[a3], &[a1, a2]));
    assert!(!joined.can_restitute_default(&[], &[a1, a2]));
    let unk = OutcomeDisjointSummary::from_parts(vec![a1], true);
    let folded = OutcomeDisjointSummary::fold(&[s1, unk]);
    assert!(folded.may_return_unknown);
    assert!(!folded.can_restitute_default(&[a1, a2], &[a1, a2]));
    assert!(!can_restitute_default_arm(&[a1], true, &[a1], &[a1]));
}

#[test]
fn explicit_and_default_arms_certify_disjoint_and_preserve_unique() {
    for (use_default, forwarded) in [(false, false), (false, true), (true, false), (true, true)] {
        let mut interner = Interner::new();
        let (module, eh_nid, hr) =
            build_array_set_else(&mut interner, use_default, forwarded, false);
        let rc = plan_module_rc(&module).expect("plan_module_rc");
        let od = analyze_outcome_disjoint(&module, &rc);
        assert_eq!(od.stats.sites_certified, 1);
        assert_eq!(od.stats.default_arms_certified, usize::from(use_default));
        assert_eq!(od.stats.explicit_arms_certified, usize::from(!use_default));
        let sites: Vec<_> = od.sites_for_else(eh_nid).collect();
        assert_eq!(sites.len(), 1);
        let h_val = sites[0].restituted_arms[0].1;
        assert!(od.is_handler_value_disjoint(hr, h_val));
        assert_eq!(od.site_for_handler_value(hr, h_val), Some(sites[0]));
        let mp = plan_static_memory(&module, &rc).expect("plan_static_memory");
        assert_eq!(mp.card(h_val), StaticCard::Unique);
        let eh_res = module.node_outputs(eh_nid).expect("outs")[0];
        assert_eq!(mp.card(eh_res), StaticCard::Unique);
    }
}

#[test]
fn fail_closed_on_post_use_and_forged_restitute_mutations() {
    let mut interner = Interner::new();
    let (module, eh_nid, hr) = build_array_set_else(&mut interner, false, true, true);
    let rc = plan_module_rc(&module).expect("plan_module_rc");
    let od = analyze_outcome_disjoint(&module, &rc);
    assert_eq!(od.stats.sites_certified, 0);
    assert_eq!(od.sites_for_else(eh_nid).count(), 0);
    assert!(!od.is_handler_value_disjoint(hr, module.regions.get(hr).expect("hr").params[1]));
    let (m2, eh2, hr2) = build_array_set_else(&mut interner, false, true, false);
    let mut rc2 = plan_module_rc(&m2).expect("plan_module_rc2");
    let bad_tag = interner.intern("wrongAtom");
    if let Some(rp) = rc2.regions.get_mut(hr2)
        && let Some(RcOp::Restitute { tag, .. }) = rp.entry_ops.first_mut()
    {
        *tag = bad_tag;
    }
    let od_bad_tag = analyze_outcome_disjoint(&m2, &rc2);
    assert_eq!(od_bad_tag.stats.sites_certified, 0);
    assert!(od_bad_tag.stats.fail_closed_rejects >= 1);
    let mut rc3 = plan_module_rc(&m2).expect("plan_module_rc3");
    let parent_xs = m2.node_inputs(eh2).expect("ins")[0];
    if let Some(nops) = rc3.node_ops.get_mut(eh2) {
        nops.pre.push(RcOp::Dup(parent_xs));
    }
    let od_duped = analyze_outcome_disjoint(&m2, &rc3);
    assert_eq!(od_duped.stats.sites_certified, 0);
    assert!(od_duped.stats.fail_closed_rejects >= 1);
}

#[test]
fn subtree_mentions_and_body_slot_rejections_fail_closed() {
    let mut interner = Interner::new();
    let oob = interner.intern("outOfBounds");
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let set_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Bool)),
        ZirType::Atom(Some(oob)),
    ]));
    // Post-ElseHandle Gamma whose branch uses parent `xs` directly and as result.
    for as_result in [false, true] {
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
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
        if as_result {
            b.set_region_results(g0, &[xs]).expect("g0r");
            b.set_region_results(g1, &[eh_out[0]]).expect("g1r");
            let (_, g_out) = b
                .emit_gamma(fr, fp[1], &[], &[g0, g1], &[arr_f()], sp())
                .expect("gamma");
            b.set_region_results(fr, &[g_out[0]]).expect("fr_res");
        } else {
            let (_, ln0) = b
                .emit_prim(g0, PrimOp::ArrayLen, &[xs], int_f(), sp())
                .expect("len");
            let (_, ln1) = b
                .emit_prim(g1, PrimOp::ArrayLen, &[eh_out[0]], int_f(), sp())
                .expect("len1");
            b.set_region_results(g0, &[ln0]).expect("g0r");
            b.set_region_results(g1, &[ln1]).expect("g1r");
            let (_, g_out) = b
                .emit_gamma(fr, fp[1], &[], &[g0, g1], &[int_f()], sp())
                .expect("gamma");
            b.set_region_results(fr, &[g_out[0]]).expect("fr_res");
        }
        let module = b.finish();
        let mut rc = plan_module_rc(&module).expect("rc");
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
        let od = analyze_outcome_disjoint(&module, &rc);
        assert_eq!(od.stats.sites_certified, 0);
    }
    let (m_base, _, hr) = build_array_set_else(&mut interner, true, true, false);
    let rc_base = plan_module_rc(&m_base).expect("rc_base");
    let call_nid = rc_base
        .region(hr)
        .and_then(|rp| rp.entry_ops.first())
        .copied()
        .and_then(|op| match op {
            RcOp::Restitute { source_node, .. } => Some(source_node),
            _ => None,
        })
        .expect("expected restitute");
    let v_body = m_base.node_inputs(call_nid).expect("cins")[0];
    let mut rc_dup_call = rc_base.clone();
    if let Some(nops) = rc_dup_call.node_ops.get_mut(call_nid) {
        nops.pre.push(RcOp::Dup(v_body));
    }
    assert_eq!(
        analyze_outcome_disjoint(&m_base, &rc_dup_call)
            .stats
            .sites_certified,
        0
    );
    let mut rc_borrow = rc_base.clone();
    if let Some(nops) = rc_borrow.node_ops.get_mut(call_nid) {
        nops.input_modes[0] = OwnershipMode::Borrowed;
    }
    assert_eq!(
        analyze_outcome_disjoint(&m_base, &rc_borrow)
            .stats
            .sites_certified,
        0
    );
    let mut rc_bad_def = rc_base.clone();
    let other_tag = interner.intern("otherErr");
    if let Some(rp) = rc_bad_def.regions.get_mut(hr)
        && let Some(RcOp::Restitute { tag, .. }) = rp.entry_ops.first_mut()
    {
        *tag = other_tag;
    }
    assert_eq!(
        analyze_outcome_disjoint(&m_base, &rc_bad_def)
            .stats
            .sites_certified,
        0
    );
    let mut rc_idx0 = rc_base.clone();
    let tag_param = m_base.regions.get(hr).expect("hr").params[0];
    if let Some(rp) = rc_idx0.regions.get_mut(hr)
        && let Some(RcOp::Restitute { value, .. }) = rp.entry_ops.first_mut()
    {
        *value = tag_param;
    }
    assert_eq!(
        analyze_outcome_disjoint(&m_base, &rc_idx0)
            .stats
            .sites_certified,
        0
    );
    // Body with an extra pre-call owned use of v_body and post-call use of v_body.
    let mut b2 = ModuleBuilder::new();
    let (_, fr2, fp2) = b2
        .begin_function(
            interner.intern("f_body_extra"),
            &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
            true,
            sp(),
        )
        .expect("fn2");
    let (_, c0) = b2
        .emit_const(fr2, ConstVal::Bool(true), bool_f(), sp())
        .expect("c0");
    let (_, xs2) = b2
        .emit_prim(fr2, PrimOp::ArrayMake, &[c0], arr_f(), sp())
        .expect("arr2");
    let (eb2, eb2_p) = b2
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f())])
        .expect("eb2");
    let (pre_len_nid, _) = b2
        .emit_prim(eb2, PrimOp::ArrayLen, &[eb2_p[0]], int_f(), sp())
        .expect("pre_len");
    let (set_nid2, sv2) = b2
        .emit_prim(
            eb2,
            PrimOp::ArraySet,
            &[eb2_p[0], fp2[0], fp2[1]],
            set_f,
            sp(),
        )
        .expect("set2");
    let (_, _) = b2
        .emit_prim(eb2, PrimOp::ArrayLen, &[eb2_p[0]], int_f(), sp())
        .expect("post_len");
    b2.set_region_results(eb2, &[sv2]).expect("eb2_res");
    let (hr2, hr2_p) = b2
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(oob_f), ParamSpec::new(arr_f())],
        )
        .expect("hr2");
    b2.set_region_results(hr2, &[hr2_p[1]]).expect("hr2_res");
    let (_, eh_out2) = b2
        .emit_else_handle(fr2, eb2, &[], Some(hr2), &[xs2], &[arr_f()], sp())
        .expect("eh2");
    b2.set_region_results(fr2, &[eh_out2[0]]).expect("fr2_res");
    let m_extra = b2.finish();
    let mut rc_extra = plan_module_rc(&m_extra).expect("rc_extra");
    if let Some(rp) = rc_extra.regions.get_mut(hr2) {
        rp.entry_ops.push(RcOp::Restitute {
            value: hr2_p[1],
            source_node: set_nid2,
            tag: oob,
        });
    }
    if let Some(nops) = rc_extra.node_ops.get_mut(set_nid2) {
        nops.pre.clear();
        if let Some(m) = nops.input_modes.first_mut() {
            *m = OwnershipMode::Owned;
        }
    }
    if let Some(nops) = rc_extra.node_ops.get_mut(pre_len_nid) {
        nops.input_modes = vec![OwnershipMode::Owned];
    }
    assert_eq!(
        analyze_outcome_disjoint(&m_extra, &rc_extra)
            .stats
            .sites_certified,
        0
    );
    // Also test post-call use without pre-owned use (L449).
    if let Some(nops) = rc_extra.node_ops.get_mut(pre_len_nid) {
        nops.input_modes = vec![OwnershipMode::Borrowed];
    }
    assert_eq!(
        analyze_outcome_disjoint(&m_extra, &rc_extra)
            .stats
            .sites_certified,
        0
    );
}

#[test]
fn deep_nested_theta_triggers_widen_theta_cards() {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (_, fr, _) = b
        .begin_function(interner.intern("f_deep_theta"), &[], true, sp())
        .expect("fn");
    let (_, c0) = b
        .emit_const(fr, ConstVal::Bool(true), bool_f(), sp())
        .expect("c0");
    let (_, mut cur_v) = b
        .emit_prim(fr, PrimOp::ArrayMake, &[c0], arr_f(), sp())
        .expect("arr");
    let mut regions = vec![fr];
    let mut carry_in = vec![cur_v];
    for _ in 0..5 {
        let (tb, tp) = b
            .create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr_f())])
            .expect("tb");
        regions.push(tb);
        carry_in.push(tp[0]);
        cur_v = tp[0];
    }
    for depth in (1..regions.len()).rev() {
        let tb = regions[depth];
        let parent = regions[depth - 1];
        let (_, done) = b
            .emit_const(tb, ConstVal::Bool(false), bool_f(), sp())
            .expect("done");
        b.set_region_results(tb, &[done, cur_v]).expect("tb_res");
        let (_, tout) = b
            .emit_theta(parent, tb, &[carry_in[depth - 1]], &[arr_f()], sp())
            .expect("theta");
        cur_v = tout[0];
    }
    b.set_region_results(fr, &[cur_v]).expect("fr_res");
    let m = b.finish();
    let rc = plan_module_rc(&m).expect("rc");
    let mp = plan_static_memory(&m, &rc).expect("mp");
    assert!(!mp.value_card.is_empty());
}

#[test]
fn empty_node_order_and_non_producer_body_fail_closed() {
    let mut interner = Interner::new();
    let (mut m, _, _) = build_array_set_else(&mut interner, false, true, false);
    let mut rc = plan_module_rc(&m).expect("rc");
    // Empty parent node_order hits parent_has_dup_or_post_use L413.
    let f_body = m.funcs.iter_enumerated().next().expect("f").1.body;
    if let Some(rp) = rc.regions.get_mut(f_body) {
        rp.node_order.clear();
    }
    assert_eq!(analyze_outcome_disjoint(&m, &rc).stats.sites_certified, 0);
    // Body returning a RegionParam hits body_result_producer `_ => None`.
    let mut m_no_slot = m.clone();
    for (_, n) in m_no_slot.nodes.iter_enumerated() {
        if matches!(n.kind, crate::ir::NodeKind::Prim(PrimOp::ArraySet)) {
            let s = n.inputs.start as usize;
            m_no_slot.value_pool[s] = m_no_slot.value_pool[s + 1];
        }
    }
    let rc_ns = plan_module_rc(&m).expect("rc_ns");
    assert_eq!(
        analyze_outcome_disjoint(&m_no_slot, &rc_ns)
            .stats
            .sites_certified,
        0
    );
    let rc2 = plan_module_rc(&m).expect("rc2");
    let eb_ids: Vec<_> = m
        .regions
        .iter_enumerated()
        .filter_map(|(rid, r)| {
            (r.kind == RegionKind::ElseBody && !r.params.is_empty()).then_some(rid)
        })
        .collect();
    for rid in eb_ids {
        if let Some(reg) = m.regions.get_mut(rid) {
            reg.results = vec![reg.params[0]];
        }
    }
    assert_eq!(analyze_outcome_disjoint(&m, &rc2).stats.sites_certified, 0);
}
