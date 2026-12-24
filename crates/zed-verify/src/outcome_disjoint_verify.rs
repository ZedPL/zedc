//! Independent tiny-TCB verifier for generalized `ElseHandle` Outcome-Disjoint
//! Restitution (`docs/TODO.md §6.0`, `verify/lean/ZedVerify/OutcomeDisjointRestitution{,V2}.lean`).
//!
//! Strictly TCB-isolated: depends ONLY on `zed-intern` and `zed-zir`.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_intern::SymId;
use zed_zir::{
    ModuleRcPlan, NodeId, NodeKind, OutcomeDisjointSummary, OwnershipMode, RcOp, RegionId,
    StaticCard, StaticMemoryPlan, ValueId, ValueOrigin, ZirModule,
};

use crate::Grade;

#[path = "outcome_disjoint_verify_walk.rs"]
mod walk;

use walk::{RegionIndex, node_subtree_uses};

/// Verified audit report returned by [`verify_outcome_disjoint_plan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OutcomeDisjointVerifyReport {
    /// Total `ElseHandle` `RcOp::Restitute` edges independently verified.
    pub edges_verified: usize,
    /// Explicit-arm restitution edges verified.
    pub explicit_arms_verified: usize,
    /// Wildcard `default_arm` (`else _ -> xs`) restitution edges verified.
    pub default_arms_verified: usize,
    /// Restituted handler values certified `StaticCard::Unique` in `StaticMemoryPlan`.
    pub unique_restitutions_verified: usize,
    /// Proof grade (`Grade::Proved` on successful verification).
    pub grade: Grade,
}

/// Fail-closed error taxonomy for independent Outcome-Disjoint Restitution verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum OutcomeDisjointVerifyError {
    /// `RcOp::Restitute` inside an `ElseHandle` handler failed an outcome-disjointness invariant.
    #[error("outcome-disjoint violation in {region} (node {node:?}, value {value}): {reason}")]
    InvalidRestitutionEdge {
        /// Handler region containing the offending `RcOp::Restitute`.
        region: RegionId,
        /// Related `ElseHandle` or body-producer node.
        node: NodeId,
        /// Restituted value.
        value: ValueId,
        /// Specific invariant violated.
        reason: &'static str,
    },
    /// `StaticMemoryPlan` claimed `StaticCard::Unique` on a restituted handler value without proof.
    #[error("unsound Unique claim on restituted value {value} in {region}: {reason}")]
    UnsoundUniqueRestitution {
        /// Handler region carrying the forged or unsound `Unique` claim.
        region: RegionId,
        /// Offending restituted value.
        value: ValueId,
        /// Specific soundness invariant violated.
        reason: &'static str,
    },
}

struct VerifyCtx<'a> {
    module: &'a ZirModule,
    rc: &'a ModuleRcPlan,
    plan: Option<&'a StaticMemoryPlan>,
    ridx: &'a RegionIndex,
    parent_rid: RegionId,
    eh_nid: NodeId,
    body: RegionId,
    eh_inputs: &'a [ValueId],
    covered: Vec<SymId>,
}

/// Independently verifies every `ElseHandle` `RcOp::Restitute` edge and (when `plan` is
/// supplied) every `StaticCard::Unique` claim on restituted handler values.
///
/// # Errors
/// Returns [`OutcomeDisjointVerifyError`] fail-closed on the first invariant violation.
pub fn verify_outcome_disjoint_plan(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    plan: Option<&StaticMemoryPlan>,
) -> Result<OutcomeDisjointVerifyReport, OutcomeDisjointVerifyError> {
    let ridx = RegionIndex::build(module);
    let mut report = OutcomeDisjointVerifyReport {
        edges_verified: 0,
        explicit_arms_verified: 0,
        default_arms_verified: 0,
        unique_restitutions_verified: 0,
        grade: Grade::Proved,
    };
    for (eh_nid, node) in module.nodes.iter_enumerated() {
        let NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } = node.kind
        else {
            continue;
        };
        let arm_slice = module.else_arms(arms).unwrap_or(&[]);
        let ctx = VerifyCtx {
            module,
            rc,
            plan,
            ridx: &ridx,
            parent_rid: node.region,
            eh_nid,
            body,
            eh_inputs: module.node_inputs(eh_nid).unwrap_or(&[]),
            covered: arm_slice.iter().map(|a| a.atom).collect(),
        };
        let handlers = arm_slice
            .iter()
            .map(|a| (a.handler, Some(a.atom)))
            .chain(default_arm.map(|d| (d, None)));
        for (h_rid, explicit_atom) in handlers {
            let Some(rplan) = rc.region(h_rid) else {
                continue;
            };
            for &op in &rplan.entry_ops {
                if let RcOp::Restitute {
                    value,
                    source_node,
                    tag,
                } = op
                {
                    verify_edge(
                        &ctx,
                        h_rid,
                        explicit_atom,
                        value,
                        source_node,
                        tag,
                        &mut report,
                    )?;
                }
            }
        }
    }
    Ok(report)
}

fn verify_edge(
    ctx: &VerifyCtx<'_>,
    h_rid: RegionId,
    explicit_atom: Option<SymId>,
    value: ValueId,
    source_node: NodeId,
    tag: SymId,
    report: &mut OutcomeDisjointVerifyReport,
) -> Result<(), OutcomeDisjointVerifyError> {
    let err = |node, reason| OutcomeDisjointVerifyError::InvalidRestitutionEdge {
        region: h_rid,
        node,
        value,
        reason,
    };
    let call_nid = body_result_node(ctx.module, ctx.body)
        .ok_or_else(|| err(ctx.eh_nid, "body lacks single producer"))?;
    if source_node != call_nid {
        return Err(err(source_node, "source_node disagrees with body producer"));
    }
    if explicit_atom.is_some_and(|a| a != tag) {
        return Err(err(ctx.eh_nid, "explicit arm atom disagrees with tag"));
    }
    let (v_parent, v_body) = if let Some((vp, fwd_slot)) = resolve_parent(ctx, h_rid, value) {
        if has_dup_or_post_use(ctx, vp, fwd_slot) {
            return Err(err(
                ctx.eh_nid,
                "parent duplicated or live after ElseHandle",
            ));
        }
        let vb = match fwd_slot {
            Some(k) => *ctx
                .module
                .regions
                .get(ctx.body)
                .and_then(|r| r.params.get(k))
                .ok_or_else(|| err(ctx.eh_nid, "slot OOB"))?,
            None => vp,
        };
        (vp, vb)
    } else if let Some(agg) = find_dismantled_shell_agg(ctx, value) {
        // §2.4.2 DismantleTake + §2.4.1 Restitute (`state with { xs = state.xs.set(...) else -> state.xs }`):
        // `value` is the projection taken uniquely out of outer aggregate `agg` inside `ctx.body` and
        // refilled on failure via `ShellRefill` (independently verified by `rc_verify_dismantle`).
        (agg, value)
    } else {
        return Err(err(ctx.eh_nid, "missing owned parent"));
    };
    let call_slot = check_body_disjoint(ctx.module, ctx.rc, ctx.body, call_nid, v_body)
        .ok_or_else(|| err(call_nid, "body mutator not uniquely consuming"))?;
    verify_tags(
        ctx,
        h_rid,
        call_nid,
        call_slot,
        value,
        tag,
        explicit_atom.is_none(),
    )?;
    if let Some(mp) = ctx.plan
        && matches!(mp.card(value), StaticCard::Unique)
    {
        verify_unique_sound(ctx, mp, h_rid, v_parent, value)?;
        report.unique_restitutions_verified += 1;
    }
    report.edges_verified += 1;
    if explicit_atom.is_none() {
        report.default_arms_verified += 1;
    } else {
        report.explicit_arms_verified += 1;
    }
    Ok(())
}

fn verify_tags(
    ctx: &VerifyCtx<'_>,
    h_rid: RegionId,
    call_nid: NodeId,
    call_slot: usize,
    value: ValueId,
    tag: SymId,
    is_default: bool,
) -> Result<(), OutcomeDisjointVerifyError> {
    let untouched = ctx
        .rc
        .outcomes
        .node_untouched_tags(ctx.module, call_nid, call_slot);
    let bad = if is_default {
        let (all_atoms, unknown) = ctx.rc.outcomes.node_possible_atoms(ctx.module, call_nid);
        let summary = OutcomeDisjointSummary::from_parts(all_atoms.into_iter().collect(), unknown);
        (!summary.can_restitute_default(&ctx.covered, &untouched)
            || !untouched.contains(&tag)
            || ctx.covered.contains(&tag))
        .then_some("default_arm may receive unknown or consuming atom")
    } else {
        (!untouched.contains(&tag)).then_some("explicit failure tag not proven untouched")
    };
    if let Some(reason) = bad {
        return Err(OutcomeDisjointVerifyError::InvalidRestitutionEdge {
            region: h_rid,
            node: call_nid,
            value,
            reason,
        });
    }
    Ok(())
}

fn verify_unique_sound(
    ctx: &VerifyCtx<'_>,
    mp: &StaticMemoryPlan,
    h_rid: RegionId,
    v_parent: ValueId,
    value: ValueId,
) -> Result<(), OutcomeDisjointVerifyError> {
    let fail = |reason| OutcomeDisjointVerifyError::UnsoundUniqueRestitution {
        region: h_rid,
        value,
        reason,
    };
    if ctx.ridx.in_par.contains(&h_rid) {
        return Err(fail("Unique restitution forbidden inside parallel region"));
    }
    if !matches!(mp.card(v_parent), StaticCard::Unique) {
        return Err(fail(
            "parent value entering ElseHandle is not StaticCard::Unique",
        ));
    }
    if let Some(&tb) = ctx.ridx.theta_body.get(&h_rid)
        && ctx
            .module
            .values
            .get(v_parent)
            .is_some_and(|d| !ctx.ridx.is_ancestor(tb, d.region))
    {
        return Err(fail("parent value is outer to enclosing Theta loop"));
    }
    Ok(())
}

fn body_result_node(module: &ZirModule, body: RegionId) -> Option<NodeId> {
    let [res] = module.regions.get(body)?.results.as_slice() else {
        return None;
    };
    let def = module.values.get(*res)?;
    match def.origin {
        ValueOrigin::NodeOutput { node, index: 0 } if def.region == body => Some(node),
        _ => None,
    }
}

fn resolve_parent(
    ctx: &VerifyCtx<'_>,
    h_rid: RegionId,
    value: ValueId,
) -> Option<(ValueId, Option<usize>)> {
    if let Some(def) = ctx.module.values.get(value)
        && def.region == h_rid
    {
        let ValueOrigin::RegionParam { index, .. } = def.origin else {
            return None;
        };
        let slot = (index as usize).checked_sub(1)?;
        return Some((*ctx.eh_inputs.get(slot)?, Some(slot)));
    }
    ctx.rc
        .moved_outer
        .get(&ctx.eh_nid)
        .filter(|m| m.contains(&value))
        .map(|_| (value, None))
}

fn find_dismantled_shell_agg(ctx: &VerifyCtx<'_>, value: ValueId) -> Option<ValueId> {
    let breg = ctx.module.regions.get(ctx.body)?;
    breg.nodes
        .iter()
        .filter_map(|&bnid| ctx.rc.node(bnid))
        .flat_map(|nops| nops.pre.iter().copied())
        .find_map(|op| match op {
            RcOp::DismantleTake { agg, dst, .. }
                if dst == value
                    && ctx
                        .module
                        .values
                        .get(agg)
                        .is_some_and(|d| d.region != ctx.body)
                    && !ctx.rc.moved_outer_values(ctx.eh_nid).contains(&agg)
                    && !ctx.eh_inputs.contains(&agg) =>
            {
                Some(agg)
            }
            _ => None,
        })
}

fn is_duped(rc: &ModuleRcPlan, nid: NodeId, v: ValueId) -> bool {
    rc.node(nid).is_some_and(|n| n.pre.contains(&RcOp::Dup(v)))
}

fn slot_owned(rc: &ModuleRcPlan, nid: NodeId, s: usize) -> bool {
    rc.node(nid).and_then(|n| n.input_modes.get(s).copied()) == Some(OwnershipMode::Owned)
}

fn has_dup_or_post_use(ctx: &VerifyCtx<'_>, pv: ValueId, fwd: Option<usize>) -> bool {
    let hits = ctx.eh_inputs.iter().filter(|&&v| v == pv).count();
    if is_duped(ctx.rc, ctx.eh_nid, pv) || hits != usize::from(fwd.is_some()) {
        return true;
    }
    let (Some(reg), Some(rplan)) = (
        ctx.module.regions.get(ctx.parent_rid),
        ctx.rc.region(ctx.parent_rid),
    ) else {
        return true;
    };
    let Some(pos) = rplan.node_order.iter().position(|&n| n == ctx.eh_nid) else {
        return true;
    };
    reg.results.contains(&pv)
        || rplan.node_order[pos + 1..].iter().any(|&nid| {
            ctx.module.node_inputs(nid).unwrap_or(&[]).contains(&pv)
                || node_subtree_uses(ctx.module, nid, pv)
        })
}

fn check_body_disjoint(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    body: RegionId,
    call_nid: NodeId,
    v_body: ValueId,
) -> Option<usize> {
    if is_duped(rc, call_nid, v_body) {
        return None;
    }
    let mut slot = None;
    for (i, &inp) in module.node_inputs(call_nid)?.iter().enumerate() {
        if inp == v_body {
            if slot.is_some() || i >= 64 || !slot_owned(rc, call_nid, i) {
                return None;
            }
            slot = Some(i);
        }
    }
    let slot = slot?;
    let order = &rc.region(body)?.node_order;
    let call_pos = order.iter().position(|&n| n == call_nid)?;
    for (p, &nid) in order.iter().enumerate() {
        if nid == call_nid {
            continue;
        }
        let nins = module.node_inputs(nid).unwrap_or(&[]);
        let pre_own = p < call_pos
            && nins
                .iter()
                .enumerate()
                .any(|(s, &x)| x == v_body && slot_owned(rc, nid, s));
        if pre_own
            || (p > call_pos && nins.contains(&v_body))
            || node_subtree_uses(module, nid, v_body)
        {
            return None;
        }
    }
    Some(slot)
}

#[cfg(test)]
#[path = "outcome_disjoint_verify_tests.rs"]
mod tests;
