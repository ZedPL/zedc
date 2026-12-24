//! Generalized Outcome-Disjoint Restitution analysis and planning for `ElseHandle`
//! (`docs/TODO.md §6.0`, backed by `verify/lean/ZedVerify/OutcomeDisjointRestitution{,V2}.lean`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_intern::SymId;

use crate::ir::{IdSpan, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::rc_liveness::collect_child_regions;
use crate::rc_model::ModuleRcPlan;
use crate::rc_plan::OwnershipMode;
use crate::rc_reuse::RcOp;

/// Static outcome summary of a fallible primitive or multi-stage pipeline
/// (`ZedVerify.OutcomeDisjointRestitution.OutcomeSummary`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OutcomeDisjointSummary {
    /// Known error atom tags the stage or pipeline may return.
    pub possible_atoms: Vec<SymId>,
    /// `true` if an unmodeled / unknown failure atom may be returned (absorbing fail-closed).
    pub may_return_unknown: bool,
}

impl OutcomeDisjointSummary {
    /// Identity summary with no error atoms and no unknown taint.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            possible_atoms: Vec::new(),
            may_return_unknown: false,
        }
    }

    /// Constructs a canonical sorted, deduplicated summary.
    #[must_use]
    pub fn from_parts(mut possible_atoms: Vec<SymId>, may_return_unknown: bool) -> Self {
        possible_atoms.sort_unstable();
        possible_atoms.dedup();
        Self {
            possible_atoms,
            may_return_unknown,
        }
    }

    /// Monotone join of two outcome summaries (`joinSummary` in Lean 4 V1).
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        let mut atoms = self.possible_atoms.clone();
        atoms.extend_from_slice(&other.possible_atoms);
        Self::from_parts(atoms, self.may_return_unknown || other.may_return_unknown)
    }

    /// Folds a slice of stage summaries into a combined pipeline summary (`foldSummary`).
    #[must_use]
    pub fn fold(stages: &[Self]) -> Self {
        stages.iter().fold(Self::empty(), |acc, s| acc.join(s))
    }

    /// Executable static gate authorizing wildcard `default_arm` (`else _ -> xs`) restitution.
    #[must_use]
    pub fn can_restitute_default(&self, covered: &[SymId], untouched: &[SymId]) -> bool {
        can_restitute_default_arm(
            &self.possible_atoms,
            self.may_return_unknown,
            covered,
            untouched,
        )
    }
}

/// Executable Lean 4 `canRestituteDefault` predicate:
/// `!may_return_unknown && ∀ t ∈ possible_atoms, t ∈ covered ∨ t ∈ untouched`.
#[must_use]
pub fn can_restitute_default_arm(
    possible_atoms: &[SymId],
    may_return_unknown: bool,
    covered: &[SymId],
    untouched: &[SymId],
) -> bool {
    !may_return_unknown
        && possible_atoms
            .iter()
            .all(|t| covered.contains(t) || untouched.contains(t))
}

/// One certified outcome-disjoint `ElseHandle` restitution site for a single owned value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutcomeDisjointSite {
    /// Enclosing `ElseHandle` node.
    pub else_node: NodeId,
    /// `ElseHandle` body region containing the fallible mutating call/primitive.
    pub body_region: RegionId,
    /// Fallible mutating node producing `body_region`'s single result.
    pub mutating_node: NodeId,
    /// Input slot (`< 64`) of `mutating_node` receiving the owned value.
    pub mutating_slot: usize,
    /// Owned value in the enclosing region of `else_node`.
    pub parent_value: ValueId,
    /// Forwarded `ElseHandle` input index `k` (`None` for outer capture).
    pub fwd_slot: Option<usize>,
    /// Certified `(handler_region, handler_value, tag)` restitution edges.
    pub restituted_arms: Vec<(RegionId, ValueId, SymId)>,
    /// `true` iff the wildcard `default_arm` (`else _ -> xs`) was certified for this site.
    pub default_restituted: bool,
    /// Failure atom tags proven to leave `(mutating_node, mutating_slot)` untouched at `RC == 1`.
    pub untouched_tags: Vec<SymId>,
}

/// Summary counters for [`OutcomeDisjointPlan`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OutcomeDisjointStats {
    /// Total certified outcome-disjoint `ElseHandle` sites.
    pub sites_certified: usize,
    /// Certified explicit-arm restitution edges.
    pub explicit_arms_certified: usize,
    /// Certified wildcard `default_arm` restitution edges.
    pub default_arms_certified: usize,
    /// Candidate restitution edges rejected fail-closed.
    pub fail_closed_rejects: usize,
}

/// Module-wide certified Outcome-Disjoint Restitution plan.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OutcomeDisjointPlan {
    /// All certified outcome-disjoint sites in deterministic node order.
    pub sites: Vec<OutcomeDisjointSite>,
    by_else_node: BTreeMap<NodeId, Vec<usize>>,
    by_handler_value: BTreeMap<(RegionId, ValueId), usize>,
    /// Aggregate certification and fail-closed rejection counters.
    pub stats: OutcomeDisjointStats,
}

impl OutcomeDisjointPlan {
    /// Returns all certified outcome-disjoint sites belonging to `else_node`.
    pub fn sites_for_else(&self, else_node: NodeId) -> impl Iterator<Item = &OutcomeDisjointSite> {
        self.by_else_node
            .get(&else_node)
            .into_iter()
            .flat_map(|idxs| idxs.iter().filter_map(|&i| self.sites.get(i)))
    }

    /// Looks up the certified site owning `(handler_region, handler_value)` in `O(log k)`.
    #[must_use]
    pub fn site_for_handler_value(
        &self,
        handler_region: RegionId,
        handler_value: ValueId,
    ) -> Option<&OutcomeDisjointSite> {
        self.by_handler_value
            .get(&(handler_region, handler_value))
            .and_then(|&i| self.sites.get(i))
    }

    /// Returns `true` iff `(handler_region, handler_value)` is certified outcome-disjoint.
    #[must_use]
    pub fn is_handler_value_disjoint(
        &self,
        handler_region: RegionId,
        handler_value: ValueId,
    ) -> bool {
        self.by_handler_value
            .contains_key(&(handler_region, handler_value))
    }

    fn insert_site(&mut self, site: OutcomeDisjointSite) {
        let idx = self.sites.len();
        let def_n = usize::from(site.default_restituted);
        self.stats.sites_certified += 1;
        self.stats.default_arms_certified += def_n;
        self.stats.explicit_arms_certified += site.restituted_arms.len().saturating_sub(def_n);
        self.by_else_node
            .entry(site.else_node)
            .or_default()
            .push(idx);
        for &(hrid, hval, _) in &site.restituted_arms {
            self.by_handler_value.insert((hrid, hval), idx);
        }
        self.sites.push(site);
    }
}

struct ElseAnalyzeCtx<'a> {
    module: &'a ZirModule,
    rc: &'a ModuleRcPlan,
    parent_rid: RegionId,
    eh_nid: NodeId,
    body: RegionId,
    call_nid: NodeId,
    eh_inputs: &'a [ValueId],
    covered: Vec<SymId>,
}

type ArmEntry = (RegionId, ValueId, SymId, bool);
type GroupedRestitutes = BTreeMap<(ValueId, Option<usize>), Vec<ArmEntry>>;

/// Analyzes `module` and `rc` to certify all strictly outcome-disjoint `ElseHandle`
/// restitution sites (fail-closed on any aliasing, escape, partial mutation, or unknown atom).
#[must_use]
pub fn analyze_outcome_disjoint(module: &ZirModule, rc: &ModuleRcPlan) -> OutcomeDisjointPlan {
    let mut plan = OutcomeDisjointPlan::default();
    for (eh_nid, node) in module.nodes.iter_enumerated() {
        let NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } = node.kind
        else {
            continue;
        };
        analyze_else_node(
            module,
            rc,
            node.region,
            eh_nid,
            body,
            arms,
            default_arm,
            &mut plan,
        );
    }
    plan
}

#[expect(clippy::too_many_arguments, reason = "evaluates one ElseHandle node")]
fn analyze_else_node(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    parent_rid: RegionId,
    eh_nid: NodeId,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    plan: &mut OutcomeDisjointPlan,
) {
    let Some(call_nid) = body_result_producer(module, body) else {
        return;
    };
    let arm_slice = module.else_arms(arms).unwrap_or(&[]);
    let ctx = ElseAnalyzeCtx {
        module,
        rc,
        parent_rid,
        eh_nid,
        body,
        call_nid,
        eh_inputs: module.node_inputs(eh_nid).unwrap_or(&[]),
        covered: arm_slice.iter().map(|a| a.atom).collect(),
    };
    let mut grouped = GroupedRestitutes::new();
    for arm in arm_slice {
        collect_handler_restitutes(
            &ctx,
            arm.handler,
            Some(arm.atom),
            &mut grouped,
            &mut plan.stats,
        );
    }
    if let Some(def_rid) = default_arm {
        collect_handler_restitutes(&ctx, def_rid, None, &mut grouped, &mut plan.stats);
    }
    for ((pv, fwd), entries) in grouped {
        match verify_and_build_site(&ctx, pv, fwd, entries) {
            Some(site) => plan.insert_site(site),
            None => plan.stats.fail_closed_rejects += 1,
        }
    }
}

fn collect_handler_restitutes(
    ctx: &ElseAnalyzeCtx<'_>,
    h_rid: RegionId,
    explicit_atom: Option<SymId>,
    grouped: &mut GroupedRestitutes,
    stats: &mut OutcomeDisjointStats,
) {
    let Some(rplan) = ctx.rc.region(h_rid) else {
        return;
    };
    for &op in &rplan.entry_ops {
        let RcOp::Restitute {
            value,
            source_node,
            tag,
        } = op
        else {
            continue;
        };
        if source_node != ctx.call_nid || explicit_atom.is_some_and(|a| a != tag) {
            stats.fail_closed_rejects += 1;
            continue;
        }
        let Some((pv, fwd)) = resolve_else_parent_value(ctx, h_rid, value) else {
            stats.fail_closed_rejects += 1;
            continue;
        };
        grouped
            .entry((pv, fwd))
            .or_default()
            .push((h_rid, value, tag, explicit_atom.is_none()));
    }
}

fn verify_and_build_site(
    ctx: &ElseAnalyzeCtx<'_>,
    parent_value: ValueId,
    fwd_slot: Option<usize>,
    entries: Vec<ArmEntry>,
) -> Option<OutcomeDisjointSite> {
    if parent_has_dup_or_post_use(ctx, parent_value, fwd_slot) {
        return None;
    }
    let v_body = match fwd_slot {
        Some(k) => *ctx.module.regions.get(ctx.body)?.params.get(k)?,
        None => parent_value,
    };
    let call_slot = single_owned_unshared_slot(ctx, v_body)?;
    let untouched = ctx
        .rc
        .outcomes
        .node_untouched_tags(ctx.module, ctx.call_nid, call_slot);
    if untouched.is_empty() {
        return None;
    }
    let (all_atoms, unknown) = ctx
        .rc
        .outcomes
        .node_possible_atoms(ctx.module, ctx.call_nid);
    let summary = OutcomeDisjointSummary::from_parts(all_atoms.into_iter().collect(), unknown);
    let mut restituted_arms = Vec::with_capacity(entries.len());
    let mut default_restituted = false;
    for (h_rid, h_val, tag, is_def) in entries {
        let ok = if is_def {
            default_restituted = true;
            summary.can_restitute_default(&ctx.covered, &untouched)
                && untouched.contains(&tag)
                && !ctx.covered.contains(&tag)
        } else {
            untouched.contains(&tag)
        };
        if !ok {
            return None;
        }
        restituted_arms.push((h_rid, h_val, tag));
    }
    Some(OutcomeDisjointSite {
        else_node: ctx.eh_nid,
        body_region: ctx.body,
        mutating_node: ctx.call_nid,
        mutating_slot: call_slot,
        parent_value,
        fwd_slot,
        restituted_arms,
        default_restituted,
        untouched_tags: untouched,
    })
}

pub(crate) fn body_result_producer(module: &ZirModule, body: RegionId) -> Option<NodeId> {
    let [res] = module.regions.get(body)?.results.as_slice() else {
        return None;
    };
    let def = module.values.get(*res)?;
    match def.origin {
        ValueOrigin::NodeOutput { node, index: 0 } if def.region == body => Some(node),
        _ => None,
    }
}

fn resolve_else_parent_value(
    ctx: &ElseAnalyzeCtx<'_>,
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

fn is_duped(rc: &ModuleRcPlan, nid: NodeId, v: ValueId) -> bool {
    rc.node(nid).is_some_and(|n| n.pre.contains(&RcOp::Dup(v)))
}

fn is_owned(rc: &ModuleRcPlan, nid: NodeId, slot: usize) -> bool {
    rc.node(nid).and_then(|n| n.input_modes.get(slot).copied()) == Some(OwnershipMode::Owned)
}

fn parent_has_dup_or_post_use(ctx: &ElseAnalyzeCtx<'_>, pv: ValueId, fwd: Option<usize>) -> bool {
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
                || subtree_mentions(ctx.module, nid, pv)
        })
}

fn single_owned_unshared_slot(ctx: &ElseAnalyzeCtx<'_>, v_body: ValueId) -> Option<usize> {
    if is_duped(ctx.rc, ctx.call_nid, v_body) {
        return None;
    }
    let mut slot = None;
    for (i, &inp) in ctx.module.node_inputs(ctx.call_nid)?.iter().enumerate() {
        if inp == v_body {
            if slot.is_some() || i >= 64 || !is_owned(ctx.rc, ctx.call_nid, i) {
                return None;
            }
            slot = Some(i);
        }
    }
    let slot = slot?;
    let order = &ctx.rc.region(ctx.body)?.node_order;
    let call_pos = order.iter().position(|&n| n == ctx.call_nid)?;
    for (pos, &nid) in order.iter().enumerate() {
        if nid == ctx.call_nid {
            continue;
        }
        let ins = ctx.module.node_inputs(nid).unwrap_or(&[]);
        let pre_own = pos < call_pos
            && ins
                .iter()
                .enumerate()
                .any(|(s, &x)| x == v_body && is_owned(ctx.rc, nid, s));
        if pre_own
            || (pos > call_pos && ins.contains(&v_body))
            || subtree_mentions(ctx.module, nid, v_body)
        {
            return None;
        }
    }
    Some(slot)
}

fn subtree_mentions(module: &ZirModule, nid: NodeId, vid: ValueId) -> bool {
    let (mut stack, mut visited) = (Vec::new(), BTreeSet::new());
    if let Some(node) = module.nodes.get(nid) {
        let _ = collect_child_regions(module, node.kind, &mut stack);
    }
    while let Some(rid) = stack.pop() {
        if visited.insert(rid)
            && let Some(reg) = module.regions.get(rid)
        {
            if reg.results.contains(&vid) {
                return true;
            }
            for &cnid in &reg.nodes {
                if module.node_inputs(cnid).unwrap_or(&[]).contains(&vid) {
                    return true;
                }
                if let Some(cn) = module.nodes.get(cnid) {
                    let _ = collect_child_regions(module, cn.kind, &mut stack);
                }
            }
        }
    }
    false
}

#[cfg(test)]
#[path = "outcome_disjoint_tests.rs"]
mod tests;
