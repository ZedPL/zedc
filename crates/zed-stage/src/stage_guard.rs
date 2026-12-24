//! Fail-closed stage limit propagation, DAG reachability queries,
//! content-addressed PE memo lookup, and blocked-check diagnostics.

use std::collections::VecDeque;

use zed_check::cone::GuardDecision;
use zed_check::{CheckInputs, TypeEnv};
use zed_diag::{DiagCode, DiagDoc};
use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_types::TypeId;
use zed_zir::ConstVal;

use crate::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
pub(crate) use crate::eval_memo::eval_cached_expr;
use crate::eval_r1::ResidualReason;
use crate::pe_barrier::PeOutcome;
use crate::{StageError, StageLimits};

/// Emits a hard error diagnostic when a check frontier remained blocked on an
/// unresolved compile-time PE dependency (fail-closed: never fall back to `never`).
pub(crate) fn emit_blocked_check_diag(env: &mut TypeEnv, inputs: &CheckInputs<'_>, expr: ExprId) {
    let span = inputs.ast.expr_span(expr).unwrap_or_else(Span::synthetic);
    env.push_diag(DiagDoc::error(
        DiagCode("E_STAGE_BLOCKED_CHECK"),
        span,
        "type check blocked on unresolved compile-time dependency",
    ));
}

/// Converts a resource-limit [`ResidualReason`] into its fail-closed [`StageError`].
#[must_use]
pub(crate) const fn limit_err_from_reason(
    reason: ResidualReason,
    limits: StageLimits,
) -> Option<StageError> {
    match reason {
        ResidualReason::WorkLimitExceeded => Some(StageError::WorkLimitExceeded {
            limit: limits.work_limit,
        }),
        ResidualReason::MemoryLimitExceeded => Some(StageError::MemoryLimitExceeded {
            limit: limits.mem_limit_bytes,
        }),
        ResidualReason::Impure
        | ResidualReason::NonStaticOperand
        | ResidualReason::RuntimeFailure => None,
    }
}

/// Computes in `O(V + E)` (reverse BFS) the boolean mask of nodes that reach
/// any `GuardSelect` node or `PeOutcome` edge along a non-empty outgoing path,
/// so a resource limit at any marked node fails closed instead of altering
/// dead-arm pruning.
#[must_use]
pub(crate) fn compute_guard_feeders(dag: &CompileDag) -> Vec<bool> {
    let n = dag.len();
    let mut feeds = vec![false; n];
    let mut q = VecDeque::new();
    for i in 0..n {
        let v = CompileNodeId(i as u32);
        let is_guard = dag
            .node(v)
            .is_some_and(|nd| matches!(nd.kind, CompileNodeKind::GuardSelect { .. }));
        for &(pred, kind) in dag.incoming(v) {
            if (is_guard || matches!(kind, EdgeKind::PeOutcome)) && !feeds[pred.index()] {
                feeds[pred.index()] = true;
                q.push_back(pred);
            }
        }
    }
    while let Some(u) = q.pop_front() {
        for &(pred, _) in dag.incoming(u) {
            if !feeds[pred.index()] {
                feeds[pred.index()] = true;
                q.push_back(pred);
            }
        }
    }
    feeds
}

/// Checks in `O(V + E)` total whether a fatal or error-reaching deferred stage
/// limit was tripped (single reverse BFS from `errored_nodes`).
pub(crate) fn check_stage_limit_errors(
    dag: &CompileDag,
    limit_error: Option<StageError>,
    deferred: Vec<(CompileNodeId, StageError)>,
    errored_nodes: &FastHashSet<CompileNodeId>,
) -> Result<(), StageError> {
    if let Some(err) = limit_error {
        return Err(err);
    }
    if deferred.is_empty() || errored_nodes.is_empty() {
        return Ok(());
    }
    let mut reaches = vec![false; dag.len()];
    let mut q = VecDeque::new();
    for &e in errored_nodes {
        for &(pred, _) in dag.incoming(e) {
            if !reaches[pred.index()] {
                reaches[pred.index()] = true;
                q.push_back(pred);
            }
        }
    }
    while let Some(u) = q.pop_front() {
        for &(pred, _) in dag.incoming(u) {
            if !reaches[pred.index()] {
                reaches[pred.index()] = true;
                q.push_back(pred);
            }
        }
    }
    for (nid, err) in deferred {
        if reaches.get(nid.index()).copied().unwrap_or(false) {
            return Err(err);
        }
    }
    Ok(())
}

/// Replays inherited occurrence narrowings and relational branch conditions for `node_id`.
pub(crate) fn apply_arm_narrowings(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    arm_narrowings: &FastHashMap<CompileNodeId, Vec<(DefId, TypeId)>>,
    arm_rel_conds: &FastHashMap<CompileNodeId, Vec<(ExprId, bool)>>,
    node_id: CompileNodeId,
) {
    if let Some(narrowed) = arm_narrowings.get(&node_id) {
        for &(def_id, ty) in narrowed {
            env.set_narrowed(def_id, ty);
        }
    }
    if let Some(conds) = arm_rel_conds.get(&node_id) {
        for &(cond, truthy) in conds {
            zed_check::rel_bounds::record_rel_cond_split(env, inputs, cond, truthy);
        }
    }
}

/// Propagates inherited relational branch conditions plus `if_expr`'s own guard into its arms.
pub(crate) fn propagate_arm_rel_conds(
    inputs: &CheckInputs<'_>,
    arm_rel_conds: &mut FastHashMap<CompileNodeId, Vec<(ExprId, bool)>>,
    node_id: CompileNodeId,
    if_expr: ExprId,
    then_node: Option<CompileNodeId>,
    else_node: Option<CompileNodeId>,
) {
    let Some(Expr::If { cond, .. }) = inputs.ast.expr(if_expr) else {
        return;
    };
    let base = arm_rel_conds.get(&node_id).cloned().unwrap_or_default();
    for (arm, pol) in [(then_node, true), (else_node, false)] {
        if let Some(an) = arm {
            let mut next = base.clone();
            next.push((*cond, pol));
            arm_rel_conds.insert(an, next);
        }
    }
}

/// Prepends `inherited` parent narrowings onto each arm's recorded narrowings.
pub(crate) fn merge_inherited_narrowings(
    arm_narrowings: &mut FastHashMap<CompileNodeId, Vec<(DefId, TypeId)>>,
    inherited: Option<Vec<(DefId, TypeId)>>,
    then_node: Option<CompileNodeId>,
    else_node: Option<CompileNodeId>,
) {
    let Some(base) = inherited else { return };
    for arm in [then_node, else_node].into_iter().flatten() {
        if let Some(dst) = arm_narrowings.get_mut(&arm) {
            let mut merged = base.clone();
            merged.extend_from_slice(dst);
            *dst = merged;
        }
    }
}

/// Applies a [`GuardDecision`] to branch narrowings/results and returns its
/// [`PeOutcome`], failing closed on [`GuardDecision::Blocked`].
#[expect(
    clippy::too_many_arguments,
    reason = "guard decision helper threads env, inputs, narrowings, results, expr, arm nodes, and decision"
)]
pub(crate) fn apply_guard_decision(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    arm_narrowings: &mut FastHashMap<CompileNodeId, Vec<(DefId, TypeId)>>,
    arm_results: &mut FastHashMap<ExprId, Vec<TypeId>>,
    if_expr: ExprId,
    then_node: Option<CompileNodeId>,
    else_node: Option<CompileNodeId>,
    decision: GuardDecision,
) -> PeOutcome {
    match decision {
        GuardDecision::TakeThen { .. } => PeOutcome::PrunedArms {
            value: ConstVal::Bool(true),
            pruned: else_node.into_iter().collect(),
        },
        GuardDecision::TakeElse { .. } => {
            if else_node.is_none() {
                arm_results.entry(if_expr).or_default().push(env.arena.unit);
            }
            PeOutcome::PrunedArms {
                value: ConstVal::Bool(false),
                pruned: then_node.into_iter().collect(),
            }
        }
        GuardDecision::BothLive {
            then_narrowed,
            else_narrowed,
            ..
        } => {
            if let Some(tn) = then_node {
                arm_narrowings.insert(tn, then_narrowed);
            }
            if let Some(en) = else_node {
                arm_narrowings.insert(en, else_narrowed);
            } else {
                arm_results.entry(if_expr).or_default().push(env.arena.unit);
            }
            PeOutcome::Residualized
        }
        GuardDecision::Blocked { .. } => {
            emit_blocked_check_diag(env, inputs, if_expr);
            PeOutcome::Poisoned
        }
    }
}

#[cfg(test)]
#[path = "stage_guard_tests.rs"]
mod tests;
