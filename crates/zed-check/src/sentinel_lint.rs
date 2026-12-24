//! Explicit `@sentinel` failure-handling lint (`W_SILENT_SENTINEL`,
//! `W_REDUNDANT_SENTINEL`, `E_MISPLACED_SENTINEL`).
//!
//! Enforces Zed's explicit-failure rule:
//! - Rewriting a failure atom to a disjoint domain failure atom emits 0 warnings;
//!   marking such a disjoint atom with `@sentinel` emits [`W_REDUNDANT_SENTINEL`].
//! - Returning an in-domain value whose type overlaps `T_ok` from an `else`
//!   failure arm or a degenerate identity-unwrap `match` requires `@sentinel` on
//!   every overlapping return leaf (or wrapping the whole conditional/block);
//!   unannotated leaves emit [`W_SILENT_SENTINEL`] with structured repairs.
//! - Placing `@sentinel` outside a legal failure-handler return position is a
//!   hard compile error ([`E_MISPLACED_SENTINEL`]).

#![forbid(unsafe_code)]

use zed_diag::{DiagCode, DiagDoc, RepairOption, RepairSafety};
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_span::{BytePos, Span};
use zed_syntax::ast::{Annot, AstArena, ElseArm, Expr, ExprId, MatchArm, Pat, PatId};
use zed_types::{
    Carrier, TypeArena, TypeId, atom_tags, extract_atoms, format_type, is_disjoint, without_atoms,
};

use crate::env::TypeEnv;
use crate::failure::{ElsePatKind, classify_else_pat};
use crate::infer::CheckInputs;

/// Warning emitted when a failure arm silently swallows a failure atom into an
/// unannotated value whose type overlaps the tested success domain `T_ok`.
pub const W_SILENT_SENTINEL: DiagCode = DiagCode("W_SILENT_SENTINEL");

/// Warning emitted when `@sentinel` annotates a disjoint domain failure atom
/// rewrite where no sentinel annotation is needed.
pub const W_REDUNDANT_SENTINEL: DiagCode = DiagCode("W_REDUNDANT_SENTINEL");

/// Hard error emitted when `@sentinel` appears outside a failure-handler arm's
/// return position.
pub const E_MISPLACED_SENTINEL: DiagCode = DiagCode("E_MISPLACED_SENTINEL");

/// Tracks `@sentinel`-annotated expressions encountered during a single
/// [`crate::infer::check_expr_iter`] pass so misplaced annotations fail closed
/// with zero overhead when no `@sentinel` is present.
#[derive(Default)]
pub(crate) struct SentinelTracker {
    seen: Vec<ExprId>,
    legal: FastHashSet<ExprId>,
}

impl SentinelTracker {
    /// Records `id` if it is an `Expr::Annotated` carrying `@sentinel`.
    pub(crate) fn record_if_sentinel(&mut self, inputs: &CheckInputs<'_>, id: ExprId) {
        if let Some(Expr::Annotated { annots, .. }) = inputs.ast.expr(id)
            && find_sentinel_annot(annots, inputs.interner).is_some()
        {
            self.seen.push(id);
        }
    }

    /// Marks `@sentinel` expression `id` as sitting in a legal failure-handler position.
    pub(crate) fn mark_legal(&mut self, id: ExprId) {
        self.legal.insert(id);
    }

    /// Emits [`E_MISPLACED_SENTINEL`] for every recorded `@sentinel` expression
    /// that was not accepted by any enclosing failure-handler arm.
    pub(crate) fn emit_misplaced(&self, env: &mut TypeEnv, inputs: &CheckInputs<'_>) {
        if self.seen.is_empty() {
            return;
        }
        for &id in &self.seen {
            if self.legal.contains(&id) {
                continue;
            }
            let (annot_span, inner_span) = sentinel_spans(inputs.ast, inputs.interner, id);
            let mut doc = DiagDoc::error(
                E_MISPLACED_SENTINEL,
                annot_span,
                "`@sentinel` is only allowed on a return expression inside a failure-handler arm (`else` or a degenerate failure-unwrap `match`)",
            );
            if let Some(rep) = remove_sentinel_repair(
                inputs.source,
                annot_span,
                inner_span,
                "remove misplaced `@sentinel`",
            ) {
                doc.repairs.push(rep);
            }
            env.push_diag(doc);
        }
    }
}

/// Returns `true` when `leaf_ty` is a non-empty pure atom (or union of atoms)
/// disjoint from the success type `ok_ty`.
#[must_use]
pub fn is_disjoint_failure_atom(arena: &TypeArena, leaf_ty: TypeId, ok_ty: TypeId) -> bool {
    leaf_ty != arena.never
        && arena.carriers(leaf_ty) == Carrier::Atom.mask()
        && (!arena.carriers(ok_ty).contains(Carrier::Atom)
            || is_disjoint(arena, leaf_ty, ok_ty).unwrap_or(false))
}

/// Returns `true` when `leaf_ty` overlaps the success domain/codomain `ok_ty`
/// (either set-theoretically or by sharing a non-atom runtime carrier).
#[must_use]
pub fn leaf_overlaps_ok(arena: &TypeArena, leaf_ty: TypeId, ok_ty: TypeId) -> bool {
    if leaf_ty == arena.never
        || ok_ty == arena.never
        || is_disjoint_failure_atom(arena, leaf_ty, ok_ty)
    {
        return false;
    }
    if !is_disjoint(arena, leaf_ty, ok_ty).unwrap_or(false) {
        return true;
    }
    let shared_bits = arena.carriers(leaf_ty).bits() & arena.carriers(ok_ty).bits();
    (shared_bits & !Carrier::Atom.mask().bits()) != 0
}

/// Lints one completed `else` failure arm body against the tested expression's
/// non-atom success type `non_atom`.
pub(crate) fn check_else_arm_sentinel(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    else_id: ExprId,
    arm: ElseArm,
    non_atom: TypeId,
    arm_dead: bool,
    sentinels: &mut SentinelTracker,
) {
    let base_expr = match inputs.ast.expr(else_id) {
        Some(Expr::Else { expr, .. }) => Some(*expr),
        _ => None,
    };
    let handled = if arm_dead || non_atom == env.arena.never {
        None
    } else {
        collect_else_handled_atoms(env, inputs, arm.pat, base_expr)
    };
    let (names, mark_only) = match handled {
        Some(n) => (n, false),
        None => (Vec::new(), true),
    };
    walk_arm_body(
        env, inputs, arm.body, non_atom, &names, mark_only, sentinels,
    );
}

/// Anti-bypass lint for degenerate identity-unwrap `match` expressions over a
/// failure union `T_ok | F` where one reachable arm is `x -> x` (no guard) and
/// all other reachable arms handle failure atoms.
pub(crate) fn check_match_sentinel(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    scrutinee_ty: TypeId,
    arms: &[MatchArm],
    reachable_arms: &[ExprId],
    sentinels: &mut SentinelTracker,
) {
    let ok_ty = without_atoms(&mut env.arena, scrutinee_ty);
    let fail_atoms = extract_atoms(&mut env.arena, scrutinee_ty);
    if ok_ty == env.arena.never || fail_atoms == env.arena.never {
        return;
    }
    let mut id_arm_idx: Option<usize> = None;
    let mut fail_arms: Vec<usize> = Vec::new();
    for (idx, arm) in arms.iter().enumerate() {
        if !reachable_arms.contains(&arm.body) {
            continue;
        }
        if is_identity_passthrough_arm(env, inputs, *arm) {
            if id_arm_idx.is_some() {
                return;
            }
            id_arm_idx = Some(idx);
        } else if is_failure_match_pat(inputs.ast, arm.pat) {
            fail_arms.push(idx);
        } else {
            return;
        }
    }
    if id_arm_idx.is_none() || fail_arms.is_empty() {
        return;
    }
    let fallback_tags = atom_tags(&env.arena, fail_atoms);
    for idx in fail_arms {
        let arm = arms[idx];
        let handled = collect_match_pat_atoms(inputs.ast, inputs.interner, arm.pat, &fallback_tags);
        walk_arm_body(env, inputs, arm.body, ok_ty, &handled, false, sentinels);
    }
}

/// Iteratively walks the return-leaf spine of a failure-handler arm body,
/// marking legal `@sentinel` annotations, flagging [`W_REDUNDANT_SENTINEL`] on
/// disjoint failure atoms, and flagging [`W_SILENT_SENTINEL`] on unannotated
/// leaves overlapping `ok_ty`.
fn walk_arm_body(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    root: ExprId,
    ok_ty: TypeId,
    handled_names: &[String],
    mark_only: bool,
    sentinels: &mut SentinelTracker,
) {
    let mut stack: Vec<(ExprId, bool)> = vec![(root, mark_only)];
    while let Some((eid, covered)) = stack.pop() {
        let dead = env.effects.dead_branches.is_dead_branch_root(eid);
        let eff_covered = covered || dead;
        let Some(expr) = inputs.ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Annotated {
                annots,
                expr: inner,
            } => {
                if let Some(a) = find_sentinel_annot(annots, inputs.interner) {
                    sentinels.mark_legal(eid);
                    if !mark_only && !dead {
                        let ty = env
                            .expr_types
                            .get(eid.0)
                            .copied()
                            .unwrap_or(env.arena.never);
                        if is_disjoint_failure_atom(&env.arena, ty, ok_ty) {
                            emit_redundant_sentinel(env, inputs, a.span, *inner);
                        }
                    }
                    stack.push((*inner, true));
                } else {
                    stack.push((*inner, eff_covered));
                }
            }
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                if let Some(eb) = else_branch {
                    stack.push((*eb, eff_covered));
                }
                stack.push((*then_branch, eff_covered));
            }
            Expr::Match { arms, .. } => {
                for arm in arms.iter().rev() {
                    stack.push((arm.body, eff_covered));
                }
            }
            Expr::Block { tail: Some(t), .. } => stack.push((*t, eff_covered)),
            _ if !eff_covered => {
                let leaf_ty = env
                    .expr_types
                    .get(eid.0)
                    .copied()
                    .unwrap_or(env.arena.never);
                if leaf_overlaps_ok(&env.arena, leaf_ty, ok_ty) {
                    emit_silent_sentinel(env, inputs, eid, leaf_ty, ok_ty, handled_names);
                }
            }
            _ => {}
        }
    }
}

fn emit_silent_sentinel(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    leaf_id: ExprId,
    leaf_ty: TypeId,
    ok_ty: TypeId,
    handled_names: &[String],
) {
    let span = inputs
        .ast
        .expr_span(leaf_id)
        .unwrap_or_else(Span::synthetic);
    let atom_desc = if handled_names.is_empty() {
        "a failure atom".to_string()
    } else {
        handled_names
            .iter()
            .map(|n| format!("`#{n}`"))
            .collect::<Vec<_>>()
            .join(" / ")
    };
    let example_atom = if handled_names.iter().any(|n| n == "outOfBounds") {
        "#invalidIndex"
    } else if handled_names.iter().any(|n| n == "notFound") {
        "#domainNotFound"
    } else if handled_names.iter().any(|n| n == "divByZero") {
        "#divisionError"
    } else {
        "#domainError"
    };
    let leaf_str = format_type(&env.arena, inputs.interner, leaf_ty);
    let ok_str = format_type(&env.arena, inputs.interner, ok_ty);
    let headline = format!(
        "failure arm silently swallows {atom_desc} into an in-domain `{leaf_str}` value overlapping `{ok_str}`; rewrite to a disjoint domain failure atom (e.g. `{example_atom}`) or mark the intentional sentinel with `@sentinel`"
    );
    let mut doc = DiagDoc::warning(W_SILENT_SENTINEL, span, headline);
    let expr_src = inputs
        .source
        .and_then(|s| s.get(span.start.0 as usize..span.end.0 as usize))
        .unwrap_or("value");
    doc.repairs.push(
        RepairOption::single(
            span,
            format!("@sentinel {expr_src}"),
            "mark this intentional in-domain sentinel explicitly with `@sentinel`",
        )
        .with_safety(RepairSafety::LocalControlOrFallback),
    );
    doc.repairs.push(
        RepairOption::single(
            span,
            example_atom.to_string(),
            format!("rewrite the failure to a disjoint domain-specific atom (`{example_atom}`)"),
        )
        .with_safety(RepairSafety::ApiChanging),
    );
    if handled_names.iter().any(|n| n == "outOfBounds") {
        doc.notes.push(
            "or guard statically before indexing (e.g. `if i >= 0 && i < xs.len { ... }`) to eliminate `#outOfBounds`"
                .to_string(),
        );
    }
    if handled_names.iter().any(|n| n == "divByZero") {
        doc.notes.push(
            "or guard statically before dividing (e.g. `if d != 0 { ... }`) to eliminate `#divByZero`"
                .to_string(),
        );
    }
    env.push_diag(doc);
}

fn emit_redundant_sentinel(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    annot_span: Span,
    inner_id: ExprId,
) {
    let inner_span = inputs.ast.expr_span(inner_id).unwrap_or(annot_span);
    let mut doc = DiagDoc::warning(
        W_REDUNDANT_SENTINEL,
        annot_span,
        "`@sentinel` is unnecessary when rewriting to a disjoint domain failure atom; remove `@sentinel`",
    );
    if let Some(rep) = remove_sentinel_repair(
        inputs.source,
        annot_span,
        inner_span,
        "remove redundant `@sentinel`",
    ) {
        doc.repairs.push(rep);
    }
    env.push_diag(doc);
}

fn is_identity_passthrough_arm(env: &TypeEnv, inputs: &CheckInputs<'_>, arm: MatchArm) -> bool {
    if arm.guard.is_some() {
        return false;
    }
    let bound_sym = match inputs.ast.pat(arm.pat) {
        Some(Pat::Name(sym)) => *sym,
        Some(Pat::Is {
            binder: Some(sym), ..
        }) => {
            if env
                .pat_is_types
                .get(&arm.pat)
                .is_some_and(|&ty| env.arena.carriers(ty) == Carrier::Atom.mask())
            {
                return false;
            }
            *sym
        }
        _ => return false,
    };
    let mut body_id = arm.body;
    while let Some(Expr::Block {
        stmts,
        tail: Some(t),
    }) = inputs.ast.expr(body_id)
    {
        if !stmts.is_empty() {
            return false;
        }
        body_id = *t;
    }
    matches!(inputs.ast.expr(body_id), Some(Expr::Name(s)) if *s == bound_sym)
}

fn is_failure_match_pat(ast: &AstArena, pat_id: PatId) -> bool {
    let mut stack = vec![pat_id];
    while let Some(pid) = stack.pop() {
        match ast.pat(pid) {
            Some(Pat::Atom { .. } | Pat::Wild | Pat::Name(_)) => {}
            Some(Pat::Or(items)) => stack.extend(items.iter().copied()),
            _ => return false,
        }
    }
    true
}

fn collect_else_handled_atoms(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    pat: Option<PatId>,
    base_expr: Option<ExprId>,
) -> Option<Vec<String>> {
    match classify_else_pat(inputs.ast, pat) {
        ElsePatKind::Invalid { .. } => None,
        ElsePatKind::Tags { tags, .. } => Some(resolve_tag_names(inputs.interner, &tags)),
        ElsePatKind::CatchAll { .. } => {
            let tags = base_expr
                .and_then(|b| env.expr_types.get(b.0).copied())
                .map(|ty| atom_tags(&env.arena, ty))
                .unwrap_or_default();
            Some(resolve_tag_names(inputs.interner, &tags))
        }
    }
}

fn collect_match_pat_atoms(
    ast: &AstArena,
    interner: &Interner,
    pat_id: PatId,
    fallback_tags: &[SymId],
) -> Vec<String> {
    let mut tags = Vec::new();
    let mut stack = vec![pat_id];
    while let Some(pid) = stack.pop() {
        match ast.pat(pid) {
            Some(Pat::Atom { name, .. }) => tags.push(*name),
            Some(Pat::Or(items)) => stack.extend(items.iter().copied()),
            _ => {}
        }
    }
    if tags.is_empty() {
        resolve_tag_names(interner, fallback_tags)
    } else {
        resolve_tag_names(interner, &tags)
    }
}

fn resolve_tag_names(interner: &Interner, tags: &[SymId]) -> Vec<String> {
    tags.iter()
        .filter_map(|&s| interner.resolve(s).map(str::to_string))
        .collect()
}

fn find_sentinel_annot<'a>(annots: &'a [Annot], interner: &Interner) -> Option<&'a Annot> {
    annots
        .iter()
        .find(|a| interner.resolve(a.name) == Some("sentinel"))
}

fn sentinel_spans(ast: &AstArena, interner: &Interner, id: ExprId) -> (Span, Span) {
    let fallback = ast.expr_span(id).unwrap_or_else(Span::synthetic);
    let Some(Expr::Annotated { annots, expr }) = ast.expr(id) else {
        return (fallback, fallback);
    };
    let annot_span = find_sentinel_annot(annots, interner)
        .map(|a| a.span)
        .unwrap_or(fallback);
    let inner_span = ast.expr_span(*expr).unwrap_or(fallback);
    (annot_span, inner_span)
}

fn remove_sentinel_repair(
    source: Option<&str>,
    annot_span: Span,
    inner_span: Span,
    label: &str,
) -> Option<RepairOption> {
    let src = source?;
    let start = annot_span.start.0 as usize;
    let mut end = annot_span.end.0 as usize;
    if inner_span.start >= annot_span.end
        && (inner_span.start.0 as usize) <= src.len()
        && src[end..inner_span.start.0 as usize]
            .chars()
            .all(|c| c == ' ' || c == '\t')
    {
        end = inner_span.start.0 as usize;
    }
    if start > end || end > src.len() {
        return None;
    }
    let del_span = Span::new(annot_span.file, BytePos(start as u32), BytePos(end as u32));
    Some(
        RepairOption::single(del_span, String::new(), label)
            .with_safety(RepairSafety::BehaviorPreserving),
    )
}
