//! `for`-range bounds and `loop` monotone induction-variable invariant seeding
//! for [`super::RelBoundsEnv`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_syntax::ast::{
    BinOp, BindTarget, Expr, ExprId, ForGen, InitTarget, LoopSyntaxSummary, RangeKind, Stmt,
    StmtId, primed_base_name,
};
use zed_types::{TypeId, TypeNode, without_atoms};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::extract::{extract_const_i64, extract_place_path, extract_sym_term};
use super::{PlacePath, SymTerm};

/// Records relational bounds for `for i in lo..<hi` / `for i in lo..=hi` generators.
pub(crate) fn record_for_gen_bounds(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    gens: &[ForGen],
    bound_keys: &[(SymId, Option<DefId>, TypeId)],
) {
    let mut key_idx = 0usize;
    for g in gens {
        let count = g.binders.len();
        if count == 1
            && let Some(&(_, Some(def_id), _)) = bound_keys.get(key_idx)
        {
            record_single_for_range(env, inputs, def_id, g.iter);
        }
        key_idx += count;
    }
}

fn record_single_for_range(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    var_def: DefId,
    iter_expr: ExprId,
) {
    let Some(Expr::Range {
        start,
        kind,
        end: Some(end_expr),
    }) = inputs.ast.expr(iter_expr)
    else {
        return;
    };
    let var_term = SymTerm::Var(PlacePath::var(var_def));
    if let Some(lo_c) = extract_const_i64(inputs.ast, inputs.interner, *start) {
        env.rel_bounds.add_lower(var_term.clone(), lo_c);
    } else if let Some((lo_t, lo_off)) =
        extract_sym_term(inputs.ast, inputs.resolved, inputs.interner, *start)
        && let Some(neg) = lo_off.checked_neg()
    {
        env.rel_bounds.add_diff_le(lo_t, var_term.clone(), neg);
    }
    let strict_adj: i64 = if *kind == RangeKind::Below { -1 } else { 0 };
    if let Some(hi_c) = extract_const_i64(inputs.ast, inputs.interner, *end_expr) {
        if let Some(bound) = hi_c.checked_add(strict_adj) {
            env.rel_bounds.add_upper(var_term, bound);
        }
    } else if let Some((hi_t, hi_off)) =
        extract_sym_term(inputs.ast, inputs.resolved, inputs.interner, *end_expr)
        && let Some(k) = hi_off.checked_add(strict_adj)
    {
        env.rel_bounds.add_diff_le(var_term, hi_t, k);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IvKind {
    Unchanged,
    MonotoneInc,
    MonotoneDec,
    LenPreserving,
    Unknown,
}

/// Seeds sound loop invariants for monotone induction variables and
/// length-preserving loop-carried collections, while invalidating mutated vars.
pub(crate) fn seed_loop_invariants(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    summary: &LoopSyntaxSummary,
    body: ExprId,
    init_stmts: &[StmtId],
    var_defs: &FastHashMap<SymId, Vec<DefId>>,
) {
    let mut mutated_defs: FastHashSet<DefId> = FastHashSet::default();
    for upd in &summary.gen_updates {
        if let Some(base) = upd.base_sym
            && let Some(defs) = var_defs.get(&base)
        {
            for &d in defs {
                mutated_defs.insert(d);
            }
        }
    }
    let init_exprs = collect_initial_exprs(inputs, init_stmts);
    let kinds = classify_loop_updates(inputs, body, &summary.gen_vars);

    for &gv in &summary.gen_vars {
        let Some(defs) = var_defs.get(&gv) else {
            continue;
        };
        let Some(&init_expr) = init_exprs.get(&gv) else {
            continue;
        };
        let kind = kinds.get(&gv).copied().unwrap_or(IvKind::Unchanged);
        for &def_id in defs {
            env.rel_bounds.invalidate_def(def_id);
            apply_loop_iv_fact(env, inputs, def_id, init_expr, kind, &mutated_defs);
        }
    }
}

fn collect_initial_exprs(
    inputs: &CheckInputs<'_>,
    init_stmts: &[StmtId],
) -> FastHashMap<SymId, ExprId> {
    let mut out = FastHashMap::default();
    for &sid in init_stmts {
        if let Some(Stmt::Initial { target, value, .. }) = inputs.ast.stmt(sid) {
            let sym = match target {
                InitTarget::Typed { name: s, .. } => Some(*s),
                InitTarget::Names(syms) if syms.len() == 1 => Some(syms[0]),
                _ => None,
            };
            if let Some(s) = sym {
                out.insert(s, *value);
            }
        }
    }
    out
}

fn apply_loop_iv_fact(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: DefId,
    init_expr: ExprId,
    kind: IvKind,
    mutated_defs: &FastHashSet<DefId>,
) {
    let var_path = PlacePath::var(def_id);
    match kind {
        IvKind::MonotoneInc | IvKind::Unchanged => {
            if let Some(c) = extract_const_i64(inputs.ast, inputs.interner, init_expr) {
                env.rel_bounds.add_lower(SymTerm::Var(var_path.clone()), c);
                if kind == IvKind::Unchanged {
                    env.rel_bounds.add_upper(SymTerm::Var(var_path), c);
                }
            } else if let Some((t, off)) =
                extract_sym_term(inputs.ast, inputs.resolved, inputs.interner, init_expr)
                && !mutated_defs.contains(&t.root_def())
            {
                if kind == IvKind::Unchanged {
                    env.rel_bounds.add_eq_offset(SymTerm::Var(var_path), t, off);
                } else if let Some(neg) = off.checked_neg() {
                    env.rel_bounds.add_diff_le(t, SymTerm::Var(var_path), neg);
                }
            }
            if kind == IvKind::Unchanged {
                maybe_seed_len_eq(env, inputs, def_id, init_expr, mutated_defs);
            }
        }
        IvKind::MonotoneDec => {
            if let Some(c) = extract_const_i64(inputs.ast, inputs.interner, init_expr) {
                env.rel_bounds.add_upper(SymTerm::Var(var_path), c);
            } else if let Some((t, off)) =
                extract_sym_term(inputs.ast, inputs.resolved, inputs.interner, init_expr)
                && !mutated_defs.contains(&t.root_def())
            {
                env.rel_bounds.add_diff_le(SymTerm::Var(var_path), t, off);
            }
        }
        IvKind::LenPreserving => {
            maybe_seed_len_eq(env, inputs, def_id, init_expr, mutated_defs);
        }
        IvKind::Unknown => {}
    }
}

fn maybe_seed_len_eq(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: DefId,
    init_expr: ExprId,
    mutated_defs: &FastHashSet<DefId>,
) {
    let is_arr = env.effective_type(def_id).is_some_and(|t| {
        let p = without_atoms(&mut env.arena, t);
        matches!(env.arena.get(p), Some(TypeNode::Array { .. }))
    });
    if !is_arr {
        return;
    }
    if let Some(src_p) = extract_place_path(inputs.ast, inputs.resolved, init_expr)
        && !mutated_defs.contains(&src_p.root)
    {
        env.rel_bounds
            .add_eq_offset(SymTerm::Len(PlacePath::var(def_id)), SymTerm::Len(src_p), 0);
    }
}

fn classify_loop_updates(
    inputs: &CheckInputs<'_>,
    body: ExprId,
    gen_vars: &[SymId],
) -> FastHashMap<SymId, IvKind> {
    let tracked: FastHashSet<SymId> = gen_vars.iter().copied().collect();
    let mut kinds: FastHashMap<SymId, IvKind> = FastHashMap::default();
    let mut expr_stack = vec![body];
    while let Some(eid) = expr_stack.pop() {
        let Some(expr) = inputs.ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    expr_stack.push(*t);
                }
                for &sid in stmts {
                    visit_stmt_for_iv(inputs, sid, &tracked, &mut kinds, &mut expr_stack);
                }
            }
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                expr_stack.push(*then_branch);
                if let Some(eb) = else_branch {
                    expr_stack.push(*eb);
                }
            }
            Expr::Match { arms, .. } => {
                for arm in arms {
                    expr_stack.push(arm.body);
                }
            }
            _ => {}
        }
    }
    kinds
}

fn visit_stmt_for_iv(
    inputs: &CheckInputs<'_>,
    sid: StmtId,
    tracked: &FastHashSet<SymId>,
    kinds: &mut FastHashMap<SymId, IvKind>,
    expr_stack: &mut Vec<ExprId>,
) {
    match inputs.ast.stmt(sid) {
        Some(Stmt::Bind { targets, value, .. }) => {
            if let [BindTarget::Name(sym)] = targets.as_slice()
                && let Some(base_str) = primed_base_name(inputs.interner, *sym)
                && let Some(base_sym) = inputs.interner.get(base_str)
                && tracked.contains(&base_sym)
            {
                let step_kind = classify_single_update(inputs, base_sym, *value);
                let prev = kinds.get(&base_sym).copied().unwrap_or(IvKind::Unchanged);
                kinds.insert(base_sym, join_iv_kind(prev, step_kind));
            }
        }
        Some(Stmt::Expr(e)) => expr_stack.push(*e),
        _ => {}
    }
}

fn classify_single_update(inputs: &CheckInputs<'_>, base: SymId, mut rhs: ExprId) -> IvKind {
    while let Some(Expr::Annotated { expr, .. }) = inputs.ast.expr(rhs) {
        rhs = *expr;
    }
    match inputs.ast.expr(rhs) {
        Some(Expr::Name(s)) if *s == base => IvKind::Unchanged,
        Some(Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs: r,
        }) => {
            let step = if matches!(inputs.ast.expr(*lhs), Some(Expr::Name(s)) if *s == base) {
                extract_const_i64(inputs.ast, inputs.interner, *r)
            } else if matches!(inputs.ast.expr(*r), Some(Expr::Name(s)) if *s == base) {
                extract_const_i64(inputs.ast, inputs.interner, *lhs)
            } else {
                None
            };
            match step {
                Some(0) => IvKind::Unchanged,
                Some(k) if k > 0 => IvKind::MonotoneInc,
                Some(_) => IvKind::MonotoneDec,
                None => IvKind::Unknown,
            }
        }
        Some(Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs: r,
        }) if matches!(inputs.ast.expr(*lhs), Some(Expr::Name(s)) if *s == base) => {
            match extract_const_i64(inputs.ast, inputs.interner, *r) {
                Some(0) => IvKind::Unchanged,
                Some(k) if k > 0 => IvKind::MonotoneDec,
                Some(_) => IvKind::MonotoneInc,
                None => IvKind::Unknown,
            }
        }
        Some(Expr::MethodCall {
            receiver, method, ..
        }) if matches!(inputs.ast.expr(*receiver), Some(Expr::Name(s)) if *s == base)
            && matches!(inputs.interner.resolve(*method), Some("set" | "map")) =>
        {
            IvKind::LenPreserving
        }
        _ => IvKind::Unknown,
    }
}

const fn join_iv_kind(a: IvKind, b: IvKind) -> IvKind {
    match (a, b) {
        (IvKind::Unchanged, x) | (x, IvKind::Unchanged) => x,
        (IvKind::MonotoneInc, IvKind::MonotoneInc) => IvKind::MonotoneInc,
        (IvKind::MonotoneDec, IvKind::MonotoneDec) => IvKind::MonotoneDec,
        (IvKind::LenPreserving, IvKind::LenPreserving) => IvKind::LenPreserving,
        _ => IvKind::Unknown,
    }
}
