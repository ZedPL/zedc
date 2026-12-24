//! AST extraction, condition narrowing, and binding propagation for [`super::RelBoundsEnv`].

#![forbid(unsafe_code)]

use zed_domains::CmpOp;
use zed_intern::Interner;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, BindTarget, Expr, ExprId, UnaryOp};
use zed_types::{TypeNode, without_atoms};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::narrow::{flip_cmp, negate_cmp};
use crate::narrow_arith::NarrowCtx;
use crate::narrow_union::binop_to_raw_cmp;
use crate::ty_lower::eval_const_int;

use super::{PlacePath, SymTerm};

/// Extracts a canonical [`PlacePath`] (`x`, `bs.words`, `t.captures`) from `expr`.
#[must_use]
pub(crate) fn extract_place_path(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    expr: ExprId,
) -> Option<PlacePath> {
    extract_place_path_with_scope(ast, Some(resolved), None, expr)
}

pub(crate) fn extract_place_path_with_scope(
    ast: &AstArena,
    resolved: Option<&ResolvedUnit>,
    scope: Option<&TypeEnv>,
    mut expr: ExprId,
) -> Option<PlacePath> {
    let mut rev_fields = Vec::new();
    loop {
        match ast.expr(expr)? {
            Expr::Annotated { expr: inner, .. } => expr = *inner,
            Expr::Name(sym) => {
                let def_id = match resolved.and_then(|r| r.expr_resolution(expr)) {
                    Some(Resolution::Single(d)) => *d,
                    _ => scope?.lookup_scope_sym(*sym)?,
                };
                rev_fields.reverse();
                return Some(PlacePath::with_fields(def_id, rev_fields));
            }
            Expr::Field { receiver, field } => {
                rev_fields.push(*field);
                expr = *receiver;
            }
            _ => return None,
        }
    }
}

/// Evaluates `expr` as a constant `i64` if possible.
#[must_use]
pub(crate) fn extract_const_i64(ast: &AstArena, interner: &Interner, expr: ExprId) -> Option<i64> {
    eval_const_int(ast, interner, expr)?.to_i64()
}

/// Extracts `(SymTerm, offset)` from expressions of the form `v`, `xs.len`,
/// `len(xs)`, `t + c`, `t - c`, or `c + t`.
#[must_use]
pub(crate) fn extract_sym_term(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    expr: ExprId,
) -> Option<(SymTerm, i64)> {
    extract_sym_term_with_scope(ast, Some(resolved), interner, None, expr)
}

pub(crate) fn extract_sym_term_with_scope(
    ast: &AstArena,
    resolved: Option<&ResolvedUnit>,
    interner: &Interner,
    scope: Option<&TypeEnv>,
    mut expr: ExprId,
) -> Option<(SymTerm, i64)> {
    let mut offset: i64 = 0;
    loop {
        match ast.expr(expr)? {
            Expr::Annotated { expr: inner, .. } => expr = *inner,
            Expr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
            } => {
                if let Some(c) = extract_const_i64(ast, interner, *rhs) {
                    offset = offset.checked_add(c)?;
                    expr = *lhs;
                } else if let Some(c) = extract_const_i64(ast, interner, *lhs) {
                    offset = offset.checked_add(c)?;
                    expr = *rhs;
                } else if let (Some(a), Some(b)) = (
                    extract_place_path_with_scope(ast, resolved, scope, *lhs),
                    extract_place_path_with_scope(ast, resolved, scope, *rhs),
                ) {
                    return Some((SymTerm::sum(a, b), offset));
                } else {
                    return None;
                }
            }
            Expr::Binary {
                op: BinOp::Sub,
                lhs,
                rhs,
            } => {
                let c = extract_const_i64(ast, interner, *rhs)?;
                offset = offset.checked_sub(c)?;
                expr = *lhs;
            }
            Expr::Field { receiver, field } => match interner.resolve(*field) {
                Some("len" | "count") => {
                    let p = extract_place_path_with_scope(ast, resolved, scope, *receiver)?;
                    return Some((SymTerm::Len(p), offset));
                }
                Some("byte_len") => {
                    let p = extract_place_path_with_scope(ast, resolved, scope, *receiver)?;
                    return Some((SymTerm::ByteLen(p), offset));
                }
                _ => {
                    let p = extract_place_path_with_scope(ast, resolved, scope, expr)?;
                    return Some((SymTerm::Var(p), offset));
                }
            },
            Expr::MethodCall {
                receiver,
                method,
                args,
            } if args.is_empty() => match interner.resolve(*method) {
                Some("len" | "count") => {
                    let p = extract_place_path_with_scope(ast, resolved, scope, *receiver)?;
                    return Some((SymTerm::Len(p), offset));
                }
                Some("byte_len") => {
                    let p = extract_place_path_with_scope(ast, resolved, scope, *receiver)?;
                    return Some((SymTerm::ByteLen(p), offset));
                }
                _ => return None,
            },
            Expr::Call { callee, args }
                if args.len() == 1
                    && matches!(ast.expr(*callee), Some(Expr::Name(s)) if interner.resolve(*s) == Some("len")) =>
            {
                let arg_e = args[0].value?;
                let p = extract_place_path_with_scope(ast, resolved, scope, arg_e)?;
                return Some((SymTerm::Len(p), offset));
            }
            _ => {
                let p = extract_place_path_with_scope(ast, resolved, scope, expr)?;
                return Some((SymTerm::Var(p), offset));
            }
        }
    }
}

/// Splits top-level conjunctions/negations and records all relational facts into `env.rel_bounds`.
pub fn record_rel_cond_split(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    cond: ExprId,
    truthy: bool,
) {
    let ctx = NarrowCtx {
        ast: inputs.ast,
        resolved: inputs.resolved,
        interner: inputs.interner,
    };
    let mut stack = vec![(cond, truthy)];
    while let Some((eid, pol)) = stack.pop() {
        let Some(expr) = inputs.ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Unary {
                op: UnaryOp::Not,
                operand,
            } => stack.push((*operand, !pol)),
            Expr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } if pol => {
                stack.push((*rhs, true));
                stack.push((*lhs, true));
            }
            Expr::Binary {
                op: BinOp::Or,
                lhs,
                rhs,
            } if !pol => {
                stack.push((*rhs, false));
                stack.push((*lhs, false));
            }
            _ => record_rel_cond(env, ctx, expr, pol),
        }
    }
}

/// Records relational bounds, emptiness, and map membership from a single atomic condition.
pub(crate) fn record_rel_cond(env: &mut TypeEnv, ctx: NarrowCtx<'_>, expr: &Expr, pol: bool) {
    match expr {
        Expr::Binary { op, lhs, rhs } => {
            if let Some(raw_cmp) = binop_to_raw_cmp(*op) {
                let cmp = if pol { raw_cmp } else { negate_cmp(raw_cmp) };
                record_rel_cmp(env, ctx, cmp, *lhs, *rhs);
            } else if matches!(op, BinOp::In | BinOp::NotIn) {
                let positive = pol ^ (*op == BinOp::NotIn);
                if positive
                    && let (Some(k), Some(m)) = (
                        extract_place_path(ctx.ast, ctx.resolved, *lhs),
                        extract_place_path(ctx.ast, ctx.resolved, *rhs),
                    )
                {
                    env.rel_bounds.add_map_contains(m, k);
                }
            }
        }
        Expr::Field { receiver, field } => {
            record_emptiness_prop(env, ctx, *receiver, *field, pol);
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            if pol
                && args.len() == 1
                && ctx.interner.resolve(*method) == Some("contains")
                && let Some(arg_e) = args[0].value
                && let (Some(m), Some(k)) = (
                    extract_place_path(ctx.ast, ctx.resolved, *receiver),
                    extract_place_path(ctx.ast, ctx.resolved, arg_e),
                )
            {
                env.rel_bounds.add_map_contains(m, k);
            }
        }
        _ => {}
    }
}

fn record_emptiness_prop(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    recv: ExprId,
    prop: zed_intern::SymId,
    pol: bool,
) {
    let Some(name) = ctx.interner.resolve(prop) else {
        return;
    };
    let Some(path) = extract_place_path(ctx.ast, ctx.resolved, recv) else {
        return;
    };
    let len_term = SymTerm::Len(path);
    match (name, pol) {
        ("isEmpty", false) | ("nonEmpty", true) => env.rel_bounds.add_lower(len_term, 1),
        ("isEmpty", true) | ("nonEmpty", false) => {
            env.rel_bounds.add_lower(len_term.clone(), 0);
            env.rel_bounds.add_upper(len_term, 0);
        }
        _ => {}
    }
}

fn record_rel_cmp(env: &mut TypeEnv, ctx: NarrowCtx<'_>, cmp: CmpOp, lhs: ExprId, rhs: ExprId) {
    let l_const = extract_const_i64(ctx.ast, ctx.interner, lhs);
    let r_const = extract_const_i64(ctx.ast, ctx.interner, rhs);
    let l_sym =
        extract_sym_term_with_scope(ctx.ast, Some(ctx.resolved), ctx.interner, Some(env), lhs);
    let r_sym =
        extract_sym_term_with_scope(ctx.ast, Some(ctx.resolved), ctx.interner, Some(env), rhs);

    if let (Some((term, off)), Some(c)) = (l_sym.clone(), r_const) {
        apply_term_cmp_const(env, term, off, cmp, c);
        return;
    }
    if let (Some(c), Some((term, off))) = (l_const, r_sym.clone()) {
        apply_term_cmp_const(env, term, off, flip_cmp(cmp), c);
        return;
    }
    if let (Some((lt, lo)), Some((rt, ro))) = (l_sym, r_sym) {
        apply_term_cmp_term(env, lt, lo, cmp, rt, ro);
    }
}

fn apply_term_cmp_const(env: &mut TypeEnv, term: SymTerm, off: i64, cmp: CmpOp, c: i64) {
    let Some(rhs) = c.checked_sub(off) else {
        return;
    };
    match cmp {
        CmpOp::Ge => env.rel_bounds.add_lower(term, rhs),
        CmpOp::Gt => {
            if let Some(v) = rhs.checked_add(1) {
                env.rel_bounds.add_lower(term, v);
            }
        }
        CmpOp::Le => env.rel_bounds.add_upper(term, rhs),
        CmpOp::Lt => {
            if let Some(v) = rhs.checked_sub(1) {
                env.rel_bounds.add_upper(term, v);
            }
        }
        CmpOp::Eq => {
            env.rel_bounds.add_lower(term.clone(), rhs);
            env.rel_bounds.add_upper(term, rhs);
        }
        CmpOp::Ne => {
            if rhs == 0 {
                env.rel_bounds.add_nonzero(term);
            }
        }
    }
}

fn apply_term_cmp_term(env: &mut TypeEnv, lt: SymTerm, lo: i64, cmp: CmpOp, rt: SymTerm, ro: i64) {
    let Some(delta) = ro.checked_sub(lo) else {
        return;
    };
    match cmp {
        CmpOp::Lt => {
            if let Some(k) = delta.checked_sub(1) {
                env.rel_bounds.add_diff_le(lt, rt, k);
            }
        }
        CmpOp::Le => env.rel_bounds.add_diff_le(lt, rt, delta),
        CmpOp::Gt => {
            if let Some(k) = delta.checked_neg().and_then(|d| d.checked_sub(1)) {
                env.rel_bounds.add_diff_le(rt, lt, k);
            }
        }
        CmpOp::Ge => {
            if let Some(k) = delta.checked_neg() {
                env.rel_bounds.add_diff_le(rt, lt, k);
            }
        }
        CmpOp::Eq => env.rel_bounds.add_eq_offset(lt, rt, delta),
        CmpOp::Ne => {}
    }
}

/// Records length-preserving and affine bindings (`ys = xs.set(i, v)`,
/// `ys = xs.map(f)`, `ys = array_fill(n, v)`, `n = xs.len`, `j = i + c`)
/// and invalidates any rebound targets fail-closed.
pub(crate) fn record_bind_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[BindTarget],
    val_expr: ExprId,
    stmt_span: Span,
) {
    let mut defs = Vec::with_capacity(targets.len());
    for t in targets {
        if let BindTarget::Name(sym) = *t
            && let Some(d) = env.binder_def(sym, stmt_span)
        {
            env.rel_bounds.invalidate_def(d);
            defs.push(d);
        }
    }
    let [dst_def] = defs.as_slice() else {
        return;
    };
    record_single_bind_fact(env, inputs, *dst_def, val_expr);
}

fn record_single_bind_fact(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    dst_def: DefId,
    mut val_expr: ExprId,
) {
    while let Some(Expr::Annotated { expr, .. }) = inputs.ast.expr(val_expr) {
        val_expr = *expr;
    }
    let dst_path = PlacePath::var(dst_def);
    let dst_ty = env.effective_type(dst_def);
    let is_coll = dst_ty.is_some_and(|t| {
        let p = without_atoms(&mut env.arena, t);
        matches!(
            env.arena.get(p),
            Some(TypeNode::Array { .. } | TypeNode::Morphism { .. })
        )
    });
    let is_arr = dst_ty.is_some_and(|t| {
        let p = without_atoms(&mut env.arena, t);
        matches!(env.arena.get(p), Some(TypeNode::Array { .. }))
    });
    match inputs.ast.expr(val_expr) {
        Some(Expr::MethodCall {
            receiver, method, ..
        }) if is_coll
            && matches!(inputs.interner.resolve(*method), Some("set" | "map"))
            && let Some(src_path) = extract_place_path(inputs.ast, inputs.resolved, *receiver) =>
        {
            if inputs.interner.resolve(*method) == Some("map") {
                let src_is_dense = env.rel_bounds.is_dense_seq(&src_path)
                    || env.expr_types.get(receiver.0).is_some_and(|&t| {
                        let p = without_atoms(&mut env.arena, t);
                        matches!(env.arena.get(p), Some(TypeNode::Array { .. }))
                    });
                if src_is_dense {
                    env.rel_bounds.mark_dense_seq(dst_path.clone());
                }
            }
            env.rel_bounds
                .add_eq_offset(SymTerm::Len(dst_path), SymTerm::Len(src_path), 0);
        }
        Some(Expr::For {
            gens, guard: None, ..
        }) if is_arr
            && gens.len() == 1
            && let Some(src_path) =
                extract_place_path(inputs.ast, inputs.resolved, gens[0].iter) =>
        {
            env.rel_bounds
                .add_eq_offset(SymTerm::Len(dst_path), SymTerm::Len(src_path), 0);
        }
        Some(Expr::Call { callee, args })
            if is_arr
                && args.len() == 2
                && matches!(
                    inputs.ast.expr(*callee),
                    Some(Expr::Name(s)) if inputs.interner.resolve(*s) == Some("array_fill")
                )
                && let Some(n_expr) = args[0].value =>
        {
            record_array_fill_len(env, inputs, dst_path, n_expr);
        }
        _ => {
            if (is_arr || is_coll)
                && let Some(src_path) = extract_place_path(inputs.ast, inputs.resolved, val_expr)
                && (is_arr || env.rel_bounds.is_dense_seq(&src_path))
            {
                if !is_arr {
                    env.rel_bounds.mark_dense_seq(dst_path.clone());
                }
                env.rel_bounds
                    .add_eq_offset(SymTerm::Len(dst_path), SymTerm::Len(src_path), 0);
                return;
            }
            if let Some(c) = extract_const_i64(inputs.ast, inputs.interner, val_expr) {
                env.rel_bounds.add_lower(SymTerm::Var(dst_path.clone()), c);
                env.rel_bounds.add_upper(SymTerm::Var(dst_path), c);
            } else if let Some((src_term, off)) =
                extract_sym_term(inputs.ast, inputs.resolved, inputs.interner, val_expr)
            {
                env.rel_bounds
                    .add_eq_offset(SymTerm::Var(dst_path), src_term, off);
            }
        }
    }
}

fn record_array_fill_len(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    dst_path: PlacePath,
    n_expr: ExprId,
) {
    let dst_len = SymTerm::Len(dst_path);
    if let Some(c) = extract_const_i64(inputs.ast, inputs.interner, n_expr) {
        if c >= 0 {
            env.rel_bounds.add_lower(dst_len.clone(), c);
            env.rel_bounds.add_upper(dst_len, c);
        }
    } else if let Some((n_term, off)) =
        extract_sym_term(inputs.ast, inputs.resolved, inputs.interner, n_expr)
    {
        env.rel_bounds.add_eq_offset(dst_len, n_term, off);
    }
}
