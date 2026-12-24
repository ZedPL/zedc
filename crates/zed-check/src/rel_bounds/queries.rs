//! High-level totality query hooks connecting [`super::RelBoundsEnv`] to
//! indexing, `.get`, `.set`, `.pop`, map lookups, and integer division.

#![forbid(unsafe_code)]

use zed_domains::{Bound, IntDomain};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::ResolvedUnit;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId};
use zed_types::{LookupOutcome, TypeId, TypeNode, classify_lookup, is_disjoint, without_atoms};

use crate::coll_ops::CollectionOp;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::SymTerm;
use super::extract::{
    extract_const_i64, extract_place_path, extract_place_path_with_scope, extract_sym_term,
    extract_sym_term_with_scope,
};

/// Computes the best known constant lower bound for `term` using both
/// `env.rel_bounds` and `env`'s scalar/array-length type domains.
#[must_use]
pub(crate) fn env_lower_bound(env: &TypeEnv, term: &SymTerm) -> Option<i64> {
    let mut lo = env.rel_bounds.lower_bound(term);
    if let SymTerm::Var(p) = term
        && p.fields.is_empty()
        && let Some(ty) = env.effective_type(p.root)
        && let Some(dom_lo) = type_int_lo(env, ty)
    {
        lo = Some(lo.map_or(dom_lo, |v| v.max(dom_lo)));
    }
    if let SymTerm::Len(p) = term
        && p.fields.is_empty()
        && let Some(ty) = env.effective_type(p.root)
        && let Some(len_lo) = type_array_len_lo(env, ty)
    {
        lo = Some(lo.map_or(len_lo, |v| v.max(len_lo)));
    }
    if let SymTerm::Sum(a, b) = term
        && let (Some(la), Some(lb)) = (
            env_lower_bound(env, &SymTerm::Var(a.clone())),
            env_lower_bound(env, &SymTerm::Var(b.clone())),
        )
        && let Some(sum_lo) = la.checked_add(lb)
    {
        lo = Some(lo.map_or(sum_lo, |v| v.max(sum_lo)));
    }
    lo
}

/// Computes the best known constant upper bound for `term` using both
/// `env.rel_bounds` and `env`'s scalar/array-length type domains.
#[must_use]
pub(crate) fn env_upper_bound(env: &TypeEnv, term: &SymTerm) -> Option<i64> {
    let mut hi = env.rel_bounds.upper_bound(term);
    if let SymTerm::Var(p) = term
        && p.fields.is_empty()
        && let Some(ty) = env.effective_type(p.root)
        && let Some(dom_hi) = type_int_hi(env, ty)
    {
        hi = Some(hi.map_or(dom_hi, |v| v.min(dom_hi)));
    }
    if let SymTerm::Len(p) = term
        && p.fields.is_empty()
        && let Some(ty) = env.effective_type(p.root)
        && let Some(len_hi) = type_array_len_hi(env, ty)
    {
        hi = Some(hi.map_or(len_hi, |v| v.min(len_hi)));
    }
    if let SymTerm::Sum(a, b) = term
        && let (Some(ha), Some(hb)) = (
            env_upper_bound(env, &SymTerm::Var(a.clone())),
            env_upper_bound(env, &SymTerm::Var(b.clone())),
        )
        && let Some(sum_hi) = ha.checked_add(hb)
    {
        hi = Some(hi.map_or(sum_hi, |v| v.min(sum_hi)));
    }
    hi
}

fn domain_bound(dom: &IntDomain, is_lo: bool) -> Option<i64> {
    let b = if is_lo {
        dom.interval().lo()?
    } else {
        dom.interval().hi()?
    };
    match b {
        Bound::Finite(n) => n.to_i64(),
        _ => None,
    }
}

pub(crate) fn type_int_lo(env: &TypeEnv, ty: TypeId) -> Option<i64> {
    domain_bound(&crate::ops_num::extract_int_domain(&env.arena, ty)?, true)
}

pub(crate) fn type_int_hi(env: &TypeEnv, ty: TypeId) -> Option<i64> {
    domain_bound(&crate::ops_num::extract_int_domain(&env.arena, ty)?, false)
}

pub(crate) fn type_array_len_lo(env: &TypeEnv, ty: TypeId) -> Option<i64> {
    let Some(TypeNode::Array { len: Some(d), .. }) = env.arena.get(ty) else {
        return None;
    };
    domain_bound(d, true)
}

pub(crate) fn type_array_len_hi(env: &TypeEnv, ty: TypeId) -> Option<i64> {
    let Some(TypeNode::Array { len: Some(d), .. }) = env.arena.get(ty) else {
        return None;
    };
    domain_bound(d, false)
}

fn proves_term_index_in_bounds(
    env: &TypeEnv,
    ast: &AstArena,
    resolved: Option<&ResolvedUnit>,
    interner: &Interner,
    bound_term: &SymTerm,
    idx_expr: ExprId,
) -> bool {
    if let Some(c) = extract_const_i64(ast, interner, idx_expr) {
        return c >= 0 && env_lower_bound(env, bound_term).is_some_and(|lo| c < lo);
    }
    let Some((idx_term, off)) =
        extract_sym_term_with_scope(ast, resolved, interner, Some(env), idx_expr)
    else {
        return false;
    };
    let Some(need_lo) = 0_i64.checked_sub(off) else {
        return false;
    };
    if !env_lower_bound(env, &idx_term).is_some_and(|lo| lo >= need_lo) {
        return false;
    }
    let Some(need_diff) = (-1_i64).checked_sub(off) else {
        return false;
    };
    if env
        .rel_bounds
        .diff_le_bound(&idx_term, bound_term)
        .is_some_and(|d| d <= need_diff)
    {
        return true;
    }
    if let (Some(idx_hi), Some(len_lo)) = (
        env_upper_bound(env, &idx_term),
        env_lower_bound(env, bound_term),
    ) && let Some(actual_hi) = idx_hi.checked_add(off)
    {
        return actual_hi < len_lo;
    }
    false
}

/// Returns `true` iff `0 <= idx_expr < recv_expr.len` is statically proved.
#[must_use]
pub(crate) fn proves_index_in_bounds(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    recv_expr: ExprId,
    idx_expr: ExprId,
) -> bool {
    let Some(recv_path) = extract_place_path(inputs.ast, inputs.resolved, recv_expr) else {
        return false;
    };
    proves_term_index_in_bounds(
        env,
        inputs.ast,
        Some(inputs.resolved),
        inputs.interner,
        &SymTerm::Len(recv_path),
        idx_expr,
    )
}

/// Hook for `coll_str::check_str_indexed`: proves `s.char_at(i)` total iff
/// `0 <= i < s.len`, and `s.byte_at(i)` total iff `0 <= i < s.byte_len` (or
/// `0 <= i < s.len`, since UTF-8 satisfies `s.len <= s.byte_len`).
#[must_use]
pub(crate) fn proves_str_call_in_bounds(
    env: &TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    call_id: ExprId,
    by_char: bool,
) -> bool {
    let Some(Expr::MethodCall { receiver, args, .. }) = ast.expr(call_id) else {
        return false;
    };
    let Some(idx_expr) = args.first().and_then(|a| a.value) else {
        return false;
    };
    let Some(recv_path) = extract_place_path_with_scope(ast, None, Some(env), *receiver) else {
        return false;
    };
    if by_char {
        proves_term_index_in_bounds(env, ast, None, interner, &SymTerm::Len(recv_path), idx_expr)
    } else {
        proves_term_index_in_bounds(
            env,
            ast,
            None,
            interner,
            &SymTerm::ByteLen(recv_path.clone()),
            idx_expr,
        ) || proves_term_index_in_bounds(
            env,
            ast,
            None,
            interner,
            &SymTerm::Len(recv_path),
            idx_expr,
        )
    }
}

/// Hook for `coll_ops::check_index_op`: attempts to prove `recv[idx]` is `Total`.
pub(crate) fn try_prove_index_total(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    cop: CollectionOp,
    pure_r: TypeId,
) -> Option<LookupOutcome> {
    let Some(Expr::Index { receiver, index }) = inputs.ast.expr(id) else {
        return None;
    };
    match cop {
        CollectionOp::ArrayGet | CollectionOp::BytesGet => {
            if !proves_index_in_bounds(env, inputs, *receiver, *index) {
                return None;
            }
            let val_ty = match env.arena.get(pure_r) {
                Some(TypeNode::Array { elem, .. }) => *elem,
                Some(TypeNode::Bytes) => env
                    .arena
                    .int_interval(zed_domains::Interval::from_i64(0, 255)),
                _ => return None,
            };
            Some(LookupOutcome::Total(val_ty))
        }
        CollectionOp::MapGet => {
            let map_path = extract_place_path(inputs.ast, inputs.resolved, *receiver)?;
            let contained = extract_place_path(inputs.ast, inputs.resolved, *index)
                .is_some_and(|kp| env.rel_bounds.proves_map_contains(&map_path, &kp));
            let in_bounds_seq = !contained
                && env.rel_bounds.is_dense_seq(&map_path)
                && proves_index_in_bounds(env, inputs, *receiver, *index);
            if !contained && !in_bounds_seq {
                return None;
            }
            let val_ty = match env.arena.get(pure_r) {
                Some(TypeNode::Morphism { val, .. } | TypeNode::BiMap { val, .. }) => *val,
                _ => return None,
            };
            Some(LookupOutcome::Total(val_ty))
        }
        _ => None,
    }
}

/// Hook for `coll_methods::check_array_method` (`.get(i)`).
pub(crate) fn check_array_get_outcome(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    elem: TypeId,
    len: Option<IntDomain>,
    idx_p: TypeId,
) -> TypeId {
    if let Some((recv_e, arg0_e)) = method_recv_and_arg0(inputs, call_id)
        && proves_index_in_bounds(env, inputs, recv_e, arg0_e)
    {
        return elem;
    }
    let orig = match len {
        Some(d) => env.arena.array_len(elem, d),
        None => env.arena.array(elem),
    };
    match classify_lookup(&mut env.arena, orig, idx_p) {
        LookupOutcome::Total(v) => v,
        _ => env.arena.union([elem, env.out_of_bounds_ty]),
    }
}

/// Hook for `coll_methods::check_array_method` (`.set(i, v)`).
pub(crate) fn check_array_set_outcome(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    elem: TypeId,
    len: Option<IntDomain>,
    idx_p: TypeId,
    arr_ty: TypeId,
) -> TypeId {
    if let Some((recv_e, arg0_e)) = method_recv_and_arg0(inputs, call_id)
        && proves_index_in_bounds(env, inputs, recv_e, arg0_e)
    {
        return arr_ty;
    }
    let orig = match len {
        Some(d) => env.arena.array_len(elem, d),
        None => env.arena.array(elem),
    };
    match classify_lookup(&mut env.arena, orig, idx_p) {
        LookupOutcome::Total(_) => arr_ty,
        _ => env.arena.union([arr_ty, env.out_of_bounds_ty]),
    }
}

/// Hook for `coll_methods::check_array_method` (`.pop()`): returns `true` when
/// receiver is statically proved non-empty (`len >= 1`).
#[must_use]
pub(crate) fn proves_call_recv_nonempty(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    len: Option<&IntDomain>,
) -> bool {
    if len.is_some_and(|d| matches!(d.interval().lo(), Some(Bound::Finite(n)) if *n >= Int::one()))
    {
        return true;
    }
    let Some(recv_e) = method_recv(inputs, call_id) else {
        return false;
    };
    let Some(path) = extract_place_path(inputs.ast, inputs.resolved, recv_e) else {
        return false;
    };
    env_lower_bound(env, &SymTerm::Len(path)).is_some_and(|lo| lo >= 1)
}

/// Hook for `coll_methods::check_map_get`: returns `true` when `k in m` is proved.
#[must_use]
pub(crate) fn proves_call_map_contains(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
) -> bool {
    let Some((recv_e, arg0_e)) = method_recv_and_arg0(inputs, call_id) else {
        return false;
    };
    let Some(map_path) = extract_place_path(inputs.ast, inputs.resolved, recv_e) else {
        return false;
    };
    let Some(key_path) = extract_place_path(inputs.ast, inputs.resolved, arg0_e) else {
        return false;
    };
    env.rel_bounds.proves_map_contains(&map_path, &key_path)
}

/// Hook for `infer::step_finish_op`: strips `#divByZero` when `rel_bounds`
/// proves the divisor is nonzero (for `/` / `div`) or positive (for `mod`).
pub(crate) fn refine_div_result(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    op: BinOp,
    res_ty: TypeId,
) -> TypeId {
    if !matches!(op, BinOp::Div | BinOp::IntDiv | BinOp::Mod) {
        return res_ty;
    }
    let Some(Expr::Binary { rhs, .. }) = inputs.ast.expr(id) else {
        return res_ty;
    };
    if !proves_divisor_safe(env, inputs, *rhs, op == BinOp::Mod) {
        return res_ty;
    }
    env.div_origins.remove(&id.0);
    env.arena.diff(res_ty, env.div_by_zero_ty)
}

fn proves_divisor_safe(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    rhs: ExprId,
    require_pos: bool,
) -> bool {
    if let Some(c) = extract_const_i64(inputs.ast, inputs.interner, rhs) {
        return if require_pos { c >= 1 } else { c != 0 };
    }
    let Some((term, off)) = extract_sym_term(inputs.ast, inputs.resolved, inputs.interner, rhs)
    else {
        return false;
    };
    if require_pos {
        return off
            .checked_neg()
            .and_then(|n| n.checked_add(1))
            .is_some_and(|need| env_lower_bound(env, &term).is_some_and(|lo| lo >= need));
    }
    if off == 0 && env.rel_bounds.proves_nonzero(&term) {
        return true;
    }
    if let Some(lo) = env_lower_bound(env, &term)
        && lo.checked_add(off).is_some_and(|v| v >= 1)
    {
        return true;
    }
    if let Some(hi) = env_upper_bound(env, &term)
        && hi.checked_add(off).is_some_and(|v| v <= -1)
    {
        return true;
    }
    if off == 0
        && let SymTerm::Var(p) = &term
        && p.fields.is_empty()
        && let Some(ty) = env.effective_type(p.root)
    {
        let pure = without_atoms(&mut env.arena, ty);
        let zero = env.arena.int_singleton(Int::zero());
        return is_disjoint(&env.arena, pure, zero).unwrap_or(false);
    }
    false
}

fn method_recv(inputs: &CheckInputs<'_>, call_id: ExprId) -> Option<ExprId> {
    match inputs.ast.expr(call_id)? {
        Expr::MethodCall { receiver, .. } => Some(*receiver),
        _ => None,
    }
}

fn method_recv_and_arg0(inputs: &CheckInputs<'_>, call_id: ExprId) -> Option<(ExprId, ExprId)> {
    match inputs.ast.expr(call_id)? {
        Expr::MethodCall { receiver, args, .. } => Some((*receiver, args.first()?.value?)),
        _ => None,
    }
}

/// Unified checker for `Array.{get, pop, set}` delegating to relational bounds.
#[expect(
    clippy::too_many_arguments,
    reason = "array method hook threads env, inputs, call_id, method name, elem/len, args, and span"
)]
pub(crate) fn check_array_elem_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    name: &str,
    elem: TypeId,
    len: Option<IntDomain>,
    args: &[crate::calls::ResolvedCallArg],
    span: zed_span::Span,
) -> Option<(Vec<TypeId>, TypeId)> {
    let interner = inputs.interner;
    match name {
        "get" => {
            if !crate::coll_seq::expect_arity(env, name, 1, args.len(), span) {
                return Some((Vec::new(), env.arena.union([elem, env.out_of_bounds_ty])));
            }
            let (atoms, idx_p) = crate::coll_seq::split_arg(env, args[0].ty);
            crate::coll_seq::require_int(env, interner, "get", idx_p, args[0].span);
            env.coll_ops.insert(call_id, CollectionOp::ArrayGet);
            let res = check_array_get_outcome(env, inputs, call_id, elem, len, idx_p);
            Some((atoms, res))
        }
        "pop" => {
            let _ = crate::coll_seq::expect_arity(env, name, 0, args.len(), span);
            env.coll_ops.insert(call_id, CollectionOp::ArrayPop);
            let rest_ty = env.arena.array(elem);
            let pair = env.arena.tuple([rest_ty, elem]);
            let total = proves_call_recv_nonempty(env, inputs, call_id, len.as_ref());
            let res = if total {
                pair
            } else {
                env.arena.union([pair, env.empty_ty])
            };
            Some((Vec::new(), res))
        }
        "set" => {
            if !crate::coll_seq::expect_arity(env, name, 2, args.len(), span) {
                return Some((Vec::new(), env.arena.array(elem)));
            }
            let (atoms, idx_p) = crate::coll_seq::split_arg(env, args[0].ty);
            crate::coll_seq::require_int(env, interner, "set", idx_p, args[0].span);
            let next_elem = env.arena.union([elem, args[1].ty]);
            let arr_ty = match len.clone() {
                Some(d) => env.arena.array_len(next_elem, d),
                None => env.arena.array(next_elem),
            };
            let res = check_array_set_outcome(env, inputs, call_id, elem, len, idx_p, arr_ty);
            env.coll_ops.insert(call_id, CollectionOp::ArraySet);
            Some((atoms, res))
        }
        _ => None,
    }
}
