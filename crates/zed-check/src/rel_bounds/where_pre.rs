//! Function `where` precondition assumption in callee bodies and fail-closed
//! verification at call sites for [`super::RelBoundsEnv`].

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::CmpOp;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BinOp, Expr, ExprId, Param, UnaryOp};

use crate::env::{FnSig, TypeEnv};
use crate::infer::CheckInputs;
use crate::narrow::{flip_cmp, negate_cmp};
use crate::narrow_union::binop_to_raw_cmp;
use crate::where_refine::E_WHERE_REFINEMENT_UNPROVED;

use super::extract::{extract_const_i64, extract_place_path, extract_sym_term};
use super::{SymTerm, env_lower_bound, env_upper_bound};

/// Recorded relational `where` precondition attached to a callable parameter.
#[derive(Clone, Debug)]
pub(crate) struct FnWherePrecond {
    pub(crate) pred_expr: ExprId,
}

/// Lowers a callable's return type with its parameters temporarily bound in scope
/// so trailing function-level `where` predicates (`-> Ret where ...`) typecheck cleanly.
pub fn lower_ret_type_with_params(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ret_ty_ast: zed_syntax::ast::TypeId,
    param_sigs: &[crate::env::ParamSig],
) -> zed_types::TypeId {
    let mark = env.begin_tx();
    for p in param_sigs {
        if let Some(pdef) = env.binder_def(p.name, p.span) {
            env.set_def_type(pdef, p.ty);
            env.bind_scope_sym(p.name, pdef);
        }
    }
    let lowered = crate::ty_lower::lower_type(
        env,
        inputs.ast,
        inputs.resolved,
        inputs.interner,
        ret_ty_ast,
    );
    env.rollback_branch_narrowings(mark);
    lowered
}

/// Collects trailing `where` predicates from a callable's parameter and return
/// annotations during signature registration (`infer_decl::collect_decl_signature`).
pub fn record_callable_where_preconds(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: DefId,
    params: &[Param],
    ret_ty: Option<zed_syntax::ast::TypeId>,
) {
    let mut preconds = Vec::new();
    for tid in params.iter().filter_map(|p| p.ty).chain(ret_ty) {
        let Some(refines) = inputs.ast.type_where_refines(tid) else {
            continue;
        };
        for wr in refines {
            if wr.binder.is_none() {
                preconds.push(FnWherePrecond { pred_expr: wr.pred });
            }
        }
    }
    if !preconds.is_empty() {
        env.rel_bounds.fn_where_preconds.insert(def_id, preconds);
    }
}

/// Assumes a callable's recorded `where` preconditions into `env.rel_bounds`
/// while checking the callee body.
pub fn assume_callable_where_clauses(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callee_def: Option<DefId>,
) {
    let Some(def_id) = callee_def else {
        return;
    };
    let Some(preconds) = env.rel_bounds.fn_where_preconds.get(&def_id).cloned() else {
        return;
    };
    for pre in preconds {
        super::extract::record_rel_cond_split(env, inputs, pre.pred_expr, true);
    }
}

/// Verifies every recorded relational `where` precondition on `callee_def` at a
/// call site, emitting [`E_WHERE_REFINEMENT_UNPROVED`] fail-closed if unproved.
pub(crate) fn check_call_where_preconds(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callee_def: DefId,
    sig: &FnSig,
    entries: &[(Option<SymId>, Option<ExprId>, Span)],
    assigned: &[Option<usize>],
    call_span: Span,
) {
    let Some(preconds) = env.rel_bounds.fn_where_preconds.get(&callee_def).cloned() else {
        return;
    };
    let mut arg_map: FastHashMap<SymId, ExprId> = FastHashMap::default();
    for (slot_idx, got) in assigned.iter().enumerate() {
        if let Some(arg_idx) = got
            && let Some(psig) = sig.params.get(slot_idx)
            && let Some((_, Some(arg_expr), _)) = entries.get(*arg_idx)
        {
            arg_map.insert(psig.name, *arg_expr);
        }
    }
    for pre in preconds {
        if !prove_subst_pred(env, inputs, pre.pred_expr, &arg_map, true) {
            env.push_diag(DiagDoc::error(
                E_WHERE_REFINEMENT_UNPROVED,
                call_span,
                "cannot statically prove relational `where` precondition at call site",
            ));
        }
    }
}

fn prove_subst_pred(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pred: ExprId,
    arg_map: &FastHashMap<SymId, ExprId>,
    truthy: bool,
) -> bool {
    let mut stack = vec![(pred, truthy)];
    while let Some((eid, pol)) = stack.pop() {
        let Some(expr) = inputs.ast.expr(eid) else {
            return false;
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
            Expr::Binary { op, lhs, rhs } => {
                if let Some(raw_cmp) = binop_to_raw_cmp(*op) {
                    let cmp = if pol { raw_cmp } else { negate_cmp(raw_cmp) };
                    if !prove_subst_cmp(env, inputs, cmp, *lhs, *rhs, arg_map) {
                        return false;
                    }
                } else {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

#[derive(Clone, Debug)]
enum SubstVal {
    Const(i64),
    Sym(SymTerm, i64),
}

fn subst_val(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    mut expr: ExprId,
    arg_map: &FastHashMap<SymId, ExprId>,
) -> Option<SubstVal> {
    let mut off: i64 = 0;
    loop {
        match inputs.ast.expr(expr)? {
            Expr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
            } => {
                if let Some(c) = extract_const_i64(inputs.ast, inputs.interner, *rhs) {
                    off = off.checked_add(c)?;
                    expr = *lhs;
                } else {
                    let c = extract_const_i64(inputs.ast, inputs.interner, *lhs)?;
                    off = off.checked_add(c)?;
                    expr = *rhs;
                }
            }
            Expr::Binary {
                op: BinOp::Sub,
                lhs,
                rhs,
            } => {
                let c = extract_const_i64(inputs.ast, inputs.interner, *rhs)?;
                off = off.checked_sub(c)?;
                expr = *lhs;
            }
            Expr::Field { receiver, field }
                if matches!(inputs.interner.resolve(*field), Some("len" | "count")) =>
            {
                let base_expr = resolve_subst_place_expr(inputs, *receiver, arg_map)?;
                return eval_len_subst(env, inputs, base_expr, off);
            }
            Expr::Name(sym) => {
                let actual = arg_map.get(sym).copied()?;
                return eval_scalar_subst(inputs, actual, off);
            }
            _ => {
                let c = extract_const_i64(inputs.ast, inputs.interner, expr)?;
                return Some(SubstVal::Const(c.checked_add(off)?));
            }
        }
    }
}

fn resolve_subst_place_expr(
    inputs: &CheckInputs<'_>,
    expr: ExprId,
    arg_map: &FastHashMap<SymId, ExprId>,
) -> Option<ExprId> {
    match inputs.ast.expr(expr)? {
        Expr::Name(sym) => arg_map.get(sym).copied(),
        _ => None,
    }
}

fn eval_len_subst(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    actual: ExprId,
    off: i64,
) -> Option<SubstVal> {
    if let Some(p) = extract_place_path(inputs.ast, inputs.resolved, actual) {
        return Some(SubstVal::Sym(SymTerm::Len(p), off));
    }
    if let Some(&ty) = env.expr_types.get(actual.0)
        && let (Some(lo), Some(hi)) = (
            super::type_array_len_lo(env, ty),
            super::type_array_len_hi(env, ty),
        )
        && lo == hi
    {
        return Some(SubstVal::Const(lo.checked_add(off)?));
    }
    None
}

fn eval_scalar_subst(inputs: &CheckInputs<'_>, actual: ExprId, off: i64) -> Option<SubstVal> {
    if let Some(c) = extract_const_i64(inputs.ast, inputs.interner, actual) {
        return Some(SubstVal::Const(c.checked_add(off)?));
    }
    let (term, a_off) = extract_sym_term(inputs.ast, inputs.resolved, inputs.interner, actual)?;
    Some(SubstVal::Sym(term, a_off.checked_add(off)?))
}

fn prove_subst_cmp(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    cmp: CmpOp,
    lhs: ExprId,
    rhs: ExprId,
    arg_map: &FastHashMap<SymId, ExprId>,
) -> bool {
    let (Some(lv), Some(rv)) = (
        subst_val(env, inputs, lhs, arg_map),
        subst_val(env, inputs, rhs, arg_map),
    ) else {
        return false;
    };
    match (lv, rv) {
        (SubstVal::Const(a), SubstVal::Const(b)) => match cmp {
            CmpOp::Eq => a == b,
            CmpOp::Ne => a != b,
            CmpOp::Lt => a < b,
            CmpOp::Le => a <= b,
            CmpOp::Gt => a > b,
            CmpOp::Ge => a >= b,
        },
        (SubstVal::Sym(t, off), SubstVal::Const(c)) => prove_term_cmp_const(env, &t, off, cmp, c),
        (SubstVal::Const(c), SubstVal::Sym(t, off)) => {
            prove_term_cmp_const(env, &t, off, flip_cmp(cmp), c)
        }
        (SubstVal::Sym(lt, lo), SubstVal::Sym(rt, ro)) => {
            prove_term_cmp_term(env, &lt, lo, cmp, &rt, ro)
        }
    }
}

fn prove_term_cmp_const(env: &TypeEnv, term: &SymTerm, off: i64, cmp: CmpOp, c: i64) -> bool {
    let Some(rhs) = c.checked_sub(off) else {
        return false;
    };
    match cmp {
        CmpOp::Ge => env_lower_bound(env, term).is_some_and(|lo| lo >= rhs),
        CmpOp::Gt => env_lower_bound(env, term).is_some_and(|lo| lo > rhs),
        CmpOp::Le => env_upper_bound(env, term).is_some_and(|hi| hi <= rhs),
        CmpOp::Lt => env_upper_bound(env, term).is_some_and(|hi| hi < rhs),
        CmpOp::Eq => {
            env_lower_bound(env, term) == Some(rhs) && env_upper_bound(env, term) == Some(rhs)
        }
        CmpOp::Ne => {
            if rhs == 0 {
                env.rel_bounds.proves_nonzero(term)
            } else {
                env_lower_bound(env, term).is_some_and(|lo| lo > rhs)
                    || env_upper_bound(env, term).is_some_and(|hi| hi < rhs)
            }
        }
    }
}

fn prove_term_cmp_term(
    env: &TypeEnv,
    lt: &SymTerm,
    lo: i64,
    cmp: CmpOp,
    rt: &SymTerm,
    ro: i64,
) -> bool {
    let Some(delta) = ro.checked_sub(lo) else {
        return false;
    };
    match cmp {
        CmpOp::Lt => delta
            .checked_sub(1)
            .is_some_and(|k| env.rel_bounds.diff_le_bound(lt, rt).is_some_and(|d| d <= k)),
        CmpOp::Le => env
            .rel_bounds
            .diff_le_bound(lt, rt)
            .is_some_and(|d| d <= delta),
        CmpOp::Gt => delta
            .checked_neg()
            .and_then(|d| d.checked_sub(1))
            .is_some_and(|k| env.rel_bounds.diff_le_bound(rt, lt).is_some_and(|d| d <= k)),
        CmpOp::Ge => delta
            .checked_neg()
            .is_some_and(|k| env.rel_bounds.diff_le_bound(rt, lt).is_some_and(|d| d <= k)),
        CmpOp::Eq => {
            let fwd = env
                .rel_bounds
                .diff_le_bound(lt, rt)
                .is_some_and(|d| d <= delta);
            let rev = delta
                .checked_neg()
                .is_some_and(|k| env.rel_bounds.diff_le_bound(rt, lt).is_some_and(|d| d <= k));
            fwd && rev
        }
        CmpOp::Ne => false,
    }
}
