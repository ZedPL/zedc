//! Batched multi-variable `CondTree` lowering for [`KernelLowerer`], matching
//! ZIR's `start_cond_tree_batch` so a loop `if`/`match` updating `k` carried
//! variables evaluates its branch body once (returning a `k`-tuple) rather than
//! `k` times (`O(N)` instead of `O(k^N)` on nested or recursive loops).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId};
use zed_span::Span;
use zed_syntax::ast::{Decl, Expr, ExprId, MatchArm, Stmt, StmtId};
use zed_zir::EdgeFact;

use crate::elab::ElabError;
use crate::elab::block_elab::destruct::{
    LoopBindProj, loop_bind_proj, project_kernel_loop_val, stmt_bind_parts, stmt_expr_part,
    wrap_ktree_bound,
};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_pat::{bind_kpat_syms, build_guarded_kmatch};
use crate::elab::lower_gen_branch::TreeMode;
use crate::elab::lower_gen_branch::deps::TreeDepCache;
use crate::elab::lower_gen_break::collect_expr_ident_syms;
use crate::elab::lower_gen_parse::{ParsedLoopBody, PrimedUpdateKind};
use crate::elab::lower_gen_plan::StepItem;
use crate::elab::lower_mut_method::gen_wire::{PrimedTreeTarget, mut_call_target_slot};
use crate::elab::unwrap_annotated;

use super::gen_loop::{kint, klet, kprim, kvar};
use super::gen_loop_step_ops::LoopDefs;
use super::gen_loop_tree::{
    bind_local_targets, enter_klocal_fn_scope, finish_klocal_fn, lower_ktree_expr,
};

/// Lowers one `CondTree(root)` primed update together with any immediately
/// following `CondTree(root)` updates for distinct carried variables in a
/// single pass, advancing `item_idx` across the consumed batch.
#[expect(
    clippy::too_many_arguments,
    reason = "batched kernel CondTree lowering threads ctx, parsed loop body, item slice, cursor, state, binds, and span"
)]
pub(super) fn eval_kcond_tree_batch(
    ctx: &mut KernelLowerer<'_>,
    parsed: &ParsedLoopBody,
    loop_defs: &LoopDefs,
    items: &[StepItem],
    item_idx: &mut usize,
    first_upd_idx: usize,
    root: ExprId,
    state: (&mut [SymId], &mut [bool]),
    binds: &mut Vec<(SymId, TermId)>,
    span: Span,
) -> Result<(), ElabError> {
    let (next_gv_syms, computed_primed) = state;
    let Some(first) = parsed.primed_updates.get(first_upd_idx) else {
        return Ok(());
    };
    let mut rvalue_syms = Vec::new();
    let mut rvalue_seen = FastHashSet::default();
    collect_expr_ident_syms(ctx.ast, &[root], &mut rvalue_syms, &mut rvalue_seen);

    let mut targets = vec![PrimedTreeTarget {
        base_sym: first.base_sym,
        primed_sym: first.primed_sym,
        fact: EdgeFact::unknown(),
    }];
    let mut batch_idxs = vec![first_upd_idx];
    let mut seen_gvs = FastHashSet::default();
    seen_gvs.insert(first.gv_idx);
    if !first.primed_sym.is_some_and(|ps| rvalue_seen.contains(&ps)) {
        while let Some(&StepItem::Primed(next_idx)) = items.get(*item_idx + 1) {
            let Some(next_upd) = parsed.primed_updates.get(next_idx) else {
                break;
            };
            if !matches!(next_upd.kind, PrimedUpdateKind::CondTree(r2) if r2 == root)
                || seen_gvs.contains(&next_upd.gv_idx)
                || next_upd
                    .primed_sym
                    .is_some_and(|ps| rvalue_seen.contains(&ps))
            {
                break;
            }
            *item_idx += 1;
            seen_gvs.insert(next_upd.gv_idx);
            batch_idxs.push(next_idx);
            targets.push(PrimedTreeTarget {
                base_sym: next_upd.base_sym,
                primed_sym: next_upd.primed_sym,
                fact: EdgeFact::unknown(),
            });
        }
    }

    if batch_idxs.len() == 1 {
        let carry = kvar(next_gv_syms[first.gv_idx], span, ctx);
        let mode = TreeMode::Primed { targets };
        let mut cache = TreeDepCache::default();
        let uterm = lower_ktree_expr(
            ctx,
            root,
            &mode,
            carry,
            &parsed.break_stmt_levels,
            &mut cache,
            first.span,
        )?;
        commit_kprimed(
            ctx,
            loop_defs,
            first,
            uterm,
            next_gv_syms,
            computed_primed,
            binds,
        );
        return Ok(());
    }

    let carries: Vec<TermId> = batch_idxs
        .iter()
        .map(|&uidx| kvar(next_gv_syms[parsed.primed_updates[uidx].gv_idx], span, ctx))
        .collect();
    let mode = TreeMode::Primed { targets };
    let mut cache = TreeDepCache::default();
    let tup_term = lower_ktree_batch_expr(
        ctx,
        root,
        &mode,
        &carries,
        &parsed.break_stmt_levels,
        &mut cache,
        first.span,
    )?;
    let batch_sym = ctx.fresh_sym();
    binds.push((batch_sym, tup_term));
    for (slot, &uidx) in batch_idxs.iter().enumerate() {
        let upd = &parsed.primed_updates[uidx];
        let bvar = kvar(batch_sym, upd.span, ctx);
        let idx_lit = kint(i64::try_from(slot).unwrap_or(0), upd.span, ctx);
        let proj = kprim(Prim::TupleGet, vec![bvar, idx_lit], upd.span, ctx);
        commit_kprimed(
            ctx,
            loop_defs,
            upd,
            proj,
            next_gv_syms,
            computed_primed,
            binds,
        );
    }
    Ok(())
}

fn commit_kprimed(
    ctx: &mut KernelLowerer<'_>,
    loop_defs: &LoopDefs,
    upd: &crate::elab::lower_gen_parse::PrimedUpdateStmt,
    uterm: TermId,
    next_gv_syms: &mut [SymId],
    computed_primed: &mut [bool],
    binds: &mut Vec<(SymId, TermId)>,
) {
    let ns = ctx.fresh_sym();
    binds.push((ns, uterm));
    next_gv_syms[upd.gv_idx] = ns;
    if let Some(flag) = computed_primed.get_mut(upd.gv_idx) {
        *flag = true;
    }
    if let Some(ps) = upd.primed_sym {
        ctx.bind_scope(ps, ns);
        if let Some(&pdef) = ctx.binder_defs.get(&(ps, upd.span)) {
            ctx.gen_state.rebind_def(pdef, ns);
        }
    }
    if let Some(Some((_, pdef))) = loop_defs.primed_gen_vars.get(upd.gv_idx) {
        ctx.gen_state.rebind_def(*pdef, ns);
    }
}

fn pack_tuple(ctx: &mut KernelLowerer<'_>, items: Vec<TermId>, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Tuple(items), span)
}

fn cur_var_terms(ctx: &mut KernelLowerer<'_>, syms: &[SymId], span: Span) -> Vec<TermId> {
    syms.iter().map(|&s| kvar(s, span, ctx)).collect()
}

fn lower_ktree_batch_expr(
    ctx: &mut KernelLowerer<'_>,
    mut eid: ExprId,
    mode: &TreeMode,
    carries: &[TermId],
    break_levels: &FastHashMap<StmtId, u32>,
    dep_cache: &mut TreeDepCache,
    span: Span,
) -> Result<TermId, ElabError> {
    while let Some(Expr::Annotated { expr, .. }) = ctx.ast.expr(eid) {
        eid = *expr;
    }
    if !dep_cache.is_active(ctx.ast, ctx.interner, mode, break_levels, eid) {
        return Ok(pack_tuple(ctx, carries.to_vec(), span));
    }
    let espan = ctx.ast.expr_span(eid).unwrap_or(span);
    match ctx.ast.expr(eid).cloned() {
        Some(Expr::Block { stmts, tail }) => lower_ktree_batch_block(
            ctx,
            eid,
            &stmts,
            tail,
            mode,
            carries,
            break_levels,
            dep_cache,
            espan,
        ),
        Some(Expr::If {
            cond,
            then_branch,
            else_branch,
        }) => {
            let cond_t = ctx.lower_expr_iter(cond)?;
            let then_t = lower_ktree_batch_expr(
                ctx,
                then_branch,
                mode,
                carries,
                break_levels,
                dep_cache,
                espan,
            )?;
            let else_t = match else_branch {
                Some(eb) => {
                    lower_ktree_batch_expr(ctx, eb, mode, carries, break_levels, dep_cache, espan)?
                }
                None => pack_tuple(ctx, carries.to_vec(), espan),
            };
            Ok(ctx.arena.alloc_spanned(
                Term::If {
                    cond: cond_t,
                    then_br: then_t,
                    else_br: else_t,
                },
                espan,
            ))
        }
        Some(Expr::Match { scrutinee, arms }) => lower_ktree_batch_match(
            ctx,
            scrutinee,
            &arms,
            mode,
            carries,
            break_levels,
            dep_cache,
            espan,
        ),
        Some(Expr::MutMethodCall { .. }) => {
            let mut out = carries.to_vec();
            if let Some(slot) = mut_call_target_slot(ctx.ast, mode, eid)
                && slot < out.len()
            {
                out[slot] = crate::elab::lower_mut_method::kernel::lower_kmut_method_update_term(
                    ctx, eid, espan,
                )?;
            }
            Ok(pack_tuple(ctx, out, espan))
        }
        _ => Ok(pack_tuple(ctx, carries.to_vec(), espan)),
    }
}

enum BatchOp {
    SetSlot(usize, TermId, Span),
    SetAll(TermId, Span),
    BindTargets(Vec<Option<SymId>>, TermId, Span),
}

#[expect(
    clippy::too_many_arguments,
    reason = "batched block lowering threads block AST, tree mode, carried terms, break levels, and dep cache"
)]
fn lower_ktree_batch_block(
    ctx: &mut KernelLowerer<'_>,
    block_eid: ExprId,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    mode: &TreeMode,
    carries: &[TermId],
    break_levels: &FastHashMap<StmtId, u32>,
    dep_cache: &mut TreeDepCache,
    span: Span,
) -> Result<TermId, ElabError> {
    let bplan = dep_cache.block_plan(ctx.ast, ctx.interner, mode, break_levels, block_eid);
    let mark = ctx.sym_undo.len();
    let cur_syms: Vec<SymId> = carries.iter().map(|_| ctx.fresh_sym()).collect();
    let mut ops: Vec<BatchOp> = Vec::new();
    for (idx, &sid) in stmts.iter().enumerate() {
        if !bplan.needed_stmt.get(idx).copied().unwrap_or(false) {
            continue;
        }
        let bneed = bplan.bind_needed.get(idx).copied().unwrap_or(false);
        let ract = bplan.rhs_active.get(idx).copied().unwrap_or(false);
        step_batch_stmt(
            ctx,
            sid,
            (bneed, ract),
            mode,
            &cur_syms,
            break_levels,
            dep_cache,
            span,
            &mut ops,
        )?;
    }
    let mut body = if bplan.tail_active
        && let Some(teid) = tail
    {
        let cvs = cur_var_terms(ctx, &cur_syms, span);
        lower_ktree_batch_expr(ctx, teid, mode, &cvs, break_levels, dep_cache, span)?
    } else {
        let cvs = cur_var_terms(ctx, &cur_syms, span);
        pack_tuple(ctx, cvs, span)
    };
    body = fold_batch_ops(ctx, &cur_syms, ops, body);
    ctx.rollback_scope(mark);
    for (&cs, &init_t) in cur_syms.iter().zip(carries).rev() {
        body = klet(cs, init_t, body, span, ctx);
    }
    Ok(body)
}

#[expect(
    clippy::too_many_arguments,
    reason = "single batched block-statement lowering handles bind, sub-expression, and local function decls"
)]
fn step_batch_stmt(
    ctx: &mut KernelLowerer<'_>,
    sid: StmtId,
    (bneed, ract): (bool, bool),
    mode: &TreeMode,
    cur_syms: &[SymId],
    break_levels: &FastHashMap<StmtId, u32>,
    dep_cache: &mut TreeDepCache,
    span: Span,
    ops: &mut Vec<BatchOp>,
) -> Result<(), ElabError> {
    let sspan = ctx.ast.stmt_span(sid).unwrap_or(span);
    if let Some((targets, value, meta, bspan)) = stmt_bind_parts(ctx.ast, sid) {
        let targets_vec = targets.to_vec();
        let mut hits: Vec<(usize, LoopBindProj)> = Vec::new();
        if let TreeMode::Primed { targets: ptargets } = mode {
            for (slot, pt) in ptargets.iter().enumerate() {
                if let Some(ps) = pt.primed_sym
                    && let Some(pidx) = targets_vec
                        .iter()
                        .position(|t| matches!(t, zed_syntax::ast::BindTarget::Name(s) if *s == ps))
                {
                    hits.push((slot, loop_bind_proj(&targets_vec, meta, pidx)));
                }
            }
        }
        if !hits.is_empty() || bneed {
            let vt = ctx.lower_expr_iter(value)?;
            if bneed {
                let bound = bind_local_targets(ctx, &targets_vec, bspan);
                ops.push(BatchOp::BindTargets(bound, vt, bspan));
            }
            if !hits.is_empty() {
                let val_sym = if hits.len() > 1 {
                    let s = ctx.fresh_sym();
                    ops.push(BatchOp::BindTargets(vec![Some(s)], vt, bspan));
                    Some(s)
                } else {
                    None
                };
                for (slot, proj) in hits {
                    let src = val_sym.map_or(vt, |s| kvar(s, bspan, ctx));
                    let pv = project_kernel_loop_val(ctx, src, proj, bspan);
                    ops.push(BatchOp::SetSlot(slot, pv, bspan));
                }
                return Ok(());
            }
        }
        if ract {
            let cvs = cur_var_terms(ctx, cur_syms, bspan);
            let sub_t =
                lower_ktree_batch_expr(ctx, value, mode, &cvs, break_levels, dep_cache, bspan)?;
            ops.push(BatchOp::SetAll(sub_t, bspan));
        }
        return Ok(());
    }
    if let Some(sub_eid) = stmt_expr_part(ctx.ast, sid) {
        let cvs = cur_var_terms(ctx, cur_syms, sspan);
        let sub_t =
            lower_ktree_batch_expr(ctx, sub_eid, mode, &cvs, break_levels, dep_cache, sspan)?;
        ops.push(BatchOp::SetAll(sub_t, sspan));
        return Ok(());
    }
    if let Some(Stmt::Decl(raw_did)) = ctx.ast.stmt(sid) {
        let did = unwrap_annotated(ctx.ast, *raw_did);
        if let (
            Some(Decl::Function {
                name, params, body, ..
            }),
            Some(def_id),
        ) = (ctx.ast.decl(did).cloned(), ctx.resolved.decl_def(did))
        {
            let (pmark, kparams) = enter_klocal_fn_scope(ctx, def_id, name, params, body, sspan);
            let bterm = ctx.lower_expr_iter(body)?;
            let (bound, lam, lspan) =
                finish_klocal_fn(ctx, def_id, name, pmark, kparams, bterm, sspan);
            ops.push(BatchOp::BindTargets(bound, lam, lspan));
        }
    }
    Ok(())
}

fn fold_batch_ops(
    ctx: &mut KernelLowerer<'_>,
    cur_syms: &[SymId],
    ops: Vec<BatchOp>,
    mut body: TermId,
) -> TermId {
    for op in ops.into_iter().rev() {
        body = match op {
            BatchOp::SetSlot(slot, vt, ospan) => klet(cur_syms[slot], vt, body, ospan, ctx),
            BatchOp::SetAll(tup_t, ospan) => {
                let tmp = ctx.fresh_sym();
                for (slot, &cs) in cur_syms.iter().enumerate().rev() {
                    let tv = kvar(tmp, ospan, ctx);
                    let idx_lit = kint(i64::try_from(slot).unwrap_or(0), ospan, ctx);
                    let elem = kprim(Prim::TupleGet, vec![tv, idx_lit], ospan, ctx);
                    body = klet(cs, elem, body, ospan, ctx);
                }
                klet(tmp, tup_t, body, ospan, ctx)
            }
            BatchOp::BindTargets(bound, vt, ospan) => {
                wrap_ktree_bound(ctx, &bound, vt, body, ospan)
            }
        };
    }
    body
}

#[expect(
    clippy::too_many_arguments,
    reason = "batched match tree lowering threads scrutinee, arms, tree mode, carried terms, and dep cache"
)]
fn lower_ktree_batch_match(
    ctx: &mut KernelLowerer<'_>,
    scrutinee: ExprId,
    arms: &[MatchArm],
    mode: &TreeMode,
    carries: &[TermId],
    break_levels: &FastHashMap<StmtId, u32>,
    dep_cache: &mut TreeDepCache,
    span: Span,
) -> Result<TermId, ElabError> {
    let scrut_t = ctx.lower_expr_iter(scrutinee)?;
    let scrut_ty = ctx
        .typed
        .expr_type(scrutinee)
        .unwrap_or(ctx.typed.arena.any);
    let scrut_s = ctx.fresh_sym();
    let mut lowered: Vec<(&MatchArm, Option<TermId>, TermId)> = Vec::with_capacity(arms.len());
    for arm in arms {
        let mark = ctx.sym_undo.len();
        bind_kpat_syms(ctx, arm.pat);
        let guard_opt = match arm.guard {
            Some(geid) => Some(ctx.lower_expr_iter(geid)?),
            None => None,
        };
        let body_t = lower_ktree_batch_expr(
            ctx,
            arm.body,
            mode,
            carries,
            break_levels,
            dep_cache,
            arm.span,
        )?;
        ctx.rollback_scope(mark);
        lowered.push((arm, guard_opt, body_t));
    }
    let fallback = pack_tuple(ctx, carries.to_vec(), span);
    let body = build_guarded_kmatch(ctx, scrut_s, scrut_ty, lowered, fallback)?;
    Ok(klet(scrut_s, scrut_t, body, span, ctx))
}
