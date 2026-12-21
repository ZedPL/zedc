//! ZIR custom-function reduction lowering for calculus-register `as`/`into`
//! clauses (`RemapReducerKind::CustomFn`, `>< f`), mirroring
//! [`crate::elab::lower_as_into_fold`] with indirect 2-arg closure calls.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_kernel::{FoldOp, FoldPolicy, Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, NodeId, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirType,
};

use super::kernel_bridge::KernelLowerer;
use crate::elab::lower_expr_step::ZirLowerer;

/// Base synthetic symbol prefix for custom remap fold helper functions.
const CUSTOM_FOLD_SYM_BASE: u32 = 0x7100_0000;
/// Bitmask for embedding `ExprId` into synthetic helper symbols.
const CUSTOM_FOLD_EID_MASK: u32 = 0x000F_FFFF;
/// Bit shift for embedding `ExprId` into synthetic helper symbols.
const CUSTOM_FOLD_EID_SHIFT: u32 = 8;

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

/// Emits an atom-guarded sequence of custom-reducer folds from the innermost
/// dropped map level outward, matching `Term::Fold { op: FoldOp::Func, identity: None }`.
#[expect(
    clippy::too_many_arguments,
    reason = "guarded custom fold emission threads lowerer, expr id, values, types, counts, facts, and span"
)]
pub(crate) fn emit_guarded_custom_folds(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    reindexed: ValueId,
    red_val: ValueId,
    level_key_tys: &[ZirType],
    out_count: usize,
    leaf_fact: &EdgeFact,
    out_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let parent = ctx.cur_region;
    let total_levels = level_key_tys.len();
    let sym_count: usize = ((out_count + 1)..=total_levels).sum();
    let base_sym = CUSTOM_FOLD_SYM_BASE | ((eid.0 & CUSTOM_FOLD_EID_MASK) << CUSTOM_FOLD_EID_SHIFT);
    let fold_syms: Vec<SymId> = (0..sym_count)
        .map(|i| SymId(base_sym.wrapping_add(u32::try_from(i).unwrap_or(0))))
        .collect();
    let red_fact = ctx
        .builder
        .module()
        .edge_fact(red_val)
        .cloned()
        .unwrap_or_else(EdgeFact::unknown);
    let is_atom = ctx.emit_prim(parent, PrimOp::IsAnyAtom, &[reindexed], bool_fact(), span);
    let (ok_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let folded = emit_custom_reduced_folds(
        ctx,
        ok_rid,
        reindexed,
        red_val,
        &red_fact,
        level_key_tys,
        (out_count, total_levels),
        leaf_fact,
        &fold_syms,
        span,
    );
    ctx.set_region_results(ok_rid, &[folded]);
    let (err_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(err_rid, &[reindexed]);
    ctx.emit_gamma(parent, is_atom, &[], &[ok_rid, err_rid], out_fact, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "nested custom fold emission threads lowerer, region, values, level types, counts, facts, helper names, and span"
)]
fn emit_custom_reduced_folds(
    ctx: &mut ZirLowerer<'_>,
    fn_rid: RegionId,
    mut cur_val: ValueId,
    red_val: ValueId,
    red_fact: &EdgeFact,
    level_key_tys: &[ZirType],
    (out_count, in_count): (usize, usize),
    leaf_fact: &EdgeFact,
    fold_syms: &[SymId],
    span: Span,
) -> ValueId {
    let mut sym_idx = 0usize;
    let fold_depths = if out_count < in_count {
        (out_count + 1)..=in_count
    } else {
        1..=1
    };
    for depth in fold_depths.rev() {
        let leaf_key = &level_key_tys[depth - 1];
        let mut inner_fid =
            emit_custom_fold_flat(ctx, fold_syms[sym_idx], leaf_key, leaf_fact, red_fact, span);
        sym_idx += 1;
        let mut in_sub_ty =
            ZirType::Map(Box::new(leaf_key.clone()), Box::new(leaf_fact.ty.clone()));
        let mut out_sub_ty = leaf_fact.ty.clone();
        for lvl in (0..(depth - 1)).rev() {
            let k_ty = &level_key_tys[lvl];
            inner_fid = emit_custom_fold_map_level(
                ctx,
                fold_syms[sym_idx],
                k_ty,
                (&in_sub_ty, &out_sub_ty, red_fact),
                inner_fid,
                span,
            );
            sym_idx += 1;
            in_sub_ty = ZirType::Map(Box::new(k_ty.clone()), Box::new(in_sub_ty));
            out_sub_ty = ZirType::Map(Box::new(k_ty.clone()), Box::new(out_sub_ty));
        }
        let step_fact = if depth == 1 {
            leaf_fact.clone()
        } else {
            EdgeFact::typed(out_sub_ty)
        };
        cur_val = ctx.emit_apply(
            fn_rid,
            ApplyTarget::Direct(inner_fid),
            &[cur_val, red_val],
            &step_fact,
            span,
        );
    }
    cur_val
}

fn emit_custom_fold_flat(
    ctx: &mut ZirLowerer<'_>,
    fn_sym: SymId,
    key_ty: &ZirType,
    leaf_fact: &EdgeFact,
    red_fact: &EdgeFact,
    span: Span,
) -> FuncId {
    let map_fact = EdgeFact::typed(ZirType::Map(
        Box::new(key_ty.clone()),
        Box::new(leaf_fact.ty.clone()),
    ));
    let arr_fact = EdgeFact::typed(ZirType::Array(Box::new(leaf_fact.ty.clone())));
    let (rid, params) = ctx.create_region(
        RegionKind::Function,
        &[ParamSpec::new(map_fact), ParamSpec::new(red_fact.clone())],
    );
    let vals = ctx.emit_prim(rid, PrimOp::MapValues, &[params[0]], arr_fact, span);
    let len = ctx.emit_prim(rid, PrimOp::ArrayLen, &[vals], int_fact(), span);
    let zero = ctx.emit_const(rid, ConstVal::Int(Int::zero()), int_fact(), span);
    let is_empty = ctx.emit_prim(rid, PrimOp::Eq, &[len, zero], bool_fact(), span);
    let non_empty_rid =
        build_non_empty_custom_branch(ctx, (vals, len, zero, params[1]), leaf_fact, span);
    let (empty_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let empty_sym = ctx.interner.get("empty").unwrap_or(SymId(0));
    let empty_val = ctx.emit_const(
        empty_rid,
        ConstVal::Atom(empty_sym),
        EdgeFact::typed(ZirType::Atom(Some(empty_sym))),
        span,
    );
    ctx.set_region_results(empty_rid, &[empty_val]);
    let out = ctx.emit_gamma(
        rid,
        is_empty,
        &[],
        &[non_empty_rid, empty_rid],
        leaf_fact,
        span,
    );
    ctx.set_region_results(rid, &[out]);
    ctx.add_function(fn_sym, rid, false, span)
}

fn build_non_empty_custom_branch(
    ctx: &mut ZirLowerer<'_>,
    (vals, len, zero, red_fn): (ValueId, ValueId, ValueId, ValueId),
    leaf_fact: &EdgeFact,
    span: Span,
) -> RegionId {
    let (non_empty_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let first = ctx.emit_prim(
        non_empty_rid,
        PrimOp::ArrayGet,
        &[vals, zero],
        leaf_fact.clone(),
        span,
    );
    let one = ctx.emit_const(non_empty_rid, ConstVal::Int(Int::one()), int_fact(), span);
    let has_more = ctx.emit_prim(non_empty_rid, PrimOp::Lt, &[one, len], bool_fact(), span);
    let (single_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(single_rid, &[first]);
    let loop_rid = build_custom_flat_loop(ctx, (vals, len, one, first, red_fn), leaf_fact, span);
    let val = ctx.emit_gamma(
        non_empty_rid,
        has_more,
        &[],
        &[single_rid, loop_rid],
        leaf_fact,
        span,
    );
    ctx.set_region_results(non_empty_rid, &[val]);
    non_empty_rid
}

fn build_custom_flat_loop(
    ctx: &mut ZirLowerer<'_>,
    (vals, len, one, first, red_fn): (ValueId, ValueId, ValueId, ValueId, ValueId),
    leaf_fact: &EdgeFact,
    span: Span,
) -> RegionId {
    let (loop_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (theta_rid, tparams) = ctx.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_fact()),
            ParamSpec::new(leaf_fact.clone()),
        ],
    );
    let elem = ctx.emit_prim(
        theta_rid,
        PrimOp::ArrayGet,
        &[vals, tparams[0]],
        leaf_fact.clone(),
        span,
    );
    let next_acc =
        emit_custom_combine_step(ctx, theta_rid, (red_fn, tparams[1], elem), leaf_fact, span);
    let next_i = ctx.emit_prim(theta_rid, PrimOp::Add, &[tparams[0], one], int_fact(), span);
    let cont = ctx.emit_prim(theta_rid, PrimOp::Lt, &[next_i, len], bool_fact(), span);
    ctx.set_region_results(theta_rid, &[cont, next_i, next_acc]);
    let theta_res = ctx.builder.emit_theta(
        loop_rid,
        theta_rid,
        &[one, first],
        &[int_fact(), leaf_fact.clone()],
        span,
    );
    let theta_outs = ctx.try_zir(theta_res, (NodeId(0), Vec::new())).1;
    let final_acc = theta_outs.get(1).copied().unwrap_or(first);
    ctx.set_region_results(loop_rid, &[final_acc]);
    loop_rid
}

fn emit_custom_combine_step(
    ctx: &mut ZirLowerer<'_>,
    theta_rid: RegionId,
    (red_fn, acc, elem): (ValueId, ValueId, ValueId),
    leaf_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    if !matches!(
        leaf_fact.ty,
        ZirType::Union(_) | ZirType::Unknown | ZirType::Atom(_)
    ) {
        return ctx.emit_apply(
            theta_rid,
            ApplyTarget::Indirect,
            &[red_fn, acc, elem],
            leaf_fact,
            span,
        );
    }
    let is_atom = ctx.emit_prim(theta_rid, PrimOp::IsAnyAtom, &[acc], bool_fact(), span);
    let (atom_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(atom_rid, &[acc]);
    let (call_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let called = ctx.emit_apply(
        call_rid,
        ApplyTarget::Indirect,
        &[red_fn, acc, elem],
        leaf_fact,
        span,
    );
    ctx.set_region_results(call_rid, &[called]);
    ctx.emit_gamma(
        theta_rid,
        is_atom,
        &[],
        &[call_rid, atom_rid],
        leaf_fact,
        span,
    )
}

fn emit_custom_fold_map_level(
    ctx: &mut ZirLowerer<'_>,
    fn_sym: SymId,
    k_ty: &ZirType,
    (in_sub_ty, out_sub_ty, red_fact): (&ZirType, &ZirType, &EdgeFact),
    inner_fid: FuncId,
    span: Span,
) -> FuncId {
    let in_map_fact = EdgeFact::typed(ZirType::Map(
        Box::new(k_ty.clone()),
        Box::new(in_sub_ty.clone()),
    ));
    let out_map_fact = EdgeFact::typed(ZirType::Map(
        Box::new(k_ty.clone()),
        Box::new(out_sub_ty.clone()),
    ));
    let keys_fact = EdgeFact::typed(ZirType::Array(Box::new(k_ty.clone())));
    let (rid, params) = ctx.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(in_map_fact),
            ParamSpec::new(red_fact.clone()),
        ],
    );
    let keys = ctx.emit_prim(rid, PrimOp::MapKeys, &[params[0]], keys_fact, span);
    let len = ctx.emit_prim(rid, PrimOp::ArrayLen, &[keys], int_fact(), span);
    let zero = ctx.emit_const(rid, ConstVal::Int(Int::zero()), int_fact(), span);
    let empty_map = ctx.emit_prim(rid, PrimOp::MapMake, &[], out_map_fact.clone(), span);
    let has_any = ctx.emit_prim(rid, PrimOp::Lt, &[zero, len], bool_fact(), span);
    let (empty_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(empty_rid, &[empty_map]);
    let loop_rid = build_custom_map_level_loop(
        ctx,
        [params[0], params[1], keys, len, zero, empty_map],
        (k_ty, in_sub_ty, out_sub_ty, &out_map_fact),
        inner_fid,
        span,
    );
    let out = ctx.emit_gamma(
        rid,
        has_any,
        &[],
        &[empty_rid, loop_rid],
        &out_map_fact,
        span,
    );
    ctx.set_region_results(rid, &[out]);
    ctx.add_function(fn_sym, rid, false, span)
}

fn build_custom_map_level_loop(
    ctx: &mut ZirLowerer<'_>,
    [in_map, red_fn, keys, len, zero, empty_map]: [ValueId; 6],
    (k_ty, in_sub_ty, out_sub_ty, out_map_fact): (&ZirType, &ZirType, &ZirType, &EdgeFact),
    inner_fid: FuncId,
    span: Span,
) -> RegionId {
    let (loop_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let one = ctx.emit_const(loop_rid, ConstVal::Int(Int::one()), int_fact(), span);
    let (theta_rid, tparams) = ctx.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_fact()),
            ParamSpec::new(out_map_fact.clone()),
        ],
    );
    let k = ctx.emit_prim(
        theta_rid,
        PrimOp::ArrayGet,
        &[keys, tparams[0]],
        EdgeFact::typed(k_ty.clone()),
        span,
    );
    let sub = ctx.emit_prim(
        theta_rid,
        PrimOp::MapGet,
        &[in_map, k],
        EdgeFact::typed(in_sub_ty.clone()),
        span,
    );
    let folded = ctx.emit_apply(
        theta_rid,
        ApplyTarget::Direct(inner_fid),
        &[sub, red_fn],
        &EdgeFact::typed(out_sub_ty.clone()),
        span,
    );
    let next_m = ctx.emit_prim(
        theta_rid,
        PrimOp::MapSet,
        &[tparams[1], k, folded],
        out_map_fact.clone(),
        span,
    );
    let next_i = ctx.emit_prim(theta_rid, PrimOp::Add, &[tparams[0], one], int_fact(), span);
    let cont = ctx.emit_prim(theta_rid, PrimOp::Lt, &[next_i, len], bool_fact(), span);
    ctx.set_region_results(theta_rid, &[cont, next_i, next_m]);
    let theta_res = ctx.builder.emit_theta(
        loop_rid,
        theta_rid,
        &[zero, empty_map],
        &[int_fact(), out_map_fact.clone()],
        span,
    );
    let theta_outs = ctx.try_zir(theta_res, (NodeId(0), Vec::new())).1;
    let built_map = theta_outs.get(1).copied().unwrap_or(empty_map);
    ctx.set_region_results(loop_rid, &[built_map]);
    loop_rid
}

/// Wraps a kernel remap body in nested `Term::Fold` nodes for a `CustomFn` reducer.
pub(super) fn wrap_custom_kernel_folds(
    ctx: &mut KernelLowerer<'_>,
    mut body: TermId,
    func: TermId,
    out_n: usize,
    total: usize,
    span: Span,
) -> TermId {
    for depth in ((out_n + 1)..=total).rev() {
        let fold = Term::Fold {
            source: body,
            op: FoldOp::Func {
                func,
                consumes_atoms: false,
            },
            identity: None,
            depth: u32::try_from(depth).unwrap_or(1),
            policy: FoldPolicy::Default,
        };
        body = ctx.arena.alloc_spanned(fold, span);
    }
    body
}

/// Assembles a kernel output key slice as a singleton, flat tuple, or `KeyPath`.
pub(super) fn assemble_kernel_key_slice(
    ctx: &mut KernelLowerer<'_>,
    parts: &[TermId],
    is_flat_tuple_out: bool,
    span: Span,
) -> TermId {
    if let [only] = parts {
        return *only;
    }
    let term = if is_flat_tuple_out {
        Term::Tuple(parts.to_vec())
    } else {
        Term::KeyPath(parts.to_vec())
    };
    ctx.arena.alloc_spanned(term, span)
}

/// Allocates a `TupleGet` or `PathGet` indexing `sym` by `idx`.
pub(super) fn alloc_indexed_get(
    ctx: &mut KernelLowerer<'_>,
    prim: Prim,
    sym: SymId,
    idx: usize,
    span: Span,
) -> TermId {
    let target = ctx.arena.alloc_spanned(Term::Var(sym), span);
    let idx_lit = ctx.arena.alloc_spanned(
        Term::Lit(Value::Int(Int::from(
            i64::try_from(idx).unwrap_or(i64::MAX),
        ))),
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Prim {
            prim,
            args: vec![target, idx_lit],
        },
        span,
    )
}
