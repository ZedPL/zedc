//! `ElseHandle(ArrayGet)` 128-bit SIMD vector load matching, guarded `BoxedWord`
//! index unboxing, and cold scalar `emit_else_handle` fallback (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, Value, types};
use cranelift_module::Module;
use zed_zir::{NodeId, NodeKind, PrimOp, RcOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_coll::emit_array_get_slow;
use crate::ssa_flat_vec::guard_step;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};

use super::ScheduledPack;
use super::seed::{IndexBase, classify_index_ctx};

const MAX_ELSE_CONST_OFFSET: i64 = 1024;

/// Matched `ElseHandle(ArrayGet)` vector load candidate metadata.
pub(super) struct ElseLoadMatch {
    pub(super) arr_vid: ValueId,
    pub(super) base: IndexBase,
    pub(super) off: i64,
    pub(super) elide_bounds: bool,
    pub(super) outer_deps: Vec<ValueId>,
}

/// Resolves a region param or `LoadParam` inside `body` to its outer `ElseHandle` input.
pub(super) fn resolve_in_else(
    zir: &ZirModule,
    body_ctx: Option<(RegionId, &[ValueId])>,
    vid: ValueId,
) -> ValueId {
    let (Some((body, else_ins)), Some(vd)) = (body_ctx, zir.values.get(vid)) else {
        return vid;
    };
    let idx = match vd.origin {
        ValueOrigin::RegionParam { region, index } if region == body => Some(index),
        ValueOrigin::NodeOutput { node, .. } if vd.region == body => {
            match zir.nodes.get(node).map(|n| n.kind) {
                Some(NodeKind::LoadParam { index }) => Some(index),
                _ => None,
            }
        }
        _ => None,
    };
    idx.and_then(|i| else_ins.get(i as usize).copied())
        .unwrap_or(vid)
}

fn post_rc_local_only<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    nid: NodeId,
    local_vals: &[ValueId],
) -> bool {
    mctx.rc.node(nid).is_none_or(|rc| {
        rc.pre.is_empty()
            && rc
                .post
                .iter()
                .all(|op| matches!(op, RcOp::Drop(val) if local_vals.contains(val)))
    })
}

pub(super) fn is_int_idx_repr(repr: ValRepr) -> bool {
    matches!(repr, ValRepr::UnboxedI64 | ValRepr::BoxedWord)
}

pub(super) fn is_int_base_ok<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    base: IndexBase,
    off: i64,
    exclude_body: Option<RegionId>,
) -> bool {
    let ok = |v| {
        is_int_idx_repr(mctx.opt.repr(v))
            && exclude_body.is_none_or(|b| mctx.zir.values.get(v).is_some_and(|vd| vd.region != b))
    };
    match base {
        IndexBase::Const => off >= 0,
        IndexBase::Rel(v) => ok(v),
        IndexBase::Sum(a, b) => ok(a) && ok(b),
    }
}

fn is_pure_else_index_prefix<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    pn: NodeId,
    local_vals: &[ValueId],
) -> bool {
    if mctx.share.has_node_promotions(pn) || !post_rc_local_only(mctx, pn, local_vals) {
        return false;
    }
    let nopt = mctx.opt.node(pn);
    if nopt.is_dead || nopt.cse_alias.is_some() || nopt.const_fold.is_some() {
        return true;
    }
    matches!(
        mctx.zir.nodes.get(pn).map(|n| n.kind),
        Some(
            NodeKind::Const(_)
                | NodeKind::LoadParam { .. }
                | NodeKind::Prim(PrimOp::Add | PrimOp::Sub)
        )
    )
}

fn validate_else_prefix<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    prefix: &[NodeId],
) -> Option<Vec<ValueId>> {
    let mut local_vals = Vec::new();
    for &pn in prefix {
        if !is_pure_else_index_prefix(mctx, pn, &local_vals) {
            return None;
        }
        if let Some(pouts) = mctx.zir.node_outputs(pn) {
            local_vals.extend_from_slice(pouts);
        }
    }
    Some(local_vals)
}

fn collect_else_outer_deps<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    nid: NodeId,
    body: RegionId,
    else_ins: &[ValueId],
    arr_vid: ValueId,
    base: IndexBase,
) -> Vec<ValueId> {
    let mut deps = else_ins.to_vec();
    let mut push_dep = |v: ValueId| {
        if !deps.contains(&v) {
            deps.push(v);
        }
    };
    push_dep(arr_vid);
    match base {
        IndexBase::Const => {}
        IndexBase::Rel(v) => push_dep(v),
        IndexBase::Sum(a, b) => {
            push_dep(a);
            push_dep(b);
        }
    }
    super::plan::visit_node_uses(mctx.zir, mctx.opt, nid, |v| {
        if mctx.zir.values.get(v).is_some_and(|vd| vd.region != body) {
            push_dep(v);
        }
    });
    deps
}

/// Matches an `ElseHandle` whose body is a pure scalar index prefix ending in `ArrayGet`.
pub(super) fn match_else_array_get<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    nid: NodeId,
) -> Option<ElseLoadMatch> {
    let NodeKind::ElseHandle { body, .. } = mctx.zir.nodes.get(nid)?.kind else {
        return None;
    };
    let (Some(reg), Some(rplan), Some(else_ins)) = (
        mctx.zir.regions.get(body),
        mctx.rc.region(body),
        mctx.zir.node_inputs(nid),
    ) else {
        return None;
    };
    if reg.results.len() != 1
        || !mctx.rc.region_refills(body).is_empty()
        || !rplan.entry_ops.is_empty()
        || !rplan.exit_ops.is_empty()
        || mctx.share.has_node_promotions(nid)
        || mctx.share.has_region_exit_promotions(body)
    {
        return None;
    }
    let (&last_nid, prefix) = rplan.node_order.split_last()?;
    if mctx.zir.nodes.get(last_nid).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::ArrayGet)) {
        return None;
    }
    let local_vals = validate_else_prefix(mctx, prefix)?;
    let lopt = mctx.opt.node(last_nid);
    let (Some(&[arr_in, idx_in]), Some(&[last_out])) = (
        mctx.zir.node_inputs(last_nid),
        mctx.zir.node_outputs(last_nid),
    ) else {
        return None;
    };
    if last_out != reg.results[0]
        || lopt.is_dead
        || lopt.cse_alias.is_some()
        || lopt.const_fold.is_some()
        || mctx.share.has_node_promotions(last_nid)
        || !post_rc_local_only(mctx, last_nid, &local_vals)
        || !is_int_idx_repr(mctx.opt.repr(idx_in))
    {
        return None;
    }
    let arr_vid = resolve_in_else(mctx.zir, Some((body, else_ins)), arr_in);
    let is_outer = |v| mctx.zir.values.get(v).is_some_and(|vd| vd.region != body);
    if !is_outer(arr_vid) {
        return None;
    }
    let (base, off) = classify_index_ctx(mctx.zir, Some((body, else_ins)), idx_in);
    if !is_int_base_ok(mctx, base, off, Some(body)) || off.saturating_abs() > MAX_ELSE_CONST_OFFSET
    {
        return None;
    }
    let outer_deps = collect_else_outer_deps(mctx, nid, body, else_ins, arr_vid, base);
    Some(ElseLoadMatch {
        arr_vid,
        base,
        off,
        elide_bounds: lopt.elide_bounds,
        outer_deps,
    })
}

fn unbox_i64_guarded<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
    slow_blk: Option<Block>,
) -> Option<Value> {
    match fl.val(vid) {
        SsaVal::I64(v) => Some(v),
        SsaVal::Word(t, p) => {
            let sb = slow_blk?;
            let ok = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, t, zed_rt::tag::INT as i64);
            guard_step(&mut fl.builder, ok, sb);
            Some(p)
        }
        _ => None,
    }
}

/// Computes the SSA `I64` register for `(base, off)` in the outer region.
/// When `slow_blk` is `None`, succeeds only if no runtime tag or overflow guard is needed.
pub(super) fn emit_index_base_ssa<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    base: IndexBase,
    off: i64,
    slow_blk: Option<Block>,
) -> Option<Value> {
    let v = match base {
        IndexBase::Const => return Some(fl.builder.ins().iconst(types::I64, off)),
        IndexBase::Rel(vid) => unbox_i64_guarded(fl, vid, slow_blk)?,
        IndexBase::Sum(a, b) => {
            let ra = unbox_i64_guarded(fl, a, slow_blk)?;
            let rb = unbox_i64_guarded(fl, b, slow_blk)?;
            let sb = slow_blk?;
            let (sum, of) = fl.builder.ins().sadd_overflow(ra, rb);
            let ok = fl.builder.ins().icmp_imm_s(IntCC::Equal, of, 0);
            guard_step(&mut fl.builder, ok, sb);
            sum
        }
    };
    Some(if off == 0 {
        v
    } else {
        fl.builder.ins().iadd_imm_s(v, off)
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "cold vector-load fallback helper"
)]
fn emit_one_load_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    nid: Option<NodeId>,
    ct: Value,
    cp: Value,
    idx_reg: Value,
    repr: ValRepr,
    elide_bounds: bool,
) -> Option<Value> {
    let ssa = if let Some(n) = nid
        && let Some(NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        }) = fl.mctx.zir.nodes.get(n).map(|x| x.kind)
        && let (Some(ins), Some(outs)) = (fl.mctx.zir.node_inputs(n), fl.mctx.zir.node_outputs(n))
    {
        let (ins, outs) = (ins.to_vec(), outs.to_vec());
        crate::ssa_ctrl::emit_else_handle(fl, rid, body, arms, default_arm, &ins, &outs)
            .ok()
            .and_then(|r| r.first().copied())?
    } else {
        emit_array_get_slow(fl, ct, cp, SsaVal::I64(idx_reg), repr, elide_bounds)
    };
    match ssa {
        SsaVal::F64(v) | SsaVal::I64(v) => Some(v),
        _ => None,
    }
}

/// Emits the cold scalar fallback block for a 2-lane `VecLoad` pack and jumps to `merge_blk`.
#[expect(
    clippy::too_many_arguments,
    reason = "cold vector-load slow block helper"
)]
pub(super) fn emit_vec_load_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    pack: &ScheduledPack,
    ct: Value,
    cp: Value,
    idx0_reg: Value,
    slow_blk: Block,
    merge_blk: Block,
) -> Option<()> {
    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let i1 = fl.builder.ins().iadd_imm_s(idx0_reg, 1);
    let [mn0, mn1] = pack
        .mem_nodes
        .map_or([None, None], |[a, b]| [Some(a), Some(b)]);
    let repr = pack.carrier.repr();
    let v0 = emit_one_load_slow(fl, rid, mn0, ct, cp, idx0_reg, repr, pack.elide_bounds)?;
    let v1 = emit_one_load_slow(fl, rid, mn1, ct, cp, i1, repr, pack.elide_bounds)?;
    let sv0 = fl.builder.ins().splat(pack.carrier.vec_ty(), v0);
    let slow_vec = fl.builder.ins().insertlane(sv0, v1, 1);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(slow_vec)]);
    Some(())
}

#[cfg(test)]
#[path = "else_load_tests.rs"]
mod tests;
