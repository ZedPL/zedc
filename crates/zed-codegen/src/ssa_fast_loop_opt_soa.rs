//! Shared preheader length-bound hoisting and certified in-place `HoistedMutFlat`
//! SoA scanning helpers for 1D (`ssa_theta_fast_loop`) and 2D (`ssa_fast_loop_2d_soa`)
//! fast-loop versioning (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::{ObjTag, tag};
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
};

use super::{match_iv_plus_const, record_param_aliases, resolve_alias};
use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_flat_header_licm::HoistedFlatHeader;
use crate::ssa_flat_mut_licm::HoistedMutFlat;
use crate::ssa_flat_vec::{FLAT_LEN_OFF, FLAT_TAG_OFF};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_frame::push_child_regions;
use crate::ssa_o15b_push::resolve_bound_i64;

pub(crate) const MAX_SOA_LOOP_NODES: usize = 320;

pub(crate) type FastReadArr = (Value, Value, i64, ObjTag);
pub(crate) type FastMutArr = (usize, ValueId, HoistedMutFlat);
type FastArrMap = FastHashMap<Value, FastReadArr>;

/// Returns `true` when `ApplyTarget::Direct(callee)` lowers strictly inline into
/// a native scalar hardware instruction (`sqrt`, `fabs`, `fmin`, `fmax`, etc.)
/// with zero function call and full `@cryptosafe` isolation.
pub(crate) fn is_inline_scalar_intrinsic<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    callee: FuncId,
) -> bool {
    crate::intrinsics_emit::is_pure_native_scalar_intrinsic_apply(
        fl.mctx.zir,
        fl.mctx.opt,
        fl.mctx.clif.isa(),
        &fl.mctx.ext.tier_index,
        fl.mctx.ext.active_func_id,
        nid,
        callee,
    )
}

/// Collects `Theta` carried slots backed by preheader-certified `HoistedMutFlat`
/// SoA buffers whose backedge value aliases the same in-place buffer.
pub(crate) fn collect_certified_mut_slots<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body_params: &[ValueId],
    next_vids: &[ValueId],
) -> (Vec<FastMutArr>, FastHashSet<usize>) {
    let mut mut_arrays = Vec::new();
    let mut mut_slots = FastHashSet::default();
    let tbl = &fl.mctx.ext.hoisted_mut_flat_vecs;
    for (slot, (&pvid, &next_vid)) in body_params.iter().zip(next_vids).enumerate() {
        if let Some(mh) = tbl.get(pvid)
            && mh.invariant_ok.is_some()
            && mh.known_tag.is_some()
            && (next_vid == pvid || tbl.get(next_vid).is_some_and(|nh| nh.pre_ptr == mh.pre_ptr))
        {
            mut_arrays.push((slot, pvid, mh));
            mut_slots.insert(slot);
        }
    }
    (mut_arrays, mut_slots)
}

/// Resolves an `I64` loop bound that is either loop-invariant, `ArrayLen(inv_arr)`,
/// or `base_bound +- const_c` (`|c| <= 8`), returning `(bound_val, optional_flat_guard)`.
pub(crate) fn resolve_hoisted_len_bound<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    next_vids: &[ValueId],
    init_vals: &[SsaVal],
    bound_vid: ValueId,
) -> Option<(Value, Option<Value>)> {
    if let Some(v) = resolve_bound_i64(fl, body, body_params, next_vids, init_vals, bound_vid) {
        return Some((v, None));
    }
    let zir = fl.mctx.zir;
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(bound_vid).map(|v| v.origin)
    else {
        return None;
    };
    let ins = zir.node_inputs(node).unwrap_or(&[]);
    match (zir.nodes.get(node).map(|n| n.kind), ins) {
        (Some(NodeKind::Prim(PrimOp::ArrayLen)), &[arr_vid, ..]) => {
            resolve_array_len_val(fl, body, body_params, next_vids, init_vals, arr_vid)
        }
        (Some(NodeKind::Prim(op @ (PrimOp::Add | PrimOp::Sub))), &[lhs, rhs]) => {
            let k = super::super::ssa_fast_loop_2d::const_i64_pub(zir, rhs)
                .filter(|k| (-8..=8).contains(k))?;
            let delta = if op == PrimOp::Sub { -k } else { k };
            let (base, guard) =
                resolve_hoisted_len_bound(fl, body, body_params, next_vids, init_vals, lhs)?;
            Some((fl.builder.ins().iadd_imm_s(base, delta), guard))
        }
        _ => None,
    }
}

fn resolve_array_len_val<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    next_vids: &[ValueId],
    init_vals: &[SsaVal],
    arr_vid: ValueId,
) -> Option<(Value, Option<Value>)> {
    if let Some((len, Some(ok))) = fl
        .mctx
        .ext
        .hoisted_mut_flat_vecs
        .get(arr_vid)
        .map(|mh| (mh.len, mh.invariant_ok))
    {
        return Some((len, Some(ok)));
    }
    let zir = fl.mctx.zir;
    let arr_sv = if let Some(pos) = body_params.iter().position(|&p| p == arr_vid) {
        (next_vids.get(pos).copied() == Some(arr_vid))
            .then(|| init_vals.get(pos).copied())
            .flatten()?
    } else if zir.values.get(arr_vid).is_some_and(|v| v.region != body) {
        *fl.val_map.get(arr_vid)?
    } else {
        return None;
    };
    emit_preheader_flat_len_guard(&mut fl.builder, arr_sv)
}

fn emit_preheader_flat_len_guard(
    b: &mut cranelift_frontend::FunctionBuilder<'_>,
    arr_sv: SsaVal,
) -> Option<(Value, Option<Value>)> {
    let SsaVal::Word(ct, cp) = arr_sv else {
        return None;
    };
    let (chk_blk, done_blk) = (b.create_block(), b.create_block());
    b.append_block_param(done_blk, types::I64);
    b.append_block_param(done_blk, types::I8);
    let zero64 = b.ins().iconst(types::I64, 0);
    let zero8 = b.ins().iconst(types::I8, 0);
    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, ct, tag::HEAP_PTR as i64);
    b.ins().brif(
        is_heap,
        chk_blk,
        &[],
        done_blk,
        &[BlockArg::Value(zero64), BlockArg::Value(zero8)],
    );
    b.switch_to_block(chk_blk);
    b.seal_block(chk_blk);
    let mf = MachMemFlags::trusted();
    let otag = b.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);
    let delta = b.ins().iadd_imm_s(otag, -(ObjTag::FlatI64 as i64));
    let is_flat = b.ins().icmp_imm_u(IntCC::UnsignedLessThanOrEqual, delta, 1);
    let len = b.ins().uload32(mf, cp, FLAT_LEN_OFF);
    b.ins()
        .jump(done_blk, &[BlockArg::Value(len), BlockArg::Value(is_flat)]);
    b.switch_to_block(done_blk);
    b.seal_block(done_blk);
    let ps = b.block_params(done_blk);
    Some((ps[0], Some(ps[1])))
}

/// Temporarily binds `HoistedFlatHeader` entries for verified fast-loop arrays so
/// in-loop `ArrayLen` avoids header reloads and folds its flat-tag guard to constant true.
pub(crate) fn install_fast_flat_headers<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    reads: &[FastReadArr],
    muts: &[FastMutArr],
) -> Vec<(Value, Option<HoistedFlatHeader>)> {
    let mut undo = Vec::with_capacity(reads.len() + muts.len());
    for &(ptr, len, _, wtag) in reads {
        let obj_tag = fl.builder.ins().iconst(types::I64, wtag as i64);
        let prev = fl
            .mctx
            .ext
            .hoisted_flat_vecs
            .insert(ptr, HoistedFlatHeader { obj_tag, len });
        undo.push((ptr, prev));
    }
    for &(_, _, mh) in muts {
        if let Some(wtag) = mh.known_tag {
            let obj_tag = fl.builder.ins().iconst(types::I64, wtag as i64);
            let prev = fl.mctx.ext.hoisted_flat_vecs.insert(
                mh.pre_ptr,
                HoistedFlatHeader {
                    obj_tag,
                    len: mh.len,
                },
            );
            undo.push((mh.pre_ptr, prev));
        }
    }
    undo
}

/// Scans `body` (and nested `Gamma`/`ElseHandle` regions) for call-free fast-loop
/// eligibility, collecting read-only hoisted `FlatI64`/`FlatF64` arrays accessed at
/// `iv_pvid + c` (`0 <= c <= 8`) and verifying any `ArraySet` is preheader-certified.
pub(crate) fn scan_region_for_fast_arrays<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    iv_pvid: ValueId,
    push_pvids: &FastHashSet<ValueId>,
    require_all_reads_hoisted: bool,
) -> Option<Vec<FastReadArr>> {
    let zir = fl.mctx.zir;
    let mut stack = vec![body];
    let mut node_count = 0usize;
    let mut best: FastArrMap = FastHashMap::default();
    let mut disqualified: FastHashSet<Value> = FastHashSet::default();
    let mut aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();

    while let Some(rid) = stack.pop() {
        for (nid, kind) in zir
            .regions
            .get(rid)
            .into_iter()
            .flat_map(|r| r.nodes.iter().copied())
            .filter_map(|nid| zir.nodes.get(nid).map(|n| (nid, n.kind)))
        {
            node_count += 1;
            if node_count > MAX_SOA_LOOP_NODES {
                return None;
            }
            if !scan_single_fast_node(
                fl,
                nid,
                kind,
                iv_pvid,
                push_pvids,
                require_all_reads_hoisted,
                &mut aliases,
                &mut stack,
                &mut best,
                &mut disqualified,
            ) {
                return None;
            }
        }
    }
    for ptr in disqualified {
        best.remove(&ptr);
    }
    Some(best.into_values().collect())
}

#[expect(
    clippy::too_many_arguments,
    reason = "node visitor threads ZIR context, IV, alias map, region stack, and array tables"
)]
fn scan_single_fast_node<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    kind: NodeKind,
    iv_pvid: ValueId,
    push_pvids: &FastHashSet<ValueId>,
    require_all_reads_hoisted: bool,
    aliases: &mut FastHashMap<ValueId, ValueId>,
    stack: &mut Vec<RegionId>,
    best: &mut FastArrMap,
    disqualified: &mut FastHashSet<Value>,
) -> bool {
    let zir = fl.mctx.zir;
    match kind {
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => is_inline_scalar_intrinsic(fl, nid, callee),
        NodeKind::Theta { .. }
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::ParBool { .. }
        | NodeKind::Prim(PrimOp::ArrayPop) => false,
        NodeKind::Prim(PrimOp::ArrayPush) => zir
            .node_inputs(nid)
            .and_then(|s| s.first())
            .is_some_and(|arr_v| push_pvids.contains(arr_v)),
        NodeKind::Prim(PrimOp::ArraySet) => check_certified_mut_set(fl, nid),
        NodeKind::Gamma { branches } => {
            let ins = zir.node_inputs(nid).unwrap_or(&[]);
            let fwd = ins.get(1..).unwrap_or(&[]);
            for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                record_param_aliases(zir, br, fwd, aliases);
            }
            push_child_regions(zir, kind, stack);
            true
        }
        NodeKind::ElseHandle {
            body: eb,
            arms,
            default_arm,
        } => {
            let ins = zir.node_inputs(nid).unwrap_or(&[]);
            record_param_aliases(zir, eb, ins, aliases);
            for a in zir.else_arms(arms).unwrap_or(&[]) {
                record_param_aliases(zir, a.handler, ins, aliases);
            }
            if let Some(da) = default_arm {
                record_param_aliases(zir, da, ins, aliases);
            }
            push_child_regions(zir, kind, stack);
            true
        }
        NodeKind::Prim(PrimOp::ArrayGet) => record_fast_array_get(
            fl,
            nid,
            iv_pvid,
            require_all_reads_hoisted,
            aliases,
            best,
            disqualified,
        ),
        _ => true,
    }
}

pub(crate) fn check_certified_mut_set<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
) -> bool {
    let Some(&[arr_v, idx_v, val_v]) = fl.mctx.zir.node_inputs(nid) else {
        return false;
    };
    check_certified_mut_get(fl, nid, arr_v, idx_v, fl.mctx.opt.repr(val_v)).unwrap_or(false)
}

pub(crate) fn check_certified_mut_get<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    arr_v: ValueId,
    idx_v: ValueId,
    out_repr: ValRepr,
) -> Option<bool> {
    let tbl = &fl.mctx.ext.hoisted_mut_flat_vecs;
    let mh = tbl.get(arr_v)?;
    let repr_ok = matches!(
        (mh.known_tag, out_repr),
        (Some(ObjTag::FlatI64), ValRepr::UnboxedI64) | (Some(ObjTag::FlatF64), ValRepr::UnboxedF64)
    );
    Some(
        mh.invariant_ok.is_some()
            && repr_ok
            && fl.mctx.opt.repr(idx_v) == ValRepr::UnboxedI64
            && (fl.mctx.opt.node(nid).elide_bounds || tbl.proves_idx(Some(idx_v), mh)),
    )
}

fn record_fast_array_get<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    iv_pvid: ValueId,
    require_all_reads_hoisted: bool,
    aliases: &FastHashMap<ValueId, ValueId>,
    best: &mut FastArrMap,
    disqualified: &mut FastHashSet<Value>,
) -> bool {
    let zir = fl.mctx.zir;
    let (Some(&[arr_v, idx_v]), Some(&[out_v])) = (zir.node_inputs(nid), zir.node_outputs(nid))
    else {
        return !require_all_reads_hoisted;
    };
    let out_repr = fl.mctx.opt.repr(out_v);
    if let Some(mut_ok) = check_certified_mut_get(fl, nid, arr_v, idx_v, out_repr) {
        return mut_ok;
    }
    let root = resolve_alias(arr_v, aliases);
    let licm = &fl.mctx.ext.active_frame_slots.flat_licm;
    let alt = licm.lookup(root, out_repr);
    let Some(h) = licm.lookup(arr_v, out_repr).or(alt) else {
        return !require_all_reads_hoisted;
    };
    if fl.mctx.opt.repr(idx_v) == ValRepr::UnboxedI64
        && let Some(off) = match_iv_plus_const(zir, idx_v, iv_pvid, aliases)
    {
        best.entry(h.ptr)
            .and_modify(|e| e.2 = e.2.max(off))
            .or_insert((h.ptr, h.eff_len, off, h.want_tag));
    } else if require_all_reads_hoisted {
        return false;
    } else {
        disqualified.insert(h.ptr);
    }
    true
}

/// Detects a simple positive constant-step induction variable (`iv_next = iv + step`,
/// `1 <= step <= 8`, supporting chained `+ 1` increments from 4x-unrolled `Theta` loops)
/// with exit test `iv_next < bound` or `iv_next <= bound`.
pub(crate) fn detect_step_induction(
    zir: &ZirModule,
    body: RegionId,
    body_params: &[ValueId],
) -> Option<(usize, ValueId, bool, i64, Vec<ValueId>)> {
    let reg = zir.regions.get(body)?;
    let (&cond_vid, next_vids) = reg.results.split_first()?;
    let Some(ValueOrigin::NodeOutput { node: cond_nid, .. }) = (next_vids.len()
        == body_params.len())
    .then(|| zir.values.get(cond_vid).map(|v| v.origin))
    .flatten() else {
        return None;
    };
    let inclusive = match zir.nodes.get(cond_nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::Lt)) => false,
        Some(NodeKind::Prim(PrimOp::Le)) => true,
        _ => return None,
    };
    let &[lhs, rhs, ..] = zir.node_inputs(cond_nid).unwrap_or(&[]) else {
        return None;
    };
    let empty = FastHashMap::default();
    let (iv_idx, step) = body_params
        .iter()
        .zip(next_vids.iter())
        .enumerate()
        .find_map(|(i, (&p, &n))| {
            let k = (n == lhs).then(|| match_iv_plus_const(zir, n, p, &empty))??;
            (k >= 1).then_some((i, k))
        })?;
    Some((iv_idx, rhs, inclusive, step, next_vids.to_vec()))
}
