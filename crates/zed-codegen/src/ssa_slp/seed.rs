//! `VecLoad`-seeded def-use aligned 2-lane SLP candidate pairing and affine
//! index classification (`#![forbid(unsafe_code)]`).
//!
//! - [`classify_index`] decomposes chained constant offsets (`k + 1`, `(k + 1) + 1`)
//!   and 2D row-base + induction-variable sums (`row + k`, `row + (k + 1)`,
//!   `(row + k) + 1`) into canonical `(IndexBase, i64)` pairs for contiguous
//!   128-bit `VecLoad`/`VecStore` matching.
//! - [`pair_mem_seeded_cands`] pairs 2-lane (`F64X2`/`I64X2`) arithmetic nodes
//!   that consume matching `(lane 0, lane 1)` outputs of an already-formed
//!   `VecLoad` or seeded arithmetic pack, strictly preserving IEEE-754 order.

#![forbid(unsafe_code)]

use cranelift_module::Module;
use zed_hash::FastHashMap;
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule,
};

use crate::ssa_lower::LowerModuleCtx;

use super::else_load::resolve_in_else;
use super::plan::{RawCand, classify_cg_node, make_cand, node_depends_on};
use super::{SlpCarrier, SlpCgOp};

const MAX_INDEX_PEEL_DEPTH: u8 = 8;

/// Canonical symbolic base of an integer array index expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum IndexBase {
    Const,
    Rel(ValueId),
    Sum(ValueId, ValueId),
}

fn const_i64_of(zir: &ZirModule, vid: ValueId) -> Option<i64> {
    if let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(vid).map(|v| v.origin)
        && let Some(NodeKind::Const(cid)) = zir.nodes.get(node).map(|n| n.kind)
        && let Some(ConstVal::Int(i)) = zir.const_val(cid)
    {
        return i.to_i64();
    }
    None
}

fn peel_const_offset_ctx(
    zir: &ZirModule,
    body_ctx: Option<(RegionId, &[ValueId])>,
    mut vid: ValueId,
) -> (Option<ValueId>, i64) {
    let mut off = 0i64;
    for _ in 0..MAX_INDEX_PEEL_DEPTH {
        vid = resolve_in_else(zir, body_ctx, vid);
        if let Some(k) = const_i64_of(zir, vid) {
            return match off.checked_add(k) {
                Some(sum) => (None, sum),
                None => (Some(vid), off),
            };
        }
        let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(vid).map(|v| v.origin)
        else {
            break;
        };
        let Some(kind) = zir.nodes.get(node).map(|n| n.kind) else {
            break;
        };
        let Some(&[a, b]) = zir.node_inputs(node) else {
            break;
        };
        let step = match kind {
            NodeKind::Prim(PrimOp::Add) => {
                if let Some(k) = const_i64_of(zir, resolve_in_else(zir, body_ctx, b)) {
                    Some((a, k))
                } else {
                    const_i64_of(zir, resolve_in_else(zir, body_ctx, a)).map(|k| (b, k))
                }
            }
            NodeKind::Prim(PrimOp::Sub) => const_i64_of(zir, resolve_in_else(zir, body_ctx, b))
                .and_then(i64::checked_neg)
                .map(|k| (a, k)),
            _ => None,
        };
        let Some((next, delta)) = step else {
            break;
        };
        let Some(next_off) = off.checked_add(delta) else {
            break;
        };
        vid = next;
        off = next_off;
    }
    (Some(resolve_in_else(zir, body_ctx, vid)), off)
}

/// Classifies an integer index `vid` (optionally inside an `ElseHandle` body) into `(IndexBase, i64)`.
pub(super) fn classify_index_ctx(
    zir: &ZirModule,
    body_ctx: Option<(RegionId, &[ValueId])>,
    vid: ValueId,
) -> (IndexBase, i64) {
    let (root, off) = peel_const_offset_ctx(zir, body_ctx, vid);
    let Some(root) = root else {
        return (IndexBase::Const, off);
    };
    if let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(root).map(|v| v.origin)
        && zir.nodes.get(node).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::Add))
        && let Some(&[lhs, rhs]) = zir.node_inputs(node)
    {
        let (rl, ol) = peel_const_offset_ctx(zir, body_ctx, lhs);
        let (rr, or) = peel_const_offset_ctx(zir, body_ctx, rhs);
        if let (Some(vl), Some(vr)) = (rl, rr)
            && let Some(sum_off) = off.checked_add(ol).and_then(|s| s.checked_add(or))
        {
            return (IndexBase::Sum(vl.min(vr), vl.max(vr)), sum_off);
        }
    }
    (IndexBase::Rel(root), off)
}

/// Classifies an integer index `vid` into `(IndexBase, constant_offset)`.
pub(super) fn classify_index(zir: &ZirModule, vid: ValueId) -> (IndexBase, i64) {
    classify_index_ctx(zir, None, vid)
}

/// One eligible arithmetic node collected in region topological order.
#[derive(Clone, Copy)]
pub(super) struct EligibleArith {
    pub(super) pos: usize,
    pub(super) nid: NodeId,
    pub(super) out_vid: ValueId,
    pub(super) op: SlpCgOp,
    pub(super) carrier: SlpCarrier,
}

/// Collects pure, RC-free arithmetic nodes eligible for horizontal SLP packing.
pub(super) fn collect_eligible_arith<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    node_order: &[NodeId],
    tail_nid: Option<NodeId>,
    reg_crypto: bool,
) -> Vec<EligibleArith> {
    let mut eligible = Vec::new();
    for (pos, &nid) in node_order.iter().enumerate() {
        let nopt = mctx.opt.node(nid);
        if tail_nid == Some(nid)
            || nopt.is_dead
            || nopt.cse_alias.is_some()
            || nopt.const_fold.is_some()
            || mctx
                .rc
                .node(nid)
                .is_some_and(|rc| !rc.pre.is_empty() || !rc.post.is_empty())
        {
            continue;
        }
        let Some(&[out_vid]) = mctx.zir.node_outputs(nid) else {
            continue;
        };
        if mctx
            .zir
            .edge_fact(out_vid)
            .is_none_or(|f| f.purity == Purity::Impure)
        {
            continue;
        }
        let repr = mctx.opt.repr(out_vid);
        let Some((op, carrier)) = classify_cg_node(mctx.zir, nid, repr) else {
            continue;
        };
        if (reg_crypto && (carrier.is_float() || op.is_var_latency()))
            || (carrier == SlpCarrier::I64X2 && op.needs_overflow_proof() && !nopt.elide_overflow)
        {
            continue;
        }
        let Some(ins) = mctx.zir.node_inputs(nid) else {
            continue;
        };
        if ins.len() == op.arity() && ins.iter().all(|&iv| mctx.opt.repr(iv) == repr) {
            eligible.push(EligibleArith {
                pos,
                nid,
                out_vid,
                op,
                carrier,
            });
        }
    }
    eligible
}

type SeedKey = (SlpCgOp, SlpCarrier, usize, usize);

/// Pairs 2-lane arithmetic nodes aligned with `mem_cands` (`VecLoad` packs)
/// and propagates lane alignment through dependent pure arithmetic chains.
///
/// Marks paired indices in `paired` and returns the newly formed [`RawCand`]s.
pub(super) fn pair_mem_seeded_cands<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    rid: RegionId,
    pos_map: &FastHashMap<NodeId, usize>,
    depths: &[u32],
    mem_cands: &[RawCand],
    eligible: &[EligibleArith],
    paired: &mut [bool],
) -> Vec<RawCand> {
    let (zir, opt) = (mctx.zir, mctx.opt);
    let mut val_to_pack: FastHashMap<ValueId, (usize, usize)> = FastHashMap::default();
    let mut next_pid = 0usize;
    for mc in mem_cands {
        if mc.op == SlpCgOp::VecLoad && mc.outputs.len() == 2 {
            val_to_pack.insert(mc.outputs[0], (next_pid, 0));
            val_to_pack.insert(mc.outputs[1], (next_pid, 1));
            next_pid += 1;
        }
    }
    if val_to_pack.is_empty() {
        return Vec::new();
    }

    let mut out = Vec::new();
    let mut pending: FastHashMap<SeedKey, [Option<usize>; 2]> = FastHashMap::default();
    for (ei, item) in eligible.iter().enumerate() {
        if paired[ei] || item.carrier.lanes() != 2 {
            continue;
        }
        let Some(ins) = zir.node_inputs(item.nid) else {
            continue;
        };
        for (slot, &iv) in ins.iter().enumerate() {
            let Some(&(pid, lane)) = val_to_pack.get(&iv) else {
                continue;
            };
            let entry = pending
                .entry((item.op, item.carrier, slot, pid))
                .or_insert([None, None]);
            if entry[lane].is_none() {
                entry[lane] = Some(ei);
            }
            if let [Some(i0), Some(i1)] = *entry {
                if paired[i0] || paired[i1] || i0 == i1 {
                    continue;
                }
                let a = eligible[i0];
                let b = eligible[i1];
                if !node_depends_on(zir, opt, rid, pos_map, depths, b.nid, a.nid)
                    && !node_depends_on(zir, opt, rid, pos_map, depths, a.nid, b.nid)
                {
                    paired[i0] = true;
                    paired[i1] = true;
                    let td = depths[a.pos].max(depths[b.pos]);
                    let pair = [(a.nid, a.out_vid), (b.nid, b.out_vid)];
                    out.push(make_cand(zir, td, a.op, a.carrier, &pair));
                    val_to_pack.insert(a.out_vid, (next_pid, 0));
                    val_to_pack.insert(b.out_vid, (next_pid, 1));
                    next_pid += 1;
                    break;
                }
            }
        }
    }
    out
}

#[cfg(test)]
#[path = "seed_tests.rs"]
mod tests;
