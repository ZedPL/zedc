//! `O(V + E)` push-automaton stage recognition, non-escape verification, and
//! failure-order / barrier analysis (`StageGraph`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::codec_fuse::cert::{CarrierKind, StageRole};
use crate::codec_fuse::clone::consumer_depends_on_prod_closure;
use crate::codec_fuse::emit::{
    collect_fail_atoms, consumer_len_and_guard_exclusive, recognize_emit_op,
};
use crate::codec_fuse::scan::{
    empty_buffer_init, node_tree_uses_val, recognize_consumer, region_tree_has_impure_or_call,
    region_tree_uses_any,
};
use crate::codec_fuse::scan_real::{gamma_buf_input_idx, resolve_gamma_arg};
use crate::wave_o8_util::push_child_regions;

/// Reason a candidate stage pair was rejected (fail-closed).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RejectReason {
    /// Enclosing function is marked `@cryptosafe`.
    CryptosafeBarrier,
    /// Intermediate buffer escapes or has multiple consumers.
    EscapingIntermediate,
    /// Stage contains impure `PortCall`, `Apply`, or `@fuel`-sensitive call.
    ImpureOrFuelBarrier,
    /// Fusing would reorder mid-stream failure atoms between stages.
    ErrorOrderMismatch,
}

/// Recognized upstream producer stage emitting elements into a non-escaping buffer.
#[derive(Clone, Debug)]
pub struct ProducerPlan {
    /// Outer node in the enclosing region (`Theta` or `Gamma`-guarded `Theta`).
    pub outer_node: NodeId,
    /// If `outer_node` is a 2-branch `Gamma`, the false (empty) branch region.
    pub guard_false_branch: Option<RegionId>,
    /// If `outer_node` is a 2-branch `Gamma`, the true (loop) branch region.
    pub guard_true_branch: Option<RegionId>,
    /// The producer `Theta` node.
    pub theta_node: NodeId,
    /// Body region of `theta_node`.
    pub theta_body: RegionId,
    /// Carried slot index of the output buffer on `theta_node`.
    pub buf_slot: usize,
    /// Optional input slot index on `outer_node` when the empty buffer is passed via `Gamma` args.
    pub gamma_buf_in_idx: Option<usize>,
    /// Output slot index of the produced buffer on `outer_node`.
    pub outer_buf_out_idx: usize,
    /// Produced intermediate buffer value in the enclosing region.
    pub buf_val: ValueId,
    /// Empty buffer initializer node (dead after fusion if single-use).
    pub init_buf_node: NodeId,
    /// Carrier kind (`Bytes`, `Str`, or `Array`).
    pub carrier: CarrierKind,
    /// Number of emit sites inside `theta_body` (including nested inner `Theta`s).
    pub emit_sites: u32,
    /// Semantic role of this producer.
    pub role: StageRole,
    /// Mid-stream failure atoms potentially raised inside `theta_body`.
    pub fail_atoms: Vec<SymId>,
}

/// Recognized downstream consumer stage reading sequentially from `buf_val`.
#[derive(Clone, Debug)]
pub struct ConsumerPlan {
    /// Outer node in the enclosing region (`Gamma`-guarded `Theta`).
    pub outer_node: NodeId,
    /// Optional `0 < len(buf)` condition node feeding `outer_node`.
    pub guard_cond_node: Option<NodeId>,
    /// True-branch region of the consumer `Gamma` wrapper.
    pub cons_t_br: RegionId,
    /// The `BytesLen`/`ArrayLen`/`StrByteLen` node on `buf_val`.
    pub len_node: NodeId,
    /// Optional LICM-hoisted `Len(buf_val)` inside the consumer `Gamma` true branch.
    pub inner_len_node: Option<NodeId>,
    /// Body region of the consumer `Theta` node.
    pub theta_body: RegionId,
    /// Carried state slot indices on `theta_node` (all slots except `idx_slot`).
    pub state_slots: Vec<usize>,
    /// Initial values for `state_slots` (in the enclosing region).
    pub state_inits: Vec<ValueId>,
    /// The element-load node (`BytesGet`/`ArrayGet`/`StrByteAt`) in `theta_body`.
    pub elem_get_node: NodeId,
    /// The loaded element value in `theta_body`.
    pub elem_val: ValueId,
    /// The `idx + 1` node in `theta_body`.
    pub next_idx_node: NodeId,
    /// `true` iff the consumer body uses `idx` outside `elem_get`/`next_idx`.
    pub keep_idx_state: bool,
    /// The `next_idx < len` comparison node in `theta_body`.
    pub bound_cmp_node: NodeId,
    /// Optional `EarlyStop` predicate value combined with `bound_cmp_node`.
    pub early_stop_pred: Option<ValueId>,
    /// Optional `And(early_stop, bound_cmp)` node if `early_stop_pred.is_some()`.
    pub cont_and_node: Option<NodeId>,
    /// Map from `outer_node` output index -> optional index inside `state_slots`.
    pub outer_out_to_state: Vec<Option<usize>>,
    /// Semantic role of this consumer (`ConsumerNTo1`, `Transform1To1`, or `TerminalSink`).
    pub role: StageRole,
    /// Mid-stream failure atoms potentially raised inside `theta_body`.
    pub fail_atoms: Vec<SymId>,
}

/// Discovered fusible pair `(producer, consumer)` in a single region, plus
/// rejection diagnostics for fail-closed reporting.
#[derive(Clone, Debug, Default)]
pub struct StageGraph {
    /// First fusible producer-consumer edge in topological region order.
    pub next_pair: Option<(ProducerPlan, ConsumerPlan)>,
    /// Rejection reasons observed while scanning candidate intermediate buffers.
    pub rejections: Vec<RejectReason>,
}

/// Scans `region` in `O(V + E)` to find the next fusible `(ProducerPlan, ConsumerPlan)`
/// pair connected by a single-use, non-escaping intermediate buffer.
pub(super) fn scan_region_stage_graph(
    module: &ZirModule,
    region: RegionId,
    is_crypto: bool,
) -> StageGraph {
    let mut graph = StageGraph::default();
    if is_crypto {
        graph.rejections.push(RejectReason::CryptosafeBarrier);
        return graph;
    }
    let nodes = module
        .regions
        .get(region)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    for &nid in &nodes {
        let Some(prod) = recognize_producer(module, nid) else {
            continue;
        };
        match find_exclusive_consumer(module, region, &prod) {
            Ok(Some(cons)) => {
                if let Some(reason) = check_barriers_and_errors(module, &prod, &cons) {
                    graph.rejections.push(reason);
                    continue;
                }
                if consumer_depends_on_prod_closure(module, region, prod.outer_node, &cons) {
                    continue;
                }
                graph.next_pair = Some((prod, cons));
                return graph;
            }
            Ok(None) => {}
            Err(reason) => graph.rejections.push(reason),
        }
    }
    graph
}

fn check_barriers_and_errors(
    module: &ZirModule,
    prod: &ProducerPlan,
    cons: &ConsumerPlan,
) -> Option<RejectReason> {
    if region_tree_has_impure_or_call(module, prod.theta_body)
        || region_tree_has_impure_or_call(module, cons.theta_body)
    {
        return Some(RejectReason::ImpureOrFuelBarrier);
    }
    if !prod.fail_atoms.is_empty()
        && !cons.fail_atoms.is_empty()
        && prod.fail_atoms != cons.fail_atoms
    {
        return Some(RejectReason::ErrorOrderMismatch);
    }
    None
}

fn recognize_producer(module: &ZirModule, nid: NodeId) -> Option<ProducerPlan> {
    match module.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Theta { body }) => {
            recognize_theta_producer(module, nid, None, None, nid, body)
        }
        Some(NodeKind::Gamma { branches }) => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            if brs.len() != 2 {
                return None;
            }
            let (f_br, t_br) = (brs[0], brs[1]);
            let t_nodes = module
                .regions
                .get(t_br)
                .map_or(&[][..], |r| r.nodes.as_slice());
            let (theta_nid, body) = t_nodes.iter().find_map(|&n| {
                module.nodes.get(n).and_then(|x| match x.kind {
                    NodeKind::Theta { body } => Some((n, body)),
                    _ => None,
                })
            })?;
            recognize_theta_producer(module, nid, Some(f_br), Some(t_br), theta_nid, body)
        }
        _ => None,
    }
}

fn recognize_theta_producer(
    module: &ZirModule,
    outer_node: NodeId,
    guard_false_branch: Option<RegionId>,
    guard_true_branch: Option<RegionId>,
    theta_node: NodeId,
    theta_body: RegionId,
) -> Option<ProducerPlan> {
    let t_ins = module.node_inputs(theta_node).unwrap_or(&[]);
    let t_outs = module.node_outputs(theta_node).unwrap_or(&[]);
    let body_reg = module.regions.get(theta_body)?;
    if body_reg.params.len() != t_ins.len() || body_reg.results.len() != t_ins.len() + 1 {
        return None;
    }
    let g_outer = (outer_node != theta_node).then_some(outer_node);
    for (slot, &init_val) in t_ins.iter().enumerate() {
        let resolved_init = resolve_gamma_arg(module, g_outer, guard_true_branch, init_val);
        let Some((init_nid, carrier)) = empty_buffer_init(module, resolved_init) else {
            continue;
        };
        let gamma_buf_in_idx = gamma_buf_input_idx(module, g_outer, guard_true_branch, init_val);
        let buf_param = body_reg.params[slot];
        let buf_res = body_reg.results[slot + 1];
        let Some(emit_sites) =
            verify_append_only_buf(module, theta_body, buf_param, buf_res, carrier)
        else {
            continue;
        };
        if emit_sites == 0 {
            continue;
        }
        let theta_buf_out = t_outs[slot];
        let (outer_buf_out_idx, buf_val) = if outer_node == theta_node {
            (slot, theta_buf_out)
        } else {
            let (Some(f_br), Some(t_br)) = (guard_false_branch, guard_true_branch) else {
                return None;
            };
            let t_res = module
                .regions
                .get(t_br)
                .map_or(&[][..], |r| r.results.as_slice());
            let f_res = module
                .regions
                .get(f_br)
                .map_or(&[][..], |r| r.results.as_slice());
            let idx = t_res.iter().position(|&v| v == theta_buf_out)?;
            let f_val = f_res
                .get(idx)
                .copied()
                .map(|fv| resolve_gamma_arg(module, Some(outer_node), Some(f_br), fv));
            if f_val
                .and_then(|fv| empty_buffer_init(module, fv))
                .map(|(_, c)| c)
                != Some(carrier)
            {
                return None;
            }
            let out_v = module.node_outputs(outer_node).unwrap_or(&[])[idx];
            (idx, out_v)
        };
        return Some(ProducerPlan {
            outer_node,
            guard_false_branch,
            guard_true_branch,
            theta_node,
            theta_body,
            buf_slot: slot,
            gamma_buf_in_idx,
            outer_buf_out_idx,
            buf_val,
            init_buf_node: init_nid,
            carrier,
            emit_sites,
            role: StageRole::Producer1ToN,
            fail_atoms: collect_fail_atoms(module, theta_body, None),
        });
    }
    None
}

/// Verifies that `buf_param` in `region` is strictly append-only across straight-line
/// code, `Gamma` branches, and nested inner `Theta` emit loops in a single `O(|region|)` pass.
pub(super) fn verify_append_only_buf(
    module: &ZirModule,
    region: RegionId,
    buf_param: ValueId,
    buf_result: ValueId,
    carrier: CarrierKind,
) -> Option<u32> {
    let mut tracked = FastHashSet::default();
    tracked.insert(buf_param);
    let emit_count = verify_append_only_nodes_once(module, region, &mut tracked, carrier)?;
    tracked.contains(&buf_result).then_some(emit_count)
}

/// Walks every node in `region` at most once (`O(|region|)`), updating `tracked` with
/// append-only carrier versions and rejecting any non-append use or child-region escape.
fn verify_append_only_nodes_once(
    module: &ZirModule,
    region: RegionId,
    tracked: &mut FastHashSet<ValueId>,
    carrier: CarrierKind,
) -> Option<u32> {
    let mut emit_count = 0_u32;
    let nodes = module
        .regions
        .get(region)
        .map_or(&[][..], |r| r.nodes.as_slice());
    for &nid in nodes {
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        let uses_tracked = ins.iter().any(|v| tracked.contains(v));
        if recognize_emit_op(module, nid, carrier, tracked).is_some() {
            for &ov in outs.first().as_slice() {
                tracked.insert(*ov);
            }
            emit_count = emit_count.saturating_add(1);
            continue;
        }
        match module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Gamma { .. } | NodeKind::ElseHandle { .. }) if uses_tracked => {
                return None;
            }
            Some(NodeKind::Gamma { branches }) => {
                let brs = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
                let (c, out_idx) = verify_append_only_branches(module, &brs, tracked, carrier)?;
                emit_count = emit_count.saturating_add(c);
                for &ri in out_idx.as_slice() {
                    for &ov in outs.get(ri).as_slice() {
                        tracked.insert(*ov);
                    }
                }
            }
            Some(NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            }) => {
                let mut regs = vec![body];
                for arm in module.else_arms(arms).unwrap_or(&[]) {
                    regs.push(arm.handler);
                }
                if let Some(da) = default_arm {
                    regs.push(da);
                }
                let (c, out_idx) = verify_append_only_branches(module, &regs, tracked, carrier)?;
                emit_count = emit_count.saturating_add(c);
                for &ri in out_idx.as_slice() {
                    for &ov in outs.get(ri).as_slice() {
                        tracked.insert(*ov);
                    }
                }
            }
            Some(NodeKind::Theta { body })
                if let Some(slot) = ins.iter().position(|v| tracked.contains(v)) =>
            {
                if ins.iter().filter(|v| tracked.contains(v)).count() != 1 {
                    return None;
                }
                let (bp, br) = module.regions.get(body).and_then(|ireg| {
                    Some((*ireg.params.get(slot)?, *ireg.results.get(slot + 1)?))
                })?;
                let c = verify_append_only_buf(module, body, bp, br, carrier)?;
                emit_count = emit_count.saturating_add(c);
                for &ov in outs.get(slot).as_slice() {
                    tracked.insert(*ov);
                }
            }
            _ if uses_tracked => return None,
            Some(kind) => {
                let mut child_regions = Vec::new();
                push_child_regions(module, kind, false, &mut child_regions);
                if child_regions
                    .into_iter()
                    .any(|(cr, _)| region_tree_uses_any(module, cr, tracked))
                {
                    return None;
                }
            }
            None => {}
        }
    }
    Some(emit_count)
}

fn verify_append_only_branches(
    module: &ZirModule,
    brs: &[RegionId],
    outer_tracked: &FastHashSet<ValueId>,
    carrier: CarrierKind,
) -> Option<(u32, Option<usize>)> {
    let mut emit_count = 0_u32;
    let mut produced_out: Option<usize> = None;
    for (idx, &br) in brs.iter().enumerate() {
        let mut local = outer_tracked.clone();
        let c = verify_append_only_nodes_once(module, br, &mut local, carrier)?;
        let bres = module
            .regions
            .get(br)
            .map_or(&[][..], |r| r.results.as_slice());
        let mut br_hit: Option<usize> = None;
        for (ri, &rv) in bres.iter().enumerate() {
            if local.contains(&rv) {
                if br_hit.is_some() {
                    return None;
                }
                br_hit = Some(ri);
            }
        }
        if br_hit.is_none() && c > 0 {
            return None;
        }
        emit_count = emit_count.saturating_add(c);
        if idx == 0 {
            produced_out = br_hit;
        } else if br_hit != produced_out {
            return None;
        }
    }
    Some((emit_count, produced_out))
}

fn find_exclusive_consumer(
    module: &ZirModule,
    region: RegionId,
    prod: &ProducerPlan,
) -> Result<Option<ConsumerPlan>, RejectReason> {
    let reg_results = module
        .regions
        .get(region)
        .map_or(&[][..], |r| r.results.as_slice());
    let reg_nodes = module
        .regions
        .get(region)
        .map_or(&[][..], |r| r.nodes.as_slice());
    if reg_results.contains(&prod.buf_val) {
        return Err(RejectReason::EscapingIntermediate);
    }
    let mut len_nodes = Vec::new();
    let mut other_users = Vec::new();
    for &nid in reg_nodes {
        if nid == prod.outer_node || !node_tree_uses_val(module, nid, prod.buf_val) {
            continue;
        }
        let is_len = module.nodes.get(nid).is_some_and(|n| {
            matches!(
                (prod.carrier, n.kind),
                (CarrierKind::Bytes, NodeKind::Prim(PrimOp::BytesLen))
                    | (CarrierKind::Array, NodeKind::Prim(PrimOp::ArrayLen))
                    | (CarrierKind::Str, NodeKind::Prim(PrimOp::StrByteLen))
            )
        });
        if is_len {
            len_nodes.push(nid);
        } else {
            other_users.push(nid);
        }
    }
    if other_users.is_empty() && len_nodes.is_empty() {
        return Ok(None);
    }
    if len_nodes.len() != 1 || other_users.len() != 1 {
        return Err(RejectReason::EscapingIntermediate);
    }
    let len_node = len_nodes[0];
    let cons_outer = other_users[0];
    let len_val = module.node_outputs(len_node).unwrap_or(&[])[0];
    if reg_results.contains(&len_val) {
        return Err(RejectReason::EscapingIntermediate);
    }
    let Some(cons) = recognize_consumer(
        module,
        region,
        prod.buf_val,
        prod.carrier,
        len_node,
        len_val,
        cons_outer,
    ) else {
        return Ok(None);
    };
    if !consumer_len_and_guard_exclusive(module, region, &cons) {
        return Err(RejectReason::EscapingIntermediate);
    }
    Ok(Some(cons))
}
