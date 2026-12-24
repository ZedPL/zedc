//! Cross-function `local` stage inlining and fusion for multi-stage codec pipelines.
//!
//! Speculatively inlines a pure leaf `Direct(callee)` carrier producer (and optional
//! single `Direct(consumer)` leaf) inside `enclosing`, normalizes any `[Bytes]`/`.fold`
//! chunks, runs pairwise push-automaton fusion, and commits only if ZIR validation and
//! `ElseHandle` atom-order invariance (`verify_carrier_codec_cert`) both hold.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType,
    validate_module,
};

use crate::codec_fuse::cert::CodecStageSummary;
use crate::codec_fuse::clone::{clone_node_into, push_region_pool};
use crate::codec_fuse::fold_norm::normalize_array_fold_concat_cand;
use crate::codec_fuse::fuse_pair::{fuse_producer_consumer, neutralize_1out_node};
use crate::codec_fuse::graph::scan_region_stage_graph;
use crate::codec_fuse::scan::node_tree_uses_val;
use crate::codec_fuse::scan_real::collect_else_atom_sequence;
use crate::codec_fuse::unroll_undo::{
    collapse_unrolled_thetas_in_func, reconcile_unrolled_else_atoms,
};
use crate::wave_o8_util::{push_child_regions, push_value_pool, rewrite_uses_in_region_tree};

/// Precomputed `O(N)` per-function leaf/loop summary eliminating quadratic
/// speculative `ZirModule::clone` in [`try_fuse_direct_callee_producer`].
pub(super) struct LeafStageSummary {
    is_pure_leaf: Vec<bool>,
    has_theta: Vec<bool>,
    has_carrier_emit: Vec<bool>,
    has_carrier_read: Vec<bool>,
}

pub(super) fn is_carrier_emit_node(module: &ZirModule, nid: NodeId, kind: NodeKind) -> bool {
    match kind {
        NodeKind::Prim(
            PrimOp::ArrayPush
            | PrimOp::ArrayConcat
            | PrimOp::BytesConcat
            | PrimOp::SeqConcat
            | PrimOp::StrJoin,
        ) => true,
        NodeKind::Prim(PrimOp::Add) => module
            .node_outputs(nid)
            .and_then(|o| o.first().copied())
            .and_then(|v| module.edge_fact(v))
            .is_some_and(|f| f.ty == ZirType::Str),
        _ => false,
    }
}

fn is_carrier_read_node(kind: NodeKind) -> bool {
    use PrimOp as P;
    matches!(
        kind,
        NodeKind::Prim(
            P::BytesGet
                | P::ArrayGet
                | P::StrByteAt
                | P::BytesLen
                | P::ArrayLen
                | P::StrByteLen
                | P::StrJoin
        )
    )
}

impl LeafStageSummary {
    /// Computes per-function purity, `Theta`, and carrier emit/read presence in one linear pass.
    pub(super) fn build(module: &ZirModule) -> Self {
        let foreign: FastHashSet<FuncId> =
            module.foreign_imports.iter().map(|fi| fi.func).collect();
        let n = module.funcs.len();
        let (mut is_pure_leaf, mut has_theta) = (vec![false; n], vec![false; n]);
        let (mut has_carrier_emit, mut has_carrier_read) = (vec![false; n], vec![false; n]);
        let mut stack = Vec::new();
        for (fid, fdef) in module.funcs.iter_enumerated() {
            if module.is_cryptosafe_func(fid) || foreign.contains(&fid) {
                continue;
            }
            stack.clear();
            stack.push((fdef.body, false));
            let (mut impure, mut theta, mut emit, mut read) = (false, false, false, false);
            'walk: while let Some((rid, _)) = stack.pop() {
                for reg in module.regions.get(rid).as_slice() {
                    for &nid in &reg.nodes {
                        for node in module.nodes.get(nid).as_slice() {
                            if matches!(
                                node.kind,
                                NodeKind::PortCall { .. } | NodeKind::Apply { .. }
                            ) {
                                impure = true;
                                break 'walk;
                            }
                            theta |= matches!(node.kind, NodeKind::Theta { .. });
                            emit |= is_carrier_emit_node(module, nid, node.kind);
                            read |= is_carrier_read_node(node.kind);
                            push_child_regions(module, node.kind, false, &mut stack);
                        }
                    }
                }
            }
            if !impure {
                let i = fid.index();
                (
                    is_pure_leaf[i],
                    has_theta[i],
                    has_carrier_emit[i],
                    has_carrier_read[i],
                ) = (true, theta, emit, read);
            }
        }
        Self {
            is_pure_leaf,
            has_theta,
            has_carrier_emit,
            has_carrier_read,
        }
    }

    fn is_leaf_producer(&self, caller: FuncId, callee: FuncId) -> bool {
        let i = callee.index();
        callee != caller
            && self.is_pure_leaf.get(i).copied().unwrap_or(false)
            && self.has_theta.get(i).copied().unwrap_or(false)
            && self.has_carrier_emit.get(i).copied().unwrap_or(false)
    }

    fn is_leaf_consumer(&self, caller: FuncId, callee: FuncId) -> bool {
        let i = callee.index();
        callee != caller
            && self.is_pure_leaf.get(i).copied().unwrap_or(false)
            && self.has_theta.get(i).copied().unwrap_or(false)
            && self.has_carrier_read.get(i).copied().unwrap_or(false)
    }
}

/// Attempts cross-function `Direct(callee)` producer -> consumer fusion inside
/// `enclosing` (`caller_func`), returning the validated candidate module and
/// summary without mutating `module` until the caller commits.
pub(super) fn try_fuse_direct_callee_producer(
    module: &ZirModule,
    enclosing: RegionId,
    caller_func: FuncId,
    is_crypto: bool,
    leaf_summary: &LeafStageSummary,
) -> Option<(ZirModule, CodecStageSummary)> {
    if is_crypto {
        return None;
    }
    let caller_body = module.funcs.get(caller_func)?.body;
    let reg = module.regions.get(enclosing)?;
    let (nodes, reg_results) = (reg.nodes.clone(), reg.results.clone());
    let mut pre_else_atoms: Option<Vec<zed_intern::SymId>> = None;
    for (idx, &apply_nid) in nodes.iter().enumerate() {
        let Some(NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        }) = module.nodes.get(apply_nid).map(|n| n.kind)
        else {
            continue;
        };
        if !leaf_summary.is_leaf_producer(caller_func, callee) {
            continue;
        }
        let outs = module.node_outputs(apply_nid).unwrap_or(&[]);
        if outs.len() != 1 || reg_results.contains(&outs[0]) {
            continue;
        }
        let buf_val = outs[0];
        let is_carrier = module
            .edge_fact(buf_val)
            .is_some_and(|f| matches!(f.ty, ZirType::Bytes | ZirType::Array(_) | ZirType::Str));
        if !is_carrier
            || !has_potential_loop_consumer(
                module,
                &nodes[idx + 1..],
                buf_val,
                caller_func,
                leaf_summary,
            )
        {
            continue;
        }
        let pre =
            pre_else_atoms.get_or_insert_with(|| collect_else_atom_sequence(module, caller_body));
        if let Some((cand, summary)) = try_inline_and_fuse_candidate(
            module,
            enclosing,
            caller_func,
            caller_body,
            apply_nid,
            callee,
            buf_val,
            pre,
            leaf_summary,
        ) {
            return Some((cand, summary));
        }
    }
    None
}

fn node_tree_has_theta_and_read(module: &ZirModule, root_nid: NodeId) -> bool {
    let Some(root_kind) = module.nodes.get(root_nid).map(|n| n.kind) else {
        return false;
    };
    let mut has_theta = matches!(root_kind, NodeKind::Theta { .. });
    let mut has_read = is_carrier_read_node(root_kind);
    let mut stack = Vec::new();
    push_child_regions(module, root_kind, false, &mut stack);
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for n in module.nodes.get(nid).as_slice() {
                    has_theta |= matches!(n.kind, NodeKind::Theta { .. });
                    has_read |= is_carrier_read_node(n.kind);
                    if has_theta && has_read {
                        return true;
                    }
                    push_child_regions(module, n.kind, false, &mut stack);
                }
            }
        }
    }
    has_theta && has_read
}

fn has_potential_loop_consumer(
    module: &ZirModule,
    tail_nodes: &[NodeId],
    buf_val: ValueId,
    caller_func: FuncId,
    leaf_summary: &LeafStageSummary,
) -> bool {
    for &nid in tail_nodes {
        let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        match kind {
            NodeKind::Apply {
                target: ApplyTarget::Direct(c_callee),
            } if leaf_summary.is_leaf_consumer(caller_func, c_callee)
                && module
                    .node_inputs(nid)
                    .is_some_and(|ins| ins.contains(&buf_val)) =>
            {
                return true;
            }
            NodeKind::Theta { .. } | NodeKind::Gamma { .. } | NodeKind::ElseHandle { .. }
                if node_tree_uses_val(module, nid, buf_val)
                    && node_tree_has_theta_and_read(module, nid) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

#[expect(
    clippy::too_many_arguments,
    reason = "speculative cross-function inline + fuse candidate verifier"
)]
fn try_inline_and_fuse_candidate(
    module: &ZirModule,
    enclosing: RegionId,
    caller_func: FuncId,
    caller_body: RegionId,
    apply_nid: NodeId,
    callee: FuncId,
    buf_val: ValueId,
    pre_else_atoms: &[zed_intern::SymId],
    leaf_summary: &LeafStageSummary,
) -> Option<(ZirModule, CodecStageSummary)> {
    let mut cand = module.clone();
    let prod_out = inline_callee_before_apply(&mut cand, enclosing, apply_nid, callee, buf_val)?;
    if let Some((c_apply, c_callee, c_out)) =
        find_single_direct_consumer(&cand, enclosing, prod_out)
        && leaf_summary.is_leaf_consumer(caller_func, c_callee)
    {
        inline_callee_before_apply(&mut cand, enclosing, c_apply, c_callee, c_out)?;
    }
    let (enclosing, caller_body) = if enclosing == caller_body
        && collapse_unrolled_thetas_in_func(&mut cand, caller_func) > 0
    {
        let body = cand.funcs.get(caller_func)?.body;
        (body, body)
    } else {
        (enclosing, caller_body)
    };
    if let Some((c2, _, _)) = normalize_array_fold_concat_cand(&cand, enclosing, false) {
        cand = c2;
    }
    let sg = scan_region_stage_graph(&cand, enclosing, false);
    let (prod, cons) = sg.next_pair?;
    fuse_producer_consumer(&mut cand, enclosing, &prod, &cons)?;
    if collect_else_atom_sequence(&cand, caller_body) != pre_else_atoms
        && matches!(
            cand.nodes.get(cons.elem_get_node).map(|n| n.kind),
            Some(NodeKind::ElseHandle { .. })
        )
    {
        demote_dead_else_to_gamma(&mut cand, cons.elem_get_node, cons.guard_cond_node);
    }
    if !reconcile_unrolled_else_atoms(&mut cand, caller_body, pre_else_atoms)
        || validate_module(&cand).is_err()
    {
        return None;
    }
    Some((
        cand,
        CodecStageSummary {
            func: caller_func,
            producer_role: prod.role,
            consumer_role: cons.role,
            carrier: prod.carrier,
            emit_sites_rewritten: prod.emit_sites,
            carried_state_slots: cons.state_slots.len() as u32,
            has_early_stop: cons.early_stop_pred.is_some(),
        },
    ))
}

fn find_single_direct_consumer(
    module: &ZirModule,
    enclosing: RegionId,
    buf_val: ValueId,
) -> Option<(NodeId, FuncId, ValueId)> {
    let mut hit = None;
    for &nid in module
        .regions
        .get(enclosing)
        .map_or(&[][..], |r| r.nodes.as_slice())
    {
        if !node_tree_uses_val(module, nid, buf_val) {
            continue;
        }
        let Some(NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        }) = module.nodes.get(nid).map(|n| n.kind)
        else {
            return None;
        };
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        if hit.is_some() || outs.is_empty() {
            return None;
        }
        hit = Some((nid, callee, outs[0]));
    }
    hit
}

fn inline_callee_before_apply(
    module: &mut ZirModule,
    enclosing: RegionId,
    apply_nid: NodeId,
    callee: FuncId,
    apply_out: ValueId,
) -> Option<ValueId> {
    let cbody = module.funcs.get(callee).map_or(enclosing, |f| f.body);
    let reg = module.regions.get(cbody)?;
    let (c_params, c_nodes, c_results) =
        (reg.params.clone(), reg.nodes.clone(), reg.results.clone());
    let apply_ins = module.node_inputs(apply_nid).unwrap_or(&[]).to_vec();
    if c_params.len() != apply_ins.len() || c_results.len() != 1 {
        return None;
    }
    let mut vmap: FastHashMap<ValueId, ValueId> = c_params.into_iter().zip(apply_ins).collect();
    let live = backward_live_nodes(module, &c_nodes, c_results[0]);
    let prev_len = module.regions.get(enclosing).map_or(0, |r| r.nodes.len());
    for nid in c_nodes {
        if live.contains(&nid) {
            clone_node_into(module, nid, enclosing, &mut vmap)?;
        }
    }
    let new_res = vmap.get(&c_results[0]).copied().unwrap_or(c_results[0]);
    for reg in module.regions.get_mut(enclosing).as_mut_slice() {
        let cloned: Vec<NodeId> = reg.nodes.drain(prev_len..).collect();
        let pos = reg.nodes.iter().position(|&n| n == apply_nid).unwrap_or(0);
        reg.nodes.splice(pos..pos, cloned);
    }
    rewrite_uses_in_region_tree(module, enclosing, apply_out, new_res);
    let unit_cid = module.consts.push(ConstVal::Unit);
    neutralize_1out_node(module, apply_nid, unit_cid, ZirType::Unit);
    Some(new_res)
}

pub(super) fn demote_dead_else_to_gamma(
    module: &mut ZirModule,
    else_nid: NodeId,
    guard_cond_node: Option<NodeId>,
) {
    let Some(NodeKind::ElseHandle {
        body,
        arms,
        default_arm: None,
    }) = module.nodes.get(else_nid).map(|n| n.kind)
    else {
        return;
    };
    let handlers: Vec<RegionId> = module
        .else_arms(arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| a.handler)
        .collect();
    let Some(pred_v) = guard_cond_node
        .and_then(|g| module.node_outputs(g))
        .and_then(|o| o.first().copied())
    else {
        return;
    };
    if handlers.len() != 1 {
        return;
    }
    let h_rid = handlers[0];
    let h_params = module
        .regions
        .get(h_rid)
        .map(|r| r.params.clone())
        .unwrap_or_default();
    if h_params.len() > 1 {
        return;
    }
    for breg in module.regions.get_mut(body).as_mut_slice() {
        breg.kind = zed_zir::RegionKind::GammaBranch;
    }
    for hreg in module.regions.get_mut(h_rid).as_mut_slice() {
        hreg.kind = zed_zir::RegionKind::GammaBranch;
    }
    let mut gamma_ins = vec![pred_v];
    if let Some(&p0) = h_params.first() {
        for ef in module.edge_facts.get_mut(p0.index()).as_mut_slice() {
            **ef = zed_zir::EdgeFact::typed(ZirType::Bool);
        }
        let bp = module.values.push(zed_zir::ValueDef {
            region: body,
            origin: zed_zir::ValueOrigin::RegionParam {
                region: body,
                index: 0,
            },
            name: None,
        });
        module
            .edge_facts
            .push(zed_zir::EdgeFact::typed(ZirType::Bool));
        for breg in module.regions.get_mut(body).as_mut_slice() {
            breg.params.push(bp);
        }
        gamma_ins.push(pred_v);
    }
    let branches = push_region_pool(module, &[body, h_rid]);
    let ins = push_value_pool(module, &gamma_ins);
    for n in module.nodes.get_mut(else_nid).as_mut_slice() {
        n.kind = NodeKind::Gamma { branches };
        n.inputs = ins;
    }
}

fn backward_live_nodes(
    module: &ZirModule,
    nodes: &[NodeId],
    root_val: ValueId,
) -> FastHashSet<NodeId> {
    let mut live_vals = FastHashSet::default();
    let mut live_nodes = FastHashSet::default();
    live_vals.insert(root_val);
    for &nid in nodes.iter().rev() {
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        if outs.iter().any(|v| live_vals.contains(v)) {
            live_nodes.insert(nid);
            collect_node_used_vals(module, nid, &mut live_vals);
        }
    }
    live_nodes
}

fn collect_node_used_vals(module: &ZirModule, nid: NodeId, out: &mut FastHashSet<ValueId>) {
    let mut stack = vec![nid];
    while let Some(cur) = stack.pop() {
        out.extend(module.node_inputs(cur).unwrap_or(&[]).iter().copied());
        for n in module.nodes.get(cur).as_slice() {
            let mut regs = Vec::new();
            crate::wave_o8_util::push_child_regions(module, n.kind, false, &mut regs);
            for (rid, _) in regs {
                for r in module.regions.get(rid).as_slice() {
                    out.extend(r.results.iter().copied());
                    stack.extend(r.nodes.iter().copied());
                }
            }
        }
    }
}
