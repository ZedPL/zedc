//! Unrolling helpers for [`crate::small_array_sroa`]:
//! - small counted `0..k` element-read `Theta` loops (`1 <= k <= 4`),
//! - small `ArrayConcat(acc, ArrayMake(e_0..e_{k-1}))` chains (`0 <= k <= 4`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstId, ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule,
};

use super::{
    MAX_SMALL_ARRAY_UNROLL_LEN, SmallArrayMap, SmallArraySroaReport, const_int_i128,
    emit_const_node, emit_prim_node, is_known_array_value, singleton_int_fact, splice_before_node,
};
use crate::loop_record_sroa::{neutralize_dead_node, repr_conflict, val_repr};
use crate::wave_o8_util::{rewrite_uses_in_region_tree, rewrite_uses_map_in_region_tree};

const MAX_THETA_BODY_NODES: usize = 16;

fn emit_const_int(module: &mut ZirModule, rid: RegionId, v: i128, span: Span) -> (NodeId, ValueId) {
    let cid = module.consts.push(ConstVal::Int(Int::from(v)));
    emit_const_node(module, rid, cid, singleton_int_fact(v), span)
}

/// Unrolls `ArrayConcat(acc, ArrayMake(e_0..e_{k-1}))` (`0 <= k <= 4`) when
/// `acc` is provably an `Array` value, into `acc` (for `k == 0`) or `k` chained
/// `ArrayPush` nodes directly before the `ArrayConcat`.
pub(super) fn unroll_array_concats_in_region(
    module: &mut ZirModule,
    parent_rid: RegionId,
    makes: &SmallArrayMap,
    unit_cid: &mut Option<ConstId>,
    report: &mut SmallArraySroaReport,
) {
    let nodes = module
        .regions
        .get(parent_rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    for nid in nodes {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        if node.kind != NodeKind::Prim(PrimOp::ArrayConcat) {
            continue;
        }
        let ins = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let ([acc, rhs], [out_vid]) = (ins.as_slice(), outs.as_slice()) else {
            continue;
        };
        let Some((_, elems)) = makes.get(rhs) else {
            continue;
        };
        if elems.len() > MAX_SMALL_ARRAY_UNROLL_LEN || !is_known_array_value(module, *acc) {
            continue;
        }
        let out_fact = module
            .edge_fact(*out_vid)
            .cloned()
            .unwrap_or_else(EdgeFact::unknown);
        if repr_conflict(val_repr(module, *acc), out_fact.value_repr()) {
            continue;
        }
        let span = module
            .node_spans
            .get(nid.index())
            .copied()
            .unwrap_or(Span::synthetic());
        let mut emitted = Vec::with_capacity(elems.len());
        let mut cur = *acc;
        for &ev in elems {
            let (pn, pv) = emit_prim_node(
                module,
                parent_rid,
                PrimOp::ArrayPush,
                &[cur, ev],
                out_fact.clone(),
                span,
            );
            emitted.push(pn);
            cur = pv;
        }
        splice_before_node(module, parent_rid, nid, &emitted);
        let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
        neutralize_dead_node(module, nid, cid);
        rewrite_uses_in_region_tree(module, parent_rid, *out_vid, cur);
        report.concats_unrolled += 1;
    }
}

enum ThetaStepOp {
    FoldedGet,
    Const(ConstId),
    Prim(PrimOp),
}

struct ThetaStepSpec {
    op: ThetaStepOp,
    ins: Vec<ValueId>,
    out: ValueId,
    fact: EdgeFact,
    span: Span,
}

struct ThetaUnrollPlan {
    theta_nid: NodeId,
    elems: Vec<ValueId>,
    idx_slot: usize,
    init_inputs: Vec<ValueId>,
    theta_outputs: Vec<ValueId>,
    body_params: Vec<ValueId>,
    steps: Vec<ThetaStepSpec>,
    body_results: Vec<ValueId>,
}

fn match_inc_by_one(module: &ZirModule, vid: ValueId, idx_p: ValueId) -> bool {
    let Some(ValueOrigin::NodeOutput { node, index: 0 }) = module.values.get(vid).map(|d| d.origin)
    else {
        return false;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    module.nodes.get(node).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::Add))
        && matches!(ins, &[a, b] if (a == idx_p && const_int_i128(module, b) == Some(1))
            || (b == idx_p && const_int_i128(module, a) == Some(1)))
}

fn match_lt_bound(module: &ZirModule, cond: ValueId, next_idx: ValueId, k: usize) -> bool {
    let (Ok(k_i128), Some(ValueOrigin::NodeOutput { node, index: 0 })) =
        (i128::try_from(k), module.values.get(cond).map(|d| d.origin))
    else {
        return false;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    match module.nodes.get(node).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::Lt)) => {
            matches!(ins, &[a, b] if a == next_idx && const_int_i128(module, b) == Some(k_i128))
        }
        Some(NodeKind::Prim(PrimOp::Gt)) => {
            matches!(ins, &[a, b] if b == next_idx && const_int_i128(module, a) == Some(k_i128))
        }
        _ => false,
    }
}

fn match_else_array_get(
    module: &ZirModule,
    bn: NodeId,
    eh_body: RegionId,
) -> Option<(ValueId, ValueId, ValueId)> {
    let eh_reg = module.regions.get(eh_body)?;
    let (&[eh_out], &[get_nid]) = (
        module.node_outputs(bn).unwrap_or(&[]),
        eh_reg.nodes.as_slice(),
    ) else {
        return None;
    };
    let (&[raw_a, raw_i], &[get_out]) = (
        module.node_inputs(get_nid).unwrap_or(&[]),
        module.node_outputs(get_nid).unwrap_or(&[]),
    ) else {
        return None;
    };
    if module.nodes.get(get_nid).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::ArrayGet))
        || eh_reg.results.as_slice() != [get_out]
    {
        return None;
    }
    let eh_ins = module.node_inputs(bn).unwrap_or(&[]);
    let resolve = |v: ValueId| {
        eh_reg
            .params
            .iter()
            .position(|&p| p == v)
            .and_then(|p| eh_ins.get(p).copied())
            .unwrap_or(v)
    };
    Some((resolve(raw_a), resolve(raw_i), eh_out))
}

fn scan_theta_body_for_array(
    module: &ZirModule,
    body_nodes: &[NodeId],
    idx_p: ValueId,
    makes: &SmallArrayMap,
    inv_params: &FastHashMap<ValueId, ValueId>,
) -> Option<(ValueId, Option<ValueId>)> {
    let mut target: Option<(ValueId, Option<ValueId>)> = None;
    for &bn in body_nodes {
        let ins = module.node_inputs(bn).unwrap_or(&[]);
        let kind = module.nodes.get(bn).map(|n| n.kind);
        let get_match = match kind {
            Some(NodeKind::Prim(PrimOp::ArrayGet)) => {
                match (ins, module.node_outputs(bn).unwrap_or(&[])) {
                    (&[a, i], &[out]) => Some((a, i, out)),
                    _ => None,
                }
            }
            Some(NodeKind::ElseHandle { body, .. }) => match_else_array_get(module, bn, body),
            Some(NodeKind::Const(_) | NodeKind::Prim(_)) => None,
            _ => return None,
        };
        if let Some((raw_a, i, g_out)) = get_match
            && i == idx_p
        {
            let (arr_v, arr_p) = if makes.contains_key(&raw_a) {
                (raw_a, None)
            } else if let Some(&outer_a) = inv_params.get(&raw_a) {
                (outer_a, Some(raw_a))
            } else {
                return None;
            };
            let (_, elems) = makes.get(&arr_v)?;
            if elems.is_empty()
                || elems.len() > MAX_SMALL_ARRAY_UNROLL_LEN
                || elems
                    .iter()
                    .any(|&ev| repr_conflict(val_repr(module, ev), val_repr(module, g_out)))
                || matches!(target, Some((prev, _)) if prev != arr_v)
            {
                return None;
            }
            target = Some((arr_v, arr_p));
        } else if matches!(kind, Some(NodeKind::ElseHandle { .. }))
            || ins
                .iter()
                .any(|v| makes.contains_key(v) || inv_params.contains_key(v))
        {
            return None;
        }
    }
    target
}

fn analyze_counted_theta(
    module: &ZirModule,
    theta_nid: NodeId,
    body_rid: RegionId,
    makes: &SmallArrayMap,
) -> Option<ThetaUnrollPlan> {
    let breg = module.regions.get(body_rid)?;
    if breg.nodes.len() > MAX_THETA_BODY_NODES || breg.params.is_empty() {
        return None;
    }
    let init_inputs = module.node_inputs(theta_nid).unwrap_or(&[]).to_vec();
    let theta_outputs = module.node_outputs(theta_nid).unwrap_or(&[]).to_vec();
    if breg.params.len() != init_inputs.len()
        || breg.results.len() != breg.params.len() + 1
        || theta_outputs.len() != breg.params.len()
    {
        return None;
    }
    let idx_slot = init_inputs.iter().enumerate().find_map(|(slot, &iv)| {
        (const_int_i128(module, iv) == Some(0)
            && match_inc_by_one(module, breg.results[slot + 1], breg.params[slot]))
        .then_some(slot)
    })?;
    let idx_p = breg.params[idx_slot];
    let mut inv_params = FastHashMap::default();
    for (slot, (&iv, &p)) in init_inputs.iter().zip(breg.params.iter()).enumerate() {
        if makes.contains_key(&iv) && breg.results[slot + 1] == p {
            inv_params.insert(p, iv);
        }
    }
    let (arr_val, arr_param) =
        scan_theta_body_for_array(module, &breg.nodes, idx_p, makes, &inv_params)?;
    let (_, elems) = makes.get(&arr_val)?;
    if !match_lt_bound(
        module,
        breg.results[0],
        breg.results[idx_slot + 1],
        elems.len(),
    ) {
        return None;
    }
    let span0 = module
        .node_spans
        .get(theta_nid.index())
        .copied()
        .unwrap_or(Span::synthetic());
    let steps = collect_theta_steps(module, &breg.nodes, arr_val, arr_param, idx_p, span0)?;
    Some(ThetaUnrollPlan {
        theta_nid,
        elems: elems.clone(),
        idx_slot,
        init_inputs,
        theta_outputs,
        body_params: breg.params.clone(),
        steps,
        body_results: breg.results.clone(),
    })
}

fn collect_theta_steps(
    module: &ZirModule,
    nodes: &[NodeId],
    arr_val: ValueId,
    arr_param: Option<ValueId>,
    idx_p: ValueId,
    span0: Span,
) -> Option<Vec<ThetaStepSpec>> {
    let is_target_arr = |a: ValueId| a == arr_val || Some(a) == arr_param;
    let mut steps = Vec::with_capacity(nodes.len());
    for &bn in nodes {
        let &[bout] = module.node_outputs(bn).unwrap_or(&[]) else {
            return None;
        };
        let bins = module.node_inputs(bn).unwrap_or(&[]).to_vec();
        let is_folded_get = matches!(bins.as_slice(), &[a, i] if is_target_arr(a) && i == idx_p);
        let op = match module.nodes.get(bn).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::ArrayGet)) if is_folded_get => ThetaStepOp::FoldedGet,
            Some(NodeKind::ElseHandle { body, .. })
                if match_else_array_get(module, bn, body)
                    .is_some_and(|(a, i, _)| is_target_arr(a) && i == idx_p) =>
            {
                ThetaStepOp::FoldedGet
            }
            Some(NodeKind::Const(cid)) => ThetaStepOp::Const(cid),
            Some(NodeKind::Prim(p)) => ThetaStepOp::Prim(p),
            _ => return None,
        };
        steps.push(ThetaStepSpec {
            op,
            ins: bins,
            out: bout,
            fact: module
                .edge_fact(bout)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown),
            span: module.node_spans.get(bn.index()).copied().unwrap_or(span0),
        });
    }
    Some(steps)
}

fn clone_theta_iteration(
    module: &mut ZirModule,
    parent_rid: RegionId,
    plan: &ThetaUnrollPlan,
    iter_j: usize,
    cur_state: &[ValueId],
    emitted: &mut Vec<NodeId>,
) -> Vec<ValueId> {
    let mut env: FastHashMap<ValueId, ValueId> = plan
        .body_params
        .iter()
        .copied()
        .zip(cur_state.iter().copied())
        .collect();
    let span0 = module
        .node_spans
        .get(plan.theta_nid.index())
        .copied()
        .unwrap_or(Span::synthetic());
    let (cn, cv) = emit_const_int(
        module,
        parent_rid,
        i128::try_from(iter_j).unwrap_or(0),
        span0,
    );
    emitted.push(cn);
    env.insert(plan.body_params[plan.idx_slot], cv);
    for step in &plan.steps {
        let mapped_ins: Vec<ValueId> = step
            .ins
            .iter()
            .map(|v| env.get(v).copied().unwrap_or(*v))
            .collect();
        let out_v = match step.op {
            ThetaStepOp::FoldedGet => plan.elems[iter_j],
            ThetaStepOp::Const(cid) => {
                let (n, v) = emit_const_node(module, parent_rid, cid, step.fact.clone(), step.span);
                emitted.push(n);
                v
            }
            ThetaStepOp::Prim(op) => {
                let (n, v) = emit_prim_node(
                    module,
                    parent_rid,
                    op,
                    &mapped_ins,
                    step.fact.clone(),
                    step.span,
                );
                emitted.push(n);
                v
            }
        };
        env.insert(step.out, out_v);
    }
    plan.body_results[1..]
        .iter()
        .map(|rv| env.get(rv).copied().unwrap_or(*rv))
        .collect()
}

/// Unrolls small counted `0..k` `Theta` loops (`1 <= k <= 4`) reading an
/// `ArrayMake` from `parent_rid` into straight-line ops before the `Theta`.
pub(super) fn unroll_counted_thetas_in_region(
    module: &mut ZirModule,
    parent_rid: RegionId,
    makes: &SmallArrayMap,
    report: &mut SmallArraySroaReport,
) {
    let nodes = module
        .regions
        .get(parent_rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    for nid in nodes {
        let Some(NodeKind::Theta { body }) = module.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        let Some(plan) = analyze_counted_theta(module, nid, body, makes) else {
            continue;
        };
        let mut emitted = Vec::new();
        let mut cur_state = plan.init_inputs.clone();
        for j in 0..plan.elems.len() {
            cur_state =
                clone_theta_iteration(module, parent_rid, &plan, j, &cur_state, &mut emitted);
        }
        splice_before_node(module, parent_rid, plan.theta_nid, &emitted);
        let mut repl = FastHashMap::default();
        for (&out_v, &final_v) in plan.theta_outputs.iter().zip(cur_state.iter()) {
            repl.insert(out_v, final_v);
        }
        if let Some(reg) = module.regions.get_mut(parent_rid) {
            reg.nodes.retain(|&n| n != plan.theta_nid);
        }
        rewrite_uses_map_in_region_tree(module, parent_rid, &repl);
        report.theta_loops_unrolled += 1;
    }
}
