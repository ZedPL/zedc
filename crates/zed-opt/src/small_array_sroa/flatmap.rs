//! `flatMap` `SeqMake`/`SeqConcat` promotion helpers for [`crate::small_array_sroa`].
//!
//! Promotes `SeqMake()` + `Theta { SeqConcat(acc, SeqOrderedValues(ArrayMake(...))) }`
//! into `ArrayMake()` + `ArrayConcat(acc, ArrayMake(...))` when the accumulator
//! is provably an array value and only used by the `Theta` and region results.
//! `unroll::unroll_array_concats_in_region` then lowers `ArrayConcat` into
//! zero-temp-alloc chained `ArrayPush` ops.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use super::{MAX_SMALL_ARRAY_UNROLL_LEN, SmallArraySroaReport};
use super::{emit_const_node, emit_prim_node, splice_before_node};
use crate::loop_record_sroa::{
    count_uses_in_subtree, neutralize_dead_node, repr_conflict, val_repr,
};
use crate::wave_o8_util::{push_child_regions, push_value_pool, rewrite_uses_in_region_tree};

const MAX_LAMBDA_BODY_NODES: usize = 16;

/// Promotes `flatMap`-style `SeqMake()` + `Theta { SeqConcat(acc, SeqOrderedValues(ArrayMake(...))) }`
/// into `ArrayMake()` + `ArrayConcat(acc, ArrayMake(...))` in `parent_rid`.
pub(super) fn promote_flatmap_seq_thetas_in_region(
    module: &mut ZirModule,
    parent_rid: RegionId,
    in_crypto: &[bool],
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
        if in_crypto[body.index()] {
            continue;
        }
        try_promote_single_flatmap_theta(module, nid, body, report);
    }
}

fn find_small_array_rhs(module: &ZirModule, vid: ValueId) -> Option<ValueId> {
    let Some(ValueOrigin::NodeOutput { node, index: 0 }) = module.values.get(vid).map(|v| v.origin)
    else {
        return None;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    match (module.nodes.get(node).map(|n| n.kind), ins) {
        (Some(NodeKind::Prim(PrimOp::ArrayMake)), s) if s.len() <= MAX_SMALL_ARRAY_UNROLL_LEN => {
            Some(vid)
        }
        (Some(NodeKind::Prim(PrimOp::SeqOrderedValues)), &[inner]) => {
            find_small_array_rhs(module, inner)
        }
        _ => None,
    }
}

fn init_seq_only_used_by_theta_or_results(
    module: &ZirModule,
    root: RegionId,
    init_v: ValueId,
    theta_nid: NodeId,
) -> bool {
    let mut saw_theta = false;
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if ins.contains(&init_v) {
                if nid == theta_nid {
                    saw_theta = true;
                } else {
                    return false;
                }
            }
            if let Some(node) = module.nodes.get(nid) {
                push_child_regions(module, node.kind, false, &mut stack);
            }
        }
    }
    saw_theta
}

fn match_flatmap_seq_slot(
    module: &ZirModule,
    theta_nid: NodeId,
    body_rid: RegionId,
    init_v: ValueId,
    acc_p: ValueId,
    next_acc: ValueId,
) -> Option<(NodeId, NodeId, ValueId)> {
    let Some((
        init_reg,
        ValueOrigin::NodeOutput {
            node: init_nid,
            index: 0,
        },
    )) = module.values.get(init_v).map(|d| (d.region, d.origin))
    else {
        return None;
    };
    if module.nodes.get(init_nid).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::SeqMake))
        || !module.node_inputs(init_nid).unwrap_or(&[]).is_empty()
        || !module
            .edge_fact(init_v)
            .is_some_and(|f| matches!(f.ty, ZirType::Array(_)))
        || !init_seq_only_used_by_theta_or_results(module, init_reg, init_v, theta_nid)
    {
        return None;
    }
    let Some(ValueOrigin::NodeOutput {
        node: concat_nid,
        index: 0,
    }) = module.values.get(next_acc).map(|d| d.origin)
    else {
        return None;
    };
    if module.nodes.get(concat_nid).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::SeqConcat)) {
        return None;
    }
    let &[lhs, rhs] = module.node_inputs(concat_nid).unwrap_or(&[]) else {
        return None;
    };
    if lhs != acc_p || count_uses_in_subtree(module, body_rid, acc_p) != 1 {
        return None;
    }
    let arr_rhs = find_small_array_rhs(module, rhs)?;
    Some((init_nid, concat_nid, arr_rhs))
}

fn try_promote_single_flatmap_theta(
    module: &mut ZirModule,
    theta_nid: NodeId,
    body_rid: RegionId,
    report: &mut SmallArraySroaReport,
) {
    let (init_inputs, body_params, body_results, body_nodes) = {
        let (Some(breg), Some(ins)) = (module.regions.get(body_rid), module.node_inputs(theta_nid))
        else {
            return;
        };
        if breg.params.len() != ins.len() || breg.results.len() != breg.params.len() + 1 {
            return;
        }
        (
            ins.to_vec(),
            breg.params.clone(),
            breg.results.clone(),
            breg.nodes.clone(),
        )
    };
    for (slot, (&init_v, &acc_p)) in init_inputs.iter().zip(body_params.iter()).enumerate() {
        let Some((init_nid, concat_nid, arr_rhs)) = match_flatmap_seq_slot(
            module,
            theta_nid,
            body_rid,
            init_v,
            acc_p,
            body_results[slot + 1],
        ) else {
            continue;
        };
        if !body_nodes.contains(&concat_nid) {
            continue;
        }
        if let Some(n) = module.nodes.get_mut(init_nid) {
            n.kind = NodeKind::Prim(PrimOp::ArrayMake);
        }
        let new_in = push_value_pool(module, &[acc_p, arr_rhs]);
        if let Some(n) = module.nodes.get_mut(concat_nid) {
            n.kind = NodeKind::Prim(PrimOp::ArrayConcat);
            n.inputs = new_in;
        }
        report.concats_unrolled += 1;
    }
}

enum InlineOp {
    Const(ConstId),
    Prim(PrimOp),
}

struct InlineNodeSpec {
    op: InlineOp,
    ins: Vec<ValueId>,
    out: ValueId,
    fact: EdgeFact,
    span: Span,
}

struct LambdaInlinePlan {
    apply_nid: NodeId,
    out_vid: ValueId,
    body_params: Vec<ValueId>,
    specs: Vec<InlineNodeSpec>,
    res_vid: ValueId,
    bound_vals: Vec<ValueId>,
}

fn collect_inline_specs(
    module: &ZirModule,
    nodes: &[NodeId],
    span0: Span,
) -> Option<Vec<InlineNodeSpec>> {
    let mut specs = Vec::with_capacity(nodes.len());
    for &bn in nodes {
        let (op, &[bout]) = (
            match module.nodes.get(bn).map(|n| n.kind) {
                Some(NodeKind::Const(cid)) => InlineOp::Const(cid),
                Some(NodeKind::Prim(p)) => InlineOp::Prim(p),
                _ => return None,
            },
            module.node_outputs(bn).unwrap_or(&[]),
        ) else {
            return None;
        };
        specs.push(InlineNodeSpec {
            op,
            ins: module.node_inputs(bn).unwrap_or(&[]).to_vec(),
            out: bout,
            fact: module
                .edge_fact(bout)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown),
            span: module.node_spans.get(bn.index()).copied().unwrap_or(span0),
        });
    }
    Some(specs)
}

fn match_small_array_lambda(
    module: &ZirModule,
    parent_rid: RegionId,
    apply_nid: NodeId,
    in_crypto: &[bool],
) -> Option<LambdaInlinePlan> {
    let (Some((&callee, args)), &[out_vid]) = (
        module.node_inputs(apply_nid).unwrap_or(&[]).split_first(),
        module.node_outputs(apply_nid).unwrap_or(&[]),
    ) else {
        return None;
    };
    let Some(ValueOrigin::NodeOutput {
        node: lam_nid,
        index: 0,
    }) = module.values.get(callee).map(|d| d.origin)
    else {
        return None;
    };
    let Some(NodeKind::Lambda {
        body: lam_body,
        param_count,
        result_count: 1,
    }) = module.nodes.get(lam_nid).map(|n| n.kind)
    else {
        return None;
    };
    let caps = module.node_inputs(lam_nid).unwrap_or(&[]);
    let breg = module.regions.get(lam_body)?;
    if lam_body == parent_rid
        || in_crypto.get(lam_body.index()).copied().unwrap_or(true)
        || args.len() != param_count as usize
        || breg.params.len() != args.len() + caps.len()
        || breg.results.len() != 1
        || breg.nodes.len() > MAX_LAMBDA_BODY_NODES
    {
        return None;
    }
    let span0 = module
        .node_spans
        .get(apply_nid.index())
        .copied()
        .unwrap_or(Span::synthetic());
    let specs = collect_inline_specs(module, &breg.nodes, span0)?;
    let res_vid = breg.results[0];
    let Some(ValueOrigin::NodeOutput {
        node: res_nid,
        index: 0,
    }) = module.values.get(res_vid).map(|d| d.origin)
    else {
        return None;
    };
    if !breg.nodes.contains(&res_nid)
        || module.nodes.get(res_nid).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::ArrayMake))
        || module.node_inputs(res_nid).unwrap_or(&[]).len() > MAX_SMALL_ARRAY_UNROLL_LEN
        || repr_conflict(val_repr(module, res_vid), val_repr(module, out_vid))
    {
        return None;
    }
    let mut bound_vals = Vec::with_capacity(args.len() + caps.len());
    bound_vals.extend_from_slice(args);
    bound_vals.extend_from_slice(caps);
    Some(LambdaInlinePlan {
        apply_nid,
        out_vid,
        body_params: breg.params.clone(),
        specs,
        res_vid,
        bound_vals,
    })
}

/// Beta-reduces `Apply(Indirect, [Lambda, args...])` calls whose lambda body is
/// pure straight-line code returning a small `ArrayMake` (`0..=4` elements).
pub(super) fn beta_reduce_small_array_lambdas_in_region(
    module: &mut ZirModule,
    parent_rid: RegionId,
    in_crypto: &[bool],
    unit_cid: &mut Option<ConstId>,
    report: &mut SmallArraySroaReport,
) {
    let nodes = module
        .regions
        .get(parent_rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    for nid in nodes {
        let is_indirect = matches!(
            module.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::Apply {
                target: ApplyTarget::Indirect
            })
        );
        if !is_indirect {
            continue;
        }
        let Some(plan) = match_small_array_lambda(module, parent_rid, nid, in_crypto) else {
            continue;
        };
        let mut env: FastHashMap<ValueId, ValueId> = plan
            .body_params
            .iter()
            .copied()
            .zip(plan.bound_vals.iter().copied())
            .collect();
        let mut emitted = Vec::with_capacity(plan.specs.len());
        for spec in plan.specs {
            let mapped_ins: Vec<ValueId> = spec
                .ins
                .iter()
                .map(|v| env.get(v).copied().unwrap_or(*v))
                .collect();
            let (new_n, new_v) = match spec.op {
                InlineOp::Const(cid) => {
                    emit_const_node(module, parent_rid, cid, spec.fact, spec.span)
                }
                InlineOp::Prim(op) => {
                    emit_prim_node(module, parent_rid, op, &mapped_ins, spec.fact, spec.span)
                }
            };
            emitted.push(new_n);
            env.insert(spec.out, new_v);
        }
        let mapped_res = env.get(&plan.res_vid).copied().unwrap_or(plan.res_vid);
        splice_before_node(module, parent_rid, plan.apply_nid, &emitted);
        let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
        neutralize_dead_node(module, plan.apply_nid, cid);
        rewrite_uses_in_region_tree(module, parent_rid, plan.out_vid, mapped_res);
        report.lambdas_inlined += 1;
    }
}
