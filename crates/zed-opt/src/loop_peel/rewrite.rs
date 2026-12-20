//! RVSDG ZIR rewriter for first-iteration `Theta` loop peeling with direct
//! folding of entry-dependent `Gamma` nodes in both the peeled prefix and
//! steady-state hot `Theta` body.

#![forbid(unsafe_code)]

use zed_hash::FxHashMap;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, NodeKind, ParamSpec, RegionId, RegionKind, ValueId,
    ZirError, ZirModule,
};

use super::analyze::PeelCandidate;

struct BranchSnap {
    params: Vec<(ValueId, EdgeFact)>,
    snaps: FxHashMap<ValueId, NodeSnap>,
    results: Vec<ValueId>,
}

struct NodeSnap {
    orig_node: NodeId,
    kind: NodeKind,
    const_val: Option<ConstVal>,
    inputs: Vec<ValueId>,
    outputs: Vec<ValueId>,
    out_facts: Vec<EdgeFact>,
    gamma_branches: Vec<BranchSnap>,
    span: Span,
}

struct CloneCtx<'a> {
    snaps: &'a FxHashMap<ValueId, NodeSnap>,
    outer_snaps: Option<&'a FxHashMap<ValueId, NodeSnap>>,
    reg_params: &'a [ValueId],
    gamma_folds: &'a FxHashMap<NodeId, (usize, usize)>,
    is_iter0: bool,
}

fn snapshot_region(module: &ZirModule, rid: RegionId) -> FxHashMap<ValueId, NodeSnap> {
    let mut map = FxHashMap::default();
    let nodes = module.regions.get(rid).map_or(&[][..], |r| &r.nodes);
    for &nid in nodes {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        let outs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        if outs.is_empty() {
            continue;
        }
        let const_val = match node.kind {
            NodeKind::Const(cid) => module.const_val(cid).cloned(),
            _ => None,
        };
        let gamma_branches = match node.kind {
            NodeKind::Gamma { branches } => snapshot_gamma_branches(module, branches),
            _ => Vec::new(),
        };
        let out_facts: Vec<EdgeFact> = outs
            .iter()
            .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
            .collect();
        let snap = NodeSnap {
            orig_node: nid,
            kind: node.kind,
            const_val,
            inputs: module.node_inputs(nid).unwrap_or(&[]).to_vec(),
            outputs: outs.clone(),
            out_facts,
            gamma_branches,
            span: module.node_span(nid).unwrap_or_else(Span::synthetic),
        };
        map.insert(outs[0], snap);
    }
    map
}

fn snapshot_gamma_branches(module: &ZirModule, branches: zed_zir::IdSpan) -> Vec<BranchSnap> {
    module
        .gamma_branches(branches)
        .unwrap_or(&[])
        .iter()
        .map(|&br| {
            let reg = module.regions.get(br);
            let params = reg
                .map_or(&[][..], |r| &r.params)
                .iter()
                .map(|&p| (p, module.edge_fact(p).cloned().unwrap_or_default()))
                .collect();
            BranchSnap {
                params,
                snaps: snapshot_region(module, br),
                results: reg.map_or_else(Vec::new, |r| r.results.clone()),
            }
        })
        .collect()
}

fn find_snap<'a>(
    primary: &'a FxHashMap<ValueId, NodeSnap>,
    fallback: Option<&'a FxHashMap<ValueId, NodeSnap>>,
    val: ValueId,
) -> Option<&'a NodeSnap> {
    if let Some(s) = primary.get(&val) {
        return Some(s);
    }
    for s in primary.values() {
        if s.outputs.contains(&val) {
            return Some(s);
        }
    }
    fallback.and_then(|fb| find_snap(fb, None, val))
}

fn clone_val(
    b: &mut ModuleBuilder,
    ctx: &CloneCtx<'_>,
    val: ValueId,
    dst: RegionId,
    vmap: &mut FxHashMap<ValueId, ValueId>,
) -> Result<ValueId, ZirError> {
    if let Some(&mapped) = vmap.get(&val) {
        return Ok(mapped);
    }
    let Some(snap) = find_snap(ctx.snaps, ctx.outer_snaps, val) else {
        return Ok(val);
    };
    let emitted: Vec<ValueId> = match snap.kind {
        NodeKind::LoadParam { index } => {
            let v = ctx
                .reg_params
                .get(index as usize)
                .map_or(val, |p| *vmap.get(p).unwrap_or(p));
            vec![v]
        }
        NodeKind::Const(_) => {
            let cv = snap.const_val.clone().unwrap_or(ConstVal::Unit);
            vec![
                b.emit_const(dst, cv, snap.out_facts[0].clone(), snap.span)?
                    .1,
            ]
        }
        NodeKind::Prim(op) => {
            let ins: Vec<ValueId> = snap
                .inputs
                .iter()
                .map(|&iv| clone_val(b, ctx, iv, dst, vmap))
                .collect::<Result<_, _>>()?;
            vec![
                b.emit_prim(dst, op, &ins, snap.out_facts[0].clone(), snap.span)?
                    .1,
            ]
        }
        NodeKind::Gamma { .. } if !snap.inputs.is_empty() && !snap.gamma_branches.is_empty() => {
            clone_gamma(b, ctx, snap, dst, vmap)?
        }
        _ => snap.outputs.clone(),
    };
    for (&old_o, &new_o) in snap.outputs.iter().zip(&emitted) {
        vmap.insert(old_o, new_o);
    }
    Ok(*vmap.get(&val).unwrap_or(&val))
}

fn fold_gamma_branch(
    b: &mut ModuleBuilder,
    ctx: &CloneCtx<'_>,
    snap: &NodeSnap,
    br: &BranchSnap,
    dst: RegionId,
    vmap: &mut FxHashMap<ValueId, ValueId>,
) -> Result<Vec<ValueId>, ZirError> {
    let mut bmap = vmap.clone();
    for ((old_p, _), &arg_v) in br.params.iter().zip(snap.inputs.iter().skip(1)) {
        let cv = clone_val(b, ctx, arg_v, dst, vmap)?;
        bmap.insert(*old_p, cv);
    }
    let br_param_ids: Vec<ValueId> = br.params.iter().map(|(p, _)| *p).collect();
    let br_ctx = CloneCtx {
        snaps: &br.snaps,
        outer_snaps: Some(ctx.snaps),
        reg_params: &br_param_ids,
        gamma_folds: ctx.gamma_folds,
        is_iter0: ctx.is_iter0,
    };
    let outs = br
        .results
        .iter()
        .map(|&r| clone_val(b, &br_ctx, r, dst, &mut bmap))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(outs)
}

fn clone_gamma(
    b: &mut ModuleBuilder,
    ctx: &CloneCtx<'_>,
    snap: &NodeSnap,
    dst: RegionId,
    vmap: &mut FxHashMap<ValueId, ValueId>,
) -> Result<Vec<ValueId>, ZirError> {
    if let Some(&(b0, b1)) = ctx.gamma_folds.get(&snap.orig_node) {
        let take_idx = if ctx.is_iter0 { b0 } else { b1 };
        if let Some(br) = snap.gamma_branches.get(take_idx) {
            return fold_gamma_branch(b, ctx, snap, br, dst, vmap);
        }
    }
    let ins: Vec<ValueId> = snap
        .inputs
        .iter()
        .map(|&iv| clone_val(b, ctx, iv, dst, vmap))
        .collect::<Result<_, _>>()?;
    let mut new_brs = Vec::with_capacity(snap.gamma_branches.len());
    for br in &snap.gamma_branches {
        let specs: Vec<ParamSpec> = br
            .params
            .iter()
            .map(|(_, f)| ParamSpec::new(f.clone()))
            .collect();
        let (nbr, nparams) = b.create_region(RegionKind::GammaBranch, &specs)?;
        let mut bmap = vmap.clone();
        for ((old_p, _), &new_p) in br.params.iter().zip(&nparams) {
            bmap.insert(*old_p, new_p);
        }
        let br_param_ids: Vec<ValueId> = br.params.iter().map(|(p, _)| *p).collect();
        let br_ctx = CloneCtx {
            snaps: &br.snaps,
            outer_snaps: Some(ctx.snaps),
            reg_params: &br_param_ids,
            gamma_folds: ctx.gamma_folds,
            is_iter0: ctx.is_iter0,
        };
        let nres: Vec<ValueId> = br
            .results
            .iter()
            .map(|&r| clone_val(b, &br_ctx, r, nbr, &mut bmap))
            .collect::<Result<_, _>>()?;
        b.set_region_results(nbr, &nres)?;
        new_brs.push(nbr);
    }
    let (_, outs) = b.emit_gamma(dst, ins[0], &ins[1..], &new_brs, &snap.out_facts, snap.span)?;
    Ok(outs)
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits residual hot Theta inside the true arm of the peel continuation Gamma"
)]
fn emit_residual_theta(
    b: &mut ModuleBuilder,
    br_true: RegionId,
    bt_params: &[ValueId],
    specs: &[ParamSpec],
    out_facts: &[EdgeFact],
    body_params: &[ValueId],
    body_results: &[ValueId],
    snaps: &FxHashMap<ValueId, NodeSnap>,
    cand: &PeelCandidate,
    span: Span,
) -> Result<Vec<ValueId>, ZirError> {
    let (tb, tparams) = b.create_region(RegionKind::ThetaBody, specs)?;
    let mut map_hot: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    for (&old_p, &new_p) in body_params.iter().zip(&tparams) {
        map_hot.insert(old_p, new_p);
    }
    let hot_ctx = CloneCtx {
        snaps,
        outer_snaps: None,
        reg_params: body_params,
        gamma_folds: &cand.gamma_folds,
        is_iter0: false,
    };
    let hot_results: Vec<ValueId> = body_results
        .iter()
        .map(|&r| clone_val(b, &hot_ctx, r, tb, &mut map_hot))
        .collect::<Result<_, _>>()?;
    b.set_region_results(tb, &hot_results)?;
    let (_, hot_outs) = b.emit_theta(br_true, tb, bt_params, out_facts, span)?;
    Ok(hot_outs)
}

pub(crate) fn peel_one(module: &mut ZirModule, cand: &PeelCandidate) -> Result<(), ZirError> {
    let span = module.node_span(cand.theta).unwrap_or_else(Span::synthetic);
    let theta_ins = module.node_inputs(cand.theta).unwrap_or(&[]).to_vec();
    let theta_outs = module.node_outputs(cand.theta).unwrap_or(&[]).to_vec();
    let out_facts: Vec<EdgeFact> = theta_outs
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();
    let specs: Vec<ParamSpec> = out_facts.iter().cloned().map(ParamSpec::new).collect();
    let body_params = module
        .regions
        .get(cand.body)
        .map_or_else(Vec::new, |r| r.params.clone());
    let body_results = module
        .regions
        .get(cand.body)
        .map_or_else(Vec::new, |r| r.results.clone());
    let snaps = snapshot_region(module, cand.body);
    let prev_len = module.regions.get(cand.region).map_or(0, |r| r.nodes.len());

    let mut b = ModuleBuilder::from_existing(std::mem::take(module));
    let mut map0: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    for (&old_p, &in_v) in body_params.iter().zip(&theta_ins) {
        map0.insert(old_p, in_v);
    }
    let ctx0 = CloneCtx {
        snaps: &snaps,
        outer_snaps: None,
        reg_params: &body_params,
        gamma_folds: &cand.gamma_folds,
        is_iter0: true,
    };
    let cont0 = clone_val(&mut b, &ctx0, body_results[0], cand.region, &mut map0)?;
    let state0: Vec<ValueId> = body_results
        .iter()
        .skip(1)
        .map(|&r| clone_val(&mut b, &ctx0, r, cand.region, &mut map0))
        .collect::<Result<_, _>>()?;
    let (br_false, bf_params) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(br_false, &bf_params)?;
    let (br_true, bt_params) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let hot_outs = emit_residual_theta(
        &mut b,
        br_true,
        &bt_params,
        &specs,
        &out_facts,
        &body_params,
        &body_results,
        &snaps,
        cand,
        span,
    )?;
    b.set_region_results(br_true, &hot_outs)?;
    let (_, final_vals) = b.emit_gamma(
        cand.region,
        cont0,
        &state0,
        &[br_false, br_true],
        &out_facts,
        span,
    )?;
    *module = b.finish();
    splice_and_replace(module, cand, prev_len, &theta_outs, &final_vals);
    Ok(())
}

fn splice_and_replace(
    module: &mut ZirModule,
    cand: &PeelCandidate,
    prev_len: usize,
    old_outs: &[ValueId],
    new_outs: &[ValueId],
) {
    if let Some(reg) = module.regions.get_mut(cand.region)
        && prev_len < reg.nodes.len()
        && let Some(pos) = reg.nodes[..prev_len].iter().position(|&n| n == cand.theta)
    {
        let tail: Vec<NodeId> = reg.nodes.drain(prev_len..).collect();
        reg.nodes.splice(pos..pos, tail);
        reg.nodes.retain(|&n| n != cand.theta);
    }
    let mut repl: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    for (&old_v, &new_v) in old_outs.iter().zip(new_outs) {
        repl.insert(old_v, new_v);
    }
    let mut stack = vec![cand.func_root];
    while let Some(rid) = stack.pop() {
        if let Some(reg) = module.regions.get_mut(rid) {
            for r in &mut reg.results {
                if let Some(&nv) = repl.get(r) {
                    *r = nv;
                }
            }
        }
        let nodes = module
            .regions
            .get(rid)
            .map_or_else(Vec::new, |r| r.nodes.clone());
        for nid in nodes {
            if let Some(node) = module.nodes.get(nid)
                && let Some(range) = node.inputs.checked_range(module.value_pool.len())
            {
                for v in &mut module.value_pool[range] {
                    if let Some(&nv) = repl.get(v) {
                        *v = nv;
                    }
                }
                match node.kind {
                    NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                    NodeKind::Gamma { branches } => {
                        stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                    }
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        stack.push(body);
                        for arm in module.else_arms(arms).unwrap_or(&[]) {
                            stack.push(arm.handler);
                        }
                        if let Some(d) = default_arm {
                            stack.push(d);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

#[cfg(test)]
#[path = "rewrite_tests.rs"]
mod err_tests;
