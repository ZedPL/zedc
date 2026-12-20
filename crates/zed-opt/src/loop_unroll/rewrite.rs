//! RVSDG ZIR rewriter for counted `Theta` `2x`/`4x` loop unrolling with exact
//! scalar remainder epilogue (`!has_bulk || i_mid < bound`).

#![forbid(unsafe_code)]

use zed_hash::FxHashMap;
use zed_span::Span;
use zed_zir::{
    EdgeFact, NodeId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirError,
    ZirModule, ZirType, compact_module_funcs,
};

use super::LoopUnrollReport;
use super::analyze::UnrollCandidate;
use super::clone::{EmitCtx, RegionSnap, clone_region_nodes, snapshot_region};

/// Applies all verified `UnrollCandidate`s to `module`, replacing each `Theta`
/// with a `U`-unrolled bulk `Theta` + exact scalar remainder epilogue.
pub(super) fn apply_unroll_candidates(
    module: &mut ZirModule,
    candidates: &[UnrollCandidate],
    report: &mut LoopUnrollReport,
) -> Result<(), ZirError> {
    for cand in candidates {
        unroll_one(module, cand)?;
        if cand.factor == 4 {
            report.loops_unrolled_4x += 1;
        } else {
            report.loops_unrolled_2x += 1;
        }
    }
    compact_module_funcs(module)
}

fn unroll_one(module: &mut ZirModule, cand: &UnrollCandidate) -> Result<(), ZirError> {
    let span = module.node_span(cand.theta).unwrap_or_else(Span::synthetic);
    let theta_ins = module.node_inputs(cand.theta).unwrap_or(&[]).to_vec();
    let theta_outs = module.node_outputs(cand.theta).unwrap_or(&[]).to_vec();
    let out_facts: Vec<EdgeFact> = theta_outs
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();
    let specs: Vec<ParamSpec> = out_facts.iter().cloned().map(ParamSpec::new).collect();
    let body_snap = snapshot_region(module, cand.body);
    let prev_len = module.regions.get(cand.region).map_or(0, |r| r.nodes.len());

    let mut ctx = EmitCtx::new(std::mem::take(module));
    let u_val = ctx.emit_int(cand.region, i64::from(cand.factor), span);
    let iv_plus_u = ctx.emit_op(
        cand.region,
        PrimOp::Add,
        &[theta_ins[cand.iv_slot], u_val],
        ZirType::Int,
        span,
    );
    let has_bulk = ctx.emit_op(
        cand.region,
        PrimOp::Le,
        &[iv_plus_u, cand.bound],
        ZirType::Bool,
        span,
    );
    let mid_vals = ctx.emit_guarded_gamma(
        cand.region,
        has_bulk,
        &theta_ins,
        &specs,
        &out_facts,
        span,
        |c, bt, bp| emit_bulk_theta(c, bt, bp, &specs, &out_facts, &body_snap, cand, span),
    );
    let not_bulk = ctx.emit_op(cand.region, PrimOp::Not, &[has_bulk], ZirType::Bool, span);
    let mid_lt = ctx.emit_op(
        cand.region,
        PrimOp::Lt,
        &[mid_vals[cand.iv_slot], cand.bound],
        ZirType::Bool,
        span,
    );
    let need_rem = ctx.emit_op(
        cand.region,
        PrimOp::Or,
        &[not_bulk, mid_lt],
        ZirType::Bool,
        span,
    );
    let final_vals = ctx.emit_guarded_gamma(
        cand.region,
        need_rem,
        &mid_vals,
        &specs,
        &out_facts,
        span,
        |c, rt, rp| emit_scalar_theta(c, rt, rp, &specs, &out_facts, &body_snap, span),
    );
    *module = ctx.finish()?;
    splice_and_replace(module, cand, prev_len, &theta_outs, &final_vals);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "bulk unrolled Theta emission needs ctx, branch params, specs, snapshot, candidate, and span"
)]
fn emit_bulk_theta(
    ctx: &mut EmitCtx,
    dst: RegionId,
    br_params: &[ValueId],
    specs: &[ParamSpec],
    out_facts: &[EdgeFact],
    body_snap: &RegionSnap,
    cand: &UnrollCandidate,
    span: Span,
) -> Vec<ValueId> {
    let (tb, tparams) = ctx.create_region(RegionKind::ThetaBody, specs);
    let mut cur_state = tparams;
    for _step in 0..cand.factor {
        let mut vmap: FxHashMap<ValueId, ValueId> = FxHashMap::default();
        for ((old_p, _), &cur_v) in body_snap.params.iter().zip(&cur_state) {
            vmap.insert(*old_p, cur_v);
        }
        clone_region_nodes(ctx, body_snap, tb, &mut vmap, &cur_state);
        cur_state = body_snap
            .results
            .iter()
            .skip(1)
            .map(|&res_v| *vmap.get(&res_v).unwrap_or(&res_v))
            .collect();
    }
    let u_c = ctx.emit_int(tb, i64::from(cand.factor), span);
    let iv_next_u = ctx.emit_op(
        tb,
        PrimOp::Add,
        &[cur_state[cand.iv_slot], u_c],
        ZirType::Int,
        span,
    );
    let cont = ctx.emit_op(
        tb,
        PrimOp::Le,
        &[iv_next_u, cand.bound],
        ZirType::Bool,
        span,
    );
    let mut results = Vec::with_capacity(cur_state.len() + 1);
    results.push(cont);
    results.extend_from_slice(&cur_state);
    ctx.set_results(tb, &results);
    ctx.emit_theta(dst, tb, br_params, out_facts, span)
}

fn emit_scalar_theta(
    ctx: &mut EmitCtx,
    dst: RegionId,
    br_params: &[ValueId],
    specs: &[ParamSpec],
    out_facts: &[EdgeFact],
    body_snap: &RegionSnap,
    span: Span,
) -> Vec<ValueId> {
    let (tb, tparams) = ctx.create_region(RegionKind::ThetaBody, specs);
    let mut vmap: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    for ((old_p, _), &new_p) in body_snap.params.iter().zip(&tparams) {
        vmap.insert(*old_p, new_p);
    }
    clone_region_nodes(ctx, body_snap, tb, &mut vmap, &tparams);
    let results: Vec<ValueId> = body_snap
        .results
        .iter()
        .map(|&res_v| *vmap.get(&res_v).unwrap_or(&res_v))
        .collect();
    ctx.set_results(tb, &results);
    ctx.emit_theta(dst, tb, br_params, out_facts, span)
}

fn splice_and_replace(
    module: &mut ZirModule,
    cand: &UnrollCandidate,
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
