//! Fail-closed eligibility analysis and profitability sizing for counted
//! `Theta` loop unrolling (`2x`/`4x`).

#![forbid(unsafe_code)]

use zed_hash::FxHashMap;
use zed_num::Int;
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ValueOrigin, ZirModule,
};

use super::LoopUnrollConfig;

/// Verified counted `Theta` unrolling candidate.
#[derive(Clone, Debug)]
pub(super) struct UnrollCandidate {
    /// Function root region containing `region` (for value-replacement sweep).
    pub(super) func_root: RegionId,
    /// Enclosing region directly owning `theta`.
    pub(super) region: RegionId,
    /// Original counted `Theta` node ID.
    pub(super) theta: NodeId,
    /// Body region of `theta`.
    pub(super) body: RegionId,
    /// Zero-based slot index of the unit-stride induction variable.
    pub(super) iv_slot: usize,
    /// Loop-invariant upper bound value (in `region` / dominating scope).
    pub(super) bound: ValueId,
    /// Unroll factor (`4` for small bodies `<= max_unroll4_nodes`, else `2`).
    pub(super) factor: u8,
}

/// Scans all non-`@cryptosafe` functions in `module` and returns profitable,
/// fail-closed counted `Theta` unroll candidates within the growth budget.
pub(super) fn find_unroll_candidates(
    module: &ZirModule,
    cfg: &LoopUnrollConfig,
) -> (Vec<UnrollCandidate>, usize, usize) {
    let mut candidates = Vec::new();
    let mut inspected = 0usize;
    let mut skipped = 0usize;
    let mut growth_used = 0usize;

    let def_map = build_def_map(module);
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if module.is_cryptosafe_func(fid) {
            continue;
        }
        let mut stack = vec![fdef.body];
        while let Some(rid) = stack.pop() {
            let nodes = module
                .regions
                .get(rid)
                .map_or(&[][..], |r| r.nodes.as_slice());
            for &nid in nodes {
                match module.nodes.get(nid).map(|n| n.kind) {
                    Some(NodeKind::Theta { body }) => {
                        inspected += 1;
                        if let Some(cand) = check_theta(
                            module,
                            &def_map,
                            fdef.body,
                            rid,
                            nid,
                            body,
                            cfg,
                            &mut growth_used,
                        ) {
                            candidates.push(cand);
                        } else {
                            skipped += 1;
                        }
                    }
                    Some(NodeKind::Gamma { branches }) => {
                        stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                    }
                    Some(NodeKind::Lambda { body, .. }) => {
                        stack.push(body);
                    }
                    _ => {}
                }
            }
        }
    }
    (candidates, inspected, skipped)
}

fn build_def_map(module: &ZirModule) -> FxHashMap<ValueId, NodeId> {
    let mut map = FxHashMap::default();
    for (vid, vdef) in module.values.iter_enumerated() {
        if let ValueOrigin::NodeOutput { node, .. } = vdef.origin {
            map.insert(vid, node);
        }
    }
    map
}

#[expect(
    clippy::too_many_arguments,
    reason = "theta eligibility check validates body purity, unit stride, bound invariance, and growth budget"
)]
fn check_theta(
    module: &ZirModule,
    def_map: &FxHashMap<ValueId, NodeId>,
    func_root: RegionId,
    region: RegionId,
    theta: NodeId,
    body: RegionId,
    cfg: &LoopUnrollConfig,
    growth_used: &mut usize,
) -> Option<UnrollCandidate> {
    let body_reg = module.regions.get(body)?;
    let body_nodes = count_region_nodes(module, body, 0)?;
    if body_nodes == 0 || body_nodes > cfg.max_body_nodes {
        return None;
    }
    if !is_pure_non_allocating_region(module, body) {
        return None;
    }
    let theta_ins = module.node_inputs(theta)?;
    let (iv_slot, bound) = match_unit_stride_counted(module, def_map, theta_ins, body_reg)?;
    let factor: u8 = if body_nodes <= cfg.max_unroll4_nodes {
        4
    } else {
        2
    };
    let est_growth = body_nodes
        .saturating_mul(usize::from(factor) + 1)
        .saturating_add(24);
    if growth_used.saturating_add(est_growth) > cfg.max_module_growth_nodes {
        return None;
    }
    *growth_used = growth_used.saturating_add(est_growth);
    Some(UnrollCandidate {
        func_root,
        region,
        theta,
        body,
        iv_slot,
        bound,
        factor,
    })
}

fn count_region_nodes(module: &ZirModule, rid: RegionId, depth: usize) -> Option<usize> {
    let reg = (depth <= 4).then(|| module.regions.get(rid)).flatten()?;
    let mut total = reg.nodes.len();
    for &nid in &reg.nodes {
        match module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Gamma { branches }) => {
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    total = total.saturating_add(count_region_nodes(module, br, depth + 1)?);
                }
            }
            Some(
                NodeKind::Theta { .. }
                | NodeKind::Apply { .. }
                | NodeKind::PortCall { .. }
                | NodeKind::Lambda { .. }
                | NodeKind::ElseHandle { .. }
                | NodeKind::ParBool { .. }
                | NodeKind::ParFork { .. }
                | NodeKind::DagSchedule { .. },
            )
            | None => return None,
            Some(_) => {}
        }
    }
    Some(total)
}

fn is_pure_non_allocating_region(module: &ZirModule, rid: RegionId) -> bool {
    module.regions.get(rid).is_some_and(|reg| {
        reg.nodes.iter().all(|&nid| {
            let outs = module.node_outputs(nid).unwrap_or(&[]);
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            match module.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Const(cid)) => outs.len() == 1 && module.const_val(cid).is_some(),
                Some(NodeKind::LoadParam { index }) => {
                    outs.len() == 1 && (index as usize) < reg.params.len()
                }
                Some(NodeKind::Prim(op)) if is_safe_unroll_prim(op) => outs.len() == 1,
                Some(NodeKind::Gamma { branches }) => {
                    let brs = module.gamma_branches(branches).unwrap_or(&[]);
                    !ins.is_empty()
                        && !outs.is_empty()
                        && !brs.is_empty()
                        && brs.iter().all(|&b| {
                            module.regions.get(b).is_some_and(|b_reg| {
                                b_reg.params.len() == ins.len() - 1
                                    && b_reg.results.len() == outs.len()
                                    && is_pure_non_allocating_region(module, b)
                            })
                        })
                }
                _ => false,
            }
        })
    })
}

/// Pure, non-allocating, non-mutating scalar/reduction/read primitives safe for
/// loop unrolling (fail-closed on all heap allocations, mutations, and traps).
const fn is_safe_unroll_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Neg
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::BitNot
            | PrimOp::Shl
            | PrimOp::Shr
            | PrimOp::Eq
            | PrimOp::Ne
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::And
            | PrimOp::Or
            | PrimOp::Not
            | PrimOp::ArrayGet
            | PrimOp::ArrayLen
            | PrimOp::BytesGet
            | PrimOp::BytesLen
            | PrimOp::StrByteAt
            | PrimOp::StrByteLen
            | PrimOp::RecordGet(_)
            | PrimOp::TupleGet(_)
    )
}

fn resolve_param_alias(
    module: &ZirModule,
    def_map: &FxHashMap<ValueId, NodeId>,
    body_reg: &Region,
    val: ValueId,
) -> ValueId {
    if let Some(&nid) = def_map.get(&val)
        && let Some(NodeKind::LoadParam { index }) = module.nodes.get(nid).map(|n| n.kind)
        && let Some(&p) = body_reg.params.get(index as usize)
    {
        return p;
    }
    val
}

fn is_const_one(module: &ZirModule, def_map: &FxHashMap<ValueId, NodeId>, val: ValueId) -> bool {
    def_map
        .get(&val)
        .and_then(|&nid| module.nodes.get(nid))
        .is_some_and(|n| match n.kind {
            NodeKind::Const(cid) => {
                matches!(module.const_val(cid), Some(ConstVal::Int(k)) if *k == Int::from(1))
            }
            _ => false,
        })
}

fn match_unit_stride_counted(
    module: &ZirModule,
    def_map: &FxHashMap<ValueId, NodeId>,
    theta_ins: &[ValueId],
    body_reg: &Region,
) -> Option<(usize, ValueId)> {
    let pred_nid = *body_reg.results.first().and_then(|v| def_map.get(v))?;
    let c_ins = match (
        module.nodes.get(pred_nid).map(|n| n.kind),
        module.node_inputs(pred_nid),
    ) {
        (Some(NodeKind::Prim(PrimOp::Lt)), Some([lhs, rhs])) => (*lhs, *rhs),
        _ => return None,
    };
    let bound = resolve_invariant_bound(module, def_map, theta_ins, body_reg, c_ins.1)?;
    for (slot, &p_iv) in body_reg.params.iter().enumerate() {
        let Some(&next_v) = body_reg.results.get(slot + 1) else {
            continue;
        };
        if next_v != c_ins.0 {
            continue;
        }
        let Some(&add_nid) = def_map.get(&next_v) else {
            continue;
        };
        let (Some(NodeKind::Prim(PrimOp::Add)), Some([raw0, raw1])) = (
            module.nodes.get(add_nid).map(|n| n.kind),
            module.node_inputs(add_nid),
        ) else {
            continue;
        };
        let a0 = resolve_param_alias(module, def_map, body_reg, *raw0);
        let a1 = resolve_param_alias(module, def_map, body_reg, *raw1);
        let unit_step = (a0 == p_iv && is_const_one(module, def_map, a1))
            || (a1 == p_iv && is_const_one(module, def_map, a0));
        if unit_step {
            return Some((slot, bound));
        }
    }
    None
}

fn resolve_invariant_bound(
    module: &ZirModule,
    def_map: &FxHashMap<ValueId, NodeId>,
    theta_ins: &[ValueId],
    body_reg: &Region,
    raw: ValueId,
) -> Option<ValueId> {
    let val = resolve_param_alias(module, def_map, body_reg, raw);
    if let Some(pos) = body_reg.params.iter().position(|&p| p == val) {
        let next = resolve_param_alias(module, def_map, body_reg, *body_reg.results.get(pos + 1)?);
        return (next == val).then(|| theta_ins.get(pos).copied()).flatten();
    }
    // Outer value: must not be defined inside `body_reg`.
    if let Some(&nid) = def_map.get(&val)
        && body_reg.nodes.contains(&nid)
    {
        return None;
    }
    Some(val)
}
