//! Fail-closed eligibility analysis and entry-dependent `Gamma` detection for
//! first-iteration `Theta` loop peeling.

#![forbid(unsafe_code)]

use zed_hash::FxHashMap;
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ValueOrigin, ZirModule,
};

use super::{LoopPeelConfig, LoopPeelReport};

#[derive(Clone, Copy, Debug)]
enum SlotBehavior {
    MonotonicInc { init: i64 },
    OneShotBool { init: bool, steady: bool },
    OneShotInt { init: i64, steady: i64 },
}

#[derive(Clone, Debug)]
pub(crate) struct PeelCandidate {
    pub(crate) func_root: RegionId,
    pub(crate) region: RegionId,
    pub(crate) theta: NodeId,
    pub(crate) body: RegionId,
    /// Maps `Gamma` node ID -> `(iter0_branch_idx, steady_branch_idx)`.
    pub(crate) gamma_folds: FxHashMap<NodeId, (usize, usize)>,
}

pub(super) fn count_all_thetas(module: &ZirModule) -> usize {
    let mut count = 0usize;
    for (_, fdef) in module.funcs.iter_enumerated() {
        let mut stack = vec![fdef.body];
        while let Some(rid) = stack.pop() {
            for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
                match module.nodes.get(nid).map(|n| n.kind) {
                    Some(NodeKind::Theta { body }) => {
                        count += 1;
                        stack.push(body);
                    }
                    Some(NodeKind::Gamma { branches }) => {
                        stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                    }
                    Some(NodeKind::Lambda { body, .. }) => stack.push(body),
                    _ => {}
                }
            }
        }
    }
    count
}

struct DefMaps {
    defs: FxHashMap<ValueId, NodeId>,
    gamma_in: FxHashMap<ValueId, ValueId>,
}

fn build_def_maps(module: &ZirModule) -> DefMaps {
    let mut defs = FxHashMap::default();
    for (vid, vdef) in module.values.iter_enumerated() {
        if let ValueOrigin::NodeOutput { node, .. } = vdef.origin {
            defs.insert(vid, node);
        }
    }
    let mut gamma_in = FxHashMap::default();
    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::Gamma { branches } = node.kind
            && let Some(gins) = module.node_inputs(nid)
        {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                if let Some(reg) = module.regions.get(br) {
                    for (idx, &p) in reg.params.iter().enumerate() {
                        if let Some(&in_v) = gins.get(idx + 1) {
                            gamma_in.insert(p, in_v);
                        }
                    }
                }
            }
        }
    }
    DefMaps { defs, gamma_in }
}

pub(crate) fn find_peel_candidates(
    module: &ZirModule,
    cfg: &LoopPeelConfig,
) -> (Vec<PeelCandidate>, LoopPeelReport) {
    let mut candidates = Vec::new();
    let mut report = LoopPeelReport::default();
    let mut growth_used = 0usize;
    let def_map = build_def_maps(module);

    for (fid, fdef) in module.funcs.iter_enumerated() {
        if module.is_cryptosafe_func(fid) {
            report.cryptosafe_skipped += 1;
            continue;
        }
        let mut fn_peels = 0usize;
        let mut stack = vec![fdef.body];
        while let Some(rid) = stack.pop() {
            let nodes = module.regions.get(rid).map_or(&[][..], |r| &r.nodes);
            for &nid in nodes {
                match module.nodes.get(nid).map(|n| n.kind) {
                    Some(NodeKind::Theta { body }) => {
                        report.loops_inspected += 1;
                        if fn_peels < cfg.max_peels_per_func
                            && let Some(cand) = check_theta(
                                module,
                                &def_map,
                                fdef.body,
                                rid,
                                nid,
                                body,
                                cfg,
                                &mut growth_used,
                            )
                        {
                            fn_peels += 1;
                            candidates.push(cand);
                        } else {
                            report.loops_skipped += 1;
                        }
                    }
                    Some(NodeKind::Gamma { branches }) => {
                        stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                    }
                    Some(NodeKind::Lambda { body, .. }) => stack.push(body),
                    _ => {}
                }
            }
        }
    }
    (candidates, report)
}

#[expect(
    clippy::too_many_arguments,
    reason = "theta eligibility validates body safety, entry-dependent gammas, and growth caps"
)]
fn check_theta(
    module: &ZirModule,
    def_map: &DefMaps,
    func_root: RegionId,
    region: RegionId,
    theta: NodeId,
    body: RegionId,
    cfg: &LoopPeelConfig,
    growth_used: &mut usize,
) -> Option<PeelCandidate> {
    let body_reg = module.regions.get(body)?;
    let body_nodes = count_safe_peel_nodes(module, body, 0)?;
    if body_nodes == 0 || body_nodes > cfg.max_body_nodes {
        return None;
    }
    let theta_ins = module.node_inputs(theta)?;
    if body_reg.params.len() != theta_ins.len() || body_reg.results.len() != theta_ins.len() + 1 {
        return None;
    }
    let behaviors = classify_slots(module, def_map, theta_ins, body_reg);
    if behaviors.is_empty() {
        return None;
    }
    let mut gamma_folds = FxHashMap::default();
    collect_entry_gammas(
        module,
        def_map,
        body_reg,
        &behaviors,
        body,
        &mut gamma_folds,
    );
    if gamma_folds.is_empty() {
        return None;
    }
    let est_growth = body_nodes.saturating_mul(2).saturating_add(8);
    if growth_used.saturating_add(est_growth) > cfg.max_module_growth_nodes {
        return None;
    }
    *growth_used = growth_used.saturating_add(est_growth);
    Some(PeelCandidate {
        func_root,
        region,
        theta,
        body,
        gamma_folds,
    })
}

fn count_safe_peel_nodes(module: &ZirModule, rid: RegionId, depth: usize) -> Option<usize> {
    if depth > 4 {
        return None;
    }
    let reg = module.regions.get(rid)?;
    let mut total = reg.nodes.len();
    for &nid in &reg.nodes {
        match module.nodes.get(nid).map(|n| n.kind)? {
            NodeKind::Const(_) | NodeKind::LoadParam { .. } => {}
            NodeKind::Prim(op) if is_safe_peel_prim(op) => {}
            NodeKind::Gamma { branches } => {
                let brs = module.gamma_branches(branches).unwrap_or(&[]);
                if brs.is_empty() {
                    return None;
                }
                for &br in brs {
                    total = total.saturating_add(count_safe_peel_nodes(module, br, depth + 1)?);
                }
            }
            _ => return None,
        }
    }
    Some(total)
}

const fn is_safe_peel_prim(op: PrimOp) -> bool {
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

fn const_of<'a>(
    module: &'a ZirModule,
    def_map: &DefMaps,
    mut val: ValueId,
) -> Option<&'a ConstVal> {
    for _ in 0..8 {
        if let Some(&outer) = def_map.gamma_in.get(&val) {
            val = outer;
        } else {
            break;
        }
    }
    let &nid = def_map.defs.get(&val)?;
    match module.nodes.get(nid)?.kind {
        NodeKind::Const(cid) => module.const_val(cid),
        _ => None,
    }
}

fn resolve_param(
    module: &ZirModule,
    def_map: &DefMaps,
    body_reg: &Region,
    val: ValueId,
) -> ValueId {
    if let Some(&nid) = def_map.defs.get(&val)
        && let Some(NodeKind::LoadParam { index }) = module.nodes.get(nid).map(|n| n.kind)
        && let Some(&p) = body_reg.params.get(index as usize)
    {
        return p;
    }
    val
}

fn is_bounded_upper_cont(
    module: &ZirModule,
    def_map: &DefMaps,
    body_reg: &Region,
    iv_next: ValueId,
    init: i64,
) -> bool {
    let Some(&cont_nid) = def_map.defs.get(&body_reg.results[0]) else {
        return false;
    };
    let Some(NodeKind::Prim(op @ (PrimOp::Lt | PrimOp::Le))) =
        module.nodes.get(cont_nid).map(|n| n.kind)
    else {
        return false;
    };
    if matches!(op, PrimOp::Le) && init == i64::MAX {
        return false;
    }
    let Some(ins) = module.node_inputs(cont_nid) else {
        return false;
    };
    ins.len() == 2 && ins[0] == iv_next
}

fn classify_slots(
    module: &ZirModule,
    def_map: &DefMaps,
    theta_ins: &[ValueId],
    body_reg: &Region,
) -> FxHashMap<ValueId, SlotBehavior> {
    let mut out = FxHashMap::default();
    for (k, (&init_v, &param_v)) in theta_ins.iter().zip(&body_reg.params).enumerate() {
        let next_v = resolve_param(module, def_map, body_reg, body_reg.results[k + 1]);
        match const_of(module, def_map, init_v) {
            Some(ConstVal::Bool(init_b)) => {
                if let Some(ConstVal::Bool(steady_b)) = const_of(module, def_map, next_v)
                    && *steady_b != *init_b
                {
                    let beh = SlotBehavior::OneShotBool {
                        init: *init_b,
                        steady: *steady_b,
                    };
                    out.insert(param_v, beh);
                }
            }
            Some(ConstVal::Int(init_i)) => {
                let Some(init) = init_i.to_i64() else {
                    continue;
                };
                if let Some(ConstVal::Int(st_i)) = const_of(module, def_map, next_v)
                    && let Some(steady) = st_i.to_i64()
                    && steady != init
                {
                    out.insert(param_v, SlotBehavior::OneShotInt { init, steady });
                    continue;
                }
                if is_monotonic_inc(module, def_map, body_reg, param_v, next_v)
                    && is_bounded_upper_cont(module, def_map, body_reg, next_v, init)
                {
                    out.insert(param_v, SlotBehavior::MonotonicInc { init });
                }
            }
            _ => {}
        }
    }
    out
}

fn is_monotonic_inc(
    module: &ZirModule,
    def_map: &DefMaps,
    body_reg: &Region,
    param_v: ValueId,
    next_v: ValueId,
) -> bool {
    let Some(&nid) = def_map.defs.get(&next_v) else {
        return false;
    };
    let Some(NodeKind::Prim(PrimOp::Add)) = module.nodes.get(nid).map(|n| n.kind) else {
        return false;
    };
    let Some(ins) = module.node_inputs(nid) else {
        return false;
    };
    if ins.len() != 2 {
        return false;
    }
    let a = resolve_param(module, def_map, body_reg, ins[0]);
    let b = resolve_param(module, def_map, body_reg, ins[1]);
    let step_v = if a == param_v {
        ins[1]
    } else if b == param_v {
        ins[0]
    } else {
        return false;
    };
    matches!(
        const_of(module, def_map, step_v),
        Some(ConstVal::Int(s)) if s.to_i64().is_some_and(|v| v > 0)
    )
}

fn collect_entry_gammas(
    module: &ZirModule,
    def_map: &DefMaps,
    body_reg: &Region,
    behaviors: &FxHashMap<ValueId, SlotBehavior>,
    rid: RegionId,
    out: &mut FxHashMap<NodeId, (usize, usize)>,
) {
    let nodes = module.regions.get(rid).map_or(&[][..], |r| &r.nodes);
    for &nid in nodes {
        if let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind) {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            if brs.len() == 2
                && let Some(&pred) = module.node_inputs(nid).and_then(<[ValueId]>::first)
                && let Some((b0, b1)) = eval_entry_pred(module, def_map, body_reg, behaviors, pred)
                && b0 != b1
            {
                out.insert(nid, (usize::from(b0), usize::from(b1)));
            }
            for &br in brs {
                collect_entry_gammas(module, def_map, body_reg, behaviors, br, out);
            }
        }
    }
}

fn eval_entry_pred(
    module: &ZirModule,
    def_map: &DefMaps,
    body_reg: &Region,
    behaviors: &FxHashMap<ValueId, SlotBehavior>,
    val: ValueId,
) -> Option<(bool, bool)> {
    let resolved = resolve_param(module, def_map, body_reg, val);
    if let Some(&SlotBehavior::OneShotBool { init, steady }) = behaviors.get(&resolved) {
        return Some((init, steady));
    }
    let &nid = def_map.defs.get(&val)?;
    let NodeKind::Prim(op) = module.nodes.get(nid)?.kind else {
        return None;
    };
    let ins = module.node_inputs(nid)?;
    if op == PrimOp::Not && ins.len() == 1 {
        let (a, b) = eval_entry_pred(module, def_map, body_reg, behaviors, ins[0])?;
        return Some((!a, !b));
    }
    if ins.len() != 2 {
        return None;
    }
    eval_cmp_pred(module, def_map, body_reg, behaviors, op, ins[0], ins[1])
}

fn eval_cmp_pred(
    module: &ZirModule,
    def_map: &DefMaps,
    body_reg: &Region,
    behaviors: &FxHashMap<ValueId, SlotBehavior>,
    op: PrimOp,
    lhs: ValueId,
    rhs: ValueId,
) -> Option<(bool, bool)> {
    let l = resolve_param(module, def_map, body_reg, lhs);
    let r = resolve_param(module, def_map, body_reg, rhs);
    let (beh, cv, swapped) = if let Some(&b) = behaviors.get(&l) {
        (b, const_of(module, def_map, rhs)?, false)
    } else if let Some(&b) = behaviors.get(&r) {
        (b, const_of(module, def_map, lhs)?, true)
    } else {
        return None;
    };
    let eff_op = if swapped { flip_cmp(op)? } else { op };
    match (beh, cv, eff_op) {
        (SlotBehavior::MonotonicInc { init }, ConstVal::Int(c), PrimOp::Eq | PrimOp::Le)
            if c.to_i64() == Some(init) =>
        {
            Some((true, false))
        }
        (SlotBehavior::MonotonicInc { init }, ConstVal::Int(c), PrimOp::Ne | PrimOp::Gt)
            if c.to_i64() == Some(init) =>
        {
            Some((false, true))
        }
        (SlotBehavior::OneShotInt { init, steady }, ConstVal::Int(c), PrimOp::Eq) => {
            let cv = c.to_i64()?;
            Some((init == cv, steady == cv))
        }
        (SlotBehavior::OneShotInt { init, steady }, ConstVal::Int(c), PrimOp::Ne) => {
            let cv = c.to_i64()?;
            Some((init != cv, steady != cv))
        }
        (SlotBehavior::OneShotBool { init, steady }, ConstVal::Bool(c), PrimOp::Eq) => {
            Some((init == *c, steady == *c))
        }
        (SlotBehavior::OneShotBool { init, steady }, ConstVal::Bool(c), PrimOp::Ne) => {
            Some((init != *c, steady != *c))
        }
        _ => None,
    }
}

const fn flip_cmp(op: PrimOp) -> Option<PrimOp> {
    match op {
        PrimOp::Eq => Some(PrimOp::Eq),
        PrimOp::Ne => Some(PrimOp::Ne),
        PrimOp::Lt => Some(PrimOp::Gt),
        PrimOp::Le => Some(PrimOp::Ge),
        PrimOp::Gt => Some(PrimOp::Lt),
        PrimOp::Ge => Some(PrimOp::Le),
        _ => None,
    }
}
