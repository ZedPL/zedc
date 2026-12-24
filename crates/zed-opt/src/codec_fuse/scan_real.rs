//! Real-ZIR structural helpers for [`super::scan`], [`super::graph`], and
//! [`super::inline_stage`]: `GammaBranch` parameter resolution, multi-byte
//! `BytesMake`, ASCII `StrFromCodepoint` range proofs, `ElseHandle`-wrapped
//! element loads, and exact `ElseHandle` atom-order verification.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::SymId;
use zed_num::Int;
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::codec_fuse::cert::CarrierKind;
use crate::codec_fuse::emit::same_const_or_empty_init;
use crate::codec_fuse::scan::node_tree_uses_val;

/// Resolves `val` through a `Gamma` branch region parameter back to the matching
/// argument in `gamma_node`'s input list (`inputs[index + 1]`).
pub(super) fn resolve_gamma_arg(
    module: &ZirModule,
    gamma_node: Option<NodeId>,
    branch_region: Option<RegionId>,
    val: ValueId,
) -> ValueId {
    let (Some(g_nid), Some(br)) = (gamma_node, branch_region) else {
        return val;
    };
    if let Some(ValueOrigin::RegionParam { region, index }) =
        module.values.get(val).map(|v| v.origin)
        && region == br
        && let Some(&arg) = module
            .node_inputs(g_nid)
            .and_then(|ins| ins.get(index as usize + 1))
    {
        return arg;
    }
    val
}

/// If `val` is a `GammaBranch` parameter of `branch_region`, returns its input
/// slot index on `gamma_node` (`index + 1`).
pub(super) fn gamma_buf_input_idx(
    module: &ZirModule,
    gamma_node: Option<NodeId>,
    branch_region: Option<RegionId>,
    val: ValueId,
) -> Option<usize> {
    let (g_nid, br) = (gamma_node?, branch_region?);
    let Some(ValueOrigin::RegionParam { region, index }) = module.values.get(val).map(|v| v.origin)
    else {
        return None;
    };
    let slot = index as usize + 1;
    (region == br
        && module
            .node_inputs(g_nid)
            .is_some_and(|ins| slot < ins.len()))
    .then_some(slot)
}

/// Returns `true` iff `val` has `ZirType::Str`.
pub(super) fn is_str_val(module: &ZirModule, val: ValueId) -> bool {
    module
        .edge_fact(val)
        .is_some_and(|f| matches!(f.ty, ZirType::Str))
}

/// If `val` is `PrimOp::StrFromCodepoint(cp)`, returns `(make_node, cp)`.
pub(super) fn str_codepoint_node_arg(
    module: &ZirModule,
    val: ValueId,
) -> Option<(NodeId, ValueId)> {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(val).map(|v| v.origin)
    else {
        return None;
    };
    let is_cp = module
        .nodes
        .get(node)
        .is_some_and(|n| n.kind == NodeKind::Prim(PrimOp::StrFromCodepoint));
    let ins = module.node_inputs(node).unwrap_or(&[]);
    (is_cp && ins.len() == 1).then(|| (node, ins[0]))
}

/// If `val` is `PrimOp::StrFromCodepoint(cp)` where `cp` is statically proven
/// ASCII (`0..=127`), returns `(make_node, cp)`.
pub(super) fn str_ascii_codepoint_elem(
    module: &ZirModule,
    val: ValueId,
) -> Option<(NodeId, ValueId)> {
    let (node, cp) = str_codepoint_node_arg(module, val)?;
    is_ascii_range(module, cp, 0).then_some((node, cp))
}

fn const_i64(module: &ZirModule, val: ValueId) -> Option<i64> {
    let node = origin_node(module, val)?;
    match module.nodes.get(node).map(|n| n.kind) {
        Some(NodeKind::Const(cid)) => match module.consts.get(cid) {
            Some(ConstVal::Int(x)) => x.to_i64(),
            _ => None,
        },
        _ => None,
    }
}

fn bounded_int(module: &ZirModule, val: ValueId, depth: usize) -> Option<(i64, i64)> {
    if depth > 6 {
        return None;
    }
    if let Some(c) = const_i64(module, val) {
        return Some((c, c));
    }
    if let Some(iv) = module
        .edge_fact(val)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref())
        && let (Some(lo), Some(hi)) = (
            iv.lo.as_ref().and_then(Int::to_i64),
            iv.hi.as_ref().and_then(Int::to_i64),
        )
    {
        return Some((lo, hi));
    }
    match module.values.get(val).map(|v| v.origin)? {
        ValueOrigin::RegionParam { region, index } => {
            wraparound_theta_param_bound(module, region, index as usize)
        }
        ValueOrigin::NodeOutput { node, .. } => {
            let ins = module.node_inputs(node).unwrap_or(&[]);
            match module.nodes.get(node).map(|n| n.kind) {
                Some(NodeKind::Prim(PrimOp::Mod)) if ins.len() == 2 => {
                    let m = const_i64(module, ins[1])?;
                    (m > 0 && m <= 127).then_some((0, m - 1))
                }
                Some(NodeKind::Prim(PrimOp::BitAnd)) if ins.len() == 2 => {
                    let mask = const_i64(module, ins[1]).or_else(|| const_i64(module, ins[0]))?;
                    (0..=127).contains(&mask).then_some((0, mask))
                }
                Some(NodeKind::Prim(PrimOp::Add)) if ins.len() == 2 => {
                    let (a0, a1) = bounded_int(module, ins[0], depth + 1)?;
                    let (b0, b1) = bounded_int(module, ins[1], depth + 1)?;
                    Some((a0.saturating_add(b0), a1.saturating_add(b1)))
                }
                _ => None,
            }
        }
    }
}

/// Recognizes a strength-reduced wraparound `Theta` parameter `p` updated by
/// `next = if p + 1 == m { 0 } else { p + 1 }` with `0 < m <= 127`.
fn origin_node(module: &ZirModule, val: ValueId) -> Option<NodeId> {
    match module.values.get(val).map(|v| v.origin)? {
        ValueOrigin::NodeOutput { node, .. } => Some(node),
        ValueOrigin::RegionParam { .. } => None,
    }
}

fn wraparound_theta_param_bound(
    module: &ZirModule,
    body: RegionId,
    slot: usize,
) -> Option<(i64, i64)> {
    let (p_val, res_val) = module
        .regions
        .get(body)
        .and_then(|reg| Some((*reg.params.get(slot)?, *reg.results.get(slot + 1)?)))?;
    let g_nid = origin_node(module, res_val)?;
    let Some(NodeKind::Gamma { branches }) = module.nodes.get(g_nid).map(|n| n.kind) else {
        return None;
    };
    let (g_ins, brs) = (
        module.node_inputs(g_nid).unwrap_or(&[]),
        module.gamma_branches(branches).unwrap_or(&[]),
    );
    let eq_nid = g_ins
        .first()
        .filter(|_| g_ins.len() >= 2 && brs.len() == 2)
        .and_then(|&v| origin_node(module, v))?;
    let eq_ins = module.node_inputs(eq_nid).unwrap_or(&[]);
    let add_nid = (module.nodes.get(eq_nid).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::Eq))
        && eq_ins.len() == 2)
        .then(|| origin_node(module, eq_ins[0]))
        .flatten()?;
    let add_ins = module.node_inputs(add_nid).unwrap_or(&[]);
    let t_res = module
        .regions
        .get(brs[1])
        .and_then(|r| r.results.first().copied())?;
    let valid_inc = module.nodes.get(add_nid).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::Add))
        && add_ins.len() == 2
        && add_ins[0] == p_val
        && const_i64(module, add_ins[1]) == Some(1)
        && const_i64(module, t_res) == Some(0);
    let m = valid_inc
        .then(|| resolve_theta_const_mod(module, body, eq_ins[1]))
        .flatten()?;
    (m > 0 && m <= 127).then_some((0, m - 1))
}

fn resolve_theta_const_mod(module: &ZirModule, body: RegionId, mod_val: ValueId) -> Option<i64> {
    if let Some(m) = const_i64(module, mod_val) {
        return Some(m);
    }
    let Some(ValueOrigin::RegionParam { region, index }) =
        module.values.get(mod_val).map(|v| v.origin)
    else {
        return None;
    };
    (region == body)
        .then(|| {
            module.nodes.iter_enumerated().find_map(|(nid, n)| {
                (n.kind == (NodeKind::Theta { body }))
                    .then(|| {
                        module
                            .node_inputs(nid)
                            .and_then(|ins| ins.get(index as usize).copied())
                    })
                    .flatten()
                    .and_then(|init| const_i64(module, init))
            })
        })
        .flatten()
}

fn is_ascii_range(module: &ZirModule, val: ValueId, depth: usize) -> bool {
    bounded_int(module, val, depth).is_some_and(|(lo, hi)| lo >= 0 && hi <= 127)
}

/// Extracts the single consumer `Theta` inside a `Gamma` true branch, allowing
/// pure setup nodes (such as a LICM-hoisted `Len(buf_val)` or constants) before it.
pub(super) fn extract_consumer_branch_theta(
    module: &ZirModule,
    t_br: RegionId,
    buf_val: ValueId,
    carrier: CarrierKind,
) -> Option<(NodeId, RegionId, Option<NodeId>)> {
    let len_op = match carrier {
        CarrierKind::Bytes => PrimOp::BytesLen,
        CarrierKind::Array => PrimOp::ArrayLen,
        CarrierKind::Str => PrimOp::StrByteLen,
    };
    let t_nodes = module
        .regions
        .get(t_br)
        .map_or(&[][..], |r| r.nodes.as_slice());
    let mut theta: Option<(NodeId, RegionId)> = None;
    let mut inner_len: Option<NodeId> = None;
    for &nid in t_nodes {
        match module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Theta { body }) => {
                if theta.is_some() {
                    return None;
                }
                theta = Some((nid, body));
            }
            Some(NodeKind::Prim(op))
                if op == len_op && module.node_inputs(nid).unwrap_or(&[]) == [buf_val] =>
            {
                if inner_len.is_some() {
                    return None;
                }
                inner_len = Some(nid);
            }
            Some(NodeKind::Const(_)) => {}
            Some(NodeKind::Prim(PrimOp::ArrayMake | PrimOp::BytesMake))
                if module.node_inputs(nid).is_some_and(<[ValueId]>::is_empty) => {}
            _ => return None,
        }
    }
    let (theta_nid, body) = theta?;
    Some((theta_nid, body, inner_len))
}

/// Collects the exact preorder sequence of `ElseHandle` arm atoms in `root`,
/// matching `zed-verify::carrier_codec_cert_index::build_module_index`.
pub(super) fn collect_else_atom_sequence(module: &ZirModule, root: RegionId) -> Vec<SymId> {
    let mut out = Vec::new();
    let mut visited = vec![false; module.regions.len()];
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let idx = rid.0 as usize;
        if visited.get(idx).copied().unwrap_or(true) {
            continue;
        }
        visited[idx] = true;
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for node in module.nodes.get(nid).as_slice() {
                    if let NodeKind::ElseHandle { arms, .. } = node.kind {
                        for arm in module.else_arms(arms).unwrap_or(&[]) {
                            out.push(arm.atom);
                        }
                    }
                    push_children_verify_order(module, node.kind, &mut stack);
                }
            }
        }
    }
    out
}

fn push_children_verify_order(module: &ZirModule, kind: NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &r in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                stack.push(r);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            if let Some(def) = default_arm {
                stack.push(def);
            }
            for arm in module.else_arms(arms).unwrap_or(&[]).iter().rev() {
                stack.push(arm.handler);
            }
            stack.push(body);
        }
        _ => {}
    }
}

/// Demotes every `NodeKind::ElseHandle` in `root`'s region tree other than
/// `keep_node` into an unreachable `Gamma` so a dead consumer loop keeps all
/// child regions attached for `validate_module` without duplicating `ElseHandle`
/// atoms for `verify_carrier_codec_cert`.
pub(super) fn demote_cloned_consumer_elses(
    module: &mut ZirModule,
    root: RegionId,
    keep_node: NodeId,
    pred_bool: ValueId,
    pred_int: ValueId,
) {
    let mut stack = vec![root];
    let mut found = Vec::new();
    while let Some(rid) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for node in module.nodes.get(nid).as_slice() {
                    if nid != keep_node && matches!(node.kind, NodeKind::ElseHandle { .. }) {
                        found.push(nid);
                    }
                    push_children_verify_order(module, node.kind, &mut stack);
                }
            }
        }
    }
    for nid in found {
        demote_one_dead_else(module, nid, pred_bool, pred_int);
    }
}

fn demote_one_dead_else(
    module: &mut ZirModule,
    else_nid: NodeId,
    pred_bool: ValueId,
    pred_int: ValueId,
) {
    let Some(NodeKind::ElseHandle {
        body,
        arms,
        default_arm,
    }) = module.nodes.get(else_nid).map(|n| n.kind)
    else {
        return;
    };
    let mut brs = vec![body];
    for arm in module.else_arms(arms).unwrap_or(&[]) {
        brs.push(arm.handler);
    }
    if let Some(def) = default_arm {
        brs.push(def);
    }
    if brs.len() < 2 {
        return;
    }
    let max_p = brs
        .iter()
        .filter_map(|&r| module.regions.get(r).map(|rg| rg.params.len()))
        .max()
        .unwrap_or(0);
    if max_p > 1 {
        return;
    }
    let disc = if brs.len() == 2 { pred_bool } else { pred_int };
    let mut gamma_ins = vec![disc];
    if max_p == 1 {
        gamma_ins.push(pred_bool);
    }
    for &r in &brs {
        let cur_p = module.regions.get(r).map_or(0, |rg| rg.params.len());
        if max_p == 1 && cur_p == 0 {
            let p = module.values.push(zed_zir::ValueDef {
                region: r,
                origin: ValueOrigin::RegionParam {
                    region: r,
                    index: 0,
                },
                name: None,
            });
            module
                .edge_facts
                .push(zed_zir::EdgeFact::typed(ZirType::Bool));
            if let Some(rg) = module.regions.get_mut(r) {
                rg.params.push(p);
            }
        } else if cur_p == 1
            && let Some(p0) = module
                .regions
                .get(r)
                .and_then(|rg| rg.params.first().copied())
            && let Some(ef) = module.edge_facts.get_mut(p0.index())
        {
            *ef = zed_zir::EdgeFact::typed(ZirType::Bool);
        }
        if let Some(rg) = module.regions.get_mut(r) {
            rg.kind = zed_zir::RegionKind::GammaBranch;
        }
    }
    let branches = crate::codec_fuse::clone::push_region_pool(module, &brs);
    let ins = crate::wave_o8_util::push_value_pool(module, &gamma_ins);
    if let Some(n) = module.nodes.get_mut(else_nid) {
        n.kind = NodeKind::Gamma { branches };
        n.inputs = ins;
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "maps Gamma outputs to consumer state slots"
)]
pub(super) fn map_consumer_outer_outputs(
    module: &ZirModule,
    enclosing: RegionId,
    outer_node: NodeId,
    f_br: RegionId,
    t_br: RegionId,
    t_outs: &[ValueId],
    state_slots: &[usize],
    state_inits: &[ValueId],
) -> Option<Vec<Option<usize>>> {
    let f_res = module
        .regions
        .get(f_br)
        .map_or(&[][..], |r| r.results.as_slice());
    let t_res = module
        .regions
        .get(t_br)
        .map_or(&[][..], |r| r.results.as_slice());
    let outer_outs = module.node_outputs(outer_node).unwrap_or(&[]);
    if f_res.len() != t_res.len() || outer_outs.len() != t_res.len() {
        return None;
    }
    let reg_results = module
        .regions
        .get(enclosing)
        .map_or(&[][..], |r| r.results.as_slice());
    let reg_nodes = module
        .regions
        .get(enclosing)
        .map_or(&[][..], |r| r.nodes.as_slice());
    let mut out_map = Vec::with_capacity(t_res.len());
    for (ci, (&fv, &tv)) in f_res.iter().zip(t_res.iter()).enumerate() {
        let t_out_idx = t_outs.iter().position(|&o| o == tv)?;
        if let Some(st_pos) = state_slots.iter().position(|&s| s == t_out_idx) {
            let f_resolved = resolve_gamma_arg(module, Some(outer_node), Some(f_br), fv);
            if !same_const_or_empty_init(module, f_resolved, state_inits[st_pos]) {
                return None;
            }
            out_map.push(Some(st_pos));
        } else {
            let ov = outer_outs[ci];
            let used = reg_results.contains(&ov)
                || reg_nodes.iter().any(|&n| node_tree_uses_val(module, n, ov));
            if used {
                return None;
            }
            out_map.push(None);
        }
    }
    Some(out_map)
}
