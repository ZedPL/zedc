//! Normalization of `[Bytes]` / `[Utf8String]` push-loops followed by
//! `.fold(empty, (acc, x) -> acc.concat(x))` into direct carrier-concat loops.
//!
//! Real Zed codec stages often collect per-iteration chunks into a local `[Bytes]`
//! or `[Utf8String]` array and flatten them via `.fold(Bytes(), (a, x) -> a.concat(x))`.
//! When the intermediate `[T]` array does not escape, rewriting `ArrayMake` ->
//! `BytesMake()`/`""` and `ArrayPush` -> `BytesConcat`/`Add(Str)` eliminates the
//! entire array and fold loop so downstream `codec_fuse` can deforest the stage.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType, validate_module,
};

use crate::codec_fuse::cert::{CarrierKind, StageRole};
use crate::codec_fuse::fuse_pair::neutralize_1out_node;
use crate::codec_fuse::graph::ProducerPlan;
use crate::codec_fuse::scan::{
    empty_buffer_init, is_const_zero, node_tree_uses_val, region_tree_has_impure_or_call,
};
use crate::codec_fuse::scan_real::{is_str_val, resolve_gamma_arg};
use crate::wave_o8_util::rewrite_uses_in_region_tree;

/// Rewrites one non-escaping `[Bytes]`/`[Utf8String]` push-loop + `.fold(empty, concat)`
/// pair in `enclosing` into a direct carrier-concat loop.
pub(super) fn normalize_array_fold_concat(
    module: &mut ZirModule,
    enclosing: RegionId,
    is_crypto: bool,
) -> Option<(CarrierKind, u32)> {
    if is_crypto {
        return None;
    }
    let (nodes, reg_results) = module.regions.get(enclosing).map_or_else(
        || (Vec::new(), Vec::new()),
        |r| (r.nodes.clone(), r.results.clone()),
    );
    for outer_node in nodes {
        let Some(prod) = scan_array_push_producer(module, enclosing, outer_node, &reg_results)
        else {
            continue;
        };
        let Some(fold_plan) = find_exclusive_concat_fold(module, enclosing, &prod) else {
            continue;
        };
        let mut cand = module.clone();
        rewrite_array_fold_to_direct(&mut cand, enclosing, &prod, &fold_plan);
        if validate_module(&cand).is_ok() {
            *module = cand;
            return Some((fold_plan.target_carrier, prod.emit_sites));
        }
    }
    None
}

fn gamma_branch2(module: &ZirModule, nid: NodeId) -> Option<[RegionId; 2]> {
    let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind) else {
        return None;
    };
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    (brs.len() == 2).then(|| [brs[0], brs[1]])
}

fn scan_array_push_producer(
    module: &ZirModule,
    enclosing: RegionId,
    outer_node: NodeId,
    reg_results: &[ValueId],
) -> Option<ProducerPlan> {
    let (f_br, t_br, theta_node, theta_body) = match module.nodes.get(outer_node).map(|n| n.kind) {
        Some(NodeKind::Theta { body }) => (None, None, outer_node, body),
        Some(NodeKind::Gamma { .. }) => {
            let [fb, tb] = gamma_branch2(module, outer_node)?;
            let (tn, body) = module
                .regions
                .get(tb)
                .map_or(&[][..], |r| r.nodes.as_slice())
                .iter()
                .find_map(|&n| match module.nodes.get(n).map(|x| x.kind) {
                    Some(NodeKind::Theta { body }) => Some((n, body)),
                    _ => None,
                })?;
            (Some(fb), Some(tb), tn, body)
        }
        _ => return None,
    };
    let bparams = module
        .regions
        .get(theta_body)
        .map_or(&[][..], |r| r.params.as_slice());
    let bresults = module
        .regions
        .get(theta_body)
        .map_or(&[][..], |r| r.results.as_slice());
    if bresults.len() != bparams.len() + 1 || region_tree_has_impure_or_call(module, theta_body) {
        return None;
    }
    let t_ins = module.node_inputs(theta_node).unwrap_or(&[]);
    let t_outs = module.node_outputs(theta_node).unwrap_or(&[]);
    for (slot, &raw_init) in t_ins.iter().enumerate() {
        let resolved = resolve_gamma_arg(module, Some(outer_node), t_br, raw_init);
        let Some((init_buf_node, CarrierKind::Array)) = empty_buffer_init(module, resolved) else {
            continue;
        };
        let mut emit_sites = 0_u32;
        if !verify_array_push_only(
            module,
            theta_body,
            bparams[slot],
            bresults[slot + 1],
            &mut emit_sites,
        ) || emit_sites == 0
        {
            continue;
        }
        let theta_out = t_outs[slot];
        let (buf_val, outer_buf_out_idx, gamma_buf_in_idx) = match (f_br, t_br) {
            (Some(fb), Some(tb)) => {
                let out_idx = module
                    .regions
                    .get(tb)
                    .map_or(&[][..], |r| r.results.as_slice())
                    .iter()
                    .position(|&v| v == theta_out)?;
                let f_val = module
                    .regions
                    .get(fb)
                    .map_or(&[][..], |r| r.results.as_slice())[out_idx];
                if resolve_gamma_arg(module, Some(outer_node), Some(fb), f_val) != resolved {
                    continue;
                }
                let g_in = match module.values.get(raw_init).map(|v| v.origin) {
                    Some(ValueOrigin::RegionParam { region, index }) if region == tb => {
                        Some(index as usize + 1)
                    }
                    _ => None,
                };
                (
                    module.node_outputs(outer_node).unwrap_or(&[])[out_idx],
                    out_idx,
                    g_in,
                )
            }
            _ => (theta_out, slot, None),
        };
        if reg_results.contains(&buf_val) {
            return None;
        }
        let _ = enclosing;
        return Some(ProducerPlan {
            outer_node,
            guard_false_branch: f_br,
            guard_true_branch: t_br,
            theta_node,
            theta_body,
            carrier: CarrierKind::Array,
            buf_slot: slot,
            gamma_buf_in_idx,
            outer_buf_out_idx,
            init_buf_node,
            buf_val,
            emit_sites,
            role: StageRole::Producer1ToN,
            fail_atoms: Vec::new(),
        });
    }
    None
}

fn verify_array_push_only(
    module: &ZirModule,
    body: RegionId,
    buf_param: ValueId,
    back_val: ValueId,
    emit_sites: &mut u32,
) -> bool {
    let nodes = module
        .regions
        .get(body)
        .map_or(&[][..], |r| r.nodes.as_slice());
    let mut tracked = FastHashSet::default();
    tracked.insert(buf_param);
    for &nid in nodes {
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        if !ins.iter().any(|v| tracked.contains(v)) {
            continue;
        }
        let is_push = module.nodes.get(nid).map(|n| n.kind)
            == Some(NodeKind::Prim(PrimOp::ArrayPush))
            && ins.len() == 2
            && tracked.contains(&ins[0])
            && !tracked.contains(&ins[1]);
        if !is_push {
            return false;
        }
        for &ov in module.node_outputs(nid).unwrap_or(&[]).iter().take(1) {
            tracked.insert(ov);
            *emit_sites += 1;
        }
    }
    tracked.contains(&back_val)
}

enum FoldCleanup {
    Fold {
        init_node: NodeId,
        apply_node: NodeId,
        is_atom_node: NodeId,
        outer_gamma: NodeId,
    },
    StrJoin {
        join_node: NodeId,
    },
}

struct FoldConcatPlan {
    target_carrier: CarrierKind,
    outer_out: ValueId,
    cleanup: FoldCleanup,
}

fn find_exclusive_concat_fold(
    module: &ZirModule,
    enclosing: RegionId,
    prod: &ProducerPlan,
) -> Option<FoldConcatPlan> {
    let nodes = module
        .regions
        .get(enclosing)
        .map_or(&[][..], |r| r.nodes.as_slice());
    let (mut is_atom_node, mut outer_gamma, mut join_node) = (None, None, None);
    for &nid in nodes {
        if nid == prod.outer_node || !node_tree_uses_val(module, nid, prod.buf_val) {
            continue;
        }
        match module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::StrJoin))
                if (is_atom_node, outer_gamma, join_node) == (None, None, None) =>
            {
                let ins = module.node_inputs(nid).unwrap_or(&[]);
                let empty_sep = ins.len() == 2
                    && ins[0] == prod.buf_val
                    && empty_buffer_init(module, ins[1]).map(|(_, c)| c) == Some(CarrierKind::Str);
                if !empty_sep {
                    return None;
                }
                join_node = Some(nid);
            }
            Some(NodeKind::Prim(PrimOp::IsAnyAtom))
                if (join_node, is_atom_node) == (None, None)
                    && module.node_inputs(nid).unwrap_or(&[]) == [prod.buf_val] =>
            {
                is_atom_node = Some(nid);
            }
            Some(NodeKind::Gamma { .. }) if (join_node, outer_gamma) == (None, None) => {
                outer_gamma = Some(nid);
            }
            _ => return None,
        }
    }
    if let Some(jn) = join_node {
        let outer_out = *module.node_outputs(jn).unwrap_or(&[]).first()?;
        return Some(FoldConcatPlan {
            target_carrier: CarrierKind::Str,
            outer_out,
            cleanup: FoldCleanup::StrJoin { join_node: jn },
        });
    }
    let (is_atom_node, outer_gamma) = (is_atom_node?, outer_gamma?);
    let is_atom_v = module.node_outputs(is_atom_node).unwrap_or(&[])[0];
    let obrs = (module.node_inputs(outer_gamma).unwrap_or(&[]) == [is_atom_v])
        .then(|| gamma_branch2(module, outer_gamma))
        .flatten()?;
    let inner_nodes = module
        .regions
        .get(obrs[0])
        .map_or(&[][..], |r| r.nodes.as_slice());
    let ibrs = inner_nodes.get(1).and_then(|&n| gamma_branch2(module, n))?;
    let fbrs = module
        .regions
        .get(ibrs[0])
        .and_then(|r| r.nodes.last().copied())
        .and_then(|n| gamma_branch2(module, n))?;
    let t_nodes = module
        .regions
        .get(fbrs[1])
        .map_or(&[][..], |r| r.nodes.as_slice());
    let fbody = t_nodes
        .first()
        .filter(|_| t_nodes.len() == 1)
        .and_then(|&n| match module.nodes.get(n).map(|x| x.kind) {
            Some(NodeKind::Theta { body }) => Some(body),
            _ => None,
        })?;
    let t_ins = module.node_inputs(t_nodes[0]).unwrap_or(&[]);
    let (init_node, target_carrier) = (t_ins.len() == 2 && is_const_zero(module, t_ins[0]))
        .then(|| empty_buffer_init(module, t_ins[1]))
        .flatten()
        .filter(|(_, c)| matches!(c, CarrierKind::Bytes | CarrierKind::Str))?;
    let apply_node = find_concat_step_node(module, fbody, target_carrier)?;
    Some(FoldConcatPlan {
        target_carrier,
        outer_out: module.node_outputs(outer_gamma).unwrap_or(&[])[0],
        cleanup: FoldCleanup::Fold {
            init_node,
            apply_node,
            is_atom_node,
            outer_gamma,
        },
    })
}

pub(crate) fn find_concat_step_node(
    module: &ZirModule,
    fbody: RegionId,
    target_carrier: CarrierKind,
) -> Option<NodeId> {
    let reg = module.regions.get(fbody)?;
    let (&acc_param, &next_acc) = (reg.params.get(1)?, reg.results.get(2)?);
    let ValueOrigin::NodeOutput { node: step_nid, .. } = module.values.get(next_acc)?.origin else {
        return None;
    };
    let ins = module.node_inputs(step_nid).unwrap_or(&[]);
    let ok = match module.nodes.get(step_nid).map(|n| n.kind)? {
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => {
            ins.len() == 3
                && ins[1] == acc_param
                && matches!(
                    module.values.get(ins[0]).map(|x| x.origin),
                    Some(ValueOrigin::NodeOutput { node, .. })
                        if is_concat_lambda(module, node, target_carrier)
                )
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            ins.len() == 2
                && ins[0] == acc_param
                && module
                    .funcs
                    .get(fid)
                    .is_some_and(|f| is_concat_region(module, f.body, target_carrier))
        }
        _ => {
            ins.len() == 2
                && ins[0] == acc_param
                && is_concat_prim(module, step_nid, target_carrier)
        }
    };
    ok.then_some(step_nid)
}

fn is_concat_prim(module: &ZirModule, op_nid: NodeId, carrier: CarrierKind) -> bool {
    match (carrier, module.nodes.get(op_nid).map(|n| n.kind)) {
        (CarrierKind::Bytes, Some(NodeKind::Prim(PrimOp::BytesConcat))) => true,
        (CarrierKind::Str, Some(NodeKind::Prim(PrimOp::Add))) => module
            .node_outputs(op_nid)
            .and_then(|o| o.first().copied())
            .is_some_and(|v| is_str_val(module, v)),
        _ => false,
    }
}

fn is_concat_region(module: &ZirModule, body: RegionId, carrier: CarrierKind) -> bool {
    let Some(reg) = module
        .regions
        .get(body)
        .filter(|r| r.params.len() == 2 && r.nodes.len() == 1 && r.results.len() == 1)
    else {
        return false;
    };
    let op_nid = reg.nodes[0];
    let ins = module.node_inputs(op_nid).unwrap_or(&[]);
    let out = module.node_outputs(op_nid).and_then(|o| o.first().copied());
    ins == [reg.params[0], reg.params[1]]
        && out == Some(reg.results[0])
        && is_concat_prim(module, op_nid, carrier)
}

pub(super) fn is_concat_lambda(module: &ZirModule, lam_nid: NodeId, carrier: CarrierKind) -> bool {
    matches!(
        module.nodes.get(lam_nid).map(|n| n.kind),
        Some(NodeKind::Lambda { body, .. }) if is_concat_region(module, body, carrier)
    )
}

fn rewrite_array_fold_to_direct(
    module: &mut ZirModule,
    enclosing: RegionId,
    prod: &ProducerPlan,
    fold: &FoldConcatPlan,
) {
    let (new_ty, new_op, init_kind) = match fold.target_carrier {
        CarrierKind::Bytes => (
            ZirType::Bytes,
            PrimOp::BytesConcat,
            NodeKind::Prim(PrimOp::BytesMake),
        ),
        _ => (
            ZirType::Str,
            PrimOp::Add,
            NodeKind::Const(module.consts.push(ConstVal::Str(String::new()))),
        ),
    };
    for n in module.nodes.get_mut(prod.init_buf_node).as_mut_slice() {
        n.kind = init_kind;
    }
    let init_v = module.node_outputs(prod.init_buf_node).unwrap_or(&[])[0];
    set_val_ty(module, init_v, &new_ty);
    for &g_in in prod.gamma_buf_in_idx.as_slice() {
        for &br in prod
            .guard_false_branch
            .iter()
            .chain(prod.guard_true_branch.iter())
        {
            for p in module
                .regions
                .get(br)
                .and_then(|r| r.params.get(g_in - 1).copied())
                .as_slice()
            {
                set_val_ty(module, *p, &new_ty);
            }
        }
    }
    let buf_param = module
        .regions
        .get(prod.theta_body)
        .map_or(&[][..], |r| r.params.as_slice())[prod.buf_slot];
    set_val_ty(module, buf_param, &new_ty);
    let nodes = module
        .regions
        .get(prod.theta_body)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    let mut tracked = FastHashSet::default();
    tracked.insert(buf_param);
    for nid in nodes {
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        if module.nodes.get(nid).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::ArrayPush))
            && ins.len() == 2
            && tracked.contains(&ins[0])
        {
            let ov = module.node_outputs(nid).unwrap_or(&[])[0];
            for n in module.nodes.get_mut(nid).as_mut_slice() {
                n.kind = NodeKind::Prim(new_op);
            }
            set_val_ty(module, ov, &new_ty);
            tracked.insert(ov);
        }
    }
    let to = module.node_outputs(prod.theta_node).unwrap_or(&[])[prod.buf_slot];
    set_val_ty(module, to, &new_ty);
    set_val_ty(module, prod.buf_val, &new_ty);
    rewrite_uses_in_region_tree(module, enclosing, fold.outer_out, prod.buf_val);
    match fold.cleanup {
        FoldCleanup::StrJoin { join_node } => {
            let unit_cid = module.consts.push(ConstVal::Unit);
            neutralize_1out_node(module, join_node, unit_cid, ZirType::Unit);
        }
        FoldCleanup::Fold {
            init_node,
            apply_node,
            is_atom_node,
            outer_gamma,
        } => {
            let true_cid = module.consts.push(ConstVal::Bool(true));
            neutralize_1out_node(module, is_atom_node, true_cid, ZirType::Bool);
            for n in module.nodes.get_mut(apply_node).as_mut_slice() {
                n.kind = init_kind;
                n.inputs = zed_zir::IdSpan::EMPTY;
            }
            for [b0, b1] in gamma_branch2(module, outer_gamma).as_slice() {
                let dummy_val = module.node_outputs(init_node).unwrap_or(&[])[0];
                rewrite_uses_in_region_tree(module, *b0, prod.buf_val, dummy_val);
                rewrite_uses_in_region_tree(module, *b1, prod.buf_val, dummy_val);
            }
        }
    }
}

fn set_val_ty(module: &mut ZirModule, vid: ValueId, ty: &ZirType) {
    for ef in module.edge_facts.get_mut(vid.index()).as_mut_slice() {
        **ef = EdgeFact::typed(ty.clone());
    }
}
