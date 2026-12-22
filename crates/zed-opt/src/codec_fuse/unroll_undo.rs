//! Speculative collapse of `loop_nest_opt::unroll_tile` 4x-unrolled `Gamma`
//! diamonds back to their equivalent scalar `Theta` for `codec_fuse`.
//!
//! Because 4x inner-`Theta` unrolling runs before `ump8_carrier_codec_pass`, a
//! counted producer or consumer `Theta` containing `BytesGet`/`StrByteAt`/
//! `ArrayGet` arrives wrapped in `Gamma(limit > 3 && iv < limit - 3)` with
//! `br_scalar = [Theta_orig]` and `br_quad = [Theta_4x, Lt, Gamma_tail]`.
//! Collapsing that diamond on a speculative candidate restores the canonical
//! scalar `Theta` for push-automaton deforestation while leaving non-fusable
//! numeric loops untouched.

#![forbid(unsafe_code)]

use zed_hash::FxHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, IdSpan, Node, NodeId, NodeKind, PrimOp, Region, RegionId,
    RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::codec_fuse::clone::push_region_pool;
use crate::codec_fuse::scan::node_tree_uses_val;
use crate::codec_fuse::scan_real::collect_else_atom_sequence;
use crate::laws::clone::clone_region_tree;
use crate::laws::compact::compact_module;
use crate::laws::index::{ModuleIndex, RewriteBatch};
use crate::wave_o8_util::{push_child_regions, push_value_pool};

struct UnrollDiamond {
    parent_rid: RegionId,
    gamma_nid: NodeId,
    theta_scalar: NodeId,
    scalar_body: RegionId,
    guard_nodes: Vec<NodeId>,
}

fn collect_unroll_diamonds(module: &ZirModule, func: FuncId) -> Vec<UnrollDiamond> {
    let Some(root) = module.funcs.get(func).map(|f| f.body) else {
        return Vec::new();
    };
    let mut hits = Vec::new();
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        let nodes = module
            .regions
            .get(rid)
            .map_or(&[][..], |r| r.nodes.as_slice());
        for &nid in nodes {
            if let Some((theta_scalar, scalar_body, guard_nodes)) =
                match_unroll4_gamma(module, rid, nid)
            {
                hits.push(UnrollDiamond {
                    parent_rid: rid,
                    gamma_nid: nid,
                    theta_scalar,
                    scalar_body,
                    guard_nodes,
                });
                continue;
            }
            for n in module.nodes.get(nid).as_slice() {
                push_child_regions(module, n.kind, false, &mut stack);
            }
        }
    }
    hits
}

fn apply_unroll_diamonds(module: &mut ZirModule, hits: Vec<UnrollDiamond>) -> Option<ZirModule> {
    let idx = ModuleIndex::build(module);
    let mut batch = RewriteBatch::new(module, usize::MAX);
    for hit in hits {
        let sp = module
            .node_span(hit.gamma_nid)
            .unwrap_or_else(Span::synthetic);
        let theta_ins = module.node_inputs(hit.theta_scalar).unwrap_or(&[]).to_vec();
        let g_outs = module.node_outputs(hit.gamma_nid).unwrap_or(&[]).to_vec();
        let out_facts: Vec<EdgeFact> = g_outs
            .iter()
            .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
            .collect();
        let new_body = clone_region_tree(
            &mut batch,
            module,
            &idx,
            hit.scalar_body,
            RegionKind::ThetaBody,
            &FxHashMap::default(),
        );
        let (_, new_outs) = batch.emit_node(
            module,
            hit.parent_rid,
            Some(hit.gamma_nid),
            NodeKind::Theta { body: new_body },
            &theta_ins,
            &out_facts,
            sp,
        );
        for (old_o, new_o) in g_outs.into_iter().zip(new_outs) {
            batch.substitute(old_o, new_o);
        }
        batch.mark_dead(hit.gamma_nid);
        mark_unused_guard_nodes(
            module,
            hit.parent_rid,
            hit.gamma_nid,
            &hit.guard_nodes,
            &mut batch,
        );
    }
    compact_module(module, &mut batch).ok()
}

/// Speculatively collapses `unroll_tile` 4x `Gamma` diamonds inside `func` into a
/// new candidate [`ZirModule`], returning `None` without cloning when `func` has
/// none or contains no carrier-emission ops eligible for `codec_fuse`.
pub(super) fn try_collapse_unrolled_func_candidate(
    module: &ZirModule,
    func: FuncId,
) -> Option<ZirModule> {
    if !func_has_carrier_emit(module, func) {
        return None;
    }
    let hits = collect_unroll_diamonds(module, func);
    if hits.is_empty() {
        return None;
    }
    let mut cand = module.clone();
    apply_unroll_diamonds(&mut cand, hits)
}

fn func_has_carrier_emit(module: &ZirModule, func: FuncId) -> bool {
    let Some(root) = module.funcs.get(func).map(|f| f.body) else {
        return false;
    };
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for n in module.nodes.get(nid).as_slice() {
                    if crate::codec_fuse::inline_stage::is_carrier_emit_node(module, nid, n.kind) {
                        return true;
                    }
                    push_child_regions(module, n.kind, false, &mut stack);
                }
            }
        }
    }
    false
}

/// Collapses all `unroll_tile` 4x `Gamma` diamonds inside `func` back to their
/// scalar `Theta`, returning the number of diamonds collapsed.
pub(super) fn collapse_unrolled_thetas_in_func(module: &mut ZirModule, func: FuncId) -> usize {
    let hits = collect_unroll_diamonds(module, func);
    let count = hits.len();
    if count == 0 {
        return 0;
    }
    if let Some(compacted) = apply_unroll_diamonds(module, hits) {
        *module = compacted;
        count
    } else {
        0
    }
}

fn mark_unused_guard_nodes(
    module: &ZirModule,
    parent_rid: RegionId,
    gamma_nid: NodeId,
    guard_nodes: &[NodeId],
    batch: &mut RewriteBatch,
) {
    for reg in module.regions.get(parent_rid).as_slice() {
        for &gn in guard_nodes {
            for &&gv in module.node_outputs(gn).and_then(|o| o.first()).as_slice() {
                if reg.results.contains(&gv) {
                    continue;
                }
                let used_elsewhere = reg.nodes.iter().any(|&other| {
                    other != gamma_nid
                        && other != gn
                        && !guard_nodes.contains(&other)
                        && node_tree_uses_val(module, other, gv)
                });
                if !used_elsewhere {
                    batch.mark_dead(gn);
                }
            }
        }
    }
}

fn match_unroll4_gamma(
    module: &ZirModule,
    parent_rid: RegionId,
    g_nid: NodeId,
) -> Option<(NodeId, RegionId, Vec<NodeId>)> {
    let NodeKind::Gamma { branches } = module.nodes.get(g_nid)?.kind else {
        return None;
    };
    let &[br_scalar, br_quad] = module.gamma_branches(branches)? else {
        return None;
    };
    let &[cond] = module.node_inputs(g_nid)? else {
        return None;
    };
    let guard_nodes = collect_unroll_guard_nodes(module, parent_rid, cond)?;
    let rs = module.regions.get(br_scalar)?;
    if !rs.params.is_empty() || rs.nodes.len() != 1 {
        return None;
    }
    let theta_scalar = rs.nodes[0];
    let NodeKind::Theta { body: scalar_body } = module.nodes.get(theta_scalar)?.kind else {
        return None;
    };
    let sc_ins = module.node_inputs(theta_scalar)?;
    if rs.results.as_slice() != module.node_outputs(theta_scalar)? {
        return None;
    }
    is_unroll_quad_branch(module, br_quad, sc_ins).then_some((
        theta_scalar,
        scalar_body,
        guard_nodes,
    ))
}

fn collect_unroll_guard_nodes(
    module: &ZirModule,
    parent_rid: RegionId,
    cond: ValueId,
) -> Option<Vec<NodeId>> {
    let and_nid = prim_output_node(module, cond, PrimOp::And)?;
    let &[a0, a1] = module.node_inputs(and_nid)? else {
        return None;
    };
    let gt_nid = prim_output_node(module, a0, PrimOp::Gt)?;
    let lt_nid = prim_output_node(module, a1, PrimOp::Lt)?;
    let mut guards = Vec::with_capacity(5);
    for nid in [and_nid, gt_nid, lt_nid] {
        if module.nodes.get(nid).map(|n| n.region) == Some(parent_rid) {
            guards.push(nid);
        }
    }
    if let Some(&[_, lm3]) = module.node_inputs(lt_nid)
        && let Some(sub_nid) = prim_output_node(module, lm3, PrimOp::Sub)
        && module.nodes.get(sub_nid).map(|n| n.region) == Some(parent_rid)
    {
        guards.push(sub_nid);
    }
    if let Some(&[_, c3]) = module.node_inputs(gt_nid)
        && let Some(ValueOrigin::NodeOutput { node: c3_nid, .. }) =
            module.values.get(c3).map(|v| v.origin)
        && module.nodes.get(c3_nid).map(|n| n.region) == Some(parent_rid)
        && matches!(
            module.nodes.get(c3_nid).map(|n| n.kind),
            Some(NodeKind::Const(_))
        )
    {
        guards.push(c3_nid);
    }
    Some(guards)
}

fn prim_output_node(module: &ZirModule, vid: ValueId, op: PrimOp) -> Option<NodeId> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(vid)?.origin else {
        return None;
    };
    (module.nodes.get(node)?.kind == NodeKind::Prim(op)).then_some(node)
}

fn is_unroll_quad_branch(module: &ZirModule, br_quad: RegionId, sc_ins: &[ValueId]) -> bool {
    let Some(rq) = module.regions.get(br_quad) else {
        return false;
    };
    if !rq.params.is_empty() || rq.nodes.len() != 3 {
        return false;
    }
    let (theta_quad, cmp_nid, g_tail) = (rq.nodes[0], rq.nodes[1], rq.nodes[2]);
    let is_quad_theta = matches!(
        module.nodes.get(theta_quad).map(|n| n.kind),
        Some(NodeKind::Theta { .. })
    ) && module.node_inputs(theta_quad) == Some(sc_ins);
    if !is_quad_theta
        || module.nodes.get(cmp_nid).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::Lt))
    {
        return false;
    }
    let Some(NodeKind::Gamma { branches: tbrs }) = module.nodes.get(g_tail).map(|n| n.kind) else {
        return false;
    };
    let Some(&[br_done, br_tail]) = module.gamma_branches(tbrs) else {
        return false;
    };
    let Some(q_outs) = module.node_outputs(theta_quad) else {
        return false;
    };
    let done_ok = module
        .regions
        .get(br_done)
        .is_some_and(|r| r.nodes.is_empty() && r.results.as_slice() == q_outs);
    let tail_ok = module.regions.get(br_tail).is_some_and(|r| {
        r.nodes.len() == 1
            && matches!(
                module.nodes.get(r.nodes[0]).map(|n| n.kind),
                Some(NodeKind::Theta { .. })
            )
            && module.node_inputs(r.nodes[0]) == Some(q_outs)
            && module.node_outputs(r.nodes[0]) == Some(r.results.as_slice())
    });
    done_ok && tail_ok && module.node_outputs(g_tail) == Some(rq.results.as_slice())
}

/// Restores any duplicate `ElseHandle` atoms dropped when collapsing a 4x
/// unrolled `Gamma` diamond by emitting a single unreachable `Gamma(false)`
/// witness block, preserving `verify_carrier_codec_cert` error-order parity
/// with zero runtime instructions.
pub(super) fn reconcile_unrolled_else_atoms(
    module: &mut ZirModule,
    root: RegionId,
    pre_else: &[SymId],
) -> bool {
    let post_else = collect_else_atom_sequence(module, root);
    if post_else == pre_else {
        return true;
    }
    if post_else.len() >= pre_else.len() || !pre_else.starts_with(&post_else) {
        return false;
    }
    let missing = &pre_else[post_else.len()..];
    let c_false = emit_simple_const(module, root, ConstVal::Bool(false), ZirType::Bool);
    let c_zero = emit_simple_const(module, root, ConstVal::Int(Int::from(0)), ZirType::Int);
    let br_false = push_empty_region(module, RegionKind::GammaBranch, &[], vec![c_zero]);
    let br_true = push_empty_region(module, RegionKind::GammaBranch, &[], vec![c_zero]);
    for &atom in missing {
        let eb = push_empty_region(module, RegionKind::ElseBody, &[], vec![c_zero]);
        let eh = push_empty_region(
            module,
            RegionKind::ElseHandler,
            &[EdgeFact::default()],
            vec![c_zero],
        );
        let arm_start = u32::try_from(module.else_arm_pool.len()).unwrap_or(u32::MAX);
        module.else_arm_pool.push(ElseArm { atom, handler: eh });
        let arms = IdSpan::new(arm_start, 1);
        let _ = emit_region_node(
            module,
            br_true,
            NodeKind::ElseHandle {
                body: eb,
                arms,
                default_arm: None,
            },
            &[],
            ZirType::Int,
        );
    }
    let br_span = push_region_pool(module, &[br_false, br_true]);
    let _ = emit_region_node(
        module,
        root,
        NodeKind::Gamma { branches: br_span },
        &[c_false],
        ZirType::Int,
    );
    collect_else_atom_sequence(module, root) == pre_else
}

fn emit_simple_const(
    module: &mut ZirModule,
    region: RegionId,
    val: ConstVal,
    ty: ZirType,
) -> ValueId {
    let cid = module.consts.push(val);
    emit_region_node(module, region, NodeKind::Const(cid), &[], ty)
}

fn emit_region_node(
    module: &mut ZirModule,
    region: RegionId,
    kind: NodeKind,
    inputs: &[ValueId],
    out_ty: ZirType,
) -> ValueId {
    let in_span = push_value_pool(module, inputs);
    let nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let out_vid = module.values.push(ValueDef {
        region,
        origin: ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        name: None,
    });
    module.edge_facts.push(EdgeFact::typed(out_ty));
    let out_span = push_value_pool(module, &[out_vid]);
    let pushed = module.nodes.push(Node {
        kind,
        inputs: in_span,
        outputs: out_span,
        region,
    });
    module.node_spans.push(Span::synthetic());
    for reg in module.regions.get_mut(region).as_mut_slice() {
        reg.nodes.push(pushed);
    }
    out_vid
}

fn push_empty_region(
    module: &mut ZirModule,
    kind: RegionKind,
    param_facts: &[EdgeFact],
    results: Vec<ValueId>,
) -> RegionId {
    let rid = RegionId(u32::try_from(module.regions.len()).unwrap_or(u32::MAX));
    let mut params = Vec::with_capacity(param_facts.len());
    for (idx, fact) in param_facts.iter().enumerate() {
        let vid = module.values.push(ValueDef {
            region: rid,
            origin: ValueOrigin::RegionParam {
                region: rid,
                index: u32::try_from(idx).unwrap_or(0),
            },
            name: None,
        });
        module.edge_facts.push(fact.clone());
        params.push(vid);
    }
    let pushed = module.regions.push(Region {
        kind,
        params,
        nodes: Vec::new(),
        results,
    });
    debug_assert_eq!(pushed, rid);
    pushed
}
