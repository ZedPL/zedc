//! Small-`Theta` callee eligibility, `Theta` region cloning, and `O(V + E)`
//! bottom-up call-DAG ordering helpers for [`crate::inline_small`] (`Wave P3`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{ApplyTarget, FuncId, NodeKind, RegionId, ValueId, ZirModule};

use crate::inline_small::{CalleeEligibility, InlineSmallConfig};
use crate::inline_small_clone::{clone_sub_region_pub, push_child_regions};

fn scan_callee_node(
    module: &ZirModule,
    kind: NodeKind,
    theta_depth: usize,
    counts: &mut (usize, usize, usize, bool),
    work: &mut Vec<(RegionId, usize)>,
) -> bool {
    counts.0 += 1;
    match kind {
        NodeKind::Const(_) | NodeKind::Prim(_) | NodeKind::LoadParam { .. } => true,
        NodeKind::Apply {
            target: ApplyTarget::Direct(_),
        } => {
            counts.3 = true;
            true
        }
        NodeKind::Gamma { .. } => {
            counts.1 += 1;
            let mut kids = Vec::new();
            push_child_regions(module, kind, &mut kids);
            work.extend(kids.into_iter().map(|k| (k, theta_depth)));
            true
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            counts.1 += 1;
            let mut kids = Vec::new();
            use crate::inline_small_else::push_else_handle_regions as push_eh;
            push_eh(module, body, arms, default_arm, &mut kids);
            work.extend(kids.into_iter().map(|k| (k, theta_depth)));
            true
        }
        NodeKind::Theta { body } => {
            if theta_depth >= 1 {
                return false;
            }
            counts.2 += 1;
            work.push((body, theta_depth + 1));
            true
        }
        NodeKind::Lambda { .. }
        | NodeKind::Apply { .. }
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::Return => false,
    }
}

/// Classifies `fid` for small pure helper inlining, permitting at most
/// `cfg.max_theta_nodes` non-nested (`theta_depth <= 1`) `Theta` loops alongside
/// `Gamma`/`ElseHandle` control flow within `cfg.max_callee_nodes`.
pub(crate) fn classify_callee_theta_aware(
    module: &ZirModule,
    fid: FuncId,
    is_recursive: bool,
    is_special: bool,
    cfg: &InlineSmallConfig,
) -> CalleeEligibility {
    if is_recursive || is_special {
        return if is_recursive {
            CalleeEligibility::Recursive
        } else {
            CalleeEligibility::ImpureOrSpecial
        };
    }
    let Some(fdef) = module.funcs.get(fid) else {
        return CalleeEligibility::ImpureOrSpecial;
    };
    let (mut work, mut counts) = (vec![(fdef.body, 0usize)], (0usize, 0usize, 0usize, false));

    while let Some((rid, theta_depth)) = work.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid)
                    && !scan_callee_node(module, node.kind, theta_depth, &mut counts, &mut work)
                {
                    return CalleeEligibility::ImpureOrSpecial;
                }
            }
        }
    }
    if counts.2 > cfg.max_theta_nodes {
        return if cfg.max_theta_nodes == 0 {
            CalleeEligibility::ImpureOrSpecial
        } else {
            CalleeEligibility::TooLarge
        };
    }
    if counts.0 > cfg.max_callee_nodes || counts.1 > cfg.max_gamma_nodes {
        return CalleeEligibility::TooLarge;
    }
    CalleeEligibility::Eligible(counts.0, counts.3)
}

/// Deep-clones a `NodeKind::Theta { body }` into a fresh `RegionKind::ThetaBody`
/// region with fresh `RegionParam` values and remapped internal edges.
pub(crate) fn clone_theta_node(
    module: &mut ZirModule,
    body: RegionId,
    outer_map: &FastHashMap<ValueId, ValueId>,
) -> Option<NodeKind> {
    let new_body = clone_sub_region_pub(module, body, outer_map)?;
    Some(NodeKind::Theta { body: new_body })
}

/// Deterministic `O(V + E)` bottom-up topological order over direct-call graph `adj`.
pub(crate) fn compute_bottom_up_order(adj: &[Vec<usize>]) -> Vec<usize> {
    let (n, mut order) = (adj.len(), Vec::with_capacity(adj.len()));
    let (mut state, mut stack): (Vec<u8>, Vec<(usize, usize)>) = (vec![0; n], Vec::new());
    for start in 0..n {
        if state[start] != 0 {
            continue;
        }
        state[start] = 1;
        stack.push((start, 0));
        while let Some((u, ei)) = stack.last_mut() {
            let u = *u;
            if *ei < adj[u].len() {
                let v = adj[u][*ei];
                *ei += 1;
                if v < n && state[v] == 0 {
                    state[v] = 1;
                    stack.push((v, 0));
                }
            } else {
                stack.pop();
                state[u] = 2;
                order.push(u);
            }
        }
    }
    order
}

/// Collects regions in `body` with `Theta` depth and cold `ElseHandle` status.
pub(crate) fn collect_func_regions_by_depth(
    module: &ZirModule,
    body: RegionId,
) -> Vec<crate::inline_small::inline_budget::RegionVisit> {
    crate::inline_small::inline_budget::collect_func_regions_classified(module, body)
}

struct ThetaSlotPlan {
    slot: usize,
    shape: crate::loop_record_sroa::AggShape,
    make_nid: zed_zir::NodeId,
    next_fields: Vec<ValueId>,
    field_facts: Vec<zed_zir::EdgeFact>,
    projs: Vec<(zed_zir::NodeId, ValueId, usize)>,
}

fn collect_theta_param_projs(
    module: &ZirModule,
    body_rid: RegionId,
    param_val: ValueId,
    shape: &crate::loop_record_sroa::AggShape,
) -> Option<Vec<(zed_zir::NodeId, ValueId, usize)>> {
    use crate::loop_record_sroa::AggShape;
    let (mut projs, mut stack) = (Vec::new(), vec![(body_rid, false)]);
    while let Some((rid, _)) = stack.pop() {
        let reg = module.regions.get(rid)?;
        if reg.results.contains(&param_val) {
            return None;
        }
        for &nid in &reg.nodes {
            let node = module.nodes.get(nid)?;
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if ins.contains(&param_val) {
                if ins != [param_val] {
                    return None;
                }
                let fidx = match (shape, node.kind) {
                    (AggShape::Tuple(n), NodeKind::Prim(zed_zir::PrimOp::TupleGet(i)))
                        if (i as usize) < *n =>
                    {
                        i as usize
                    }
                    (AggShape::Record(ks), NodeKind::Prim(zed_zir::PrimOp::RecordGet(s))) => {
                        ks.iter().position(|&k| k == s)?
                    }
                    _ => return None,
                };
                let &[ov] = module.node_outputs(nid)? else {
                    return None;
                };
                projs.push((nid, ov, fidx));
            }
            crate::wave_o8_util::push_child_regions(module, node.kind, false, &mut stack);
        }
    }
    (!projs.is_empty()).then_some(projs)
}

fn analyze_theta_aggregates(
    module: &ZirModule,
    theta_nid: zed_zir::NodeId,
    body_rid: RegionId,
) -> Vec<ThetaSlotPlan> {
    use crate::loop_record_sroa::{
        MAX_RECORD_SROA_FIELDS, count_uses_in_subtree, repr_conflict, val_repr,
    };
    let ins = module.node_inputs(theta_nid).unwrap_or(&[]);
    let outs = module.node_outputs(theta_nid).unwrap_or(&[]);
    let Some(breg) = module.regions.get(body_rid) else {
        return Vec::new();
    };
    let n = ins.len();
    if breg.params.len() != n
        || outs.len() != n
        || breg.results.len() != n + 1
        || crate::inline_leaf::body_has_load_param(module, body_rid)
    {
        return Vec::new();
    }
    let (mut total_slots, mut plans) = (breg.params.len(), Vec::new());
    for slot in 0..breg.params.len() {
        let (init_v, param_v, next_v) = (ins[slot], breg.params[slot], breg.results[slot + 1]);
        let Some(def) = module.values.get(next_v) else {
            continue;
        };
        let zed_zir::ValueOrigin::NodeOutput {
            node: make_nid,
            index: 0,
        } = def.origin
        else {
            continue;
        };
        if def.region != body_rid || count_uses_in_subtree(module, body_rid, next_v) != 1 {
            continue;
        }
        let Some((shape, next_fields)) = crate::inline_leaf::parse_agg_make(module, make_nid)
        else {
            continue;
        };
        if total_slots.saturating_sub(1) + next_fields.len() > MAX_RECORD_SROA_FIELDS {
            continue;
        }
        let Some(field_facts) =
            crate::wave_o8_util::join_theta_field_facts(module, init_v, &shape, &next_fields)
        else {
            continue;
        };
        let Some(projs) = collect_theta_param_projs(module, body_rid, param_v, &shape) else {
            continue;
        };
        if !projs
            .iter()
            .any(|&(_, ov, fi)| repr_conflict(field_facts[fi].value_repr(), val_repr(module, ov)))
        {
            total_slots = total_slots - 1 + next_fields.len();
            plans.push(ThetaSlotPlan {
                slot,
                shape,
                make_nid,
                next_fields,
                field_facts,
                projs,
            });
        }
    }
    plans
}

#[derive(Default)]
struct ThetaExpandAcc {
    new_ins: Vec<ValueId>,
    new_outs: Vec<ValueId>,
    new_params: Vec<ValueId>,
    new_results: Vec<ValueId>,
    pre: Vec<zed_zir::NodeId>,
    post: Vec<zed_zir::NodeId>,
    proj_map: FastHashMap<ValueId, ValueId>,
    dead: Vec<zed_zir::NodeId>,
}

fn expand_theta_slot(
    module: &mut ZirModule,
    ctx: (RegionId, zed_zir::NodeId, RegionId, zed_span::Span),
    old_io: (ValueId, ValueId, ValueId),
    p: ThetaSlotPlan,
    acc: &mut ThetaExpandAcc,
    report: &mut crate::loop_record_sroa::LoopRecordSroaReport,
) {
    use crate::{inline_small_else as ise, loop_record_sroa as lrs};
    let (parent_rid, theta_nid, body_rid, span) = ctx;
    let (old_in, old_out, old_param) = old_io;
    let nf = p.field_facts.len();
    let (mut sp, mut se) = (Vec::with_capacity(nf), Vec::with_capacity(nf));
    for (fi, fact) in p.field_facts.iter().enumerate() {
        let op = match &p.shape {
            lrs::AggShape::Tuple(_) => zed_zir::PrimOp::TupleGet(fi as u32),
            lrs::AggShape::Record(ks) => zed_zir::PrimOp::RecordGet(ks[fi]),
        };
        let (pn, pv) = ise::emit_sroa_node(
            module,
            parent_rid,
            NodeKind::Prim(op),
            &[old_in],
            fact.clone(),
            span,
        );
        acc.pre.push(pn);
        acc.new_ins.push(pv);
        let bv = if fi == 0 {
            lrs::set_edge_fact(module, old_param, fact.clone());
            old_param
        } else {
            use zed_zir::ValueOrigin::RegionParam;
            let o = RegionParam {
                region: body_rid,
                index: 0,
            };
            crate::wave_o8_util::alloc_value(module, body_rid, o, fact.clone())
        };
        let orig_o = zed_zir::ValueOrigin::NodeOutput {
            node: theta_nid,
            index: 0,
        };
        let ev = crate::wave_o8_util::alloc_value(module, parent_rid, orig_o, fact.clone());
        sp.push(bv);
        se.push(ev);
        acc.new_params.push(bv);
        acc.new_outs.push(ev);
    }
    report.record_gets_folded += p.projs.len();
    for (pnid, ov, fi) in p.projs {
        acc.proj_map.insert(ov, sp[fi]);
        acc.dead.push(pnid);
    }
    acc.new_results.extend(p.next_fields);
    acc.dead.push(p.make_nid);
    report.record_makes_eliminated += 1;
    ise::emit_theta_recon(
        module,
        parent_rid,
        &p.shape,
        se,
        old_out,
        span,
        &mut acc.post,
    );
}

/// Unpacks one level of loop-carried `RecordMake`/`TupleMake` on `theta_nid`.
pub(crate) fn sroa_theta_aggregates(
    module: &mut ZirModule,
    parent_rid: RegionId,
    theta_nid: zed_zir::NodeId,
    body_rid: RegionId,
    unit_cid: &mut Option<zed_zir::ConstId>,
    report: &mut crate::loop_record_sroa::LoopRecordSroaReport,
) {
    use crate::inline_small_else::{ThetaCommit, commit_theta_sroa};
    let plans = analyze_theta_aggregates(module, theta_nid, body_rid);
    let Some(r) = (!plans.is_empty())
        .then(|| module.regions.get(body_rid))
        .flatten()
    else {
        return;
    };
    let (old_params, old_results) = (r.params.clone(), r.results.clone());
    let span = module
        .node_span(theta_nid)
        .unwrap_or_else(zed_span::Span::synthetic);
    let old_ins = module.node_inputs(theta_nid).unwrap_or(&[]).to_vec();
    let old_outs = module.node_outputs(theta_nid).unwrap_or(&[]).to_vec();

    let mut by_slot: FastHashMap<_, _> = plans.into_iter().map(|p| (p.slot, p)).collect();
    let mut acc = ThetaExpandAcc {
        new_results: vec![old_results[0]],
        ..Default::default()
    };
    for slot in 0..old_params.len() {
        let io = (old_ins[slot], old_outs[slot], old_params[slot]);
        let ctx = (parent_rid, theta_nid, body_rid, span);
        if let Some(p) = by_slot.remove(&slot) {
            expand_theta_slot(module, ctx, io, p, &mut acc, report);
        } else {
            acc.new_ins.push(old_ins[slot]);
            acc.new_outs.push(old_outs[slot]);
            acc.new_params.push(old_params[slot]);
            acc.new_results.push(old_results[slot + 1]);
        }
    }
    let tc = ThetaCommit {
        parent_rid,
        theta_nid,
        body_rid,
        new_ins: &acc.new_ins,
        new_outs: &acc.new_outs,
        new_params: acc.new_params,
        new_results: acc.new_results,
        pre_nodes: &acc.pre,
        post_nodes: &acc.post,
        proj_map: &acc.proj_map,
        dead_nodes: &acc.dead,
    };
    commit_theta_sroa(module, tc, unit_cid);
}

pub(crate) fn is_prelude_math_core(m: &ZirModule, body: RegionId) -> bool {
    const K: [u64; 12] = [
        0x40262e42fefa39ef,
        0x3fd62e42fefa39ef,
        0x3ff921fb50000000,
        0x3e5110b460000000,
        0x3c91a62630000000,
        0x4170000000000000,
        0x3ff6a09e667f3bcd,
        0x3fe6a09e667f3bcc,
        0x3fe62e42fefa39ef,
        0x3e70000000000000,
        0x40b0000000000000,
        0x3f30000000000000,
    ];
    let (mut mask, mut work) = (0u16, vec![body]);
    while let Some(rid) = work.pop() {
        for &nid in m.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            if let Some(n) = m.nodes.get(nid) {
                if let NodeKind::Const(c) = n.kind
                    && let Some(zed_zir::ConstVal::F64(f)) = m.const_val(c)
                    && let Some(i) = K.iter().position(|&r| r == f.get().to_bits())
                {
                    mask |= 1u16 << i;
                }
                push_child_regions(m, n.kind, &mut work);
            }
        }
    }
    [0x3, 0x1c, 0x1e0, 0xe20].iter().any(|&g| mask & g == g)
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_zir::{ConstVal, EdgeFact, IntrinsicId, ModuleBuilder, ParamSpec, PrimOp, ZirType};

    #[test]
    fn theta_and_prelude_math_guards_cover_oob_and_wrappers() {
        let (mut z, cfg, g) = (
            ZirModule::new(),
            InlineSmallConfig::default(),
            crate::inline_small::is_prelude_fast_math_wrapper,
        );
        assert_eq!(
            classify_callee_theta_aware(&z, FuncId(99), false, false, &cfg),
            CalleeEligibility::ImpureOrSpecial
        );
        assert!(
            clone_theta_node(&mut z, RegionId(99), &FastHashMap::default()).is_none()
                && !g(&z, FuncId(99))
        );
        assert!(analyze_theta_aggregates(&z, zed_zir::NodeId(99), RegionId(99)).is_empty());
        let (mut mb, mut it) = (ModuleBuilder::new(), zed_intern::Interner::new());
        let (sp, ff) = (zed_span::Span::synthetic(), EdgeFact::typed(ZirType::F64));
        let ps = [ParamSpec {
            name: Some(it.intern("x")),
            fact: ff.clone(),
        }];
        let [(fc, rc, _), (fw, rw, pw), (fb, rb, pb), (fs, rs, pv)] =
            ["c", "w", "b", "s"].map(|n| mb.begin_function(it.intern(n), &ps, false, sp).expect(n));
        let k = [11.090_354_888_959_125, 0.346_573_590_279_972_64].map(|v| {
            mb.emit_const(rc, ConstVal::F64(zed_num::CanonF64::new(v)), ff.clone(), sp)
                .expect("k")
                .1
        });
        let ffs = std::slice::from_ref(&ff);
        let [ow, ob] = [(rw, pw[0]), (rb, pb[0])].map(|(r, x)| {
            mb.emit_apply(r, ApplyTarget::Direct(fc), &[x], ffs, sp)
                .expect("a")
                .1[0]
        });
        let (_, sb) = mb.emit_prim(rb, PrimOp::Add, &[ob, pb[0]], ff, sp).unwrap();
        for (r, v) in [(rc, k[1]), (rw, ow), (rb, sb), (rs, pv[0])] {
            mb.set_region_results(r, &[v]).unwrap();
        }
        mb.record_intrinsic(fs, IntrinsicId::MathSqrt);
        let m = mb.finish();
        assert!(g(&m, fw) && g(&m, fs) && !g(&m, fb) && !g(&m, fc));
    }
}
