//! Read-only non-escape & single-drop alias checks for outer-`Theta` ping-pong reuse.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_rt::{ARRAY_PREALLOC_FLAT_F64, ARRAY_PREALLOC_FLAT_I64, ObjTag};
use zed_zir::{
    NodeId, NodeKind, PrimOp, RcOp, Region, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::{BoundSource, PlanCtx, node_kind_ins, val_node};
use crate::abi_map::ValRepr;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower_frame::push_child_regions;

fn ops_mention_any(ops: &[RcOp], targets: &FastHashSet<ValueId>, skip: Option<RcOp>) -> bool {
    for &op in ops {
        if skip != Some(op) && targets.iter().any(|&v| rc_op_mentions(op, v)) {
            return true;
        }
    }
    false
}

fn region_ops_mention_any(cx: &PlanCtx<'_>, rid: RegionId, targets: &FastHashSet<ValueId>) -> bool {
    cx.rc.region(rid).is_some_and(|r| {
        ops_mention_any(&r.entry_ops, targets, None) || ops_mention_any(&r.exit_ops, targets, None)
    })
}

pub(super) fn seed_only_used_by_step(
    cx: &PlanCtx<'_>,
    outer_body: RegionId,
    seed_vid: ValueId,
    step_nid: NodeId,
    inner_nid: NodeId,
    unroll_nid: Option<NodeId>,
    else_br: Option<RegionId>,
) -> bool {
    let zir = cx.zir;
    let mut seed_set = FastHashSet::default();
    seed_set.insert(seed_vid);
    let mut stack = vec![outer_body];
    let mut inner_uses = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            return false;
        };
        if region_ops_mention_any(cx, rid, &seed_set)
            || (reg.results.contains(&seed_vid) && Some(rid) != else_br)
        {
            return false;
        }
        for &nid in &reg.nodes {
            if cx.rc.node(nid).is_some_and(|nops| {
                ops_mention_any(&nops.pre, &seed_set, None)
                    || ops_mention_any(&nops.post, &seed_set, None)
            }) {
                return false;
            }
            for &inp in zir.node_inputs(nid).unwrap_or(&[]) {
                if inp == seed_vid {
                    if nid == step_nid || nid == inner_nid || Some(nid) == unroll_nid {
                        inner_uses += 1;
                    } else {
                        return false;
                    }
                }
            }
            if let Some(n) = zir.nodes.get(nid) {
                push_child_regions(zir, n.kind, &mut stack);
            }
        }
    }
    (1..=2).contains(&inner_uses)
}

/// Verifies that `push_nid` is the sole mutating/consuming use of `pvid` in
/// `inner_body` and that every other use of `pvid` (including aliases forwarded
/// into `Gamma` or `ElseHandle` child regions) is a read-only `ArrayGet` with
/// zero `RcOp`s mentioning `pvid` or its aliases.
fn inner_builder_reads_are_safe(
    cx: &PlanCtx<'_>,
    inner_body: RegionId,
    chain_vals: &FastHashSet<ValueId>,
    push_nids: &FastHashSet<NodeId>,
) -> bool {
    let zir = cx.zir;
    let mut aliases: FastHashSet<ValueId> = chain_vals.clone();
    let mut push_uses = 0usize;
    let mut stack = vec![(inner_body, true)];
    while let Some((rid, is_root)) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            return false;
        };
        if region_ops_mention_any(cx, rid, &aliases)
            || (!is_root && reg.results.iter().any(|v| aliases.contains(v)))
        {
            return false;
        }
        for &nid in &reg.nodes {
            if cx.rc.node(nid).is_some_and(|nops| {
                ops_mention_any(&nops.pre, &aliases, None)
                    || ops_mention_any(&nops.post, &aliases, None)
            }) {
                return false;
            }
            let ins = zir.node_inputs(nid).unwrap_or(&[]);
            if push_nids.contains(&nid) {
                if !ins.first().is_some_and(|v| chain_vals.contains(v))
                    || ins[1..].iter().any(|v| aliases.contains(v))
                {
                    return false;
                }
                push_uses += 1;
                continue;
            }
            let uses_b = ins.iter().any(|v| aliases.contains(v));
            let Some(n) = zir.nodes.get(nid) else {
                return false;
            };
            if uses_b && !check_readonly_array_use(zir, n.kind, ins, &mut aliases, false) {
                return false;
            }
            let mut kids = Vec::new();
            push_child_regions(zir, n.kind, &mut kids);
            for k in kids {
                stack.push((k, false));
            }
        }
    }
    push_uses == push_nids.len()
}

pub(super) fn prev_is_readonly_and_single_dropped(
    cx: &PlanCtx<'_>,
    outer_body: RegionId,
    step_nid: NodeId,
    final_pos: usize,
    has_trailing: bool,
    prev_pvid: ValueId,
) -> bool {
    let zir = cx.zir;
    let mut aliases: FastHashSet<ValueId> = FastHashSet::default();
    aliases.insert(prev_pvid);
    let mut drop_count = 0usize;
    if let Some(r) = cx.rc.region(outer_body) {
        if ops_mention_any(&r.entry_ops, &aliases, None)
            || ops_mention_any(&r.exit_ops, &aliases, Some(RcOp::Drop(prev_pvid)))
        {
            return false;
        }
        for &op in &r.exit_ops {
            if op == RcOp::Drop(prev_pvid) {
                drop_count += 1;
            }
        }
    }
    let mut stack = vec![(outer_body, true)];
    while let Some((rid, is_outer)) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            return false;
        };
        if !is_outer
            && (reg.results.iter().any(|v| aliases.contains(v))
                || region_ops_mention_any(cx, rid, &aliases))
        {
            return false;
        }
        for (pos, &nid) in reg.nodes.iter().enumerate() {
            if !check_prev_node(
                cx,
                nid,
                is_outer,
                pos,
                step_nid,
                final_pos,
                has_trailing,
                prev_pvid,
                &mut aliases,
                &mut drop_count,
                &mut stack,
            ) {
                return false;
            }
        }
    }
    drop_count == 1
}

#[expect(
    clippy::too_many_arguments,
    reason = "alias/drop walker threads position, step target, alias set, drop count, and worklist"
)]
fn check_prev_node(
    cx: &PlanCtx<'_>,
    nid: NodeId,
    is_outer: bool,
    pos: usize,
    step_nid: NodeId,
    final_pos: usize,
    has_trailing: bool,
    prev_pvid: ValueId,
    aliases: &mut FastHashSet<ValueId>,
    drop_count: &mut usize,
    stack: &mut Vec<(RegionId, bool)>,
) -> bool {
    let zir = cx.zir;
    if let Some(nops) = cx.rc.node(nid) {
        let drop_allowed = is_outer && (nid == step_nid || (has_trailing && pos <= final_pos));
        let allow_post = drop_allowed.then_some(RcOp::Drop(prev_pvid));
        if ops_mention_any(&nops.pre, aliases, None)
            || ops_mention_any(&nops.post, aliases, allow_post)
        {
            return false;
        }
        if allow_post.is_some() {
            *drop_count += nops
                .post
                .iter()
                .filter(|&&op| op == RcOp::Drop(prev_pvid))
                .count();
        }
    }
    let ins = zir.node_inputs(nid).unwrap_or(&[]);
    let uses_prev = ins.iter().any(|v| aliases.contains(v));
    !(is_outer && pos > final_pos && uses_prev)
        && zir.nodes.get(nid).is_some_and(|n| {
            let ok = !uses_prev || check_readonly_array_use(zir, n.kind, ins, aliases, true);
            if ok {
                let mut kids = Vec::new();
                push_child_regions(zir, n.kind, &mut kids);
                for k in kids {
                    stack.push((k, false));
                }
            }
            ok
        })
}

fn check_readonly_array_use(
    zir: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    aliases: &mut FastHashSet<ValueId>,
    allow_len_and_theta: bool,
) -> bool {
    match kind {
        NodeKind::Prim(op)
            if op == PrimOp::ArrayGet || (allow_len_and_theta && op == PrimOp::ArrayLen) =>
        {
            ins.first().is_some_and(|v| aliases.contains(v))
                && ins[1..].iter().all(|v| !aliases.contains(v))
        }
        NodeKind::Gamma { branches } => {
            let fwd = ins.get(1..).unwrap_or(&[]);
            for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                propagate_aliases(zir, br, fwd, aliases);
            }
            true
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            propagate_aliases(zir, body, ins, aliases);
            for a in zir.else_arms(arms).unwrap_or(&[]) {
                propagate_aliases(zir, a.handler, ins, aliases);
            }
            if let Some(da) = default_arm {
                propagate_aliases(zir, da, ins, aliases);
            }
            true
        }
        NodeKind::Theta { body } if allow_len_and_theta => {
            propagate_aliases(zir, body, ins, aliases);
            true
        }
        _ => false,
    }
}

fn propagate_aliases(
    zir: &ZirModule,
    rid: RegionId,
    fwd: &[ValueId],
    aliases: &mut FastHashSet<ValueId>,
) {
    if let Some(reg) = zir.regions.get(rid) {
        for (&pvid, &outer) in reg.params.iter().zip(fwd.iter()) {
            if aliases.contains(&outer) {
                aliases.insert(pvid);
            }
        }
    }
}

pub(crate) fn rc_op_mentions(op: RcOp, vid: ValueId) -> bool {
    match op {
        RcOp::Dup(v) | RcOp::Drop(v) => v == vid,
        RcOp::DropResidual { agg, .. } => agg == vid,
        RcOp::TryReuse { from, .. } => from == vid,
        RcOp::Restitute { value: old, .. } | RcOp::DismantleTake { agg: old, .. } => old == vid,
    }
}

fn region_contains(zir: &ZirModule, root: RegionId, target: RegionId) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        if rid == target {
            return true;
        }
        if let Some(reg) = zir.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(n) = zir.nodes.get(nid) {
                    push_child_regions(zir, n.kind, &mut stack);
                }
            }
        }
    }
    false
}

pub(super) fn find_push_chain_elem(
    cx: &PlanCtx<'_>,
    inner_body: RegionId,
    pvid: ValueId,
    nvid: ValueId,
    max_pushes: usize,
) -> Option<ValueId> {
    let zir = cx.zir;
    let mut cur = nvid;
    let (mut chain_vals, mut push_nids) = (FastHashSet::default(), FastHashSet::default());
    for _ in 0..max_pushes {
        let (push_nid, _) = val_node(zir, cur)?;
        let (NodeKind::Prim(PrimOp::ArrayPush), [arr, elem]) = node_kind_ins(zir, push_nid)? else {
            return None;
        };
        if !push_nids.insert(push_nid) {
            return None;
        }
        chain_vals.insert(*arr);
        if *arr == pvid {
            return inner_builder_reads_are_safe(cx, inner_body, &chain_vals, &push_nids)
                .then_some(*elem);
        }
        cur = *arr;
    }
    None
}

pub(super) fn bound_available_at_seed(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    outer_body: RegionId,
    breg: &Region,
    seed_pos: usize,
    src: BoundSource,
) -> bool {
    let BoundSource::Value(vid) = src else {
        return true;
    };
    if opt.repr(vid) != ValRepr::UnboxedI64 {
        return false;
    }
    let Some(v) = zir.values.get(vid) else {
        return false;
    };
    if v.region != outer_body {
        return !region_contains(zir, outer_body, v.region);
    }
    match v.origin {
        ValueOrigin::RegionParam { .. } => true,
        ValueOrigin::NodeOutput { node, .. } => breg
            .nodes
            .iter()
            .position(|&n| n == node)
            .is_some_and(|p| p < seed_pos),
    }
}

pub(super) fn classify_flat_pair(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    out_param: ValueId,
    elem_vid: ValueId,
) -> Option<(u8, ObjTag)> {
    match opt.repr(elem_vid) {
        ValRepr::UnboxedI64 => Some((ARRAY_PREALLOC_FLAT_I64, ObjTag::FlatI64)),
        ValRepr::UnboxedF64 => Some((ARRAY_PREALLOC_FLAT_F64, ObjTag::FlatF64)),
        _ => match zir.edge_fact(out_param).map(|f| &f.ty) {
            Some(ZirType::Array(inner)) if **inner == ZirType::Int => {
                Some((ARRAY_PREALLOC_FLAT_I64, ObjTag::FlatI64))
            }
            Some(ZirType::Array(inner)) if **inner == ZirType::F64 => {
                Some((ARRAY_PREALLOC_FLAT_F64, ObjTag::FlatF64))
            }
            _ => None,
        },
    }
}

#[cfg(test)]
pub(crate) mod test_helpers {
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
        ZirType,
    };

    pub(crate) fn i64_f() -> EdgeFact {
        EdgeFact::typed(ZirType::Int)
    }

    pub(crate) fn mk_p(
        b: &mut ModuleBuilder,
        r: RegionId,
        op: PrimOp,
        a: &[ValueId],
        f: EdgeFact,
    ) -> ValueId {
        b.emit_prim(r, op, a, f, Span::synthetic()).unwrap().1
    }

    pub(crate) fn mk_c(b: &mut ModuleBuilder, r: RegionId, v: i64) -> ValueId {
        let sp = Span::synthetic();
        b.emit_const(r, ConstVal::Int(Int::from(v)), i64_f(), sp)
            .unwrap()
            .1
    }

    pub(crate) fn mk_g(
        b: &mut ModuleBuilder,
        r: RegionId,
        c: ValueId,
        ins: &[ValueId],
        brs: &[RegionId],
        af: &EdgeFact,
    ) -> ValueId {
        let sp = Span::synthetic();
        b.emit_gamma(r, c, ins, brs, std::slice::from_ref(af), sp)
            .unwrap()
            .1[0]
    }

    #[expect(clippy::too_many_arguments, reason = "unit test ZIR builder helper")]
    pub(crate) fn emit_inner_theta(
        b: &mut ModuleBuilder,
        dst: RegionId,
        c0: ValueId,
        n: ValueId,
        seed: ValueId,
        prev_rd: Option<ValueId>,
        pushes: usize,
        cmp_op: PrimOp,
    ) -> ValueId {
        let (sp, bf) = (Span::synthetic(), EdgeFact::typed(ZirType::Bool));
        let af = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
        let (tb, tp) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(i64_f()), ParamSpec::new(af.clone())],
            )
            .unwrap();
        let one = mk_c(b, tb, 1);
        let elem = match prev_rd {
            Some(pv) => {
                let p = mk_p(b, tb, PrimOp::ArrayGet, &[pv, c0], i64_f());
                let cur_rd = mk_p(b, tb, PrimOp::ArrayGet, &[tp[1], c0], i64_f());
                mk_p(b, tb, PrimOp::Add, &[p, cur_rd], i64_f())
            }
            None => tp[0],
        };
        let mut cur = tp[1];
        for _ in 0..pushes {
            cur = mk_p(b, tb, PrimOp::ArrayPush, &[cur, elem], af.clone());
        }
        let nj = mk_p(b, tb, PrimOp::Add, &[tp[0], one], i64_f());
        let cmp_in = if matches!(cmp_op, PrimOp::Gt | PrimOp::Ge) {
            [n, nj]
        } else {
            [nj, n]
        };
        let ic = mk_p(b, tb, cmp_op, &cmp_in, bf);
        b.set_region_results(tb, &[ic, nj, cur]).unwrap();
        b.emit_theta(dst, tb, &[c0, seed], &[i64_f(), af], sp)
            .unwrap()
            .1[1]
    }
}
