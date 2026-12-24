//! Static eligibility analysis for outer-`Theta` Perceus ping-pong buffer reuse.

#![forbid(unsafe_code)]

#[path = "ssa_theta_pingpong_alias.rs"]
pub(crate) mod alias;

use zed_rt::ObjTag;
use zed_zir::{
    ConstVal, ModuleRcPlan, NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ValueOrigin,
    ZirModule,
};

use self::alias::{
    bound_available_at_seed, classify_flat_pair, find_push_chain_elem,
    prev_is_readonly_and_single_dropped, seed_only_used_by_step,
};
use crate::proof_opts::ModuleOptPlan;

const MAX_PINGPONG_SEED_ELEMS: usize = 4;
const MAX_PINGPONG_TRAILING_PUSHES: usize = 4;

pub(super) struct PlanCtx<'a> {
    pub(super) zir: &'a ZirModule,
    pub(super) opt: &'a ModuleOptPlan,
    pub(super) rc: &'a ModuleRcPlan,
}

#[derive(Clone, Copy)]
pub(super) enum BoundSource {
    Const(i64),
    Value(ValueId),
}

pub(super) struct OuterCandidate {
    pub(super) want_tag: ObjTag,
    pub(super) kind: u8,
    pub(super) seed_nid: NodeId,
    pub(super) seed_elems: Vec<ValueId>,
    pub(super) trailing_pushes: usize,
    pub(super) inner_body: RegionId,
    pub(super) inner_slot: usize,
    pub(super) iv0: BoundSource,
    pub(super) bound: BoundSource,
    pub(super) inclusive: bool,
}

struct InnerMatch {
    loc: StepLoc,
    inner_pvid: ValueId,
    inner_nvid: ValueId,
    unroll_nid: Option<NodeId>,
    unroll_body: Option<(RegionId, usize)>,
    seed_vid: ValueId,
    iv0: BoundSource,
    bound: BoundSource,
    inclusive: bool,
}

pub(super) fn val_node(zir: &ZirModule, vid: ValueId) -> Option<(NodeId, usize)> {
    zir.values.get(vid).and_then(|v| match v.origin {
        ValueOrigin::NodeOutput { node, index } => Some((node, index as usize)),
        ValueOrigin::RegionParam { .. } => None,
    })
}

pub(super) fn node_kind_ins(zir: &ZirModule, nid: NodeId) -> Option<(NodeKind, &[ValueId])> {
    zir.nodes
        .get(nid)
        .zip(zir.node_inputs(nid))
        .map(|(n, ins)| (n.kind, ins))
}

fn theta_body_ins(zir: &ZirModule, nid: NodeId) -> Option<(RegionId, &[ValueId])> {
    node_kind_ins(zir, nid).and_then(|(kind, ins)| match kind {
        NodeKind::Theta { body } => Some((body, ins)),
        _ => None,
    })
}

pub(super) fn match_outer_slot(
    cx: &PlanCtx<'_>,
    outer_body: RegionId,
    breg: &Region,
    prev_pvid: ValueId,
    next_vid: ValueId,
) -> Option<OuterCandidate> {
    let zir = cx.zir;
    if next_vid == prev_pvid || breg.results.contains(&prev_pvid) {
        return None;
    }
    let rec_vid = peel_record_get(zir, next_vid);
    let (step_raw, trailing_pos, trailing_pushes) = peel_trailing_pushes(zir, breg, rec_vid);
    let im = match_inner_step(zir, breg, peel_record_get(zir, step_raw))?;
    let final_pos = trailing_pos.unwrap_or(im.loc.step_pos);
    let (seed_nid, _) = val_node(zir, im.seed_vid)?;
    let seed_pos = breg.nodes.iter().position(|&n| n == seed_nid)?;
    let (seed_kind, seed_ins) = node_kind_ins(zir, seed_nid)?;
    let (ob, opt) = (outer_body, cx.opt);
    let ok_seed = seed_pos < im.loc.step_pos
        && seed_kind == NodeKind::Prim(PrimOp::ArrayMake)
        && seed_ins.len() <= MAX_PINGPONG_SEED_ELEMS
        && bound_available_at_seed(zir, opt, ob, breg, seed_pos, im.iv0)
        && bound_available_at_seed(zir, opt, ob, breg, seed_pos, im.bound)
        && seed_only_used_by_step(
            cx,
            ob,
            im.seed_vid,
            im.loc.step_nid,
            im.loc.inner_nid,
            im.unroll_nid,
            im.loc.else_br,
        );
    if !ok_seed {
        return None;
    }
    let elem_vid = find_push_chain_elem(cx, im.loc.inner_body, im.inner_pvid, im.inner_nvid, 1)?;
    if let Some((ub, us)) = im.unroll_body {
        let ur = zir.regions.get(ub)?;
        find_push_chain_elem(cx, ub, *ur.params.get(us)?, *ur.results.get(us + 1)?, 8)?;
    }
    let (kind, want_tag) = classify_flat_pair(zir, opt, im.inner_pvid, elem_vid)?;
    let tr = trailing_pushes > 0;
    if !prev_is_readonly_and_single_dropped(cx, ob, im.loc.step_nid, final_pos, tr, prev_pvid) {
        return None;
    }
    Some(OuterCandidate {
        want_tag,
        kind,
        seed_nid,
        seed_elems: seed_ins.to_vec(),
        trailing_pushes,
        inner_body: im.loc.inner_body,
        inner_slot: im.loc.inner_slot,
        iv0: im.iv0,
        bound: im.bound,
        inclusive: im.inclusive,
    })
}

fn peel_trailing_pushes(
    zir: &ZirModule,
    breg: &Region,
    mut vid: ValueId,
) -> (ValueId, Option<usize>, usize) {
    let (mut final_pos, mut count) = (None, 0usize);
    while count < MAX_PINGPONG_TRAILING_PUSHES {
        let Some((pos, arr)) = val_node(zir, vid).and_then(|(nid, _)| {
            let pos = breg.nodes.iter().position(|&n| n == nid)?;
            match node_kind_ins(zir, nid) {
                Some((NodeKind::Prim(PrimOp::ArrayPush), [arr, _])) => Some((pos, *arr)),
                _ => None,
            }
        }) else {
            break;
        };
        if breg.results.contains(&arr) {
            break;
        }
        final_pos.get_or_insert(pos);
        vid = arr;
        count += 1;
    }
    (vid, final_pos, count)
}

fn peel_record_get(zir: &ZirModule, vid: ValueId) -> ValueId {
    if let Some((get_nid, _)) = val_node(zir, vid)
        && let Some((NodeKind::Prim(PrimOp::RecordGet(field_sym)), [rec_vid])) =
            node_kind_ins(zir, get_nid)
        && let Some((mk_nid, _)) = val_node(zir, *rec_vid)
        && let Some((NodeKind::Prim(PrimOp::RecordMake), mk_ins)) = node_kind_ins(zir, mk_nid)
    {
        for pair in mk_ins.as_chunks::<2>().0 {
            if let Some((kn, _)) = val_node(zir, pair[0])
                && let Some(NodeKind::Const(cid)) = zir.nodes.get(kn).map(|n| n.kind)
                && matches!(zir.const_val(cid), Some(ConstVal::Atom(s)) if *s == field_sym)
            {
                return pair[1];
            }
        }
    }
    vid
}

struct StepLoc {
    step_nid: NodeId,
    step_pos: usize,
    inner_nid: NodeId,
    inner_body: RegionId,
    inner_slot: usize,
    else_br: Option<RegionId>,
}

fn match_theta_body(
    zir: &ZirModule,
    loc: StepLoc,
    theta_ins: &[ValueId],
    unmap: &dyn Fn(ValueId) -> ValueId,
) -> Option<InnerMatch> {
    let (ireg, &seed_in) = zir
        .regions
        .get(loc.inner_body)
        .zip(theta_ins.get(loc.inner_slot))?;
    let (iv_idx, bound_vid, inclusive) = detect_inner_iv(zir, ireg)?;
    let ((&inner_pvid, &inner_nvid), &iv_in) = ireg
        .params
        .get(loc.inner_slot)
        .zip(ireg.results.get(loc.inner_slot + 1))
        .zip(theta_ins.get(iv_idx))?;
    let seed_vid = unmap(seed_in);
    let iv0 = resolve_const_or_outer(zir, unmap(iv_in));
    let bound_raw = match ireg.params.iter().position(|&p| p == bound_vid) {
        Some(pos) => theta_ins.get(pos).copied().unwrap_or(bound_vid),
        None if zir
            .values
            .get(bound_vid)
            .is_some_and(|v| v.region != loc.inner_body) =>
        {
            bound_vid
        }
        None => return None,
    };
    Some(InnerMatch {
        loc,
        inner_pvid,
        inner_nvid,
        unroll_nid: None,
        unroll_body: None,
        seed_vid,
        iv0,
        bound: resolve_const_or_outer(zir, unmap(bound_raw)),
        inclusive,
    })
}

fn match_inner_step(zir: &ZirModule, breg: &Region, next_vid: ValueId) -> Option<InnerMatch> {
    let (step_nid, out_idx) = val_node(zir, next_vid)?;
    let step_pos = breg.nodes.iter().position(|&n| n == step_nid)?;
    let (step_kind, step_ins) = node_kind_ins(zir, step_nid)?;
    match step_kind {
        NodeKind::Theta { body: inner_body } => match_theta_body(
            zir,
            StepLoc {
                step_nid,
                step_pos,
                inner_nid: step_nid,
                inner_body,
                inner_slot: out_idx,
                else_br: None,
            },
            step_ins,
            &|v| v,
        ),
        NodeKind::Gamma { branches } => {
            match_gamma_wrapped_theta(zir, step_nid, step_pos, out_idx, step_ins, branches)
        }
        _ => None,
    }
}

fn unmap_gamma_param(reg: &Region, gamma_fwd: &[ValueId], v: ValueId) -> ValueId {
    reg.params
        .iter()
        .position(|&p| p == v)
        .and_then(|pos| gamma_fwd.get(pos).copied())
        .unwrap_or(v)
}

fn two_branches(zir: &ZirModule, branches: zed_zir::IdSpan) -> Option<[RegionId; 2]> {
    zir.gamma_branches(branches)
        .and_then(|bs| bs.try_into().ok())
}

fn gamma_branch_pair(
    zir: &ZirModule,
    a: RegionId,
    b: RegionId,
    out_idx: usize,
) -> Option<(&Region, &Region, ValueId, ValueId)> {
    zir.regions
        .get(a)
        .zip(zir.regions.get(b))
        .and_then(|(ra, rb)| {
            ra.results
                .get(out_idx)
                .zip(rb.results.get(out_idx))
                .map(|(&va, &vb)| (ra, rb, va, vb))
        })
}

fn match_gamma_wrapped_theta(
    zir: &ZirModule,
    gamma_nid: NodeId,
    gamma_pos: usize,
    out_idx: usize,
    gamma_ins: &[ValueId],
    branches: zed_zir::IdSpan,
) -> Option<InnerMatch> {
    let [b0, b1] = two_branches(zir, branches)?;
    let gfwd = gamma_ins.get(1..).unwrap_or(&[]);
    [(b0, b1), (b1, b0)]
        .into_iter()
        .find_map(|(else_br, then_br)| {
            match_gamma_pair(zir, gamma_nid, gamma_pos, out_idx, gfwd, else_br, then_br)
        })
        .or_else(|| {
            match_unroll_gamma(
                zir,
                gamma_nid,
                gamma_pos,
                out_idx,
                gfwd,
                [b0, b1],
                None,
                &|v| v,
            )
        })
}

fn match_gamma_pair(
    zir: &ZirModule,
    gamma_nid: NodeId,
    gamma_pos: usize,
    out_idx: usize,
    gfwd: &[ValueId],
    else_br: RegionId,
    then_br: RegionId,
) -> Option<InnerMatch> {
    gamma_branch_pair(zir, else_br, then_br, out_idx).and_then(
        |(ereg, treg, else_res, then_res)| {
            let (tnid, tslot) = val_node(zir, then_res)?;
            let im = node_kind_ins(zir, tnid).and_then(|(tkind, tins)| match tkind {
                NodeKind::Theta { body: inner_body } => match_theta_body(
                    zir,
                    StepLoc {
                        step_nid: gamma_nid,
                        step_pos: gamma_pos,
                        inner_nid: tnid,
                        inner_body,
                        inner_slot: tslot,
                        else_br: Some(else_br),
                    },
                    tins,
                    &|v| unmap_gamma_param(treg, gfwd, v),
                ),
                NodeKind::Gamma { branches } => two_branches(zir, branches).and_then(|ubrs| {
                    match_unroll_gamma(
                        zir,
                        gamma_nid,
                        gamma_pos,
                        tslot,
                        tins.get(1..).unwrap_or(&[]),
                        ubrs,
                        Some(else_br),
                        &|v| unmap_gamma_param(treg, gfwd, v),
                    )
                }),
                _ => None,
            })?;
            (unmap_gamma_param(ereg, gfwd, else_res) == im.seed_vid).then_some(im)
        },
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "unroll-dispatch gamma matcher carries step location, branch pair, and outer param unmapper"
)]
fn match_unroll_gamma(
    zir: &ZirModule,
    step_nid: NodeId,
    step_pos: usize,
    out_idx: usize,
    gfwd: &[ValueId],
    brs: [RegionId; 2],
    else_br: Option<RegionId>,
    outer_unmap: &dyn Fn(ValueId) -> ValueId,
) -> Option<InnerMatch> {
    [(brs[0], brs[1]), (brs[1], brs[0])]
        .into_iter()
        .find_map(|(sbr, ubr)| {
            gamma_branch_pair(zir, sbr, ubr, out_idx).and_then(|(sreg, ureg, sres, ures)| {
                let (snid, sslot) = val_node(zir, sres)?;
                let (sbody, sins) = theta_body_ins(zir, snid)?;
                let mut im = match_theta_body(
                    zir,
                    StepLoc {
                        step_nid,
                        step_pos,
                        inner_nid: snid,
                        inner_body: sbody,
                        inner_slot: sslot,
                        else_br,
                    },
                    sins,
                    &|v| outer_unmap(unmap_gamma_param(sreg, gfwd, v)),
                )?;
                unwrap_unrolled_theta(zir, ures).and_then(|(unid, ubody, uslot)| {
                    node_kind_ins(zir, unid)
                        .and_then(|(_, uins)| uins.get(uslot).copied())
                        .and_then(|uv| {
                            let useed = outer_unmap(unmap_gamma_param(ureg, gfwd, uv));
                            (useed == im.seed_vid).then(|| {
                                im.unroll_nid = Some(unid);
                                im.unroll_body = Some((ubody, uslot));
                                im
                            })
                        })
                })
            })
        })
}

fn unwrap_unrolled_theta(zir: &ZirModule, res_vid: ValueId) -> Option<(NodeId, RegionId, usize)> {
    val_node(zir, res_vid).and_then(|(nid, slot)| {
        node_kind_ins(zir, nid).and_then(|(kind, ins)| match kind {
            NodeKind::Theta { body } => Some((nid, body, slot)),
            NodeKind::Gamma { branches } => two_branches(zir, branches).and_then(|[b0, b1]| {
                let gfwd = ins.get(1..).unwrap_or(&[]);
                [(b0, b1), (b1, b0)].into_iter().find_map(|(eb, tb)| {
                    gamma_branch_pair(zir, eb, tb, slot).and_then(|(er, tr, er_res, tr_res)| {
                        let u_vid = unmap_gamma_param(er, gfwd, er_res);
                        val_node(zir, u_vid).zip(val_node(zir, tr_res)).and_then(
                            |((unid, uslot), (tnid, tslot))| {
                                theta_body_ins(zir, unid)
                                    .zip(theta_body_ins(zir, tnid))
                                    .and_then(|((ubody, _), (_, tins))| {
                                        tins.get(tslot)
                                            .is_some_and(|&v| {
                                                unmap_gamma_param(tr, gfwd, v) == u_vid
                                            })
                                            .then_some((unid, ubody, uslot))
                                    })
                            },
                        )
                    })
                })
            }),
            _ => None,
        })
    })
}

fn resolve_const_or_outer(zir: &ZirModule, vid: ValueId) -> BoundSource {
    if let Some((node, _)) = val_node(zir, vid)
        && let Some(NodeKind::Const(cid)) = zir.nodes.get(node).map(|n| n.kind)
        && let Some(ConstVal::Int(n)) = zir.const_val(cid)
        && let Some(k) = n.to_i64()
    {
        return BoundSource::Const(k);
    }
    BoundSource::Value(vid)
}

fn detect_inner_iv(zir: &ZirModule, ireg: &Region) -> Option<(usize, ValueId, bool)> {
    let (next_vids, kind, [lhs, rhs]) = ireg.results.split_first().and_then(|(&cv, nv)| {
        val_node(zir, cv)
            .and_then(|(cn, _)| node_kind_ins(zir, cn))
            .and_then(|(k, ins)| match ins {
                [l, r] => Some((nv, k, [l, r])),
                _ => None,
            })
    })?;
    let (iv_side, bnd_side, inclusive) = match kind {
        NodeKind::Prim(PrimOp::Lt) => (*lhs, *rhs, false),
        NodeKind::Prim(PrimOp::Le) => (*lhs, *rhs, true),
        NodeKind::Prim(PrimOp::Gt) => (*rhs, *lhs, false),
        NodeKind::Prim(PrimOp::Ge) => (*rhs, *lhs, true),
        _ => return None,
    };
    for (idx, (&pvid, &nvid)) in ireg.params.iter().zip(next_vids.iter()).enumerate() {
        if (iv_side == nvid || iv_side == pvid) && is_add_one(zir, pvid, nvid) {
            return Some((idx, bnd_side, inclusive));
        }
    }
    None
}

fn is_add_one(zir: &ZirModule, p: ValueId, next: ValueId) -> bool {
    let Some((NodeKind::Prim(PrimOp::Add), [a, b])) =
        val_node(zir, next).and_then(|(n, _)| node_kind_ins(zir, n))
    else {
        return false;
    };
    let other = if *a == p {
        *b
    } else if *b == p {
        *a
    } else {
        return false;
    };
    val_node(zir, other)
        .and_then(|(cn, _)| zir.nodes.get(cn))
        .and_then(|n| match n.kind {
            NodeKind::Const(cid) => zir.const_val(cid),
            _ => None,
        })
        .is_some_and(|v| matches!(v, ConstVal::Int(k) if k.to_i64() == Some(1)))
}
