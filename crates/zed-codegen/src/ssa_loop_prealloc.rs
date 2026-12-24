//! Wave O10 loop optimizations:
//! 1. Static trip-count loop-builder capacity preallocation (`FlatI64`, `FlatF64`,
//!    and boxed `ObjTag::Array`), plus `Theta` preheader `FlatMap` LICM.
//! 2. `0 <= iv < seq.len` bounds-check elision propagation into `Theta` bodies.

#![forbid(unsafe_code)]

use crate::ssa_flat_push::{extract_push_kind_from_next, release_replaced_empty_array};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_ds::{DenseMap, Id};
use zed_hash::FastHashMap;
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::abi_map::SsaVal;
use crate::proof_opts::{NodeOptInfo, OptStats};
use crate::ssa_lower::FuncLowerCtx;

#[derive(Clone, Copy)]
pub(crate) struct InductionInfo {
    pub(crate) iv_idx: usize,
    pub(crate) bound_vid: ValueId,
    pub(crate) inclusive: bool,
    pub(crate) checks_next: bool,
}

type GammaParentMap = FastHashMap<RegionId, (NodeId, usize)>;

fn build_gamma_parent_map(zir: &ZirModule) -> GammaParentMap {
    let mut map = GammaParentMap::default();
    for (gnid, gnode) in zir.nodes.iter_enumerated() {
        if let NodeKind::Gamma { branches } = gnode.kind {
            let bs = zir.gamma_branches(branches).unwrap_or(&[]);
            for (bidx, &br) in bs.iter().enumerate() {
                map.entry(br).or_insert((gnid, bidx));
            }
        }
    }
    map
}

fn unwrap_gamma_param_with(
    zir: &ZirModule,
    gmap: Option<&GammaParentMap>,
    mut vid: ValueId,
) -> ValueId {
    for _ in 0..4 {
        let Some(ValueOrigin::RegionParam { region, index }) =
            zir.values.get(vid).map(|v| v.origin)
        else {
            break;
        };
        let gnid = match gmap {
            Some(m) => m.get(&region).map(|&(n, _)| n),
            None => zir
                .nodes
                .iter_enumerated()
                .find_map(|(n, node)| match node.kind {
                    NodeKind::Gamma { branches }
                        if zir
                            .gamma_branches(branches)
                            .is_some_and(|b| b.contains(&region)) =>
                    {
                        Some(n)
                    }
                    _ => None,
                }),
        };
        let Some(outer) = gnid
            .and_then(|n| zir.node_inputs(n))
            .and_then(|ins| ins.get(1 + index as usize))
        else {
            break;
        };
        vid = *outer;
    }
    vid
}

pub(crate) fn origin_node(zir: &ZirModule, vid: ValueId) -> Option<NodeId> {
    match zir
        .values
        .get(unwrap_gamma_param_with(zir, None, vid))?
        .origin
    {
        ValueOrigin::NodeOutput { node, .. } => Some(node),
        _ => None,
    }
}

fn const_i64_of(zir: &ZirModule, vid: ValueId) -> Option<i64> {
    let NodeKind::Const(cid) = zir.nodes.get(origin_node(zir, vid)?)?.kind else {
        return None;
    };
    match zir.const_val(cid) {
        Some(ConstVal::Int(n)) => n.to_i64(),
        _ => None,
    }
}

fn is_inc_by_one(zir: &ZirModule, iv_param: ValueId, next_vid: ValueId) -> bool {
    origin_node(zir, next_vid).is_some_and(|nid| {
        matches!(
            zir.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::Add))
        ) && matches!(
            zir.node_inputs(nid),
            Some([a, b])
                if (*a == iv_param && const_i64_of(zir, *b) == Some(1))
                    || (*b == iv_param && const_i64_of(zir, *a) == Some(1))
        )
    })
}

fn is_empty_array_origin(zir: &ZirModule, vid: ValueId) -> bool {
    origin_node(zir, vid).is_some_and(|nid| {
        matches!(
            zir.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::ArrayMake))
        ) && zir.node_inputs(nid).unwrap_or(&[]).is_empty()
    })
}

pub(crate) fn detect_theta_induction<'a>(
    zir: &'a ZirModule,
    body: RegionId,
    body_params: &[ValueId],
) -> Option<(InductionInfo, &'a [ValueId])> {
    let reg = zir.regions.get(body)?;
    let (&cond_vid, next_vids) = reg.results.split_first()?;
    let cond_nid = origin_node(zir, cond_vid)?;
    let (inclusive, swapped) = match zir.nodes.get(cond_nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::Lt)) => (false, false),
        Some(NodeKind::Prim(PrimOp::Le)) => (true, false),
        Some(NodeKind::Prim(PrimOp::Gt)) => (false, true),
        Some(NodeKind::Prim(PrimOp::Ge)) => (true, true),
        _ => return None,
    };
    let &[raw_lhs, raw_rhs] = zir
        .node_inputs(cond_nid)
        .and_then(|s| s.first_chunk::<2>())?;
    let (iv_cmp, bound_vid) = if swapped {
        (raw_rhs, raw_lhs)
    } else {
        (raw_lhs, raw_rhs)
    };
    for (idx, (&pvid, &nvid)) in body_params.iter().zip(next_vids.iter()).enumerate() {
        if (iv_cmp == pvid || iv_cmp == nvid) && is_inc_by_one(zir, pvid, nvid) {
            return Some((
                InductionInfo {
                    iv_idx: idx,
                    bound_vid,
                    inclusive,
                    checks_next: iv_cmp == nvid,
                },
                next_vids,
            ));
        }
    }
    None
}

fn ssa_int_payload_opt<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
    val: SsaVal,
    allow_tainted: bool,
) -> Option<(Value, Option<Value>)> {
    match val {
        SsaVal::I64(v) => Some((v, None)),
        SsaVal::Word(vt, vp)
            if matches!(
                fl.mctx.zir.edge_fact(vid).map(|f| &f.ty),
                Some(ZirType::Int)
            ) =>
        {
            if !fl
                .mctx
                .opt
                .atom_tainted
                .get(vid.index())
                .copied()
                .unwrap_or(true)
            {
                Some((vp, None))
            } else {
                allow_tainted.then(|| {
                    (
                        vp,
                        Some(fl.builder.ins().icmp_imm_s(
                            IntCC::Equal,
                            vt,
                            zed_rt::tag::INT as i64,
                        )),
                    )
                })
            }
        }
        _ => None,
    }
}

fn resolve_invariant_i64_opt<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    vid: ValueId,
    allow_tainted: bool,
) -> Option<(Value, Option<Value>)> {
    let zir = fl.mctx.zir;
    if let Some(k) = const_i64_of(zir, vid) {
        return Some((fl.builder.ins().iconst(types::I64, k), None));
    }
    let val = if let Some(pos) = body_params.iter().position(|&p| p == vid) {
        (zir.regions
            .get(body)
            .and_then(|r| r.results.get(1 + pos))
            .copied()
            == Some(vid))
        .then(|| init_vals.get(pos).copied())
        .flatten()?
    } else if origin_node(zir, vid)
        .is_some_and(|n| zir.nodes.get(n).is_some_and(|d| d.region == body))
    {
        return None;
    } else {
        fl.val(vid)
    };
    ssa_int_payload_opt(fl, vid, val, allow_tainted)
}

pub(crate) fn resolve_invariant_i64<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    vid: ValueId,
) -> Option<Value> {
    resolve_invariant_i64_opt(fl, body, body_params, init_vals, vid, false).map(|(v, _)| v)
}

fn collect_prealloc_targets(
    zir: &ZirModule,
    opt: &crate::proof_opts::ModuleOptPlan,
    inputs: &[ValueId],
    body_params: &[ValueId],
    next_vids: &[ValueId],
) -> Vec<(usize, u8)> {
    inputs
        .iter()
        .zip(body_params.iter().zip(next_vids.iter()))
        .enumerate()
        .filter_map(|(idx, (&inp, (&pvid, &nvid)))| {
            is_empty_array_origin(zir, inp)
                .then(|| extract_push_kind_from_next(zir, opt, pvid, nvid).map(|k| (idx, k)))
                .flatten()
        })
        .collect()
}

/// Rewrites loop-entry empty array initializers in `init_vals` to preallocated
/// `FlatI64`/`FlatF64`/`Array` buffers for static trip-count `Theta` loops.
pub(crate) fn prealloc_theta_builders<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    body_params: &[ValueId],
    init_vals: &mut [SsaVal],
) {
    if !fl.mctx.opt.enabled {
        return;
    }
    crate::ssa_flat_map::hoist_theta_flat_maps(fl, body, inputs, body_params, init_vals);
    let Some((ind, next_vids)) = detect_theta_induction(fl.mctx.zir, body, body_params) else {
        return;
    };
    let Some((iv0, iv_ok)) = init_vals
        .get(ind.iv_idx)
        .copied()
        .and_then(|v| ssa_int_payload_opt(fl, body_params[ind.iv_idx], v, true))
    else {
        return;
    };
    let Some((bound_v, bound_ok)) =
        resolve_invariant_i64_opt(fl, body, body_params, init_vals, ind.bound_vid, true)
    else {
        return;
    };
    let targets =
        collect_prealloc_targets(fl.mctx.zir, fl.mctx.opt, inputs, body_params, next_vids);
    if targets.is_empty() {
        return;
    }
    let (zero, diff) = (
        fl.builder.ins().iconst(types::I64, 0),
        fl.builder.ins().isub(bound_v, iv0),
    );
    let extra = i64::from(ind.inclusive) + i64::from(!ind.checks_next);
    let raw = if extra != 0 {
        fl.builder.ins().iadd_imm_s(diff, extra)
    } else {
        diff
    };
    let cc = if ind.inclusive {
        IntCC::SignedLessThanOrEqual
    } else {
        IntCC::SignedLessThan
    };
    let in_r = fl.builder.ins().icmp(cc, iv0, bound_v);
    let cpos = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::SignedGreaterThan, raw, 0);
    let ok = iv_ok
        .into_iter()
        .chain(bound_ok)
        .fold(fl.builder.ins().band(in_r, cpos), |a, g| {
            fl.builder.ins().band(a, g)
        });
    let cap_v = fl.builder.ins().select(ok, raw, zero);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.array_with_capacity, fl.builder.func);
    for (slot_idx, kind) in targets {
        let kv = fl.builder.ins().iconst(types::I64, i64::from(kind));
        let call = fl
            .builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms_ptr, kv, cap_v]);
        let r = fl.builder.inst_results(call);
        let out = SsaVal::Word(r[0], r[1]);
        release_replaced_empty_array(fl, init_vals[slot_idx]);
        init_vals[slot_idx] = out;
    }
}

fn len_owner_seq(zir: &ZirModule, len_vid: ValueId) -> Option<ValueId> {
    let nid = origin_node(zir, len_vid)?;
    matches!(
        zir.nodes.get(nid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::ArrayLen | PrimOp::BytesLen))
    )
    .then(|| zir.node_inputs(nid).and_then(|s| s.first().copied()))
    .flatten()
}

fn theta_guarded_by_entry_lt(
    zir: &ZirModule,
    gmap: &GammaParentMap,
    parent_rid: RegionId,
    (init_iv, outer_bound, seq_root): (ValueId, ValueId, ValueId),
) -> bool {
    let Some(&(gnid, 1)) = gmap.get(&parent_rid) else {
        return false;
    };
    let Some(snid) = zir
        .node_inputs(gnid)
        .and_then(|s| origin_node(zir, *s.first()?))
    else {
        return false;
    };
    let is_lt = matches!(
        zir.nodes.get(snid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::Lt))
    );
    let Some(&[s0, s1]) = is_lt
        .then(|| zir.node_inputs(snid)?.first_chunk::<2>())
        .flatten()
    else {
        return false;
    };
    let u = |v| unwrap_gamma_param_with(zir, Some(gmap), v);
    let rhs_ok = u(s1) == u(outer_bound) || len_owner_seq(zir, s1).map(u) == Some(seq_root);
    let lhs_ok = u(s0) == u(init_iv)
        || (const_i64_of(zir, s0) == Some(0) && const_i64_of(zir, init_iv) == Some(0));
    rhs_ok && lhs_ok
}

fn find_guarded_theta_seq(
    zir: &ZirModule,
    gmap: &GammaParentMap,
    (parent_rid, body, inputs): (RegionId, RegionId, &[ValueId]),
    known_bounds: &DenseMap<ValueId, Option<(i128, i128)>>,
) -> Option<(ValueId, Option<ValueId>, ValueId)> {
    let reg = zir.regions.get(body)?;
    let (ind, _) = detect_theta_induction(zir, body, &reg.params)?;
    if ind.inclusive || !ind.checks_next {
        return None;
    }
    let (iv_param, init_iv) = (reg.params[ind.iv_idx], *inputs.get(ind.iv_idx)?);
    let ok_lo = known_bounds
        .get(init_iv)
        .and_then(|b| *b)
        .is_some_and(|(lo, _)| lo >= 0);
    if !ok_lo && !const_i64_of(zir, init_iv).is_some_and(|k| k >= 0) {
        return None;
    }
    let outer_bound = match reg.params.iter().position(|&p| p == ind.bound_vid) {
        Some(bp) if reg.results.get(1 + bp).copied() == Some(ind.bound_vid) => *inputs.get(bp)?,
        Some(_) => return None,
        None => ind.bound_vid,
    };
    let raw_seq = len_owner_seq(zir, outer_bound)?;
    let (seq_outer, seq_inner) = match reg.params.iter().position(|&p| p == raw_seq) {
        Some(spos) if reg.results.get(1 + spos).copied() == Some(raw_seq) => {
            (*inputs.get(spos)?, Some(raw_seq))
        }
        Some(_) => return None,
        None => (
            raw_seq,
            inputs.iter().position(|&v| v == raw_seq).and_then(|pos| {
                (reg.results.get(1 + pos).copied() == reg.params.get(pos).copied())
                    .then(|| reg.params[pos])
            }),
        ),
    };
    let seq_root = unwrap_gamma_param_with(zir, Some(gmap), seq_outer);
    theta_guarded_by_entry_lt(zir, gmap, parent_rid, (init_iv, outer_bound, seq_root))
        .then_some((seq_root, seq_inner, iv_param))
}

/// Propagates `0 <= iv < seq.len` bounds-check elision into `Theta` bodies.
pub(crate) fn propagate_theta_loop_bounds(
    zir: &ZirModule,
    known_bounds: &DenseMap<ValueId, Option<(i128, i128)>>,
    node_opts: &mut DenseMap<NodeId, NodeOptInfo>,
    stats: &mut OptStats,
) {
    let gmap = build_gamma_parent_map(zir);
    for (tnid, tnode) in zir.nodes.iter_enumerated() {
        if let NodeKind::Theta { body } = tnode.kind {
            let ins = zir.node_inputs(tnid).unwrap_or(&[]);
            if let Some(seq) =
                find_guarded_theta_seq(zir, &gmap, (tnode.region, body, ins), known_bounds)
            {
                mark_region_seq_gets(zir, &gmap, body, seq, node_opts, stats);
            }
        }
    }
}

fn mark_region_seq_gets(
    zir: &ZirModule,
    gmap: &GammaParentMap,
    rid: RegionId,
    (seq_outer, seq_inner, iv_param): (ValueId, Option<ValueId>, ValueId),
    node_opts: &mut DenseMap<NodeId, NodeOptInfo>,
    stats: &mut OptStats,
) {
    for &nid in zir.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
        match zir.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::ArrayGet | PrimOp::ArraySet | PrimOp::BytesGet)) => {
                if let Some(&[seq_v, idx_v]) =
                    zir.node_inputs(nid).and_then(|s| s.first_chunk::<2>())
                    && idx_v == iv_param
                    && (unwrap_gamma_param_with(zir, Some(gmap), seq_v) == seq_outer
                        || seq_inner == Some(seq_v))
                {
                    let mut info = node_opts.get(nid).copied().unwrap_or_default();
                    if !info.elide_bounds {
                        info.elide_bounds = true;
                        node_opts.insert(nid, info);
                        stats.elided_bounds_checks += 1;
                    }
                }
            }
            Some(NodeKind::ElseHandle { body, .. }) => {
                let eh_ins = zir.node_inputs(nid).unwrap_or(&[]);
                if let Some(ereg) = zir.regions.get(body) {
                    let find_p = |pred: &dyn Fn(ValueId) -> bool| {
                        eh_ins
                            .iter()
                            .position(|&v| pred(v))
                            .and_then(|p| ereg.params.get(p).copied())
                    };
                    let mapped_iv = find_p(&|v| v == iv_param).unwrap_or(iv_param);
                    let mapped_seq = find_p(&|v| {
                        unwrap_gamma_param_with(zir, Some(gmap), v) == seq_outer
                            || seq_inner == Some(v)
                    });
                    mark_region_seq_gets(
                        zir,
                        gmap,
                        body,
                        (seq_outer, mapped_seq.or(seq_inner), mapped_iv),
                        node_opts,
                        stats,
                    );
                }
            }
            _ => {}
        }
    }
}
