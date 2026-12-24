//! Array-read and mutable-SoA region scanners for 2D SoA `Theta` versioning
//! (`ssa_fast_loop_2d_soa_plan` scanner submodule, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_module::Module;
use zed_hash::FastHashMap;
use zed_zir::{ApplyTarget, NodeId, NodeKind, PrimOp, ValueId};

use super::super::{
    FastArrMap, MAX_SOA_LOOP_NODES, check_certified_mut_get, check_certified_mut_set,
    is_inline_scalar_intrinsic, match_iv_plus_const, record_param_aliases, resolve_alias,
};
use crate::abi_map::ValRepr;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_frame::push_child_regions;

pub(super) fn scan_outer_slice<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nodes: &[NodeId],
    outer_iv_pvid: ValueId,
    outer_map: &mut FastArrMap,
) -> Option<()> {
    scan_soa_nodes(fl, nodes, outer_iv_pvid, outer_map, None, true)
}

pub(super) fn scan_inner_2d_reads<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    inner_nodes: &[NodeId],
    inner_iv_pvid: ValueId,
    outer_iv_pvid: ValueId,
    inner_map: &mut FastArrMap,
    outer_map: &mut FastArrMap,
) -> Option<()> {
    scan_soa_nodes(
        fl,
        inner_nodes,
        inner_iv_pvid,
        inner_map,
        Some((outer_iv_pvid, outer_map)),
        false,
    )
}

fn scan_soa_nodes<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    init_nodes: &[NodeId],
    primary_iv: ValueId,
    primary_map: &mut FastArrMap,
    mut alt_outer: Option<(ValueId, &mut FastArrMap)>,
    allow_mut_set: bool,
) -> Option<()> {
    let zir = fl.mctx.zir;
    let mut aliases = FastHashMap::default();
    let mut stack = Vec::new();
    let mut pending = init_nodes.to_vec();
    let mut count = 0usize;
    loop {
        for (nid, kind) in pending
            .drain(..)
            .filter_map(|nid| zir.nodes.get(nid).map(|n| (nid, n.kind)))
        {
            count += 1;
            if count > MAX_SOA_LOOP_NODES {
                return None;
            }
            match kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } if is_inline_scalar_intrinsic(fl, nid, callee) => {}
                NodeKind::Prim(PrimOp::ArraySet)
                    if allow_mut_set && check_certified_mut_set(fl, nid) => {}
                NodeKind::Theta { .. }
                | NodeKind::Apply { .. }
                | NodeKind::PortCall { .. }
                | NodeKind::ParBool { .. }
                | NodeKind::Prim(PrimOp::ArrayPush | PrimOp::ArrayPop | PrimOp::ArraySet) => {
                    return None;
                }
                NodeKind::Prim(PrimOp::ArrayGet) => {
                    let alt = alt_outer.as_mut().map(|(iv, m)| (*iv, &mut **m));
                    record_2d_soa_get(fl, nid, primary_iv, alt, &aliases, primary_map)?;
                }
                NodeKind::Gamma { branches } => {
                    let fwd = zir.node_inputs(nid).unwrap_or(&[]).get(1..).unwrap_or(&[]);
                    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                        record_param_aliases(zir, br, fwd, &mut aliases);
                    }
                    push_child_regions(zir, kind, &mut stack);
                }
                NodeKind::ElseHandle {
                    body: eb,
                    arms,
                    default_arm,
                } => {
                    let ins = zir.node_inputs(nid).unwrap_or(&[]);
                    record_param_aliases(zir, eb, ins, &mut aliases);
                    for r in default_arm
                        .into_iter()
                        .chain(zir.else_arms(arms).unwrap_or(&[]).iter().map(|a| a.handler))
                    {
                        record_param_aliases(zir, r, ins, &mut aliases);
                    }
                    push_child_regions(zir, kind, &mut stack);
                }
                _ => {}
            }
        }
        let Some(rid) = stack.pop() else {
            break;
        };
        pending.extend(
            zir.regions
                .get(rid)
                .into_iter()
                .flat_map(|r| r.nodes.iter().copied()),
        );
    }
    Some(())
}

fn record_2d_soa_get<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    primary_iv: ValueId,
    alt_outer: Option<(ValueId, &mut FastArrMap)>,
    aliases: &FastHashMap<ValueId, ValueId>,
    primary_map: &mut FastArrMap,
) -> Option<()> {
    let zir = fl.mctx.zir;
    let (Some(&[arr_v, idx_v]), Some(&[out_v])) = (zir.node_inputs(nid), zir.node_outputs(nid))
    else {
        return None;
    };
    let out_repr = fl.mctx.opt.repr(out_v);
    if alt_outer.is_none()
        && let Some(mut_ok) = check_certified_mut_get(fl, nid, arr_v, idx_v, out_repr)
    {
        return mut_ok.then_some(());
    }
    let licm = &fl.mctx.ext.active_frame_slots.flat_licm;
    let arr_root = resolve_alias(arr_v, aliases);
    let alt = licm.lookup(arr_root, out_repr);
    let h = (fl.mctx.opt.repr(idx_v) == ValRepr::UnboxedI64)
        .then(|| licm.lookup(arr_v, out_repr).or(alt))
        .flatten()?;
    let (target, off) = if let Some(off) = match_iv_plus_const(zir, idx_v, primary_iv, aliases) {
        (primary_map, off)
    } else {
        let (o_iv, o_map) = alt_outer?;
        (o_map, match_iv_plus_const(zir, idx_v, o_iv, aliases)?)
    };
    target
        .entry(h.ptr)
        .and_modify(|e| e.2 = e.2.max(off))
        .or_insert((h.ptr, h.eff_len, off, h.want_tag));
    Some(())
}
