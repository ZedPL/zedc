//! Loop-nest analysis and bounds certification for 2D SoA `Theta` versioning
//! (`ssa_fast_loop_2d_soa` planning submodule, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

#[path = "ssa_fast_loop_2d_soa_scan.rs"]
mod soa_scan;

use cranelift_codegen::ir::InstBuilder as _;
use cranelift_module::Module;
use zed_zir::{NodeId, NodeKind, RegionId, ValueId, ZirModule};

use super::{
    Fast2dSoaPlan, FastArrMap, MAX_SOA_LOOP_NODES, collect_certified_mut_slots, const_i64_pub,
    detect_simple_induction, resolve_hoisted_len_bound,
};
use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_lower::FuncLowerCtx;
use soa_scan::{scan_inner_2d_reads, scan_outer_slice};

pub(super) fn analyze_2d_soa_theta<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    outer_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
) -> Option<Fast2dSoaPlan> {
    let zir = fl.mctx.zir;
    let outer_reg = check_outer_soa_region(fl, outer_body)?;
    let (outer_iv_idx, outer_bound_vid, outer_inclusive, outer_next) =
        detect_simple_induction(zir, outer_body, outer_params)?;
    let SsaVal::I64(outer_iv0) = init_vals.get(outer_iv_idx).copied()? else {
        return None;
    };
    let (outer_mut_arrays, outer_carried_slots) =
        collect_outer_soa_slots(fl, outer_params, &outer_next, param_reprs, out_reprs)?;

    let outer_iv_pvid = outer_params[outer_iv_idx];
    let (inner_pos, inner_nid, inner_body, inner_inputs) =
        locate_inner_soa_theta(zir, &outer_reg.nodes)?;
    let (inner_iv_pvid, inner_iv0_vid, inner_bound_vid, inner_inclusive, inner_nodes) =
        validate_inner_soa_theta(fl, inner_body, &inner_inputs)?;
    let (ob, op, ivs) = (outer_body, outer_params, init_vals);
    let inner_iv0 =
        const_i64_pub(zir, inner_iv0_vid).filter(|c| (0..=(i64::MAX - 32)).contains(c))?;
    let (outer_reads, inner_reads) = scan_2d_soa_reads(
        fl,
        &outer_reg.nodes,
        inner_pos,
        inner_nodes,
        (outer_iv_pvid, inner_iv_pvid),
        outer_mut_arrays.is_empty(),
    )?;
    let (outer_bound_v, outer_bound_guard) =
        resolve_2d_soa_bound(fl, ob, op, &outer_next, ivs, outer_bound_vid)?;
    let (inner_bound_v, inner_bound_guard) =
        resolve_2d_soa_bound(fl, ob, op, &outer_next, ivs, inner_bound_vid)?;

    Some(Fast2dSoaPlan {
        outer_iv_idx,
        outer_iv0,
        outer_bound_v,
        outer_bound_guard,
        outer_inclusive,
        outer_mut_arrays,
        outer_carried_slots,
        outer_reads,
        inner_nid,
        inner_iv0,
        inner_bound_v,
        inner_bound_guard,
        inner_inclusive,
        inner_reads,
    })
}

fn inner_carried_all_unboxed_scalars<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    params: &[ValueId],
    next_vids: &[ValueId],
) -> bool {
    params.iter().zip(next_vids).all(|(&p, &n)| {
        let r = fl.mctx.opt.repr(p);
        r == ValRepr::UnboxedUnit
            || n == p
            || matches!(
                r,
                ValRepr::UnboxedI64 | ValRepr::UnboxedF64 | ValRepr::UnboxedBool
            )
    })
}

type LocatedInner = (usize, NodeId, RegionId, Vec<ValueId>);

fn locate_inner_soa_theta(zir: &ZirModule, nodes: &[NodeId]) -> Option<LocatedInner> {
    let mut found: Option<LocatedInner> = None;
    for (idx, &nid) in nodes.iter().enumerate() {
        if let Some(NodeKind::Theta { body: tb }) = zir.nodes.get(nid).map(|n| n.kind) {
            if found.is_some() {
                return None;
            }
            let ins = zir.node_inputs(nid).unwrap_or(&[]).to_vec();
            found = Some((idx, nid, tb, ins));
        }
    }
    found
}

fn resolve_2d_soa_bound<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    outer_params: &[ValueId],
    outer_next: &[ValueId],
    init_vals: &[SsaVal],
    bound_vid: ValueId,
) -> Option<(
    cranelift_codegen::ir::Value,
    Option<cranelift_codegen::ir::Value>,
)> {
    if let Some(v) = resolve_hoisted_len_bound(
        fl,
        outer_body,
        outer_params,
        outer_next,
        init_vals,
        bound_vid,
    ) {
        return Some(v);
    }
    let k = const_i64_pub(fl.mctx.zir, bound_vid)?;
    Some((
        fl.builder
            .ins()
            .iconst(cranelift_codegen::ir::types::I64, k),
        None,
    ))
}

fn check_outer_soa_region<'a, M: Module>(
    fl: &FuncLowerCtx<'a, '_, M>,
    outer_body: RegionId,
) -> Option<&'a zed_zir::Region> {
    if !fl.mctx.opt.enabled
        || fl.mctx.ext.active_fuel.is_some()
        || fl.mctx.ct_rc_scopes.is_cryptosafe_switch(outer_body)
    {
        return None;
    }
    let outer_reg = fl.mctx.zir.regions.get(outer_body)?;
    (outer_reg.nodes.len() <= MAX_SOA_LOOP_NODES
        && outer_reg
            .results
            .first()
            .is_some_and(|&c| fl.mctx.opt.repr(c) == ValRepr::UnboxedBool))
    .then_some(outer_reg)
}

fn collect_outer_soa_slots<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    outer_params: &[ValueId],
    outer_next: &[ValueId],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
) -> Option<(Vec<super::FastMutArr>, Vec<usize>)> {
    let (outer_mut_arrays, mut_slots) = collect_certified_mut_slots(fl, outer_params, outer_next);
    let is_unboxed = |r: ValRepr| {
        matches!(
            r,
            ValRepr::UnboxedI64 | ValRepr::UnboxedF64 | ValRepr::UnboxedBool
        )
    };
    let mut outer_carried_slots = Vec::new();
    for k in 0..outer_params.len() {
        if param_reprs[k] == ValRepr::UnboxedUnit
            || outer_next[k] == outer_params[k]
            || mut_slots.contains(&k)
        {
            continue;
        }
        if !is_unboxed(param_reprs[k]) || !is_unboxed(out_reprs[k]) {
            return None;
        }
        outer_carried_slots.push(k);
    }
    Some((outer_mut_arrays, outer_carried_slots))
}

fn validate_inner_soa_theta<'a, M: Module>(
    fl: &FuncLowerCtx<'a, '_, M>,
    inner_body: RegionId,
    inner_inputs: &[ValueId],
) -> Option<(ValueId, ValueId, ValueId, bool, &'a [NodeId])> {
    let zir = fl.mctx.zir;
    let inner_reg = zir.regions.get(inner_body)?;
    let (iv_idx, bound_vid, inclusive, next) =
        detect_simple_induction(zir, inner_body, &inner_reg.params)?;
    let bad_inner_bound = zir
        .values
        .get(bound_vid)
        .is_some_and(|v| v.region == inner_body)
        && const_i64_pub(zir, bound_vid).is_none();
    if fl.mctx.ct_rc_scopes.is_cryptosafe_switch(inner_body)
        || inner_reg
            .results
            .first()
            .is_none_or(|&c| fl.mctx.opt.repr(c) != ValRepr::UnboxedBool)
        || !inner_carried_all_unboxed_scalars(fl, &inner_reg.params, &next)
        || bad_inner_bound
    {
        return None;
    }
    Some((
        inner_reg.params[iv_idx],
        *inner_inputs.get(iv_idx)?,
        bound_vid,
        inclusive,
        &inner_reg.nodes,
    ))
}

fn scan_2d_soa_reads<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_nodes: &[NodeId],
    inner_pos: usize,
    inner_nodes: &[NodeId],
    (outer_iv_pvid, inner_iv_pvid): (ValueId, ValueId),
    no_muts: bool,
) -> Option<(
    Vec<super::super::soa::FastReadArr>,
    Vec<super::super::soa::FastReadArr>,
)> {
    let (mut outer_map, mut inner_map) = (FastArrMap::default(), FastArrMap::default());
    scan_outer_slice(fl, &outer_nodes[..inner_pos], outer_iv_pvid, &mut outer_map)?;
    scan_outer_slice(
        fl,
        &outer_nodes[(inner_pos + 1)..],
        outer_iv_pvid,
        &mut outer_map,
    )?;
    scan_inner_2d_reads(
        fl,
        inner_nodes,
        inner_iv_pvid,
        outer_iv_pvid,
        &mut inner_map,
        &mut outer_map,
    )?;
    if outer_map.is_empty() && inner_map.is_empty() && no_muts {
        return None;
    }
    Some((
        outer_map.into_values().collect(),
        inner_map.into_values().collect(),
    ))
}
