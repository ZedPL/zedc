//! Preheader-unswitched zero-call fast-path `Theta` loop versioning (`0` `unsafe`).
//!
//! For pure, simple-induction `Theta` loops (`j = iv0; j' = j + 1; while j < bound`
//! or `j <= bound`) with pre-verified `FastPushGuard`s, loop-invariant
//! `HoistedFlatArray` reads at `j + c` (`0 <= c <= 8`), and/or preheader-certified
//! in-place `HoistedMutFlat` SoA arrays (`px, py, pz, vx, vy, vz`), emits a single
//! preheader guard branching to a call-free fast loop where:
//! - Every verified `ArrayGet` and in-place `ArraySet` omits per-iteration bounds/RC
//!   checks and cold slow blocks.
//! - Loop-invariant, `Unit`, and in-place `HoistedMutFlat` `(tag, ptr)` slots are
//!   compacted out of `fast_header` block parameters, preventing x86-64 GP register spills.
//! - Every verified `ArrayPush` commits its final `len` once on the fast-loop exit edge.

#![forbid(unsafe_code)]

#[path = "ssa_fast_loop_2d.rs"]
pub(crate) mod ssa_fast_loop_2d;
#[path = "ssa_fast_loop_opt.rs"]
pub(crate) mod ssa_fast_loop_opt;
#[path = "ssa_fast_loop_stack.rs"]
pub(crate) mod ssa_fast_loop_stack;
pub(crate) use ssa_fast_loop_opt::{match_iv_plus_const, record_param_aliases};
#[path = "ssa_min_reassoc.rs"]
pub(crate) mod ssa_min_reassoc;

use cranelift_codegen::ir::{Block, InstBuilder, Value};
use cranelift_module::Module;
use zed_hash::FastHashSet;
use zed_zir::{RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_lower::{FuncLowerCtx, lower_region};
use crate::ssa_o15b_push::detect_simple_induction;
use crate::tail_lower::append_merge_params;
use ssa_fast_loop_opt::hdr::{
    FastLoopPlan, bind_fast_header_slots, emit_preheader_check, finish_fast_theta_exits,
};
use ssa_fast_loop_opt::soa::{
    collect_certified_mut_slots, detect_step_induction, install_fast_flat_headers,
    resolve_hoisted_len_bound, scan_region_for_fast_arrays,
};

pub(super) const MAX_CONST_IDX_OFFSET: i64 = 8;

/// Attempts to emit a preheader-unswitched fast-path loop before the general
/// `header_blk`, jumping to `exit_blk` on fast-path completion or falling through
/// to `header_blk` if any preheader check fails.
#[expect(
    clippy::too_many_arguments,
    reason = "Fast-loop versioning threads Theta body, params, reprs, and entry/exit blocks"
)]
pub(crate) fn try_emit_unswitched_fast_theta<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    header_blk: Block,
    exit_blk: Block,
) -> Result<bool, CodegenError> {
    let Some(plan) = analyze_fast_loop(fl, body, body_params, init_vals, param_reprs) else {
        return Ok(false);
    };
    emit_fast_theta_with_plan(
        fl,
        body,
        body_params,
        init_vals,
        param_reprs,
        out_reprs,
        Some(header_blk),
        exit_blk,
        &plan,
    )?;
    Ok(true)
}

#[expect(
    clippy::too_many_arguments,
    reason = "Shared fast-theta emitter handles both unswitched 1D and preverified 2D inner loops"
)]
fn emit_fast_theta_with_plan<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    slow_header_blk: Option<Block>,
    exit_blk: Block,
    plan: &FastLoopPlan,
) -> Result<(), CodegenError> {
    let opt_arrs: Vec<_> = plan.arrays.iter().map(|&(p, l, o, _)| (p, l, o)).collect();
    let opt_plan = ssa_fast_loop_opt::plan_fast_loop_opt_with_muts(
        fl,
        body,
        body_params,
        init_vals,
        body_params[plan.iv_idx],
        &plan.pushes,
        &opt_arrs,
        (plan.mut_arrays.len(), plan.unit_step),
    );
    let all_fast = slow_header_blk.map(|_| {
        let pre_ok = emit_preheader_check(fl, plan);
        ssa_fast_loop_opt::and_shift_alias_guards(fl, pre_ok, &opt_plan)
    });
    let c_pre: Vec<ValRepr> = plan.carried_slots.iter().map(|&k| param_reprs[k]).collect();
    let c_out: Vec<ValRepr> = plan.carried_slots.iter().map(|&k| out_reprs[k]).collect();
    let (fh, base_n, fx, se) =
        emit_fast_entry_blocks(fl, plan, &opt_plan, init_vals, (&c_pre, &c_out), all_fast);
    fl.builder.switch_to_block(fh);
    bind_fast_header_slots(fl, fh, body_params, init_vals, plan, &c_pre)?;
    let opt_scope = ssa_fast_loop_opt::enter_fast_header_opt(fl, fh, base_n, &opt_plan);
    let body_res = lower_fast_theta_body(fl, body, plan);
    let has_extra = fl.builder.block_params(fh).len() > base_n;
    let body_res = match body_res {
        Ok(res) => res,
        Err(err) => {
            opt_scope.restore(fl);
            return Err(err);
        }
    };
    let reprs = (body_params, param_reprs, out_reprs);
    finish_fast_branch_dispatch(
        fl,
        body,
        &body_res,
        reprs,
        (plan, &c_pre, &c_out),
        (fh, fx, has_extra),
        opt_scope,
    )?;
    finish_fast_theta_exits(
        fl,
        plan,
        init_vals,
        param_reprs,
        out_reprs,
        &c_out,
        (fh, fx, se, slow_header_blk, exit_blk),
    )
}

fn finish_fast_branch_dispatch<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_res: &[SsaVal],
    (body_params, param_reprs, out_reprs): (&[ValueId], &[ValRepr], &[ValRepr]),
    (plan, carried_preprs, carried_oreprs): (&FastLoopPlan, &[ValRepr], &[ValRepr]),
    (fast_header, fast_exit, has_extra): (Block, Block, bool),
    opt_scope: ssa_fast_loop_opt::FastHeaderOptScope,
) -> Result<(), CodegenError> {
    if plan.compacted {
        ssa_fast_loop_opt::emit_compacted_fast_branch(
            fl,
            body,
            body_res,
            &plan.carried_slots,
            carried_preprs,
            carried_oreprs,
            fast_header,
            fast_exit,
            opt_scope,
        )
    } else {
        crate::ssa_theta_thread::finish_fast_theta_branch(
            fl,
            body,
            body_res,
            body_params,
            param_reprs,
            out_reprs,
            fast_header,
            fast_exit,
            has_extra,
            opt_scope,
        )
    }
}

fn emit_fast_entry_blocks<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &FastLoopPlan,
    opt_plan: &ssa_fast_loop_opt::FastLoopOptPlan,
    init_vals: &[SsaVal],
    (carried_preprs, carried_oreprs): (&[ValRepr], &[ValRepr]),
    all_fast: Option<Value>,
) -> (Block, usize, Block, Option<Block>) {
    let fast_header = fl.builder.create_block();
    append_merge_params(&mut fl.builder, fast_header, carried_preprs);
    let base_param_count = fl.builder.block_params(fast_header).len();
    ssa_fast_loop_opt::append_fast_header_opt_params(fl, fast_header, opt_plan);
    let fast_exit = fl.builder.create_block();
    append_merge_params(&mut fl.builder, fast_exit, carried_oreprs);
    let slow_entry = all_fast.map(|cond| {
        let se = fl.builder.create_block();
        fl.builder.set_cold_block(se);
        let fe = fl.builder.create_block();
        fl.builder.ins().brif(cond, fe, &[], se, &[]);
        fl.builder.switch_to_block(fe);
        fl.builder.seal_block(fe);
        se
    });
    let init_sub: Vec<SsaVal> = plan.carried_slots.iter().map(|&k| init_vals[k]).collect();
    let mut entry_args = ssa_fast_loop_opt::pack_ssa_block_args(fl, &init_sub, carried_preprs);
    entry_args.extend(ssa_fast_loop_opt::emit_fast_entry_opt_args(
        fl, plan.iv0, opt_plan,
    ));
    fl.builder.ins().jump(fast_header, &entry_args);
    (fast_header, base_param_count, fast_exit, slow_entry)
}

fn lower_fast_theta_body<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    plan: &FastLoopPlan,
) -> Result<Vec<SsaVal>, CodegenError> {
    let prev_arrs = std::mem::take(&mut fl.mctx.ext.o15b.fast_loop_arrs);
    let prev_pushes = std::mem::take(&mut fl.mctx.ext.o15b.fast_loop_pushes);
    let prev_unsw = fl.mctx.ext.hoisted_mut_flat_vecs.is_unswitched();
    fl.mctx
        .ext
        .o15b
        .fast_loop_arrs
        .extend(plan.arrays.iter().map(|&(p, _, _, _)| p));
    fl.mctx
        .ext
        .o15b
        .fast_loop_pushes
        .extend(plan.pushes.iter().map(|&(_, v, _)| v));
    if !plan.mut_arrays.is_empty() {
        fl.mctx.ext.hoisted_mut_flat_vecs.set_unswitched(true);
    }
    let hdr_undo = install_fast_flat_headers(fl, &plan.arrays, &plan.mut_arrays);
    fl.mctx
        .ext
        .active_frame_slots
        .init_scope_slots(&mut fl.builder, body);
    fl.mctx.ext.theta_depth += 1;
    let res = lower_region(fl, body);
    fl.mctx.ext.theta_depth -= 1;
    fl.mctx.ext.hoisted_flat_vecs.restore(hdr_undo);
    fl.mctx.ext.hoisted_mut_flat_vecs.set_unswitched(prev_unsw);
    fl.mctx.ext.o15b.fast_loop_arrs = prev_arrs;
    fl.mctx.ext.o15b.fast_loop_pushes = prev_pushes;
    res
}

fn analyze_fast_loop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
) -> Option<FastLoopPlan> {
    let zir = fl.mctx.zir;
    if !fl.mctx.opt.enabled || fl.mctx.ct_rc_scopes.is_cryptosafe_switch(body) {
        return None;
    }
    let (iv_idx, bound_vid, inclusive, step, next_vids) =
        detect_step_induction(zir, body, body_params)?;
    let SsaVal::I64(iv0) = init_vals.get(iv_idx).copied()? else {
        return None;
    };
    let (bound_v, bound_guard) =
        resolve_hoisted_len_bound(fl, body, body_params, &next_vids, init_vals, bound_vid)?;
    let iv_pvid = body_params[iv_idx];

    let mut pushes = Vec::new();
    if step == 1 {
        for (slot, &pvid) in body_params.iter().enumerate() {
            if let Some(&g) = fl.mctx.ext.o15b.fast_push_guards.get(&pvid)
                && g.iv_pvid == iv_pvid
            {
                pushes.push((slot, pvid, g));
            }
        }
    }
    let (mut mut_arrays, mut mut_slots) = collect_certified_mut_slots(fl, body_params, &next_vids);
    for &(pslot, _, _) in &pushes {
        if mut_slots.remove(&pslot) {
            mut_arrays.retain(|&(s, _, _)| s != pslot);
        }
    }
    let push_pvids: FastHashSet<ValueId> = pushes.iter().map(|&(_, pv, _)| pv).collect();
    let arrays = scan_region_for_fast_arrays(fl, body, iv_pvid, &push_pvids, false)?;
    if pushes.is_empty() && arrays.is_empty() && mut_arrays.is_empty() {
        return None;
    }
    let can_compact = fl.mctx.ext.active_fuel.is_none()
        && zir
            .regions
            .get(body)
            .and_then(|r| r.results.first())
            .is_some_and(|&c| fl.mctx.opt.repr(c) == ValRepr::UnboxedBool);
    let carried_slots: Vec<usize> = if can_compact {
        (0..body_params.len())
            .filter(|&k| {
                param_reprs[k] != ValRepr::UnboxedUnit
                    && next_vids[k] != body_params[k]
                    && !mut_slots.contains(&k)
            })
            .collect()
    } else {
        (0..body_params.len()).collect()
    };
    Some(FastLoopPlan {
        iv_idx,
        iv0,
        bound_v,
        bound_guard,
        inclusive,
        unit_step: step == 1,
        pushes,
        arrays,
        mut_arrays,
        compacted: can_compact && carried_slots.len() < body_params.len(),
        carried_slots,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "Preverified inner-loop emitter threads Theta node, body, params, reprs, and exit"
)]
fn try_emit_preverified_inner<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: zed_zir::NodeId,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    exit_blk: Block,
) -> Result<bool, CodegenError> {
    if !fl
        .mctx
        .ext
        .o15b
        .fast_loop_opt
        .preverified_inner
        .as_ref()
        .is_some_and(|&(id, _)| id == nid)
    {
        return Ok(false);
    }
    let Some((_, arrays)) = fl.mctx.ext.o15b.fast_loop_opt.preverified_inner.take() else {
        return Ok(false);
    };
    let Some((iv_idx, _, inclusive, next_vids)) =
        detect_simple_induction(fl.mctx.zir, body, body_params)
    else {
        return Ok(false);
    };
    let Some(SsaVal::I64(iv0)) = init_vals.get(iv_idx).copied() else {
        return Ok(false);
    };
    let carried_slots: Vec<usize> = (0..body_params.len())
        .filter(|&k| param_reprs[k] != ValRepr::UnboxedUnit && next_vids[k] != body_params[k])
        .collect();
    let plan = FastLoopPlan {
        iv_idx,
        iv0,
        bound_v: iv0,
        bound_guard: None,
        inclusive,
        unit_step: true,
        pushes: Vec::new(),
        arrays,
        mut_arrays: Vec::new(),
        carried_slots,
        compacted: true,
    };
    emit_fast_theta_with_plan(
        fl,
        body,
        body_params,
        init_vals,
        param_reprs,
        out_reprs,
        None,
        exit_blk,
        &plan,
    )?;
    Ok(true)
}

/// Emits either the preheader-unswitched fast `Theta` loop or delegates to
/// `wavefront_tiled::emit_theta_entry_or_wf_fast_path`.
#[expect(
    clippy::too_many_arguments,
    reason = "Theta entry dispatch threads node, body, params, reprs, and entry/exit blocks"
)]
pub(crate) fn emit_theta_entry_or_fast_path<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: zed_zir::NodeId,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    header_blk: Block,
    exit_blk: Block,
) -> Result<(), CodegenError> {
    if try_emit_preverified_inner(
        fl,
        nid,
        body,
        body_params,
        init_vals,
        param_reprs,
        out_reprs,
        exit_blk,
    )? {
        return Ok(());
    }
    if ssa_fast_loop_2d::try_emit_fast_2d_theta(
        fl,
        nid,
        body,
        body_params,
        init_vals,
        param_reprs,
        out_reprs,
        header_blk,
        exit_blk,
    )? {
        return Ok(());
    }
    if !try_emit_unswitched_fast_theta(
        fl,
        body,
        body_params,
        init_vals,
        param_reprs,
        out_reprs,
        header_blk,
        exit_blk,
    )? {
        crate::wavefront_tiled::emit_theta_entry_or_wf_fast_path(
            fl,
            nid,
            init_vals,
            param_reprs,
            out_reprs,
            header_blk,
            exit_blk,
        )?;
    }
    Ok(())
}

#[cfg(test)]
#[path = "theta_fast_loop_tests.rs"]
mod theta_fast_loop_tests;

#[cfg(test)]
#[path = "fast_loop_beat_c_tests.rs"]
mod fast_loop_beat_c_tests;

#[cfg(test)]
#[path = "fast_loop_beat_c_ext_tests.rs"]
mod fast_loop_beat_c_ext_tests;
