//! Header slot binding, preheader safety guards, and exit finalization for
//! 1D `Theta` fast-loop versioning (`ssa_theta_fast_loop`, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::ValueId;

use super::soa::{FastMutArr, FastReadArr};
use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_flat_vec::FLAT_LEN_OFF;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_o15b_push::FastPushGuard;
use crate::tail_lower::{jump_with_results, unpack_block_results};

/// Safe upper bound (`2^30`) on 1D fast-loop induction bounds, guaranteeing
/// overflow-free `i64` induction, stencil offsets, and bounded counters.
pub(crate) const MAX_FAST_1D_BOUND: i64 = 1 << 30;

pub(crate) struct FastLoopPlan {
    pub(crate) iv_idx: usize,
    pub(crate) iv0: Value,
    pub(crate) bound_v: Value,
    pub(crate) bound_guard: Option<Value>,
    pub(crate) inclusive: bool,
    pub(crate) unit_step: bool,
    pub(crate) pushes: Vec<(usize, ValueId, FastPushGuard)>,
    pub(crate) arrays: Vec<FastReadArr>,
    pub(crate) mut_arrays: Vec<FastMutArr>,
    pub(crate) carried_slots: Vec<usize>,
    pub(crate) compacted: bool,
}

pub(crate) fn bind_fast_header_slots<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    fast_header: Block,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    plan: &FastLoopPlan,
    carried_preprs: &[ValRepr],
) -> Result<(), CodegenError> {
    let carried = unpack_block_results(&fl.builder, fast_header, carried_preprs)?;
    for (idx, &pvid) in body_params.iter().enumerate() {
        fl.set_val(pvid, init_vals.get(idx).copied().unwrap_or(SsaVal::Unit));
    }
    if !plan.mut_arrays.is_empty() {
        let ht = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);
        for &(_, pvid, mh) in &plan.mut_arrays {
            fl.set_val(pvid, SsaVal::Word(ht, mh.pre_ptr));
        }
    }
    for (&slot, val) in plan.carried_slots.iter().zip(carried) {
        fl.set_val(body_params[slot], val);
    }
    Ok(())
}

pub(crate) fn finish_fast_theta_exits<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &FastLoopPlan,
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    carried_oreprs: &[ValRepr],
    blks: (Block, Block, Option<Block>, Option<Block>, Block),
) -> Result<(), CodegenError> {
    let (fast_header, fast_exit, slow_entry, header_blk, exit_blk) = blks;
    fl.builder.seal_block(fast_header);
    fl.builder.switch_to_block(fast_exit);
    fl.builder.seal_block(fast_exit);
    let sub_exit = unpack_block_results(&fl.builder, fast_exit, carried_oreprs)?;
    let mut exit_vals = init_vals.to_vec();
    if !plan.mut_arrays.is_empty() {
        let ht = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);
        for &(slot, _, mh) in &plan.mut_arrays {
            exit_vals[slot] = SsaVal::Word(ht, mh.pre_ptr);
        }
    }
    for (&slot, val) in plan.carried_slots.iter().zip(sub_exit) {
        exit_vals[slot] = val;
    }
    commit_fast_push_lengths(fl, plan, &exit_vals);
    jump_with_results(&mut fl.builder, exit_blk, &exit_vals, out_reprs);
    if let (Some(se), Some(hb)) = (slow_entry, header_blk) {
        fl.builder.switch_to_block(se);
        fl.builder.seal_block(se);
        jump_with_results(&mut fl.builder, hb, init_vals, param_reprs);
    }
    Ok(())
}

fn commit_fast_push_lengths<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &FastLoopPlan,
    exit_vals: &[SsaVal],
) {
    if let Some(SsaVal::I64(iv_exit)) = exit_vals.get(plan.iv_idx).copied() {
        let mf = MachMemFlags::trusted();
        for &(slot_idx, _, guard) in &plan.pushes {
            if let Some(arr_v) = exit_vals.get(slot_idx).copied() {
                let (_, ap) = box_to_word(&mut fl.builder, arr_v);
                let final_len64 = fl.builder.ins().iadd(guard.base_off, iv_exit);
                let final_len32 = fl.builder.ins().ireduce(types::I32, final_len64);
                fl.builder.ins().store(mf, final_len32, ap, FLAT_LEN_OFF);
            }
        }
    }
}

pub(crate) fn emit_preheader_check<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &FastLoopPlan,
) -> Value {
    let b = &mut fl.builder;
    let iv_nonneg = b
        .ins()
        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, plan.iv0, 0);
    let b_safe_hi = b.ins().icmp_imm_s(
        IntCC::SignedLessThanOrEqual,
        plan.bound_v,
        MAX_FAST_1D_BOUND,
    );
    let iv_safe_hi = b
        .ins()
        .icmp_imm_s(IntCC::SignedLessThanOrEqual, plan.iv0, MAX_FAST_1D_BOUND);
    let mut ok = b.ins().band(iv_nonneg, b_safe_hi);
    ok = b.ins().band(ok, iv_safe_hi);
    if let Some(bg) = plan.bound_guard {
        ok = b.ins().band(ok, bg);
    }
    for &(_, _, guard) in &plan.pushes {
        ok = b.ins().band(ok, guard.fast_ok);
    }
    for &(_, _, mh) in &plan.mut_arrays {
        if let Some(inv_ok) = mh.invariant_ok {
            ok = b.ins().band(ok, inv_ok);
        }
    }
    if !plan.arrays.is_empty() {
        let bound_excl = if plan.inclusive {
            b.ins().iadd_imm_s(plan.bound_v, 1)
        } else {
            plan.bound_v
        };
        let iv_p1 = b.ins().iadd_imm_s(plan.iv0, 1);
        let b_gt = b.ins().icmp(IntCC::SignedGreaterThan, bound_excl, iv_p1);
        let max_j_p1 = b.ins().select(b_gt, bound_excl, iv_p1);

        for &(r_ptr, eff_len, max_off, _) in &plan.arrays {
            let need_len = if max_off > 0 {
                b.ins().iadd_imm_s(max_j_p1, max_off)
            } else {
                max_j_p1
            };
            let arr_ok = b
                .ins()
                .icmp(IntCC::UnsignedLessThanOrEqual, need_len, eff_len);
            ok = b.ins().band(ok, arr_ok);
            for &(_, _, mh) in &plan.mut_arrays {
                let no_alias = b.ins().icmp(IntCC::NotEqual, r_ptr, mh.pre_ptr);
                ok = b.ins().band(ok, no_alias);
            }
        }
    }
    ok
}

/// Forwards to [`plan_fast_loop_opt_with_muts`] with `mut_count = 0`.
pub(crate) fn plan_fast_loop_opt<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: zed_zir::RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    iv_pvid: ValueId,
    pushes: &[(usize, ValueId, FastPushGuard)],
    arrays: &[(Value, Value, i64)],
) -> super::FastLoopOptPlan {
    super::plan_fast_loop_opt_with_muts(
        fl,
        body,
        body_params,
        init_vals,
        iv_pvid,
        pushes,
        arrays,
        (0, true),
    )
}
