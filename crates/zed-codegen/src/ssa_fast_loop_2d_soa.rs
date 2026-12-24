//! 2D SoA / Matvec / Pairwise-Force / Broadphase-AABB `Theta` nest versioning
//! (`ssa_fast_loop_2d` SoA submodule, `#![forbid(unsafe_code)]`).
//!
//! Versions nested 2D counted `Theta` loops (rectangular `0..n` and triangular
//! `i + c .. n`) over 1-to-8 simultaneous read-only `FlatI64`/`FlatF64` arrays
//! and 0-to-8 in-place mutated `HoistedMutFlat` SoA arrays with unboxed scalar
//! accumulators:
//! - Emits a single unified outer preheader guard verifying induction bounds,
//!   array lengths, uniqueness (`rc == 1`), and read/write non-aliasing once.
//! - Compacts invariant and `HoistedMutFlat` `(tag, ptr)` slots out of both outer
//!   and inner loop headers, pins inner array pointers and outer scalars in
//!   hardware GP/XMM registers, and bypasses per-outer-iteration inner preheaders.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, Value, types};
use cranelift_module::Module;
use zed_hash::FastHashMap;
use zed_rt::tag;
use zed_zir::{NodeId, RegionId, ValueId};

use super::const_i64_pub;
use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_opt::soa::{
    FastMutArr, FastReadArr, MAX_SOA_LOOP_NODES, check_certified_mut_get, check_certified_mut_set,
    collect_certified_mut_slots, install_fast_flat_headers, is_inline_scalar_intrinsic,
    resolve_hoisted_len_bound,
};
use crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_opt::{
    self as fl_opt, match_iv_plus_const, record_param_aliases, resolve_alias,
};
use crate::ssa_lower::{FuncLowerCtx, lower_region};
use crate::ssa_o15b_push::detect_simple_induction;
use crate::tail_lower::{append_merge_params, jump_with_results, unpack_block_results};

/// Safe upper bound (`2^29`) on 2D fast-loop bounds, guaranteeing overflow-free
/// `i64` induction, `i + j`, `(i + j) * (i + j + 1)`, and quadratic counters.
const MAX_FAST_2D_BOUND: i64 = 1 << 29;

struct Fast2dSoaPlan {
    outer_iv_idx: usize,
    outer_iv0: Value,
    outer_bound_v: Value,
    outer_bound_guard: Option<Value>,
    outer_inclusive: bool,
    outer_mut_arrays: Vec<FastMutArr>,
    outer_carried_slots: Vec<usize>,
    outer_reads: Vec<FastReadArr>,
    inner_nid: NodeId,
    inner_iv0: i64,
    inner_bound_v: Value,
    inner_bound_guard: Option<Value>,
    inner_inclusive: bool,
    inner_reads: Vec<FastReadArr>,
}

type FastArrMap = FastHashMap<Value, FastReadArr>;

#[expect(
    clippy::too_many_arguments,
    reason = "2D SoA fast-loop entry threads Theta body, params, reprs, and entry/exit blocks"
)]
pub(crate) fn try_emit_fast_2d_soa_theta<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    outer_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    header_blk: Block,
    exit_blk: Block,
) -> Result<bool, CodegenError> {
    let Some(plan) = analyze_2d_soa_theta(
        fl,
        outer_body,
        outer_params,
        init_vals,
        param_reprs,
        out_reprs,
    ) else {
        return Ok(false);
    };
    let opt_outer_arrs: Vec<(Value, Value, i64)> = plan
        .outer_reads
        .iter()
        .map(|&(p, l, off, _)| (p, l, off))
        .collect();
    let opt_plan = fl_opt::plan_fast_loop_opt_with_muts(
        fl,
        outer_body,
        outer_params,
        init_vals,
        outer_params[plan.outer_iv_idx],
        &[],
        &opt_outer_arrs,
        (plan.outer_mut_arrays.len(), true),
    );
    let pre_ok = emit_2d_soa_preheader_check(fl, &plan);
    let pre_ok = fl_opt::and_shift_alias_guards(fl, pre_ok, &opt_plan);
    let slots = &plan.outer_carried_slots;
    let c_pre: Vec<ValRepr> = slots.iter().map(|&k| param_reprs[k]).collect();
    let c_out: Vec<ValRepr> = slots.iter().map(|&k| out_reprs[k]).collect();
    let (fast_hdr, base_count, fast_exit, slow_entry) =
        emit_2d_soa_entry(fl, &plan, &opt_plan, init_vals, (&c_pre, &c_out), pre_ok);

    fl.builder.switch_to_block(fast_hdr);
    bind_outer_soa_slots(fl, fast_hdr, outer_params, init_vals, &plan, &c_pre)?;
    let opt_scope = fl_opt::enter_fast_header_opt(fl, fast_hdr, base_count, &opt_plan);
    let body_res = match lower_2d_soa_outer_body(fl, outer_body, &plan) {
        Ok(res) => res,
        Err(err) => {
            opt_scope.restore(fl);
            return Err(err);
        }
    };
    fl_opt::emit_compacted_fast_branch(
        fl,
        outer_body,
        &body_res,
        &plan.outer_carried_slots,
        &c_pre,
        &c_out,
        fast_hdr,
        fast_exit,
        opt_scope,
    )?;
    finish_2d_soa_exits(
        fl,
        &plan,
        init_vals,
        param_reprs,
        out_reprs,
        &c_out,
        (fast_hdr, fast_exit, slow_entry, header_blk, exit_blk),
    )
}

fn bind_outer_soa_slots<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    fast_hdr: Block,
    outer_params: &[ValueId],
    init_vals: &[SsaVal],
    plan: &Fast2dSoaPlan,
    carried_preprs: &[ValRepr],
) -> Result<(), CodegenError> {
    let carried = unpack_block_results(&fl.builder, fast_hdr, carried_preprs)?;
    for (idx, &pvid) in outer_params.iter().enumerate() {
        fl.set_val(pvid, init_vals.get(idx).copied().unwrap_or(SsaVal::Unit));
    }
    if !plan.outer_mut_arrays.is_empty() {
        let ht = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);
        for &(_, pvid, mh) in &plan.outer_mut_arrays {
            fl.set_val(pvid, SsaVal::Word(ht, mh.pre_ptr));
        }
    }
    for (&slot, val) in plan.outer_carried_slots.iter().zip(carried) {
        fl.set_val(outer_params[slot], val);
    }
    Ok(())
}

fn emit_2d_soa_entry<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &Fast2dSoaPlan,
    opt_plan: &fl_opt::FastLoopOptPlan,
    init_vals: &[SsaVal],
    (carried_preprs, carried_oreprs): (&[ValRepr], &[ValRepr]),
    all_fast: Value,
) -> (Block, usize, Block, Block) {
    let (fast_hdr, fast_exit) = (fl.builder.create_block(), fl.builder.create_block());
    append_merge_params(&mut fl.builder, fast_hdr, carried_preprs);
    let base_count = fl.builder.block_params(fast_hdr).len();
    fl_opt::append_fast_header_opt_params(fl, fast_hdr, opt_plan);
    append_merge_params(&mut fl.builder, fast_exit, carried_oreprs);
    let (fast_entry, slow_entry) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.set_cold_block(slow_entry);
    fl.builder
        .ins()
        .brif(all_fast, fast_entry, &[], slow_entry, &[]);
    fl.builder.switch_to_block(fast_entry);
    fl.builder.seal_block(fast_entry);
    let init_sub: Vec<SsaVal> = plan
        .outer_carried_slots
        .iter()
        .map(|&k| init_vals[k])
        .collect();
    let mut entry_args = fl_opt::pack_ssa_block_args(fl, &init_sub, carried_preprs);
    entry_args.extend(fl_opt::emit_fast_entry_opt_args(
        fl,
        plan.outer_iv0,
        opt_plan,
    ));
    fl.builder.ins().jump(fast_hdr, &entry_args);
    (fast_hdr, base_count, fast_exit, slow_entry)
}

fn finish_2d_soa_exits<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &Fast2dSoaPlan,
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    carried_oreprs: &[ValRepr],
    blks: (Block, Block, Block, Block, Block),
) -> Result<bool, CodegenError> {
    let (fast_hdr, fast_exit, slow_entry, header_blk, exit_blk) = blks;
    fl.builder.seal_block(fast_hdr);
    fl.builder.switch_to_block(fast_exit);
    fl.builder.seal_block(fast_exit);
    let sub_exit = unpack_block_results(&fl.builder, fast_exit, carried_oreprs)?;
    let mut exit_vals = init_vals.to_vec();
    if !plan.outer_mut_arrays.is_empty() {
        let ht = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);
        for &(slot, _, mh) in &plan.outer_mut_arrays {
            exit_vals[slot] = SsaVal::Word(ht, mh.pre_ptr);
        }
    }
    for (&slot, val) in plan.outer_carried_slots.iter().zip(sub_exit) {
        exit_vals[slot] = val;
    }
    jump_with_results(&mut fl.builder, exit_blk, &exit_vals, out_reprs);
    fl.builder.switch_to_block(slow_entry);
    fl.builder.seal_block(slow_entry);
    jump_with_results(&mut fl.builder, header_blk, init_vals, param_reprs);
    Ok(true)
}

fn lower_2d_soa_outer_body<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    plan: &Fast2dSoaPlan,
) -> Result<Vec<SsaVal>, CodegenError> {
    let prev_arrs = std::mem::take(&mut fl.mctx.ext.o15b.fast_loop_arrs);
    let prev_unsw = fl.mctx.ext.hoisted_mut_flat_vecs.is_unswitched();
    let prev_prever = fl.mctx.ext.o15b.fast_loop_opt.preverified_inner.take();
    let mut all_reads = plan.outer_reads.clone();
    all_reads.extend_from_slice(&plan.inner_reads);
    fl.mctx
        .ext
        .o15b
        .fast_loop_arrs
        .extend(all_reads.iter().map(|&(p, _, _, _)| p));
    if !plan.outer_mut_arrays.is_empty() {
        fl.mctx.ext.hoisted_mut_flat_vecs.set_unswitched(true);
    }
    fl.mctx.ext.o15b.fast_loop_opt.preverified_inner =
        Some((plan.inner_nid, plan.inner_reads.clone()));
    let hdr_undo = install_fast_flat_headers(fl, &all_reads, &plan.outer_mut_arrays);
    fl.mctx
        .ext
        .active_frame_slots
        .init_scope_slots(&mut fl.builder, outer_body);
    fl.mctx.ext.theta_depth += 1;
    let res = lower_region(fl, outer_body);
    fl.mctx.ext.theta_depth -= 1;
    fl.mctx.ext.o15b.fast_loop_opt.preverified_inner = prev_prever;
    fl.mctx.ext.hoisted_flat_vecs.restore(hdr_undo);
    fl.mctx.ext.hoisted_mut_flat_vecs.set_unswitched(prev_unsw);
    fl.mctx.ext.o15b.fast_loop_arrs = prev_arrs;
    res
}

fn emit_2d_soa_preheader_check<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &Fast2dSoaPlan,
) -> Value {
    let b = &mut fl.builder;
    let o_nonneg = b
        .ins()
        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, plan.outer_iv0, 0);
    let o_hi = b.ins().icmp_imm_s(
        IntCC::SignedLessThanOrEqual,
        plan.outer_iv0,
        MAX_FAST_2D_BOUND,
    );
    let ob_hi = b.ins().icmp_imm_s(
        IntCC::SignedLessThanOrEqual,
        plan.outer_bound_v,
        MAX_FAST_2D_BOUND,
    );
    let ib_hi = b.ins().icmp_imm_s(
        IntCC::SignedLessThanOrEqual,
        plan.inner_bound_v,
        MAX_FAST_2D_BOUND,
    );
    let mut ok = b.ins().band(o_nonneg, o_hi);
    for g in [ob_hi, ib_hi]
        .into_iter()
        .chain(plan.outer_bound_guard)
        .chain(plan.inner_bound_guard)
    {
        ok = b.ins().band(ok, g);
    }
    for &(_, _, mh) in &plan.outer_mut_arrays {
        if let Some(inv_ok) = mh.invariant_ok {
            ok = b.ins().band(ok, inv_ok);
        }
    }
    let outer_excl = if plan.outer_inclusive {
        b.ins().iadd_imm_s(plan.outer_bound_v, 1)
    } else {
        plan.outer_bound_v
    };
    let o_p1 = b.ins().iadd_imm_s(plan.outer_iv0, 1);
    let o_gt = b.ins().icmp(IntCC::SignedGreaterThan, outer_excl, o_p1);
    let max_i_p1 = b.ins().select(o_gt, outer_excl, o_p1);
    ok = check_read_bounds(b, &plan.outer_reads, &plan.outer_mut_arrays, max_i_p1, ok);

    if !plan.inner_reads.is_empty() {
        let inner_excl = if plan.inner_inclusive {
            b.ins().iadd_imm_s(plan.inner_bound_v, 1)
        } else {
            plan.inner_bound_v
        };
        let j0_p1 = b.ins().iconst(types::I64, plan.inner_iv0 + 1);
        let j_gt = b.ins().icmp(IntCC::SignedGreaterThan, inner_excl, j0_p1);
        let max_j_p1 = b.ins().select(j_gt, inner_excl, j0_p1);
        ok = check_read_bounds(b, &plan.inner_reads, &plan.outer_mut_arrays, max_j_p1, ok);
    }
    ok
}

fn check_read_bounds(
    b: &mut cranelift_frontend::FunctionBuilder<'_>,
    reads: &[FastReadArr],
    muts: &[FastMutArr],
    max_p1: Value,
    mut ok: Value,
) -> Value {
    for &(r_ptr, eff_len, max_off, _) in reads {
        let need = if max_off > 0 {
            b.ins().iadd_imm_s(max_p1, max_off)
        } else {
            max_p1
        };
        let arr_ok = b.ins().icmp(IntCC::UnsignedLessThanOrEqual, need, eff_len);
        ok = b.ins().band(ok, arr_ok);
        for &(_, _, mh) in muts {
            let ne = b.ins().icmp(IntCC::NotEqual, r_ptr, mh.pre_ptr);
            ok = b.ins().band(ok, ne);
        }
    }
    ok
}

#[path = "ssa_fast_loop_2d_soa_plan.rs"]
mod soa_plan;
use soa_plan::analyze_2d_soa_theta;
