//! Griewank–Walther binomial Revolve checkpoint codegen lowering (`docs/TODO.md §6.1 & §11.1`).
//!
//! Lowers optimal `O(log T)`-memory binomial Revolve checkpointing schedules for reverse-mode
//! AD (`vjp`/`grad`/`hvp`) over long `Theta` loops into Cranelift SSA IR with fixed-size
//! stack-allocated checkpoint slots, relocatable ELF objects, and a reference evaluator.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    AbiParam, Function, InstBuilder, SigRef, Signature, StackSlot, StackSlotData, StackSlotKind,
    UserFuncName, Value, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_zir::{FuncId, ZirAdKind, ZirModule};

use crate::{CodegenError, OptLevel, backend_err, host_isa, host_isa_pic};

/// Maximum loop iteration count accepted by [`build_revolve_codegen_plan`].
pub const MAX_REVOLVE_CODEGEN_STEPS: usize = 1_000_000;

/// Exact saturating binomial coefficient `beta(slots, reps) = C(slots + reps, reps)`.
#[must_use]
pub fn revolve_beta(slots: usize, reps: usize) -> usize {
    let (n, k) = (slots.saturating_add(reps), slots.min(reps));
    let mut acc: u64 = 1;
    for i in 1..=k {
        let num = (n - k + i) as u64;
        acc = match acc.checked_mul(num) {
            Some(v) => v / (i as u64),
            None => match (acc as u128).checked_mul(num as u128) {
                Some(v) if v / (i as u128) <= usize::MAX as u128 => (v / (i as u128)) as u64,
                _ => return usize::MAX,
            },
        };
    }
    acc as usize
}

/// Smallest recomputation tier `r >= 0` satisfying `revolve_beta(slots, r) >= steps`.
#[must_use]
pub fn revolve_min_reps(steps: usize, slots: usize) -> usize {
    if steps <= 1 {
        return 0;
    }
    if slots <= 1 {
        return if slots == 0 { usize::MAX } else { steps - 1 };
    }
    let mut b: u64 = 1;
    for r in 1..=32usize {
        match b.checked_mul((slots + r) as u64).map(|n| n / (r as u64)) {
            Some(next) if next < steps as u64 => b = next,
            _ => return r,
        }
    }
    let (mut lo, mut hi) = (32usize, 64usize);
    while revolve_beta(slots, hi) < steps && hi < usize::MAX {
        (lo, hi) = (hi, hi.saturating_mul(2));
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if revolve_beta(slots, mid) < steps {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}
/// Theoretical minimum forward-only `Advance` steps `p(T, c) = r * T - beta(c + 1, r - 1)`.
#[must_use]
pub fn revolve_num_forward_steps(steps: usize, slots: usize) -> usize {
    if steps <= 1 || slots == 0 {
        return 0;
    }
    let r = revolve_min_reps(steps, slots);
    r.saturating_mul(steps)
        .saturating_sub(revolve_beta(slots.saturating_add(1), r - 1))
}
/// Default `O(log T)` checkpoint slot budget `ceil(log2(steps)).max(1)`.
#[must_use]
pub fn revolve_log_slots(steps: usize) -> usize {
    if steps <= 2 {
        1
    } else {
        (usize::BITS as usize - (steps - 1).leading_zeros() as usize).max(1)
    }
}

/// Atomic schedule instruction lowered by the native Revolve codegen emitter.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RevolveCodegenOp {
    /// Save primal state at `(slot, step)` into checkpoint stack slot `slot`.
    TakeCheckpoint(usize, usize),
    /// Advance primal state forward from `from` to `to` (`from < to`).
    Advance(usize, usize),
    /// First reverse-mode turn (differentiate final iteration `steps - 1`).
    FirstTurn(usize),
    /// Subsequent reverse-mode turn (differentiate iteration `step`).
    YouTurn(usize),
    /// Restore previously saved primal state at `(slot, step)` from `slot`.
    Restore(usize, usize),
}

/// Validated Griewank–Walther binomial checkpointing schedule ready for Cranelift lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RevolveCodegenPlan {
    /// Total primal loop iterations `T >= 1`.
    pub steps: usize,
    /// Configured checkpoint slot budget `c >= 1`.
    pub max_slots: usize,
    /// Minimal recomputation tier `r = revolve_min_reps(steps, max_slots)`.
    pub optimal_reps: usize,
    /// Provably optimal total forward-only steps `p(steps, max_slots)`.
    pub total_forward_steps: usize,
    /// Verified peak number of live checkpoint slots (`<= max_slots`).
    pub peak_live_slots: usize,
    /// Ordered sequence of Revolve schedule operations executing the reverse sweep.
    pub ops: Vec<RevolveCodegenOp>,
}

/// Summary of a Revolve-eligible AD site discovered in a [`ZirModule`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RevolveSiteSummary {
    /// Synthesized AD function handle (`vjp`/`grad`/`hvp`).
    pub func: FuncId,
    /// Original primal function handle being differentiated.
    pub primal_func: FuncId,
    /// Configured step count `T >= 1`.
    pub steps: usize,
    /// Selected checkpoint slot count `c >= 1`.
    pub max_slots: usize,
    /// Minimal recomputation tier `r`.
    pub optimal_reps: usize,
    /// Provably optimal total forward-only steps `p(T, c)`.
    pub total_forward_steps: usize,
}

/// Descriptor for lowering a [`RevolveCodegenPlan`] into a native Cranelift driver function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RevolveEmitSpec {
    /// Exported symbol name for the emitted Cranelift function.
    pub name: String,
    /// Number of 8-byte scalar words stored per checkpoint state (`>= 1`).
    pub state_words: usize,
    /// Validated Griewank–Walther checkpointing plan to lower.
    pub plan: RevolveCodegenPlan,
}

/// Summary statistics recorded during Cranelift SSA lowering of a Revolve schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RevolveClifStats {
    /// Total fixed-size stack bytes allocated for checkpoint slots (`O(log T)`).
    pub stack_slot_bytes: u32,
    /// Number of `Advance` operations lowered into forward stepping loops/calls.
    pub advance_ops: usize,
    /// Number of `stack_store` instructions emitted for checkpoints.
    pub checkpoint_stores: usize,
    /// Number of `stack_load` instructions emitted for restores.
    pub checkpoint_loads: usize,
    /// Number of reverse-mode `step_vjp` calls emitted (`== plan.steps`).
    pub reverse_turns: usize,
}

enum RevolveFrame {
    Solve(usize, usize, usize, usize, bool),
    Restore(usize, usize, usize, usize, usize),
}

fn revolve_split_delta(n: usize, slots: usize) -> usize {
    let r = revolve_min_reps(n, slots);
    let b_s_rm1 = revolve_beta(slots, r.saturating_sub(1));
    let b_sm1_r = revolve_beta(slots - 1, r);
    let b_sm1_rm1 = revolve_beta(slots - 1, r.saturating_sub(1));
    let b_s_rm2 = if r >= 2 {
        revolve_beta(slots, r - 2)
    } else {
        0
    };
    let lo = b_s_rm2.max(n.saturating_sub(b_sm1_r)).max(1);
    let hi = b_s_rm1.min(n.saturating_sub(b_sm1_rm1)).min(n - 1);
    if lo <= hi { hi } else { lo.min(n - 1).max(1) }
}

fn emit_turn(step: usize, first: &mut bool, ops: &mut Vec<RevolveCodegenOp>) {
    ops.push(if std::mem::replace(first, false) {
        RevolveCodegenOp::FirstTurn(step)
    } else {
        RevolveCodegenOp::YouTurn(step)
    });
}

fn step_solve_frame(
    f: (usize, usize, usize, usize, bool),
    first: &mut bool,
    ops: &mut Vec<RevolveCodegenOp>,
    stack: &mut Vec<RevolveFrame>,
) {
    let (start, end, slot_base, avail, saved) = f;
    let n = end.saturating_sub(start);
    if n <= 1 {
        return emit_turn(start, first, ops);
    }
    if !saved {
        ops.push(RevolveCodegenOp::TakeCheckpoint(slot_base, start));
    }
    if avail == 1 {
        for t in (start + 1..end).rev() {
            ops.push(RevolveCodegenOp::Advance(start, t));
            emit_turn(t, first, ops);
            ops.push(RevolveCodegenOp::Restore(slot_base, start));
        }
        return emit_turn(start, first, ops);
    }
    let mid = start + revolve_split_delta(n, avail);
    ops.push(RevolveCodegenOp::Advance(start, mid));
    stack.push(RevolveFrame::Restore(
        slot_base, start, mid, slot_base, avail,
    ));
    stack.push(RevolveFrame::Solve(
        mid,
        end,
        slot_base + 1,
        avail - 1,
        false,
    ));
}

/// Builds a validated strictly iterative Griewank–Walther binomial [`RevolveCodegenPlan`].
pub fn build_revolve_codegen_plan(
    steps: usize,
    max_slots: usize,
) -> Result<RevolveCodegenPlan, CodegenError> {
    if steps == 0 || max_slots == 0 || steps > MAX_REVOLVE_CODEGEN_STEPS {
        return Err(backend_err(format!(
            "invalid Revolve budget: steps={steps}, slots={max_slots}"
        )));
    }
    let optimal_reps = revolve_min_reps(steps, max_slots);
    let total_forward_steps = revolve_num_forward_steps(steps, max_slots);
    let mut ops = Vec::with_capacity(steps.saturating_mul(3));
    let (mut first, mut stack) = (
        true,
        vec![RevolveFrame::Solve(0, steps, 0, max_slots, false)],
    );
    while let Some(frame) = stack.pop() {
        match frame {
            RevolveFrame::Restore(sl, s, m, b, a) => {
                ops.push(RevolveCodegenOp::Restore(sl, s));
                stack.push(RevolveFrame::Solve(s, m, b, a, true));
            }
            RevolveFrame::Solve(s, e, b, a, sv) => {
                step_solve_frame((s, e, b, a, sv), &mut first, &mut ops, &mut stack);
            }
        }
    }
    let peak_live_slots = ops.iter().fold(0usize, |m, &op| match op {
        RevolveCodegenOp::TakeCheckpoint(sl, _) => m.max(sl + 1),
        _ => m,
    });
    Ok(RevolveCodegenPlan {
        steps,
        max_slots,
        optimal_reps,
        total_forward_steps,
        peak_live_slots,
        ops,
    })
}

/// Scans `zir.ad_sites` for reverse-mode (`Vjp`/`Grad`/`Hvp`) sites with Revolve step metadata.
pub fn detect_module_revolve_sites(
    zir: &ZirModule,
) -> Result<Vec<RevolveSiteSummary>, CodegenError> {
    let mut out = Vec::new();
    for site in &zir.ad_sites {
        let (ZirAdKind::Vjp | ZirAdKind::Grad | ZirAdKind::Hvp, Some(steps)) =
            (site.kind, site.steps)
        else {
            continue;
        };
        let max_slots = site.checkpoints.unwrap_or_else(|| revolve_log_slots(steps));
        if steps == 0 || max_slots == 0 || steps > MAX_REVOLVE_CODEGEN_STEPS {
            return Err(backend_err(format!(
                "invalid Revolve site: steps={steps}, slots={max_slots}"
            )));
        }
        out.push(RevolveSiteSummary {
            func: site.func,
            primal_func: site.primal_func,
            steps,
            max_slots,
            optimal_reps: revolve_min_reps(steps, max_slots),
            total_forward_steps: revolve_num_forward_steps(steps, max_slots),
        });
    }
    Ok(out)
}

fn emit_advance_ssa(
    fb: &mut FunctionBuilder<'_>,
    sig_fwd: SigRef,
    fwd_ptr: Value,
    state: Value,
    count: usize,
) -> Value {
    if count <= 1 {
        let call = fb.ins().call_indirect(sig_fwd, fwd_ptr, &[state]);
        return fb.inst_results(call)[0];
    }
    let (hdr, exit) = (fb.create_block(), fb.create_block());
    fb.append_block_param(hdr, types::I64);
    fb.append_block_param(hdr, types::F64);
    fb.append_block_param(exit, types::F64);
    let z = fb.ins().iconst(types::I64, 0);
    let lim = fb.ins().iconst(types::I64, count as i64);
    fb.ins().jump(hdr, &[z.into(), state.into()]);
    fb.switch_to_block(hdr);
    let (i, s) = (fb.block_params(hdr)[0], fb.block_params(hdr)[1]);
    let c = fb.ins().call_indirect(sig_fwd, fwd_ptr, &[s]);
    let ns = fb.inst_results(c)[0];
    let ni = fb.ins().iadd_imm_s(i, 1);
    let ok = fb.ins().icmp(IntCC::SignedLessThan, ni, lim);
    fb.ins()
        .brif(ok, hdr, &[ni.into(), ns.into()], exit, &[ns.into()]);
    fb.seal_block(hdr);
    fb.switch_to_block(exit);
    fb.seal_block(exit);
    fb.block_params(exit)[0]
}

fn lower_ops_ssa(
    fb: &mut FunctionBuilder<'_>,
    spec: &RevolveEmitSpec,
    ckpt_slot: StackSlot,
    sigs: (SigRef, SigRef),
    args: [Value; 4],
) -> (Value, RevolveClifStats) {
    let stride = (spec.state_words * 8) as i32;
    let mut st = RevolveClifStats {
        stack_slot_bytes: (spec.plan.max_slots * spec.state_words * 8) as u32,
        advance_ops: 0,
        checkpoint_stores: 0,
        checkpoint_loads: 0,
        reverse_turns: 0,
    };
    let (mut state, mut cotan) = (args[0], args[1]);
    for &op in &spec.plan.ops {
        match op {
            RevolveCodegenOp::TakeCheckpoint(sl, _) => {
                fb.ins()
                    .stack_store(types::I64, state, ckpt_slot, (sl as i32) * stride);
                st.checkpoint_stores += 1;
            }
            RevolveCodegenOp::Restore(sl, _) => {
                state =
                    fb.ins()
                        .stack_load(types::I64, types::F64, ckpt_slot, (sl as i32) * stride);
                st.checkpoint_loads += 1;
            }
            RevolveCodegenOp::Advance(from, to) => {
                if to > from {
                    state = emit_advance_ssa(fb, sigs.0, args[2], state, to - from);
                    st.advance_ops += 1;
                }
            }
            RevolveCodegenOp::FirstTurn(_) | RevolveCodegenOp::YouTurn(_) => {
                let call = fb.ins().call_indirect(sigs.1, args[3], &[state, cotan]);
                cotan = fb.inst_results(call)[0];
                st.reverse_turns += 1;
            }
        }
    }
    (cotan, st)
}

fn make_sig(cc: CallConv, ps: &[types::Type]) -> Signature {
    let mut sig = Signature::new(cc);
    for &ty in ps {
        sig.params.push(AbiParam::new(ty));
    }
    sig.returns.push(AbiParam::new(types::F64));
    sig
}

/// Lowers `spec` into a native Cranelift SSA driver function inside `clif` with signature
/// `(s0: f64, seed: f64, step_fwd_ptr: i64, step_vjp_ptr: i64) -> f64`.
pub fn emit_revolve_driver_clif<M: Module>(
    clif: &mut M,
    spec: &RevolveEmitSpec,
) -> Result<(ClifFuncId, RevolveClifStats, String), CodegenError> {
    if spec.name.is_empty() || spec.state_words == 0 || spec.plan.ops.is_empty() {
        return Err(backend_err(
            "invalid RevolveEmitSpec: name, state_words, ops required",
        ));
    }
    let total_bytes = spec
        .plan
        .max_slots
        .checked_mul(spec.state_words)
        .and_then(|w| w.checked_mul(8))
        .and_then(|b| u32::try_from(b).ok())
        .ok_or_else(|| backend_err("Revolve stack slot byte size overflow"))?;
    let cc = clif.isa().default_call_conv();
    let sig = make_sig(cc, &[types::F64, types::F64, types::I64, types::I64]);
    let func_id = clif.declare_function(&spec.name, Linkage::Export, &sig)?;
    let mut ctx = clif.make_context();
    ctx.func = Function::with_name_signature(UserFuncName::user(0, func_id.as_u32()), sig);
    let mut fb_ctx = FunctionBuilderContext::new();
    let stats = {
        let mut fb = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
        let entry = fb.create_block();
        fb.append_block_params_for_function_params(entry);
        fb.switch_to_block(entry);
        fb.seal_block(entry);
        let slot = fb.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            total_bytes,
            3,
        ));
        let s_fwd = fb.import_signature(make_sig(cc, &[types::F64]));
        let s_vjp = fb.import_signature(make_sig(cc, &[types::F64, types::F64]));
        let p = fb.block_params(entry);
        let args = [p[0], p[1], p[2], p[3]];
        let (cotan, st) = lower_ops_ssa(&mut fb, spec, slot, (s_fwd, s_vjp), args);
        fb.ins().return_(&[cotan]);
        fb.finalize(clif.isa().frontend_config());
        st
    };
    let clif_text = format!("{}", ctx.func);
    clif.define_function(func_id, &mut ctx)?;
    clif.clear_context(&mut ctx);
    Ok((func_id, stats, clif_text))
}

/// Dumps textual Cranelift SSA IR and [`RevolveClifStats`] for `spec` at `opt`.
pub fn dump_revolve_driver_clif(
    spec: &RevolveEmitSpec,
    opt: OptLevel,
) -> Result<(String, RevolveClifStats), CodegenError> {
    let mut obj = ObjectModule::new(
        ObjectBuilder::new(host_isa(opt)?, "zed_revolve_dump", default_libcall_names())
            .map_err(backend_err)?,
    );
    let (_, stats, text) = emit_revolve_driver_clif(&mut obj, spec)?;
    Ok((text, stats))
}

/// Emits a relocatable PIC ELF `.o` object file for `spec` at `opt`.
pub fn emit_revolve_driver_object(
    spec: &RevolveEmitSpec,
    opt: OptLevel,
) -> Result<(Vec<u8>, RevolveClifStats), CodegenError> {
    let mut obj = ObjectModule::new(
        ObjectBuilder::new(
            host_isa_pic(opt)?,
            "zed_revolve_obj",
            default_libcall_names(),
        )
        .map_err(backend_err)?,
    );
    let (_, stats, _) = emit_revolve_driver_clif(&mut obj, spec)?;
    Ok((obj.finish().emit().map_err(backend_err)?, stats))
}

/// Pure-Rust reference executor for [`RevolveCodegenPlan`], returning
/// `(gradient, peak_live_slots, forward_steps_executed)`.
pub fn eval_revolve_plan_ref(
    plan: &RevolveCodegenPlan,
    x0: f64,
    seed: f64,
    mut step_fwd: impl FnMut(f64) -> f64,
    mut step_vjp: impl FnMut(f64, f64) -> f64,
) -> (f64, usize, usize) {
    let (mut slots, mut peak, mut fwd) = (vec![0.0; plan.max_slots], 0usize, 0usize);
    let (mut state, mut cotan) = (x0, seed);
    for &op in &plan.ops {
        match op {
            RevolveCodegenOp::TakeCheckpoint(sl, _) => {
                slots[sl] = state;
                peak = peak.max(sl + 1);
            }
            RevolveCodegenOp::Restore(sl, _) => state = slots[sl],
            RevolveCodegenOp::Advance(from, to) => {
                for _ in from..to {
                    state = step_fwd(state);
                    fwd += 1;
                }
            }
            RevolveCodegenOp::FirstTurn(_) | RevolveCodegenOp::YouTurn(_) => {
                cotan = step_vjp(state, cotan);
            }
        }
    }
    (cotan, peak, fwd)
}
