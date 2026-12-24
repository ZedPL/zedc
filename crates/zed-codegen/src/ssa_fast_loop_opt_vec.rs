//! IEEE-754 bit-exact 2-wide `F64X2` inner-loop SIMD vectorizer analysis (`0` `unsafe`).
//!
//! Analyzes single-block, call-free, store-free `F64` reduction self-loops
//! (`hdr --brif--> hdr`) such as `nbody` pairwise gravitational forces,
//! `spectral_norm` matrix-vector products, and SoA energy/dot kernels, then
//! delegates 2-wide `F64X2` loop generation to [`emit::emit_vectorized_loop`].

#![forbid(unsafe_code)]

#[path = "ssa_fast_loop_opt_vec_emit.rs"]
mod emit;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, BlockArg, DataFlowGraph, Function, Inst, InstructionData, MemFlagsData, Opcode, Value,
    ValueDef, types,
};
use zed_hash::{FastHashMap, FastHashSet};

use super::cfg::{Interval, compute_proven_loop_ivs};
use super::{resolve_i64_const, unwrap_bool_cond};
use crate::code_inspect::simd_opt::build_predecessors;

const MAX_VEC_HDR_INSTS: usize = 48;
const MAX_SAFE_VEC_IV: i64 = 1 << 31;

#[derive(Clone, Copy)]
pub(super) enum AccOp {
    Add,
    Sub,
}

#[derive(Clone, Copy)]
pub(super) struct AccSpec {
    pub(super) slot: usize,
    pub(super) param: Value,
    pub(super) next_inst: Inst,
    pub(super) term_val: Value,
    pub(super) op: AccOp,
}

pub(super) struct VecLoopPlan {
    pub(super) hdr: Block,
    pub(super) entry_pred: Block,
    pub(super) exit_blk: Block,
    pub(super) init_args: Vec<Value>,
    pub(super) exit_args: Vec<Value>,
    pub(super) iv_slot: usize,
    pub(super) iv_param: Value,
    pub(super) iv_next: Value,
    pub(super) bound_val: Value,
    pub(super) cmp_cc: IntCC,
    pub(super) accs: Vec<AccSpec>,
    pub(super) unit_loads: FastHashMap<Inst, (MemFlagsData, Value, i32)>,
}

/// Vectorizes eligible single-block `F64` reduction self-loops into 2-wide `F64X2` loops.
pub(super) fn vectorize_f64x2_reduction_loops(func: &mut Function) {
    let iv_map = compute_proven_loop_ivs(func);
    let preds = build_predecessors(func);
    let blocks: Vec<Block> = func.layout.blocks().collect();
    for hdr in blocks {
        if let Some(plan) = analyze_reduction_self_loop(func, hdr, &preds, &iv_map) {
            emit::emit_vectorized_loop(func, &plan);
        }
    }
}

fn analyze_reduction_self_loop(
    func: &Function,
    hdr: Block,
    preds: &FastHashMap<Block, Vec<Block>>,
    iv_map: &FastHashMap<(Block, Value), Interval>,
) -> Option<VecLoopPlan> {
    let &[p0, p1] = preds.get(&hdr)?.as_slice() else {
        return None;
    };
    let entry_pred = match (p0 == hdr, p1 == hdr) {
        (true, false) => p1,
        (false, true) => p0,
        _ => return None,
    };
    let entry_term = func.layout.last_inst(entry_pred)?;
    let InstructionData::Jump { destination, .. } = func.dfg.insts[entry_term] else {
        return None;
    };
    let hdr_term = func.layout.last_inst(hdr)?;
    let InstructionData::Brif { blocks: dests, .. } = func.dfg.insts[hdr_term] else {
        return None;
    };
    let exit_blk = dests[1].block(&func.dfg.value_lists);
    if destination.block(&func.dfg.value_lists) != hdr
        || dests[0].block(&func.dfg.value_lists) != hdr
        || exit_blk == hdr
    {
        return None;
    }
    let init_args = collect_vals(&func.dfg, destination.args(&func.dfg.value_lists))?;
    let back_args = collect_vals(&func.dfg, dests[0].args(&func.dfg.value_lists))?;
    let exit_args = collect_vals(&func.dfg, dests[1].args(&func.dfg.value_lists))?;
    let params = func.dfg.block_params(hdr);
    if params.is_empty()
        || params.len() > 16
        || init_args.len() != params.len()
        || back_args.len() != params.len()
    {
        return None;
    }
    build_vec_plan(
        func,
        hdr,
        hdr_term,
        (entry_pred, exit_blk),
        (init_args, back_args, exit_args),
        iv_map,
    )
}

fn collect_vals(dfg: &DataFlowGraph, it: impl Iterator<Item = BlockArg>) -> Option<Vec<Value>> {
    let mut out = Vec::new();
    for a in it {
        out.push(dfg.resolve_aliases(a.as_value()?));
    }
    Some(out)
}

fn build_vec_plan(
    func: &Function,
    hdr: Block,
    hdr_term: Inst,
    (entry_pred, exit_blk): (Block, Block),
    (init_args, back_args, exit_args): (Vec<Value>, Vec<Value>, Vec<Value>),
    iv_map: &FastHashMap<(Block, Value), Interval>,
) -> Option<VecLoopPlan> {
    let dfg = &func.dfg;
    let params: Vec<Value> = dfg.block_params(hdr).to_vec();
    let cond = unwrap_bool_cond(
        dfg,
        match dfg.insts[hdr_term] {
            InstructionData::Brif { arg, .. } => arg,
            _ => return None,
        },
    );
    let ValueDef::Result(cinst, 0) = dfg.value_def(cond) else {
        return None;
    };
    let InstructionData::IntCompare {
        opcode: Opcode::Icmp,
        cond: cmp_cc @ (IntCC::SignedLessThan | IntCC::SignedLessThanOrEqual),
        args: [cmp_l, cmp_r],
    } = dfg.insts[cinst]
    else {
        return None;
    };
    let (iv_next, bound_val) = (dfg.resolve_aliases(cmp_l), dfg.resolve_aliases(cmp_r));
    if !is_hdr_invariant(func, hdr, &params, &back_args, bound_val) {
        return None;
    }
    let iv_slot = find_iv_slot(dfg, hdr, &params, &back_args, iv_next, iv_map)?;
    let iv_param = params[iv_slot];
    let accs = classify_acc_params(func, hdr, &params, &back_args, iv_slot)?;
    if accs.is_empty() {
        return None;
    }
    let acc_next_set: FastHashSet<Value> =
        accs.iter().map(|a| dfg.first_result(a.next_inst)).collect();
    for &ea in &exit_args {
        if ea != iv_next
            && !acc_next_set.contains(&ea)
            && !is_hdr_invariant(func, hdr, &params, &back_args, ea)
        {
            return None;
        }
    }
    let unit_loads = validate_hdr_body(func, hdr, hdr_term, &params, &back_args, iv_param, &accs)?;
    Some(VecLoopPlan {
        hdr,
        entry_pred,
        exit_blk,
        init_args,
        exit_args,
        iv_slot,
        iv_param,
        iv_next,
        bound_val,
        cmp_cc,
        accs,
        unit_loads,
    })
}

fn is_hdr_invariant(
    func: &Function,
    hdr: Block,
    params: &[Value],
    back_args: &[Value],
    v: Value,
) -> bool {
    let v = func.dfg.resolve_aliases(v);
    match func.dfg.value_def(v) {
        ValueDef::Param(b, idx) => {
            b != hdr || back_args.get(idx).copied() == params.get(idx).copied()
        }
        ValueDef::Result(inst, _) => func.layout.inst_block(inst) != Some(hdr),
        ValueDef::Union(_, _) => false,
    }
}

fn find_iv_slot(
    dfg: &DataFlowGraph,
    hdr: Block,
    params: &[Value],
    back_args: &[Value],
    iv_next: Value,
    iv_map: &FastHashMap<(Block, Value), Interval>,
) -> Option<usize> {
    let ValueDef::Result(ninst, 0) = dfg.value_def(iv_next) else {
        return None;
    };
    let InstructionData::Binary {
        opcode: Opcode::Iadd,
        args: [a, b],
    } = dfg.insts[ninst]
    else {
        return None;
    };
    let (ra, rb) = (dfg.resolve_aliases(a), dfg.resolve_aliases(b));
    for (idx, &p) in params.iter().enumerate() {
        if dfg.value_type(p) == types::I64
            && back_args[idx] == iv_next
            && ((ra == p && resolve_i64_const(dfg, rb) == Some(1))
                || (rb == p && resolve_i64_const(dfg, ra) == Some(1)))
            && iv_map
                .get(&(hdr, p))
                .is_some_and(|iv| iv.lo >= 0 && iv.hi <= MAX_SAFE_VEC_IV)
        {
            return Some(idx);
        }
    }
    None
}

fn classify_acc_params(
    func: &Function,
    hdr: Block,
    params: &[Value],
    back_args: &[Value],
    iv_slot: usize,
) -> Option<Vec<AccSpec>> {
    let mut accs = Vec::new();
    for (slot, &p) in params.iter().enumerate() {
        if slot == iv_slot || back_args[slot] == p {
            continue;
        }
        if func.dfg.value_type(p) != types::F64 {
            return None;
        }
        let ValueDef::Result(ninst, 0) = func.dfg.value_def(back_args[slot]) else {
            return None;
        };
        if func.layout.inst_block(ninst) != Some(hdr) {
            return None;
        }
        let InstructionData::Binary {
            opcode,
            args: [a, b],
        } = func.dfg.insts[ninst]
        else {
            return None;
        };
        let (ra, rb) = (func.dfg.resolve_aliases(a), func.dfg.resolve_aliases(b));
        let (op, term_val) = match opcode {
            Opcode::Fadd if ra == p && rb != p => (AccOp::Add, rb),
            Opcode::Fadd if rb == p && ra != p => (AccOp::Add, ra),
            Opcode::Fsub if ra == p && rb != p => (AccOp::Sub, rb),
            _ => return None,
        };
        accs.push(AccSpec {
            slot,
            param: p,
            next_inst: ninst,
            term_val,
            op,
        });
    }
    (accs.len() <= 8).then_some(accs)
}

fn match_unit_stride_addr(
    func: &Function,
    hdr: Block,
    params: &[Value],
    back_args: &[Value],
    iv_param: Value,
    addr: Value,
) -> bool {
    let dfg = &func.dfg;
    let ValueDef::Result(ainst, 0) = dfg.value_def(dfg.resolve_aliases(addr)) else {
        return false;
    };
    let InstructionData::Binary {
        opcode: Opcode::Iadd,
        args: [lhs, rhs],
    } = dfg.insts[ainst]
    else {
        return false;
    };
    let is_shl3 = |v: Value| -> bool {
        let ValueDef::Result(sinst, 0) = dfg.value_def(dfg.resolve_aliases(v)) else {
            return false;
        };
        let InstructionData::Binary {
            opcode: Opcode::Ishl,
            args: [idx_v, sh_v],
        } = dfg.insts[sinst]
        else {
            return false;
        };
        if resolve_i64_const(dfg, sh_v) != Some(3) {
            return false;
        }
        let idx_v = dfg.resolve_aliases(idx_v);
        if idx_v == iv_param {
            return true;
        }
        let ValueDef::Result(oinst, 0) = dfg.value_def(idx_v) else {
            return false;
        };
        let InstructionData::Binary {
            opcode: Opcode::Iadd,
            args: [oa, ob],
        } = dfg.insts[oinst]
        else {
            return false;
        };
        (dfg.resolve_aliases(oa) == iv_param && resolve_i64_const(dfg, ob).is_some())
            || (dfg.resolve_aliases(ob) == iv_param && resolve_i64_const(dfg, oa).is_some())
    };
    (is_hdr_invariant(func, hdr, params, back_args, lhs) && is_shl3(rhs))
        || (is_hdr_invariant(func, hdr, params, back_args, rhs) && is_shl3(lhs))
}

fn validate_hdr_body(
    func: &Function,
    hdr: Block,
    hdr_term: Inst,
    params: &[Value],
    back_args: &[Value],
    iv_param: Value,
    accs: &[AccSpec],
) -> Option<FastHashMap<Inst, (MemFlagsData, Value, i32)>> {
    let acc_params: FastHashSet<Value> = accs.iter().map(|a| a.param).collect();
    let acc_insts: FastHashSet<Inst> = accs.iter().map(|a| a.next_inst).collect();
    let mut unit_loads = FastHashMap::default();
    let mut has_vec_work = false;
    let mut count = 0usize;
    for inst in func.layout.block_insts(hdr) {
        if inst == hdr_term {
            continue;
        }
        count += 1;
        if count > MAX_VEC_HDR_INSTS || func.dfg.inst_results(inst).len() != 1 {
            return None;
        }
        if !acc_insts.contains(&inst) && uses_any_acc(&func.dfg, inst, &acc_params, &acc_insts) {
            return None;
        }
        let res_ty = func.dfg.value_type(func.dfg.first_result(inst));
        match func.dfg.insts[inst] {
            InstructionData::Load {
                opcode: Opcode::Load,
                flags,
                arg,
                offset,
                ..
            } if res_ty == types::F64 && func.dfg.mem_flags[flags].notrap() => {
                if match_unit_stride_addr(func, hdr, params, back_args, iv_param, arg) {
                    let mf = func.dfg.mem_flags[flags];
                    unit_loads.insert(inst, (mf, func.dfg.resolve_aliases(arg), i32::from(offset)));
                    has_vec_work = true;
                } else if !is_hdr_invariant(func, hdr, params, back_args, arg) {
                    return None;
                }
            }
            id => has_vec_work |= check_pure_hdr_op(id, res_ty)?,
        }
    }
    has_vec_work.then_some(unit_loads)
}

fn uses_any_acc(
    dfg: &DataFlowGraph,
    inst: Inst,
    acc_params: &FastHashSet<Value>,
    acc_insts: &FastHashSet<Inst>,
) -> bool {
    dfg.inst_args(inst).iter().any(|&arg| {
        let a = dfg.resolve_aliases(arg);
        acc_params.contains(&a)
            || matches!(dfg.value_def(a), ValueDef::Result(d, 0) if acc_insts.contains(&d))
    })
}

fn check_pure_hdr_op(id: InstructionData, res_ty: types::Type) -> Option<bool> {
    const F_BIN: &[Opcode] = &[
        Opcode::Fadd,
        Opcode::Fsub,
        Opcode::Fmul,
        Opcode::Fdiv,
        Opcode::Fmin,
        Opcode::Fmax,
    ];
    const I_BIN: &[Opcode] = &[
        Opcode::Iadd,
        Opcode::Isub,
        Opcode::Imul,
        Opcode::Ishl,
        Opcode::Sshr,
        Opcode::Ushr,
        Opcode::Band,
        Opcode::Bor,
        Opcode::Bxor,
    ];
    match id {
        InstructionData::UnaryIeee64 {
            opcode: Opcode::F64const,
            ..
        }
        | InstructionData::UnaryImm {
            opcode: Opcode::Iconst,
            ..
        }
        | InstructionData::IntCompare {
            opcode: Opcode::Icmp,
            ..
        } => Some(false),
        InstructionData::Unary { opcode, .. } => match (opcode, res_ty) {
            (Opcode::FcvtFromSint, types::F64) => Some(true),
            (Opcode::Fneg | Opcode::Fabs | Opcode::Sqrt, types::F64)
            | (Opcode::Uextend, types::I64) => Some(false),
            _ => None,
        },
        InstructionData::Binary { opcode, .. } => {
            if (res_ty == types::F64 && F_BIN.contains(&opcode))
                || (matches!(res_ty, types::I64 | types::I8) && I_BIN.contains(&opcode))
            {
                Some(false)
            } else {
                None
            }
        }
        _ => None,
    }
}
