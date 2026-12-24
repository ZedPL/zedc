//! 2-wide `F64X2` loop emitter for [`super::VecLoopPlan`] (`#![forbid(unsafe_code)]`).
//!
//! Emits `pre_blk` (with hoisted loop-invariant `splat.f64x2` broadcasts),
//! `vec_blk` (fused `load.f64x2` + `F64X2` arithmetic + strict left-to-right
//! IEEE-754 accumulator updates), and `tail_blk` (0-or-1 remainder dispatch).

#![forbid(unsafe_code)]

use cranelift_codegen::cursor::{Cursor, FuncCursor};
use cranelift_codegen::ir::{
    Block, BlockArg, Function, Inst, InstBuilder, InstructionData, Opcode, Value, types,
};
use zed_hash::{FastHashMap, FastHashSet};

use super::{AccOp, VecLoopPlan};

struct VecEmitState {
    orig_params: Vec<Value>,
    v_params: Vec<Value>,
    pre_brif: Inst,
    i0: FastHashMap<Value, Value>,
    i1: FastHashMap<Value, Value>,
    vf: FastHashMap<Value, Value>,
    pre_splats: FastHashMap<Value, Value>,
    pre_fconsts: FastHashMap<u64, Value>,
}

pub(super) fn emit_vectorized_loop(func: &mut Function, plan: &VecLoopPlan) {
    let orig_params: Vec<Value> = func.dfg.block_params(plan.hdr).to_vec();
    let hdr_insts: Vec<Inst> = func
        .layout
        .block_insts(plan.hdr)
        .filter(|&i| Some(i) != func.layout.last_inst(plan.hdr))
        .collect();
    let acc_inst_set: FastHashSet<Inst> = plan.accs.iter().map(|a| a.next_inst).collect();
    let Some(entry_term) = func.layout.last_inst(plan.entry_pred) else {
        return;
    };
    let (pre_blk, vec_blk, tail_blk) = (
        func.dfg.make_block(),
        func.dfg.make_block(),
        func.dfg.make_block(),
    );
    for b in [pre_blk, vec_blk, tail_blk] {
        func.layout.insert_block(b, plan.hdr);
    }
    let mut v_params = Vec::with_capacity(orig_params.len());
    for &p in &orig_params {
        let pty = func.dfg.value_type(p);
        v_params.push(func.dfg.append_block_param(vec_blk, pty));
    }
    let bound_pre = orig_params
        .iter()
        .position(|&p| p == plan.bound_val)
        .map_or(plan.bound_val, |idx| plan.init_args[idx]);
    let mut cur = FuncCursor::new(func);
    cur.goto_inst(entry_term);
    cur.ins().jump(pre_blk, &[]);
    cur.func.layout.remove_inst(entry_term);

    cur.goto_bottom(pre_blk);
    let c1_pre = cur.ins().iconst(types::I64, 1);
    let iv0_p1 = cur.ins().iadd(plan.init_args[plan.iv_slot], c1_pre);
    let can_vec = cur.ins().icmp(plan.cmp_cc, iv0_p1, bound_pre);
    let init_bargs: Vec<BlockArg> = plan
        .init_args
        .iter()
        .copied()
        .map(BlockArg::Value)
        .collect();
    let pre_brif = cur
        .ins()
        .brif(can_vec, vec_blk, &init_bargs, plan.hdr, &init_bargs);

    let mut st = VecEmitState {
        i0: orig_params
            .iter()
            .copied()
            .zip(v_params.iter().copied())
            .collect(),
        i1: orig_params
            .iter()
            .copied()
            .zip(v_params.iter().copied())
            .collect(),
        orig_params,
        v_params,
        pre_brif,
        vf: FastHashMap::default(),
        pre_splats: FastHashMap::default(),
        pre_fconsts: FastHashMap::default(),
    };
    cur.goto_bottom(vec_blk);
    let c1 = cur.ins().iconst(types::I64, 1);
    let v_iv1 = cur.ins().iadd(st.v_params[plan.iv_slot], c1);
    st.i1.insert(plan.iv_param, v_iv1);

    for &inst in &hdr_insts {
        if !acc_inst_set.contains(&inst) {
            replay_vec_inst(&mut cur, plan, &mut st, inst);
        }
    }
    emit_vec_latch_and_tail(&mut cur, plan, &mut st, vec_blk, tail_blk);
}

fn emit_vec_latch_and_tail(
    cur: &mut FuncCursor<'_>,
    plan: &VecLoopPlan,
    st: &mut VecEmitState,
    vec_blk: Block,
    tail_blk: Block,
) {
    let mut acc_outs: FastHashMap<usize, Value> = FastHashMap::default();
    let mut acc_next_map: FastHashMap<Value, Value> = FastHashMap::default();
    for acc in &plan.accs {
        let vt = get_vec_f64(cur, plan, st, acc.term_val);
        let l0 = cur.ins().extractlane(vt, 0);
        let l1 = cur.ins().extractlane(vt, 1);
        let cur_acc = st.v_params[acc.slot];
        let mid = match acc.op {
            AccOp::Add => cur.ins().fadd(cur_acc, l0),
            AccOp::Sub => cur.ins().fsub(cur_acc, l0),
        };
        let out = match acc.op {
            AccOp::Add => cur.ins().fadd(mid, l1),
            AccOp::Sub => cur.ins().fsub(mid, l1),
        };
        acc_outs.insert(acc.slot, out);
        acc_next_map.insert(cur.func.dfg.first_result(acc.next_inst), out);
    }

    let v_iv = st.v_params[plan.iv_slot];
    let c2 = cur.ins().iconst(types::I64, 2);
    let c3 = cur.ins().iconst(types::I64, 3);
    let iv_next2 = cur.ins().iadd(v_iv, c2);
    let iv_next3 = cur.ins().iadd(v_iv, c3);
    let v_bound = st
        .i0
        .get(&plan.bound_val)
        .copied()
        .unwrap_or(plan.bound_val);
    let more_vec = cur.ins().icmp(plan.cmp_cc, iv_next3, v_bound);

    let v_back: Vec<BlockArg> = (0..st.orig_params.len())
        .map(|idx| {
            BlockArg::Value(if idx == plan.iv_slot {
                iv_next2
            } else if let Some(&ao) = acc_outs.get(&idx) {
                ao
            } else {
                st.v_params[idx]
            })
        })
        .collect();
    cur.ins().brif(more_vec, vec_blk, &v_back, tail_blk, &[]);

    cur.goto_bottom(tail_blk);
    let has_rem = cur.ins().icmp(plan.cmp_cc, iv_next2, v_bound);
    let v_exit: Vec<BlockArg> = plan
        .exit_args
        .iter()
        .map(|&ea| {
            BlockArg::Value(if ea == plan.iv_next {
                iv_next2
            } else if let Some(&ao) = acc_next_map.get(&ea) {
                ao
            } else {
                st.i0.get(&ea).copied().unwrap_or(ea)
            })
        })
        .collect();
    cur.ins()
        .brif(has_rem, plan.hdr, &v_back, plan.exit_blk, &v_exit);
}

fn get_vec_f64(
    cur: &mut FuncCursor<'_>,
    plan: &VecLoopPlan,
    st: &mut VecEmitState,
    raw: Value,
) -> Value {
    let v = cur.func.dfg.resolve_aliases(raw);
    if let Some(&vec_v) = st.vf.get(&v) {
        return vec_v;
    }
    let pre_scalar = st
        .orig_params
        .iter()
        .position(|&p| p == v)
        .map_or(v, |idx| plan.init_args[idx]);
    let pre_brif = st.pre_brif;
    *st.pre_splats.entry(pre_scalar).or_insert_with(|| {
        let saved = cur.position();
        cur.goto_inst(pre_brif);
        let sp = cur.ins().splat(types::F64X2, pre_scalar);
        cur.set_position(saved);
        sp
    })
}

fn replay_vec_inst(
    cur: &mut FuncCursor<'_>,
    plan: &VecLoopPlan,
    st: &mut VecEmitState,
    inst: Inst,
) {
    let res = cur.func.dfg.first_result(inst);
    let ty = cur.func.dfg.value_type(res);
    let idata = cur.func.dfg.insts[inst];
    if let Some(&(mf, addr_orig, off)) = plan.unit_loads.get(&inst) {
        let addr0 = st.i0.get(&addr_orig).copied().unwrap_or(addr_orig);
        let vload = cur.ins().load(types::F64X2, mf, addr0, off);
        st.vf.insert(res, vload);
        return;
    }
    match idata {
        InstructionData::Load {
            flags, arg, offset, ..
        } => {
            let mf = cur.func.dfg.mem_flags[flags];
            let a = cur.func.dfg.resolve_aliases(arg);
            let addr = st.i0.get(&a).copied().unwrap_or(a);
            let off: i32 = offset.into();
            let s = cur.ins().load(types::F64, mf, addr, off);
            let sp = cur.ins().splat(types::F64X2, s);
            st.vf.insert(res, sp);
        }
        InstructionData::UnaryIeee64 {
            opcode: Opcode::F64const,
            imm,
        } => {
            let pre_brif = st.pre_brif;
            let sp = *st.pre_fconsts.entry(imm.bits()).or_insert_with(|| {
                let saved = cur.position();
                cur.goto_inst(pre_brif);
                let fc = cur.ins().f64const(f64::from_bits(imm.bits()));
                let sv = cur.ins().splat(types::F64X2, fc);
                cur.set_position(saved);
                sv
            });
            st.vf.insert(res, sp);
        }
        InstructionData::UnaryImm {
            opcode: Opcode::Iconst,
            imm,
        } => {
            let c = cur.ins().iconst(ty, imm.bits());
            st.i0.insert(res, c);
            st.i1.insert(res, c);
        }
        InstructionData::Unary { opcode, arg } => {
            replay_vec_unary(cur, plan, st, res, ty, opcode, arg);
        }
        _ => replay_vec_bin_or_cmp(cur, plan, st, res, ty, idata),
    }
}

fn replay_vec_unary(
    cur: &mut FuncCursor<'_>,
    plan: &VecLoopPlan,
    st: &mut VecEmitState,
    res: Value,
    ty: types::Type,
    opcode: Opcode,
    arg: Value,
) {
    let a = cur.func.dfg.resolve_aliases(arg);
    if ty == types::F64 {
        let vres = if opcode == Opcode::FcvtFromSint {
            let f0 = cur
                .ins()
                .fcvt_from_sint(types::F64, st.i0.get(&a).copied().unwrap_or(a));
            let f1 = cur
                .ins()
                .fcvt_from_sint(types::F64, st.i1.get(&a).copied().unwrap_or(a));
            let s0 = cur.ins().splat(types::F64X2, f0);
            cur.ins().insertlane(s0, f1, 1)
        } else {
            let va = get_vec_f64(cur, plan, st, a);
            match opcode {
                Opcode::Fneg => cur.ins().fneg(va),
                Opcode::Fabs => cur.ins().fabs(va),
                _ => cur.ins().sqrt(va),
            }
        };
        st.vf.insert(res, vres);
    } else if opcode == Opcode::Uextend {
        let u0 = cur.ins().uextend(ty, st.i0.get(&a).copied().unwrap_or(a));
        let u1 = cur.ins().uextend(ty, st.i1.get(&a).copied().unwrap_or(a));
        st.i0.insert(res, u0);
        st.i1.insert(res, u1);
    }
}

fn replay_vec_bin_or_cmp(
    cur: &mut FuncCursor<'_>,
    plan: &VecLoopPlan,
    st: &mut VecEmitState,
    res: Value,
    ty: types::Type,
    idata: InstructionData,
) {
    match idata {
        InstructionData::Binary {
            opcode,
            args: [a, b],
        } if ty == types::F64 => {
            let va = get_vec_f64(cur, plan, st, a);
            let vb = get_vec_f64(cur, plan, st, b);
            let vres = match opcode {
                Opcode::Fadd => cur.ins().fadd(va, vb),
                Opcode::Fsub => cur.ins().fsub(va, vb),
                Opcode::Fmul => cur.ins().fmul(va, vb),
                Opcode::Fdiv => cur.ins().fdiv(va, vb),
                Opcode::Fmin => cur.ins().fmin(va, vb),
                _ => cur.ins().fmax(va, vb),
            };
            st.vf.insert(res, vres);
        }
        InstructionData::Binary {
            opcode,
            args: [a, b],
        } => {
            let (ra, rb) = (
                cur.func.dfg.resolve_aliases(a),
                cur.func.dfg.resolve_aliases(b),
            );
            let r0 = emit_int_bin(
                cur,
                opcode,
                st.i0.get(&ra).copied().unwrap_or(ra),
                st.i0.get(&rb).copied().unwrap_or(rb),
            );
            let r1 = emit_int_bin(
                cur,
                opcode,
                st.i1.get(&ra).copied().unwrap_or(ra),
                st.i1.get(&rb).copied().unwrap_or(rb),
            );
            st.i0.insert(res, r0);
            st.i1.insert(res, r1);
        }
        InstructionData::IntCompare {
            opcode: Opcode::Icmp,
            cond,
            args: [a, b],
        } => {
            let (ra, rb) = (
                cur.func.dfg.resolve_aliases(a),
                cur.func.dfg.resolve_aliases(b),
            );
            let c0 = cur.ins().icmp(
                cond,
                st.i0.get(&ra).copied().unwrap_or(ra),
                st.i0.get(&rb).copied().unwrap_or(rb),
            );
            let c1 = cur.ins().icmp(
                cond,
                st.i1.get(&ra).copied().unwrap_or(ra),
                st.i1.get(&rb).copied().unwrap_or(rb),
            );
            st.i0.insert(res, c0);
            st.i1.insert(res, c1);
        }
        _ => {}
    }
}

fn emit_int_bin(cur: &mut FuncCursor<'_>, op: Opcode, a: Value, b: Value) -> Value {
    match op {
        Opcode::Iadd => cur.ins().iadd(a, b),
        Opcode::Isub => cur.ins().isub(a, b),
        Opcode::Imul => cur.ins().imul(a, b),
        Opcode::Ishl => cur.ins().ishl(a, b),
        Opcode::Sshr => cur.ins().sshr(a, b),
        Opcode::Ushr => cur.ins().ushr(a, b),
        Opcode::Band => cur.ins().band(a, b),
        Opcode::Bor => cur.ins().bor(a, b),
        _ => cur.ins().bxor(a, b),
    }
}
