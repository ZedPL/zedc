//! Direct-to-Cranelift SSA lowering for constant `ZUG1` `StructBinary` `GrammarParse`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::user_grammar_rt::{RtEndian, RtGrammarProgram, RtScalarType};
use zed_rt::{ObjTag, SMALL_INLINE_CAP, tag};
use zed_zir::ValueId;

use super::bin_bits::emit_decode_bit_group;
use super::bin_scalar::{emit_decode_scalar_from_raw, emit_load_le_bytes};
use super::codec_util::{emit_word_batched_lit_check, emit_word_batched_lit_store};
use super::plan::{
    BinStep, BinaryStructPlan, MAX_BIN_STRUCT_BYTES, STACK_FLAT_I64_CAP, TaggedArm,
    plan_binary_struct, scalar_byte_len,
};
use super::{
    StagedKind, alloc_stack_ptr, can_borrow_input_bytes, emit_rt_const_buf, emit_sorted_record_out,
    emit_stack_rc_header, finish_grammar_merge, try_plan_wolaz_stage,
};
use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_bytes_fast::emit_bytes_view;
use crate::ssa_flat_vec::{FLAT_DATA_OFF, FLAT_TAG_OFF, create_slow_merge, guard_step};
use crate::ssa_lower::FuncLowerCtx;

const BYTES_SLICE_BUF_TAG_OFF: i32 = 24;
const BYTES_SLICE_BUF_PTR_OFF: i32 = 32;
const BYTES_SLICE_OFFSET_OFF: i32 = 40;
const BYTES_SLICE_LEN_OFF: i32 = 48;

#[derive(Clone, Copy)]
struct ParseEnv {
    data_ptr: Value,
    byte_len: Value,
    in_pay: Value,
    wolaz_ok: bool,
    borrow_ok: bool,
}

/// Emits specialized inline Cranelift SSA for constant binary `GrammarParse`.
pub(super) fn try_emit_binary_parse<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    prog: &RtGrammarProgram,
    rule_idx: u32,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    if inputs.len() != 3 {
        return None;
    }
    let plan = plan_binary_struct(prog, rule_idx)?;
    let mut wfields = Vec::new();
    let wolaz_ok = plan.collect_wolaz_fields(&mut wfields) <= MAX_BIN_STRUCT_BYTES
        && try_plan_wolaz_stage(fl, out_repr, StagedKind::Record, &wfields);
    if plan.has_length_repeat && !wolaz_ok {
        return None;
    }
    let borrow_ok = wolaz_ok && can_borrow_input_bytes(fl, inputs[2]);
    Some(emit_binary_parse_plan(
        fl, &plan, inputs, out_repr, wolaz_ok, borrow_ok,
    ))
}

fn emit_binary_parse_plan<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    inputs: &[ValueId],
    out_repr: ValRepr,
    wolaz_ok: bool,
    borrow_ok: bool,
) -> SsaVal {
    let input_val = fl.val(inputs[2]);
    let (ct, cp) = box_to_word(&mut fl.builder, input_val);
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    let view = emit_bytes_view(&mut fl.builder, ct, cp);
    let has_ptr = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::NotEqual, view.data_ptr, 0);
    guard_step(&mut fl.builder, has_ptr, slow_blk);
    if let Some(total) = plan.fixed_bytes {
        let len_ok = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, view.byte_len, total as i64);
        guard_step(&mut fl.builder, len_ok, slow_blk);
    }
    let env = ParseEnv {
        data_ptr: view.data_ptr,
        byte_len: view.byte_len,
        in_pay: cp,
        wolaz_ok,
        borrow_ok,
    };
    let zero = fl.builder.ins().iconst(types::I64, 0);
    let (end_pos, slots) = emit_decode_cursor_plan(fl, plan, env, zero, slow_blk);
    if plan.fixed_bytes.is_none() {
        let at_end = fl.builder.ins().icmp(IntCC::Equal, end_pos, view.byte_len);
        guard_step(&mut fl.builder, at_end, slow_blk);
    }
    let res = emit_sorted_record_out(fl, wolaz_ok, &plan.sorted_fields, &slots);
    finish_grammar_merge(
        fl,
        fl.mctx.rt.r7.user_grammar.parse,
        slow_blk,
        merge_blk,
        res,
        inputs,
        out_repr,
    )
}

fn emit_decode_cursor_plan<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    env: ParseEnv,
    mut pos: Value,
    slow_blk: Block,
) -> (Value, Vec<(Value, Value)>) {
    let dummy = fl.builder.ins().iconst(types::I64, 0);
    let (mut slots, mut ints) = (
        vec![(dummy, dummy); plan.num_slots],
        vec![dummy; plan.num_slots],
    );
    let is_dyn = plan.fixed_bytes.is_none();
    for (idx, step) in plan.steps.iter().enumerate() {
        if is_dyn && plan.rem_guards[idx] > 0 {
            let need = fl
                .builder
                .ins()
                .iadd_imm_s(pos, plan.rem_guards[idx] as i64);
            let ok = fl
                .builder
                .ins()
                .icmp(IntCC::UnsignedLessThanOrEqual, need, env.byte_len);
            guard_step(&mut fl.builder, ok, slow_blk);
        }
        pos = emit_decode_step(fl, step, env, pos, is_dyn, &mut slots, &mut ints, slow_blk);
    }
    (pos, slots)
}

#[expect(
    clippy::too_many_arguments,
    reason = "decodes single binary grammar step at cursor"
)]
fn emit_decode_step<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    step: &BinStep,
    env: ParseEnv,
    pos: Value,
    is_dyn: bool,
    slots: &mut [(Value, Value)],
    ints: &mut [Value],
    slow_blk: Block,
) -> Value {
    match step {
        BinStep::BytesLit(bytes, cap) => {
            let ptr = fl.builder.ins().iadd(env.data_ptr, pos);
            emit_word_batched_lit_check(fl, ptr, bytes, slow_blk);
            if let Some(s) = *cap {
                slots[s] = emit_captured_bytes_lit(fl, bytes, env, ptr, pos);
            }
            fl.builder.ins().iadd_imm_s(pos, bytes.len() as i64)
        }
        BinStep::Scalar(sc, endian, cap) => {
            let (ptr, w) = (
                fl.builder.ins().iadd(env.data_ptr, pos),
                scalar_byte_len(*sc),
            );
            let raw = emit_load_le_bytes(fl, ptr, w);
            let word = emit_decode_scalar_from_raw(fl, raw, *sc, *endian, slow_blk);
            if let Some(s) = *cap {
                slots[s] = word;
                ints[s] = word.1;
            }
            fl.builder.ins().iadd_imm_s(pos, w as i64)
        }
        BinStep::BitGroup(bw, lsb, fields) => {
            let ptr = fl.builder.ins().iadd(env.data_ptr, pos);
            let raw = emit_load_le_bytes(fl, ptr, *bw);
            emit_decode_bit_group(fl, raw, (*bw, *lsb), fields, slots, ints, slow_blk);
            fl.builder.ins().iadd_imm_s(pos, *bw as i64)
        }
        BinStep::Tagged(ts, arms, cap) => {
            let (npos, vt, vp) =
                emit_decode_tagged(fl, env, pos, ints[*ts], arms, is_dyn, slow_blk);
            if let Some(s) = *cap {
                slots[s] = (vt, vp);
                ints[s] = vp;
            }
            npos
        }
        BinStep::LengthScalar(ls, sc, endian, cap) => {
            let (npos, w) = emit_decode_length_scalar(
                fl,
                env,
                pos,
                ints[*ls],
                (*sc, *endian),
                cap.is_some(),
                slow_blk,
            );
            if let Some(s) = *cap {
                slots[s] = w;
            }
            npos
        }
        BinStep::SubStruct(sub, cap) => {
            let (npos, sub_slots) = emit_decode_cursor_plan(fl, sub, env, pos, slow_blk);
            slots[*cap] = emit_sorted_record_out(fl, env.wolaz_ok, &sub.sorted_fields, &sub_slots);
            npos
        }
    }
}

fn const_small_bytes_word<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    bs: &[u8],
) -> (Value, Value) {
    let mut raw = [0u8; 16];
    raw[0] = tag::SMALL_BYTES as u8;
    raw[1] = bs.len() as u8;
    raw[2..2 + bs.len()].copy_from_slice(bs);
    let (mut t_arr, mut p_arr) = ([0u8; 8], [0u8; 8]);
    t_arr.copy_from_slice(&raw[..8]);
    p_arr.copy_from_slice(&raw[8..]);
    let b = &mut fl.builder;
    (
        b.ins().iconst(types::I64, i64::from_le_bytes(t_arr)),
        b.ins().iconst(types::I64, i64::from_le_bytes(p_arr)),
    )
}

fn emit_captured_bytes_lit<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    bytes: &[u8],
    env: ParseEnv,
    ptr: Value,
    pos: Value,
) -> (Value, Value) {
    if bytes.len() <= SMALL_INLINE_CAP {
        return const_small_bytes_word(fl, bytes);
    }
    if env.borrow_ok {
        return emit_borrowed_bytes_slice(fl, env.in_pay, pos, bytes.len());
    }
    if env.wolaz_ok {
        let (cap, bptr) = (bytes.len(), alloc_stack_ptr(fl, 24 + bytes.len()));
        let len32 = fl.builder.ins().iconst(types::I32, cap as i64);
        emit_stack_rc_header(fl, bptr, ObjTag::BytesBuf, len32, cap as u32, None);
        let dst = fl.builder.ins().iadd_imm_s(bptr, i64::from(FLAT_DATA_OFF));
        emit_word_batched_lit_store(fl, dst, bytes);
        return (
            fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64),
            bptr,
        );
    }
    let len_v = fl.builder.ins().iconst(types::I64, bytes.len() as i64);
    emit_rt_const_buf(fl, fl.mctx.rt.const_bytes, ptr, len_v)
}

fn emit_borrowed_bytes_slice<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    in_pay: Value,
    pos: Value,
    byte_len: usize,
) -> (Value, Value) {
    let (sptr, z32) = (
        alloc_stack_ptr(fl, 56),
        fl.builder.ins().iconst(types::I32, 0),
    );
    emit_stack_rc_header(fl, sptr, ObjTag::BytesSlice, z32, 0, None);
    let (b, mf) = (&mut fl.builder, MachMemFlags::trusted());
    let otag = b.ins().uload8(types::I64, mf, in_pay, FLAT_TAG_OFF);
    let is_buf = b
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::BytesBuf as i64);
    let (b_blk, s_blk, m_blk) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_param(m_blk, types::I64);
    b.append_block_param(m_blk, types::I64);
    b.ins().brif(is_buf, b_blk, &[], s_blk, &[]);
    b.switch_to_block(b_blk);
    b.seal_block(b_blk);
    let z64 = b.ins().iconst(types::I64, 0);
    b.ins().jump(m_blk, &[in_pay.into(), z64.into()]);
    b.switch_to_block(s_blk);
    b.seal_block(s_blk);
    let (sb_p, sb_o) = (
        b.ins()
            .load(types::I64, mf, in_pay, BYTES_SLICE_BUF_PTR_OFF),
        b.ins().load(types::I64, mf, in_pay, BYTES_SLICE_OFFSET_OFF),
    );
    b.ins().jump(m_blk, &[sb_p.into(), sb_o.into()]);
    b.switch_to_block(m_blk);
    b.seal_block(m_blk);
    let ps = b.block_params(m_blk);
    let (buf_ptr, base_off) = (ps[0], ps[1]);
    let (htag, tot_off, len_v) = (
        b.ins().iconst(types::I64, tag::HEAP_PTR as i64),
        b.ins().iadd(base_off, pos),
        b.ins().iconst(types::I64, byte_len as i64),
    );
    for (off, v) in [
        (BYTES_SLICE_BUF_TAG_OFF, htag),
        (BYTES_SLICE_BUF_PTR_OFF, buf_ptr),
        (BYTES_SLICE_OFFSET_OFF, tot_off),
        (BYTES_SLICE_LEN_OFF, len_v),
    ] {
        b.ins().store(mf, v, sptr, off);
    }
    (htag, sptr)
}

fn emit_decode_tagged<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    env: ParseEnv,
    pos: Value,
    tag_val: Value,
    arms: &[(i64, TaggedArm)],
    need_bounds: bool,
    slow_blk: Block,
) -> (Value, Value, Value) {
    let done = fl.builder.create_block();
    for _ in 0..3 {
        fl.builder.append_block_param(done, types::I64);
    }
    for &(tval, ref arm) in arms {
        let (arm_blk, next_chk) = (fl.builder.create_block(), fl.builder.create_block());
        let eq = fl.builder.ins().icmp_imm_s(IntCC::Equal, tag_val, tval);
        fl.builder.ins().brif(eq, arm_blk, &[], next_chk, &[]);
        fl.builder.switch_to_block(arm_blk);
        fl.builder.seal_block(arm_blk);
        let (w, next_pos) = (
            arm.byte_len(),
            fl.builder.ins().iadd_imm_s(pos, arm.byte_len() as i64),
        );
        if need_bounds {
            let ok = fl
                .builder
                .ins()
                .icmp(IntCC::UnsignedLessThanOrEqual, next_pos, env.byte_len);
            guard_step(&mut fl.builder, ok, slow_blk);
        }
        let ptr = fl.builder.ins().iadd(env.data_ptr, pos);
        let (vt, vp) = match arm {
            TaggedArm::Scalar(sc, endian) => {
                let raw = emit_load_le_bytes(fl, ptr, w);
                emit_decode_scalar_from_raw(fl, raw, *sc, *endian, slow_blk)
            }
            TaggedArm::BytesLit(bs) => {
                emit_word_batched_lit_check(fl, ptr, bs, slow_blk);
                const_small_bytes_word(fl, bs)
            }
        };
        fl.builder
            .ins()
            .jump(done, &[next_pos.into(), vt.into(), vp.into()]);
        fl.builder.switch_to_block(next_chk);
        fl.builder.seal_block(next_chk);
    }
    fl.builder.ins().jump(slow_blk, &[]);
    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
    let ps = fl.builder.block_params(done);
    (ps[0], ps[1], ps[2])
}

fn emit_decode_length_scalar<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    env: ParseEnv,
    pos: Value,
    count: Value,
    (sc, endian): (RtScalarType, RtEndian),
    captured: bool,
    slow_blk: Block,
) -> (Value, (Value, Value)) {
    let max_n = if captured {
        STACK_FLAT_I64_CAP
    } else {
        MAX_BIN_STRUCT_BYTES
    };
    let cap_ok = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, count, max_n as i64);
    guard_step(&mut fl.builder, cap_ok, slow_blk);
    let (w, sh) = (scalar_byte_len(sc), scalar_byte_len(sc).trailing_zeros());
    let span = if sh == 0 {
        count
    } else {
        fl.builder.ins().ishl_imm_u(count, i64::from(sh))
    };
    let end_pos = fl.builder.ins().iadd(pos, span);
    let in_b = fl
        .builder
        .ins()
        .icmp(IntCC::UnsignedLessThanOrEqual, end_pos, env.byte_len);
    guard_step(&mut fl.builder, in_b, slow_blk);
    if !captured {
        let z = fl.builder.ins().iconst(types::I64, 0);
        return (end_pos, (z, z));
    }
    let fptr = emit_decode_length_scalar_loop(fl, env, pos, count, (sc, endian), (w, sh), slow_blk);
    (
        end_pos,
        (
            fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64),
            fptr,
        ),
    )
}

fn emit_decode_length_scalar_loop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    env: ParseEnv,
    pos: Value,
    count: Value,
    (sc, endian): (RtScalarType, RtEndian),
    (w, sh): (usize, u32),
    slow_blk: Block,
) -> Value {
    let (fptr, len32) = (
        alloc_stack_ptr(fl, 24 + STACK_FLAT_I64_CAP * 8),
        fl.builder.ins().ireduce(types::I32, count),
    );
    emit_stack_rc_header(
        fl,
        fptr,
        ObjTag::FlatI64,
        len32,
        STACK_FLAT_I64_CAP as u32,
        None,
    );
    let (src_base, z) = (
        fl.builder.ins().iadd(env.data_ptr, pos),
        fl.builder.ins().iconst(types::I64, 0),
    );
    let (hdr, body, done) = (
        fl.builder.create_block(),
        fl.builder.create_block(),
        fl.builder.create_block(),
    );
    fl.builder.append_block_param(hdr, types::I64);
    fl.builder.ins().jump(hdr, &[z.into()]);
    fl.builder.switch_to_block(hdr);
    let idx = fl.builder.block_params(hdr)[0];
    let more = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx, count);
    fl.builder.ins().brif(more, body, &[], done, &[]);
    fl.builder.switch_to_block(body);
    fl.builder.seal_block(body);
    let b_off = if sh == 0 {
        idx
    } else {
        fl.builder.ins().ishl_imm_u(idx, i64::from(sh))
    };
    let ep = fl.builder.ins().iadd(src_base, b_off);
    let raw = emit_load_le_bytes(fl, ep, w);
    let (_, vp) = emit_decode_scalar_from_raw(fl, raw, sc, endian, slow_blk);
    let d_off = fl.builder.ins().ishl_imm_u(idx, 3);
    let dp = fl.builder.ins().iadd(fptr, d_off);
    fl.builder
        .ins()
        .store(MachMemFlags::trusted(), vp, dp, FLAT_DATA_OFF);
    let next = fl.builder.ins().iadd_imm_s(idx, 1);
    fl.builder.ins().jump(hdr, &[next.into()]);
    fl.builder.seal_block(hdr);
    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
    fptr
}
