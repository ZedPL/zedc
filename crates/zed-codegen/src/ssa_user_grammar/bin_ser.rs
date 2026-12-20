//! Direct-to-Cranelift SSA lowering for constant `ZUG1` `StructBinary` `GrammarSerialize`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::user_grammar_rt::{RtEndian, RtGrammarProgram, RtScalarType};
use zed_rt::{ObjTag, SMALL_INLINE_CAP, tag};
use zed_zir::ValueId;

use super::bin_bits::emit_encode_bit_group_u64;
use super::bin_scalar::{emit_encode_int_u64, emit_encode_scalar_u64, store_le_bytes};
use super::codec_util::{
    emit_load_checked_record, emit_word_batched_lit_store, try_resolve_record_make_vids,
};
use super::plan::{BinStep, BinaryStructPlan, TaggedArm, plan_binary_struct, scalar_byte_len};
use super::{
    StagedKind, alloc_stack_ptr, emit_finalize_flat_slot, emit_small_word_from_zeroed,
    finish_grammar_merge, try_plan_wolaz_stage,
};
use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_flat_vec::{
    FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, create_slow_merge, guard_step,
};
use crate::ssa_lower::FuncLowerCtx;

#[derive(Clone, Copy)]
pub(super) enum RecSource {
    Vid(ValueId),
    Val(SsaVal),
}

impl RecSource {
    pub(super) fn ssa_val<M: Module>(self, fl: &FuncLowerCtx<'_, '_, M>) -> SsaVal {
        match self {
            Self::Vid(vid) => fl.val(vid),
            Self::Val(sv) => sv,
        }
    }
}

/// Emits specialized inline Cranelift SSA for constant binary `GrammarSerialize`.
pub(super) fn try_emit_binary_serialize<M: Module>(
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
    if plan.has_cap_lit || plan.has_uncaptured_var {
        return None;
    }
    let wolaz_ok = try_plan_wolaz_stage(fl, out_repr, StagedKind::Bytes, &[]);
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    let res = emit_pack_cursor_bytes(fl, &plan, RecSource::Vid(inputs[2]), wolaz_ok, slow_blk);
    Some(finish_grammar_merge(
        fl,
        fl.mctx.rt.r7.user_grammar.serialize,
        slow_blk,
        merge_blk,
        res,
        inputs,
        out_repr,
    ))
}

fn resolve_slots<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    src: RecSource,
    slow_blk: Block,
) -> Vec<RecSource> {
    let syms: Vec<u32> = plan.sorted_fields.iter().map(|&(s, _)| s).collect();
    let sorted_vals: Vec<RecSource> = match src {
        RecSource::Vid(vid) => try_resolve_record_make_vids(fl, vid, &syms)
            .map(|vs| vs.into_iter().map(RecSource::Vid).collect()),
        RecSource::Val(_) => None,
    }
    .unwrap_or_else(|| {
        let sv = src.ssa_val(fl);
        let (rt, rp) = box_to_word(&mut fl.builder, sv);
        emit_load_checked_record(fl, rt, rp, &syms, slow_blk)
            .into_iter()
            .map(|(vt, vp)| RecSource::Val(SsaVal::Word(vt, vp)))
            .collect()
    });
    let mut by_slot = vec![RecSource::Val(SsaVal::Unit); plan.num_slots];
    for (idx, &(_, slot_idx)) in plan.sorted_fields.iter().enumerate() {
        by_slot[slot_idx] = sorted_vals[idx];
    }
    by_slot
}

fn emit_pack_cursor_bytes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    src: RecSource,
    wolaz_ok: bool,
    slow_blk: Block,
) -> (Value, Value) {
    let slot_ptr = alloc_stack_ptr(fl, 24 + plan.ser_buf_cap);
    let dst_base = fl
        .builder
        .ins()
        .iadd_imm_s(slot_ptr, i64::from(FLAT_DATA_OFF));
    let (zero, mf) = (
        fl.builder.ins().iconst(types::I64, 0),
        MachMemFlags::trusted(),
    );
    fl.builder.ins().store(mf, zero, dst_base, 0);
    fl.builder.ins().store(mf, zero, dst_base, 8);
    let end_pos =
        emit_encode_cursor_plan(fl, plan, src, dst_base, zero, plan.ser_buf_cap, slow_blk);
    if plan.fixed_bytes.is_some_and(|n| n <= SMALL_INLINE_CAP) {
        return emit_small_word_from_zeroed(fl, dst_base, end_pos, tag::SMALL_BYTES);
    }
    let wcond = wolaz_ok.then(|| fl.builder.ins().iconst(types::I8, 1));
    emit_finalize_flat_slot(
        fl,
        (slot_ptr, dst_base, end_pos),
        plan.ser_buf_cap,
        (tag::SMALL_BYTES, ObjTag::BytesBuf, false),
        wcond,
        fl.mctx.rt.const_bytes,
    )
}

fn emit_encode_cursor_plan<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &BinaryStructPlan,
    src: RecSource,
    dst_base: Value,
    mut pos: Value,
    buf_cap: usize,
    slow_blk: Block,
) -> Value {
    let by_slot = resolve_slots(fl, plan, src, slow_blk);
    let mut ints = vec![fl.builder.ins().iconst(types::I64, 0); plan.num_slots];
    let is_dyn = plan.fixed_bytes.is_none();
    for (idx, step) in plan.steps.iter().enumerate() {
        if is_dyn && plan.rem_guards[idx] > 0 {
            let need = fl
                .builder
                .ins()
                .iadd_imm_s(pos, plan.rem_guards[idx] as i64);
            let ok =
                fl.builder
                    .ins()
                    .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, need, buf_cap as i64);
            guard_step(&mut fl.builder, ok, slow_blk);
        }
        pos = emit_encode_step(
            fl,
            step,
            (dst_base, pos, buf_cap, is_dyn),
            &by_slot,
            &mut ints,
            slow_blk,
        );
    }
    pos
}

fn emit_encode_step<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    step: &BinStep,
    (dst_base, pos, buf_cap, is_dyn): (Value, Value, usize, bool),
    by_slot: &[RecSource],
    ints: &mut [Value],
    slow_blk: Block,
) -> Value {
    match step {
        BinStep::BytesLit(bytes, _) => {
            let dst = fl.builder.ins().iadd(dst_base, pos);
            emit_word_batched_lit_store(fl, dst, bytes);
            fl.builder.ins().iadd_imm_s(pos, bytes.len() as i64)
        }
        BinStep::Scalar(sc, endian, Some(s)) => {
            let (ord64, raw_i) =
                emit_encode_scalar_u64(fl, *sc, *endian, by_slot[*s].ssa_val(fl), slow_blk);
            ints[*s] = raw_i;
            let (w, dst) = (scalar_byte_len(*sc), fl.builder.ins().iadd(dst_base, pos));
            store_le_bytes(fl, dst, w, ord64);
            fl.builder.ins().iadd_imm_s(pos, w as i64)
        }
        BinStep::BitGroup(bw, lsb, fields) => {
            let ord64 = emit_encode_bit_group_u64(fl, (*bw, *lsb), fields, by_slot, ints, slow_blk);
            let dst = fl.builder.ins().iadd(dst_base, pos);
            store_le_bytes(fl, dst, *bw, ord64);
            fl.builder.ins().iadd_imm_s(pos, *bw as i64)
        }
        BinStep::Tagged(ts, arms, Some(s)) => {
            let (npos, ri) = emit_encode_tagged(
                fl,
                (dst_base, pos, buf_cap, is_dyn),
                ints[*ts],
                by_slot[*s].ssa_val(fl),
                arms,
                slow_blk,
            );
            ints[*s] = ri;
            npos
        }
        BinStep::LengthScalar(ls, sc, endian, Some(s)) => emit_encode_length_scalar(
            fl,
            (dst_base, pos, buf_cap),
            ints[*ls],
            by_slot[*s].ssa_val(fl),
            (*sc, *endian),
            slow_blk,
        ),
        BinStep::SubStruct(sub, cap) => {
            emit_encode_cursor_plan(fl, sub, by_slot[*cap], dst_base, pos, buf_cap, slow_blk)
        }
        _ => pos,
    }
}

fn emit_encode_tagged<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (dst_base, pos, buf_cap, need_bounds): (Value, Value, usize, bool),
    tag_val: Value,
    sv: SsaVal,
    arms: &[(i64, TaggedArm)],
    slow_blk: Block,
) -> (Value, Value) {
    let done = fl.builder.create_block();
    fl.builder.append_block_param(done, types::I64);
    fl.builder.append_block_param(done, types::I64);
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
            let ok = fl.builder.ins().icmp_imm_u(
                IntCC::UnsignedLessThanOrEqual,
                next_pos,
                buf_cap as i64,
            );
            guard_step(&mut fl.builder, ok, slow_blk);
        }
        let mut raw_i = fl.builder.ins().iconst(types::I64, 0);
        if let TaggedArm::Scalar(sc, endian) = arm {
            let dst = fl.builder.ins().iadd(dst_base, pos);
            let (ord64, ri) = emit_encode_scalar_u64(fl, *sc, *endian, sv, slow_blk);
            store_le_bytes(fl, dst, w, ord64);
            raw_i = ri;
        }
        fl.builder
            .ins()
            .jump(done, &[next_pos.into(), raw_i.into()]);
        fl.builder.switch_to_block(next_chk);
        fl.builder.seal_block(next_chk);
    }
    fl.builder.ins().jump(slow_blk, &[]);
    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
    let ps = fl.builder.block_params(done);
    (ps[0], ps[1])
}

fn emit_encode_length_scalar<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (dst_base, pos, buf_cap): (Value, Value, usize),
    expected_len: Value,
    sv: SsaVal,
    (sc, endian): (RtScalarType, RtEndian),
    slow_blk: Block,
) -> Value {
    let (at, ap) = box_to_word(&mut fl.builder, sv);
    let (b, mf) = (&mut fl.builder, MachMemFlags::trusted());
    for cond in [
        b.ins().icmp_imm_s(IntCC::Equal, at, tag::HEAP_PTR as i64),
        b.ins().icmp_imm_s(IntCC::NotEqual, ap, 0),
    ] {
        guard_step(b, cond, slow_blk);
    }
    let otag = b.ins().uload8(types::I64, mf, ap, FLAT_TAG_OFF);
    let (is_flat, is_arr) = (
        b.ins()
            .icmp_imm_s(IntCC::Equal, otag, ObjTag::FlatI64 as i64),
        b.ins().icmp_imm_s(IntCC::Equal, otag, ObjTag::Array as i64),
    );
    let tag_ok = b.ins().bor(is_flat, is_arr);
    guard_step(b, tag_ok, slow_blk);
    let alen = b.ins().uload32(mf, ap, FLAT_LEN_OFF);
    let len_ok = b.ins().icmp(IntCC::Equal, alen, expected_len);
    guard_step(b, len_ok, slow_blk);

    let (w, sh) = (scalar_byte_len(sc), scalar_byte_len(sc).trailing_zeros());
    let span = if sh == 0 {
        alen
    } else {
        b.ins().ishl_imm_u(alen, i64::from(sh))
    };
    let end_pos = b.ins().iadd(pos, span);
    let fits = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, end_pos, buf_cap as i64);
    guard_step(b, fits, slow_blk);

    let (dst_start, swap, z) = (
        b.ins().iadd(dst_base, pos),
        endian != RtEndian::Little,
        b.ins().iconst(types::I64, 0),
    );
    let (hdr, body, done) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_param(hdr, types::I64);
    b.ins().jump(hdr, &[z.into()]);
    b.switch_to_block(hdr);
    let idx = b.block_params(hdr)[0];
    let more = b.ins().icmp(IntCC::UnsignedLessThan, idx, alen);
    b.ins().brif(more, body, &[], done, &[]);
    b.switch_to_block(body);
    b.seal_block(body);
    let vp = emit_load_array_int_elem(fl, ap, idx, is_flat, slow_blk);
    let ord64 = emit_encode_int_u64(fl, sc, swap, vp, slow_blk);
    let d_off = if sh == 0 {
        idx
    } else {
        fl.builder.ins().ishl_imm_u(idx, i64::from(sh))
    };
    let dp = fl.builder.ins().iadd(dst_start, d_off);
    store_le_bytes(fl, dp, w, ord64);
    let next = fl.builder.ins().iadd_imm_s(idx, 1);
    fl.builder.ins().jump(hdr, &[next.into()]);
    fl.builder.seal_block(hdr);
    fl.builder.switch_to_block(done);
    fl.builder.seal_block(done);
    end_pos
}

fn emit_load_array_int_elem<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ap: Value,
    idx: Value,
    is_flat: Value,
    slow_blk: Block,
) -> Value {
    let (b, mf) = (&mut fl.builder, MachMemFlags::trusted());
    let (f_blk, a_blk, m_blk) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_param(m_blk, types::I64);
    b.ins().brif(is_flat, f_blk, &[], a_blk, &[]);
    b.switch_to_block(f_blk);
    b.seal_block(f_blk);
    let off8 = b.ins().ishl_imm_u(idx, 3);
    let fp = b.ins().iadd(ap, off8);
    let fv = b.ins().load(types::I64, mf, fp, FLAT_DATA_OFF);
    b.ins().jump(m_blk, &[fv.into()]);
    b.switch_to_block(a_blk);
    b.seal_block(a_blk);
    let off16 = b.ins().ishl_imm_u(idx, 4);
    let wp = b.ins().iadd(ap, off16);
    let et = b.ins().load(types::I64, mf, wp, FLAT_DATA_OFF);
    let ok = b.ins().icmp_imm_s(IntCC::Equal, et, tag::INT as i64);
    guard_step(b, ok, slow_blk);
    let ev = b.ins().load(types::I64, mf, wp, FLAT_DATA_OFF + 8);
    b.ins().jump(m_blk, &[ev.into()]);
    b.switch_to_block(m_blk);
    b.seal_block(m_blk);
    b.block_params(m_blk)[0]
}
