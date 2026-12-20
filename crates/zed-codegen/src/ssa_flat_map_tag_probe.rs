//! Inline 8-slot SWAR tag-window + home-overflow-mark probe loop and empty-home insert
//! for [`ObjTag::FlatMap`] (`tag = 22`, `87.5%` load factor).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use zed_rt::map_tag_window::{GROUP_OVERFLOW_BIT, SWAR_HI_BITS, SWAR_LO_BITS, SWAR_TAG_MASK};
use zed_rt::tag;

use crate::ssa_flat_map::{
    SLOT_HASH_OFF, SLOT_KEY_PAY_OFF, SLOT_KEY_TAG_OFF, SLOT_SIZE_I64, SLOT_VAL_PAY_OFF,
    SLOT_VAL_TAG_OFF,
};
use crate::ssa_flat_vec::{FLAT_DATA_OFF, FLAT_LEN_OFF, guard_step};

/// Outcome blocks of an inline SWAR tag-window probe over a live non-empty `ObjTag::FlatMap`.
pub(crate) struct ProbeBlocks {
    /// Reached on exact `(hash, key.tag, key.payload)` match; param 0 = `slot_ptr: I64`.
    pub(crate) hit_blk: Block,
    /// Reached on confirmed miss; params = `(miss_group: I64, miss_ctrl_word: I64)`.
    pub(crate) empty_blk: Block,
    /// Home group index (`hash & ((cap >> 3) - 1)`).
    pub(crate) start_g: Value,
    /// Base pointer of `[FlatMapSlot; cap]`.
    pub(crate) slots_base: Value,
    /// Base pointer of `[u64; cap / 8]` control words.
    pub(crate) ctrl_base: Value,
    /// Non-zero 7-bit tag (`1..=127`) for `hash`.
    pub(crate) h2: Value,
}

fn emit_swar_match(b: &mut FunctionBuilder<'_>, word: Value, target_broadcast: Value) -> Value {
    let tag_mask = b.ins().iconst(types::I64, SWAR_TAG_MASK as i64);
    let lo_bits = b.ins().iconst(types::I64, SWAR_LO_BITS as i64);
    let hi_bits = b.ins().iconst(types::I64, SWAR_HI_BITS as i64);
    let tags = b.ins().band(word, tag_mask);
    let x = b.ins().bxor(tags, target_broadcast);
    let xm1 = b.ins().isub(x, lo_bits);
    let not_x = b.ins().bnot(x);
    let m0 = b.ins().band(xm1, not_x);
    b.ins().band(m0, hi_bits)
}

fn emit_h2_tag(b: &mut FunctionBuilder<'_>, hash: Value) -> Value {
    let shifted = b.ins().ushr_imm_u(hash, 57);
    let raw = b.ins().band_imm_u(shifted, 0x7F);
    let is_zero = b.ins().icmp_imm_s(IntCC::Equal, raw, 0);
    let one = b.ins().iconst(types::I64, 1);
    b.ins().select(is_zero, one, raw)
}

#[expect(
    clippy::too_many_arguments,
    reason = "inner SWAR matching-lane verification loop shares probe block targets"
)]
fn emit_probe_lane_loop(
    b: &mut FunctionBuilder<'_>,
    mf: MachMemFlags,
    slots_base: Value,
    g: Value,
    hash: Value,
    (kt, kp): (Value, Value),
    lane_blk: Block,
    hit_blk: Block,
    grp_done_blk: Block,
    slow_blk: Block,
) {
    let [check_lane_blk, key_eq_blk, collision_blk, next_lane_blk] =
        std::array::from_fn(|_| b.create_block());
    b.append_block_param(key_eq_blk, types::I64);

    b.switch_to_block(lane_blk);
    let cur_mask = b.block_params(lane_blk)[0];
    let cur_word = b.block_params(lane_blk)[1];
    let has_match = b.ins().icmp_imm_s(IntCC::NotEqual, cur_mask, 0);
    b.ins().brif(
        has_match,
        check_lane_blk,
        &[],
        grp_done_blk,
        &[BlockArg::Value(cur_word)],
    );

    b.switch_to_block(check_lane_blk);
    b.seal_block(check_lane_blk);
    let tz = b.ins().ctz(cur_mask);
    let lane = b.ins().ushr_imm_u(tz, 3);
    let g_slots = b.ins().ishl_imm_u(g, 3);
    let slot_idx = b.ins().iadd(g_slots, lane);
    let slot_off = b.ins().imul_imm_u(slot_idx, SLOT_SIZE_I64);
    let slot_ptr = b.ins().iadd(slots_base, slot_off);
    let s_hash = b.ins().load(types::I64, mf, slot_ptr, SLOT_HASH_OFF);
    let h_eq = b.ins().icmp(IntCC::Equal, s_hash, hash);
    b.ins().brif(
        h_eq,
        key_eq_blk,
        &[BlockArg::Value(slot_ptr)],
        next_lane_blk,
        &[],
    );

    b.switch_to_block(key_eq_blk);
    b.seal_block(key_eq_blk);
    let eq_ptr = b.block_params(key_eq_blk)[0];
    let s_kt = b.ins().load(types::I64, mf, eq_ptr, SLOT_KEY_TAG_OFF);
    let s_kp = b.ins().load(types::I64, mf, eq_ptr, SLOT_KEY_PAY_OFF);
    let kt_eq = b.ins().icmp(IntCC::Equal, s_kt, kt);
    let kp_eq = b.ins().icmp(IntCC::Equal, s_kp, kp);
    let both_eq = b.ins().band(kt_eq, kp_eq);
    b.ins().brif(
        both_eq,
        hit_blk,
        &[BlockArg::Value(eq_ptr)],
        collision_blk,
        &[],
    );

    b.switch_to_block(collision_blk);
    b.seal_block(collision_blk);
    let is_heap_key = b.ins().icmp_imm_s(IntCC::Equal, s_kt, tag::HEAP_PTR as i64);
    b.ins().brif(is_heap_key, slow_blk, &[], next_lane_blk, &[]);

    b.switch_to_block(next_lane_blk);
    b.seal_block(next_lane_blk);
    let mask_m1 = b.ins().iadd_imm_s(cur_mask, -1);
    let next_mask = b.ins().band(cur_mask, mask_m1);
    b.ins().jump(
        lane_blk,
        &[BlockArg::Value(next_mask), BlockArg::Value(cur_word)],
    );
    b.seal_block(lane_blk);
}

fn emit_probe_group_advance(
    b: &mut FunctionBuilder<'_>,
    (g, steps_left, g_mask): (Value, Value, Value),
    (grp_blk, grp_done_blk, next_grp_blk, empty_blk): (Block, Block, Block, Block),
) {
    b.switch_to_block(grp_done_blk);
    b.seal_block(grp_done_blk);
    let done_word = b.block_params(grp_done_blk)[0];
    let ovf = b.ins().band_imm_u(done_word, GROUP_OVERFLOW_BIT as i64);
    let no_ovf = b.ins().icmp_imm_s(IntCC::Equal, ovf, 0);
    b.ins().brif(
        no_ovf,
        empty_blk,
        &[BlockArg::Value(g), BlockArg::Value(done_word)],
        next_grp_blk,
        &[],
    );
    b.switch_to_block(next_grp_blk);
    b.seal_block(next_grp_blk);
    let rem = b.ins().iadd_imm_s(steps_left, -1);
    let exhausted = b.ins().icmp_imm_s(IntCC::Equal, rem, 0);
    let g_plus_1 = b.ins().iadd_imm_s(g, 1);
    let next_g = b.ins().band(g_plus_1, g_mask);
    b.ins().brif(
        exhausted,
        empty_blk,
        &[BlockArg::Value(g), BlockArg::Value(done_word)],
        grp_blk,
        &[BlockArg::Value(next_g), BlockArg::Value(rem)],
    );
    b.seal_block(grp_blk);
}

/// Emits an inline 8-slot SWAR tag-window probe loop starting at `hash & ((cap >> 3) - 1)`.
pub(crate) fn emit_probe_flat_map_loop(
    b: &mut FunctionBuilder<'_>,
    mf: MachMemFlags,
    mp: Value,
    cap: Value,
    hash: Value,
    (kt, kp): (Value, Value),
    slow_blk: Block,
) -> ProbeBlocks {
    let slots_base = b.ins().iadd_imm_s(mp, i64::from(FLAT_DATA_OFF));
    let cap_bytes = b.ins().imul_imm_u(cap, SLOT_SIZE_I64);
    let ctrl_base = b.ins().iadd(slots_base, cap_bytes);
    let num_groups = b.ins().ushr_imm_u(cap, 3);
    let g_mask = b.ins().iadd_imm_s(num_groups, -1);
    let start_g = b.ins().band(hash, g_mask);
    let h2 = emit_h2_tag(b, hash);
    let h2_bcast = b.ins().imul_imm_u(h2, SWAR_LO_BITS as i64);

    let [
        grp_blk,
        lane_blk,
        grp_done_blk,
        next_grp_blk,
        hit_blk,
        empty_blk,
    ] = std::array::from_fn(|_| b.create_block());
    for blk in [grp_blk, lane_blk, empty_blk] {
        b.append_block_param(blk, types::I64);
        b.append_block_param(blk, types::I64);
    }
    b.append_block_param(hit_blk, types::I64);
    b.append_block_param(grp_done_blk, types::I64);

    b.ins().jump(
        grp_blk,
        &[BlockArg::Value(start_g), BlockArg::Value(num_groups)],
    );

    b.switch_to_block(grp_blk);
    let g = b.block_params(grp_blk)[0];
    let steps_left = b.block_params(grp_blk)[1];
    let ctrl_off = b.ins().ishl_imm_u(g, 3);
    let ctrl_ptr = b.ins().iadd(ctrl_base, ctrl_off);
    let word = b.ins().load(types::I64, mf, ctrl_ptr, 0);
    let init_mask = emit_swar_match(b, word, h2_bcast);
    b.ins().jump(
        lane_blk,
        &[BlockArg::Value(init_mask), BlockArg::Value(word)],
    );

    emit_probe_lane_loop(
        b,
        mf,
        slots_base,
        g,
        hash,
        (kt, kp),
        lane_blk,
        hit_blk,
        grp_done_blk,
        slow_blk,
    );

    emit_probe_group_advance(
        b,
        (g, steps_left, g_mask),
        (grp_blk, grp_done_blk, next_grp_blk, empty_blk),
    );

    ProbeBlocks {
        hit_blk,
        empty_blk,
        start_g,
        slots_base,
        ctrl_base,
        h2,
    }
}

/// Emits an inline empty-home insert into a non-overflowed home group at `<= 87.5%` load.
#[expect(
    clippy::too_many_arguments,
    reason = "inline empty-home FlatMap insert writes slot, tag byte, and header len"
)]
pub(crate) fn emit_set_empty_home_insert(
    b: &mut FunctionBuilder<'_>,
    mf: MachMemFlags,
    (mt, mp): (Value, Value),
    cap: Value,
    hash: Value,
    (kt, kp): (Value, Value),
    (vt, vp): (Value, Value),
    probe: &ProbeBlocks,
    slow_blk: Block,
    merge_blk: Block,
) {
    b.switch_to_block(probe.empty_blk);
    b.seal_block(probe.empty_blk);
    let miss_g = b.block_params(probe.empty_blk)[0];
    let miss_word = b.block_params(probe.empty_blk)[1];
    let is_home = b.ins().icmp(IntCC::Equal, miss_g, probe.start_g);
    let ovf = b.ins().band_imm_u(miss_word, GROUP_OVERFLOW_BIT as i64);
    let no_ovf = b.ins().icmp_imm_s(IntCC::Equal, ovf, 0);
    let zero = b.ins().iconst(types::I64, 0);
    let empty_mask = emit_swar_match(b, miss_word, zero);
    let has_empty = b.ins().icmp_imm_s(IntCC::NotEqual, empty_mask, 0);
    let len = b.ins().uload32(mf, mp, FLAT_LEN_OFF);
    let next_len = b.ins().iadd_imm_s(len, 1);
    let cap_eighth = b.ins().ushr_imm_u(cap, 3);
    let max_len = b.ins().isub(cap, cap_eighth);
    let fits = b
        .ins()
        .icmp(IntCC::UnsignedLessThanOrEqual, next_len, max_len);
    let ok0 = b.ins().band(is_home, no_ovf);
    let ok1 = b.ins().band(has_empty, fits);
    let can_insert = b.ins().band(ok0, ok1);
    guard_step(b, can_insert, slow_blk);

    let tz = b.ins().ctz(empty_mask);
    let lane = b.ins().ushr_imm_u(tz, 3);
    let g_slots = b.ins().ishl_imm_u(probe.start_g, 3);
    let slot_idx = b.ins().iadd(g_slots, lane);
    let slot_off = b.ins().imul_imm_u(slot_idx, SLOT_SIZE_I64);
    let slot_ptr = b.ins().iadd(probe.slots_base, slot_off);
    b.ins().store(mf, hash, slot_ptr, SLOT_HASH_OFF);
    b.ins().store(mf, kt, slot_ptr, SLOT_KEY_TAG_OFF);
    b.ins().store(mf, kp, slot_ptr, SLOT_KEY_PAY_OFF);
    b.ins().store(mf, vt, slot_ptr, SLOT_VAL_TAG_OFF);
    b.ins().store(mf, vp, slot_ptr, SLOT_VAL_PAY_OFF);

    let bit_shift = b.ins().ishl_imm_u(lane, 3);
    let tag_shifted = b.ins().ishl(probe.h2, bit_shift);
    let new_word = b.ins().bor(miss_word, tag_shifted);
    let ctrl_off = b.ins().ishl_imm_u(probe.start_g, 3);
    let ctrl_ptr = b.ins().iadd(probe.ctrl_base, ctrl_off);
    b.ins().store(mf, new_word, ctrl_ptr, 0);
    b.ins().istore32(mf, next_len, mp, FLAT_LEN_OFF);
    b.ins()
        .jump(merge_blk, &[BlockArg::Value(mt), BlockArg::Value(mp)]);
}
