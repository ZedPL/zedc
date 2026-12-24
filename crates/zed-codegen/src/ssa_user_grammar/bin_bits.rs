//! Packed MSB/LSB bitfield group decode and encode helpers for constant
//! binary `ZUG1` user-grammar lowering.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, Value, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_rt::user_grammar_rt::RtScalarType;

use super::bin_scalar::{guard_int_range, unbox_checked_tag, unbox_int_val};
use super::bin_ser::RecSource;
use super::plan::BitFieldSpec;
use crate::abi_map::SsaVal;
use crate::ssa_flat_vec::guard_step;
use crate::ssa_lower::FuncLowerCtx;

pub(super) fn emit_decode_bit_group<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    raw64: Value,
    (byte_width, lsb): (usize, bool),
    fields: &[BitFieldSpec],
    slots: &mut [(Value, Value)],
    ints: &mut [Value],
    slow_blk: Block,
) {
    let bit_word = if lsb {
        raw64
    } else if byte_width == 1 {
        fl.builder.ins().band_imm_u(raw64, 0xFF)
    } else {
        let (sw, sh) = (fl.builder.ins().bswap(raw64), (8 * (8 - byte_width)) as i64);
        if sh == 0 {
            sw
        } else {
            fl.builder.ins().ushr_imm_u(sw, sh)
        }
    };
    let tot_bits = (byte_width * 8) as u8;
    for spec in fields {
        let sh = if lsb {
            spec.start_bit
        } else {
            tot_bits - spec.start_bit - spec.bits
        };
        let shifted = if sh == 0 {
            bit_word
        } else {
            fl.builder.ins().ushr_imm_u(bit_word, i64::from(sh))
        };
        let acc = if spec.bits == 64 {
            shifted
        } else {
            fl.builder
                .ins()
                .band_imm_u(shifted, ((1u64 << spec.bits) - 1) as i64)
        };
        let (t_u64, vp) = match spec.scalar {
            RtScalarType::Bool => {
                let nz = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, acc, 0);
                (tag::BOOL, fl.builder.ins().uextend(types::I64, nz))
            }
            RtScalarType::I8 | RtScalarType::I16 | RtScalarType::I32 | RtScalarType::I64 => {
                let s = if spec.bits == 64 {
                    acc
                } else {
                    let s_sh = i64::from(64 - spec.bits);
                    let up = fl.builder.ins().ishl_imm_u(acc, s_sh);
                    fl.builder.ins().sshr_imm_u(up, s_sh)
                };
                (tag::INT, s)
            }
            _ => {
                if spec.bits == 64 {
                    let fits = fl
                        .builder
                        .ins()
                        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, acc, 0);
                    guard_step(&mut fl.builder, fits, slow_blk);
                }
                (tag::INT, acc)
            }
        };
        if let Some(s) = spec.capture_slot {
            slots[s] = (fl.builder.ins().iconst(types::I64, t_u64 as i64), vp);
            ints[s] = vp;
        }
    }
}

pub(super) fn emit_encode_bit_group_u64<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (byte_width, lsb): (usize, bool),
    fields: &[BitFieldSpec],
    by_slot: &[RecSource],
    ints: &mut [Value],
    slow_blk: Block,
) -> Value {
    let (mut bit_word, tot_bits) = (
        fl.builder.ins().iconst(types::I64, 0),
        (byte_width * 8) as u8,
    );
    for spec in fields {
        let Some(s) = spec.capture_slot else { continue };
        let sv = by_slot[s].ssa_val(fl);
        let raw = match spec.scalar {
            RtScalarType::Bool => {
                let vp = match sv {
                    SsaVal::Bool(b) => fl.builder.ins().uextend(types::I64, b),
                    other => {
                        let vp = unbox_checked_tag(fl, other, tag::BOOL, slow_blk);
                        guard_int_range(fl, vp, 0, 1, slow_blk);
                        vp
                    }
                };
                fl.builder.ins().band_imm_u(vp, 1)
            }
            RtScalarType::I8 | RtScalarType::I16 | RtScalarType::I32 | RtScalarType::I64 => {
                let vp = unbox_int_val(fl, sv, slow_blk);
                ints[s] = vp;
                if spec.bits < 64 {
                    let max_u = ((1u64 << spec.bits) - 1) as i64;
                    guard_int_range(fl, vp, 1i64 << (spec.bits - 1), max_u, slow_blk);
                    fl.builder.ins().band_imm_u(vp, max_u)
                } else {
                    vp
                }
            }
            _ => {
                let vp = unbox_int_val(fl, sv, slow_blk);
                ints[s] = vp;
                if spec.bits < 63 {
                    guard_int_range(fl, vp, 0, (1i64 << spec.bits) - 1, slow_blk);
                } else {
                    let ok = fl
                        .builder
                        .ins()
                        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, vp, 0);
                    guard_step(&mut fl.builder, ok, slow_blk);
                }
                vp
            }
        };
        let sh = if lsb {
            spec.start_bit
        } else {
            tot_bits - spec.start_bit - spec.bits
        };
        let placed = if sh == 0 {
            raw
        } else {
            fl.builder.ins().ishl_imm_u(raw, i64::from(sh))
        };
        bit_word = fl.builder.ins().bor(bit_word, placed);
    }
    if !lsb && byte_width > 1 {
        let (sw, sh) = (
            fl.builder.ins().bswap(bit_word),
            (8 * (8 - byte_width)) as i64,
        );
        if sh == 0 {
            sw
        } else {
            fl.builder.ins().ushr_imm_u(sw, sh)
        }
    } else {
        bit_word
    }
}
