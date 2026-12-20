//! Shared scalar/integer/float/endianness decode and encode helpers for
//! constant binary `ZUG1` user-grammar lowering.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::user_grammar_rt::{RtEndian, RtScalarType};
use zed_rt::{CANON_NAN_BITS, tag};

use crate::abi_map::{SsaVal, box_to_word};
use crate::ssa_flat_vec::guard_step;
use crate::ssa_lower::FuncLowerCtx;

const F32_CANON_NAN: i64 = 0x7fc0_0000;

pub(super) fn emit_load_le_bytes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ptr: Value,
    width: usize,
) -> Value {
    let uf = MachMemFlags::new();
    match width {
        1 => fl.builder.ins().uload8(types::I64, uf, ptr, 0),
        2 => fl.builder.ins().uload16(types::I64, uf, ptr, 0),
        3 => {
            let (lo, hi) = (
                fl.builder.ins().uload16(types::I64, uf, ptr, 0),
                fl.builder.ins().uload8(types::I64, uf, ptr, 2),
            );
            let hi_sh = fl.builder.ins().ishl_imm_u(hi, 16);
            fl.builder.ins().bor(lo, hi_sh)
        }
        4 => fl.builder.ins().uload32(uf, ptr, 0),
        5..=7 => {
            let (lo, hi_ptr) = (
                fl.builder.ins().uload32(uf, ptr, 0),
                fl.builder.ins().iadd_imm_s(ptr, 4),
            );
            let hi = emit_load_le_bytes(fl, hi_ptr, width - 4);
            let hi_sh = fl.builder.ins().ishl_imm_u(hi, 32);
            fl.builder.ins().bor(lo, hi_sh)
        }
        _ => fl.builder.ins().load(types::I64, uf, ptr, 0),
    }
}

pub(super) fn emit_decode_scalar_from_raw<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    raw64: Value,
    sc: RtScalarType,
    endian: RtEndian,
    slow_blk: Block,
) -> (Value, Value) {
    let (swap, b) = (endian != RtEndian::Little, &mut fl.builder);
    let (t_u64, pay) = match sc {
        RtScalarType::U8 => (tag::INT, b.ins().band_imm_u(raw64, 0xFF)),
        RtScalarType::I8 => {
            let i8v = b.ins().ireduce(types::I8, raw64);
            (tag::INT, b.ins().sextend(types::I64, i8v))
        }
        RtScalarType::Bool => {
            let v = b.ins().band_imm_u(raw64, 0xFF);
            let ok = b.ins().icmp_imm_u(IntCC::UnsignedLessThanOrEqual, v, 1);
            guard_step(b, ok, slow_blk);
            (tag::BOOL, v)
        }
        RtScalarType::U16 | RtScalarType::I16 => {
            let raw = b.ins().ireduce(types::I16, raw64);
            let ord = if swap { b.ins().bswap(raw) } else { raw };
            (
                tag::INT,
                if sc == RtScalarType::U16 {
                    b.ins().uextend(types::I64, ord)
                } else {
                    b.ins().sextend(types::I64, ord)
                },
            )
        }
        RtScalarType::U32 | RtScalarType::I32 | RtScalarType::F32 => {
            let raw = b.ins().ireduce(types::I32, raw64);
            let ord = if swap { b.ins().bswap(raw) } else { raw };
            match sc {
                RtScalarType::U32 => (tag::INT, b.ins().uextend(types::I64, ord)),
                RtScalarType::I32 => (tag::INT, b.ins().sextend(types::I64, ord)),
                _ => {
                    let f32_v = b.ins().bitcast(types::F32, MachMemFlags::new(), ord);
                    let f64_v = b.ins().fpromote(types::F64, f32_v);
                    return emit_canon_f64_word(fl, f64_v);
                }
            }
        }
        RtScalarType::Int | RtScalarType::U64 | RtScalarType::I64 | RtScalarType::F64 => {
            let ord = if swap { b.ins().bswap(raw64) } else { raw64 };
            if sc == RtScalarType::F64 {
                let f = b.ins().bitcast(types::F64, MachMemFlags::new(), ord);
                return emit_canon_f64_word(fl, f);
            }
            if sc == RtScalarType::U64 {
                let fits = b.ins().icmp_imm_s(IntCC::SignedGreaterThanOrEqual, ord, 0);
                guard_step(b, fits, slow_blk);
            }
            (tag::INT, ord)
        }
    };
    (b.ins().iconst(types::I64, t_u64 as i64), pay)
}

pub(super) fn emit_canon_f64_word<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    f: Value,
) -> (Value, Value) {
    let b = &mut fl.builder;
    let (is_nan, raw_bits) = (
        b.ins().fcmp(FloatCC::Unordered, f, f),
        b.ins().bitcast(types::I64, MachMemFlags::new(), f),
    );
    let canon = b.ins().iconst(types::I64, CANON_NAN_BITS as i64);
    (
        b.ins().iconst(types::I64, tag::F64 as i64),
        b.ins().select(is_nan, canon, raw_bits),
    )
}

pub(super) fn store_le_bytes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    dst: Value,
    width: usize,
    ord64: Value,
) {
    let uf = MachMemFlags::new();
    match width {
        1 => {
            let v = fl.builder.ins().ireduce(types::I8, ord64);
            fl.builder.ins().store(uf, v, dst, 0);
        }
        2 => {
            let v = fl.builder.ins().ireduce(types::I16, ord64);
            fl.builder.ins().store(uf, v, dst, 0);
        }
        3 => {
            let (lo, hi64) = (
                fl.builder.ins().ireduce(types::I16, ord64),
                fl.builder.ins().ushr_imm_u(ord64, 16),
            );
            let hi = fl.builder.ins().ireduce(types::I8, hi64);
            fl.builder.ins().store(uf, lo, dst, 0);
            fl.builder.ins().store(uf, hi, dst, 2);
        }
        4 => {
            let v = fl.builder.ins().ireduce(types::I32, ord64);
            fl.builder.ins().store(uf, v, dst, 0);
        }
        5..=7 => {
            let lo = fl.builder.ins().ireduce(types::I32, ord64);
            fl.builder.ins().store(uf, lo, dst, 0);
            let (hi, dst_hi) = (
                fl.builder.ins().ushr_imm_u(ord64, 32),
                fl.builder.ins().iadd_imm_s(dst, 4),
            );
            store_le_bytes(fl, dst_hi, width - 4, hi);
        }
        _ => {
            fl.builder.ins().store(uf, ord64, dst, 0);
        }
    }
}

pub(super) fn guard_int_range<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vp: Value,
    bias: i64,
    max_u: i64,
    slow_blk: Block,
) {
    let b = &mut fl.builder;
    let chk = if bias == 0 {
        vp
    } else {
        b.ins().iadd_imm_s(vp, bias)
    };
    let ok = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, chk, max_u);
    guard_step(b, ok, slow_blk);
}

pub(super) fn unbox_checked_tag<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sv: SsaVal,
    want_tag: u64,
    slow_blk: Block,
) -> Value {
    let (vt, vp) = box_to_word(&mut fl.builder, sv);
    let ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, vt, want_tag as i64);
    guard_step(&mut fl.builder, ok, slow_blk);
    vp
}

pub(super) fn unbox_int_val<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sv: SsaVal,
    slow_blk: Block,
) -> Value {
    match sv {
        SsaVal::I64(i) => i,
        other => unbox_checked_tag(fl, other, tag::INT, slow_blk),
    }
}

pub(super) fn emit_encode_scalar_u64<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sc: RtScalarType,
    endian: RtEndian,
    sv: SsaVal,
    slow_blk: Block,
) -> (Value, Value) {
    let swap = endian != RtEndian::Little;
    match sc {
        RtScalarType::Bool => {
            let vp = match sv {
                SsaVal::Bool(b) => fl.builder.ins().uextend(types::I64, b),
                other => {
                    let vp = unbox_checked_tag(fl, other, tag::BOOL, slow_blk);
                    guard_int_range(fl, vp, 0, 1, slow_blk);
                    vp
                }
            };
            let bv = fl.builder.ins().band_imm_u(vp, 1);
            (bv, bv)
        }
        RtScalarType::F32 | RtScalarType::F64 => {
            let vp = match sv {
                SsaVal::F64(f) => fl.builder.ins().bitcast(types::I64, MachMemFlags::new(), f),
                other => unbox_checked_tag(fl, other, tag::F64, slow_blk),
            };
            (emit_encode_float_u64(fl, sc, swap, vp), vp)
        }
        _ => {
            let vp = unbox_int_val(fl, sv, slow_blk);
            (emit_encode_int_u64(fl, sc, swap, vp, slow_blk), vp)
        }
    }
}

pub(super) fn emit_encode_int_u64<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sc: RtScalarType,
    swap: bool,
    vp: Value,
    slow_blk: Block,
) -> Value {
    let spec = match sc {
        RtScalarType::U8 => Some((types::I8, 0, 0xFF)),
        RtScalarType::I8 => Some((types::I8, 128, 0xFF)),
        RtScalarType::U16 => Some((types::I16, 0, 0xFFFF)),
        RtScalarType::I16 => Some((types::I16, 32768, 0xFFFF)),
        RtScalarType::U32 => Some((types::I32, 0, i64::from(u32::MAX))),
        RtScalarType::I32 => Some((types::I32, 0x8000_0000, i64::from(u32::MAX))),
        _ => None,
    };
    if let Some((ty, bias, max_u)) = spec {
        guard_int_range(fl, vp, bias, max_u, slow_blk);
        if ty == types::I8 {
            return fl.builder.ins().band_imm_u(vp, 0xFF);
        }
        let raw = fl.builder.ins().ireduce(ty, vp);
        let ord = if swap {
            fl.builder.ins().bswap(raw)
        } else {
            raw
        };
        return fl.builder.ins().uextend(types::I64, ord);
    }
    if sc == RtScalarType::U64 {
        let ok = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, vp, 0);
        guard_step(&mut fl.builder, ok, slow_blk);
    }
    if swap { fl.builder.ins().bswap(vp) } else { vp }
}

pub(super) fn emit_encode_float_u64<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sc: RtScalarType,
    swap: bool,
    vp: Value,
) -> Value {
    let b = &mut fl.builder;
    let f64_v = b.ins().bitcast(types::F64, MachMemFlags::new(), vp);
    let is_nan = b.ins().fcmp(FloatCC::Unordered, f64_v, f64_v);
    if sc == RtScalarType::F32 {
        let f32_v = b.ins().fdemote(types::F32, f64_v);
        let (raw, nan_bits) = (
            b.ins().bitcast(types::I32, MachMemFlags::new(), f32_v),
            b.ins().iconst(types::I32, F32_CANON_NAN),
        );
        let bits = b.ins().select(is_nan, nan_bits, raw);
        let ord = if swap { b.ins().bswap(bits) } else { bits };
        b.ins().uextend(types::I64, ord)
    } else {
        let nan_bits = b.ins().iconst(types::I64, CANON_NAN_BITS as i64);
        let bits = b.ins().select(is_nan, nan_bits, vp);
        if swap { b.ins().bswap(bits) } else { bits }
    }
}
