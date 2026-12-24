//! Native Cranelift SSA lowering and JIT symbol registration for the 9 UMP-8
//! unique-owner `Bytes` builder and multi-byte LE primitives (`BytesWithCap`,
//! `BytesPush*`, `BytesAppendSlice`, `BytesSetAt`, `BytesShiftRange`, `BytesGet*`).
//!
//! When UMP certifies `StaticCard::Unique` on slot `0`, CoW checks are elided
//! (`cow_checks_elided += 1`) and lowered directly to the unique fast path
//! (dynamically audited when `ZED_RT_ASSERT_UNIQUE=1`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Type, Value, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{Linkage, Module};
use zed_rt::abi_bytes_mut::{
    zed_rt_bytes_append_slice_w, zed_rt_bytes_get_u32_le_w, zed_rt_bytes_get_u64_le_w,
    zed_rt_bytes_push_u32_le_w, zed_rt_bytes_push_u64_le_w, zed_rt_bytes_push_w,
    zed_rt_bytes_set_at_w, zed_rt_bytes_shift_range_w, zed_rt_bytes_with_cap_w,
};
use zed_zir::{NodeId, PrimOp, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_ext::ssa_ump_elide::should_elide_cow;

const I64: Type = types::I64;
const I32: Type = types::I32;
const WORD_RET: &[Type] = &[I64, I64];

/// Returns `true` iff `op` is one of the 9 UMP-8 `Bytes*` primitives.
#[inline]
#[must_use]
pub(crate) const fn is_bytes_mut_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::BytesWithCap
            | PrimOp::BytesPush
            | PrimOp::BytesPushU32Le
            | PrimOp::BytesPushU64Le
            | PrimOp::BytesAppendSlice
            | PrimOp::BytesSetAt
            | PrimOp::BytesShiftRange
            | PrimOp::BytesGetU32Le
            | PrimOp::BytesGetU64Le
    )
}

/// Registers all 9 UMP-8 `zed_rt_bytes_*_w` C-ABI symbols into a Cranelift [`JITBuilder`].
pub fn register_bytes_mut_rt_symbols(builder: &mut JITBuilder) {
    builder.symbol(
        "zed_rt_bytes_with_cap_w",
        zed_rt_bytes_with_cap_w as *const u8,
    );
    builder.symbol("zed_rt_bytes_push_w", zed_rt_bytes_push_w as *const u8);
    builder.symbol(
        "zed_rt_bytes_push_u32_le_w",
        zed_rt_bytes_push_u32_le_w as *const u8,
    );
    builder.symbol(
        "zed_rt_bytes_push_u64_le_w",
        zed_rt_bytes_push_u64_le_w as *const u8,
    );
    builder.symbol(
        "zed_rt_bytes_append_slice_w",
        zed_rt_bytes_append_slice_w as *const u8,
    );
    builder.symbol("zed_rt_bytes_set_at_w", zed_rt_bytes_set_at_w as *const u8);
    builder.symbol(
        "zed_rt_bytes_shift_range_w",
        zed_rt_bytes_shift_range_w as *const u8,
    );
    builder.symbol(
        "zed_rt_bytes_get_u32_le_w",
        zed_rt_bytes_get_u32_le_w as *const u8,
    );
    builder.symbol(
        "zed_rt_bytes_get_u64_le_w",
        zed_rt_bytes_get_u64_le_w as *const u8,
    );
}

fn sym_spec(op: PrimOp) -> (&'static str, usize, bool) {
    match op {
        PrimOp::BytesWithCap => ("zed_rt_bytes_with_cap_w", 1, false),
        PrimOp::BytesPush => ("zed_rt_bytes_push_w", 2, true),
        PrimOp::BytesPushU32Le => ("zed_rt_bytes_push_u32_le_w", 2, true),
        PrimOp::BytesPushU64Le => ("zed_rt_bytes_push_u64_le_w", 2, true),
        PrimOp::BytesAppendSlice => ("zed_rt_bytes_append_slice_w", 4, true),
        PrimOp::BytesSetAt => ("zed_rt_bytes_set_at_w", 3, true),
        PrimOp::BytesShiftRange => ("zed_rt_bytes_shift_range_w", 4, true),
        PrimOp::BytesGetU32Le => ("zed_rt_bytes_get_u32_le_w", 2, false),
        PrimOp::BytesGetU64Le => ("zed_rt_bytes_get_u64_le_w", 2, false),
        _ => ("zed_rt_bytes_with_cap_w", 1, false),
    }
}

fn box_input<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    idx: usize,
) -> (Value, Value) {
    let val = inputs.get(idx).map_or(SsaVal::Unit, |&vid| fl.val(vid));
    box_to_word(&mut fl.builder, val)
}

fn adapt_word_out(t: Value, p: Value, out_repr: ValRepr) -> SsaVal {
    match out_repr {
        ValRepr::UnboxedI64 => SsaVal::I64(p),
        ValRepr::UnboxedUnit => SsaVal::Unit,
        _ => SsaVal::Word(t, p),
    }
}

/// Lowers any of the 9 UMP-8 `Bytes*` primitives into Cranelift SSA, eliding
/// CoW branches whenever `should_elide_cow` certifies `StaticCard::Unique`.
///
/// # Errors
/// Returns [`CodegenError`] if Cranelift rejects the C-ABI symbol declaration.
pub(crate) fn emit_bytes_mut_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Result<SsaVal, CodegenError> {
    let (name, arity, has_unique) = sym_spec(op);
    let mut param_tys = Vec::with_capacity(1 + arity * 2 + 1 + usize::from(has_unique));
    param_tys.push(I64);
    for _ in 0..arity {
        param_tys.push(I64);
        param_tys.push(I64);
    }
    param_tys.push(I64);
    if has_unique {
        param_tys.push(I32);
    }
    let sig = make_sig(fl.mctx.clif, &param_tys, WORD_RET);
    let sym = fl.mctx.clif.declare_function(name, Linkage::Import, &sig)?;
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);

    let mut args = Vec::with_capacity(param_tys.len());
    args.push(fl.ctx_val);
    for idx in 0..arity {
        let (t, p) = box_input(fl, inputs, idx);
        args.push(t);
        args.push(p);
    }
    let atoms_packed =
        u64::from(fl.mctx.atoms.out_of_bounds) | (u64::from(fl.mctx.atoms.type_mismatch) << 32);
    args.push(fl.builder.ins().iconst(I64, atoms_packed as i64));
    if has_unique {
        let elide = should_elide_cow(fl, Some(nid), inputs.first().copied());
        if elide {
            fl.mctx.ext.ump.stats.cow_checks_elided += 1;
        }
        args.push(fl.builder.ins().iconst(I32, i64::from(elide)));
    }

    let call = fl.builder.ins().call(callee, &args);
    let res = fl.builder.inst_results(call);
    Ok(adapt_word_out(res[0], res[1], out_repr))
}

#[cfg(test)]
#[path = "ssa_bytes_mut_tests.rs"]
mod tests;
