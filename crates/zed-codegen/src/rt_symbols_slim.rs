//! Cranelift symbol declarations, JIT registration, and sound ZIR-type-guided
//! callee selection for the split and single-failure pure binary primitive
//! C-ABI shims (`Wave S2` + `perf/rt-archive-tiny-elf-prune`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::types;
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_zir::{PrimOp, ValueId, ZirModule, ZirType};

use crate::CodegenError;
use crate::abi_map::make_sig;
use crate::rt_arith_slim::pure::{
    zed_jit_prim_bool_bin_pure, zed_jit_prim_f64_bin_pure, zed_jit_prim_f64_eq_pure,
    zed_jit_prim_f64_ord_pure, zed_jit_prim_int_addsub_pure, zed_jit_prim_int_bit_pure,
    zed_jit_prim_int_divmod_pure, zed_jit_prim_int_eq_pure, zed_jit_prim_int_mul_pure,
    zed_jit_prim_int_ord_pure, zed_jit_prim_int_pow_pure, zed_jit_prim_str_concat_pure,
    zed_jit_prim_str_eq_pure,
};
use crate::rt_arith_slim::{
    zed_jit_prim_bool_bin, zed_jit_prim_eq, zed_jit_prim_f64_bin, zed_jit_prim_f64_ord,
    zed_jit_prim_int_addsub, zed_jit_prim_int_bit, zed_jit_prim_int_divmod, zed_jit_prim_int_mul,
    zed_jit_prim_int_ord, zed_jit_prim_int_pow, zed_jit_prim_ord, zed_jit_prim_str_concat,
};
use crate::rt_symbols::RtSymbols;

/// Cranelift function IDs for the split and pure binary primitive C-ABI shims.
#[derive(Clone, Copy, Debug)]
pub struct SlimPrimRtSymbols {
    /// `zed_jit_prim_str_concat(ctx, op, atoms, a, b) -> Word`
    pub str_concat: ClifFuncId,
    /// `zed_jit_prim_int_addsub(ctx, op, atoms, a, b) -> Word`
    pub int_addsub: ClifFuncId,
    /// `zed_jit_prim_int_mul(ctx, op, atoms, a, b) -> Word`
    pub int_mul: ClifFuncId,
    /// `zed_jit_prim_int_divmod(ctx, op, atoms, a, b) -> Word`
    pub int_divmod: ClifFuncId,
    /// `zed_jit_prim_int_bit(ctx, op, atoms, a, b) -> Word`
    pub int_bit: ClifFuncId,
    /// `zed_jit_prim_int_pow(ctx, op, atoms, a, b) -> Word`
    pub int_pow: ClifFuncId,
    /// `zed_jit_prim_f64_bin(ctx, op, atoms, a, b) -> Word`
    pub f64_bin: ClifFuncId,
    /// `zed_jit_prim_bool_bin(ctx, op, atoms, a, b) -> Word`
    pub bool_bin: ClifFuncId,
    /// `zed_jit_prim_eq(ctx, op, atoms, a, b) -> Word`
    pub eq: ClifFuncId,
    /// `zed_jit_prim_ord(ctx, op, atoms, a, b) -> Word`
    pub ord: ClifFuncId,
    /// `zed_jit_prim_int_ord(ctx, op, atoms, a, b) -> Word`
    pub int_ord: ClifFuncId,
    /// `zed_jit_prim_f64_ord(ctx, op, atoms, a, b) -> Word`
    pub f64_ord: ClifFuncId,
    /// `zed_jit_prim_str_concat_pure(ctx, op, atoms, a, b) -> Word`
    pub str_concat_pure: ClifFuncId,
    /// `zed_jit_prim_int_addsub_pure(ctx, op, atoms, a, b) -> Word`
    pub int_addsub_pure: ClifFuncId,
    /// `zed_jit_prim_int_mul_pure(ctx, op, atoms, a, b) -> Word`
    pub int_mul_pure: ClifFuncId,
    /// `zed_jit_prim_int_divmod_pure(ctx, op, atoms, a, b) -> Word`
    pub int_divmod_pure: ClifFuncId,
    /// `zed_jit_prim_int_bit_pure(ctx, op, atoms, a, b) -> Word`
    pub int_bit_pure: ClifFuncId,
    /// `zed_jit_prim_int_pow_pure(ctx, op, atoms, a, b) -> Word`
    pub int_pow_pure: ClifFuncId,
    /// `zed_jit_prim_int_ord_pure(ctx, op, atoms, a, b) -> Word`
    pub int_ord_pure: ClifFuncId,
    /// `zed_jit_prim_int_eq_pure(ctx, op, atoms, a, b) -> Word`
    pub int_eq_pure: ClifFuncId,
    /// `zed_jit_prim_f64_bin_pure(ctx, op, atoms, a, b) -> Word`
    pub f64_bin_pure: ClifFuncId,
    /// `zed_jit_prim_f64_ord_pure(ctx, op, atoms, a, b) -> Word`
    pub f64_ord_pure: ClifFuncId,
    /// `zed_jit_prim_f64_eq_pure(ctx, op, atoms, a, b) -> Word`
    pub f64_eq_pure: ClifFuncId,
    /// `zed_jit_prim_bool_bin_pure(ctx, op, atoms, a, b) -> Word`
    pub bool_bin_pure: ClifFuncId,
    /// `zed_jit_prim_str_eq_pure(ctx, op, atoms, a, b) -> Word`
    pub str_eq_pure: ClifFuncId,
}

const SLIM_BIN_PARAMS: &[types::Type] = &[
    types::I64,
    types::I32,
    types::I64,
    types::I64,
    types::I64,
    types::I64,
    types::I64,
];
const WORD_RET: &[types::Type] = &[types::I64, types::I64];

/// Registers all split and pure binary primitive shims on `builder` for JIT execution.
pub(crate) fn register_slim_prim_rt_symbols(builder: &mut JITBuilder) {
    let syms: &[(&str, *const u8)] = &[
        (
            "zed_jit_prim_str_concat",
            zed_jit_prim_str_concat as *const u8,
        ),
        (
            "zed_jit_prim_int_addsub",
            zed_jit_prim_int_addsub as *const u8,
        ),
        ("zed_jit_prim_int_mul", zed_jit_prim_int_mul as *const u8),
        (
            "zed_jit_prim_int_divmod",
            zed_jit_prim_int_divmod as *const u8,
        ),
        ("zed_jit_prim_int_bit", zed_jit_prim_int_bit as *const u8),
        ("zed_jit_prim_int_pow", zed_jit_prim_int_pow as *const u8),
        ("zed_jit_prim_f64_bin", zed_jit_prim_f64_bin as *const u8),
        ("zed_jit_prim_bool_bin", zed_jit_prim_bool_bin as *const u8),
        ("zed_jit_prim_eq", zed_jit_prim_eq as *const u8),
        ("zed_jit_prim_ord", zed_jit_prim_ord as *const u8),
        ("zed_jit_prim_int_ord", zed_jit_prim_int_ord as *const u8),
        ("zed_jit_prim_f64_ord", zed_jit_prim_f64_ord as *const u8),
        (
            "zed_jit_prim_str_concat_pure",
            zed_jit_prim_str_concat_pure as *const u8,
        ),
        (
            "zed_jit_prim_int_addsub_pure",
            zed_jit_prim_int_addsub_pure as *const u8,
        ),
        (
            "zed_jit_prim_int_mul_pure",
            zed_jit_prim_int_mul_pure as *const u8,
        ),
        (
            "zed_jit_prim_int_divmod_pure",
            zed_jit_prim_int_divmod_pure as *const u8,
        ),
        (
            "zed_jit_prim_int_bit_pure",
            zed_jit_prim_int_bit_pure as *const u8,
        ),
        (
            "zed_jit_prim_int_pow_pure",
            zed_jit_prim_int_pow_pure as *const u8,
        ),
        (
            "zed_jit_prim_int_ord_pure",
            zed_jit_prim_int_ord_pure as *const u8,
        ),
        (
            "zed_jit_prim_int_eq_pure",
            zed_jit_prim_int_eq_pure as *const u8,
        ),
        (
            "zed_jit_prim_f64_bin_pure",
            zed_jit_prim_f64_bin_pure as *const u8,
        ),
        (
            "zed_jit_prim_f64_ord_pure",
            zed_jit_prim_f64_ord_pure as *const u8,
        ),
        (
            "zed_jit_prim_f64_eq_pure",
            zed_jit_prim_f64_eq_pure as *const u8,
        ),
        (
            "zed_jit_prim_bool_bin_pure",
            zed_jit_prim_bool_bin_pure as *const u8,
        ),
        (
            "zed_jit_prim_str_eq_pure",
            zed_jit_prim_str_eq_pure as *const u8,
        ),
    ];
    for &(name, ptr) in syms {
        builder.symbol(name, ptr);
    }
}

/// Declares all split and pure binary primitive shims in `module`.
pub(crate) fn declare_slim_prim_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<SlimPrimRtSymbols, CodegenError> {
    let sig = make_sig(module, SLIM_BIN_PARAMS, WORD_RET);
    let mut decl = |name: &str| -> Result<ClifFuncId, CodegenError> {
        Ok(module.declare_function(name, Linkage::Import, &sig)?)
    };
    Ok(SlimPrimRtSymbols {
        str_concat: decl("zed_jit_prim_str_concat")?,
        int_addsub: decl("zed_jit_prim_int_addsub")?,
        int_mul: decl("zed_jit_prim_int_mul")?,
        int_divmod: decl("zed_jit_prim_int_divmod")?,
        int_bit: decl("zed_jit_prim_int_bit")?,
        int_pow: decl("zed_jit_prim_int_pow")?,
        f64_bin: decl("zed_jit_prim_f64_bin")?,
        bool_bin: decl("zed_jit_prim_bool_bin")?,
        eq: decl("zed_jit_prim_eq")?,
        ord: decl("zed_jit_prim_ord")?,
        int_ord: decl("zed_jit_prim_int_ord")?,
        f64_ord: decl("zed_jit_prim_f64_ord")?,
        str_concat_pure: decl("zed_jit_prim_str_concat_pure")?,
        int_addsub_pure: decl("zed_jit_prim_int_addsub_pure")?,
        int_mul_pure: decl("zed_jit_prim_int_mul_pure")?,
        int_divmod_pure: decl("zed_jit_prim_int_divmod_pure")?,
        int_bit_pure: decl("zed_jit_prim_int_bit_pure")?,
        int_pow_pure: decl("zed_jit_prim_int_pow_pure")?,
        int_ord_pure: decl("zed_jit_prim_int_ord_pure")?,
        int_eq_pure: decl("zed_jit_prim_int_eq_pure")?,
        f64_bin_pure: decl("zed_jit_prim_f64_bin_pure")?,
        f64_ord_pure: decl("zed_jit_prim_f64_ord_pure")?,
        f64_eq_pure: decl("zed_jit_prim_f64_eq_pure")?,
        bool_bin_pure: decl("zed_jit_prim_bool_bin_pure")?,
        str_eq_pure: decl("zed_jit_prim_str_eq_pure")?,
    })
}

fn zir_type_only_matches(ty: &ZirType, pred: &impl Fn(&ZirType) -> bool) -> bool {
    if pred(ty) || matches!(ty, ZirType::Atom(_)) {
        return true;
    }
    match ty {
        ZirType::Union(alts) => {
            !alts.is_empty() && alts.iter().all(|a| zir_type_only_matches(a, pred))
        }
        _ => false,
    }
}

fn zir_type_strictly_matches(ty: &ZirType, pred: &impl Fn(&ZirType) -> bool) -> bool {
    if pred(ty) {
        return true;
    }
    match ty {
        ZirType::Union(alts) => {
            !alts.is_empty() && alts.iter().all(|a| zir_type_strictly_matches(a, pred))
        }
        _ => false,
    }
}

fn zir_type_has_atom(ty: &ZirType) -> bool {
    match ty {
        ZirType::Atom(_) => true,
        ZirType::Union(alts) => alts.iter().any(zir_type_has_atom),
        _ => false,
    }
}

fn inputs_only_kind(zir: &ZirModule, inputs: &[ValueId], pred: impl Fn(&ZirType) -> bool) -> bool {
    inputs.len() == 2
        && inputs.iter().all(|&v| {
            zir.edge_fact(v)
                .is_some_and(|f| zir_type_only_matches(&f.ty, &pred))
        })
}

fn inputs_strictly_kind(
    zir: &ZirModule,
    inputs: &[ValueId],
    pred: impl Fn(&ZirType) -> bool,
) -> bool {
    inputs.len() == 2
        && inputs.iter().all(|&v| {
            zir.edge_fact(v)
                .is_some_and(|f| zir_type_strictly_matches(&f.ty, &pred))
        })
}

fn both_operands_may_be_atom(zir: &ZirModule, inputs: &[ValueId]) -> bool {
    inputs.len() == 2
        && inputs
            .iter()
            .all(|&v| zir.edge_fact(v).is_none_or(|f| zir_type_has_atom(&f.ty)))
}

/// Returns `true` when `op == PrimOp::Add` on two operands statically typed as
/// `Utf8String` (or unions of `Utf8String` with failure atoms).
#[must_use]
pub(crate) fn is_known_str_concat(zir: &ZirModule, op: PrimOp, inputs: &[ValueId]) -> bool {
    op == PrimOp::Add && inputs_only_kind(zir, inputs, |t| matches!(t, ZirType::Str))
}

/// Returns `true` when both operands are statically typed as `Int` (or unions
/// of `Int` with failure atoms), excluding `F64`/`F32`/`Rat`/`Utf8String`/`Any`.
#[must_use]
pub(crate) fn is_known_int_binop(zir: &ZirModule, inputs: &[ValueId]) -> bool {
    inputs_only_kind(zir, inputs, |t| matches!(t, ZirType::Int))
}

/// Returns `true` when both operands are statically typed as `F64`/`F32` (or
/// unions with failure atoms).
#[must_use]
pub(crate) fn is_known_float_binop(zir: &ZirModule, inputs: &[ValueId]) -> bool {
    inputs_only_kind(zir, inputs, |t| matches!(t, ZirType::F64 | ZirType::F32))
}

/// Returns `true` when both operands are statically typed as `Bool` (or unions
/// with failure atoms).
#[must_use]
pub(crate) fn is_known_bool_binop(zir: &ZirModule, inputs: &[ValueId]) -> bool {
    inputs_only_kind(zir, inputs, |t| matches!(t, ZirType::Bool))
}

/// Selects the narrowest sound C-ABI binary primitive callee for `(op, inputs)`
/// so `--gc-sections` drops unused runtime subsystems.
#[must_use]
pub(crate) fn select_binary_prim_callee(
    rt: &RtSymbols,
    zir: &ZirModule,
    op: PrimOp,
    inputs: &[ValueId],
) -> ClifFuncId {
    let s = &rt.slim_prim;
    let pick = |merge: ClifFuncId, pure: ClifFuncId| {
        if both_operands_may_be_atom(zir, inputs) {
            merge
        } else {
            pure
        }
    };
    match op {
        PrimOp::Eq | PrimOp::Ne => {
            if inputs_strictly_kind(zir, inputs, |t| matches!(t, ZirType::Int))
                || inputs_strictly_kind(zir, inputs, |t| matches!(t, ZirType::Bool))
            {
                s.int_eq_pure
            } else if inputs_strictly_kind(zir, inputs, |t| {
                matches!(t, ZirType::F64 | ZirType::F32)
            }) {
                s.f64_eq_pure
            } else if inputs_strictly_kind(zir, inputs, |t| matches!(t, ZirType::Str)) {
                s.str_eq_pure
            } else {
                s.eq
            }
        }
        PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge if is_known_int_binop(zir, inputs) => {
            pick(s.int_ord, s.int_ord_pure)
        }
        PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge if is_known_float_binop(zir, inputs) => {
            pick(s.f64_ord, s.f64_ord_pure)
        }
        PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge => s.ord,
        PrimOp::Add if is_known_str_concat(zir, op, inputs) => {
            pick(s.str_concat, s.str_concat_pure)
        }
        PrimOp::Add | PrimOp::Sub if is_known_int_binop(zir, inputs) => {
            pick(s.int_addsub, s.int_addsub_pure)
        }
        PrimOp::Mul if is_known_int_binop(zir, inputs) => pick(s.int_mul, s.int_mul_pure),
        PrimOp::Div | PrimOp::Mod if is_known_int_binop(zir, inputs) => {
            pick(s.int_divmod, s.int_divmod_pure)
        }
        PrimOp::BitAnd | PrimOp::BitOr | PrimOp::BitXor | PrimOp::Shl | PrimOp::Shr
            if is_known_int_binop(zir, inputs) =>
        {
            pick(s.int_bit, s.int_bit_pure)
        }
        PrimOp::Pow if is_known_int_binop(zir, inputs) => pick(s.int_pow, s.int_pow_pure),
        PrimOp::And | PrimOp::Or | PrimOp::Xor if is_known_bool_binop(zir, inputs) => {
            pick(s.bool_bin, s.bool_bin_pure)
        }
        PrimOp::Add | PrimOp::Sub | PrimOp::Mul | PrimOp::Div | PrimOp::Mod
            if is_known_float_binop(zir, inputs) =>
        {
            pick(s.f64_bin, s.f64_bin_pure)
        }
        _ => rt.prim_binary,
    }
}
