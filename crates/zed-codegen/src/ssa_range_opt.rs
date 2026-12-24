//! Wave O13 Z3-verified range-check fusion, branchless nested `select`/`cmov`,
//! dynamic zero-based non-negative slice/range bound fusion, and bit-manipulation /
//! LEA address-arithmetic SSA superoptimizations (`verify/lean/ZedVerify.lean`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_zir::{ConstVal, NodeKind, PrimOp, RcOp, RegionId, ValueId, ValueOrigin};

use crate::abi_map::{SsaVal, ValRepr};
use crate::proof_fold::domain_i128_bounds;
use crate::proof_opts::NodeOptInfo;
use crate::ssa_fast_div::resolve_const_i64;
use crate::ssa_lower::FuncLowerCtx;

/// Fused single-unsigned-compare range check plan (`(x - base) <cc_u> width`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RangeCheckPlan {
    /// Offset subtracted from `x` (`x.wrapping_sub(base)`).
    pub base: i64,
    /// Unsigned upper bound (`hi.wrapping_sub(lo)` reinterpreted as `u64`).
    pub width: u64,
    /// `true` for inclusive (`<=u`/`>u`), `false` for strict (`<u`/`>=u`).
    pub inclusive: bool,
    /// `true` tests *outside* the range (`>u`/`>=u`); `false` tests *inside* (`<=u`/`<u`).
    pub outside: bool,
}

/// Recognized constant-time / BMI bit-manipulation idiom.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitIdiom {
    /// `x & (x - 1)` — clear lowest set bit (`blsr`).
    Blsr(ValueId),
    /// `x & -x` — isolate lowest set bit (`blsi`).
    Blsi(ValueId),
}

/// Extracted right-hand comparison bound (`Const(c)` or domain-proven `NonNegVal(n)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CmpBound {
    Const(i64),
    NonNegVal(ValueId),
}

/// Computes a Z3-verified single-unsigned-compare [`RangeCheckPlan`].
#[must_use]
pub fn fuse_range_bounds(
    is_and: bool,
    lo_op: PrimOp,
    lo_c: i64,
    hi_op: PrimOp,
    hi_c: i64,
) -> Option<RangeCheckPlan> {
    let (base, hi, inclusive, outside) = match (is_and, lo_op, hi_op) {
        (true, PrimOp::Ge, PrimOp::Le) => (lo_c, hi_c, true, false),
        (true, PrimOp::Ge, PrimOp::Lt) => (lo_c, hi_c, false, false),
        (true, PrimOp::Gt, PrimOp::Le) => (lo_c.checked_add(1)?, hi_c, true, false),
        (true, PrimOp::Gt, PrimOp::Lt) => (lo_c.checked_add(1)?, hi_c, false, false),
        (false, PrimOp::Lt, PrimOp::Gt) => (lo_c, hi_c, true, true),
        (false, PrimOp::Lt, PrimOp::Ge) => (lo_c, hi_c, false, true),
        (false, PrimOp::Le, PrimOp::Gt) => (lo_c.checked_add(1)?, hi_c, true, true),
        (false, PrimOp::Le, PrimOp::Ge) => (lo_c.checked_add(1)?, hi_c, false, true),
        _ => return None,
    };
    (base <= hi).then(|| RangeCheckPlan {
        base,
        width: hi.wrapping_sub(base).cast_unsigned(),
        inclusive,
        outside,
    })
}

/// Returns `true` when `mask >= 0` is `2^k - 1` (`0 <= k <= 62`) and `[lo, hi] ⊆ [0, mask]`.
#[must_use]
pub const fn is_redundant_bitmask(mask: i64, lo: i128, hi: i128) -> bool {
    let m = mask.cast_unsigned();
    mask >= 0 && (m & m.wrapping_add(1)) == 0 && lo >= 0 && hi <= (mask as i128)
}

/// Returns `true` when `x ≡ rem (mod modulus)` guarantees `(x & mask) == 0`.
#[must_use]
pub const fn is_congruent_zero_bitmask(mask: i64, rem: i128, modulus: i128) -> bool {
    if rem != 0 || modulus < 2 || modulus > (1i128 << 63) {
        return false;
    }
    let m_u = modulus.cast_unsigned();
    let mask_u = mask.cast_unsigned() as u128;
    m_u.is_power_of_two() && (mask_u & (m_u - 1)) == mask_u
}

/// Returns `(shift, add_self)` for LEA-friendly multiplier `k ∈ {2, 3, 4, 5, 8, 9}`.
#[must_use]
pub const fn lea_scale_factor(k: i64) -> Option<(i64, bool)> {
    match k {
        2 => Some((1, false)),
        3 => Some((1, true)),
        4 => Some((2, false)),
        5 => Some((2, true)),
        8 => Some((3, false)),
        9 => Some((3, true)),
        _ => None,
    }
}

fn prim_producer<'a, M: Module>(
    fl: &'a FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
) -> Option<(PrimOp, &'a [ValueId])> {
    let ValueOrigin::NodeOutput { node, .. } = fl.mctx.zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Prim(op) = fl.mctx.zir.nodes.get(node)?.kind else {
        return None;
    };
    fl.mctx.zir.node_inputs(node).map(|ins| (op, ins))
}

pub(crate) fn extract_i64_cmp_bound<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
) -> Option<(ValueId, PrimOp, CmpBound)> {
    let (op, &[a, b]) = prim_producer(fl, vid)? else {
        return None;
    };
    let flipped = match op {
        PrimOp::Lt => PrimOp::Gt,
        PrimOp::Le => PrimOp::Ge,
        PrimOp::Gt => PrimOp::Lt,
        PrimOp::Ge => PrimOp::Le,
        _ => return None,
    };
    let (ra, rb) = (
        fl.mctx.opt.repr(a) == ValRepr::UnboxedI64,
        fl.mctx.opt.repr(b) == ValRepr::UnboxedI64,
    );
    if ra && let Some(c) = resolve_const_i64(fl, b) {
        return Some((a, op, CmpBound::Const(c)));
    }
    if rb && let Some(c) = resolve_const_i64(fl, a) {
        return Some((b, flipped, CmpBound::Const(c)));
    }
    if ra && rb {
        let a_nn = value_bounds(fl, a).is_some_and(|(lo, _)| lo >= 0);
        let b_nn = value_bounds(fl, b).is_some_and(|(lo, _)| lo >= 0);
        if !a_nn && b_nn {
            return Some((a, op, CmpBound::NonNegVal(b)));
        }
        if a_nn && !b_nn {
            return Some((b, flipped, CmpBound::NonNegVal(a)));
        }
    }
    None
}

fn fuse_zero_nonneg_cc(is_and: bool, lo_op: PrimOp, lo_c: i64, hi_op: PrimOp) -> Option<IntCC> {
    match (is_and, (lo_op, lo_c), hi_op) {
        (true, (PrimOp::Ge, 0) | (PrimOp::Gt, -1), PrimOp::Lt) => Some(IntCC::UnsignedLessThan),
        (true, (PrimOp::Ge, 0) | (PrimOp::Gt, -1), PrimOp::Le) => {
            Some(IntCC::UnsignedLessThanOrEqual)
        }
        (false, (PrimOp::Lt, 0) | (PrimOp::Le, -1), PrimOp::Ge) => {
            Some(IntCC::UnsignedGreaterThanOrEqual)
        }
        (false, (PrimOp::Lt, 0) | (PrimOp::Le, -1), PrimOp::Gt) => Some(IntCC::UnsignedGreaterThan),
        _ => None,
    }
}

pub(crate) fn emit_fused_range<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    is_and: bool,
    lhs: (ValueId, PrimOp, CmpBound),
    rhs: (ValueId, PrimOp, CmpBound),
) -> Option<SsaVal> {
    let ((x1, op1, b1), (x2, op2, b2)) = (lhs, rhs);
    let SsaVal::I64(xv) = (x1 == x2).then(|| fl.val(x1))? else {
        return None;
    };
    if let Some((lo_op, k, hi_op, nv)) = match (b1, b2) {
        (CmpBound::Const(k), CmpBound::NonNegVal(nv)) => Some((op1, k, op2, nv)),
        (CmpBound::NonNegVal(nv), CmpBound::Const(k)) => Some((op2, k, op1, nv)),
        _ => None,
    } {
        let Some(SsaVal::I64(n_ssa)) = fl.val_map.get(nv).copied() else {
            return None;
        };
        let cc = fuse_zero_nonneg_cc(is_and, lo_op, k, hi_op)?;
        return Some(SsaVal::Bool(fl.builder.ins().icmp(cc, xv, n_ssa)));
    }
    let (CmpBound::Const(c1), CmpBound::Const(c2)) = (b1, b2) else {
        return None;
    };
    let plan = fuse_range_bounds(is_and, op1, c1, op2, c2)
        .or_else(|| fuse_range_bounds(is_and, op2, c2, op1, c1))?;
    let diff = if plan.base == 0 {
        xv
    } else {
        let bv = fl.builder.ins().iconst(types::I64, plan.base);
        fl.builder.ins().isub(xv, bv)
    };
    let wv = fl
        .builder
        .ins()
        .iconst(types::I64, plan.width.cast_signed());
    let cc = match (plan.outside, plan.inclusive) {
        (false, true) => IntCC::UnsignedLessThanOrEqual,
        (false, false) => IntCC::UnsignedLessThan,
        (true, true) => IntCC::UnsignedGreaterThan,
        (true, false) => IntCC::UnsignedGreaterThanOrEqual,
    };
    Some(SsaVal::Bool(fl.builder.ins().icmp(cc, diff, wv)))
}

/// Fuses eager `PrimOp::And`/`Or` range checks into a single unsigned compare in `O(1)`.
pub(crate) fn try_emit_range_check_fusion<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
) -> Option<SsaVal> {
    let is_and = match op {
        PrimOp::And => true,
        PrimOp::Or => false,
        _ => return None,
    };
    let &[a, b] = inputs else { return None };
    let (lhs, rhs) = (extract_i64_cmp_bound(fl, a)?, extract_i64_cmp_bound(fl, b)?);
    emit_fused_range(fl, is_and, lhs, rhs)
}

fn value_bounds<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, vid: ValueId) -> Option<(i128, i128)> {
    domain_i128_bounds(fl.mctx.zir.edge_fact(vid)?.domain.as_ref()?)
}

fn value_congruence<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, vid: ValueId) -> Option<(i128, i128)> {
    let dom = fl
        .mctx
        .zir
        .edge_fact(vid)?
        .domain
        .as_ref()
        .filter(|d| !d.is_bottom)?;
    let cong = dom.congruence.as_ref()?;
    Some((cong.rem.to_i128()?, cong.modulus.to_i128()?))
}

/// Classifies `x & (x - 1)` (`Blsr`) and `x & -x` (`Blsi`) on unboxed `i64` inputs.
pub(crate) fn classify_bit_idiom<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    lhs: ValueId,
    rhs: ValueId,
) -> Option<BitIdiom> {
    let check = |x: ValueId, other: ValueId| match prim_producer(fl, other)? {
        (PrimOp::Sub, [a, b]) if *a == x && resolve_const_i64(fl, *b) == Some(1) => {
            Some(BitIdiom::Blsr(x))
        }
        (PrimOp::Neg, [a]) if *a == x => Some(BitIdiom::Blsi(x)),
        _ => None,
    };
    check(lhs, rhs).or_else(|| check(rhs, lhs))
}

fn try_emit_lea_add<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    mul_vid: ValueId,
    y: Value,
) -> Option<SsaVal> {
    let (PrimOp::Mul, &[a, b]) = prim_producer(fl, mul_vid)? else {
        return None;
    };
    let (xv, k) = resolve_const_i64(fl, b)
        .map(|k| (a, k))
        .or_else(|| resolve_const_i64(fl, a).map(|k| (b, k)))?;
    let (sh, add_self) = lea_scale_factor(k)?;
    let SsaVal::I64(x) = fl.val(xv) else {
        return None;
    };
    let shifted = fl.builder.ins().ishl_imm_u(x, sh);
    let scaled = if add_self {
        fl.builder.ins().iadd(shifted, x)
    } else {
        shifted
    };
    Some(SsaVal::I64(fl.builder.ins().iadd(scaled, y)))
}

fn try_emit_rotl32<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    lhs: ValueId,
    rhs: ValueId,
) -> Option<SsaVal> {
    let match_pair = |m_vid: ValueId, s_vid: ValueId| -> Option<(ValueId, i64)> {
        let (PrimOp::BitAnd, &[ma, mb]) = prim_producer(fl, m_vid)? else {
            return None;
        };
        let shl_vid = match (resolve_const_i64(fl, ma), resolve_const_i64(fl, mb)) {
            (_, Some(0xFFFF_FFFF)) => ma,
            (Some(0xFFFF_FFFF), _) => mb,
            _ => return None,
        };
        let (PrimOp::Shl, &[x1, k1v]) = prim_producer(fl, shl_vid)? else {
            return None;
        };
        let (PrimOp::Shr, &[x2, k2v]) = prim_producer(fl, s_vid)? else {
            return None;
        };
        let (k1, k2) = (resolve_const_i64(fl, k1v)?, resolve_const_i64(fl, k2v)?);
        (x1 == x2 && (1..32).contains(&k1) && k1.checked_add(k2) == Some(32)).then_some((x1, k1))
    };
    let (x_vid, k) = match_pair(lhs, rhs).or_else(|| match_pair(rhs, lhs))?;
    let _ = value_bounds(fl, x_vid).filter(|&(lo, hi)| lo >= 0 && hi <= 0xFFFF_FFFF)?;
    let SsaVal::I64(xv) = fl.val(x_vid) else {
        return None;
    };
    let x32 = fl.builder.ins().ireduce(types::I32, xv);
    let kv = fl.builder.ins().iconst(types::I32, k);
    let r32 = fl.builder.ins().rotl(x32, kv);
    Some(SsaVal::I64(fl.builder.ins().uextend(types::I64, r32)))
}

fn try_emit_bit_superopt<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    lhs: ValueId,
    rhs: ValueId,
    a: Value,
    b: Value,
) -> Option<SsaVal> {
    if op == PrimOp::BitAnd {
        for (ov, oval, mv) in [(lhs, a, rhs), (rhs, b, lhs)] {
            if let Some(m) = resolve_const_i64(fl, mv) {
                if m == 0
                    || value_congruence(fl, ov)
                        .is_some_and(|(r, md)| is_congruent_zero_bitmask(m, r, md))
                {
                    return Some(SsaVal::I64(fl.builder.ins().iconst(types::I64, 0)));
                }
                if m == -1
                    || value_bounds(fl, ov).is_some_and(|(lo, hi)| is_redundant_bitmask(m, lo, hi))
                {
                    return Some(SsaVal::I64(oval));
                }
            }
        }
        let _ = classify_bit_idiom(fl, lhs, rhs);
        return None;
    }
    if op == PrimOp::BitOr
        && (resolve_const_i64(fl, rhs) == Some(-1) || resolve_const_i64(fl, lhs) == Some(-1))
    {
        return Some(SsaVal::I64(fl.builder.ins().iconst(types::I64, -1)));
    }
    if resolve_const_i64(fl, rhs) == Some(0) {
        return Some(SsaVal::I64(a));
    }
    if resolve_const_i64(fl, lhs) == Some(0) {
        return Some(SsaVal::I64(b));
    }
    (op == PrimOp::BitOr)
        .then(|| try_emit_rotl32(fl, lhs, rhs))
        .flatten()
}

/// Returns `Some(k)` when `shl(lhs, rhs)` has constant shift `k in 0..64` and fits `i64`.
pub(crate) fn shl_const_fits_i64<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    lhs: ValueId,
    rhs: ValueId,
    elide_overflow: bool,
) -> Option<i64> {
    let k = resolve_const_i64(fl, rhs).filter(|k| (0..64).contains(k))?;
    let fits = elide_overflow
        || value_bounds(fl, lhs).is_some_and(|(lo, hi)| {
            let s = 1i128 << (k as u32);
            lo.checked_mul(s).is_some_and(|l| l >= i128::from(i64::MIN))
                && hi.checked_mul(s).is_some_and(|h| h <= i128::from(i64::MAX))
        });
    fits.then_some(k)
}

/// Applies Wave O13 Z3-verified `i64` bit-manipulation and LEA superoptimizations.
pub(crate) fn try_emit_i64_superopt<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    b: Value,
    opt: NodeOptInfo,
) -> Option<SsaVal> {
    let &[lhs, rhs] = inputs else { return None };
    if lhs == rhs {
        match op {
            PrimOp::Sub | PrimOp::BitXor => {
                return Some(SsaVal::I64(fl.builder.ins().iconst(types::I64, 0)));
            }
            PrimOp::BitAnd | PrimOp::BitOr => return Some(SsaVal::I64(a)),
            _ => {}
        }
    }
    match op {
        PrimOp::BitAnd | PrimOp::BitOr | PrimOp::BitXor => {
            try_emit_bit_superopt(fl, op, lhs, rhs, a, b)
        }
        PrimOp::Shr => resolve_const_i64(fl, rhs)
            .filter(|k| (0..64).contains(k))
            .map(|k| {
                let shifted = if value_bounds(fl, lhs).is_some_and(|(lo, _)| lo >= 0) {
                    fl.builder.ins().ushr_imm_u(a, k)
                } else {
                    fl.builder.ins().sshr_imm_s(a, k)
                };
                SsaVal::I64(shifted)
            }),
        PrimOp::Shl => shl_const_fits_i64(fl, lhs, rhs, opt.elide_overflow)
            .map(|k| SsaVal::I64(fl.builder.ins().ishl_imm_u(a, k))),
        PrimOp::Add if opt.elide_overflow => {
            if lhs == rhs {
                return Some(SsaVal::I64(fl.builder.ins().ishl_imm_u(a, 1)));
            }
            try_emit_lea_add(fl, lhs, b).or_else(|| try_emit_lea_add(fl, rhs, a))
        }
        _ => None,
    }
}

fn has_live_rc_ops<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, ops: &[RcOp]) -> bool {
    ops.iter().any(|&op| {
        !crate::scalar_ret_lower::is_scalar_pair_rc_op(fl, op)
            && !matches!(op, RcOp::Drop(v) if fl.mctx.ext.o15b.borrowed_tuple_gets.contains(&v))
    })
}

fn is_pure_range_branch<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, rid: RegionId) -> bool {
    let (Some(reg), Some(rplan)) = (fl.mctx.zir.regions.get(rid), fl.mctx.rc.region(rid)) else {
        return false;
    };
    if reg.results.len() != 1
        || has_live_rc_ops(fl, &rplan.entry_ops)
        || has_live_rc_ops(fl, &rplan.exit_ops)
        || !fl.mctx.rc.region_refills(rid).is_empty()
        || fl.mctx.share.has_region_exit_promotions(rid)
    {
        return false;
    }
    let res_nid = fl
        .mctx
        .zir
        .values
        .get(reg.results[0])
        .and_then(|v| match v.origin {
            ValueOrigin::NodeOutput { node, .. } => Some(node),
            _ => None,
        });
    rplan.node_order.iter().all(|&nid| {
        !fl.mctx
            .rc
            .node(nid)
            .is_some_and(|o| has_live_rc_ops(fl, &o.pre) || has_live_rc_ops(fl, &o.post))
            && !fl.mctx.share.has_node_promotions(nid)
            && (fl.mctx.opt.node(nid).is_dead
                || Some(nid) == res_nid
                || matches!(
                    fl.mctx.zir.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::Const(_))
                ))
    })
}

pub(crate) fn region_const_bool<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
) -> Option<bool> {
    let res = *is_pure_range_branch(fl, rid)
        .then(|| fl.mctx.zir.regions.get(rid))??
        .results
        .first()?;
    let ValueOrigin::NodeOutput { node, .. } = fl.mctx.zir.values.get(res)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = fl.mctx.zir.nodes.get(node)?.kind else {
        return None;
    };
    match fl.mctx.zir.const_val(cid) {
        Some(ConstVal::Bool(b)) => Some(*b),
        _ => None,
    }
}

pub(crate) use crate::ssa_select_opt::{
    emit_bool_or_select, try_emit_gamma_range_check, try_emit_nested_select_gamma,
};
