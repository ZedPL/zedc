//! Lean-proved `bv_peephole` identities and constant-divisor Lemire/Montgomery `FastDiv`
//! SSA lowering (`§6.1`), strictly gated on `ValRepr::UnboxedI64` + overflow/div-zero proofs
//! while preserving `@cryptosafe` constant-time discipline and exact edge-case semantics.

#![forbid(unsafe_code)]

use crate::abi_map::SsaVal;
use crate::proof_opts::NodeOptInfo;
use crate::ssa_fast_div::{
    emit_const_euclid_div, emit_const_euclid_mod_pos, resolve_const_i64 as const_i64,
    try_emit_bounded_const_div_mod,
};
use crate::ssa_lower::FuncLowerCtx as Fl;
use crate::ssa_prim::ssa_prim_int_fast::{
    abs_bounds_fit_i64, neg_bounds_fit_i64, resolve_proven_i128_bounds as i128_bounds,
    shl_bounds_fit_i64, try_emit_domain_i64_unary,
};
use crate::ssa_prim_domain::{is_cryptosafe_func as is_cs, try_emit_domain_abs};
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{NodeId, NodeKind, PrimOp as P, ValueId, ValueOrigin};

const MAX_DOMAIN_DEPTH: u8 = 4;
const SIGN_SHIFT_I64: i64 = 63;

/// Exact `(must_one, may_one)` masks for `0 <= lo <= hi <= i64::MAX`.
#[must_use]
pub(crate) const fn nonneg_interval_bit_bounds(lo: i128, hi: i128) -> Option<(u64, u64)> {
    if lo < 0 || hi < lo || hi > i64::MAX as i128 {
        return None;
    }
    let (l, d) = (lo as u64, (lo ^ hi) as u64);
    let v = if d == 0 {
        0
    } else {
        u64::MAX >> d.leading_zeros()
    };
    Some((l & !v, l | v))
}

/// Returns `true` iff `x & mask == x` for all `x in [lo, hi]` (`dead_mask_elision_bv64`).
#[must_use]
pub(crate) const fn can_elide_nonneg_mask(lo: i128, hi: i128, mask: i64) -> bool {
    mask >= 0
        && matches!(
            nonneg_interval_bit_bounds(lo, hi),
            Some((_, may)) if (may & !mask.cast_unsigned()) == 0
        )
}

/// Statically evaluates `(x & mask) == 0` for `x in [lo, hi]` (`bitand_zero_static_sound`).
#[must_use]
pub(crate) const fn bitand_zero_static(lo: i128, hi: i128, mask: i64) -> Option<bool> {
    match (mask, nonneg_interval_bit_bounds(lo, hi)) {
        (m, _) if m < 0 => None,
        (0, _) => Some(true),
        (m, Some((_, may))) if (may & m.cast_unsigned()) == 0 => Some(true),
        (m, Some((must, _))) if (must & m.cast_unsigned()) != 0 => Some(false),
        _ => None,
    }
}

/// Combines chained non-negative shifts `a + b` when `0 <= a, b` and `a + b <= 63`.
#[must_use]
pub(crate) const fn combine_shift_amounts(a: i128, b: i128) -> Option<u8> {
    if a >= 0 && b >= 0 && a + b <= 63 {
        Some((a + b) as u8)
    } else {
        None
    }
}
fn prim_origin<'a, M: Module>(
    fl: &'a Fl<'_, '_, M>,
    vid: ValueId,
) -> Option<(NodeId, P, &'a [ValueId])> {
    let ValueOrigin::NodeOutput { node, .. } = fl.mctx.zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Prim(op) = fl.mctx.zir.nodes.get(node)?.kind else {
        return None;
    };
    Some((node, op, fl.mctx.zir.node_inputs(node)?))
}
fn neg_source<M: Module>(fl: &Fl<'_, '_, M>, vid: ValueId) -> Option<ValueId> {
    match prim_origin(fl, vid)? {
        (_, P::Neg, &[s]) => Some(s),
        (_, P::Sub, &[z, s]) if const_i64(fl, z) == Some(0) => Some(s),
        _ => None,
    }
}
fn bitnot_source<M: Module>(fl: &Fl<'_, '_, M>, vid: ValueId) -> Option<ValueId> {
    match prim_origin(fl, vid)? {
        (_, P::BitNot, &[src]) => Some(src),
        (_, P::BitXor, &[x, y]) if const_i64(fl, y) == Some(-1) => Some(x),
        (_, P::BitXor, &[x, y]) if const_i64(fl, x) == Some(-1) => Some(y),
        _ => None,
    }
}
fn emit_const_div_by_zero<M: Module>(fl: &mut Fl<'_, '_, M>) -> SsaVal {
    let t = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let p = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(fl.mctx.atoms.div_by_zero));
    SsaVal::Word(t, p)
}

/// Lowers constant-divisor `i64` `Div`/`Mod` via pow2 shift/mask and Lemire/Montgomery `FastDiv`.
pub(crate) fn try_emit_const_div_or_mod<M: Module>(
    fl: &mut Fl<'_, '_, M>,
    op: P,
    inputs: &[ValueId],
    a: Value,
    d: i64,
    a_nonneg: bool,
    opt: NodeOptInfo,
) -> Option<SsaVal> {
    let in_cs = is_cs(fl);
    match op {
        _ if d == 0 || (op == P::Mod && d < 0) => Some(emit_const_div_by_zero(fl)),
        P::Div if d == -1 => {
            let ok = opt.elide_overflow
                || i128_bounds(fl, inputs[0], MAX_DOMAIN_DEPTH).is_some_and(neg_bounds_fit_i64);
            ok.then(|| SsaVal::I64(fl.builder.ins().ineg(a)))
        }
        _ => {
            let b = (!in_cs)
                .then(|| try_emit_bounded_const_div_mod(fl, op, inputs, a, d))
                .flatten();
            let v = if op == P::Div {
                b.or_else(|| emit_const_euclid_div(fl, a, d, a_nonneg))
            } else {
                b.or_else(|| emit_const_euclid_mod_pos(fl, inputs, a, d, a_nonneg))
            };
            v.map(SsaVal::I64)
        }
    }
}

/// Lowers `i64` unary ops (`BitNot`, `Neg`, `Abs`) via involution and branchless `@cryptosafe` `Abs`.
pub(crate) fn try_emit_i64_unary_peephole<M: Module>(
    fl: &mut Fl<'_, '_, M>,
    op: P,
    inputs: &[ValueId],
    a: Value,
    elide_overflow: bool,
) -> Option<SsaVal> {
    let &[vid] = inputs else { return None };
    match op {
        P::BitNot => match bitnot_source(fl, vid).map(|s| fl.val(s)) {
            Some(SsaVal::I64(xv)) => Some(SsaVal::I64(xv)),
            _ => Some(SsaVal::I64(fl.builder.ins().bnot(a))),
        },
        P::Neg => {
            let safe = elide_overflow
                || i128_bounds(fl, vid, MAX_DOMAIN_DEPTH).is_some_and(neg_bounds_fit_i64);
            if safe && let Some(SsaVal::I64(xv)) = neg_source(fl, vid).map(|s| fl.val(s)) {
                return Some(SsaVal::I64(xv));
            }
            try_emit_domain_i64_unary(fl, op, inputs, a, elide_overflow)
        }
        P::Abs if is_cs(fl) => {
            let safe = i128_bounds(fl, vid, MAX_DOMAIN_DEPTH).is_some_and(abs_bounds_fit_i64)
                || elide_overflow;
            safe.then(|| {
                let sign = fl.builder.ins().sshr_imm_s(a, SIGN_SHIFT_I64);
                let xored = fl.builder.ins().bxor(a, sign);
                SsaVal::I64(fl.builder.ins().isub(xored, sign))
            })
        }
        P::Abs => try_emit_domain_abs(fl, inputs, a, elide_overflow)
            .or_else(|| try_emit_domain_i64_unary(fl, op, inputs, a, elide_overflow)),
        _ => None,
    }
}
fn try_emit_reflexive_cmp<M: Module>(
    fl: &mut Fl<'_, '_, M>,
    op: P,
    lhs: ValueId,
    rhs: ValueId,
) -> Option<SsaVal> {
    let v = (lhs == rhs).then_some(match op {
        P::Eq | P::Le | P::Ge => 1,
        P::Ne | P::Lt | P::Gt => 0,
        _ => return None,
    })?;
    Some(SsaVal::Bool(fl.builder.ins().iconst(types::I8, v)))
}

fn try_emit_static_bitand_zero_cmp<M: Module>(
    fl: &mut Fl<'_, '_, M>,
    op: P,
    lhs: ValueId,
    rhs: ValueId,
) -> Option<SsaVal> {
    if is_cs(fl) || !matches!(op, P::Eq | P::Ne) {
        return None;
    }
    let and_vid = match (const_i64(fl, lhs), const_i64(fl, rhs)) {
        (_, Some(0)) => lhs,
        (Some(0), _) => rhs,
        _ => return None,
    };
    let (_, P::BitAnd, &[x0, x1]) = prim_origin(fl, and_vid)? else {
        return None;
    };
    for (xv, mv) in [(x0, x1), (x1, x0)] {
        if let Some(m) = const_i64(fl, mv)
            && let Some((lo, hi)) = i128_bounds(fl, xv, MAX_DOMAIN_DEPTH)
            && let Some(is_zero) = bitand_zero_static(lo, hi, m)
        {
            let b = i64::from((op == P::Eq) == is_zero);
            return Some(SsaVal::Bool(fl.builder.ins().iconst(types::I8, b)));
        }
    }
    None
}

fn try_emit_bit_const_reassoc<M: Module>(
    fl: &mut Fl<'_, '_, M>,
    op: P,
    lhs: ValueId,
    rhs: ValueId,
) -> Option<SsaVal> {
    for (inner_v, outer_c_v) in [(lhs, rhs), (rhs, lhs)] {
        let Some(c2) = const_i64(fl, outer_c_v) else {
            continue;
        };
        let Some((_, iop, &[a0, a1])) = prim_origin(fl, inner_v) else {
            continue;
        };
        if iop != op {
            continue;
        }
        let c1_pair = const_i64(fl, a1)
            .map(|c| (a0, c))
            .or_else(|| const_i64(fl, a0).map(|c| (a1, c)));
        let Some((xv, c1)) = c1_pair else { continue };
        let SsaVal::I64(xval) = fl.val(xv) else {
            continue;
        };
        let combined = match op {
            P::BitAnd => c1 & c2,
            P::BitOr => c1 | c2,
            _ => c1 ^ c2,
        };
        let res = match (op, combined) {
            (P::BitAnd, 0) => fl.builder.ins().iconst(types::I64, 0),
            (P::BitAnd, -1) | (P::BitOr | P::BitXor, 0) => xval,
            (P::BitOr, -1) => fl.builder.ins().iconst(types::I64, -1),
            (P::BitXor, -1) => fl.builder.ins().bnot(xval),
            (P::BitAnd, k) => fl.builder.ins().band_imm_s(xval, k),
            (P::BitOr, k) => fl.builder.ins().bor_imm_s(xval, k),
            (_, k) => fl.builder.ins().bxor_imm_s(xval, k),
        };
        return Some(SsaVal::I64(res));
    }
    None
}

fn try_emit_bit_identities<M: Module>(
    fl: &mut Fl<'_, '_, M>,
    op: P,
    lhs: ValueId,
    rhs: ValueId,
    a: Value,
    b: Value,
) -> Option<SsaVal> {
    if !matches!(op, P::BitAnd | P::BitOr | P::BitXor) {
        return None;
    }
    if bitnot_source(fl, lhs) == Some(rhs) || bitnot_source(fl, rhs) == Some(lhs) {
        let k = if op == P::BitAnd { 0 } else { -1 };
        return Some(SsaVal::I64(fl.builder.ins().iconst(types::I64, k)));
    }
    if op == P::BitXor {
        if let Some(v) = match (const_i64(fl, lhs), const_i64(fl, rhs)) {
            (_, Some(-1)) => Some(a),
            (Some(-1), _) => Some(b),
            _ => None,
        } {
            return Some(SsaVal::I64(fl.builder.ins().bnot(v)));
        }
        for (inner_v, other_v) in [(lhs, rhs), (rhs, lhs)] {
            if let Some((_, P::BitXor, &[x0, x1])) = prim_origin(fl, inner_v)
                && let Some(kv) = (x0 == other_v)
                    .then_some(x1)
                    .or_else(|| (x1 == other_v).then_some(x0))
                && let SsaVal::I64(kval) = fl.val(kv)
            {
                return Some(SsaVal::I64(kval));
            }
        }
    } else {
        let dual = [P::BitOr, P::BitAnd][usize::from(op == P::BitOr)];
        for (inner_v, outer_v, outer_val) in [(lhs, rhs, b), (rhs, lhs, a)] {
            if let Some((_, iop, &[x0, x1])) = prim_origin(fl, inner_v)
                && iop == dual
                && (x0 == outer_v || x1 == outer_v)
            {
                return Some(SsaVal::I64(outer_val));
            }
        }
    }
    if op == P::BitAnd && !is_cs(fl) {
        for (ov, oval, mv) in [(lhs, a, rhs), (rhs, b, lhs)] {
            if let Some(m) = const_i64(fl, mv)
                && let Some((lo, hi)) = i128_bounds(fl, ov, MAX_DOMAIN_DEPTH)
            {
                if bitand_zero_static(lo, hi, m) == Some(true) {
                    return Some(SsaVal::I64(fl.builder.ins().iconst(types::I64, 0)));
                }
                if can_elide_nonneg_mask(lo, hi, m) {
                    return Some(SsaVal::I64(oval));
                }
            }
        }
    }
    try_emit_bit_const_reassoc(fl, op, lhs, rhs)
}

fn try_emit_shift_combine<M: Module>(
    fl: &mut Fl<'_, '_, M>,
    op: P,
    lhs: ValueId,
    rhs: ValueId,
    no_ovf: bool,
) -> Option<SsaVal> {
    if !matches!(op, P::Shl | P::Shr) {
        return None;
    }
    let k2 = const_i64(fl, rhs)?;
    let (inner_nid, iop, &[x_vid, k1_vid]) = prim_origin(fl, lhs)? else {
        return None;
    };
    if iop != op {
        return None;
    }
    let total = combine_shift_amounts(i128::from(const_i64(fl, k1_vid)?), i128::from(k2))?;
    let SsaVal::I64(xv) = fl.val(x_vid) else {
        return None;
    };
    if total == 0 {
        return Some(SsaVal::I64(xv));
    }
    if op == P::Shr {
        let nonneg =
            !is_cs(fl) && i128_bounds(fl, x_vid, MAX_DOMAIN_DEPTH).is_some_and(|(lo, _)| lo >= 0);
        let ins = fl.builder.ins();
        let sh = i64::from(total);
        return Some(SsaVal::I64(if nonneg {
            ins.ushr_imm_u(xv, sh)
        } else {
            ins.sshr_imm_s(xv, sh)
        }));
    }
    let proven_ok = i128_bounds(fl, x_vid, MAX_DOMAIN_DEPTH)
        .is_some_and(|xb| shl_bounds_fit_i64(xb, (i128::from(total), i128::from(total))));
    (proven_ok || (no_ovf && fl.mctx.opt.node(inner_nid).elide_overflow))
        .then(|| SsaVal::I64(fl.builder.ins().ishl_imm_u(xv, i64::from(total))))
}

fn try_emit_arith_identities<M: Module>(
    fl: &mut Fl<'_, '_, M>,
    op: P,
    lhs: ValueId,
    rhs: ValueId,
    b: Value,
    no_ovf: bool,
) -> Option<SsaVal> {
    if !no_ovf {
        return None;
    }
    match op {
        P::Add => {
            if let Some(SsaVal::I64(asrc)) = neg_source(fl, lhs).map(|s| fl.val(s)) {
                return Some(SsaVal::I64(fl.builder.ins().isub(b, asrc)));
            }
            for (inner_v, other_v) in [(lhs, rhs), (rhs, lhs)] {
                if let Some((_, P::Sub, &[x, y])) = prim_origin(fl, inner_v)
                    && y == other_v
                    && let SsaVal::I64(xv) = fl.val(x)
                {
                    return Some(SsaVal::I64(xv));
                }
            }
            None
        }
        P::Sub => {
            let (_, P::Add, &[x, y]) = prim_origin(fl, lhs)? else {
                return None;
            };
            let kv = (y == rhs)
                .then_some(x)
                .or_else(|| (x == rhs).then_some(y))?;
            matches!(fl.val(kv), SsaVal::I64(_)).then(|| fl.val(kv))
        }
        _ => None,
    }
}

/// Applies Lean-proved `bv_peephole` identities on `i64` operands (`@cryptosafe`-safe).
pub(crate) fn try_emit_bv_peephole_binop_ext<M: Module>(
    fl: &mut Fl<'_, '_, M>,
    op: P,
    inputs: &[ValueId],
    a: Value,
    b: Value,
    no_ovf: bool,
) -> Option<SsaVal> {
    let &[lhs, rhs] = inputs else { return None };
    try_emit_reflexive_cmp(fl, op, lhs, rhs)
        .or_else(|| try_emit_static_bitand_zero_cmp(fl, op, lhs, rhs))
        .or_else(|| try_emit_bit_identities(fl, op, lhs, rhs, a, b))
        .or_else(|| try_emit_shift_combine(fl, op, lhs, rhs, no_ovf))
        .or_else(|| try_emit_arith_identities(fl, op, lhs, rhs, b, no_ovf))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AotConfig, JitConfig, JitModule, emit_module_object, inspect_module_codegen};
    use std::cell::RefCell;
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_zir::{
        ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, ZirType,
    };

    #[test]
    fn bv_peephole_helpers_and_jit_bitnot_reassoc() {
        assert!(nonneg_interval_bit_bounds(-1, 5).is_none());
        assert_eq!(nonneg_interval_bit_bounds(7, 7), Some((7, 7)));
        assert!(can_elide_nonneg_mask(0, 15, 0xFF) && !can_elide_nonneg_mask(0, 16, 15));
        assert_eq!(bitand_zero_static(0, 15, 0), Some(true));
        assert_eq!(bitand_zero_static(4, 7, 4), Some(false));
        assert!(bitand_zero_static(0, 7, -1).is_none());
        assert!(combine_shift_amounts(3, 4) == Some(7) && combine_shift_amounts(32, 32).is_none());
        let (mut it, sp) = (zed_intern::Interner::new(), zed_span::Span::synthetic());
        let iv = IntInterval::closed(zed_num::Int::from(-1000i64), zed_num::Int::from(1000i64));
        let fi = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv));
        let (mb, f_n) = (RefCell::new(ModuleBuilder::new()), it.intern("f"));
        let p0 = [ParamSpec::new(fi.clone())];
        let (f, r, ps) = mb
            .borrow_mut()
            .begin_function(f_n, &p0, true, sp)
            .expect("f");
        mb.borrow_mut().set_entry(f);
        let x = ps[0];
        let k = [-4, -2, -1, 0, 1, 3, 25, 32].map(|n: i64| {
            mb.borrow_mut()
                .emit_const(r, ConstVal::Int(n.into()), fi.clone(), sp)
                .expect("c")
                .1
        });
        let e = |o, a: &[ValueId]| {
            mb.borrow_mut()
                .emit_prim(r, o, a, fi.clone(), sp)
                .expect("p")
                .1
        };
        let (n1, neg0) = (e(P::BitNot, &[x]), e(P::Sub, &[k[3], x]));
        let mut acc = e(P::Add, &[e(P::BitNot, &[n1]), e(P::Neg, &[neg0])]);
        for (o, a, b) in [
            (P::BitAnd, x, n1),
            (P::BitOr, x, n1),
            (P::BitAnd, x, e(P::BitXor, &[x, k[2]])),
            (P::BitOr, e(P::BitXor, &[k[2], x]), x),
            (P::BitAnd, e(P::BitAnd, &[x, k[0]]), k[5]),
            (P::BitOr, e(P::BitOr, &[x, k[1]]), k[4]),
            (P::BitXor, e(P::BitXor, &[x, k[6]]), k[5]),
            (P::BitXor, e(P::BitXor, &[x, k[4]]), k[1]),
            (P::BitAnd, e(P::BitAnd, &[x, x]), k[5]),
            (P::Shr, e(P::Shr, &[x, k[7]]), k[7]),
            (P::Shr, e(P::Shr, &[x, x]), k[4]),
            (P::Shr, n1, k[4]),
            (P::Shl, e(P::Shl, &[x, k[7]]), k[6]),
            (P::Add, neg0, x),
            (P::Add, e(P::Sub, &[x, k[4]]), k[4]),
            (P::Sub, e(P::Add, &[x, k[4]]), k[5]),
        ] {
            acc = e(P::Add, &[acc, e(o, &[a, b])]);
        }
        mb.borrow_mut().set_region_results(r, &[acc]).expect("res");
        let m = mb.into_inner().finish();
        let rc = zed_zir::plan_module_rc(&m).expect("rc");
        let (ac, ic, at) = (AotConfig::default(), Default::default(), Default::default());
        assert!(emit_module_object(&m, &rc, None, None, &ac).is_ok());
        assert!(inspect_module_codegen(&m, &rc, at, None, ic).is_ok());
        let jit = JitModule::compile(&m, &rc, JitConfig::default()).expect("jit");
        let (mut ctx, arg) = (RtContext::new(DEFAULT_STACK_LIMIT), OwnedWord::int(42));
        let out = jit
            .call_by_name_owned(f_n, &mut ctx, &[&arg])
            .expect("call");
        assert!(out.as_int().is_some());
        let _ = (ctx.heap.release(out), ctx.heap.release(arg));
    }
}
