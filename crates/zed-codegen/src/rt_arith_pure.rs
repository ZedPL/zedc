//! Single-failure pure C-ABI binary primitive shims (`perf/rt-archive-tiny-elf-prune`).
//!
//! When ZIR static types guarantee at most one operand can carry a user failure
//! atom, `merge_failure_words` (and its `pmap`/`pset`/`word_cmp` closure, ~25.6 KB)
//! is unreachable. Routing those call sites here lets `ld.lld --gc-sections`
//! drop the collection/comparison subsystem entirely for scalar, bitwise, float,
//! boolean, and pure string programs.

use zed_num::{CanonF32, DEFAULT_POW_MAX_BITS, Int, NumError};
use zed_rt::{RtContext, Word, builtin_atom, tag};

use crate::abi_map::{AtomTable, F32_OP_FLAG, INTERNAL_RAT_TAG};
use crate::rt_arith::{i128_to_word_with_atom, int_to_word_with_atom, word_to_i128, word_to_int};
use crate::rt_arith_fast::{FastI128Res, try_eval_i128_binary};
use crate::rt_bigint::{
    try_fast_int_addsub, try_fast_int_cmp, try_fast_int_divmod, try_fast_int_mul,
};
use crate::rt_cmp::is_rope;
use crate::rt_shims::{atoms_ref, ctx_mut, or_atom, user_atom_id_of};

const SHIFT_BITS_LIMIT: i64 = 64;

#[expect(unsafe_code, reason = "single-failure propagation on raw Words")]
unsafe fn propagate_single_failure(c: &mut RtContext, a: Word, b: Word) -> Option<Word> {
    // SAFETY: Caller guarantees `a` and `b` are live words in `c.heap`.
    unsafe {
        if user_atom_id_of(c, a).is_some() {
            let _ = c.heap.inc_rc(a);
            return Some(a);
        }
        if user_atom_id_of(c, b).is_some() {
            let _ = c.heap.inc_rc(b);
            return Some(b);
        }
        None
    }
}

/// Evaluates `Bool` logical `And` (`15`), `Or` (`16`), or `Xor` (`18`).
pub(crate) fn eval_bool_bin_core(op: u32, at: &AtomTable, a: Word, b: Word) -> Word {
    let (Some(x), Some(y)) = (a.as_bool(), b.as_bool()) else {
        return Word::atom(at.type_mismatch);
    };
    match op & !F32_OP_FLAG {
        15 => Word::bool(x && y),
        16 => Word::bool(x || y),
        18 => Word::bool(x ^ y),
        _ => Word::atom(at.type_mismatch),
    }
}

/// Evaluates `Int` bitwise (`19..=21`) and shift (`23`, `24`) ops with an inline
/// `i64` fast path and exact `BigInt` fallback.
#[expect(unsafe_code, reason = "bitwise/shift ops decoding raw Words on RtHeap")]
pub(crate) unsafe fn eval_int_bit_core(
    c: &mut RtContext,
    op: u32,
    at: &AtomTable,
    a: Word,
    b: Word,
) -> Word {
    let base_op = op & !F32_OP_FLAG;
    if let (Some(x), Some(y)) = (a.as_int(), b.as_int()) {
        match base_op {
            19 => return Word::int(x & y),
            20 => return Word::int(x | y),
            21 => return Word::int(x ^ y),
            23 if (0..SHIFT_BITS_LIMIT).contains(&y) => {
                let s = y as u32;
                let r = x.wrapping_shl(s);
                if r >> s == x {
                    return Word::int(r);
                }
            }
            24 if (0..SHIFT_BITS_LIMIT).contains(&y) => return Word::int(x >> (y as u32)),
            _ => {}
        }
    }
    // SAFETY: Caller guarantees `a` and `b` are live words in `c.heap`.
    if let (Some(x), Some(y)) = (unsafe { word_to_i128(c, a) }, unsafe { word_to_i128(c, b) })
        && let Some(res) = try_eval_i128_binary(base_op, at, x, y)
    {
        return match res {
            FastI128Res::Word(w) => w,
            FastI128Res::Int(v) => i128_to_word_with_atom(c, v, at.alloc_failed),
        };
    }
    // SAFETY: Caller guarantees `a` and `b` are live words in `c.heap`.
    let (Some(x), Some(y)) = (unsafe { word_to_int(c, a) }, unsafe { word_to_int(c, b) }) else {
        return Word::atom(at.type_mismatch);
    };
    let out = match base_op {
        19 => Int::from_bigint(x.as_bigint() & y.as_bigint()),
        20 => Int::from_bigint(x.as_bigint() | y.as_bigint()),
        21 => Int::from_bigint(x.as_bigint() ^ y.as_bigint()),
        23 => return eval_int_shl_big(c, at, &x, &y),
        24 => return eval_int_shr_big(c, at, &x, &y),
        _ => return Word::atom(at.type_mismatch),
    };
    int_to_word_with_atom(c, &out, at.alloc_failed)
}

fn eval_int_shl_big(c: &mut RtContext, at: &AtomTable, x: &Int, y: &Int) -> Word {
    if y.is_negative() {
        return Word::atom(at.invalid);
    }
    if x.is_zero() {
        return Word::int(0);
    }
    let Some(sh) = y.to_u64() else {
        return Word::atom(at.int_overflow);
    };
    let res_bits = x.as_bigint().bits().saturating_add(sh);
    if res_bits > DEFAULT_POW_MAX_BITS {
        return Word::atom(at.int_overflow);
    }
    let need_bytes = usize::try_from(res_bits.div_ceil(64).saturating_mul(8)).unwrap_or(usize::MAX);
    if c.heap.check_budget(need_bytes).is_err() {
        return Word::atom(at.alloc_failed);
    }
    let out = Int::from_bigint(x.as_bigint() << (sh as usize));
    int_to_word_with_atom(c, &out, at.alloc_failed)
}

fn eval_int_shr_big(c: &mut RtContext, at: &AtomTable, x: &Int, y: &Int) -> Word {
    if y.is_negative() {
        return Word::atom(at.invalid);
    }
    let x_bits = x.as_bigint().bits();
    let out = match y.to_u64() {
        Some(sh) if sh <= x_bits => Int::from_bigint(x.as_bigint() >> (sh as usize)),
        _ => Int::from(if x.is_negative() { -1_i64 } else { 0_i64 }),
    };
    int_to_word_with_atom(c, &out, at.alloc_failed)
}

/// Evaluates `Int` exponentiation (`op == 8`) with `DEFAULT_POW_MAX_BITS`.
#[expect(unsafe_code, reason = "integer pow decoding raw Words on RtHeap")]
pub(crate) unsafe fn eval_int_pow_core(
    c: &mut RtContext,
    at: &AtomTable,
    a: Word,
    b: Word,
) -> Word {
    // SAFETY: Caller guarantees `a` and `b` are live words in `c.heap`.
    let (Some(x), Some(y)) = (unsafe { word_to_int(c, a) }, unsafe { word_to_int(c, b) }) else {
        return Word::atom(at.type_mismatch);
    };
    match x.pow_checked(&y, DEFAULT_POW_MAX_BITS) {
        Ok(v) => int_to_word_with_atom(c, &v, at.alloc_failed),
        Err(NumError::NegativeExponent) => Word::atom(at.invalid),
        Err(_) => Word::atom(at.int_overflow),
    }
}

macro_rules! pure_bin_shim {
    ($doc:literal, $name:ident, |$c:ident, $op:ident, $at:ident, $a:ident, $b:ident| $body:block) => {
        zed_rt::zed_abi_fn! {
            #[doc = $doc]
            #[expect(unsafe_code, reason = "C-ABI pure slim binary primitive shim")]
            pub(crate) unsafe extern "C" fn $name(
                ctx: *mut RtContext,
                $op: u32,
                atoms: *const AtomTable,
                a_tag: u64,
                a_payload: u64,
                b_tag: u64,
                b_payload: u64,
            ) -> Word {
                // SAFETY: Caller provides valid `ctx`, `atoms`, and live words `a`, `b`.
                unsafe {
                    let $a = Word::from_raw_parts(a_tag, a_payload);
                    let $b = Word::from_raw_parts(b_tag, b_payload);
                    let (Some($c), $at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
                        return Word::atom(builtin_atom::TYPE_MISMATCH);
                    };
                    if let Some(fail) = propagate_single_failure($c, $a, $b) {
                        return fail;
                    }
                    $body
                }
            }
        }
    };
}

pure_bin_shim!(
    "Pure string concatenation (`++`) without `merge_failure_words`.",
    zed_jit_prim_str_concat_pure,
    |c, _op, at, a, b| {
        if is_rope(c, a) && is_rope(c, b) {
            return or_atom(c.heap.rope_concat(a, b), at.alloc_failed);
        }
        Word::atom(at.type_mismatch)
    }
);

pure_bin_shim!(
    "Pure `Int` add (`1`) / sub (`2`) without `merge_failure_words`.",
    zed_jit_prim_int_addsub_pure,
    |c, op, at, a, b| {
        let base_op = op & !F32_OP_FLAG;
        if let (Some(x), Some(y)) = (word_to_i128(c, a), word_to_i128(c, b))
            && let Some(FastI128Res::Int(v)) = try_eval_i128_binary(base_op, at, x, y)
        {
            return i128_to_word_with_atom(c, v, at.alloc_failed);
        }
        try_fast_int_addsub(c, base_op, at, a, b).unwrap_or_else(|| Word::atom(at.type_mismatch))
    }
);

pure_bin_shim!(
    "Pure `Int` multiply (`3`) without `merge_failure_words`.",
    zed_jit_prim_int_mul_pure,
    |c, _op, at, a, b| {
        if let (Some(x), Some(y)) = (word_to_i128(c, a), word_to_i128(c, b))
            && let Some(prod) = x.checked_mul(y)
        {
            return i128_to_word_with_atom(c, prod, at.alloc_failed);
        }
        try_fast_int_mul(c, at, a, b).unwrap_or_else(|| Word::atom(at.type_mismatch))
    }
);

pure_bin_shim!(
    "Pure `Int` div (`4`) / mod (`5`) without `merge_failure_words`.",
    zed_jit_prim_int_divmod_pure,
    |c, op, at, a, b| {
        let base_op = op & !F32_OP_FLAG;
        if let (Some(x), Some(y)) = (word_to_i128(c, a), word_to_i128(c, b))
            && let Some(res) = try_eval_i128_binary(base_op, at, x, y)
        {
            return match res {
                FastI128Res::Word(w) => w,
                FastI128Res::Int(v) => i128_to_word_with_atom(c, v, at.alloc_failed),
            };
        }
        try_fast_int_divmod(c, base_op, at, a, b).unwrap_or_else(|| Word::atom(at.type_mismatch))
    }
);

pure_bin_shim!(
    "Pure `Int` bitwise/shift (`19..=21, 23..=24`) without `merge_failure_words`.",
    zed_jit_prim_int_bit_pure,
    |c, op, at, a, b| { eval_int_bit_core(c, op, at, a, b) }
);

pure_bin_shim!(
    "Pure `Int` exponentiation (`8`) without `merge_failure_words`.",
    zed_jit_prim_int_pow_pure,
    |c, _op, at, a, b| { eval_int_pow_core(c, at, a, b) }
);

pure_bin_shim!(
    "Pure `Int` ordering (`11..=14`) without `merge_failure_words`.",
    zed_jit_prim_int_ord_pure,
    |c, op, at, a, b| {
        let Some(ord) = try_fast_int_cmp(c, a, b) else {
            return Word::atom(at.type_mismatch);
        };
        let hit = match op & !F32_OP_FLAG {
            11 => ord.is_lt(),
            12 => ord.is_le(),
            13 => ord.is_gt(),
            14 => ord.is_ge(),
            _ => return Word::atom(at.type_mismatch),
        };
        Word::bool(hit)
    }
);

pure_bin_shim!(
    "Pure `f64`/`f32` arithmetic (`1..=5`) without `merge_failure_words`.",
    zed_jit_prim_f64_bin_pure,
    |_c, op, at, a, b| {
        let (Some(x), Some(y)) = (a.as_f64(), b.as_f64()) else {
            return Word::atom(at.type_mismatch);
        };
        let base_op = op & !F32_OP_FLAG;
        if (op & F32_OP_FLAG) != 0 {
            let (xf, yf) = (x as f32, y as f32);
            let raw = match base_op {
                1 => xf + yf,
                2 => xf - yf,
                3 => xf * yf,
                4 => xf / yf,
                5 => xf % yf,
                _ => return Word::atom(at.type_mismatch),
            };
            return Word::f64(f64::from(CanonF32::new(raw).get()));
        }
        let raw = match base_op {
            1 => x + y,
            2 => x - y,
            3 => x * y,
            4 => x / y,
            5 => x % y,
            _ => return Word::atom(at.type_mismatch),
        };
        Word::f64(raw)
    }
);

pure_bin_shim!(
    "Pure `f64`/`f32` ordering (`11..=14`) without `merge_failure_words`.",
    zed_jit_prim_f64_ord_pure,
    |_c, op, at, a, b| {
        let (Some(x), Some(y)) = (a.as_f64(), b.as_f64()) else {
            return Word::atom(at.type_mismatch);
        };
        let hit = match op & !F32_OP_FLAG {
            11 => x < y,
            12 => x <= y,
            13 => x > y,
            14 => x >= y,
            _ => return Word::atom(at.type_mismatch),
        };
        Word::bool(hit)
    }
);

pure_bin_shim!(
    "Pure `Bool` logic (`15`, `16`, `18`) without `merge_failure_words`.",
    zed_jit_prim_bool_bin_pure,
    |_c, op, at, a, b| { eval_bool_bin_core(op, at, a, b) }
);

zed_rt::zed_abi_fn! {
    /// Pure `Int`/`Bool` surface equality (`9`/`10`) without `word_surface_eq`.
    #[expect(unsafe_code, reason = "C-ABI pure slim shim for Int/Bool equality")]
    pub(crate) unsafe extern "C" fn zed_jit_prim_int_eq_pure(
        ctx: *mut RtContext,
        op: u32,
        _atoms: *const AtomTable,
        a_tag: u64,
        a_payload: u64,
        b_tag: u64,
        b_payload: u64,
    ) -> Word {
        // SAFETY: Caller provides valid `ctx` and live words `a`, `b`.
        unsafe {
            let a = Word::from_raw_parts(a_tag, a_payload);
            let b = Word::from_raw_parts(b_tag, b_payload);
            let Some(c) = ctx_mut(ctx) else {
                return Word::atom(builtin_atom::TYPE_MISMATCH);
            };
            let eq = if a.is_scalar() && b.is_scalar() {
                a == b
            } else if let (Ok(pa), Ok(pb)) = (c.heap.bigint_parts(a), c.heap.bigint_parts(b)) {
                pa == pb
            } else {
                false
            };
            match op & !F32_OP_FLAG {
                9 => Word::bool(eq),
                10 => Word::bool(!eq),
                _ => Word::atom(builtin_atom::TYPE_MISMATCH),
            }
        }
    }

    /// Pure `f64`/`f32` IEEE-754 equality (`9`/`10`) without `word_surface_eq`.
    #[expect(unsafe_code, reason = "C-ABI pure slim shim for float equality")]
    pub(crate) unsafe extern "C" fn zed_jit_prim_f64_eq_pure(
        ctx: *mut RtContext,
        op: u32,
        _atoms: *const AtomTable,
        a_tag: u64,
        a_payload: u64,
        b_tag: u64,
        b_payload: u64,
    ) -> Word {
        // SAFETY: Caller provides valid `ctx` and live words `a`, `b`.
        unsafe {
            let Some(_c) = ctx_mut(ctx) else {
                return Word::atom(builtin_atom::TYPE_MISMATCH);
            };
            let eq = if a_tag == tag::F64 && b_tag == tag::F64 {
                f64::from_bits(a_payload) == f64::from_bits(b_payload)
            } else {
                false
            };
            match op & !F32_OP_FLAG {
                9 => Word::bool(eq),
                10 => Word::bool(!eq),
                _ => Word::atom(builtin_atom::TYPE_MISMATCH),
            }
        }
    }

    /// Single-failure pure C-ABI shim for `Eq` (`9`) and `Ne` (`10`) on statically
    /// known `Utf8String` operands (zero `word_surface_eq` / `BigInt` / `Rat` closure).
    #[expect(unsafe_code, reason = "C-ABI pure slim shim for string equality")]
    pub(crate) unsafe extern "C" fn zed_jit_prim_str_eq_pure(
        ctx: *mut RtContext,
        op: u32,
        _atoms: *const AtomTable,
        a_tag: u64,
        a_payload: u64,
        b_tag: u64,
        b_payload: u64,
    ) -> Word {
        // SAFETY: Caller provides valid `ctx` and live words `a`, `b`.
        unsafe {
            let Some(c) = ctx_mut(ctx) else {
                return Word::atom(builtin_atom::TYPE_MISMATCH);
            };
            let (a, b) = (
                Word::from_raw_parts(a_tag, a_payload),
                Word::from_raw_parts(b_tag, b_payload),
            );
            let eq = if a == b {
                true
            } else if is_rope(c, a) && is_rope(c, b) {
                c.heap.rope_to_string(a).ok() == c.heap.rope_to_string(b).ok()
            } else {
                false
            };
            match op & !F32_OP_FLAG {
                9 => Word::bool(eq),
                10 => Word::bool(!eq),
                _ => Word::atom(builtin_atom::TYPE_MISMATCH),
            }
        }
    }
}

/// Evaluates unary `Neg` / `Abs` on an already-canonical runtime `Rat` word
/// without invoking `Rat::new` / `Int::gcd` (`mac3` + `div_rem`).
#[expect(unsafe_code, reason = "canonical Rat unary neg/abs on RtHeap")]
pub(crate) unsafe fn eval_unary_rat(
    ctx: &mut RtContext,
    at: &AtomTable,
    a: Word,
    is_abs: bool,
) -> Option<Word> {
    // SAFETY: Caller guarantees `a` and its nested payload/tuple live in `ctx.heap`.
    unsafe {
        let (id, tup) = ctx.heap.atom_payload_parts(a).ok()?;
        if id != INTERNAL_RAT_TAG {
            return None;
        }
        let [num_w, den_w] = ctx.heap.tuple_items(tup).ok()? else {
            return None;
        };
        let num = word_to_int(ctx, *num_w)?;
        let den_w = *den_w;
        let new_num = if is_abs { num.abs() } else { num.neg() };
        let af = Word::atom(at.alloc_failed);
        let new_num_w = int_to_word_with_atom(ctx, &new_num, at.alloc_failed);
        if new_num_w == af {
            return Some(af);
        }
        let tup_res = ctx.heap.alloc_tuple(&[new_num_w, den_w]);
        let _ = ctx.heap.dec_rc(new_num_w);
        let Ok(new_tup) = tup_res else {
            return Some(af);
        };
        let out = or_atom(
            ctx.heap.alloc_atom_payload(INTERNAL_RAT_TAG, new_tup),
            at.alloc_failed,
        );
        let _ = ctx.heap.dec_rc(new_tup);
        Some(out)
    }
}

#[cfg(test)]
#[path = "rt_arith_pure_tests.rs"]
mod tests;
