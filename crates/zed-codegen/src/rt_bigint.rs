//! Direct `&[u64]` `u128`-limb BigInt runtime bridges for JIT and standalone AOT.
//!
//! Routes `Int`/`BigInt` arithmetic (`add`, `sub`, `mul`, `div_euclid`,
//! `rem_positive`), unary `neg`/`abs`, and comparisons directly through
//! `zed_rt::bigint_fast` without converting to `num_bigint::BigInt`.

use std::cmp::Ordering;

use zed_rt::bigint_fast::{
    self, BigSlice, abs_slice, add_slices, cmp_slices, div_euclid_slices, emit_word, mul_slices,
    neg_slice, rem_positive_slices, sub_slices,
};
use zed_rt::{RtContext, Word};

use crate::abi_map::AtomTable;
use crate::rt_shims::or_atom;

/// Borrows an inline `i64` or heap `BigInt` [`Word`] as a canonical [`BigSlice`].
///
/// # Safety
/// If `word.is_heap_ptr()`, `word` must point to a live object owned by `ctx.heap`.
#[inline]
#[expect(unsafe_code, reason = "borrowing raw Word BigInt limbs on RtHeap")]
pub(crate) unsafe fn word_as_big_slice<'a>(
    ctx: &'a RtContext,
    word: Word,
    buf: &'a mut [u64; 1],
) -> Option<BigSlice<'a>> {
    if let Some(n) = word.as_int() {
        return Some(BigSlice::from_i64(n, buf));
    }
    // SAFETY: Caller guarantees `word` is a live heap word in `ctx.heap`.
    let (sign, limbs) = unsafe { ctx.heap.bigint_parts(word) }.ok()?;
    Some(BigSlice::from_parts(sign, limbs))
}

/// Compares two `Int`/`BigInt` words directly on `&[u64]` limbs with zero allocation.
///
/// # Safety
/// Caller guarantees `a` and `b` are live words in `ctx.heap`.
#[inline]
#[expect(unsafe_code, reason = "direct &[u64] BigInt comparison on raw Words")]
pub(crate) unsafe fn try_fast_int_cmp(ctx: &RtContext, a: Word, b: Word) -> Option<Ordering> {
    let (mut ba, mut bb) = ([0u64; 1], [0u64; 1]);
    // SAFETY: Caller guarantees `a` and `b` are live words in `ctx.heap`.
    let (sa, sb) = unsafe {
        (
            word_as_big_slice(ctx, a, &mut ba)?,
            word_as_big_slice(ctx, b, &mut bb)?,
        )
    };
    Some(cmp_slices(sa, sb))
}

/// Evaluates unary `neg` or `abs` on an `Int`/`BigInt` word without `num_bigint`.
///
/// # Safety
/// Caller guarantees `a` is a live word in `ctx.heap`.
#[inline]
#[expect(unsafe_code, reason = "direct &[u64] BigInt unary op on raw Word")]
pub(crate) unsafe fn try_fast_int_unary(
    ctx: &mut RtContext,
    at: &AtomTable,
    a: Word,
    is_abs: bool,
) -> Option<Word> {
    let (sign, limbs) = {
        let mut ba = [0u64; 1];
        // SAFETY: Caller guarantees `a` is a live word in `ctx.heap`.
        let sa = unsafe { word_as_big_slice(ctx, a, &mut ba)? };
        if is_abs { abs_slice(sa) } else { neg_slice(sa) }
    };
    Some(or_atom(
        emit_word(&mut ctx.heap, sign, limbs.as_slice()),
        at.alloc_failed,
    ))
}

/// Evaluates `Int`/`BigInt` addition (`op == 1`) or subtraction (`op == 2`) directly on `&[u64]`.
///
/// # Safety
/// Caller guarantees `a` and `b` are live words in `ctx.heap`.
#[inline]
#[expect(unsafe_code, reason = "direct &[u64] BigInt add/sub on raw Words")]
pub(crate) unsafe fn try_fast_int_addsub(
    ctx: &mut RtContext,
    op: u32,
    at: &AtomTable,
    a: Word,
    b: Word,
) -> Option<Word> {
    let (sign, limbs) = {
        let (mut ba, mut bb) = ([0u64; 1], [0u64; 1]);
        // SAFETY: Caller guarantees `a` and `b` are live words in `ctx.heap`.
        let (sa, sb) = unsafe {
            (
                word_as_big_slice(ctx, a, &mut ba)?,
                word_as_big_slice(ctx, b, &mut bb)?,
            )
        };
        match op {
            1 => add_slices(sa, sb),
            2 => sub_slices(sa, sb),
            _ => return None,
        }
    };
    Some(or_atom(
        emit_word(&mut ctx.heap, sign, limbs.as_slice()),
        at.alloc_failed,
    ))
}

/// Evaluates `Int`/`BigInt` multiplication directly on `&[u64]`.
///
/// # Safety
/// Caller guarantees `a` and `b` are live words in `ctx.heap`.
#[inline]
#[expect(unsafe_code, reason = "direct &[u64] BigInt mul on raw Words")]
pub(crate) unsafe fn try_fast_int_mul(
    ctx: &mut RtContext,
    at: &AtomTable,
    a: Word,
    b: Word,
) -> Option<Word> {
    let (sign, limbs) = {
        let (mut ba, mut bb) = ([0u64; 1], [0u64; 1]);
        // SAFETY: Caller guarantees `a` and `b` are live words in `ctx.heap`.
        let (sa, sb) = unsafe {
            (
                word_as_big_slice(ctx, a, &mut ba)?,
                word_as_big_slice(ctx, b, &mut bb)?,
            )
        };
        mul_slices(sa, sb)
    };
    Some(or_atom(
        emit_word(&mut ctx.heap, sign, limbs.as_slice()),
        at.alloc_failed,
    ))
}

/// Evaluates `Int`/`BigInt` Euclidean div (`op == 4`) or positive rem (`op == 5`) on `&[u64]`.
///
/// # Safety
/// Caller guarantees `a` and `b` are live words in `ctx.heap`.
#[inline]
#[expect(unsafe_code, reason = "direct &[u64] BigInt div/rem on raw Words")]
pub(crate) unsafe fn try_fast_int_divmod(
    ctx: &mut RtContext,
    op: u32,
    at: &AtomTable,
    a: Word,
    b: Word,
) -> Option<Word> {
    let res = {
        let (mut ba, mut bb) = ([0u64; 1], [0u64; 1]);
        // SAFETY: Caller guarantees `a` and `b` are live words in `ctx.heap`.
        let (sa, sb) = unsafe {
            (
                word_as_big_slice(ctx, a, &mut ba)?,
                word_as_big_slice(ctx, b, &mut bb)?,
            )
        };
        match op {
            4 => div_euclid_slices(sa, sb),
            5 => rem_positive_slices(sa, sb),
            _ => return None,
        }
    };
    Some(match res {
        Ok((sign, limbs)) => or_atom(
            emit_word(&mut ctx.heap, sign, limbs.as_slice()),
            at.alloc_failed,
        ),
        Err(_) => Word::atom(at.div_by_zero),
    })
}

/// Dispatches `Int`/`BigInt` binary opcodes `1..=5` directly onto `zed_rt::bigint_fast`.
///
/// # Safety
/// Caller guarantees `a` and `b` are live words in `ctx.heap`.
#[inline]
#[expect(
    unsafe_code,
    reason = "direct &[u64] BigInt binary dispatch on raw Words"
)]
pub(crate) unsafe fn try_fast_int_binary(
    ctx: &mut RtContext,
    op: u32,
    at: &AtomTable,
    a: Word,
    b: Word,
) -> Option<Word> {
    // SAFETY: Caller guarantees `a` and `b` are live words in `ctx.heap`.
    unsafe {
        match op {
            1 | 2 => try_fast_int_addsub(ctx, op, at, a, b),
            3 => try_fast_int_mul(ctx, at, a, b),
            4 | 5 => try_fast_int_divmod(ctx, op, at, a, b),
            _ => None,
        }
    }
}

/// Evaluates `Int`/`BigInt` equality directly on `&[u64]` limbs with zero allocation.
///
/// # Safety
/// Caller guarantees `a` and `b` are live words in `ctx.heap`.
#[inline]
#[expect(unsafe_code, reason = "direct &[u64] BigInt equality on raw Words")]
pub(crate) unsafe fn try_fast_int_eq(ctx: &RtContext, a: Word, b: Word) -> Option<bool> {
    let (mut ba, mut bb) = ([0u64; 1], [0u64; 1]);
    // SAFETY: Caller guarantees `a` and `b` are live words in `ctx.heap`.
    let (sa, sb) = unsafe {
        (
            word_as_big_slice(ctx, a, &mut ba)?,
            word_as_big_slice(ctx, b, &mut bb)?,
        )
    };
    Some(bigint_fast::eq_slices(sa, sb))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[expect(
        unsafe_code,
        reason = "unit testing direct &[u64] BigInt bridge guards"
    )]
    fn rt_bigint_covers_all_fallback_and_non_int_guards() {
        let mut ctx = RtContext::new(64);
        let at = AtomTable {
            div_by_zero: 102,
            alloc_failed: 103,
            ..AtomTable::default()
        };
        let i7 = Word::int(7);
        let i0 = Word::int(0);
        let non_int = Word::bool(true);
        // SAFETY: All words are inline scalars valid with `ctx`.
        unsafe {
            assert_eq!(try_fast_int_cmp(&ctx, non_int, i7), None);
            assert_eq!(try_fast_int_cmp(&ctx, i7, non_int), None);
            assert_eq!(try_fast_int_unary(&mut ctx, &at, non_int, false), None);
            assert_eq!(try_fast_int_unary(&mut ctx, &at, i7, true), Some(i7));
            assert_eq!(try_fast_int_addsub(&mut ctx, 1, &at, non_int, i7), None);
            assert_eq!(try_fast_int_addsub(&mut ctx, 1, &at, i7, non_int), None);
            assert_eq!(try_fast_int_addsub(&mut ctx, 99, &at, i7, i7), None);
            assert_eq!(try_fast_int_mul(&mut ctx, &at, non_int, i7), None);
            assert_eq!(try_fast_int_mul(&mut ctx, &at, i7, non_int), None);
            assert_eq!(try_fast_int_divmod(&mut ctx, 4, &at, non_int, i7), None);
            assert_eq!(try_fast_int_divmod(&mut ctx, 4, &at, i7, non_int), None);
            assert_eq!(try_fast_int_divmod(&mut ctx, 99, &at, i7, i7), None);
            assert_eq!(
                try_fast_int_divmod(&mut ctx, 4, &at, i7, i0),
                Some(Word::atom(at.div_by_zero))
            );
            assert_eq!(try_fast_int_binary(&mut ctx, 99, &at, i7, i7), None);
            assert_eq!(try_fast_int_binary(&mut ctx, 1, &at, i7, i0), Some(i7));
            assert_eq!(try_fast_int_binary(&mut ctx, 3, &at, i7, i0), Some(i0));
            assert_eq!(try_fast_int_binary(&mut ctx, 5, &at, i7, i7), Some(i0));
            assert_eq!(try_fast_int_eq(&ctx, non_int, i7), None);
            assert_eq!(try_fast_int_eq(&ctx, i7, non_int), None);
            assert_eq!(try_fast_int_eq(&ctx, i7, i7), Some(true));
        }
    }
}
