//! Direct `&[u64]` `u128`-limb BigInt arithmetic fast path.
//!
//! Operates directly on `RtHeap`'s native little-endian base-`2^64` limb slices
//! with stack-first scratch buffers (`[u64; 32]`, 2048 bits) and single-allocation
//! result emission, auto-demoting results that fit in inline `Word::int(i64)`.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use crate::heap::{RtError, RtHeap};
use crate::owned::OwnedWord;
use crate::word::Word;

/// Stack scratch capacity in 64-bit limbs (2048 bits) before spilling to `Vec<u64>`.
pub const SMALL_SCRATCH_LIMBS: usize = 32;

/// Borrowed canonical sign-magnitude integer in little-endian base-`2^64` limbs.
///
/// `sign` is `-1`, `0`, or `1`, and `limbs` has no trailing zero words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BigSlice<'a> {
    /// Sign of the integer: `-1` (negative), `0` (zero), or `1` (positive).
    pub sign: i8,
    /// Little-endian base-`2^64` magnitude limbs with no trailing zeros.
    pub limbs: &'a [u64],
}

impl<'a> BigSlice<'a> {
    /// Constructs a canonical `BigSlice` from a sign and little-endian limbs.
    #[inline]
    #[must_use]
    pub fn from_parts(sign: i8, limbs: &'a [u64]) -> Self {
        let trimmed = trim_limbs(limbs);
        if trimmed.is_empty() || sign == 0 {
            Self {
                sign: 0,
                limbs: &[],
            }
        } else {
            Self {
                sign: if sign > 0 { 1 } else { -1 },
                limbs: trimmed,
            }
        }
    }

    /// Borrows an inline `i64` as a zero-allocation `BigSlice` backed by a 1-limb buffer.
    #[inline]
    #[must_use]
    pub fn from_i64(value: i64, buf: &'a mut [u64; 1]) -> Self {
        if value == 0 {
            Self {
                sign: 0,
                limbs: &[],
            }
        } else {
            buf[0] = value.unsigned_abs();
            Self {
                sign: if value > 0 { 1 } else { -1 },
                limbs: &buf[..1],
            }
        }
    }
}

#[path = "bigint_fast_div.rs"]
mod bigint_fast_div;
pub use self::bigint_fast_div::{BigDivError, div_euclid_slices, rem_positive_slices};

/// Stack-first limb scratch buffer that avoids heap allocation up to 2048 bits.
#[expect(
    clippy::large_enum_variant,
    reason = "inline 2048-bit stack scratch avoids heap allocation on hot path"
)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BigScratch {
    /// Inline fixed-size stack buffer `(storage, active_len)`.
    Stack([u64; SMALL_SCRATCH_LIMBS], usize),
    /// Heap fallback for integers exceeding [`SMALL_SCRATCH_LIMBS`] limbs.
    Heap(Vec<u64>),
}

impl BigScratch {
    /// Allocates a zero-initialized scratch buffer of `len` limbs.
    #[inline]
    #[must_use]
    pub fn zeroed(len: usize) -> Self {
        if len <= SMALL_SCRATCH_LIMBS {
            Self::Stack([0; SMALL_SCRATCH_LIMBS], len)
        } else {
            Self::Heap(vec![0; len])
        }
    }

    /// Copies a limb slice into a scratch buffer.
    #[inline]
    #[must_use]
    pub fn from_slice(src: &[u64]) -> Self {
        let trimmed = trim_limbs(src);
        if trimmed.len() <= SMALL_SCRATCH_LIMBS {
            let mut buf = [0u64; SMALL_SCRATCH_LIMBS];
            buf[..trimmed.len()].copy_from_slice(trimmed);
            Self::Stack(buf, trimmed.len())
        } else {
            Self::Heap(trimmed.to_vec())
        }
    }

    /// Returns the active limb slice.
    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[u64] {
        match self {
            Self::Stack(buf, len) => &buf[..*len],
            Self::Heap(vec) => vec.as_slice(),
        }
    }

    /// Returns a mutable view of the active limbs.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [u64] {
        match self {
            Self::Stack(buf, len) => &mut buf[..*len],
            Self::Heap(vec) => vec.as_mut_slice(),
        }
    }

    /// Appends one limb, spilling from stack to heap only if needed.
    #[inline]
    pub fn push(&mut self, limb: u64) {
        match self {
            Self::Stack(buf, len) if *len < SMALL_SCRATCH_LIMBS => {
                buf[*len] = limb;
                *len += 1;
            }
            Self::Stack(buf, len) => {
                let mut vec = Vec::with_capacity(*len + 1);
                vec.extend_from_slice(&buf[..*len]);
                vec.push(limb);
                *self = Self::Heap(vec);
            }
            Self::Heap(vec) => vec.push(limb),
        }
    }

    /// Trims trailing zero limbs in place.
    #[inline]
    pub fn trim(&mut self) {
        match self {
            Self::Stack(buf, len) => {
                while *len > 0 && buf[*len - 1] == 0 {
                    *len -= 1;
                }
            }
            Self::Heap(vec) => {
                while vec.last() == Some(&0) {
                    vec.pop();
                }
            }
        }
    }

    /// Returns `true` when the magnitude is zero.
    #[inline]
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.as_slice().is_empty()
    }
}

/// Strips trailing zero limbs from a little-endian slice.
#[inline]
#[must_use]
pub fn trim_limbs(limbs: &[u64]) -> &[u64] {
    let mut len = limbs.len();
    while len > 0 && limbs[len - 1] == 0 {
        len -= 1;
    }
    &limbs[..len]
}

/// Converts a sign-magnitude limb slice into an exact `i64` if it fits in `i64::MIN..=i64::MAX`.
#[inline]
#[must_use]
pub fn to_i64_exact(sign: i8, limbs: &[u64]) -> Option<i64> {
    let trimmed = trim_limbs(limbs);
    if trimmed.is_empty() || sign == 0 {
        return Some(0);
    }
    if trimmed.len() != 1 {
        return None;
    }
    let mag = trimmed[0];
    if sign > 0 {
        (mag <= i64::MAX as u64).then_some(mag as i64)
    } else {
        (mag <= (i64::MAX as u64) + 1).then_some(mag.wrapping_neg() as i64)
    }
}

/// Emits an [`OwnedWord`] from `(sign, limbs)`, auto-demoting to inline `OwnedWord::int(i64)`
/// when exact and otherwise performing a single `RtHeap::alloc_bigint_owned` allocation.
#[inline]
pub fn emit_owned(heap: &mut RtHeap, sign: i8, limbs: &[u64]) -> Result<OwnedWord, RtError> {
    let trimmed = trim_limbs(limbs);
    if let Some(small) = to_i64_exact(sign, trimmed) {
        return Ok(OwnedWord::int(small));
    }
    heap.alloc_bigint_owned(sign, trimmed)
}

/// Emits a raw [`Word`] from `(sign, limbs)`, auto-demoting to inline `Word::int(i64)` when exact
/// and otherwise performing a single `RtHeap::alloc_bigint` allocation.
#[inline]
pub fn emit_word(heap: &mut RtHeap, sign: i8, limbs: &[u64]) -> Result<Word, RtError> {
    emit_owned(heap, sign, limbs).map(OwnedWord::into_raw_word)
}

/// Compares two unsigned little-endian limb magnitudes.
#[inline]
#[must_use]
pub fn cmp_mag(a: &[u64], b: &[u64]) -> Ordering {
    let a = trim_limbs(a);
    let b = trim_limbs(b);
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
    }
    Ordering::Equal
}

/// Exact equality on two borrowed `BigSlice` values without heap allocation.
#[inline]
#[must_use]
pub fn eq_slices(a: BigSlice<'_>, b: BigSlice<'_>) -> bool {
    a.sign == b.sign && a.limbs == b.limbs
}

/// Exact total ordering on two borrowed `BigSlice` values without heap allocation.
#[inline]
#[must_use]
pub fn cmp_slices(a: BigSlice<'_>, b: BigSlice<'_>) -> Ordering {
    if a.sign != b.sign {
        return a.sign.cmp(&b.sign);
    }
    if a.sign == 0 {
        return Ordering::Equal;
    }
    let mag = cmp_mag(a.limbs, b.limbs);
    if a.sign > 0 { mag } else { mag.reverse() }
}

/// Unary negation on a borrowed `BigSlice`.
#[inline]
#[must_use]
pub fn neg_slice(a: BigSlice<'_>) -> (i8, BigScratch) {
    (-a.sign, BigScratch::from_slice(a.limbs))
}

/// Unary absolute value on a borrowed `BigSlice`.
#[inline]
#[must_use]
pub fn abs_slice(a: BigSlice<'_>) -> (i8, BigScratch) {
    let sign = if a.sign == 0 { 0 } else { 1 };
    (sign, BigScratch::from_slice(a.limbs))
}

/// Unsigned magnitude addition `a + b` using `u128` carry propagation.
fn add_mag(a: &[u64], b: &[u64]) -> BigScratch {
    let max_len = a.len().max(b.len());
    let mut out = BigScratch::zeroed(max_len);
    let dst = out.as_mut_slice();
    let mut carry = 0u128;
    for (i, slot) in dst.iter_mut().enumerate() {
        let av = u128::from(a.get(i).copied().unwrap_or(0));
        let bv = u128::from(b.get(i).copied().unwrap_or(0));
        let sum = av + bv + carry;
        *slot = sum as u64;
        carry = sum >> 64;
    }
    if carry != 0 {
        out.push(carry as u64);
    }
    out.trim();
    out
}

/// Unsigned magnitude subtraction `a - b`, requiring `a >= b`.
pub(crate) fn sub_mag(a: &[u64], b: &[u64]) -> BigScratch {
    let mut out = BigScratch::zeroed(a.len());
    let dst = out.as_mut_slice();
    let mut borrow = 0u64;
    for (i, slot) in dst.iter_mut().enumerate() {
        let av = a[i];
        let bv = b.get(i).copied().unwrap_or(0);
        let (d1, b1) = av.overflowing_sub(bv);
        let (d2, b2) = d1.overflowing_sub(borrow);
        *slot = d2;
        borrow = u64::from(b1) + u64::from(b2);
    }
    out.trim();
    out
}

/// Increments an unsigned magnitude in place by 1.
pub(crate) fn inc_mag_in_place(buf: &mut BigScratch) {
    let mut carry = 1u64;
    for limb in buf.as_mut_slice() {
        let (sum, ov) = limb.overflowing_add(carry);
        *limb = sum;
        carry = u64::from(ov);
        if carry == 0 {
            return;
        }
    }
    if carry != 0 {
        buf.push(carry);
    }
}

/// Signed addition `a + b` directly on `&[u64]` limbs.
#[must_use]
pub fn add_slices(a: BigSlice<'_>, b: BigSlice<'_>) -> (i8, BigScratch) {
    if a.sign == 0 {
        return (b.sign, BigScratch::from_slice(b.limbs));
    }
    if b.sign == 0 {
        return (a.sign, BigScratch::from_slice(a.limbs));
    }
    if a.sign == b.sign {
        return (a.sign, add_mag(a.limbs, b.limbs));
    }
    match cmp_mag(a.limbs, b.limbs) {
        Ordering::Equal => (0, BigScratch::zeroed(0)),
        Ordering::Greater => (a.sign, sub_mag(a.limbs, b.limbs)),
        Ordering::Less => (b.sign, sub_mag(b.limbs, a.limbs)),
    }
}

/// Signed subtraction `a - b` directly on `&[u64]` limbs.
#[inline]
#[must_use]
pub fn sub_slices(a: BigSlice<'_>, b: BigSlice<'_>) -> (i8, BigScratch) {
    add_slices(
        a,
        BigSlice {
            sign: -b.sign,
            limbs: b.limbs,
        },
    )
}

/// Unsigned magnitude multiplication `a * b` using `u128` products.
fn mul_mag(a: &[u64], b: &[u64]) -> BigScratch {
    if a.len() == 1 && b.len() == 1 {
        let prod = u128::from(a[0]) * u128::from(b[0]);
        let hi = (prod >> 64) as u64;
        let mut out = BigScratch::zeroed(if hi == 0 { 1 } else { 2 });
        let dst = out.as_mut_slice();
        dst[0] = prod as u64;
        if hi != 0 {
            dst[1] = hi;
        }
        return out;
    }
    let mut out = BigScratch::zeroed(a.len() + b.len());
    let dst = out.as_mut_slice();
    for (i, &av) in a.iter().enumerate() {
        if av == 0 {
            continue;
        }
        let ai = u128::from(av);
        let mut carry = 0u128;
        for (j, &bv) in b.iter().enumerate() {
            let prod = ai * u128::from(bv) + u128::from(dst[i + j]) + carry;
            dst[i + j] = prod as u64;
            carry = prod >> 64;
        }
        dst[i + b.len()] = carry as u64;
    }
    out.trim();
    out
}

/// Signed multiplication `a * b` directly on `&[u64]` limbs.
#[must_use]
pub fn mul_slices(a: BigSlice<'_>, b: BigSlice<'_>) -> (i8, BigScratch) {
    if a.sign == 0 || b.sign == 0 {
        return (0, BigScratch::zeroed(0));
    }
    let sign = if a.sign == b.sign { 1 } else { -1 };
    (sign, mul_mag(a.limbs, b.limbs))
}

#[cfg(test)]
#[path = "bigint_fast_tests.rs"]
mod tests;
