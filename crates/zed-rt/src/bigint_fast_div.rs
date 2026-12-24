//! Direct `&[u64]` `u128`-limb BigInt Euclidean division and positive remainder.
//!
//! Uses fast single-limb `u128` division when the divisor fits in 1 limb and
//! Knuth Algorithm D (base `2^64`) for multi-limb divisors.

#![forbid(unsafe_code)]

use crate::bigint_fast::{BigScratch, BigSlice, inc_mag_in_place, sub_mag};

/// Error returned by direct BigInt Euclidean division or positive remainder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BigDivError {
    /// Division by zero.
    DivByZero,
    /// Non-positive modulus (`<= 0`) passed to positive remainder (`mod`).
    NonPositiveModulus,
}

/// Fast single-limb unsigned division `u / d` returning `(q, r)`.
fn div_rem_u64(u: &[u64], d: u64) -> (BigScratch, BigScratch) {
    let mut q = BigScratch::zeroed(u.len());
    let q_mut = q.as_mut_slice();
    let d128 = u128::from(d);
    let mut rem = 0u128;
    for i in (0..u.len()).rev() {
        let cur = (rem << 64) | u128::from(u[i]);
        q_mut[i] = (cur / d128) as u64;
        rem = cur % d128;
    }
    q.trim();
    let r = if rem == 0 {
        BigScratch::zeroed(0)
    } else {
        BigScratch::from_slice(&[rem as u64])
    };
    (q, r)
}

/// Shifts `src` left by `shift` bits (`0 <= shift < 64`), with optional extra top limb.
fn shl_limbs(src: &[u64], shift: u32, extra_top: bool) -> BigScratch {
    let out_len = src.len() + usize::from(extra_top);
    let mut out = BigScratch::zeroed(out_len);
    let dst = out.as_mut_slice();
    if shift == 0 {
        dst[..src.len()].copy_from_slice(src);
        return out;
    }
    let rshift = 64 - shift;
    let mut carry = 0u64;
    for (i, &limb) in src.iter().enumerate() {
        dst[i] = (limb << shift) | carry;
        carry = limb >> rshift;
    }
    if extra_top {
        dst[src.len()] = carry;
    }
    out
}

/// Shifts `src` right by `shift` bits (`0 <= shift < 64`) and trims trailing zeros.
fn shr_limbs(src: &[u64], shift: u32) -> BigScratch {
    let mut out = BigScratch::zeroed(src.len());
    let dst = out.as_mut_slice();
    if shift == 0 {
        dst.copy_from_slice(src);
        out.trim();
        return out;
    }
    let lshift = 64 - shift;
    let mut carry = 0u64;
    for i in (0..src.len()).rev() {
        let limb = src[i];
        dst[i] = (limb >> shift) | carry;
        carry = limb << lshift;
    }
    out.trim();
    out
}

/// Knuth Algorithm D inner step: computes trial quotient digit and subtracts `qhat * vn`.
fn knuth_step(un: &mut [u64], vn: &[u64], j: usize) -> u64 {
    let n = vn.len();
    let num = (u128::from(un[j + n]) << 64) | u128::from(un[j + n - 1]);
    let den = u128::from(vn[n - 1]);
    let mut qhat = num / den;
    let mut rhat = num % den;
    let vn2 = u128::from(vn[n - 2]);
    let un2 = u128::from(un[j + n - 2]);
    while qhat >= (1u128 << 64) || qhat * vn2 > (rhat << 64) | un2 {
        qhat -= 1;
        rhat += den;
        if rhat >= (1u128 << 64) {
            break;
        }
    }
    let mut mul_carry = 0u128;
    let mut sub_borrow = 0u64;
    for (i, &vni) in vn.iter().enumerate() {
        let prod = qhat * u128::from(vni) + mul_carry;
        mul_carry = prod >> 64;
        let (d1, b1) = un[j + i].overflowing_sub(prod as u64);
        let (d2, b2) = d1.overflowing_sub(sub_borrow);
        un[j + i] = d2;
        sub_borrow = u64::from(b1) + u64::from(b2);
    }
    let (d1, b1) = un[j + n].overflowing_sub(mul_carry as u64);
    let (d2, b2) = d1.overflowing_sub(sub_borrow);
    un[j + n] = d2;
    if b1 || b2 {
        qhat -= 1;
        let mut add_carry = 0u64;
        for (i, &vni) in vn.iter().enumerate() {
            let (s1, c1) = un[j + i].overflowing_add(vni);
            let (s2, c2) = s1.overflowing_add(add_carry);
            un[j + i] = s2;
            add_carry = u64::from(c1) + u64::from(c2);
        }
        un[j + n] = un[j + n].wrapping_add(add_carry);
    }
    qhat as u64
}

/// Unsigned magnitude division `u / v` returning `(quotient, remainder)`.
fn div_rem_mag(u: &[u64], v: &[u64]) -> (BigScratch, BigScratch) {
    if u.len() < v.len() {
        return (BigScratch::zeroed(0), BigScratch::from_slice(u));
    }
    if v.len() == 1 {
        return div_rem_u64(u, v[0]);
    }
    let n = v.len();
    let m = u.len() - n;
    let shift = v[n - 1].leading_zeros();
    let vn_buf = shl_limbs(v, shift, false);
    let mut un_buf = shl_limbs(u, shift, true);
    let vn = vn_buf.as_slice();
    let un = un_buf.as_mut_slice();
    let mut q = BigScratch::zeroed(m + 1);
    let q_mut = q.as_mut_slice();
    for j in (0..=m).rev() {
        q_mut[j] = knuth_step(un, vn, j);
    }
    q.trim();
    let r = shr_limbs(&un[..n], shift);
    (q, r)
}

/// Euclidean division quotient `q` satisfying `a = q * b + r` with `0 <= r < |b|`.
pub fn div_euclid_slices(
    a: BigSlice<'_>,
    b: BigSlice<'_>,
) -> Result<(i8, BigScratch), BigDivError> {
    if b.sign == 0 {
        return Err(BigDivError::DivByZero);
    }
    if a.sign == 0 {
        return Ok((0, BigScratch::zeroed(0)));
    }
    let (mut q, r) = div_rem_mag(a.limbs, b.limbs);
    if a.sign < 0 && !r.is_zero() {
        inc_mag_in_place(&mut q);
        let q_sign = if b.sign > 0 { -1 } else { 1 };
        return Ok((q_sign, q));
    }
    let q_sign = if q.is_zero() {
        0
    } else if a.sign == b.sign {
        1
    } else {
        -1
    };
    Ok((q_sign, q))
}

/// Positive Euclidean remainder `a mod m` for strictly positive modulus `m >= 1`.
pub fn rem_positive_slices(
    a: BigSlice<'_>,
    m: BigSlice<'_>,
) -> Result<(i8, BigScratch), BigDivError> {
    if m.sign <= 0 {
        return Err(BigDivError::NonPositiveModulus);
    }
    if a.sign == 0 {
        return Ok((0, BigScratch::zeroed(0)));
    }
    let (_q, r) = div_rem_mag(a.limbs, m.limbs);
    if r.is_zero() {
        return Ok((0, r));
    }
    if a.sign > 0 {
        Ok((1, r))
    } else {
        Ok((1, sub_mag(m.limbs, r.as_slice())))
    }
}
