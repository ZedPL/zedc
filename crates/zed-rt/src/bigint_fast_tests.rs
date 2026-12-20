//! Unit tests for `bigint_fast` direct `&[u64]` `u128` arithmetic.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use super::*;

fn as_slice(sign: i8, buf: &BigScratch) -> BigSlice<'_> {
    BigSlice::from_parts(sign, buf.as_slice())
}

#[test]
fn canonical_slices_and_i64_roundtrip() {
    let mut b1 = [0u64; 1];
    let z = BigSlice::from_i64(0, &mut b1);
    assert_eq!(
        z,
        BigSlice {
            sign: 0,
            limbs: &[]
        }
    );
    assert_eq!(BigSlice::from_parts(1, &[0, 0]), z);
    assert_eq!(BigSlice::from_parts(0, &[123]), z);

    let mut b2 = [0u64; 1];
    let pos = BigSlice::from_i64(i64::MAX, &mut b2);
    assert_eq!(pos.sign, 1);
    assert_eq!(to_i64_exact(pos.sign, pos.limbs), Some(i64::MAX));

    let mut b3 = [0u64; 1];
    let min = BigSlice::from_i64(i64::MIN, &mut b3);
    assert_eq!(min.sign, -1);
    assert_eq!(min.limbs, &[1u64 << 63]);
    assert_eq!(to_i64_exact(min.sign, min.limbs), Some(i64::MIN));

    assert_eq!(to_i64_exact(1, &[1u64 << 63]), None);
    assert_eq!(to_i64_exact(-1, &[(1u64 << 63) + 1]), None);
    assert_eq!(to_i64_exact(1, &[1, 1]), None);
    assert_eq!(to_i64_exact(0, &[999]), Some(0));
}

#[test]
fn scratch_stack_and_heap_spill_and_trim() {
    let mut s = BigScratch::zeroed(SMALL_SCRATCH_LIMBS);
    for (i, slot) in s.as_mut_slice().iter_mut().enumerate() {
        *slot = (i as u64) + 1;
    }
    assert!(matches!(s, BigScratch::Stack(_, SMALL_SCRATCH_LIMBS)));
    s.push(99);
    assert!(matches!(s, BigScratch::Heap(_)));
    assert_eq!(s.as_slice().len(), SMALL_SCRATCH_LIMBS + 1);
    s.push(0);
    s.push(0);
    s.trim();
    assert_eq!(s.as_slice().len(), SMALL_SCRATCH_LIMBS + 1);

    let wide = vec![7u64; SMALL_SCRATCH_LIMBS + 4];
    let mut h = BigScratch::from_slice(&wide);
    assert!(matches!(h, BigScratch::Heap(_)));
    h.as_mut_slice()[SMALL_SCRATCH_LIMBS + 3] = 0;
    h.trim();
    assert_eq!(h.as_slice().len(), SMALL_SCRATCH_LIMBS + 3);

    let mut small = BigScratch::from_slice(&[1, 2, 0, 0]);
    assert!(matches!(small, BigScratch::Stack(_, 2)));
    small.push(0);
    small.trim();
    assert_eq!(small.as_slice(), &[1, 2]);
}

#[test]
fn emit_word_demotes_small_and_allocates_big_and_respects_oom() {
    let mut heap = RtHeap::new();
    let w_zero = emit_word(&mut heap, 0, &[]).expect("zero");
    assert_eq!(w_zero.as_int(), Some(0));
    assert_eq!(heap.live_objects(), 0);

    let w_min = emit_word(&mut heap, -1, &[1u64 << 63]).expect("i64::MIN");
    assert_eq!(w_min.as_int(), Some(i64::MIN));
    assert_eq!(heap.live_objects(), 0);

    let w_big = emit_owned(&mut heap, 1, &[1u64 << 63]).expect("i64::MAX + 1");
    assert!(w_big.is_heap_ptr());
    assert_eq!(heap.live_objects(), 1);
    heap.release(w_big).expect("release");
    assert_eq!(heap.live_objects(), 0);

    let mut tiny = RtHeap::with_memory_limit(16);
    assert!(emit_word(&mut tiny, 1, &[1, 2, 3, 4]).is_err());
}

#[test]
fn cmp_eq_neg_abs_cover_all_sign_and_length_cases() {
    let z = BigSlice::from_parts(0, &[]);
    let p1 = BigSlice::from_parts(1, &[10]);
    let p2 = BigSlice::from_parts(1, &[20]);
    let p_big = BigSlice::from_parts(1, &[1, 1]);
    let n1 = BigSlice::from_parts(-1, &[10]);
    let n2 = BigSlice::from_parts(-1, &[20]);

    assert!(eq_slices(z, z));
    assert!(!eq_slices(p1, n1));
    assert_eq!(cmp_slices(z, z), Ordering::Equal);
    assert_eq!(cmp_slices(n1, p1), Ordering::Less);
    assert_eq!(cmp_slices(p1, n1), Ordering::Greater);
    assert_eq!(cmp_slices(p1, p2), Ordering::Less);
    assert_eq!(cmp_slices(p2, p1), Ordering::Greater);
    assert_eq!(cmp_slices(p2, p_big), Ordering::Less);
    assert_eq!(cmp_slices(p_big, p2), Ordering::Greater);
    assert_eq!(cmp_slices(p1, p1), Ordering::Equal);
    assert_eq!(cmp_slices(n1, n2), Ordering::Greater);
    assert_eq!(cmp_slices(n2, n1), Ordering::Less);

    let (ns, nb) = neg_slice(p_big);
    assert_eq!(ns, -1);
    assert_eq!(nb.as_slice(), &[1, 1]);
    let (as_z, ab_z) = abs_slice(z);
    assert_eq!(as_z, 0);
    assert!(ab_z.is_zero());
    let (as_n, ab_n) = abs_slice(n2);
    assert_eq!(as_n, 1);
    assert_eq!(ab_n.as_slice(), &[20]);
}

#[test]
fn add_sub_mul_cover_carries_borrows_and_wide_operands() {
    let z = BigSlice::from_parts(0, &[]);
    let max2 = BigSlice::from_parts(1, &[u64::MAX, u64::MAX]);
    let one = BigSlice::from_parts(1, &[1]);
    let neg_one = BigSlice::from_parts(-1, &[1]);

    assert_eq!(add_slices(z, max2).1.as_slice(), max2.limbs);
    assert_eq!(add_slices(max2, z).1.as_slice(), max2.limbs);

    let (s, sum) = add_slices(max2, one);
    assert_eq!(s, 1);
    assert_eq!(sum.as_slice(), &[0, 0, 1]);

    let (ds, diff) = sub_slices(as_slice(s, &sum), one);
    assert_eq!(ds, 1);
    assert_eq!(diff.as_slice(), &[u64::MAX, u64::MAX]);

    let (zs, zbuf) = add_slices(one, neg_one);
    assert_eq!(zs, 0);
    assert!(zbuf.is_zero());

    let (ns, nbuf) = sub_slices(one, max2);
    assert_eq!(ns, -1);
    assert_eq!(nbuf.as_slice(), &[u64::MAX - 1, u64::MAX]);

    // 1x1 mul fitting in 1 limb and spilling to 2 limbs, plus zero and multi-limb with 0 word.
    assert!(mul_slices(z, max2).1.is_zero());
    assert!(mul_slices(max2, z).1.is_zero());
    assert_eq!(
        mul_slices(
            BigSlice::from_parts(1, &[6]),
            BigSlice::from_parts(-1, &[7])
        ),
        (-1, BigScratch::from_slice(&[42]))
    );
    let (ms, mb) = mul_slices(
        BigSlice::from_parts(1, &[u64::MAX]),
        BigSlice::from_parts(1, &[u64::MAX]),
    );
    assert_eq!(ms, 1);
    assert_eq!(mb.as_slice(), &[1, u64::MAX - 1]);

    let sparse = BigSlice::from_parts(1, &[3, 0, 5]);
    let (ps, pb) = mul_slices(sparse, BigSlice::from_parts(-1, &[2, 1]));
    assert_eq!(ps, -1);
    assert_eq!(pb.as_slice(), &[6, 3, 10, 5]);

    // Wide > 32 limbs heap path for add and mul.
    let wide_a = vec![u64::MAX; SMALL_SCRATCH_LIMBS + 2];
    let (ws, wb) = add_slices(BigSlice::from_parts(1, &wide_a), one);
    assert_eq!(ws, 1);
    assert_eq!(wb.as_slice().len(), SMALL_SCRATCH_LIMBS + 3);
    assert_eq!(wb.as_slice()[SMALL_SCRATCH_LIMBS + 2], 1);
}

#[test]
fn div_euclid_and_rem_positive_single_and_knuth_multi_limb() {
    let z = BigSlice::from_parts(0, &[]);
    let pos = BigSlice::from_parts(1, &[7]);
    let neg = BigSlice::from_parts(-1, &[7]);
    let d_pos = BigSlice::from_parts(1, &[3]);
    let d_neg = BigSlice::from_parts(-1, &[3]);

    assert_eq!(div_euclid_slices(pos, z), Err(BigDivError::DivByZero));
    assert_eq!(
        rem_positive_slices(pos, z),
        Err(BigDivError::NonPositiveModulus)
    );
    assert_eq!(
        rem_positive_slices(pos, d_neg),
        Err(BigDivError::NonPositiveModulus)
    );
    assert_eq!(div_euclid_slices(z, d_pos).expect("0/3").0, 0);
    assert_eq!(rem_positive_slices(z, d_pos).expect("0%3").0, 0);

    // Negative dividend Euclidean adjustment with both +b and -b.
    assert_eq!(
        div_euclid_slices(neg, d_pos).expect("-7/3"),
        (-1, BigScratch::from_slice(&[3]))
    );
    assert_eq!(
        div_euclid_slices(neg, d_neg).expect("-7/-3"),
        (1, BigScratch::from_slice(&[3]))
    );
    assert_eq!(
        rem_positive_slices(neg, d_pos).expect("-7%3"),
        (1, BigScratch::from_slice(&[2]))
    );
    assert_eq!(
        rem_positive_slices(BigSlice::from_parts(-1, &[6]), d_pos)
            .expect("-6%3")
            .0,
        0
    );

    // Trigger inc_mag_in_place carry out of u64::MAX limb when adjusting negative Euclidean quotient.
    let huge_neg = BigSlice::from_parts(-1, &[1, u64::MAX]);
    let (qs, qb) = div_euclid_slices(huge_neg, BigSlice::from_parts(1, &[1, 1])).expect("div");
    let (rs, rb) = rem_positive_slices(huge_neg, BigSlice::from_parts(1, &[1, 1])).expect("rem");
    let (prod_s, prod_b) = mul_slices(as_slice(qs, &qb), BigSlice::from_parts(1, &[1, 1]));
    let (rec_s, rec_b) = add_slices(as_slice(prod_s, &prod_b), as_slice(rs, &rb));
    assert_eq!(as_slice(rec_s, &rec_b), huge_neg);

    // Single-limb divisor exact and inexact, plus |u| < |v|.
    let u_small = BigSlice::from_parts(1, &[5]);
    assert_eq!(
        div_euclid_slices(u_small, BigSlice::from_parts(1, &[1, 1]))
            .expect("lt")
            .0,
        0
    );
    assert_eq!(
        rem_positive_slices(u_small, BigSlice::from_parts(1, &[1, 1]))
            .expect("lt")
            .1
            .as_slice(),
        &[5]
    );

    // Knuth Algorithm D with shift == 0 AND add-back underflow trigger.
    let u_addback = BigSlice::from_parts(1, &[0, 0, u64::MAX - 1, (1u64 << 63) - 1]);
    let v_addback = BigSlice::from_parts(1, &[u64::MAX, u64::MAX, 1u64 << 63]);
    let (qa_s, qa_b) = div_euclid_slices(u_addback, v_addback).expect("knuth addback div");
    let (ra_s, ra_b) = rem_positive_slices(u_addback, v_addback).expect("knuth addback rem");
    assert_eq!(cmp_slices(as_slice(ra_s, &ra_b), v_addback), Ordering::Less);
    let (pa_s, pa_b) = mul_slices(as_slice(qa_s, &qa_b), v_addback);
    let (reca_s, reca_b) = add_slices(as_slice(pa_s, &pa_b), as_slice(ra_s, &ra_b));
    assert_eq!(as_slice(reca_s, &reca_b), u_addback);
    // Guaranteed Knuth D add-back (b1 || b2): v1 == 0 skips qhat loop, v0 == u64::MAX causes borrow.
    let u_ab2 = BigSlice::from_parts(1, &[0, 0, 1u64 << 63, (1u64 << 63) - 1]);
    let v_ab2 = BigSlice::from_parts(1, &[u64::MAX, 0, 1u64 << 63]);
    let (qab_s, qab_b) = div_euclid_slices(u_ab2, v_ab2).expect("knuth b1||b2 div");
    let (rab_s, rab_b) = rem_positive_slices(u_ab2, v_ab2).expect("knuth b1||b2 rem");
    assert_eq!(cmp_slices(as_slice(rab_s, &rab_b), v_ab2), Ordering::Less);
    let (pab_s, pab_b) = mul_slices(as_slice(qab_s, &qab_b), v_ab2);
    let (rec2_s, rec2_b) = add_slices(as_slice(pab_s, &pab_b), as_slice(rab_s, &rab_b));
    assert_eq!(as_slice(rec2_s, &rec2_b), u_ab2);

    // Knuth Algorithm D with shift > 0 and multi-limb quotient & remainder.
    let u_shift = BigSlice::from_parts(
        1,
        &[
            0xdead_beef_cafe_babe,
            0x1234_5678_9abc_def0,
            0xffff_0000_ffff_0000,
            0x0001_2345_6789_abcd,
        ],
    );
    let v_shift = BigSlice::from_parts(1, &[0x00ff_00ff_00ff_00ff, 0x0000_0000_0000_0007]);
    let (qs2, qb2) = div_euclid_slices(u_shift, v_shift).expect("knuth shift div");
    let (rs2, rb2) = rem_positive_slices(u_shift, v_shift).expect("knuth shift rem");
    assert_eq!(cmp_slices(as_slice(rs2, &rb2), v_shift), Ordering::Less);
    let (p2s, p2b) = mul_slices(as_slice(qs2, &qb2), v_shift);
    let (r2s, r2b) = add_slices(as_slice(p2s, &p2b), as_slice(rs2, &rb2));
    assert_eq!(as_slice(r2s, &r2b), u_shift);
}
