//! Unit tests for pure single-failure slim shims, bitwise/pow/bool shims, and
//! canonical `Rat` unary neg/abs (`rt_arith_pure.rs`, `rt_arith_slim.rs`).

use std::ptr;

use zed_num::{Int, Rat};
use zed_rt::{RtContext, Word, builtin_atom};

use crate::abi_map::{AtomTable, F32_OP_FLAG};
use crate::rt_arith::{int_to_word, rat_to_word, word_to_rat};
use crate::rt_arith_slim::pure::{
    eval_unary_rat, zed_jit_prim_bool_bin_pure, zed_jit_prim_f64_bin_pure,
    zed_jit_prim_f64_eq_pure, zed_jit_prim_f64_ord_pure, zed_jit_prim_int_addsub_pure,
    zed_jit_prim_int_bit_pure, zed_jit_prim_int_divmod_pure, zed_jit_prim_int_eq_pure,
    zed_jit_prim_int_mul_pure, zed_jit_prim_int_ord_pure, zed_jit_prim_int_pow_pure,
    zed_jit_prim_str_concat_pure,
};
use crate::rt_arith_slim::{zed_jit_prim_bool_bin, zed_jit_prim_int_bit, zed_jit_prim_int_pow};

type BinShim =
    unsafe extern "C" fn(*mut RtContext, u32, *const AtomTable, u64, u64, u64, u64) -> Word;

fn atoms() -> AtomTable {
    AtomTable {
        type_mismatch: 101,
        div_by_zero: 102,
        alloc_failed: 103,
        errs: 104,
        invalid: 105,
        int_overflow: 106,
        ..AtomTable::default()
    }
}

#[expect(unsafe_code, reason = "helper for calling C-ABI pure shims in tests")]
unsafe fn call(f: BinShim, c: &mut RtContext, op: u32, at: &AtomTable, a: Word, b: Word) -> Word {
    // SAFETY: Caller supplies valid `c`, `at`, and live words `a`, `b`.
    unsafe {
        f(
            c,
            op,
            at,
            a.tag(),
            a.payload_bits(),
            b.tag(),
            b.payload_bits(),
        )
    }
}

#[test]
#[expect(unsafe_code, reason = "unit-testing C-ABI pure & split slim shims")]
fn pure_and_split_shims_cover_happy_bigint_failure_and_error_paths() {
    let mut ctx = RtContext::new(64);
    let at = atoms();
    let tm = Word::atom(at.type_mismatch);
    let (fail_a, fail_b) = (Word::atom(500), Word::atom(501));
    let (i7, i3, i0, im1) = (Word::int(7), Word::int(3), Word::int(0), Word::int(-1));
    let (f2, f4, fnan) = (Word::f64(2.5), Word::f64(4.0), Word::f64(f64::NAN));
    let (bt, bf) = (Word::bool(true), Word::bool(false));
    let big1 = int_to_word(&mut ctx, &Int::from(i64::MAX).add(&Int::from(5)));
    let big2 = int_to_word(&mut ctx, &Int::from(i64::MAX).add(&Int::from(5)));
    let big_neg = int_to_word(&mut ctx, &Int::from(i64::MIN).sub(&Int::from(5)));
    let s1 = ctx.heap.alloc_rope_str("hi").unwrap();
    let s2 = ctx.heap.alloc_rope_str("!").unwrap();

    // SAFETY: `ctx`, `at`, and all words are valid and live in `ctx.heap`.
    unsafe {
        let all_shims: [BinShim; 15] = [
            zed_jit_prim_str_concat_pure,
            zed_jit_prim_int_addsub_pure,
            zed_jit_prim_int_mul_pure,
            zed_jit_prim_int_divmod_pure,
            zed_jit_prim_int_bit_pure,
            zed_jit_prim_int_pow_pure,
            zed_jit_prim_int_ord_pure,
            zed_jit_prim_int_eq_pure,
            zed_jit_prim_f64_bin_pure,
            zed_jit_prim_f64_ord_pure,
            zed_jit_prim_f64_eq_pure,
            zed_jit_prim_bool_bin_pure,
            zed_jit_prim_int_bit,
            zed_jit_prim_int_pow,
            zed_jit_prim_bool_bin,
        ];
        for f in all_shims {
            assert_eq!(
                f(ptr::null_mut(), 1, &raw const at, 0, 0, 0, 0),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );
        }

        let cat = call(zed_jit_prim_str_concat_pure, &mut ctx, 1, &at, s1, s2);
        assert_eq!(ctx.heap.rope_to_string(cat).unwrap(), "hi!");
        ctx.heap.dec_rc(cat).unwrap();
        assert_eq!(
            call(zed_jit_prim_str_concat_pure, &mut ctx, 1, &at, fail_a, s2),
            fail_a
        );
        assert_eq!(
            call(zed_jit_prim_str_concat_pure, &mut ctx, 1, &at, s1, fail_b),
            fail_b
        );
        assert_eq!(
            call(zed_jit_prim_str_concat_pure, &mut ctx, 1, &at, i7, s2),
            tm
        );

        // Int addsub/mul/divmod/ord/eq pure (inline + BigInt + error paths)
        assert_eq!(
            call(zed_jit_prim_int_addsub_pure, &mut ctx, 1, &at, i7, i3),
            Word::int(10)
        );
        assert_eq!(
            call(zed_jit_prim_int_addsub_pure, &mut ctx, 2, &at, i7, i3),
            Word::int(4)
        );
        assert_eq!(
            call(zed_jit_prim_int_addsub_pure, &mut ctx, 99, &at, i7, i3),
            tm
        );
        assert_eq!(
            call(zed_jit_prim_int_addsub_pure, &mut ctx, 99, &at, big1, i3),
            tm
        );
        assert_eq!(
            call(zed_jit_prim_int_addsub_pure, &mut ctx, 1, &at, f2, i3),
            tm
        );
        let bsum = call(zed_jit_prim_int_addsub_pure, &mut ctx, 1, &at, big1, i3);
        let bdiff = call(zed_jit_prim_int_addsub_pure, &mut ctx, 2, &at, big1, i3);
        let bmul = call(zed_jit_prim_int_mul_pure, &mut ctx, 3, &at, big1, i3);
        for w in [bsum, bdiff, bmul] {
            assert!(w.is_heap_ptr());
            ctx.heap.dec_rc(w).unwrap();
        }
        assert_eq!(
            call(zed_jit_prim_int_mul_pure, &mut ctx, 3, &at, i7, i3),
            Word::int(21)
        );
        assert_eq!(
            call(zed_jit_prim_int_mul_pure, &mut ctx, 3, &at, f2, i3),
            tm
        );
        assert_eq!(
            call(zed_jit_prim_int_divmod_pure, &mut ctx, 4, &at, i7, i3),
            Word::int(2)
        );
        assert_eq!(
            call(zed_jit_prim_int_divmod_pure, &mut ctx, 5, &at, i7, i3),
            Word::int(1)
        );
        assert_eq!(
            call(zed_jit_prim_int_divmod_pure, &mut ctx, 4, &at, i7, i0),
            Word::atom(at.div_by_zero)
        );
        assert_eq!(
            call(zed_jit_prim_int_divmod_pure, &mut ctx, 99, &at, i7, i3),
            tm
        );
        assert_eq!(
            call(zed_jit_prim_int_divmod_pure, &mut ctx, 4, &at, f2, i3),
            tm
        );

        // Int ord & eq pure
        for (op, exp) in [(11, true), (12, true), (13, false), (14, false)] {
            assert_eq!(
                call(zed_jit_prim_int_ord_pure, &mut ctx, op, &at, i3, i7),
                Word::bool(exp)
            );
            assert_eq!(
                call(zed_jit_prim_int_ord_pure, &mut ctx, op, &at, i3, big1),
                Word::bool(exp)
            );
        }
        assert_eq!(
            call(zed_jit_prim_int_ord_pure, &mut ctx, 99, &at, i3, i7),
            tm
        );
        assert_eq!(
            call(zed_jit_prim_int_ord_pure, &mut ctx, 11, &at, f2, i7),
            tm
        );
        assert_eq!(call(zed_jit_prim_int_eq_pure, &mut ctx, 9, &at, i7, i7), bt);
        assert_eq!(
            call(zed_jit_prim_int_eq_pure, &mut ctx, 10, &at, i7, i3),
            bt
        );
        assert_eq!(
            call(zed_jit_prim_int_eq_pure, &mut ctx, 9, &at, big1, big2),
            bt
        );
        assert_eq!(
            call(zed_jit_prim_int_eq_pure, &mut ctx, 9, &at, i7, big1),
            bf
        );
        assert_eq!(
            call(zed_jit_prim_int_eq_pure, &mut ctx, 99, &at, i7, i7),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        // Bitwise, shifts, pow, bool (both pure and merging variants)
        for f in [zed_jit_prim_int_bit_pure, zed_jit_prim_int_bit] {
            assert_eq!(call(f, &mut ctx, 19, &at, i7, i3), Word::int(3));
            assert_eq!(call(f, &mut ctx, 20, &at, i7, i3), Word::int(7));
            assert_eq!(call(f, &mut ctx, 21, &at, i7, i3), Word::int(4));
            assert_eq!(call(f, &mut ctx, 23, &at, i3, Word::int(2)), Word::int(12));
            assert_eq!(call(f, &mut ctx, 24, &at, i7, Word::int(1)), Word::int(3));
            assert_eq!(call(f, &mut ctx, 23, &at, i3, im1), Word::atom(at.invalid));
            assert_eq!(call(f, &mut ctx, 24, &at, i3, im1), Word::atom(at.invalid));
            assert_eq!(call(f, &mut ctx, 23, &at, i0, Word::int(70)), i0);
            assert_eq!(
                call(f, &mut ctx, 23, &at, i3, big1),
                Word::atom(at.int_overflow)
            );
            assert_eq!(
                call(f, &mut ctx, 23, &at, i3, Word::int(2_000_000)),
                Word::atom(at.int_overflow)
            );
            let bshl = call(f, &mut ctx, 23, &at, i3, Word::int(63));
            assert!(bshl.is_heap_ptr());
            ctx.heap.dec_rc(bshl).unwrap();
            let bshr = call(f, &mut ctx, 24, &at, big1, Word::int(2));
            assert!(bshr.as_int().is_some());
            assert_eq!(call(f, &mut ctx, 24, &at, big1, Word::int(200)), i0);
            assert_eq!(call(f, &mut ctx, 24, &at, big_neg, Word::int(200)), im1);
            let band = call(f, &mut ctx, 19, &at, big1, big2);
            let bor = call(f, &mut ctx, 20, &at, big1, big2);
            let bxor = call(f, &mut ctx, 21, &at, big1, big2);
            for w in [band, bor, bxor] {
                ctx.heap.dec_rc(w).unwrap();
            }
            assert_eq!(call(f, &mut ctx, 99, &at, big1, big2), tm);
            assert_eq!(call(f, &mut ctx, 19, &at, f2, i3), tm);
        }
        let merged_bit = call(zed_jit_prim_int_bit, &mut ctx, 19, &at, fail_a, fail_b);
        assert!(merged_bit.is_heap_ptr());
        ctx.heap.dec_rc(merged_bit).unwrap();

        for f in [zed_jit_prim_int_pow_pure, zed_jit_prim_int_pow] {
            assert_eq!(call(f, &mut ctx, 8, &at, i3, Word::int(4)), Word::int(81));
            assert_eq!(call(f, &mut ctx, 8, &at, i3, im1), Word::atom(at.invalid));
            assert_eq!(
                call(f, &mut ctx, 8, &at, i3, Word::int(2_000_000)),
                Word::atom(at.int_overflow)
            );
            assert_eq!(call(f, &mut ctx, 8, &at, f2, i3), tm);
        }
        for f in [zed_jit_prim_bool_bin_pure, zed_jit_prim_bool_bin] {
            assert_eq!(call(f, &mut ctx, 15, &at, bt, bf), bf);
            assert_eq!(call(f, &mut ctx, 16, &at, bt, bf), bt);
            assert_eq!(call(f, &mut ctx, 18, &at, bt, bf), bt);
            assert_eq!(call(f, &mut ctx, 99, &at, bt, bf), tm);
            assert_eq!(call(f, &mut ctx, 15, &at, i7, bf), tm);
        }

        // Float pure bin / ord / eq
        for (op, exp) in [(1, 6.5), (2, -1.5), (3, 10.0), (4, 0.625), (5, 2.5)] {
            assert_eq!(
                call(zed_jit_prim_f64_bin_pure, &mut ctx, op, &at, f2, f4).as_f64(),
                Some(exp)
            );
            assert_eq!(
                call(
                    zed_jit_prim_f64_bin_pure,
                    &mut ctx,
                    op | F32_OP_FLAG,
                    &at,
                    f2,
                    f4
                )
                .as_f64(),
                Some(exp)
            );
        }
        assert_eq!(
            call(zed_jit_prim_f64_bin_pure, &mut ctx, 99, &at, f2, f4),
            tm
        );
        assert_eq!(
            call(
                zed_jit_prim_f64_bin_pure,
                &mut ctx,
                99 | F32_OP_FLAG,
                &at,
                f2,
                f4
            ),
            tm
        );
        assert_eq!(
            call(zed_jit_prim_f64_bin_pure, &mut ctx, 1, &at, i7, f4),
            tm
        );
        for (op, exp) in [(11, true), (12, true), (13, false), (14, false)] {
            assert_eq!(
                call(zed_jit_prim_f64_ord_pure, &mut ctx, op, &at, f2, f4),
                Word::bool(exp)
            );
            assert_eq!(
                call(zed_jit_prim_f64_ord_pure, &mut ctx, op, &at, fnan, f4),
                bf
            );
        }
        assert_eq!(
            call(zed_jit_prim_f64_ord_pure, &mut ctx, 99, &at, f2, f4),
            tm
        );
        assert_eq!(
            call(zed_jit_prim_f64_ord_pure, &mut ctx, 11, &at, i7, f4),
            tm
        );
        assert_eq!(call(zed_jit_prim_f64_eq_pure, &mut ctx, 9, &at, f2, f2), bt);
        assert_eq!(
            call(zed_jit_prim_f64_eq_pure, &mut ctx, 10, &at, fnan, fnan),
            bt
        );
        assert_eq!(call(zed_jit_prim_f64_eq_pure, &mut ctx, 9, &at, i7, f2), bf);
        assert_eq!(
            call(zed_jit_prim_f64_eq_pure, &mut ctx, 99, &at, f2, f2),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        // Canonical Rat unary neg/abs without gcd reduction
        let rat_neg = Rat::new(Int::from(-3), Int::from(7)).unwrap();
        let rw = rat_to_word(&mut ctx, &rat_neg);
        let neg_out = eval_unary_rat(&mut ctx, &at, rw, false).unwrap();
        let abs_out = eval_unary_rat(&mut ctx, &at, rw, true).unwrap();
        let expected = Rat::new(Int::from(3), Int::from(7)).unwrap();
        assert_eq!(word_to_rat(&ctx, neg_out), Some(expected.clone()));
        assert_eq!(word_to_rat(&ctx, abs_out), Some(expected));
        assert!(eval_unary_rat(&mut ctx, &at, i7, false).is_none());
        let non_rat_ap = ctx.heap.alloc_atom_payload(500, i7).unwrap();
        assert!(eval_unary_rat(&mut ctx, &at, non_rat_ap, false).is_none());
        ctx.heap.dec_rc(non_rat_ap).unwrap();
        ctx.heap.dec_rc(neg_out).unwrap();
        ctx.heap.dec_rc(abs_out).unwrap();
        ctx.heap.dec_rc(rw).unwrap();

        for w in [big1, big2, big_neg, s1, s2] {
            ctx.heap.dec_rc(w).unwrap();
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
#[expect(unsafe_code, reason = "unit testing C-ABI pure str_eq shim")]
fn pure_str_eq_covers_equal_unequal_same_word_and_errors() {
    let mut ctx = RtContext::new(64);
    let at = AtomTable::default();
    let s1 = ctx.heap.alloc_rope_str("alpha").expect("alloc s1");
    let s2 = ctx.heap.alloc_rope_str("alpha").expect("alloc s2");
    let s3 = ctx.heap.alloc_rope_str("beta").expect("alloc s3");
    let call = |ctx: &mut RtContext, op: u32, a: Word, b: Word| {
        // SAFETY: `ctx`, `&at`, and words `a`, `b` are valid and live for the shim call.
        unsafe {
            super::zed_jit_prim_str_eq_pure(
                ctx,
                op,
                &at,
                a.tag(),
                a.payload_bits(),
                b.tag(),
                b.payload_bits(),
            )
        }
    };
    assert_eq!(call(&mut ctx, 9, s1, s1), Word::bool(true));
    assert_eq!(call(&mut ctx, 10, s1, s1), Word::bool(false));
    assert_eq!(call(&mut ctx, 9, s1, s2), Word::bool(true));
    assert_eq!(call(&mut ctx, 10, s1, s2), Word::bool(false));
    assert_eq!(call(&mut ctx, 9, s1, s3), Word::bool(false));
    assert_eq!(call(&mut ctx, 10, s1, s3), Word::bool(true));
    assert_eq!(call(&mut ctx, 9, s1, Word::int(1)), Word::bool(false));
    assert_eq!(
        call(&mut ctx, 99, s1, s2),
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );
    // SAFETY: Passing null `ctx` exercises the shim's null-context fail-closed guard.
    let null_res = unsafe {
        super::zed_jit_prim_str_eq_pure(
            std::ptr::null_mut(),
            9,
            &at,
            s1.tag(),
            s1.payload_bits(),
            s2.tag(),
            s2.payload_bits(),
        )
    };
    assert_eq!(null_res, Word::atom(builtin_atom::TYPE_MISMATCH));
    // SAFETY: `s1`, `s2`, and `s3` are owned words allocated on `ctx.heap` and released once here.
    unsafe {
        let _ = ctx.heap.dec_rc(s1);
        let _ = ctx.heap.dec_rc(s2);
        let _ = ctx.heap.dec_rc(s3);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit-testing >128-bit BigInt and zero-alloc i128 pure paths"
)]
fn pure_int_shims_cover_i128_zero_alloc_and_wide_bigint_fallbacks() {
    let mut ctx = RtContext::new(64);
    let (at, tm, i0, im1) = (atoms(), Word::atom(101), Word::int(0), Word::int(-1));
    let p135 = Int::from(2_i64).pow_checked(&Int::from(135), 256).unwrap();
    let big = int_to_word(&mut ctx, &p135);
    let bneg = int_to_word(&mut ctx, &p135.neg());
    let m64 = int_to_word(
        &mut ctx,
        &Int::from_bigint((num_bigint::BigInt::from(1u8) << 64) - 1u8),
    );
    // SAFETY: `ctx`, `at`, and all words are live in `ctx.heap`.
    unsafe {
        let bit = zed_jit_prim_int_bit_pure;
        assert_eq!(
            call(bit, &mut ctx, 19, &at, m64, Word::int(255)),
            Word::int(255)
        );
        for (f, op) in [
            (zed_jit_prim_int_addsub_pure as BinShim, 1),
            (zed_jit_prim_int_addsub_pure, 2),
            (zed_jit_prim_int_mul_pure, 3),
            (zed_jit_prim_int_divmod_pure, 4),
            (zed_jit_prim_int_divmod_pure, 5),
            (bit, 19),
            (bit, 20),
            (bit, 21),
        ] {
            let out = call(f, &mut ctx, op, &at, big, big);
            if out.is_heap_ptr() {
                ctx.heap.dec_rc(out).unwrap();
            }
        }
        assert_eq!(
            call(bit, &mut ctx, 23, &at, big, im1),
            Word::atom(at.invalid)
        );
        assert_eq!(
            call(bit, &mut ctx, 24, &at, big, im1),
            Word::atom(at.invalid)
        );
        for op in [23, 24] {
            let w = call(bit, &mut ctx, op, &at, big, Word::int(2));
            assert!(w.is_heap_ptr());
            ctx.heap.dec_rc(w).unwrap();
        }
        assert_eq!(call(bit, &mut ctx, 24, &at, big, Word::int(500)), i0);
        assert_eq!(call(bit, &mut ctx, 24, &at, bneg, Word::int(500)), im1);
        assert_eq!(call(bit, &mut ctx, 99, &at, big, big), tm);
        assert_eq!(
            call(zed_jit_prim_int_ord_pure, &mut ctx, 11, &at, bneg, big),
            Word::bool(true)
        );
        for w in [big, bneg, m64] {
            ctx.heap.dec_rc(w).unwrap();
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}
