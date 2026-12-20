//! Unit tests for `abi_bytes_mut`.

use crate::abi_bytes_mut::*;
use crate::{RtContext, Word};

fn pack(oob: u32, tm: u32) -> u64 {
    u64::from(oob) | (u64::from(tm) << 32)
}

#[expect(unsafe_code, reason = "unit testing C-ABI entrypoints directly")]
#[test]
fn abi_bytes_mut_full_roundtrip_oob_and_null_ctx() {
    let mut ctx = RtContext::new(256);
    let p: *mut RtContext = &mut ctx;
    let atoms = pack(101, 102);
    let oob = Word::atom(101);
    let tm = Word::atom(102);
    let z = Word::int(0);
    // SAFETY: `p` is an exclusively borrowed `RtContext` and all `Word`s belong to `ctx.heap`.
    unsafe {
        assert_eq!(
            zed_rt_bytes_with_cap_w(std::ptr::null_mut(), z.tag(), z.payload(), atoms),
            tm
        );
        let c64 = Word::int(64);
        let b0 = zed_rt_bytes_with_cap_w(p, c64.tag(), c64.payload(), atoms);
        let v1 = Word::int(0x42);
        let b1 = zed_rt_bytes_push_w(p, b0.tag(), b0.payload(), v1.tag(), v1.payload(), atoms, 1);
        let u32v = Word::int(0x0403_0201);
        let b2 = zed_rt_bytes_push_u32_le_w(
            p,
            b1.tag(),
            b1.payload(),
            u32v.tag(),
            u32v.payload(),
            atoms,
            1,
        );
        let big = ctx.heap.alloc_bigint(1, &[0xFE00_1122_3344_5566]).unwrap();
        let b3 = zed_rt_bytes_push_u64_le_w(
            p,
            b2.tag(),
            b2.payload(),
            big.tag(),
            big.payload(),
            atoms,
            1,
        );
        let src = ctx.heap.alloc_bytes(&[9, 8, 7, 6]).unwrap();
        let (i1, i3) = (Word::int(1), Word::int(3));
        let b4 = zed_rt_bytes_append_slice_w(
            p,
            b3.tag(),
            b3.payload(),
            src.tag(),
            src.payload(),
            i1.tag(),
            i1.payload(),
            i3.tag(),
            i3.payload(),
            atoms,
            1,
        );
        let b5 = zed_rt_bytes_set_at_w(
            p,
            b4.tag(),
            b4.payload(),
            z.tag(),
            z.payload(),
            i3.tag(),
            i3.payload(),
            atoms,
            1,
        );
        let i5 = Word::int(5);
        let b6 = zed_rt_bytes_shift_range_w(
            p,
            b5.tag(),
            b5.payload(),
            i1.tag(),
            i1.payload(),
            i1.tag(),
            i1.payload(),
            i3.tag(),
            i3.payload(),
            atoms,
            0,
        );
        let g4 =
            zed_rt_bytes_get_u32_le_w(p, b6.tag(), b6.payload(), i1.tag(), i1.payload(), atoms);
        assert_eq!(g4, u32v);
        let g8 =
            zed_rt_bytes_get_u64_le_w(p, b6.tag(), b6.payload(), i5.tag(), i5.payload(), atoms);
        assert!(ctx.heap.bigint_parts_inner(g8).is_ok());

        // OOB on owned slot 0 must release without leaking
        let bad = Word::int(-1);
        assert_eq!(
            zed_rt_bytes_with_cap_w(p, bad.tag(), bad.payload(), atoms),
            oob
        );
        assert_eq!(
            zed_rt_bytes_get_u32_le_w(p, b6.tag(), b6.payload(), bad.tag(), bad.payload(), atoms),
            oob
        );
        assert_eq!(
            zed_rt_bytes_get_u64_le_w(p, b6.tag(), b6.payload(), bad.tag(), bad.payload(), atoms),
            oob
        );
        assert_eq!(
            zed_rt_bytes_set_at_w(
                p,
                b6.tag(),
                b6.payload(),
                bad.tag(),
                bad.payload(),
                i1.tag(),
                i1.payload(),
                atoms,
                0,
            ),
            oob
        );
        ctx.heap.release_live(g8);
        ctx.heap.release_live(big);
        ctx.heap.release_live(src);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[expect(
    unsafe_code,
    reason = "unit testing C-ABI error/atom/null/unique=0 paths"
)]
#[test]
fn abi_bytes_mut_error_atom_null_and_cow_paths() {
    let mut ctx = RtContext::new(256);
    let p: *mut RtContext = &mut ctx;
    let null: *mut RtContext = std::ptr::null_mut();
    let atoms = pack(101, 102);
    let (oob, tm, err) = (Word::atom(101), Word::atom(102), Word::atom(777));
    let (z, i1, i4, neg, bt) = (
        Word::int(0),
        Word::int(1),
        Word::int(4),
        Word::int(-1),
        Word::bool(true),
    );
    let big0 = ctx.heap.alloc_bigint(0, &[]).unwrap();
    let big_neg = ctx.heap.alloc_bigint(-1, &[1]).unwrap();
    let big_wide = ctx.heap.alloc_bigint(1, &[1, 2]).unwrap();
    let rope = ctx
        .heap
        .alloc_rope_str("0123456789abcdef0123456789")
        .unwrap();
    let src = ctx.heap.alloc_bytes(&[1, 2, 3, 4, 5, 6, 7, 8]).unwrap();
    // SAFETY: `p` is exclusively borrowed and all `Word`s belong to `ctx.heap` (or are scalars).
    unsafe {
        // Null ctx on all 9 entrypoints
        assert_eq!(
            zed_rt_bytes_push_w(null, z.tag(), z.payload(), z.tag(), z.payload(), atoms, 0),
            tm
        );
        assert_eq!(
            zed_rt_bytes_push_u32_le_w(null, z.tag(), z.payload(), z.tag(), z.payload(), atoms, 0),
            tm
        );
        assert_eq!(
            zed_rt_bytes_push_u64_le_w(null, z.tag(), z.payload(), z.tag(), z.payload(), atoms, 0),
            tm
        );
        assert_eq!(
            zed_rt_bytes_append_slice_w(
                null,
                z.tag(),
                z.payload(),
                z.tag(),
                z.payload(),
                z.tag(),
                z.payload(),
                z.tag(),
                z.payload(),
                atoms,
                0
            ),
            tm
        );
        assert_eq!(
            zed_rt_bytes_set_at_w(
                null,
                z.tag(),
                z.payload(),
                z.tag(),
                z.payload(),
                z.tag(),
                z.payload(),
                atoms,
                0
            ),
            tm
        );
        assert_eq!(
            zed_rt_bytes_shift_range_w(
                null,
                z.tag(),
                z.payload(),
                z.tag(),
                z.payload(),
                z.tag(),
                z.payload(),
                z.tag(),
                z.payload(),
                atoms,
                0
            ),
            tm
        );
        assert_eq!(
            zed_rt_bytes_get_u32_le_w(null, z.tag(), z.payload(), z.tag(), z.payload(), atoms),
            tm
        );
        assert_eq!(
            zed_rt_bytes_get_u64_le_w(null, z.tag(), z.payload(), z.tag(), z.payload(), atoms),
            tm
        );

        // Atom propagation, BigInt zero/neg/wide, TypeMismatch on BytesWithCap
        assert_eq!(
            zed_rt_bytes_with_cap_w(p, err.tag(), err.payload(), atoms),
            err
        );
        assert_eq!(
            zed_rt_bytes_with_cap_w(p, bt.tag(), bt.payload(), atoms),
            tm
        );
        assert_eq!(
            zed_rt_bytes_with_cap_w(p, big_neg.tag(), big_neg.payload(), atoms),
            oob
        );
        assert_eq!(
            zed_rt_bytes_with_cap_w(p, big_wide.tag(), big_wide.payload(), atoms),
            oob
        );
        let b_zero = zed_rt_bytes_with_cap_w(p, big0.tag(), big0.payload(), atoms);
        ctx.heap.release_live(b_zero);

        // unique=0 happy paths + atom/oob/type errors on every mutator & getter
        let mk = |c: &mut RtContext| {
            c.heap
                .alloc_bytes(&[10, 20, 30, 40, 50, 60, 70, 80])
                .unwrap()
        };
        let b = mk(&mut ctx);
        let b = zed_rt_bytes_push_w(p, b.tag(), b.payload(), i1.tag(), i1.payload(), atoms, 0);
        let b =
            zed_rt_bytes_push_u32_le_w(p, b.tag(), b.payload(), i4.tag(), i4.payload(), atoms, 0);
        let b =
            zed_rt_bytes_push_u64_le_w(p, b.tag(), b.payload(), i4.tag(), i4.payload(), atoms, 0);
        let b = zed_rt_bytes_append_slice_w(
            p,
            b.tag(),
            b.payload(),
            src.tag(),
            src.payload(),
            z.tag(),
            z.payload(),
            i4.tag(),
            i4.payload(),
            atoms,
            0,
        );
        let b = zed_rt_bytes_set_at_w(
            p,
            b.tag(),
            b.payload(),
            z.tag(),
            z.payload(),
            i1.tag(),
            i1.payload(),
            atoms,
            0,
        );
        let sh = |a: Word, s: Word, d: Word, c: Word, u: u32| {
            zed_rt_bytes_shift_range_w(
                p,
                a.tag(),
                a.payload(),
                s.tag(),
                s.payload(),
                d.tag(),
                d.payload(),
                c.tag(),
                c.payload(),
                atoms,
                u,
            )
        };
        let app = |a: Word, s: Word, lo: Word, hi: Word, u: u32| {
            zed_rt_bytes_append_slice_w(
                p,
                a.tag(),
                a.payload(),
                s.tag(),
                s.payload(),
                lo.tag(),
                lo.payload(),
                hi.tag(),
                hi.payload(),
                atoms,
                u,
            )
        };
        let b = sh(b, z, i1, i4, 1);
        ctx.heap.release_live(b);

        // Atom propagation in slot 0 and borrowed slots
        assert_eq!(
            zed_rt_bytes_push_w(
                p,
                err.tag(),
                err.payload(),
                i1.tag(),
                i1.payload(),
                atoms,
                0
            ),
            err
        );
        let b = mk(&mut ctx);
        assert_eq!(
            zed_rt_bytes_push_w(p, b.tag(), b.payload(), err.tag(), err.payload(), atoms, 0),
            err
        );
        assert_eq!(
            zed_rt_bytes_push_u32_le_w(
                p,
                err.tag(),
                err.payload(),
                i1.tag(),
                i1.payload(),
                atoms,
                0
            ),
            err
        );
        assert_eq!(
            zed_rt_bytes_push_u64_le_w(
                p,
                err.tag(),
                err.payload(),
                i1.tag(),
                i1.payload(),
                atoms,
                0
            ),
            err
        );
        assert_eq!(app(err, src, z, i1, 0), err);
        assert_eq!(
            zed_rt_bytes_set_at_w(
                p,
                err.tag(),
                err.payload(),
                z.tag(),
                z.payload(),
                i1.tag(),
                i1.payload(),
                atoms,
                0
            ),
            err
        );
        assert_eq!(sh(err, z, z, i1, 0), err);
        assert_eq!(
            zed_rt_bytes_get_u32_le_w(p, err.tag(), err.payload(), z.tag(), z.payload(), atoms),
            err
        );
        assert_eq!(
            zed_rt_bytes_get_u64_le_w(p, src.tag(), src.payload(), err.tag(), err.payload(), atoms),
            err
        );

        // OOB & TypeMismatch on push/push_u32/push_u64/append/set/shift/get
        for (val, exp) in [(Word::int(256), oob), (bt, tm)] {
            let b = mk(&mut ctx);
            assert_eq!(
                zed_rt_bytes_push_w(p, b.tag(), b.payload(), val.tag(), val.payload(), atoms, 0),
                exp
            );
        }
        for (val, exp) in [(Word::int(i64::from(u32::MAX) + 1), oob), (bt, tm)] {
            let b = mk(&mut ctx);
            assert_eq!(
                zed_rt_bytes_push_u32_le_w(
                    p,
                    b.tag(),
                    b.payload(),
                    val.tag(),
                    val.payload(),
                    atoms,
                    0
                ),
                exp
            );
        }
        for (val, exp) in [(neg, oob), (bt, tm)] {
            let b = mk(&mut ctx);
            assert_eq!(
                zed_rt_bytes_push_u64_le_w(
                    p,
                    b.tag(),
                    b.payload(),
                    val.tag(),
                    val.payload(),
                    atoms,
                    0
                ),
                exp
            );
        }
        for (lo, hi, exp) in [(bt, i1, tm), (neg, i1, oob)] {
            let b = mk(&mut ctx);
            assert_eq!(app(b, src, lo, hi, 0), exp);
        }
        let b = mk(&mut ctx);
        assert_eq!(
            zed_rt_bytes_set_at_w(
                p,
                b.tag(),
                b.payload(),
                bt.tag(),
                bt.payload(),
                i1.tag(),
                i1.payload(),
                atoms,
                0
            ),
            tm
        );
        for (s, d, c, exp) in [(bt, z, i1, tm), (neg, z, i1, oob)] {
            let b = mk(&mut ctx);
            assert_eq!(sh(b, s, d, c, 0), exp);
        }
        assert_eq!(
            zed_rt_bytes_get_u32_le_w(p, src.tag(), src.payload(), bt.tag(), bt.payload(), atoms),
            tm
        );
        assert_eq!(
            zed_rt_bytes_get_u64_le_w(p, src.tag(), src.payload(), bt.tag(), bt.payload(), atoms),
            tm
        );
        // TagMismatch via non-Bytes heap object -> finish_owned & map_rt_err fallback
        ctx.heap.retain_live(rope);
        assert_eq!(
            zed_rt_bytes_push_w(
                p,
                rope.tag(),
                rope.payload(),
                i1.tag(),
                i1.payload(),
                atoms,
                0
            ),
            tm
        );
        assert_eq!(
            zed_rt_bytes_get_u32_le_w(p, rope.tag(), rope.payload(), z.tag(), z.payload(), atoms),
            tm
        );
        assert_eq!(
            zed_rt_bytes_get_u64_le_w(p, rope.tag(), rope.payload(), z.tag(), z.payload(), atoms),
            tm
        );
        assert_eq!(
            map_rt_err(&crate::RtError::OutOfMemory { bytes: 8 }, atoms),
            Word::atom(crate::word::builtin_atom::ALLOC_FAILED)
        );

        for w in [big0, big_neg, big_wide, rope, src] {
            ctx.heap.release_live(w);
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}
