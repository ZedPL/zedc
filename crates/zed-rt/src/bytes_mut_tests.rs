//! Unit tests for `bytes_mut`.

#![forbid(unsafe_code)]

use crate::{OwnedWord, RtError, RtHeap, Word};

#[test]
fn unique_in_place_builder_zero_alloc_and_shift() -> Result<(), RtError> {
    let mut h = RtHeap::new();
    h.set_assert_unique_poison(true);
    let b0 = h.bytes_with_cap(128)?;
    let allocs_before = h.stats().total_allocs;
    let b1 = h.bytes_push_byte_unique_inner(b0, 0xAA)?;
    let b2 = h.bytes_push_u32_le_unique_inner(b1, 0x0403_0201)?;
    let b3 = h.bytes_push_u64_le_unique_inner(b2, 0x1122_3344_5566_7788)?;
    let src = h.alloc_bytes(&[10, 20, 30, 40, 50])?;
    let allocs_mid = h.stats().total_allocs;
    let b4 = h.bytes_append_slice_unique_inner(b3, src, 1, 4)?;
    let b5 = h.bytes_set_at_unique_inner(b4, 0, 0xBB)?;
    let b6 = h.bytes_shift_range_unique_inner(b5, 1, 2, 4)?;
    let b7 = h.bytes_shift_range_unique_inner(b6, 2, 1, 4)?;
    assert_eq!(h.stats().total_allocs, allocs_mid);
    assert_eq!(allocs_mid, allocs_before);
    assert_eq!(h.bytes_get_u32_le_inner(b7, 1)?, 0x0403_0201);
    assert_eq!(h.bytes_get_u64_le_inner(b7, 5)?, 0x1122_3344_5566_7704);
    assert_eq!(h.bytes_get_inner(b7, 0)?, 0xBB);
    assert_eq!(h.bytes_as_slice_inner(b7)?[13..16], [20, 30, 40]);
    assert_eq!(h.unique_poison_trips(), 0);
    h.dec_rc_inner(b7)?;
    h.dec_rc_inner(src)?;
    assert_eq!(h.live_objects(), 0);
    Ok(())
}

#[test]
fn shared_cow_growth_small_bytes_and_poison_control() -> Result<(), RtError> {
    let mut h = RtHeap::new();
    h.set_assert_unique_poison(true);
    // SmallBytes fast paths + promotion
    let s0 = h.bytes_with_cap(4)?;
    let s1 = h.bytes_push_byte_unique_inner(s0, 1)?;
    let s2 = h.bytes_push_u32_le_unique_inner(s1, 0x0504_0302)?;
    let s3 = h.bytes_set_at_inner(s2, 0, 9)?;
    let s4 = h.bytes_shift_range_inner(s3, 1, 2, 3)?;
    let src = h.alloc_bytes(&[7u8; 20])?;
    let s5 = h.bytes_append_slice_inner(s4, src, 0, 16)?;
    assert_eq!(h.bytes_len_inner(s5)?, 21);

    // Shared CoW preserves original snapshot
    h.inc_rc_inner(s5)?;
    let cow_set = h.bytes_set_at_inner(s5, 0, 0x77)?;
    assert_eq!(h.bytes_get_inner(s5, 0)?, 9);
    assert_eq!(h.bytes_get_inner(cow_set, 0)?, 0x77);
    h.inc_rc_inner(cow_set)?;
    let cow_sh = h.bytes_shift_range_inner(cow_set, 0, 2, 4)?;
    assert_ne!(cow_sh, cow_set);
    h.inc_rc_inner(cow_sh)?;
    let cow_ap = h.bytes_append_slice_inner(cow_sh, src, 0, 4)?;
    assert_eq!(h.bytes_len_inner(cow_ap)?, 25);

    // Poisoned-heap negative control: forged Unique on rc == 2 trips oracle!
    h.inc_rc_inner(cow_ap)?;
    assert!(h.bytes_push_byte_unique_inner(cow_ap, 1).is_err());
    assert_eq!(h.unique_poison_trips(), 1);
    h.dec_rc_inner(cow_ap)?;

    // Out-of-bounds checks leave live_objects clean
    assert!(h.bytes_set_at_inner(cow_ap, 999, 1).is_err());
    assert!(h.bytes_shift_range_inner(cow_ap, 0, 999, 1).is_err());
    assert!(h.bytes_append_slice_inner(cow_ap, src, 10, 5).is_err());
    assert!(h.bytes_set_at_inner(s0, 0, 1).is_err());
    assert!(h.bytes_shift_range_inner(s0, 0, 1, 1).is_err());

    for w in [s5, cow_set, cow_sh, cow_ap, src] {
        h.dec_rc_inner(w)?;
    }
    assert_eq!(h.live_objects(), 0);
    Ok(())
}

#[test]
fn subslice_shared_buf_owned_api_and_all_unique_poison_guards() -> Result<(), RtError> {
    let mut h = RtHeap::new();
    h.set_assert_unique_poison(true);

    // Owned safe API: bytes_append_slice_owned, bytes_set_at_owned, bytes_shift_range_owned.
    let ow0 = h.alloc_bytes_owned(&[1u8; 20])?;
    let ow_src = h.alloc_bytes_owned(&[2, 3, 4, 5])?;
    let ow1 = h.bytes_append_slice_owned(ow0, &ow_src, 1, 3)?;
    let ow2 = h.bytes_set_at_owned(ow1, 0, 9)?;
    let ow3 = h.bytes_shift_range_owned(ow2, 0, 2, 4)?;
    // Empty append (start == end) fast path
    let ow4 = h.bytes_append_slice_owned(ow3, &ow_src, 2, 2)?;
    assert_eq!(h.bytes_len_inner(ow4.as_raw_word())?, 22);
    h.release(ow4).map_err(|e| e.into_parts().1)?;
    h.release(ow_src).map_err(|e| e.into_parts().1)?;

    // Unique BytesSlice pointing into a SHARED underlying BytesBuf (via bytes_slice_inner):
    // mutating the unique slice triggers in-place slice-header reuse with fresh BytesBuf!
    let base = h.alloc_bytes(&[10u8; 32])?;
    let sub1 = h.bytes_slice_inner(base, 0, 20)?; // offset+len != buf.len AND shared buf!
    let sub1_mut = h.bytes_set_at_inner(sub1, 0, 99)?;
    assert_eq!(sub1_mut, sub1); // reused slice header in place!
    assert_eq!(h.bytes_get_inner(base, 0)?, 10);
    let sub2 = h.bytes_slice_inner(base, 2, 22)?;
    let sub2_sh = h.bytes_shift_range_inner(sub2, 0, 4, 4)?;
    assert_eq!(sub2_sh, sub2);
    let sub3 = h.bytes_slice_inner(base, 0, 20)?;
    let sub3_ap = h.bytes_append_slice_inner(sub3, base, 0, 8)?;
    assert_eq!(h.bytes_len_inner(sub3_ap)?, 28);
    // SmallBytes -> heap promotion via push_u64_le + empty append on small bytes
    let sm = h.alloc_bytes(&[1, 2, 3])?;
    let sm_eq = h.bytes_append_slice_inner(sm, base, 0, 0)?;
    assert_eq!(sm_eq, sm);
    let sm_grow = h.bytes_push_u64_le_inner(sm, 0x0102_0304_0506_0708)?;
    let sm_grow2 = h.bytes_push_u64_le_inner(sm_grow, 0x0807_0605_0403_0201)?;
    assert_eq!(h.bytes_len_inner(sm_grow2)?, 19);

    // Poisoned-heap audit on all 5 remaining *_unique_inner methods
    h.inc_rc_inner(base)?;
    assert!(h.bytes_push_u32_le_unique_inner(base, 1).is_err());
    assert!(h.bytes_push_u64_le_unique_inner(base, 1).is_err());
    assert!(h.bytes_append_slice_unique_inner(base, base, 0, 1).is_err());
    assert!(h.bytes_set_at_unique_inner(base, 0, 1).is_err());
    assert!(h.bytes_shift_range_unique_inner(base, 0, 1, 1).is_err());
    assert_eq!(h.unique_poison_trips(), 5);
    h.dec_rc_inner(base)?;

    // TagMismatch (non-Bytes heap object) & checked_add overflow in check_shift
    let rope = h.alloc_rope_str("0123456789abcdef0123456789")?;
    assert!(h.bytes_set_at_inner(rope, 0, 1).is_err());
    assert!(h.bytes_shift_range_inner(base, usize::MAX, 0, 1).is_err());
    assert!(h.bytes_shift_range_inner(base, 0, usize::MAX, 1).is_err());
    assert!(h.bytes_push_byte_inner(rope, 1).is_err());
    assert!(h.bytes_append_slice_inner(rope, base, 0, 1).is_err());

    for w in [base, sub1_mut, sub2_sh, sub3_ap, sm_grow2, rope] {
        h.dec_rc_inner(w)?;
    }
    assert_eq!(h.live_objects(), 0);
    Ok(())
}

#[test]
fn oom_error_arms_cross_heap_and_unique_subslice_append() -> Result<(), RtError> {
    let mut h_err = RtHeap::new();
    let mut other = RtHeap::new();
    // Cross-heap & OOB errors on owned APIs
    let ow_src_other = other.alloc_bytes_owned(&[2u8; 20])?;
    let ow_a = h_err.alloc_bytes_owned(&[1u8; 20])?;
    assert!(
        h_err
            .bytes_append_slice_owned(ow_a, &ow_src_other, 0, 1)
            .is_err()
    );
    let ow_b = other.alloc_bytes_owned(&[2u8; 20])?;
    let ow_src_h = h_err.alloc_bytes_owned(&[1u8; 20])?;
    assert!(
        h_err
            .bytes_append_slice_owned(ow_b, &ow_src_h, 0, 1)
            .is_err()
    );
    assert!(
        h_err
            .bytes_append_slice_owned(OwnedWord::int(0), &ow_src_h, 0, 99)
            .is_err()
    );
    let ow_c = other.alloc_bytes_owned(&[2u8; 20])?;
    assert!(h_err.bytes_set_at_owned(ow_c, 0, 1).is_err());
    assert!(h_err.bytes_set_at_owned(OwnedWord::int(0), 99, 1).is_err());
    let ow_d = other.alloc_bytes_owned(&[2u8; 20])?;
    assert!(h_err.bytes_shift_range_owned(ow_d, 0, 1, 1).is_err());
    assert!(
        h_err
            .bytes_shift_range_owned(OwnedWord::int(0), 0, 99, 1)
            .is_err()
    );
    h_err.release(ow_src_h).map_err(|e| e.into_parts().1)?;
    other.release(ow_src_other).map_err(|e| e.into_parts().1)?;

    let mut h = RtHeap::new();

    // Scalar/wrong-tag errors & no-op shift fast path
    let base = h.alloc_bytes(&[10u8; 32])?;
    let rope = h.alloc_rope_str("0123456789abcdef0123456789")?;
    assert!(h.bytes_push_u32_le_unique_inner(Word::int(0), 1).is_err());
    assert!(h.bytes_set_at_inner(Word::int(0), 0, 1).is_err());
    assert!(h.bytes_shift_range_inner(Word::int(0), 0, 1, 1).is_err());
    assert!(h.bytes_shift_range_inner(rope, 0, 0, 1).is_err());
    assert!(h.bytes_append_slice_inner(base, rope, 0, 1).is_err());
    assert!(h.bytes_append_slice_inner(rope, base, 0, 0).is_err());
    assert_eq!(h.bytes_shift_range_inner(base, 0, 0, 0)?, base);
    assert_eq!(h.bytes_shift_range_inner(base, 2, 2, 4)?, base);

    // Unique BytesSlice on a unique BytesBuf with offset+len != hdr.len hits unique_append_buf None
    let sub = h.bytes_slice_inner(base, 0, 16)?;
    h.dec_rc_inner(base)?;
    let sub_ap = h.bytes_append_slice_inner(sub, sub, 0, 4)?;
    assert_eq!(h.bytes_len_inner(sub_ap)?, 20);
    h.dec_rc_inner(sub_ap)?;
    h.dec_rc_inner(rope)?;
    assert_eq!(h.live_objects(), 0);

    // OOM sweeps across SmallBytes promotion, wrap_buf inspect_err, unique grow, shared CoW paths
    for delta in (0u64..=256).step_by(8) {
        let mut t = RtHeap::with_memory_limit(delta);
        if let Ok(sm) = t.alloc_bytes(&[1, 2, 3]) {
            let _ = t.bytes_push_u64_le_unique_inner(sm, 0x0102_0304_0506_0708);
        }
    }
    for delta in (0u64..=320).step_by(8) {
        let mut t = RtHeap::with_memory_limit(240 + delta);
        if let (Ok(b), Ok(src)) = (t.alloc_bytes(&[5u8; 32]), t.alloc_bytes(&[6u8; 32])) {
            let _ = t.inc_rc_inner(b);
            let _ = t.bytes_append_slice_inner(b, src, 0, 16);
            let _ = t.bytes_set_at_inner(b, 0, 9);
            let _ = t.bytes_shift_range_inner(b, 0, 4, 8);
        }
    }
    for delta in (0u64..=256).step_by(8) {
        let mut t = RtHeap::with_memory_limit(128 + delta);
        if let Ok(b) = t.alloc_bytes(&[5u8; 32]) {
            let _ = t.bytes_push_u64_le_unique_inner(b, 0x1122_3344_5566_7788);
        }
    }
    Ok(())
}
