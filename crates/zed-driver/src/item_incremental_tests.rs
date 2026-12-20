//! Unit and coverage tests for [`super::item_incremental`].

#![forbid(unsafe_code)]

use zed_span::{BytePos, FileId, Span};
use zed_syntax::outline_scan::{OutlineItemKind, RelSpan, scan_outline};

use super::{
    ItemIncrementalCache, ItemIncrementalError, LocalEditOutcome, LocalEditRejectReason,
    hash_outline_item,
};

#[test]
fn full_update_preserves_sibling_hashes_and_relative_spans() -> Result<(), String> {
    let v1 = "f0(x: int) -> int = { x + 1 };\n\
              f1(x: int) -> int = { x * 2 };\n\
              f2(x: int) -> int = { x + 3 };\n";
    let v2 = "// header comment added\n\
              f0(x: int) -> int = { t = x + 100; t * 2 };\n\
              f1(x: int) -> int = { x * 2 };\n\
              f2(x: int) -> int = { x + 3 };\n";

    let mut cache = ItemIncrementalCache::default();
    let s1 = cache.update_source(v1).map_err(|e| format!("{e:?}"))?;
    assert_eq!(s1.epoch, 1);
    assert_eq!(s1.total_items, 3);
    assert_eq!(s1.added_count, 3);
    assert!(!s1.serial_green_fast_path);

    let f1_before = *cache.entry(1).ok_or("missing f1")?;
    let f2_before = *cache.entry(2).ok_or("missing f2")?;

    let s2 = cache.update_source(v2).map_err(|e| format!("{e:?}"))?;
    assert_eq!(s2.epoch, 2);
    assert_eq!(s2.unchanged_count, 2);
    assert_eq!(s2.body_dirty_count, 1);
    assert_eq!(s2.sig_dirty_count, 0);
    assert!(s2.serial_green_fast_path);

    let f1_after = *cache.entry(1).ok_or("missing f1")?;
    let f2_after = *cache.entry(2).ok_or("missing f2")?;
    assert!(f1_after.base_offset > f1_before.base_offset);
    assert_eq!(f1_after.fingerprint, f1_before.fingerprint);
    assert_eq!(f1_after.revision, 1);
    assert_eq!(f2_after.fingerprint, f2_before.fingerprint);
    assert_eq!(f2_after.revision, 1);

    // Identical re-update does not advance epoch.
    let s3 = cache.update_source(v2).map_err(|e| format!("{e:?}"))?;
    assert_eq!(s3.epoch, 2);
    assert_eq!(s3.unchanged_count, 3);
    assert!(s3.serial_green_fast_path);
    Ok(())
}

#[test]
fn full_update_detects_sig_change_add_remove_and_errors() -> Result<(), String> {
    let mut cache = ItemIncrementalCache::with_capacity(4);
    let _ = cache
        .update_source("import std.math;\nf(x: int) -> int = { x };\n")
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(cache.entries().len(), 2);

    // Signature change + item removal.
    let sig = cache
        .update_source("import std.core;\n")
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(sig.sig_dirty_count, 1);
    assert_eq!(sig.removed_count, 1);
    assert!(!sig.serial_green_fast_path);

    // Unbalanced outline fails closed without mutating epoch or entries.
    let prev_epoch = cache.epoch();
    let res = cache.update_source("f(x: int) -> int = { x ");
    assert!(matches!(
        res,
        Err(ItemIncrementalError::UnbalancedOutline { error_count: 1, .. })
    ));
    assert_eq!(cache.epoch(), prev_epoch);
    assert_eq!(cache.entries().len(), 1);
    Ok(())
}

#[test]
fn local_item_edit_o1_fast_path_shift_resolution_and_negative_controls() -> Result<(), String> {
    let src = "f0(x: int) -> int = { x + 1 };\n\
               f1(x: int) -> int = { x + 2 };\n\
               f2(x: int) -> int = { x + 3 };\n\
               f3(x: int) -> int = { x + 4 };\n\
               f4(x: int) -> int = { x + 5 };\n";
    let mut cache = ItemIncrementalCache::with_capacity(8);
    let _ = cache.update_source(src).map_err(|e| format!("{e:?}"))?;
    let f1_orig_base = cache.entry(1).ok_or("missing f1")?.base_offset;
    let f1_name_rel = cache.entry(1).ok_or("missing f1")?.name_rel;

    // 1. No-op local edit -> Unchanged, epoch untouched.
    let no_op = cache.apply_local_item_edit(0, "f0(x: int) -> int = { x + 1 };");
    assert_eq!(
        no_op,
        LocalEditOutcome::Unchanged {
            item_idx: 0,
            epoch: 1
        }
    );

    // 2. Body-only edit growing item 0 by +6 bytes -> BodyOnlyDirty + lazy O(1) shift.
    let edited = "f0(x: int) -> int = { x + 1000000 };";
    let body = cache.apply_local_item_edit(0, edited);
    assert_eq!(
        body,
        LocalEditOutcome::BodyOnlyDirty {
            item_idx: 0,
            epoch: 2,
            byte_delta: 6,
        }
    );
    assert_eq!(cache.effective_base_offset(1), Some(f1_orig_base + 6));
    assert_eq!(
        cache.resolve_file_span(FileId(3), 1, f1_name_rel),
        Some(Span::new(
            FileId(3),
            BytePos(f1_orig_base + 6 + f1_name_rel.start),
            BytePos(f1_orig_base + 6 + f1_name_rel.end),
        ))
    );
    assert_eq!(
        cache.resolve_file_span(FileId(3), 99, RelSpan::new(0, 1)),
        None
    );

    // 3. Repeated edit on same anchor merges delta in place.
    let body2 = cache.apply_local_item_edit(0, "f0(x: int) -> int = { x + 99 };");
    assert!(matches!(
        body2,
        LocalEditOutcome::BodyOnlyDirty {
            item_idx: 0,
            byte_delta: -5,
            ..
        }
    ));
    assert_eq!(cache.effective_base_offset(1), Some(f1_orig_base + 1));

    // 4. Signature change -> SignatureDirty.
    let sig = cache.apply_local_item_edit(0, "f0(x: int, y: int) -> int = { x + y };");
    assert!(matches!(
        sig,
        LocalEditOutcome::SignatureDirty { item_idx: 0, .. }
    ));

    // 5. Fail-closed negative controls:
    assert_eq!(
        cache.apply_local_item_edit(99, "g() -> int = { 1 };"),
        LocalEditOutcome::FallbackFullScanRequired(LocalEditRejectReason::IndexOutOfBounds)
    );
    assert_eq!(
        cache.apply_local_item_edit(0, "f0(x: int) -> int = { x "),
        LocalEditOutcome::FallbackFullScanRequired(LocalEditRejectReason::UnbalancedOutline)
    );
    assert_eq!(
        cache.apply_local_item_edit(0, "a() -> int = { 1 }; b() -> int = { 2 };"),
        LocalEditOutcome::FallbackFullScanRequired(LocalEditRejectReason::ItemCountChanged)
    );

    // 6. Fill remaining 3 shift anchors (indices 1, 2, 3), then 5th distinct anchor (index 4) fails closed.
    let _ = cache.apply_local_item_edit(1, "f1(x: int) -> int = { x + 222 };");
    let _ = cache.apply_local_item_edit(2, "f2(x: int) -> int = { x + 333 };");
    let _ = cache.apply_local_item_edit(3, "f3(x: int) -> int = { x + 444 };");
    assert_eq!(
        cache.apply_local_item_edit(4, "f4(x: int) -> int = { x + 555 };"),
        LocalEditOutcome::FallbackFullScanRequired(LocalEditRejectReason::ShiftTableFull)
    );

    // Direct hash_outline_item check on body-less item.
    let imp_scan = scan_outline("import a.b;");
    let fp = hash_outline_item("import a.b;", &imp_scan.items[0]);
    assert_eq!(fp.kind, OutlineItemKind::Import);
    Ok(())
}
