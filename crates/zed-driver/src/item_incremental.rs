//! Item-level incremental compilation cache backed by the `O(N)` outline
//! scanner (`body-skip`) and item-relative span table.
//!
//! Each top-level item stores domain-separated BLAKE3 [`ItemFingerprint`]s
//! (`header_hash` and `content_hash`) derived solely from its own text and
//! [`RelSpan`] coordinates — never from file-relative `base_offset`s. Editing
//! one function body leaves every sibling item's relative spans and content
//! hashes 100% invariant (serial-green fast path), enabling `O(1)` localized
//! invalidation with zero heap allocations on unchanged cache hits.

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_span::{FileId, Span};
use zed_syntax::outline_scan::{
    OutlineError, OutlineItem, OutlineItemKind, OutlineScan, RelSpan, scan_outline_into,
};

const MAX_SHIFT_ANCHORS: usize = 4;

/// Domain-separated content hashes for a single top-level item.
///
/// Computed exclusively from item-local bytes and [`RelSpan`] offsets so
/// upstream edits that shift file-relative byte offsets never perturb
/// downstream fingerprints.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ItemFingerprint {
    /// Coarse declaration kind.
    pub kind: OutlineItemKind,
    /// BLAKE3 digest of `(kind, name, header, name_rel, header_rel)`.
    pub header_hash: Digest,
    /// BLAKE3 digest of `(kind, full_item_bytes, name_rel, header_rel, body_rel)`.
    pub content_hash: Digest,
}

/// Computes the position-independent [`ItemFingerprint`] for one scanned item.
#[must_use]
pub fn hash_outline_item(source: &str, item: &OutlineItem) -> ItemFingerprint {
    let slice = item.item_slice(source);
    let name = item.name_str(source);
    let header = item.header_str(source);

    let mut hh = Hasher::new(Domain::Ast);
    hh.write_u8(item.kind.tag());
    hh.write_str(name);
    hh.write_str(header);
    hh.write_u32(item.name_rel.start);
    hh.write_u32(item.name_rel.end);
    hh.write_u32(item.header_rel.start);
    hh.write_u32(item.header_rel.end);
    let header_hash = hh.finish();

    let mut ch = Hasher::new(Domain::Source);
    ch.write_u8(item.kind.tag());
    ch.write_str(slice);
    ch.write_u32(item.name_rel.start);
    ch.write_u32(item.name_rel.end);
    ch.write_u32(item.header_rel.start);
    ch.write_u32(item.header_rel.end);
    match item.body_rel {
        Some(b) => {
            ch.write_u8(1);
            ch.write_u32(b.start);
            ch.write_u32(b.end);
        }
        None => ch.write_u8(0),
    }
    let content_hash = ch.finish();

    ItemFingerprint {
        kind: item.kind,
        header_hash,
        content_hash,
    }
}

/// Cached per-item metadata, item-relative spans, and revision epochs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CachedItemEntry {
    /// Coarse declaration kind.
    pub kind: OutlineItemKind,
    /// File-relative byte offset at the most recent full scan.
    pub base_offset: u32,
    /// Byte length of this item.
    pub len: u32,
    /// Item-relative span of the item's identifier.
    pub name_rel: RelSpan,
    /// Item-relative span of the item's signature/header.
    pub header_rel: RelSpan,
    /// Item-relative span of the skipped body, if present.
    pub body_rel: Option<RelSpan>,
    /// Position-independent header and full-content BLAKE3 hashes.
    pub fingerprint: ItemFingerprint,
    /// Monotonic epoch when this item was last invalidated.
    pub revision: u64,
    /// Monotonic epoch when this item's body last changed.
    pub body_revision: u64,
    /// Monotonic epoch when this item's header/signature last changed.
    pub sig_revision: u64,
}

/// Fail-closed error returned by [`ItemIncrementalCache::update_source`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItemIncrementalError {
    /// Outline scanning detected unbalanced delimiters or a lexical error;
    /// cached entries are left untouched and never falsely marked clean.
    UnbalancedOutline {
        /// Total outline errors encountered.
        error_count: usize,
        /// First error recorded by the outline scanner.
        first_error: OutlineError,
    },
}

/// Summary of one full-file [`ItemIncrementalCache::update_source`] pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ItemUpdateSummary {
    /// Monotonic cache epoch after this update.
    pub epoch: u64,
    /// Total top-level items in the updated file.
    pub total_items: usize,
    /// Items whose `content_hash` matched (serial-green cache hits).
    pub unchanged_count: usize,
    /// Items whose `header_hash` matched while `content_hash` changed.
    pub body_dirty_count: usize,
    /// Items whose `header_hash` changed.
    pub sig_dirty_count: usize,
    /// Newly appended items beyond the previous item count.
    pub added_count: usize,
    /// Removed trailing items when the file shrank.
    pub removed_count: usize,
    /// `true` iff zero signatures changed and zero items were added/removed.
    pub serial_green_fast_path: bool,
}

/// Reason a localized single-item edit refused the `O(1)` fast path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalEditRejectReason {
    /// Target `item_idx` is out of bounds.
    IndexOutOfBounds,
    /// Edited item text has unbalanced delimiters or a lexical error.
    UnbalancedOutline,
    /// Edited text split into `!= 1` top-level items (e.g. inserted a sibling).
    ItemCountChanged,
    /// More than `MAX_SHIFT_ANCHORS` (4) distinct shift anchors accumulated.
    ShiftTableFull,
}

/// Outcome of an `O(1)` localized edit via [`ItemIncrementalCache::apply_local_item_edit`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalEditOutcome {
    /// Edited item's `content_hash` and length matched; 0 items invalidated.
    Unchanged {
        /// Index of the inspected item.
        item_idx: usize,
        /// Current cache epoch (unchanged).
        epoch: u64,
    },
    /// Only the target item's body changed; all sibling items remain serial-green.
    BodyOnlyDirty {
        /// Index of the sole invalidated item.
        item_idx: usize,
        /// New cache epoch.
        epoch: u64,
        /// Signed byte-length delta applied lazily to downstream spans.
        byte_delta: i32,
    },
    /// Target item's header/signature changed; dependents must re-check.
    SignatureDirty {
        /// Index of the signature-dirty item.
        item_idx: usize,
        /// New cache epoch.
        epoch: u64,
        /// Signed byte-length delta applied lazily to downstream spans.
        byte_delta: i32,
    },
    /// Fail-closed rejection: caller must fall back to full `O(N)` `update_source`.
    FallbackFullScanRequired(LocalEditRejectReason),
}

/// Reusable item-level incremental cache with item-relative span resolution.
#[derive(Clone, Debug)]
pub struct ItemIncrementalCache {
    epoch: u64,
    entries: Vec<CachedItemEntry>,
    scan_buf: OutlineScan,
    local_scan_buf: OutlineScan,
    shifts: [(usize, i32); MAX_SHIFT_ANCHORS],
    shift_len: usize,
}

impl Default for ItemIncrementalCache {
    fn default() -> Self {
        Self::with_capacity(16)
    }
}

impl ItemIncrementalCache {
    /// Allocates an empty cache pre-sized for `item_cap` top-level items.
    #[must_use]
    pub fn with_capacity(item_cap: usize) -> Self {
        Self {
            epoch: 0,
            entries: Vec::with_capacity(item_cap),
            scan_buf: OutlineScan::with_capacity(item_cap),
            local_scan_buf: OutlineScan::with_capacity(4),
            shifts: [(0, 0); MAX_SHIFT_ANCHORS],
            shift_len: 0,
        }
    }

    /// Returns the current monotonic cache epoch.
    #[must_use]
    #[inline]
    pub const fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Returns the cached per-item entries in source order.
    #[must_use]
    #[inline]
    pub fn entries(&self) -> &[CachedItemEntry] {
        &self.entries
    }

    /// Returns the cached entry at `item_idx` in `O(1)`.
    #[must_use]
    #[inline]
    pub fn entry(&self, item_idx: usize) -> Option<&CachedItemEntry> {
        self.entries.get(item_idx)
    }

    /// Computes the effective file-relative `base_offset` of `item_idx` in `O(1)`,
    /// incorporating any lazy localized edit shift anchors.
    #[must_use]
    #[inline]
    pub fn effective_base_offset(&self, item_idx: usize) -> Option<u32> {
        let entry = self.entries.get(item_idx)?;
        let mut base = i64::from(entry.base_offset);
        for &(anchor, delta) in &self.shifts[..self.shift_len] {
            if item_idx > anchor {
                base += i64::from(delta);
            }
        }
        u32::try_from(base.max(0)).ok()
    }

    /// Materializes an item-relative [`RelSpan`] into a file-relative [`Span`] in `O(1)`.
    #[must_use]
    #[inline]
    pub fn resolve_file_span(&self, file: FileId, item_idx: usize, rel: RelSpan) -> Option<Span> {
        let base = self.effective_base_offset(item_idx)?;
        Some(rel.to_file_span(file, base))
    }

    /// Performs a full `O(N)` outline scan + per-item content-hash diff against
    /// cached entries. Reuses internal buffers for `0 B` steady-state allocations.
    pub fn update_source(
        &mut self,
        source: &str,
    ) -> Result<ItemUpdateSummary, ItemIncrementalError> {
        scan_outline_into(source, &mut self.scan_buf);
        if let Some(&first_error) = self.scan_buf.errors.first() {
            return Err(ItemIncrementalError::UnbalancedOutline {
                error_count: self.scan_buf.errors.len(),
                first_error,
            });
        }

        self.shift_len = 0;
        let next_epoch = self.epoch + 1;
        let old_len = self.entries.len();
        let new_len = self.scan_buf.items.len();
        let common = old_len.min(new_len);

        let mut unchanged_count = 0usize;
        let mut body_dirty_count = 0usize;
        let mut sig_dirty_count = 0usize;

        for idx in 0..common {
            let item = self.scan_buf.items[idx];
            let fp = hash_outline_item(source, &item);
            let entry = &mut self.entries[idx];
            entry.kind = item.kind;
            entry.base_offset = item.base_offset;
            entry.len = item.len;
            entry.name_rel = item.name_rel;
            entry.header_rel = item.header_rel;
            entry.body_rel = item.body_rel;

            if entry.fingerprint.content_hash == fp.content_hash {
                unchanged_count += 1;
            } else if entry.fingerprint.header_hash == fp.header_hash {
                body_dirty_count += 1;
                entry.fingerprint = fp;
                entry.revision = next_epoch;
                entry.body_revision = next_epoch;
            } else {
                sig_dirty_count += 1;
                entry.fingerprint = fp;
                entry.revision = next_epoch;
                entry.body_revision = next_epoch;
                entry.sig_revision = next_epoch;
            }
        }

        let added_count = new_len.saturating_sub(old_len);
        if added_count > 0 {
            for &item in &self.scan_buf.items[old_len..new_len] {
                let fp = hash_outline_item(source, &item);
                self.entries.push(new_entry(item, fp, next_epoch));
            }
        }

        let removed_count = old_len.saturating_sub(new_len);
        if removed_count > 0 {
            self.entries.truncate(new_len);
        }

        let any_change =
            body_dirty_count > 0 || sig_dirty_count > 0 || added_count > 0 || removed_count > 0;
        if any_change {
            self.epoch = next_epoch;
        }
        let serial_green_fast_path = sig_dirty_count == 0 && added_count == 0 && removed_count == 0;
        Ok(ItemUpdateSummary {
            epoch: self.epoch,
            total_items: new_len,
            unchanged_count,
            body_dirty_count,
            sig_dirty_count,
            added_count,
            removed_count,
            serial_green_fast_path,
        })
    }

    /// Applies a localized edit to a single top-level item in `O(1)` w.r.t.
    /// total module item count `N`, with `0 B` heap allocations.
    ///
    /// Fails closed with [`LocalEditOutcome::FallbackFullScanRequired`] if the
    /// edited text is unbalanced, splits/merges items, or overflows the lazy
    /// shift anchor table.
    pub fn apply_local_item_edit(
        &mut self,
        item_idx: usize,
        edited_item_src: &str,
    ) -> LocalEditOutcome {
        let Some(old) = self.entries.get(item_idx).copied() else {
            return LocalEditOutcome::FallbackFullScanRequired(
                LocalEditRejectReason::IndexOutOfBounds,
            );
        };
        scan_outline_into(edited_item_src, &mut self.local_scan_buf);
        if !self.local_scan_buf.is_balanced() {
            return LocalEditOutcome::FallbackFullScanRequired(
                LocalEditRejectReason::UnbalancedOutline,
            );
        }
        if self.local_scan_buf.items.len() != 1 {
            return LocalEditOutcome::FallbackFullScanRequired(
                LocalEditRejectReason::ItemCountChanged,
            );
        }

        let item = self.local_scan_buf.items[0];
        let fp = hash_outline_item(edited_item_src, &item);
        let byte_delta = (i64::from(item.len) - i64::from(old.len)) as i32;

        if fp.content_hash == old.fingerprint.content_hash && byte_delta == 0 {
            return LocalEditOutcome::Unchanged {
                item_idx,
                epoch: self.epoch,
            };
        }
        if byte_delta != 0 && !self.record_shift(item_idx, byte_delta) {
            return LocalEditOutcome::FallbackFullScanRequired(
                LocalEditRejectReason::ShiftTableFull,
            );
        }

        self.epoch += 1;
        let next_epoch = self.epoch;
        let entry = &mut self.entries[item_idx];
        entry.kind = item.kind;
        entry.len = item.len;
        entry.name_rel = item.name_rel;
        entry.header_rel = item.header_rel;
        entry.body_rel = item.body_rel;
        entry.fingerprint = fp;
        entry.revision = next_epoch;
        entry.body_revision = next_epoch;

        if fp.header_hash == old.fingerprint.header_hash {
            LocalEditOutcome::BodyOnlyDirty {
                item_idx,
                epoch: next_epoch,
                byte_delta,
            }
        } else {
            entry.sig_revision = next_epoch;
            LocalEditOutcome::SignatureDirty {
                item_idx,
                epoch: next_epoch,
                byte_delta,
            }
        }
    }

    fn record_shift(&mut self, anchor: usize, delta: i32) -> bool {
        for slot in &mut self.shifts[..self.shift_len] {
            if slot.0 == anchor {
                slot.1 = slot.1.saturating_add(delta);
                return true;
            }
        }
        if self.shift_len >= MAX_SHIFT_ANCHORS {
            return false;
        }
        self.shifts[self.shift_len] = (anchor, delta);
        self.shift_len += 1;
        true
    }
}

fn new_entry(item: OutlineItem, fingerprint: ItemFingerprint, epoch: u64) -> CachedItemEntry {
    CachedItemEntry {
        kind: item.kind,
        base_offset: item.base_offset,
        len: item.len,
        name_rel: item.name_rel,
        header_rel: item.header_rel,
        body_rel: item.body_rel,
        fingerprint,
        revision: epoch,
        body_revision: epoch,
        sig_revision: epoch,
    }
}

#[cfg(test)]
#[path = "item_incremental_tests.rs"]
mod tests;
