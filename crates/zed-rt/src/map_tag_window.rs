//! Zero-tombstone 8-slot SWAR tag-window + home-overflow-mark probe engine
//! (`87.5%` load factor, `#![forbid(unsafe_code)]`) for [`crate::ObjTag::FlatMap`].
//!
//! Each group of `8` [`FlatMapSlot`]s is indexed by one `u64` control word:
//! - Byte lane `l in 0..8` stores a 7-bit fingerprint `h2 in 1..=127` in bits `0..=6`
//!   (`0` marks an empty lane; zero tombstones ever exist).
//! - Bit `7` of lane `0` (`0x80`, [`GROUP_OVERFLOW_BIT`]) is the home-overflow mark:
//!   set iff a live probe chain crossed from this group into the next cyclic group.
//!
//! Lookups inspect 8 tags in 5 ALU ops via SWAR and terminate immediately on a miss
//! when `GROUP_OVERFLOW_BIT == 0` without touching any 40-byte [`FlatMapSlot`].
//! Deletions clear the slot and lane tag directly (zero tombstones, zero 40-byte
//! backward shifts) and sound-reclaim dead overflow marks in `O(1)` amortized time.

#![forbid(unsafe_code)]

use crate::heap::RtError;
use crate::map_fast_hash::FlatMapSlot;
use crate::word::Word;

/// Number of slots covered by one `u64` tag-window control word.
pub const GROUP_WIDTH: usize = 8;
/// Log2 of [`GROUP_WIDTH`].
pub const GROUP_SHIFT: u32 = 3;
/// Load-factor numerator (`7/8 = 87.5%` maximum occupancy).
pub const LOAD_DEN: usize = 7;
/// Load-factor denominator (`7/8 = 87.5%` maximum occupancy).
pub const LOAD_NUM: usize = 8;
/// Broadcast byte `0x01` across all 8 lanes of a `u64`.
pub const SWAR_LO_BITS: u64 = 0x0101_0101_0101_0101;
/// Broadcast byte `0x80` across all 8 lanes of a `u64`.
pub const SWAR_HI_BITS: u64 = 0x8080_8080_8080_8080;
/// Mask isolating the 7-bit tag in every lane (clearing bit 7 / overflow mark).
pub const SWAR_TAG_MASK: u64 = 0x7F7F_7F7F_7F7F_7F7F;
/// Bit 7 of lane 0 in a control word: set iff a probe chain overflowed past this group.
pub const GROUP_OVERFLOW_BIT: u64 = 0x80;

/// Result of probing a tag-window table for an insert/update operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InsertProbe {
    /// Key already exists at `slot_idx`; update value in place (Perceus `rc == 1` reuse).
    Existing(usize),
    /// Key is absent; insert at `slot_idx` and mark overflow on `[home_group .. slot_idx >> 3)`.
    Empty {
        /// Target slot index (`(slot_idx >> 3) * 8 + lane`).
        slot_idx: usize,
        /// Starting home group for `hash`.
        home_group: usize,
    },
    /// Table has no empty lane (caller must grow before inserting).
    Full,
}

/// Computes the non-zero 7-bit tag (`1..=127`) from the top 7 bits of a 64-bit hash.
#[inline]
pub const fn h2_tag(hash: u64) -> u8 {
    let t = ((hash >> 57) as u8) & 0x7F;
    if t == 0 { 1 } else { t }
}

/// Maps `hash` to its home group index in `0..num_groups` (`num_groups` is a power of two).
#[inline]
pub const fn home_group(hash: u64, num_groups: usize) -> usize {
    (hash as usize) & (num_groups - 1)
}

/// Returns `true` iff `len` entries fit within the `87.5%` (`7/8`) load budget of `cap`.
#[inline]
pub const fn fits_load_875(len: usize, cap: usize) -> bool {
    cap >= GROUP_WIDTH && len <= cap - (cap >> GROUP_SHIFT)
}

/// Computes the smallest power-of-two capacity (`0` or `>= 8`) holding `min_entries` at `<= 87.5%`.
#[inline]
pub fn next_tag_window_cap(min_entries: usize) -> Result<u32, RtError> {
    if min_entries == 0 {
        return Ok(0);
    }
    let need = min_entries
        .saturating_mul(LOAD_NUM)
        .div_ceil(LOAD_DEN)
        .max(GROUP_WIDTH)
        .next_power_of_two();
    u32::try_from(need).map_err(|_| RtError::OutOfMemory { bytes: need })
}

/// SWAR 8-lane equality mask: bit `7` of lane `l` is `1` iff lane `l`'s 7-bit tag equals `h2`.
#[inline]
pub const fn match_tag_swar(word: u64, h2: u8) -> u64 {
    let tags = word & SWAR_TAG_MASK;
    let x = tags ^ SWAR_LO_BITS.wrapping_mul(h2 as u64);
    x.wrapping_sub(SWAR_LO_BITS) & !x & SWAR_HI_BITS
}

/// SWAR 8-lane emptiness mask: bit `7` of lane `l` is `1` iff lane `l` is empty (`tag == 0`).
#[inline]
pub const fn match_empty_swar(word: u64) -> u64 {
    let tags = word & SWAR_TAG_MASK;
    tags.wrapping_sub(SWAR_LO_BITS) & !tags & SWAR_HI_BITS
}

/// Writes non-zero 7-bit tag `h2` into lane `lane` (`0..8`), preserving all other lanes and
/// [`GROUP_OVERFLOW_BIT`].
#[inline]
pub const fn set_lane_tag(word: u64, lane: usize, h2: u8) -> u64 {
    let shift = (lane as u32) << 3;
    let clear = !(0x7Fu64 << shift);
    (word & clear) | (((h2 & 0x7F) as u64) << shift)
}

/// Clears lane `lane` (`0..8`) to empty (`0`), preserving all other lanes and [`GROUP_OVERFLOW_BIT`].
#[inline]
pub const fn clear_lane_tag(word: u64, lane: usize) -> u64 {
    let shift = (lane as u32) << 3;
    word & !(0x7Fu64 << shift)
}

/// Probes `(slots, ctrl)` for `hash` using `eq(slot_key)` on tag+hash hits.
///
/// Terminates on the first group whose [`GROUP_OVERFLOW_BIT`] is `0` with zero tombstones.
#[inline]
pub fn find_slot<F>(
    slots: &[FlatMapSlot],
    ctrl: &[u64],
    hash: u64,
    mut eq: F,
) -> Result<Option<usize>, RtError>
where
    F: FnMut(Word) -> Result<bool, RtError>,
{
    let num_groups = ctrl.len();
    if num_groups == 0 || slots.len() < (num_groups << GROUP_SHIFT) {
        return Ok(None);
    }
    let h2 = h2_tag(hash);
    let g_mask = num_groups - 1;
    let mut g = home_group(hash, num_groups);
    for _ in 0..num_groups {
        let word = ctrl[g];
        let mut mask = match_tag_swar(word, h2);
        let base = g << GROUP_SHIFT;
        while mask != 0 {
            let lane = (mask.trailing_zeros() >> 3) as usize;
            let idx = base + lane;
            let slot = slots[idx];
            if slot.hash == hash && eq(slot.key)? {
                return Ok(Some(idx));
            }
            mask &= mask - 1;
        }
        if (word & GROUP_OVERFLOW_BIT) == 0 {
            return Ok(None);
        }
        g = (g + 1) & g_mask;
    }
    Ok(None)
}

/// Probes `(slots, ctrl)` for insert/update of `hash`:
/// - Returns [`InsertProbe::Existing`] if an equal key is found anywhere along the overflow chain.
/// - Otherwise returns [`InsertProbe::Empty`] targeting the earliest empty lane along the chain
///   (or the first empty lane past the overflow boundary if all visited groups were full).
#[inline]
pub fn probe_insert<F>(
    slots: &[FlatMapSlot],
    ctrl: &[u64],
    hash: u64,
    mut eq: F,
) -> Result<InsertProbe, RtError>
where
    F: FnMut(Word) -> Result<bool, RtError>,
{
    let num_groups = ctrl.len();
    if num_groups == 0 || slots.len() < (num_groups << GROUP_SHIFT) {
        return Ok(InsertProbe::Full);
    }
    let h2 = h2_tag(hash);
    let g_mask = num_groups - 1;
    let start_g = home_group(hash, num_groups);
    let mut g = start_g;
    let mut first_empty: Option<(usize, usize)> = None;
    for _ in 0..num_groups {
        let word = ctrl[g];
        let mut mask = match_tag_swar(word, h2);
        let base = g << GROUP_SHIFT;
        while mask != 0 {
            let lane = (mask.trailing_zeros() >> 3) as usize;
            let idx = base + lane;
            let slot = slots[idx];
            if slot.hash == hash && eq(slot.key)? {
                return Ok(InsertProbe::Existing(idx));
            }
            mask &= mask - 1;
        }
        if first_empty.is_none() {
            let empty_mask = match_empty_swar(word);
            if empty_mask != 0 {
                let lane = (empty_mask.trailing_zeros() >> 3) as usize;
                first_empty = Some((g, base + lane));
            }
        }
        if (word & GROUP_OVERFLOW_BIT) == 0 {
            if let Some((_, slot_idx)) = first_empty {
                return Ok(InsertProbe::Empty {
                    slot_idx,
                    home_group: start_g,
                });
            }
            return Ok(find_next_empty_after(ctrl, start_g, g));
        }
        g = (g + 1) & g_mask;
    }
    Ok(match first_empty {
        Some((_, slot_idx)) => InsertProbe::Empty {
            slot_idx,
            home_group: start_g,
        },
        None => InsertProbe::Full,
    })
}

fn find_next_empty_after(ctrl: &[u64], start_g: usize, last_full_g: usize) -> InsertProbe {
    let num_groups = ctrl.len();
    let g_mask = num_groups - 1;
    let mut g = (last_full_g + 1) & g_mask;
    while g != start_g {
        let empty_mask = match_empty_swar(ctrl[g]);
        if empty_mask != 0 {
            let lane = (empty_mask.trailing_zeros() >> 3) as usize;
            return InsertProbe::Empty {
                slot_idx: (g << GROUP_SHIFT) + lane,
                home_group: start_g,
            };
        }
        g = (g + 1) & g_mask;
    }
    InsertProbe::Full
}

/// Writes `(hash, key, val)` into empty `slot_idx` and sets [`GROUP_OVERFLOW_BIT`] on every
/// group in `[home_group .. slot_idx >> 3)` along the cyclic probe path.
#[inline]
pub fn write_at_empty(
    slots: &mut [FlatMapSlot],
    ctrl: &mut [u64],
    home_group: usize,
    slot_idx: usize,
    hash: u64,
    key: Word,
    val: Word,
) {
    let target_group = slot_idx >> GROUP_SHIFT;
    let g_mask = ctrl.len() - 1;
    let mut g = home_group;
    while g != target_group {
        ctrl[g] |= GROUP_OVERFLOW_BIT;
        g = (g + 1) & g_mask;
    }
    let lane = slot_idx & (GROUP_WIDTH - 1);
    ctrl[target_group] = set_lane_tag(ctrl[target_group], lane, h2_tag(hash));
    slots[slot_idx] = FlatMapSlot { hash, key, val };
}

/// Inserts a key known to be distinct from all existing entries (used on grow/rehash and
/// after a confirmed miss in `pmap_inc_or_insert`).
#[inline]
pub fn place_new_distinct(
    slots: &mut [FlatMapSlot],
    ctrl: &mut [u64],
    hash: u64,
    key: Word,
    val: Word,
) {
    let num_groups = ctrl.len();
    let g_mask = num_groups - 1;
    let mut g = home_group(hash, num_groups);
    for _ in 0..num_groups {
        let word = ctrl[g];
        let empty_mask = match_empty_swar(word);
        if empty_mask != 0 {
            let lane = (empty_mask.trailing_zeros() >> 3) as usize;
            ctrl[g] = set_lane_tag(word, lane, h2_tag(hash));
            slots[(g << GROUP_SHIFT) + lane] = FlatMapSlot { hash, key, val };
            return;
        }
        ctrl[g] = word | GROUP_OVERFLOW_BIT;
        g = (g + 1) & g_mask;
    }
}

/// Deletes the entry at `found_idx` with zero tombstones and reclaims any now-dead
/// [`GROUP_OVERFLOW_BIT`] marks along the preceding cyclic chain.
#[inline]
pub fn delete_at(slots: &mut [FlatMapSlot], ctrl: &mut [u64], found_idx: usize) -> FlatMapSlot {
    let removed = slots[found_idx];
    slots[found_idx] = FlatMapSlot::EMPTY;
    let g = found_idx >> GROUP_SHIFT;
    let lane = found_idx & (GROUP_WIDTH - 1);
    ctrl[g] = clear_lane_tag(ctrl[g], lane);
    clear_dead_overflow_marks(slots, ctrl, g);
    removed
}

/// Soundly clears [`GROUP_OVERFLOW_BIT`] on `prev = (cur - 1) & mask` whenever `cur` has
/// `GROUP_OVERFLOW_BIT == 0` and contains zero occupied entries with `home_group != cur`,
/// walking backward as long as preceding overflow marks become dead.
fn clear_dead_overflow_marks(slots: &[FlatMapSlot], ctrl: &mut [u64], start_g: usize) {
    let num_groups = ctrl.len();
    let g_mask = num_groups - 1;
    let mut cur = start_g;
    for _ in 0..num_groups {
        let cur_word = ctrl[cur];
        if (cur_word & GROUP_OVERFLOW_BIT) != 0 {
            break;
        }
        let prev = (cur + num_groups - 1) & g_mask;
        if (ctrl[prev] & GROUP_OVERFLOW_BIT) == 0 {
            break;
        }
        if group_has_foreign_entry(slots, cur_word, cur, num_groups) {
            break;
        }
        ctrl[prev] &= !GROUP_OVERFLOW_BIT;
        cur = prev;
    }
}

#[inline]
fn group_has_foreign_entry(
    slots: &[FlatMapSlot],
    cur_word: u64,
    cur_g: usize,
    num_groups: usize,
) -> bool {
    let tags = cur_word & SWAR_TAG_MASK;
    if tags == 0 {
        return false;
    }
    let base = cur_g << GROUP_SHIFT;
    for lane in 0..GROUP_WIDTH {
        if ((tags >> (lane << 3)) & 0x7F) != 0 {
            let slot = slots[base + lane];
            if home_group(slot.hash, num_groups) != cur_g {
                return true;
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lookup(slots: &[FlatMapSlot], ctrl: &[u64], h: u64, k: Word) -> Option<usize> {
        find_slot(slots, ctrl, h, |sk| Ok(sk == k)).ok().flatten()
    }

    fn probe_ins(slots: &[FlatMapSlot], ctrl: &[u64], h: u64, k: Word) -> InsertProbe {
        probe_insert(slots, ctrl, h, |sk| Ok(sk == k))
            .ok()
            .unwrap_or(InsertProbe::Full)
    }

    #[test]
    fn swar_helpers_and_load_budget_exact() {
        assert_eq!(next_tag_window_cap(0).ok(), Some(0));
        assert_eq!(next_tag_window_cap(7).ok(), Some(8));
        assert_eq!(next_tag_window_cap(8).ok(), Some(16));
        assert_eq!(next_tag_window_cap(15).ok(), Some(32));
        assert!(next_tag_window_cap(usize::MAX).is_err());
        assert!(fits_load_875(7, 8) && !fits_load_875(8, 8) && !fits_load_875(0, 0));
        assert_eq!((h2_tag(0), h2_tag(u64::MAX)), (1, 0x7F));
        let mut w = GROUP_OVERFLOW_BIT;
        for lane in 0..8 {
            w = set_lane_tag(w, lane, (lane as u8) + 1);
        }
        assert_eq!(match_empty_swar(w), 0);
        for lane in 0..8 {
            assert_eq!(
                match_tag_swar(w, (lane as u8) + 1).trailing_zeros() >> 3,
                lane as u32
            );
        }
        w = clear_lane_tag(w, 3);
        assert_eq!(match_empty_swar(w).trailing_zeros() >> 3, 3);
        assert_eq!(w & GROUP_OVERFLOW_BIT, GROUP_OVERFLOW_BIT);
    }

    #[test]
    fn overflow_mark_clearing_reinsert_and_full_table_guards() {
        assert_eq!(lookup(&[], &[], 1, Word::int(0)), None);
        assert_eq!(probe_ins(&[], &[], 1, Word::int(0)), InsertProbe::Full);
        let (mut slots, mut ctrl) = (vec![FlatMapSlot::EMPTY; 32], vec![0u64; 4]);
        let mut keys = Vec::new();
        for i in 0..8i64 {
            let h = ((i as u64 + 1) << 2) | (1u64 << 58);
            keys.push((h, Word::int(i), Word::int(i * 10)));
            place_new_distinct(&mut slots, &mut ctrl, h, Word::int(i), Word::int(i * 10));
        }
        // Group 0 is full with overflow == 0; key 8 exercises find_next_empty_after + overflow.
        for i in 8..10i64 {
            let h = ((i as u64 + 1) << 2) | (1u64 << 58);
            keys.push((h, Word::int(i), Word::int(i * 10)));
            let InsertProbe::Empty {
                slot_idx,
                home_group,
            } = probe_ins(&slots, &ctrl, h, Word::int(i))
            else {
                unreachable!("expected Empty in group 1");
            };
            assert_eq!((home_group, slot_idx >= 8), (0, true));
            write_at_empty(
                &mut slots,
                &mut ctrl,
                home_group,
                slot_idx,
                h,
                Word::int(i),
                Word::int(i * 10),
            );
        }
        assert!(ctrl[0] & GROUP_OVERFLOW_BIT != 0 && ctrl[1] & GROUP_OVERFLOW_BIT == 0);
        // Add a local key in group 1 so deleting foreign keys leaves a local-only group 1.
        let h_g1 = 1u64 | (2u64 << 58);
        place_new_distinct(&mut slots, &mut ctrl, h_g1, Word::int(50), Word::int(500));
        let idx0 = lookup(&slots, &ctrl, keys[0].0, keys[0].1).unwrap_or(99);
        assert_eq!(delete_at(&mut slots, &mut ctrl, idx0).key, keys[0].1);
        assert_ne!(ctrl[0] & GROUP_OVERFLOW_BIT, 0);
        assert!(matches!(
            probe_ins(&slots, &ctrl, keys[9].0, keys[9].1),
            InsertProbe::Existing(i) if i >= 8
        ));
        for &(h, k, _) in &keys[8..10] {
            let idx = lookup(&slots, &ctrl, h, k).unwrap_or(99);
            delete_at(&mut slots, &mut ctrl, idx);
        }
        assert_eq!(ctrl[0] & GROUP_OVERFLOW_BIT, 0);
        assert_eq!(lookup(&slots, &ctrl, keys[9].0, keys[9].1), None);

        // Full 2-group table with BOTH groups overflowing: exercises wrap-around paths.
        let (mut s2, mut c2) = (vec![FlatMapSlot::EMPTY; 16], vec![0u64; 2]);
        for i in 0..9i64 {
            let h = ((i as u64 + 1) << 1) | (1u64 << 58); // home = 0 (9th overflows to g1)
            place_new_distinct(&mut s2, &mut c2, h, Word::int(i), Word::int(i));
        }
        for i in 9..16i64 {
            let h = (((i as u64 + 1) << 1) | 1) | (2u64 << 58); // home = 1 (7 slots)
            place_new_distinct(&mut s2, &mut c2, h, Word::int(i), Word::int(i));
        }
        c2[1] |= GROUP_OVERFLOW_BIT;
        let miss_h = (99u64 << 1) | (3u64 << 58);
        assert_eq!(lookup(&s2, &c2, miss_h, Word::int(999)), None);
        assert_eq!(
            probe_ins(&s2, &c2, miss_h, Word::int(999)),
            InsertProbe::Full
        );
        // Free one slot while both overflow bits stay set -> wrap-around returns first_empty.
        let idx1 = lookup(&s2, &c2, ((1u64 + 1) << 1) | (1u64 << 58), Word::int(1)).unwrap_or(99);
        s2[idx1] = FlatMapSlot::EMPTY;
        c2[0] = clear_lane_tag(c2[0], idx1);
        assert!(matches!(
            probe_ins(&s2, &c2, miss_h, Word::int(999)),
            InsertProbe::Empty { slot_idx, home_group: 0 } if slot_idx == idx1
        ));
    }
}
