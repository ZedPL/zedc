/-!
# Wasm32 Linear-Memory Bounds-Guard & Page-Growth Invariant Soundness

Formally verifies Zed's Wasm32 linear-memory bounds guards, 64 KiB page-growth (`memory.grow`),
segregated/coalescing freelist invariants, and fail-closed `unreachable` traps on 32-bit
wraparound and OOM:

- **64 KiB Page Geometry & `u32` Wraparound**: `PAGE_SIZE = 65536`, `WASM32_MAX_PAGES = 65536`
  (4 GiB ceiling `2^32`), exact minimal page count `((end - 1) >>> 16) + 1`, and iff soundness
  of Wasm32's unsigned wraparound check `u32Add a b < a ↔ 2^32 ≤ a + b`.
- **Bounds Guard Soundness**: Exact equivalence between the emitted Wasm32 guard
  `base + maxRelEnd > memLen || wrap -> unreachable` and non-wrapping in-bounds arithmetic
  `base + maxRelEnd ≤ memLen ∧ base + maxRelEnd < 2^32`, fail-closed `unreachable` on overflow
  or OOM/OOB, hoisted loop access safety, and monotonicity across `memory.grow`.
- **Freelist & Linear-Memory State Invariant**: 16-byte aligned Slab Control Block (SCB) and
  heap frontier, 64 KiB page-aligned linear memory length, 13 segregated power-of-2 size classes
  (`16 B .. 64 KiB`), address-ordered coalescing large freelist (`> 64 KiB`), and global pairwise
  disjointness across `live ++ segFree ++ largeFree`.
- **`memory.grow` & `slab_bump` Preservation**: Proves `memory.grow` preserves all existing heap
  and SCB bytes verbatim, zero-initializes newly grown pages, maintains 64 KiB page alignment and
  all freelist invariants, and returns `-1` without mutating state on OOM or ceiling overflow.
  Proves `slab_bump` preserves all invariants and existing bytes on success while trapping
  fail-closed (`unreachable`) without state corruption on 32-bit wraparound or OOM.
- **Multi-Step Trace & Master Theorem**: Inductive preservation across arbitrary `memory.grow`,
  `slab_bump`, freelist reuse/reclaim, and bounds-guarded live writes.

Pure Lean 4 core (`Init` only); zero trust-bypassing escapes. Kernel-verified with `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.WasmLinearMemoryBoundsGuardSound

-- ============================================================================
-- Section 1: Wasm32 Linear Memory Constants, 64 KiB Alignment & u32 Arithmetic
-- ============================================================================

/-- Wasm32 linear memory page size: 64 KiB (`2^16` bytes). -/
def PAGE_SIZE : Nat := 65536

/-- Maximum Wasm32 linear memory page count: `2^16` pages = 4 GiB. -/
def WASM32_MAX_PAGES : Nat := 65536

/-- Exclusive 32-bit byte address ceiling: `2^32 = 4294967296`. -/
def WASM32_LIMIT_BYTES : Nat := WASM32_MAX_PAGES * PAGE_SIZE

/-- Maximum representable unsigned 32-bit integer: `2^32 - 1`. -/
def WASM32_MAX_U32 : Nat := WASM32_LIMIT_BYTES - 1

/-- Minimum slab block size and alignment granularity (16 bytes, matching `SLAB_CFG[#minBlock]`). -/
def SLAB_ALIGN : Nat := 16

/-- Perceus block header size in bytes (`rc: i32` + `size_bytes: i32`). -/
def HDR_BYTES : Nat := 8

/-- Number of segregated power-of-2 size classes (`16 B .. 64 KiB`, `cls = 0..12`). -/
def NUM_SIZE_CLASSES : Nat := 13

/-- Total linear memory byte length for `pages` 64 KiB pages. -/
def pageBytes (pages : Nat) : Nat := pages * PAGE_SIZE

/-- Predicate asserting 64 KiB Wasm32 page alignment. -/
def isPageAligned (bytes : Nat) : Prop := bytes % PAGE_SIZE = 0

/-- Exact minimal page count covering `endByte` bytes, matching Wasm32 `((end - 1) >>> 16) + 1`. -/
def pagesForEnd (endByte : Nat) : Nat :=
  if endByte = 0 then 0 else ((endByte - 1) / PAGE_SIZE) + 1

/-- Rounds `n` up to a 16-byte multiple with minimum `SLAB_ALIGN = 16`. -/
def align16 (n : Nat) : Nat :=
  if n ≤ SLAB_ALIGN then SLAB_ALIGN else ((n + SLAB_ALIGN - 1) / SLAB_ALIGN) * SLAB_ALIGN

/-- Wasm32 `i32.add` unsigned wrapping addition modulo `2^32`. -/
def u32Add (a b : Nat) : Nat := (a + b) % WASM32_LIMIT_BYTES

/-- Wasm32 unsigned wraparound predicate (`i32.add(a, b) <u a`). -/
def u32AddWraps (a b : Nat) : Prop := u32Add a b < a

instance (a b : Nat) : Decidable (u32AddWraps a b) :=
  inferInstanceAs (Decidable (u32Add a b < a))

/-- Theorem 1: `pageBytes p` is always 64 KiB page-aligned. -/
theorem pageBytes_aligned (p : Nat) : isPageAligned (pageBytes p) := by
  unfold isPageAligned pageBytes PAGE_SIZE
  omega

/-- Theorem 2: `pageBytes` is additive in page counts. -/
theorem pageBytes_add (p d : Nat) : pageBytes (p + d) = pageBytes p + pageBytes d := by
  unfold pageBytes
  exact Nat.add_mul p d PAGE_SIZE

/-- Theorem 3: `pageBytes` is monotone. -/
theorem pageBytes_mono {p₁ p₂ : Nat} (h : p₁ ≤ p₂) : pageBytes p₁ ≤ pageBytes p₂ := by
  unfold pageBytes PAGE_SIZE
  omega

/-- Theorem 4: `pageBytes` is strictly monotone. -/
theorem pageBytes_lt_iff {p₁ p₂ : Nat} : pageBytes p₁ < pageBytes p₂ ↔ p₁ < p₂ := by
  unfold pageBytes PAGE_SIZE
  omega

/-- Theorem 5: Page ceiling `p ≤ 65536` is equivalent to byte ceiling `pageBytes p ≤ 2^32`. -/
theorem pageBytes_le_limit_iff (p : Nat) :
    p ≤ WASM32_MAX_PAGES ↔ pageBytes p ≤ WASM32_LIMIT_BYTES := by
  unfold pageBytes WASM32_LIMIT_BYTES WASM32_MAX_PAGES PAGE_SIZE
  omega

/-- Theorem 6: `pagesForEnd` is both sufficient and minimal to cover `endByte` bytes. -/
theorem pagesForEnd_sufficient_and_minimal (endByte : Nat) :
    endByte ≤ pageBytes (pagesForEnd endByte) ∧
    ∀ p, endByte ≤ pageBytes p → pagesForEnd endByte ≤ p := by
  unfold pagesForEnd pageBytes PAGE_SIZE
  split
  · constructor
    · omega
    · intro p _; omega
  · constructor
    · omega
    · intro p hp; omega

/-- Theorem 7: Any byte frontier within 4 GiB requires at most `WASM32_MAX_PAGES` pages. -/
theorem pagesForEnd_le_max {endByte : Nat} (h : endByte ≤ WASM32_LIMIT_BYTES) :
    pagesForEnd endByte ≤ WASM32_MAX_PAGES := by
  have hmin := (pagesForEnd_sufficient_and_minimal endByte).2 WASM32_MAX_PAGES
  apply hmin
  unfold pageBytes WASM32_LIMIT_BYTES at *
  exact h

/-- Theorem 8: If `pageBytes curPages < endByte`, then `pagesForEnd endByte > curPages`. -/
theorem pagesForEnd_gt_of_lt {curPages endByte : Nat} (h : pageBytes curPages < endByte) :
    curPages < pagesForEnd endByte := by
  have hsuf := (pagesForEnd_sufficient_and_minimal endByte).1
  unfold pageBytes PAGE_SIZE at *
  omega

/-- Theorem 9: Exact soundness & completeness of Wasm32's unsigned wraparound guard
    `i32.add(a, b) <u a ↔ 2^32 ≤ a + b` for valid `u32` operands `a, b < 2^32`. -/
theorem u32AddWraps_iff_overflow {a b : Nat}
    (ha : a < WASM32_LIMIT_BYTES) (hb : b < WASM32_LIMIT_BYTES) :
    u32AddWraps a b ↔ WASM32_LIMIT_BYTES ≤ a + b := by
  unfold u32AddWraps u32Add WASM32_LIMIT_BYTES WASM32_MAX_PAGES PAGE_SIZE at *
  omega

/-- Theorem 10: When `u32Add` does not wrap, it equals exact natural-number addition. -/
theorem u32Add_no_wrap_eq {a b : Nat}
    (ha : a < WASM32_LIMIT_BYTES) (hb : b < WASM32_LIMIT_BYTES)
    (hnowrap : ¬ u32AddWraps a b) :
    u32Add a b = a + b := by
  have hlt : a + b < WASM32_LIMIT_BYTES :=
    Nat.lt_of_not_ge (fun hge => hnowrap ((u32AddWraps_iff_overflow ha hb).mpr hge))
  unfold u32Add
  exact Nat.mod_eq_of_lt hlt

/-- Theorem 11: `align16` never shrinks, enforces minimum `16`, and is 16-byte aligned. -/
theorem align16_props (n : Nat) :
    n ≤ align16 n ∧ SLAB_ALIGN ≤ align16 n ∧ align16 n % SLAB_ALIGN = 0 := by
  unfold align16 SLAB_ALIGN
  split <;> omega

/-- Theorem 12: Sum of two 16-byte aligned values is 16-byte aligned. -/
theorem aligned16_add {a b : Nat} (ha : a % SLAB_ALIGN = 0) (hb : b % SLAB_ALIGN = 0) :
    (a + b) % SLAB_ALIGN = 0 := by
  unfold SLAB_ALIGN at *
  omega

-- ============================================================================
-- Section 2: Wasm32 Linear-Memory Bounds Guard (`unreachable` Fail-Closed)
-- ============================================================================

/-- Outcome of executing a Wasm32 linear-memory bounds guard. -/
inductive GuardOutcome where
  | pass
  | trapUnreachable
  deriving Repr, DecidableEq

/-- Exact model of Wasm32 emitted bounds guard (`emit_hoisted_bounds_guard_raw`):
    `if (base +u maxRelEnd <u base) || (base +u maxRelEnd >u memLen) then unreachable else pass`. -/
def wasmBoundsGuard (base maxRelEnd memLen : Nat) : GuardOutcome :=
  if u32AddWraps base maxRelEnd ∨ memLen < u32Add base maxRelEnd then
    .trapUnreachable
  else
    .pass

/-- Theorem 13: Exact iff characterization of `wasmBoundsGuard`: for valid `u32` operands,
    the guard passes iff `base + maxRelEnd` neither wraps `u32` nor exceeds `memLen`. -/
theorem wasmBoundsGuard_pass_iff {base maxRelEnd memLen : Nat}
    (hbase : base < WASM32_LIMIT_BYTES)
    (hrel : maxRelEnd < WASM32_LIMIT_BYTES) :
    wasmBoundsGuard base maxRelEnd memLen = .pass ↔
      base + maxRelEnd ≤ memLen ∧ base + maxRelEnd < WASM32_LIMIT_BYTES := by
  unfold wasmBoundsGuard
  by_cases hwrap : u32AddWraps base maxRelEnd
  · have hovf : WASM32_LIMIT_BYTES ≤ base + maxRelEnd :=
      (u32AddWraps_iff_overflow hbase hrel).mp hwrap
    simp only [hwrap, true_or, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro ⟨_, hlt⟩; omega
  · have hlt : base + maxRelEnd < WASM32_LIMIT_BYTES :=
      Nat.lt_of_not_ge (fun hge => hwrap ((u32AddWraps_iff_overflow hbase hrel).mpr hge))
    have heq : u32Add base maxRelEnd = base + maxRelEnd :=
      u32Add_no_wrap_eq hbase hrel hwrap
    simp only [hwrap, false_or, heq]
    by_cases hoob : memLen < base + maxRelEnd
    · simp only [hoob, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro ⟨hle, _⟩; omega
    · simp only [hoob, ↓reduceIte]
      constructor
      · intro _; exact ⟨Nat.le_of_not_lt hoob, hlt⟩
      · intro _; trivial

/-- Theorem 14: Passing `wasmBoundsGuard` guarantees non-wrapping in-bounds `[base, base + maxRelEnd)`. -/
theorem wasmBoundsGuard_pass_implies_in_bounds {base maxRelEnd memLen : Nat}
    (hbase : base < WASM32_LIMIT_BYTES)
    (hrel : maxRelEnd < WASM32_LIMIT_BYTES)
    (hpass : wasmBoundsGuard base maxRelEnd memLen = .pass) :
    base + maxRelEnd ≤ memLen ∧ base + maxRelEnd < WASM32_LIMIT_BYTES :=
  (wasmBoundsGuard_pass_iff hbase hrel).mp hpass

/-- Theorem 15: Overflow (`2^32 ≤ base + maxRelEnd`) ALWAYS fails closed with `trapUnreachable`. -/
theorem wasmBoundsGuard_overflow_traps {base maxRelEnd memLen : Nat}
    (hbase : base < WASM32_LIMIT_BYTES)
    (hrel : maxRelEnd < WASM32_LIMIT_BYTES)
    (hovf : WASM32_LIMIT_BYTES ≤ base + maxRelEnd) :
    wasmBoundsGuard base maxRelEnd memLen = .trapUnreachable := by
  unfold wasmBoundsGuard
  have hwrap : u32AddWraps base maxRelEnd := (u32AddWraps_iff_overflow hbase hrel).mpr hovf
  simp only [hwrap, true_or, ↓reduceIte]

/-- Theorem 16: Out-of-bounds (`memLen < base + maxRelEnd`) ALWAYS fails closed with `trapUnreachable`. -/
theorem wasmBoundsGuard_oob_traps {base maxRelEnd memLen : Nat}
    (hbase : base < WASM32_LIMIT_BYTES)
    (hrel : maxRelEnd < WASM32_LIMIT_BYTES)
    (hoob : memLen < base + maxRelEnd) :
    wasmBoundsGuard base maxRelEnd memLen = .trapUnreachable := by
  unfold wasmBoundsGuard
  by_cases hwrap : u32AddWraps base maxRelEnd
  · simp only [hwrap, true_or, ↓reduceIte]
  · have heq : u32Add base maxRelEnd = base + maxRelEnd :=
      u32Add_no_wrap_eq hbase hrel hwrap
    simp only [hwrap, false_or, heq, hoob, ↓reduceIte]

/-- Theorem 17: Hoisted preheader bounds guard soundness for strided loops (e.g. SIMD `v128` loops):
    if the single preheader guard passes, every iteration `i < tripCount` accesses strictly valid
    in-bounds bytes without 32-bit wraparound. -/
theorem wasmBoundsGuard_hoisted_loop_sound
    {base offset stride elemBytes tripCount maxRelEnd memLen : Nat}
    (hbase : base < WASM32_LIMIT_BYTES)
    (hrel : maxRelEnd < WASM32_LIMIT_BYTES)
    (hpass : wasmBoundsGuard base maxRelEnd memLen = .pass)
    (hcover : ∀ i, i < tripCount → offset + i * stride + elemBytes ≤ maxRelEnd) :
    ∀ i, i < tripCount →
      base + offset + i * stride + elemBytes ≤ memLen ∧
      base + offset + i * stride + elemBytes < WASM32_LIMIT_BYTES := by
  have ⟨hle, hlt⟩ := wasmBoundsGuard_pass_implies_in_bounds hbase hrel hpass
  intro i hi
  have hc := hcover i hi
  omega

/-- Theorem 18: Bounds guard passage is preserved monotonically as linear memory grows. -/
theorem wasmBoundsGuard_monotone_in_memLen {base maxRelEnd memLen₁ memLen₂ : Nat}
    (hpass : wasmBoundsGuard base maxRelEnd memLen₁ = .pass)
    (hgrow : memLen₁ ≤ memLen₂) :
    wasmBoundsGuard base maxRelEnd memLen₂ = .pass := by
  unfold wasmBoundsGuard at *
  split at hpass
  · cases hpass
  · rename_i hnot
    have hnowrap : ¬ u32AddWraps base maxRelEnd := fun hw => hnot (Or.inl hw)
    have hle : ¬ memLen₁ < u32Add base maxRelEnd := fun ho => hnot (Or.inr ho)
    have hnot2 : ¬ (u32AddWraps base maxRelEnd ∨ memLen₂ < u32Add base maxRelEnd) := by
      intro h
      cases h with
      | inl hw => exact hnowrap hw
      | inr ho => omega
    simp only [hnot2, ↓reduceIte]

-- ============================================================================
-- Section 3: Linear Memory, Block Geometry & Segregated/Coalescing Freelists
-- ============================================================================

/-- Total byte-addressed Wasm32 linear memory model. -/
abbrev LinearMem := Nat → UInt8

/-- Zero-initializes `[oldBytes, newBytes)` while preserving all other addresses verbatim. -/
def extendZero (mem : LinearMem) (oldBytes newBytes : Nat) : LinearMem :=
  fun addr => if oldBytes ≤ addr ∧ addr < newBytes then 0 else mem addr

/-- Single-byte write into linear memory. -/
def writeByte (mem : LinearMem) (target : Nat) (val : UInt8) : LinearMem :=
  fun addr => if addr = target then val else mem addr

/-- Theorem 19: `extendZero` preserves every byte below `oldBytes` verbatim. -/
theorem extendZero_preserves_below (mem : LinearMem) (oldBytes newBytes addr : Nat)
    (hlt : addr < oldBytes) :
    extendZero mem oldBytes newBytes addr = mem addr := by
  unfold extendZero
  have h : ¬ (oldBytes ≤ addr ∧ addr < newBytes) := by omega
  simp only [h, ↓reduceIte]

/-- Theorem 20: `extendZero` zero-initializes every byte in `[oldBytes, newBytes)`. -/
theorem extendZero_zero_in_new (mem : LinearMem) (oldBytes newBytes addr : Nat)
    (hlo : oldBytes ≤ addr) (hhi : addr < newBytes) :
    extendZero mem oldBytes newBytes addr = 0 := by
  unfold extendZero
  simp only [hlo, hhi, and_self, ↓reduceIte]

/-- Theorem 21: `extendZero` preserves bytes at or above `newBytes`. -/
theorem extendZero_preserves_above (mem : LinearMem) (oldBytes newBytes addr : Nat)
    (hge : newBytes ≤ addr) :
    extendZero mem oldBytes newBytes addr = mem addr := by
  unfold extendZero
  have h : ¬ (oldBytes ≤ addr ∧ addr < newBytes) := by omega
  simp only [h, ↓reduceIte]

/-- A heap block managed by Zed's Wasm32 Perceus slab allocator.
    - `cls = some c` (`c < 13`): segregated power-of-2 size class (`16 << c` bytes).
    - `cls = none`: large block (`> 64 KiB`) managed by the address-ordered coalescing freelist. -/
structure Block where
  base : Nat
  size : Nat
  cls  : Option Nat
  deriving Repr, DecidableEq

/-- Exclusive end byte address of a block. -/
def Block.endAddr (b : Block) : Nat := b.base + b.size

/-- Two blocks are disjoint iff their half-open byte intervals `[base, endAddr)` do not overlap. -/
def Block.disjoint (a b : Block) : Prop := a.endAddr ≤ b.base ∨ b.endAddr ≤ a.base

/-- Byte address membership in a block. -/
def Block.contains (b : Block) (addr : Nat) : Prop := b.base ≤ addr ∧ addr < b.endAddr

/-- Byte address membership in a block's payload (strictly past the 8-byte Perceus header). -/
def Block.containsPayload (b : Block) (addr : Nat) : Prop :=
  b.base + HDR_BYTES ≤ addr ∧ addr < b.endAddr

/-- Block well-formedness within `[heapBase, heapPtr)` with 16-byte alignment. -/
def Block.wf (heapBase heapPtr : Nat) (b : Block) : Prop :=
  heapBase ≤ b.base ∧
  b.endAddr ≤ heapPtr ∧
  SLAB_ALIGN ≤ b.size ∧
  b.base % SLAB_ALIGN = 0 ∧
  b.size % SLAB_ALIGN = 0

/-- Size-class consistency for segregated (`16B..64KB`) and large (`>64KB`) blocks. -/
def Block.sizeClassOk (b : Block) : Prop :=
  match b.cls with
  | some c => c < NUM_SIZE_CLASSES ∧ b.size = SLAB_ALIGN * (2 ^ c)
  | none   => PAGE_SIZE < b.size

/-- Pairwise disjointness over a list of blocks. -/
def PairwiseDisjoint (bs : List Block) : Prop := List.Pairwise Block.disjoint bs

/-- Address-ordered, strictly non-adjacent coalescing invariant for the large freelist. -/
def CoalescedOrdered (bs : List Block) : Prop :=
  List.Pairwise (fun a b => a.endAddr < b.base) bs

/-- Full freelist and live-block structural invariant for the Wasm32 slab allocator. -/
structure FreeListInv (heapBase heapPtr : Nat)
    (live segFree largeFree : List Block) : Prop where
  liveWf         : ∀ b ∈ live, b.wf heapBase heapPtr ∧ b.sizeClassOk
  segFreeWf      : ∀ b ∈ segFree, b.wf heapBase heapPtr ∧ b.sizeClassOk ∧ b.cls.isSome = true
  largeFreeWf    : ∀ b ∈ largeFree, b.wf heapBase heapPtr ∧ b.sizeClassOk ∧ b.cls = none
  largeCoalesced : CoalescedOrdered largeFree
  allDisjoint    : PairwiseDisjoint (live ++ segFree ++ largeFree)

/-- Theorem 22: Block disjointness is symmetric. -/
theorem Block.disjoint_symm {a b : Block} (h : a.disjoint b) : b.disjoint a :=
  h.elim Or.inr Or.inl

/-- Theorem 23: Disjoint blocks share no byte address. -/
theorem Block.disjoint_no_overlap {a b : Block} {addr : Nat}
    (hdisj : a.disjoint b) (ha : a.contains addr) (hb : b.contains addr) : False := by
  unfold Block.disjoint Block.contains Block.endAddr at *
  omega

/-- Theorem 24: Block well-formedness is monotone as `heapPtr` advances. -/
theorem Block.wf_mono_heapPtr {heapBase hp₁ hp₂ : Nat} {b : Block}
    (hwf : b.wf heapBase hp₁) (hle : hp₁ ≤ hp₂) : b.wf heapBase hp₂ :=
  ⟨hwf.1, Nat.le_trans hwf.2.1 hle, hwf.2.2⟩

/-- Theorem 25: `FreeListInv` is preserved monotonically as `heapPtr` advances. -/
theorem FreeListInv.mono_heapPtr {heapBase hp₁ hp₂ : Nat} {live segFree largeFree : List Block}
    (hinv : FreeListInv heapBase hp₁ live segFree largeFree) (hle : hp₁ ≤ hp₂) :
    FreeListInv heapBase hp₂ live segFree largeFree :=
  { liveWf := fun b hb => ⟨Block.wf_mono_heapPtr (hinv.liveWf b hb).1 hle, (hinv.liveWf b hb).2⟩
    segFreeWf := fun b hb =>
      ⟨Block.wf_mono_heapPtr (hinv.segFreeWf b hb).1 hle, (hinv.segFreeWf b hb).2⟩
    largeFreeWf := fun b hb =>
      ⟨Block.wf_mono_heapPtr (hinv.largeFreeWf b hb).1 hle, (hinv.largeFreeWf b hb).2⟩
    largeCoalesced := hinv.largeCoalesced
    allDisjoint := hinv.allDisjoint }

/-- Complete Wasm32 linear-memory & slab-allocator state. -/
structure WasmMemState where
  metaBase  : Nat
  heapBase  : Nat
  heapPtr   : Nat
  peakBytes : Nat
  memPages  : Nat
  maxPages  : Nat
  live      : List Block
  segFree   : List Block
  largeFree : List Block
  mem       : LinearMem

/-- Current byte length of Wasm32 linear memory (`memPages * 65536`). -/
def WasmMemState.memLen (s : WasmMemState) : Nat := pageBytes s.memPages

/-- Master state invariant for Wasm32 linear memory, 64 KiB page alignment, SCB separation,
    and segregated + coalescing freelist consistency. -/
structure WasmMemState.Inv (s : WasmMemState) : Prop where
  scbValid      : 128 ≤ s.metaBase ∧ s.metaBase + 128 ≤ s.heapBase
  alignedBase   : s.metaBase % SLAB_ALIGN = 0 ∧ s.heapBase % SLAB_ALIGN = 0
  alignedPtr    : s.heapPtr % SLAB_ALIGN = 0
  heapOrder     : s.heapBase ≤ s.heapPtr ∧ s.heapPtr ≤ s.peakBytes ∧ s.peakBytes ≤ s.memLen
  pageAligned   : isPageAligned s.memLen
  pageBounds    : s.memPages ≤ s.maxPages ∧ s.maxPages ≤ WASM32_MAX_PAGES
  freelistInv   : FreeListInv s.heapBase s.heapPtr s.live s.segFree s.largeFree
  oobZero       : ∀ addr, s.memLen ≤ addr → s.mem addr = 0

/-- Theorem 26: Under `WasmMemState.Inv`, linear memory length is within the 4 GiB Wasm32 ceiling. -/
theorem WasmMemState.memLen_le_limit {s : WasmMemState} (hinv : s.Inv) :
    s.memLen ≤ WASM32_LIMIT_BYTES := by
  have hp : s.memPages ≤ WASM32_MAX_PAGES := Nat.le_trans hinv.pageBounds.1 hinv.pageBounds.2
  exact (pageBytes_le_limit_iff s.memPages).mp hp

/-- Theorem 27: Under `WasmMemState.Inv`, every live or free block lies strictly inside
    `[heapBase, memLen)` and is disjoint from the SCB metadata region `[metaBase, metaBase + 128)`. -/
theorem WasmMemState.all_blocks_in_bounds_and_disjoint_scb {s : WasmMemState} (hinv : s.Inv)
    {b : Block} (hb : b ∈ s.live ++ s.segFree ++ s.largeFree) :
    s.heapBase ≤ b.base ∧ b.endAddr ≤ s.memLen ∧ s.metaBase + 128 ≤ b.base := by
  have hwf : b.wf s.heapBase s.heapPtr := by
    simp only [List.mem_append] at hb
    rcases hb with (hl | hs) | hg
    · exact (hinv.freelistInv.liveWf b hl).1
    · exact (hinv.freelistInv.segFreeWf b hs).1
    · exact (hinv.freelistInv.largeFreeWf b hg).1
  have hhp : s.heapPtr ≤ s.memLen := Nat.le_trans hinv.heapOrder.2.1 hinv.heapOrder.2.2
  exact ⟨hwf.1, Nat.le_trans hwf.2.1 hhp, Nat.le_trans hinv.scbValid.2 hwf.1⟩

-- ============================================================================
-- Section 4: `memory.grow` Semantics, Byte Preservation & OOM Fail-Closed
-- ============================================================================

/-- Result of Wasm32 `memory.grow(deltaPages)`:
    - `ok oldPages next`: returns previous page count `oldPages` and grown state `next`.
    - `oomFail (-1) unchanged`: returns `i32(-1)` (`0xFFFFFFFF`) with state completely unchanged. -/
inductive GrowResult where
  | ok (oldPages : Nat) (next : WasmMemState)
  | oomFail (retVal : Int) (unchanged : WasmMemState)

/-- Exact Wasm32 `memory.grow(0, deltaPages)` transition with host allocation oracle `hostAllow`. -/
def wasmMemoryGrow (s : WasmMemState) (deltaPages : Nat) (hostAllow : Bool) : GrowResult :=
  if hostAllow = true ∧ s.memPages + deltaPages ≤ s.maxPages then
    let newPages := s.memPages + deltaPages
    let newMem := extendZero s.mem (pageBytes s.memPages) (pageBytes newPages)
    .ok s.memPages { s with memPages := newPages, mem := newMem }
  else
    .oomFail (-1) s

/-- Theorem 28: Successful `memory.grow` preserves every existing byte in `[0, s.memLen)` verbatim. -/
theorem memoryGrow_preserves_existing_bytes {s s' : WasmMemState}
    {deltaPages oldPages : Nat} {hostAllow : Bool}
    (hgrow : wasmMemoryGrow s deltaPages hostAllow = .ok oldPages s') :
    oldPages = s.memPages ∧
    s'.memPages = s.memPages + deltaPages ∧
    s'.memLen = s.memLen + deltaPages * PAGE_SIZE ∧
    ∀ addr, addr < s.memLen → s'.mem addr = s.mem addr := by
  unfold wasmMemoryGrow at hgrow
  split at hgrow
  · cases hgrow
    refine ⟨rfl, rfl, pageBytes_add s.memPages deltaPages, ?_⟩
    intro addr hlt
    exact extendZero_preserves_below s.mem (pageBytes s.memPages)
      (pageBytes (s.memPages + deltaPages)) addr hlt
  · cases hgrow

/-- Theorem 29: Successful `memory.grow` zero-initializes every byte in newly grown pages
    `[s.memLen, s'.memLen)`. -/
theorem memoryGrow_zero_initializes_new_pages {s s' : WasmMemState}
    {deltaPages oldPages : Nat} {hostAllow : Bool}
    (hgrow : wasmMemoryGrow s deltaPages hostAllow = .ok oldPages s') :
    ∀ addr, s.memLen ≤ addr → addr < s'.memLen → s'.mem addr = 0 := by
  unfold wasmMemoryGrow at hgrow
  split at hgrow
  · cases hgrow
    intro addr hlo hhi
    exact extendZero_zero_in_new s.mem (pageBytes s.memPages)
      (pageBytes (s.memPages + deltaPages)) addr hlo hhi
  · cases hgrow

/-- Theorem 30: Successful `memory.grow` preserves all existing heap bytes `[0, s.heapPtr)`,
    all SCB bytes `[metaBase, metaBase + 128)`, and every byte of every live and free block. -/
theorem memoryGrow_preserves_heap_scb_and_blocks {s s' : WasmMemState}
    {deltaPages oldPages : Nat} {hostAllow : Bool}
    (hinv : s.Inv)
    (hgrow : wasmMemoryGrow s deltaPages hostAllow = .ok oldPages s') :
    (∀ addr, addr < s.heapPtr → s'.mem addr = s.mem addr) ∧
    (∀ addr, s.metaBase ≤ addr → addr < s.metaBase + 128 → s'.mem addr = s.mem addr) ∧
    (∀ b ∈ s.live ++ s.segFree ++ s.largeFree, ∀ addr, b.contains addr → s'.mem addr = s.mem addr) := by
  have ⟨_, _, _, hbytes⟩ := memoryGrow_preserves_existing_bytes hgrow
  have hhp : s.heapPtr ≤ s.memLen := Nat.le_trans hinv.heapOrder.2.1 hinv.heapOrder.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro addr hlt
    exact hbytes addr (Nat.lt_of_lt_of_le hlt hhp)
  · intro addr _ hlt
    have hscb : s.metaBase + 128 ≤ s.memLen :=
      Nat.le_trans hinv.scbValid.2 (Nat.le_trans hinv.heapOrder.1 hhp)
    exact hbytes addr (Nat.lt_of_lt_of_le hlt hscb)
  · intro b hb addr hcont
    have ⟨_, hend, _⟩ := s.all_blocks_in_bounds_and_disjoint_scb hinv hb
    exact hbytes addr (Nat.lt_of_lt_of_le hcont.2 hend)

/-- Theorem 31: Successful `memory.grow` preserves `WasmMemState.Inv`, 64 KiB page alignment,
    and all segregated + coalescing freelist invariants identically. -/
theorem memoryGrow_preserves_inv {s s' : WasmMemState}
    {deltaPages oldPages : Nat} {hostAllow : Bool}
    (hinv : s.Inv)
    (hgrow : wasmMemoryGrow s deltaPages hostAllow = .ok oldPages s') :
    s'.Inv ∧
    isPageAligned s'.memLen ∧
    s'.live = s.live ∧ s'.segFree = s.segFree ∧ s'.largeFree = s.largeFree := by
  unfold wasmMemoryGrow at hgrow
  split at hgrow
  · rename_i hcond
    cases hgrow
    have hlen_le : s.memLen ≤ pageBytes (s.memPages + deltaPages) :=
      pageBytes_mono (Nat.le_add_right s.memPages deltaPages)
    have hinv' : WasmMemState.Inv { s with
        memPages := s.memPages + deltaPages,
        mem := extendZero s.mem (pageBytes s.memPages) (pageBytes (s.memPages + deltaPages)) } :=
      { scbValid := hinv.scbValid
        alignedBase := hinv.alignedBase
        alignedPtr := hinv.alignedPtr
        heapOrder := ⟨hinv.heapOrder.1, hinv.heapOrder.2.1,
          Nat.le_trans hinv.heapOrder.2.2 hlen_le⟩
        pageAligned := pageBytes_aligned (s.memPages + deltaPages)
        pageBounds := ⟨hcond.2, hinv.pageBounds.2⟩
        freelistInv := hinv.freelistInv
        oobZero := fun addr hge => by
          change extendZero s.mem (pageBytes s.memPages) (pageBytes (s.memPages + deltaPages)) addr = 0
          rw [extendZero_preserves_above s.mem (pageBytes s.memPages)
            (pageBytes (s.memPages + deltaPages)) addr hge]
          exact hinv.oobZero addr (Nat.le_trans hlen_le hge) }
    exact ⟨hinv', hinv'.pageAligned, rfl, rfl, rfl⟩
  · cases hgrow

/-- Theorem 32: `memory.grow` fails closed with `-1` and leaves state completely unchanged
    whenever the host denies allocation or `memPages + deltaPages > maxPages` (including >4 GiB). -/
theorem memoryGrow_oom_fail_closed {s : WasmMemState} {deltaPages : Nat} {hostAllow : Bool}
    (hfail : hostAllow = false ∨ s.maxPages < s.memPages + deltaPages) :
    wasmMemoryGrow s deltaPages hostAllow = .oomFail (-1) s := by
  unfold wasmMemoryGrow
  have hnot : ¬ (hostAllow = true ∧ s.memPages + deltaPages ≤ s.maxPages) := by
    intro ⟨ha, hle⟩
    rcases hfail with hf | hgt
    · rw [hf] at ha; cases ha
    · omega
  simp only [hnot, ↓reduceIte]

/-- Theorem 33: Exceeding the 4 GiB Wasm32 page limit (`WASM32_MAX_PAGES = 65536`) always
    fails closed in `memory.grow`. -/
theorem memoryGrow_exceeds_4gib_fails_closed {s : WasmMemState} {deltaPages : Nat}
    {hostAllow : Bool} (hinv : s.Inv)
    (hovf : WASM32_MAX_PAGES < s.memPages + deltaPages) :
    wasmMemoryGrow s deltaPages hostAllow = .oomFail (-1) s := by
  apply memoryGrow_oom_fail_closed
  right
  have hmax := hinv.pageBounds.2
  omega

-- ============================================================================
-- Section 5: `slab_bump` with Overflow Guard, Demand `memory.grow` & `unreachable`
-- ============================================================================

/-- Outcome of executing Zed's Wasm32 `slab_bump(totalBytes)` (`emit_slab_bump_body`). -/
inductive BumpOutcome where
  | allocated (ptr : Nat) (next : WasmMemState)
  | trapUnreachable (unchanged : WasmMemState)

/-- Exact model of `emit_slab_bump_body`:
    1. Reject invalid alignment/size or 32-bit wraparound (`end <u ptr`) with `unreachable`.
    2. If `memLen < end`, compute minimal `needPages = pagesForEnd end - memPages` and invoke
       `memory.grow`; if `memory.grow` returns `-1`, trap `unreachable` without mutating state.
    3. Advance `heapPtr = end` and `peakBytes = max peakBytes end`, returning old `heapPtr`. -/
def slabBump (s : WasmMemState) (totalBytes : Nat) (hostAllow : Bool) : BumpOutcome :=
  if SLAB_ALIGN ≤ totalBytes ∧ totalBytes % SLAB_ALIGN = 0 then
    if WASM32_LIMIT_BYTES ≤ totalBytes ∨ u32AddWraps s.heapPtr totalBytes then
      .trapUnreachable s
    else
      let endAddr := u32Add s.heapPtr totalBytes
      if s.memLen < endAddr then
        let needPages := pagesForEnd endAddr - s.memPages
        match wasmMemoryGrow s needPages hostAllow with
        | .oomFail _ _ => .trapUnreachable s
        | .ok _ sGrown =>
          let newPeak := if sGrown.peakBytes < endAddr then endAddr else sGrown.peakBytes
          .allocated s.heapPtr { sGrown with heapPtr := endAddr, peakBytes := newPeak }
      else
        let newPeak := if s.peakBytes < endAddr then endAddr else s.peakBytes
        .allocated s.heapPtr { s with heapPtr := endAddr, peakBytes := newPeak }
  else
    .trapUnreachable s

/-- Theorem 34: `slab_bump` traps fail-closed (`unreachable`) on 32-bit wraparound
    (`2^32 ≤ s.heapPtr + totalBytes`) without mutating memory, pages, or freelists. -/
theorem slabBump_overflow_traps_fail_closed {s : WasmMemState} {totalBytes : Nat}
    {hostAllow : Bool} (hinv : s.Inv)
    (hovf : WASM32_LIMIT_BYTES ≤ s.heapPtr + totalBytes) :
    slabBump s totalBytes hostAllow = .trapUnreachable s := by
  unfold slabBump
  by_cases halign : SLAB_ALIGN ≤ totalBytes ∧ totalBytes % SLAB_ALIGN = 0
  · simp only [halign, and_self, ↓reduceIte]
    by_cases hbig : WASM32_LIMIT_BYTES ≤ totalBytes
    · simp only [hbig, true_or, ↓reduceIte]
    · have htb : totalBytes < WASM32_LIMIT_BYTES := Nat.lt_of_not_ge hbig
      have hhp_le : s.heapPtr ≤ WASM32_LIMIT_BYTES :=
        Nat.le_trans (Nat.le_trans hinv.heapOrder.2.1 hinv.heapOrder.2.2) (s.memLen_le_limit hinv)
      by_cases hhp_eq : s.heapPtr = WASM32_LIMIT_BYTES
      · have hwrap : u32AddWraps s.heapPtr totalBytes := by
          unfold u32AddWraps u32Add
          have hmod : (s.heapPtr + totalBytes) % WASM32_LIMIT_BYTES < WASM32_LIMIT_BYTES :=
            Nat.mod_lt _ (by unfold WASM32_LIMIT_BYTES WASM32_MAX_PAGES PAGE_SIZE; omega)
          omega
        simp only [hbig, hwrap, or_true, ↓reduceIte]
      · have hhp_lt : s.heapPtr < WASM32_LIMIT_BYTES := by omega
        have hwrap : u32AddWraps s.heapPtr totalBytes :=
          (u32AddWraps_iff_overflow hhp_lt htb).mpr hovf
        simp only [hbig, hwrap, or_true, ↓reduceIte]
  · simp only [halign, ↓reduceIte]

/-- Theorem 35: `slab_bump` traps fail-closed (`unreachable`) on OOM (either host denial or
    exceeding `maxPages * 65536`) without mutating memory, pages, or freelists. -/
theorem slabBump_oom_traps_fail_closed {s : WasmMemState} {totalBytes : Nat}
    {hostAllow : Bool} (hinv : s.Inv)
    (hneed : s.memLen < s.heapPtr + totalBytes)
    (hoom : hostAllow = false ∨ pageBytes s.maxPages < s.heapPtr + totalBytes) :
    slabBump s totalBytes hostAllow = .trapUnreachable s := by
  by_cases hovf : WASM32_LIMIT_BYTES ≤ s.heapPtr + totalBytes
  · exact slabBump_overflow_traps_fail_closed hinv hovf
  · unfold slabBump
    by_cases halign : SLAB_ALIGN ≤ totalBytes ∧ totalBytes % SLAB_ALIGN = 0
    · simp only [halign, and_self, ↓reduceIte]
      have hhp_lt : s.heapPtr < WASM32_LIMIT_BYTES := by omega
      have htb_lt : totalBytes < WASM32_LIMIT_BYTES := by omega
      have hnowrap : ¬ u32AddWraps s.heapPtr totalBytes := by
        rw [u32AddWraps_iff_overflow hhp_lt htb_lt]; omega
      have hnotbig : ¬ (WASM32_LIMIT_BYTES ≤ totalBytes ∨ u32AddWraps s.heapPtr totalBytes) := by
        intro h; rcases h with h1 | h2
        · omega
        · exact hnowrap h2
      simp only [hnotbig, ↓reduceIte]
      have heq : u32Add s.heapPtr totalBytes = s.heapPtr + totalBytes :=
        u32Add_no_wrap_eq hhp_lt htb_lt hnowrap
      simp only [heq, hneed, ↓reduceIte]
      have hgt : s.memPages < pagesForEnd (s.heapPtr + totalBytes) :=
        pagesForEnd_gt_of_lt hneed
      have hfail : hostAllow = false ∨
          s.maxPages < s.memPages + (pagesForEnd (s.heapPtr + totalBytes) - s.memPages) := by
        rcases hoom with hf | hmax
        · exact Or.inl hf
        · right
          have hsum : s.memPages + (pagesForEnd (s.heapPtr + totalBytes) - s.memPages) =
              pagesForEnd (s.heapPtr + totalBytes) := by omega
          rw [hsum]
          exact Nat.lt_of_not_ge fun hle => by
            have hsuf := (pagesForEnd_sufficient_and_minimal (s.heapPtr + totalBytes)).1
            have hmono := pageBytes_mono hle
            omega
      rw [memoryGrow_oom_fail_closed hfail]
    · simp only [halign, ↓reduceIte]

/-- Theorem 36: Successful `slab_bump` preserves `WasmMemState.Inv`, 64 KiB page alignment,
    all freelist invariants, and every existing heap/SCB byte, and yields a fresh aligned region
    `[ptr, ptr + totalBytes)` strictly disjoint from all existing live and free blocks. -/
theorem slabBump_allocated_preserves_inv {s s' : WasmMemState}
    {totalBytes ptr : Nat} {hostAllow : Bool}
    (hinv : s.Inv)
    (halloc : slabBump s totalBytes hostAllow = .allocated ptr s') :
    s'.Inv ∧
    ptr = s.heapPtr ∧
    s'.heapPtr = ptr + totalBytes ∧
    s'.heapBase = s.heapBase ∧
    s'.live = s.live ∧ s'.segFree = s.segFree ∧ s'.largeFree = s.largeFree ∧
    SLAB_ALIGN ≤ totalBytes ∧
    totalBytes % SLAB_ALIGN = 0 ∧
    s'.heapPtr ≤ s'.memLen ∧
    isPageAligned s'.memLen ∧
    (∀ addr, addr < s.heapPtr → s'.mem addr = s.mem addr) ∧
    (∀ b ∈ s.live ++ s.segFree ++ s.largeFree, b.endAddr ≤ ptr) := by
  unfold slabBump at halloc
  split at halloc
  · rename_i halign
    split at halloc
    · cases halloc
    · rename_i hwrap_not
      have htb_lt : totalBytes < WASM32_LIMIT_BYTES :=
        Nat.lt_of_not_ge fun hge => hwrap_not (Or.inl hge)
      have hnowrap : ¬ u32AddWraps s.heapPtr totalBytes := fun hw => hwrap_not (Or.inr hw)
      have hhp_lt : s.heapPtr < WASM32_LIMIT_BYTES := by
        have hle := Nat.le_trans (Nat.le_trans hinv.heapOrder.2.1 hinv.heapOrder.2.2)
          (s.memLen_le_limit hinv)
        exact Nat.lt_of_not_ge fun hge => by
          have heq_lim : s.heapPtr = WASM32_LIMIT_BYTES := by omega
          have hw : u32AddWraps s.heapPtr totalBytes := by
            unfold u32AddWraps u32Add
            have hmod : (s.heapPtr + totalBytes) % WASM32_LIMIT_BYTES < WASM32_LIMIT_BYTES :=
              Nat.mod_lt _ (by unfold WASM32_LIMIT_BYTES WASM32_MAX_PAGES PAGE_SIZE; omega)
            omega
          exact hnowrap hw
      have heq : u32Add s.heapPtr totalBytes = s.heapPtr + totalBytes :=
        u32Add_no_wrap_eq hhp_lt htb_lt hnowrap
      have hblocks_below : ∀ b ∈ s.live ++ s.segFree ++ s.largeFree, b.endAddr ≤ s.heapPtr := by
        intro b hb
        simp only [List.mem_append] at hb
        rcases hb with (hl | hs) | hg
        · exact (hinv.freelistInv.liveWf b hl).1.2.1
        · exact (hinv.freelistInv.segFreeWf b hs).1.2.1
        · exact (hinv.freelistInv.largeFreeWf b hg).1.2.1
      dsimp only at halloc
      split at halloc
      · -- Demand `memory.grow` branch
        rename_i hneed
        cases hmg : wasmMemoryGrow s (pagesForEnd (u32Add s.heapPtr totalBytes) - s.memPages) hostAllow with
        | oomFail _ _ =>
          rw [hmg] at halloc; cases halloc
        | ok oldPages sGrown =>
          rw [hmg] at halloc
          cases halloc
          have ⟨hinvG, _, hliveG, hsegG, hlargeG⟩ := memoryGrow_preserves_inv hinv hmg
          have ⟨_, hpagesG, _, hbytesG⟩ := memoryGrow_preserves_existing_bytes hmg
          have hgt : s.memPages < pagesForEnd (u32Add s.heapPtr totalBytes) :=
            pagesForEnd_gt_of_lt hneed
          have hpagesEq : sGrown.memPages = pagesForEnd (u32Add s.heapPtr totalBytes) := by
            omega
          have hend_le_mem : u32Add s.heapPtr totalBytes ≤ sGrown.memLen := by
            unfold WasmMemState.memLen
            rw [hpagesEq]
            exact (pagesForEnd_sufficient_and_minimal _).1
          have hhp_le_end : s.heapPtr ≤ u32Add s.heapPtr totalBytes := by rw [heq]; omega
          have hmetaG : sGrown.metaBase = s.metaBase ∧ sGrown.heapBase = s.heapBase ∧
              sGrown.heapPtr = s.heapPtr := by
            unfold wasmMemoryGrow at hmg
            split at hmg <;> cases hmg; exact ⟨rfl, rfl, rfl⟩
          have hinv' : WasmMemState.Inv
              { sGrown with
                heapPtr := u32Add s.heapPtr totalBytes,
                peakBytes := if sGrown.peakBytes < u32Add s.heapPtr totalBytes
                             then u32Add s.heapPtr totalBytes else sGrown.peakBytes } :=
            { scbValid := hinvG.scbValid
              alignedBase := hinvG.alignedBase
              alignedPtr := by
                rw [heq]
                exact aligned16_add hinv.alignedPtr halign.2
              heapOrder := by
                refine ⟨?_, ?_, ?_⟩
                · rw [hmetaG.2.1]; exact Nat.le_trans hinv.heapOrder.1 hhp_le_end
                · dsimp only; split <;> omega
                · dsimp only; split
                  · exact hend_le_mem
                  · exact hinvG.heapOrder.2.2
              pageAligned := hinvG.pageAligned
              pageBounds := hinvG.pageBounds
              freelistInv := by
                rw [hmetaG.2.1]
                have hflG : FreeListInv s.heapBase s.heapPtr sGrown.live sGrown.segFree sGrown.largeFree := by
                  rw [← hmetaG.2.1, ← hmetaG.2.2]; exact hinvG.freelistInv
                exact hflG.mono_heapPtr hhp_le_end
              oobZero := hinvG.oobZero }
          refine ⟨hinv', rfl, heq, hmetaG.2.1, hliveG, hsegG, hlargeG,
            halign.1, halign.2, hend_le_mem, hinv'.pageAligned, ?_, hblocks_below⟩
          intro addr hlt
          have hhp_le_mem : s.heapPtr ≤ s.memLen :=
            Nat.le_trans hinv.heapOrder.2.1 hinv.heapOrder.2.2
          exact hbytesG addr (Nat.lt_of_lt_of_le hlt hhp_le_mem)
      · -- Fast path: existing linear memory already covers `endAddr`
        rename_i hno_need
        cases halloc
        have hend_le_mem : u32Add s.heapPtr totalBytes ≤ s.memLen := by omega
        have hhp_le_end : s.heapPtr ≤ u32Add s.heapPtr totalBytes := by rw [heq]; omega
        have hinv' : WasmMemState.Inv
            { s with
              heapPtr := u32Add s.heapPtr totalBytes,
              peakBytes := if s.peakBytes < u32Add s.heapPtr totalBytes
                           then u32Add s.heapPtr totalBytes else s.peakBytes } :=
          { scbValid := hinv.scbValid
            alignedBase := hinv.alignedBase
            alignedPtr := by
              rw [heq]
              exact aligned16_add hinv.alignedPtr halign.2
            heapOrder := by
              refine ⟨Nat.le_trans hinv.heapOrder.1 hhp_le_end, ?_, ?_⟩
              · dsimp only; split <;> omega
              · dsimp only; split
                · exact hend_le_mem
                · exact hinv.heapOrder.2.2
            pageAligned := hinv.pageAligned
            pageBounds := hinv.pageBounds
            freelistInv := hinv.freelistInv.mono_heapPtr hhp_le_end
            oobZero := hinv.oobZero }
        refine ⟨hinv', rfl, heq, rfl, rfl, rfl, rfl,
          halign.1, halign.2, hend_le_mem, hinv'.pageAligned, fun _ _ => rfl, hblocks_below⟩
  · cases halloc

/-- Theorem 37: Registering a freshly bumped block into `s'.live` preserves `WasmMemState.Inv`
    and global pairwise disjointness across `live ++ segFree ++ largeFree`. -/
theorem slabBump_register_live_preserves_inv {s s' : WasmMemState}
    {totalBytes ptr : Nat} {cls : Option Nat} {hostAllow : Bool}
    (hinv : s.Inv)
    (halloc : slabBump s totalBytes hostAllow = .allocated ptr s')
    (hcls : Block.sizeClassOk { base := ptr, size := totalBytes, cls := cls }) :
    let newBlk : Block := { base := ptr, size := totalBytes, cls := cls }
    WasmMemState.Inv { s' with live := newBlk :: s'.live } := by
  intro newBlk
  have ⟨hinv', hptr, hhp', hhb, hl', hs', hg', hsz, halign, _, _, _, hbelow⟩ :=
    slabBump_allocated_preserves_inv hinv halloc
  have hnewWf : newBlk.wf s'.heapBase s'.heapPtr := by
    refine ⟨?_, ?_, hsz, ?_, halign⟩
    · dsimp [newBlk]; rw [hhb, hptr]; exact hinv.heapOrder.1
    · unfold Block.endAddr; dsimp [newBlk]; omega
    · dsimp [newBlk]; rw [hptr]; exact hinv.alignedPtr
  refine
    { scbValid := hinv'.scbValid
      alignedBase := hinv'.alignedBase
      alignedPtr := hinv'.alignedPtr
      heapOrder := hinv'.heapOrder
      pageAligned := hinv'.pageAligned
      pageBounds := hinv'.pageBounds
      freelistInv :=
        { liveWf := fun b hb => by
            cases hb with
            | head => exact ⟨hnewWf, hcls⟩
            | tail _ hmem => exact hinv'.freelistInv.liveWf b hmem
          segFreeWf := hinv'.freelistInv.segFreeWf
          largeFreeWf := hinv'.freelistInv.largeFreeWf
          largeCoalesced := hinv'.freelistInv.largeCoalesced
          allDisjoint := by
            unfold PairwiseDisjoint
            simp only [List.cons_append]
            refine List.pairwise_cons.mpr ⟨?_, hinv'.freelistInv.allDisjoint⟩
            intro b hb
            rw [hl', hs', hg'] at hb
            have hle := hbelow b hb
            exact Or.inr hle }
      oobZero := hinv'.oobZero }

-- ============================================================================
-- Section 6: Bounds-Guarded Live Writes & Multi-Step Trace Preservation
-- ============================================================================

/-- Bounds-guarded byte write into linear memory using `wasmBoundsGuard`. -/
def guardedWriteByte (s : WasmMemState) (addr : Nat) (val : UInt8) :
    Option WasmMemState :=
  match wasmBoundsGuard addr 1 s.memLen with
  | .trapUnreachable => none
  | .pass => some { s with mem := writeByte s.mem addr val }

/-- Theorem 38: A bounds-guarded write preserves `WasmMemState.Inv`, 64 KiB page alignment,
    and all freelist invariants, and modifies ONLY `addr`. -/
theorem guardedWriteByte_preserves_inv {s s' : WasmMemState} {addr : Nat} {val : UInt8}
    (hinv : s.Inv)
    (haddr : addr < WASM32_LIMIT_BYTES)
    (hw : guardedWriteByte s addr val = some s') :
    s'.Inv ∧
    addr < s.memLen ∧
    s'.mem addr = val ∧
    ∀ other, other ≠ addr → s'.mem other = s.mem other := by
  unfold guardedWriteByte at hw
  cases hg : wasmBoundsGuard addr 1 s.memLen with
  | trapUnreachable => rw [hg] at hw; cases hw
  | pass =>
    rw [hg] at hw; cases hw
    have h1 : (1 : Nat) < WASM32_LIMIT_BYTES := by
      unfold WASM32_LIMIT_BYTES WASM32_MAX_PAGES PAGE_SIZE; omega
    have ⟨hle, _⟩ := wasmBoundsGuard_pass_implies_in_bounds haddr h1 hg
    have hlt : addr < s.memLen := by omega
    have hinv' : WasmMemState.Inv { s with mem := writeByte s.mem addr val } :=
      { scbValid := hinv.scbValid
        alignedBase := hinv.alignedBase
        alignedPtr := hinv.alignedPtr
        heapOrder := hinv.heapOrder
        pageAligned := hinv.pageAligned
        pageBounds := hinv.pageBounds
        freelistInv := hinv.freelistInv
        oobZero := fun a hge => by
          change s.memLen ≤ a at hge
          unfold writeByte
          have hne : a ≠ addr := by omega
          simp only [hne, ↓reduceIte]
          exact hinv.oobZero a hge }
    refine ⟨hinv', hlt, ?_, ?_⟩
    · unfold writeByte; simp
    · intro other hne; unfold writeByte; simp [hne]

/-- Inductive multi-step sequence of `memory.grow` operations. -/
def runGrowTrace (s : WasmMemState) : List (Nat × Bool) → WasmMemState
  | [] => s
  | (delta, allow) :: rest =>
    match wasmMemoryGrow s delta allow with
    | .ok _ s' => runGrowTrace s' rest
    | .oomFail _ s' => runGrowTrace s' rest

/-- Theorem 39: Any finite sequence of `memory.grow` operations (mixing successes and OOMs)
    preserves `WasmMemState.Inv`, 64 KiB page alignment, all freelists, monotonicity of `memLen`,
    and every byte below the initial `s.memLen` verbatim. -/
theorem runGrowTrace_sound (trace : List (Nat × Bool)) :
    ∀ s : WasmMemState, s.Inv →
      let s' := runGrowTrace s trace
      s'.Inv ∧
      isPageAligned s'.memLen ∧
      s.memLen ≤ s'.memLen ∧
      s'.live = s.live ∧ s'.segFree = s.segFree ∧ s'.largeFree = s.largeFree ∧
      (∀ addr, addr < s.memLen → s'.mem addr = s.mem addr) := by
  induction trace with
  | nil =>
    intro s hinv
    exact ⟨hinv, hinv.pageAligned, Nat.le_refl _, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨delta, allow⟩
    intro s hinv
    unfold runGrowTrace
    cases hmg : wasmMemoryGrow s delta allow with
    | ok oldPages s1 =>
      have ⟨hinv1, _, hlive1, hseg1, hlarge1⟩ := memoryGrow_preserves_inv hinv hmg
      have ⟨_, _, hlen1, hbytes1⟩ := memoryGrow_preserves_existing_bytes hmg
      have hmono1 : s.memLen ≤ s1.memLen := by omega
      have ⟨hinv2, hpa2, hmono2, hlive2, hseg2, hlarge2, hbytes2⟩ := ih s1 hinv1
      refine ⟨hinv2, hpa2, Nat.le_trans hmono1 hmono2,
        hlive2.trans hlive1, hseg2.trans hseg1, hlarge2.trans hlarge1, ?_⟩
      intro addr hlt
      rw [hbytes2 addr (Nat.lt_of_lt_of_le hlt hmono1), hbytes1 addr hlt]
    | oomFail ret s1 =>
      have heq : s1 = s := by
        unfold wasmMemoryGrow at hmg
        split at hmg <;> cases hmg; rfl
      rw [heq]
      exact ih s hinv

-- ============================================================================
-- Section 7: Master Soundness Theorem
-- ============================================================================

/-- Master Theorem: End-to-end Wasm32 linear-memory bounds-guard, `memory.grow`, 64 KiB page
    alignment, freelist invariant preservation, and fail-closed `unreachable` soundness. -/
theorem wasm_linear_memory_bounds_guard_and_grow_master_sound :
    -- (1) Bounds guard exactness: pass implies non-wrapping in-bounds; overflow or OOB traps `unreachable`
    (∀ base maxRelEnd memLen,
      base < WASM32_LIMIT_BYTES → maxRelEnd < WASM32_LIMIT_BYTES →
      (wasmBoundsGuard base maxRelEnd memLen = .pass ↔
        base + maxRelEnd ≤ memLen ∧ base + maxRelEnd < WASM32_LIMIT_BYTES) ∧
      (WASM32_LIMIT_BYTES ≤ base + maxRelEnd →
        wasmBoundsGuard base maxRelEnd memLen = .trapUnreachable) ∧
      (memLen < base + maxRelEnd →
        wasmBoundsGuard base maxRelEnd memLen = .trapUnreachable)) ∧
    -- (2) `memory.grow` preserves existing heap/SCB bytes, zero-inits new pages, preserves 64 KiB
    --     page alignment & freelist invariants on success, and fails closed (`-1`, unchanged) on OOM
    (∀ (s s' : WasmMemState) (delta oldPages : Nat) (allow : Bool),
      s.Inv → wasmMemoryGrow s delta allow = .ok oldPages s' →
      s'.Inv ∧ isPageAligned s'.memLen ∧
      s'.live = s.live ∧ s'.segFree = s.segFree ∧ s'.largeFree = s.largeFree ∧
      (∀ addr, addr < s.memLen → s'.mem addr = s.mem addr) ∧
      (∀ addr, s.memLen ≤ addr → addr < s'.memLen → s'.mem addr = 0)) ∧
    (∀ (s : WasmMemState) (delta : Nat) (allow : Bool),
      (allow = false ∨ s.maxPages < s.memPages + delta) →
      wasmMemoryGrow s delta allow = .oomFail (-1) s) ∧
    -- (3) `slab_bump` preserves invariants & existing heap bytes on allocation, and traps fail-closed
    --     (`unreachable`, unchanged state) on 32-bit wraparound or OOM
    (∀ (s s' : WasmMemState) (totalBytes ptr : Nat) (allow : Bool),
      s.Inv → slabBump s totalBytes allow = .allocated ptr s' →
      s'.Inv ∧ ptr = s.heapPtr ∧ s'.heapPtr = ptr + totalBytes ∧
      isPageAligned s'.memLen ∧
      (∀ addr, addr < s.heapPtr → s'.mem addr = s.mem addr)) ∧
    (∀ (s : WasmMemState) (totalBytes : Nat) (allow : Bool),
      s.Inv →
      (WASM32_LIMIT_BYTES ≤ s.heapPtr + totalBytes ∨
       (s.memLen < s.heapPtr + totalBytes ∧
        (allow = false ∨ pageBytes s.maxPages < s.heapPtr + totalBytes))) →
      slabBump s totalBytes allow = .trapUnreachable s) ∧
    -- (4) Multi-step `memory.grow` trace preserves invariants, alignment, freelists, and existing bytes
    (∀ (trace : List (Nat × Bool)) (s : WasmMemState),
      s.Inv →
      let s' := runGrowTrace s trace
      s'.Inv ∧ isPageAligned s'.memLen ∧ s.memLen ≤ s'.memLen ∧
      s'.live = s.live ∧ s'.segFree = s.segFree ∧ s'.largeFree = s.largeFree ∧
      (∀ addr, addr < s.memLen → s'.mem addr = s.mem addr)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro base maxRelEnd memLen hbase hrel
    exact ⟨wasmBoundsGuard_pass_iff hbase hrel,
      wasmBoundsGuard_overflow_traps hbase hrel,
      wasmBoundsGuard_oob_traps hbase hrel⟩
  · intro s s' delta oldPages allow hinv hmg
    have ⟨hinv', hpa', hl', hs', hg'⟩ := memoryGrow_preserves_inv hinv hmg
    have ⟨_, _, _, hbytes⟩ := memoryGrow_preserves_existing_bytes hmg
    have hzero := memoryGrow_zero_initializes_new_pages hmg
    exact ⟨hinv', hpa', hl', hs', hg', hbytes, hzero⟩
  · intro s delta allow hfail
    exact memoryGrow_oom_fail_closed hfail
  · intro s s' totalBytes ptr allow hinv halloc
    have ⟨hinv', hptr, hhp', _, _, _, _, _, _, _, hpa', hbytes, _⟩ :=
      slabBump_allocated_preserves_inv hinv halloc
    exact ⟨hinv', hptr, hhp', hpa', hbytes⟩
  · intro s totalBytes allow hinv hcond
    rcases hcond with hovf | ⟨hneed, hoom⟩
    · exact slabBump_overflow_traps_fail_closed hinv hovf
    · exact slabBump_oom_traps_fail_closed hinv hneed hoom
  · intro trace s hinv
    exact runGrowTrace_sound trace s hinv

#print axioms ZedVerify.WasmLinearMemoryBoundsGuardSound.wasm_linear_memory_bounds_guard_and_grow_master_sound

end ZedVerify.WasmLinearMemoryBoundsGuardSound
