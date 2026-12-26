/-
  Wave 89 Formal Proof (`w89_lean_07_x64_avx2_gather`):
  x86-64 AVX2 Masked 4x64 / 8x32 Vector Load/Store, Gather, and Loop Peeling Bounds Soundness.

  Standalone zero-trust Lean 4.36 mechanization (pure Lean core / `Init`, zero Mathlib imports).

  Models and proves:
    1. x86-64 4 KiB page geometry (`PAGE_SIZE = 4096`), 256-bit YMM register width
       (`AVX2_BYTES = 32`), 4×64-bit (`w64`) and 8×32-bit (`w32`) lane layouts,
       buffer byte bounds, guard-page crossing arithmetic, and single-page containment
       for 32-byte aligned YMM accesses (`aligned_avx2_single_page`).
    2. AVX2 sign-bit lane-mask semantics (`VPMASKMOVD`, `VPMASKMOVQ`, `VPGATHERDD`,
       `VPGATHERQQ`), canonical tail masks (`tailMask`), and bounds-checked gather masks
       (`gatherMask`), proving exact lane-activation characterizations.
    3. Fault-aware byte-level operational semantics (`MemOutcome`, `vpmaskmovLoad`,
       `vpmaskmovStore`, `vpgatherLoad`) where active lanes check page mappings for every
       touched byte and masked-off lanes suppress memory access and `#PF` faults:
         - Page-boundary no-fault soundness for 4×64 and 8×32 masked loads, masked stores,
           and masked gathers — even when the buffer ends flush against an unmapped 4 KiB
           guard page (`byteEnd % 4096 = 0`).
         - Strict in-bounds byte footprint (`touchedAddrs`) and frame preservation for
           masked stores (zero writes outside `[base, byteEnd)` or to masked-off lanes).
         - Exact functional equivalence to scalar element reads (zero-masking on
           `VPMASKMOV*`, merge-masking on `VPGATHER*`).
    4. Three-phase alignment loop peeling (prologue → 32-byte aligned full-vector main body
       → masked epilogue), proving exact index partitioning, 32-byte main-loop alignment,
       single-page containment of every main-body vector access, no-fault execution, and
       end-to-end equivalence between peeled AVX2 vector reads and scalar reads.
    5. Six concrete negative-control refutation theorems (`¬ ...`) proving buggy variants
       (unmasked 4×64 tail load, unmasked 8×32 tail store, off-by-one tail mask, width-mismatched
       sign-bit mask, unmasked OOB gather index, and unaligned page-straddling vector) fail.
    6. Six executable `rfl`/`decide` witnesses and a master soundness theorem audited with
       `#print axioms` (zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `implemented_by`).
-/

namespace ZedVerify.X64Avx2GatherMaskBoundsSound

/-! === PART 1: x86-64 PAGE GEOMETRY, AVX2 LANE LAYOUTS & GUARD-PAGE MEMORY MODEL === -/

/-- x86-64 hardware virtual memory page size: 4 KiB (4096 bytes). -/
def PAGE_SIZE : Nat := 4096

/-- x86-64 AVX2 256-bit YMM register width in bytes. -/
def AVX2_BYTES : Nat := 32

/-- AVX2 integer/float vector lane configuration: 8×32-bit (`w32`) or 4×64-bit (`w64`). -/
inductive LaneWidth where
  | w32
  | w64
  deriving DecidableEq, Repr

/-- Bytes per element for each AVX2 lane configuration. -/
def LaneWidth.elemBytes : LaneWidth → Nat
  | .w32 => 4
  | .w64 => 8

/-- Number of lanes per 256-bit YMM register. -/
def LaneWidth.numLanes : LaneWidth → Nat
  | .w32 => 8
  | .w64 => 4

/-- Sign-bit value (`2^31` for 32-bit lanes, `2^63` for 64-bit lanes) inspected by AVX2 mask ops. -/
def LaneWidth.signBit : LaneWidth → Nat
  | .w32 => 2 ^ 31
  | .w64 => 2 ^ 63

/-- Number of 4 KiB page index containing virtual byte address `addr`. -/
def pageOf (addr : Nat) : Nat := addr / PAGE_SIZE

/-- Byte offset within the 4 KiB page containing `addr`. -/
def pageOffset (addr : Nat) : Nat := addr % PAGE_SIZE

/-- Contiguous typed buffer in virtual memory: `[base, base + len * width.elemBytes)`. -/
structure Buffer where
  base  : Nat
  len   : Nat
  width : LaneWidth
  deriving DecidableEq, Repr

/-- Exclusive end byte address of a buffer. -/
def Buffer.byteEnd (b : Buffer) : Nat :=
  b.base + b.len * b.width.elemBytes

/-- Byte address of byte `k` inside element `idx` of buffer `b`. -/
def elemByteAddr (b : Buffer) (idx k : Nat) : Nat :=
  b.base + idx * b.width.elemBytes + k

/-- Byte address of element `idx` of buffer `b`. -/
def elemBaseAddr (b : Buffer) (idx : Nat) : Nat :=
  b.base + idx * b.width.elemBytes

/-- Predicate: virtual byte address `addr` lies strictly within `[b.base, b.byteEnd)`. -/
def InBoundsByte (b : Buffer) (addr : Nat) : Prop :=
  b.base ≤ addr ∧ addr < b.byteEnd

/-- Page-table-aware byte-addressable memory model.
    `pageMapped p = false` models an unmapped / guard page that triggers `#PF` on any access. -/
structure Memory where
  readByte   : Nat → Nat
  pageMapped : Nat → Bool

/-- Whether virtual byte address `addr` is backed by a mapped 4 KiB page. -/
def Memory.isMapped (mem : Memory) (addr : Nat) : Bool :=
  mem.pageMapped (pageOf addr)

/-- Update a single mapped byte in memory. -/
def Memory.writeByte (mem : Memory) (addr val : Nat) : Memory :=
  { mem with readByte := fun a => if a == addr then val % 256 else mem.readByte a }

/-- Every byte belonging to buffer `b` resides in a mapped page. -/
def BufferMapped (mem : Memory) (b : Buffer) : Prop :=
  ∀ addr, InBoundsByte b addr → mem.isMapped addr = true

/-- Buffer `b` ends flush against a 4 KiB page boundary whose next page is an unmapped guard page. -/
def GuardPageAfter (mem : Memory) (b : Buffer) : Prop :=
  b.byteEnd % PAGE_SIZE = 0 ∧ mem.pageMapped (pageOf b.byteEnd) = false

theorem lane_width_product (w : LaneWidth) : w.numLanes * w.elemBytes = AVX2_BYTES := by
  cases w <;> decide

theorem elemBytes_pos (w : LaneWidth) : 0 < w.elemBytes := by
  cases w <;> decide

theorem numLanes_pos (w : LaneWidth) : 0 < w.numLanes := by
  cases w <;> decide

theorem avx2_divides_page_size : PAGE_SIZE % AVX2_BYTES = 0 := by
  decide

theorem elemBytes_divides_avx2 (w : LaneWidth) : AVX2_BYTES % w.elemBytes = 0 := by
  cases w <;> decide

/-- Theorem 1: Every byte `k < elemBytes` of an in-bounds element `idx < b.len` is in-bounds. -/
theorem elem_bytes_in_bounds (b : Buffer) {idx k : Nat}
    (hidx : idx < b.len) (hk : k < b.width.elemBytes) :
    InBoundsByte b (elemByteAddr b idx k) := by
  unfold InBoundsByte elemByteAddr Buffer.byteEnd
  constructor
  · omega
  · have hstep : (idx + 1) * b.width.elemBytes ≤ b.len * b.width.elemBytes :=
      Nat.mul_le_mul_right b.width.elemBytes hidx
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega

/-- Theorem 2: Every byte of an in-bounds element in a mapped buffer is page-mapped. -/
theorem elem_bytes_mapped (mem : Memory) (b : Buffer)
    (hmapped : BufferMapped mem b) {idx k : Nat}
    (hidx : idx < b.len) (hk : k < b.width.elemBytes) :
    mem.isMapped (elemByteAddr b idx k) = true :=
  hmapped _ (elem_bytes_in_bounds b hidx hk)

/-- Theorem 3: A 32-byte aligned YMM access never straddles a 4 KiB page boundary;
    all 32 bytes lie on the exact same virtual page. -/
theorem aligned_avx2_single_page (addr k : Nat)
    (halign : addr % AVX2_BYTES = 0) (hk : k < AVX2_BYTES) :
    pageOf (addr + k) = pageOf addr := by
  unfold pageOf PAGE_SIZE AVX2_BYTES at *
  omega

/-- Theorem 4: When a buffer ends flush at a 4 KiB page boundary with an unmapped guard page,
    byte 0 of element `b.len` (immediately past the buffer) lands on the unmapped guard page. -/
theorem oob_elem_hits_guard_page (mem : Memory) (b : Buffer)
    (hguard : GuardPageAfter mem b) :
    mem.isMapped (elemByteAddr b b.len 0) = false := by
  unfold Memory.isMapped elemByteAddr
  have haddr : b.base + b.len * b.width.elemBytes + 0 = b.byteEnd := by
    unfold Buffer.byteEnd
    omega
  rw [haddr]
  exact hguard.2

/-- Theorem 5: Every byte of a non-empty buffer ending flush at a 4 KiB page boundary resides
    strictly on an earlier page than `pageOf b.byteEnd`. -/
theorem in_bounds_strictly_before_guard_page (b : Buffer) (addr : Nat)
    (hflush : b.byteEnd % PAGE_SIZE = 0) (hin : InBoundsByte b addr) :
    pageOf addr < pageOf b.byteEnd := by
  unfold pageOf PAGE_SIZE InBoundsByte at *
  omega

/-! === PART 2: AVX2 SIGN-BIT LANE MASKS (`VPMASKMOV*` & `VPGATHER*`) === -/

/-- Extract the AVX2 mask activation bit (MSB: bit 31 for `w32`, bit 63 for `w64`). -/
def laneActive (w : LaneWidth) (maskWord : Nat) : Bool :=
  (maskWord / w.signBit) % 2 == 1

/-- Canonical active mask word (MSB = 1) for width `w`. -/
def activeMaskWord (w : LaneWidth) : Nat := w.signBit

/-- Canonical inactive mask word (MSB = 0). -/
def inactiveMaskWord : Nat := 0

/-- Build a `w.numLanes`-element tail mask activating lanes `0, 1, ..., rem - 1`
    and masking off lanes `rem, ..., w.numLanes - 1`. -/
def tailMask (w : LaneWidth) (rem : Nat) : List Nat :=
  (List.range w.numLanes).map fun l =>
    if l < rem then activeMaskWord w else inactiveMaskWord

/-- Build a `w.numLanes`-element all-active mask (every lane has MSB = 1). -/
def allActiveMask (w : LaneWidth) : List Nat :=
  List.replicate w.numLanes (activeMaskWord w)

/-- Build a `w.numLanes`-element bounds-checked gather mask: lane `l` is active iff
    `indices[l] < len`. -/
def gatherMask (w : LaneWidth) (indices : List Nat) (len : Nat) : List Nat :=
  (List.range w.numLanes).map fun l =>
    if indices.getD l len < len then activeMaskWord w else inactiveMaskWord

theorem activeMaskWord_is_active (w : LaneWidth) :
    laneActive w (activeMaskWord w) = true := by
  cases w <;> decide

theorem inactiveMaskWord_is_inactive (w : LaneWidth) :
    laneActive w inactiveMaskWord = false := by
  cases w <;> decide

theorem tailMask_length (w : LaneWidth) (rem : Nat) :
    (tailMask w rem).length = w.numLanes := by
  unfold tailMask
  simp

theorem gatherMask_length (w : LaneWidth) (indices : List Nat) (len : Nat) :
    (gatherMask w indices len).length = w.numLanes := by
  unfold gatherMask
  simp

/-- Helper: `getD` on `(List.range n).map f` for `l < n`. -/
theorem getD_map_range {α : Type} (n l : Nat) (f : Nat → α) (d : α) (hl : l < n) :
    ((List.range n).map f).getD l d = f l := by
  simp [List.getD_eq_getElem?_getD, hl]

/-- Theorem 6: `tailMask w rem` activates lane `l < w.numLanes` if and only if `l < rem`. -/
theorem tailMask_laneActive (w : LaneWidth) (rem l : Nat) (hl : l < w.numLanes) :
    laneActive w ((tailMask w rem).getD l 0) = decide (l < rem) := by
  unfold tailMask
  rw [getD_map_range w.numLanes l _ 0 hl]
  by_cases hlt : l < rem
  · simp only [hlt, ↓reduceIte, decide_true, activeMaskWord_is_active]
  · simp only [hlt, ↓reduceIte, decide_false, inactiveMaskWord_is_inactive]

/-- Theorem 7: A full-width `tailMask` (`rem ≥ w.numLanes`) activates every lane. -/
theorem tailMask_full_active (w : LaneWidth) (rem l : Nat)
    (hrem : w.numLanes ≤ rem) (hl : l < w.numLanes) :
    laneActive w ((tailMask w rem).getD l 0) = true := by
  rw [tailMask_laneActive w rem l hl]
  have hlt : l < rem := Nat.lt_of_lt_of_le hl hrem
  simp [hlt]

/-- Theorem 8: A zero-remainder `tailMask` (`rem = 0`) deactivates every lane. -/
theorem tailMask_zero_inactive (w : LaneWidth) (l : Nat) (hl : l < w.numLanes) :
    laneActive w ((tailMask w 0).getD l 0) = false := by
  rw [tailMask_laneActive w 0 l hl]
  simp

/-- Theorem 9: `gatherMask w indices len` activates lane `l < w.numLanes` if and only if
    `indices.getD l len < len`. -/
theorem gatherMask_laneActive (w : LaneWidth) (indices : List Nat) (len l : Nat)
    (hl : l < w.numLanes) :
    laneActive w ((gatherMask w indices len).getD l 0) = decide (indices.getD l len < len) := by
  unfold gatherMask
  rw [getD_map_range w.numLanes l _ 0 hl]
  by_cases hlt : indices.getD l len < len
  · simp only [hlt, ↓reduceIte, decide_true, activeMaskWord_is_active]
  · simp only [hlt, ↓reduceIte, decide_false, inactiveMaskWord_is_inactive]

/-- Theorem 10: Every active lane in `gatherMask` has a strictly in-bounds gather index. -/
theorem gatherMask_active_implies_in_bounds (w : LaneWidth) (indices : List Nat) (len l : Nat)
    (hl : l < w.numLanes)
    (hact : laneActive w ((gatherMask w indices len).getD l 0) = true) :
    indices.getD l len < len := by
  rw [gatherMask_laneActive w indices len l hl] at hact
  exact of_decide_eq_true hact

/-! === PART 3: FAULT-AWARE OPERATIONAL SEMANTICS OF MASKED LOAD, STORE & GATHER === -/

/-- Execution outcome of a memory-accessing x86-64 instruction:
    either succeeds with value `α`, or traps with `#PF` at the first unmapped virtual byte address. -/
inductive MemOutcome (α : Type) where
  | ok (val : α)
  | pageFault (faultAddr : Nat)
  deriving DecidableEq, Repr

/-- Pure little-endian multi-byte scalar read of `n` bytes starting at `addr` (no fault check). -/
def readBytesLE (mem : Memory) (addr : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => readBytesLE mem addr k + (mem.readByte (addr + k) % 256) * (256 ^ k)

/-- Pure little-endian multi-byte scalar write of `n` bytes starting at `addr` (no fault check). -/
def writeBytesLE (mem : Memory) (addr val : Nat) : Nat → Memory
  | 0 => mem
  | k + 1 =>
      let mem' := writeBytesLE mem addr val k
      mem'.writeByte (addr + k) ((val / (256 ^ k)) % 256)

/-- Fault-checked check that all `n` bytes `[addr, addr + n)` are mapped.
    Returns `none` if all mapped, or `some faultAddr` on the first unmapped byte. -/
def checkMappedRange (mem : Memory) (addr : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
      match checkMappedRange mem addr k with
      | some f => some f
      | none => if mem.isMapped (addr + k) then none else some (addr + k)

/-- Fault-checked scalar element read of `elemBytes` bytes at `addr`. -/
def readElemChecked (mem : Memory) (addr elemBytes : Nat) : MemOutcome Nat :=
  match checkMappedRange mem addr elemBytes with
  | some f => .pageFault f
  | none => .ok (readBytesLE mem addr elemBytes)

/-- Fault-checked scalar element write of `elemBytes` bytes at `addr`. -/
def writeElemChecked (mem : Memory) (addr elemBytes val : Nat) : MemOutcome Memory :=
  match checkMappedRange mem addr elemBytes with
  | some f => .pageFault f
  | none => .ok (writeBytesLE mem addr val elemBytes)

/-- Theorem 11: `checkMappedRange` succeeds (`none`) iff every byte in `[addr, addr + n)` is mapped. -/
theorem checkMappedRange_eq_none_iff (mem : Memory) (addr n : Nat) :
    checkMappedRange mem addr n = none ↔ ∀ k, k < n → mem.isMapped (addr + k) = true := by
  induction n with
  | zero =>
      simp [checkMappedRange]
  | succ n ih =>
      unfold checkMappedRange
      constructor
      · intro h k hk
        cases hprev : checkMappedRange mem addr n with
        | some f =>
            rw [hprev] at h
            cases h
        | none =>
            rw [hprev] at h
            by_cases hkn : k < n
            · exact (ih.mp hprev) k hkn
            · have hkeq : k = n := by omega
              subst hkeq
              cases hm : mem.isMapped (addr + k) with
              | true => rfl
              | false =>
                  rw [hm] at h
                  cases h
      · intro hall
        have hprev : checkMappedRange mem addr n = none :=
          ih.mpr (fun k hk => hall k (Nat.lt_succ_of_lt hk))
        rw [hprev]
        have hlast : mem.isMapped (addr + n) = true := hall n (Nat.lt_succ_self n)
        simp [hlast]

/-- Theorem 12: `writeBytesLE` preserves page mappings identically. -/
theorem writeBytesLE_pageMapped (mem : Memory) (addr val n : Nat) :
    (writeBytesLE mem addr val n).pageMapped = mem.pageMapped := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp [writeBytesLE, Memory.writeByte, ih]

/-- Theorem 13: `writeBytesLE` preserves `isMapped` at every address. -/
theorem writeBytesLE_isMapped (mem : Memory) (addr val n a : Nat) :
    (writeBytesLE mem addr val n).isMapped a = mem.isMapped a := by
  unfold Memory.isMapped
  rw [writeBytesLE_pageMapped]

/-- Theorem 14: `writeBytesLE` frame property — every byte address outside `[addr, addr + n)`
    is completely unchanged. -/
theorem writeBytesLE_frame (mem : Memory) (addr val n a : Nat)
    (hout : a < addr ∨ addr + n ≤ a) :
    (writeBytesLE mem addr val n).readByte a = mem.readByte a := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [writeBytesLE, Memory.writeByte]
      have hneq : (a == addr + k) = false := by
        simp only [beq_eq_false_iff_ne]
        omega
      simp only [hneq, Bool.false_eq_true, ↓reduceIte]
      apply ih
      omega

/-- Exact list of byte addresses touched by an element access of width `elemBytes` at `addr`. -/
def elemTouchedAddrs (addr elemBytes : Nat) : List Nat :=
  (List.range elemBytes).map (fun k => addr + k)

/-- Auxiliary lane-by-lane recursive execution for `VPMASKMOVD` / `VPMASKMOVQ` load.
    Processes lanes `0 .. count - 1`. Inactive lanes do NOT access memory and yield `0`. -/
def vpmaskmovLoadAux (mem : Memory) (base : Nat) (w : LaneWidth) (mask : List Nat) :
    Nat → MemOutcome (List Nat)
  | 0 => .ok []
  | l + 1 =>
      match vpmaskmovLoadAux mem base w mask l with
      | .pageFault f => .pageFault f
      | .ok acc =>
          if laneActive w (mask.getD l 0) then
            match readElemChecked mem (base + l * w.elemBytes) w.elemBytes with
            | .pageFault f => .pageFault f
            | .ok v => .ok (acc ++ [v])
          else
            .ok (acc ++ [0])

/-- Full AVX2 `VPMASKMOVD` (8×32) / `VPMASKMOVQ` (4×64) masked vector load. -/
def vpmaskmovLoad (mem : Memory) (base : Nat) (w : LaneWidth) (mask : List Nat) :
    MemOutcome (List Nat) :=
  vpmaskmovLoadAux mem base w mask w.numLanes

/-- Exact byte addresses touched by `vpmaskmovLoad` / `vpmaskmovStore`. -/
def vpmaskmovTouchedAddrs (base : Nat) (w : LaneWidth) (mask : List Nat) : List Nat :=
  ((List.range w.numLanes).filter (fun l => laneActive w (mask.getD l 0))).flatMap
    (fun l => elemTouchedAddrs (base + l * w.elemBytes) w.elemBytes)

/-- Auxiliary lane-by-lane recursive execution for `VPMASKMOVD` / `VPMASKMOVQ` store.
    Inactive lanes do NOT touch memory at all. -/
def vpmaskmovStoreAux (mem : Memory) (base : Nat) (w : LaneWidth) (mask vals : List Nat) :
    Nat → MemOutcome Memory
  | 0 => .ok mem
  | l + 1 =>
      match vpmaskmovStoreAux mem base w mask vals l with
      | .pageFault f => .pageFault f
      | .ok mem' =>
          if laneActive w (mask.getD l 0) then
            writeElemChecked mem' (base + l * w.elemBytes) w.elemBytes (vals.getD l 0)
          else
            .ok mem'

/-- Full AVX2 `VPMASKMOVD` (8×32) / `VPMASKMOVQ` (4×64) masked vector store. -/
def vpmaskmovStore (mem : Memory) (base : Nat) (w : LaneWidth) (mask vals : List Nat) :
    MemOutcome Memory :=
  vpmaskmovStoreAux mem base w mask vals w.numLanes

/-- Auxiliary lane-by-lane recursive execution for `VPGATHERDD` (8×32) / `VPGATHERQQ` (4×64).
    Active lanes read `base + indices[l] * elemBytes`; inactive lanes suppress memory access
    and preserve `src[l]` (merge-masking). -/
def vpgatherLoadAux (mem : Memory) (base : Nat) (w : LaneWidth) (indices mask src : List Nat) :
    Nat → MemOutcome (List Nat)
  | 0 => .ok []
  | l + 1 =>
      match vpgatherLoadAux mem base w indices mask src l with
      | .pageFault f => .pageFault f
      | .ok acc =>
          if laneActive w (mask.getD l 0) then
            match readElemChecked mem (base + indices.getD l 0 * w.elemBytes) w.elemBytes with
            | .pageFault f => .pageFault f
            | .ok v => .ok (acc ++ [v])
          else
            .ok (acc ++ [src.getD l 0])

/-- Full AVX2 `VPGATHERDD` (8×32) / `VPGATHERQQ` (4×64) masked vector gather. -/
def vpgatherLoad (mem : Memory) (base : Nat) (w : LaneWidth) (indices mask src : List Nat) :
    MemOutcome (List Nat) :=
  vpgatherLoadAux mem base w indices mask src w.numLanes

/-- Exact byte addresses touched by `vpgatherLoad`. -/
def vpgatherTouchedAddrs (base : Nat) (w : LaneWidth) (indices mask : List Nat) : List Nat :=
  ((List.range w.numLanes).filter (fun l => laneActive w (mask.getD l 0))).flatMap
    (fun l => elemTouchedAddrs (base + indices.getD l 0 * w.elemBytes) w.elemBytes)

/-- Pure scalar reference for a masked load over `count` lanes. -/
def scalarMaskedLoad (mem : Memory) (base : Nat) (w : LaneWidth) (mask : List Nat)
    (count : Nat) : List Nat :=
  (List.range count).map fun l =>
    if laneActive w (mask.getD l 0) then
      readBytesLE mem (base + l * w.elemBytes) w.elemBytes
    else
      0

/-- Pure scalar reference for a masked gather over `count` lanes. -/
def scalarMaskedGather (mem : Memory) (base : Nat) (w : LaneWidth)
    (indices mask src : List Nat) (count : Nat) : List Nat :=
  (List.range count).map fun l =>
    if laneActive w (mask.getD l 0) then
      readBytesLE mem (base + indices.getD l 0 * w.elemBytes) w.elemBytes
    else
      src.getD l 0

/-- Pure scalar reference for a masked store over `count` lanes. -/
def scalarMaskedStore (mem : Memory) (base : Nat) (w : LaneWidth) (mask vals : List Nat) :
    Nat → Memory
  | 0 => mem
  | l + 1 =>
      let mem' := scalarMaskedStore mem base w mask vals l
      if laneActive w (mask.getD l 0) then
        writeBytesLE mem' (base + l * w.elemBytes) (vals.getD l 0) w.elemBytes
      else
        mem'

/-- Theorem 15: Auxiliary masked-load soundness — if every active lane `< count` has all its
    bytes mapped, `vpmaskmovLoadAux` never faults and equals `scalarMaskedLoad`. -/
theorem vpmaskmovLoadAux_sound (mem : Memory) (base : Nat) (w : LaneWidth) (mask : List Nat)
    (count : Nat)
    (hvalid : ∀ l, l < count → laneActive w (mask.getD l 0) = true →
      ∀ k, k < w.elemBytes → mem.isMapped (base + l * w.elemBytes + k) = true) :
    vpmaskmovLoadAux mem base w mask count = .ok (scalarMaskedLoad mem base w mask count) := by
  induction count with
  | zero =>
      simp [vpmaskmovLoadAux, scalarMaskedLoad]
  | succ l ih =>
      have hprev : vpmaskmovLoadAux mem base w mask l = .ok (scalarMaskedLoad mem base w mask l) :=
        ih (fun j hj => hvalid j (Nat.lt_succ_of_lt hj))
      unfold vpmaskmovLoadAux
      rw [hprev]
      unfold scalarMaskedLoad
      rw [List.range_succ, List.map_append, List.map_singleton]
      cases hact : laneActive w (mask.getD l 0) with
      | true =>
          simp only [↓reduceIte]
          have hchk : checkMappedRange mem (base + l * w.elemBytes) w.elemBytes = none :=
            (checkMappedRange_eq_none_iff mem (base + l * w.elemBytes) w.elemBytes).mpr
              (hvalid l (Nat.lt_succ_self l) hact)
          unfold readElemChecked
          rw [hchk]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]

/-- Theorem 16: `vpmaskmovLoad` at buffer position `pos` with `tailMask b.width (b.len - pos)`
    never faults (even at an unmapped 4 KiB guard page) and produces exact scalar values
    for in-bounds lanes and `0` for masked-off OOB lanes. -/
theorem vpmaskmovLoad_tail_page_safe (mem : Memory) (b : Buffer) (pos : Nat)
    (hmapped : BufferMapped mem b) :
    vpmaskmovLoad mem (elemBaseAddr b pos) b.width (tailMask b.width (b.len - pos)) =
      .ok (scalarMaskedLoad mem (elemBaseAddr b pos) b.width (tailMask b.width (b.len - pos))
            b.width.numLanes) := by
  unfold vpmaskmovLoad
  apply vpmaskmovLoadAux_sound
  intro l hl hact k hk
  rw [tailMask_laneActive b.width (b.len - pos) l hl] at hact
  have hlt : l < b.len - pos := of_decide_eq_true hact
  have hidx : pos + l < b.len := by omega
  have haddr : elemBaseAddr b pos + l * b.width.elemBytes + k = elemByteAddr b (pos + l) k := by
    unfold elemBaseAddr elemByteAddr
    rw [Nat.add_mul]
    omega
  rw [haddr]
  exact elem_bytes_mapped mem b hmapped hidx hk

/-- Theorem 17: Strict in-bounds footprint for `vpmaskmovTouchedAddrs` with `tailMask` —
    every single byte address touched by a tail-masked 4×64 or 8×32 vector op is strictly
    inside `[b.base, b.byteEnd)`. -/
theorem vpmaskmov_tail_footprint_in_bounds (b : Buffer) (pos addr : Nat)
    (hmem : addr ∈ vpmaskmovTouchedAddrs (elemBaseAddr b pos) b.width
      (tailMask b.width (b.len - pos))) :
    InBoundsByte b addr := by
  unfold vpmaskmovTouchedAddrs elemTouchedAddrs at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨l, hl_filt, haddr_mem⟩
  rw [List.mem_filter, List.mem_range] at hl_filt
  rcases hl_filt with ⟨hl, hact⟩
  rw [tailMask_laneActive b.width (b.len - pos) l hl] at hact
  have hlt : l < b.len - pos := of_decide_eq_true hact
  have hidx : pos + l < b.len := by omega
  rw [List.mem_map] at haddr_mem
  rcases haddr_mem with ⟨k, hk_range, rfl⟩
  rw [List.mem_range] at hk_range
  have haddr : elemBaseAddr b pos + l * b.width.elemBytes + k = elemByteAddr b (pos + l) k := by
    unfold elemBaseAddr elemByteAddr
    rw [Nat.add_mul]
    omega
  rw [haddr]
  exact elem_bytes_in_bounds b hidx hk_range

/-- Theorem 18: `scalarMaskedStore` preserves page mappings identically. -/
theorem scalarMaskedStore_pageMapped (mem : Memory) (base : Nat) (w : LaneWidth)
    (mask vals : List Nat) (count : Nat) :
    (scalarMaskedStore mem base w mask vals count).pageMapped = mem.pageMapped := by
  induction count with
  | zero => rfl
  | succ l ih =>
      unfold scalarMaskedStore
      cases hact : laneActive w (mask.getD l 0) with
      | true =>
          simp only [↓reduceIte]
          rw [writeBytesLE_pageMapped, ih]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih

/-- Theorem 19: Auxiliary masked-store soundness — if every active lane `< count` has all its
    bytes mapped, `vpmaskmovStoreAux` never faults and equals `scalarMaskedStore`. -/
theorem vpmaskmovStoreAux_sound (mem : Memory) (base : Nat) (w : LaneWidth)
    (mask vals : List Nat) (count : Nat)
    (hvalid : ∀ l, l < count → laneActive w (mask.getD l 0) = true →
      ∀ k, k < w.elemBytes → mem.isMapped (base + l * w.elemBytes + k) = true) :
    vpmaskmovStoreAux mem base w mask vals count =
      .ok (scalarMaskedStore mem base w mask vals count) := by
  induction count with
  | zero =>
      simp [vpmaskmovStoreAux, scalarMaskedStore]
  | succ l ih =>
      have hprev : vpmaskmovStoreAux mem base w mask vals l =
          .ok (scalarMaskedStore mem base w mask vals l) :=
        ih (fun j hj => hvalid j (Nat.lt_succ_of_lt hj))
      unfold vpmaskmovStoreAux scalarMaskedStore
      rw [hprev]
      cases hact : laneActive w (mask.getD l 0) with
      | true =>
          simp only [↓reduceIte]
          have hchk : checkMappedRange (scalarMaskedStore mem base w mask vals l)
              (base + l * w.elemBytes) w.elemBytes = none := by
            apply (checkMappedRange_eq_none_iff _ _ _).mpr
            intro k hk
            unfold Memory.isMapped
            rw [scalarMaskedStore_pageMapped]
            exact hvalid l (Nat.lt_succ_self l) hact k hk
          unfold writeElemChecked
          rw [hchk]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]

/-- Theorem 20: Frame preservation for `scalarMaskedStore` — any byte address `a` outside every
    active lane's byte range is never modified. -/
theorem scalarMaskedStore_frame (mem : Memory) (base : Nat) (w : LaneWidth)
    (mask vals : List Nat) (count a : Nat)
    (hout : ∀ l, l < count → laneActive w (mask.getD l 0) = true →
      a < base + l * w.elemBytes ∨ base + l * w.elemBytes + w.elemBytes ≤ a) :
    (scalarMaskedStore mem base w mask vals count).readByte a = mem.readByte a := by
  induction count with
  | zero => rfl
  | succ l ih =>
      unfold scalarMaskedStore
      cases hact : laneActive w (mask.getD l 0) with
      | true =>
          simp only [↓reduceIte]
          rw [writeBytesLE_frame _ _ _ _ _ (hout l (Nat.lt_succ_self l) hact)]
          exact ih (fun j hj => hout j (Nat.lt_succ_of_lt hj))
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (fun j hj => hout j (Nat.lt_succ_of_lt hj))

/-- Theorem 21: `vpmaskmovStore` at buffer position `pos` with `tailMask b.width (b.len - pos)`
    never faults (even at an unmapped 4 KiB guard page) AND leaves every byte outside
    `[b.base, b.byteEnd)` completely untouched. -/
theorem vpmaskmovStore_tail_page_safe_and_frame (mem : Memory) (b : Buffer) (pos : Nat)
    (vals : List Nat) (hmapped : BufferMapped mem b) :
    ∃ mem',
      vpmaskmovStore mem (elemBaseAddr b pos) b.width (tailMask b.width (b.len - pos)) vals =
        .ok mem' ∧
      mem'.pageMapped = mem.pageMapped ∧
      (∀ a, ¬ InBoundsByte b a → mem'.readByte a = mem.readByte a) := by
  refine ⟨scalarMaskedStore mem (elemBaseAddr b pos) b.width
            (tailMask b.width (b.len - pos)) vals b.width.numLanes, ?_, ?_, ?_⟩
  · unfold vpmaskmovStore
    apply vpmaskmovStoreAux_sound
    intro l hl hact k hk
    rw [tailMask_laneActive b.width (b.len - pos) l hl] at hact
    have hlt : l < b.len - pos := of_decide_eq_true hact
    have hidx : pos + l < b.len := by omega
    have haddr : elemBaseAddr b pos + l * b.width.elemBytes + k = elemByteAddr b (pos + l) k := by
      unfold elemBaseAddr elemByteAddr
      rw [Nat.add_mul]
      omega
    rw [haddr]
    exact elem_bytes_mapped mem b hmapped hidx hk
  · exact scalarMaskedStore_pageMapped _ _ _ _ _ _
  · intro a hnot
    apply scalarMaskedStore_frame
    intro l hl hact
    rw [tailMask_laneActive b.width (b.len - pos) l hl] at hact
    have hlt : l < b.len - pos := of_decide_eq_true hact
    have hidx : pos + l < b.len := by omega
    have hstep : (pos + l + 1) * b.width.elemBytes ≤ b.len * b.width.elemBytes :=
      Nat.mul_le_mul_right b.width.elemBytes hidx
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hstep
    unfold InBoundsByte Buffer.byteEnd at hnot
    unfold elemBaseAddr
    omega

/-- Theorem 22: Auxiliary masked-gather soundness — if every active lane `< count` has all its
    gathered bytes mapped, `vpgatherLoadAux` never faults and equals `scalarMaskedGather`. -/
theorem vpgatherLoadAux_sound (mem : Memory) (base : Nat) (w : LaneWidth)
    (indices mask src : List Nat) (count : Nat)
    (hvalid : ∀ l, l < count → laneActive w (mask.getD l 0) = true →
      ∀ k, k < w.elemBytes → mem.isMapped (base + indices.getD l 0 * w.elemBytes + k) = true) :
    vpgatherLoadAux mem base w indices mask src count =
      .ok (scalarMaskedGather mem base w indices mask src count) := by
  induction count with
  | zero =>
      simp [vpgatherLoadAux, scalarMaskedGather]
  | succ l ih =>
      have hprev : vpgatherLoadAux mem base w indices mask src l =
          .ok (scalarMaskedGather mem base w indices mask src l) :=
        ih (fun j hj => hvalid j (Nat.lt_succ_of_lt hj))
      unfold vpgatherLoadAux
      rw [hprev]
      unfold scalarMaskedGather
      rw [List.range_succ, List.map_append, List.map_singleton]
      cases hact : laneActive w (mask.getD l 0) with
      | true =>
          simp only [↓reduceIte]
          have hchk : checkMappedRange mem (base + indices.getD l 0 * w.elemBytes) w.elemBytes = none :=
            (checkMappedRange_eq_none_iff mem (base + indices.getD l 0 * w.elemBytes) w.elemBytes).mpr
              (hvalid l (Nat.lt_succ_self l) hact)
          unfold readElemChecked
          rw [hchk]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]

/-- Helper: when `indices.length = n` and `l < n`, `getD` is independent of default value. -/
theorem getD_eq_getD_of_lt {α : Type} (xs : List α) (l : Nat) (d1 d2 : α)
    (hl : l < xs.length) :
    xs.getD l d1 = xs.getD l d2 := by
  simp [List.getD_eq_getElem?_getD, hl]

/-- Theorem 23: `vpgatherLoad` (`VPGATHERDD` / `VPGATHERQQ`) with `gatherMask b.width indices b.len`
    never faults — even when masked-off lanes carry arbitrary OOB indices pointing into unmapped
    guard pages — and preserves `src` in every masked-off lane. -/
theorem vpgatherLoad_page_safe (mem : Memory) (b : Buffer) (indices src : List Nat)
    (hlen : indices.length = b.width.numLanes) (hmapped : BufferMapped mem b) :
    vpgatherLoad mem b.base b.width indices (gatherMask b.width indices b.len) src =
      .ok (scalarMaskedGather mem b.base b.width indices (gatherMask b.width indices b.len) src
            b.width.numLanes) := by
  unfold vpgatherLoad
  apply vpgatherLoadAux_sound
  intro l hl hact k hk
  have hidx_len : indices.getD l b.len < b.len :=
    gatherMask_active_implies_in_bounds b.width indices b.len l hl hact
  have hl_ind : l < indices.length := by omega
  rw [getD_eq_getD_of_lt indices l 0 b.len hl_ind]
  exact elem_bytes_mapped mem b hmapped hidx_len hk

/-- Theorem 24: Strict in-bounds footprint for `vpgatherTouchedAddrs` with `gatherMask`. -/
theorem vpgather_footprint_in_bounds (b : Buffer) (indices : List Nat) (addr : Nat)
    (hlen : indices.length = b.width.numLanes)
    (hmem : addr ∈ vpgatherTouchedAddrs b.base b.width indices
      (gatherMask b.width indices b.len)) :
    InBoundsByte b addr := by
  unfold vpgatherTouchedAddrs elemTouchedAddrs at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨l, hl_filt, haddr_mem⟩
  rw [List.mem_filter, List.mem_range] at hl_filt
  rcases hl_filt with ⟨hl, hact⟩
  have hidx_len : indices.getD l b.len < b.len :=
    gatherMask_active_implies_in_bounds b.width indices b.len l hl hact
  have hl_ind : l < indices.length := by omega
  rw [List.mem_map] at haddr_mem
  rcases haddr_mem with ⟨k, hk_range, rfl⟩
  rw [List.mem_range] at hk_range
  rw [getD_eq_getD_of_lt indices l 0 b.len hl_ind]
  exact elem_bytes_in_bounds b hidx_len hk_range

/-! === PART 4: ALIGNMENT PROLOGUE, FULL-VECTOR MAIN BODY & MASKED EPILOGUE LOOP PEELING === -/

/-- Number of elements needed to advance `base` to the next 32-byte YMM alignment boundary
    (assuming `base` is naturally aligned to `w.elemBytes`). -/
def alignMisalignElems (base : Nat) (w : LaneWidth) : Nat :=
  ((AVX2_BYTES - base % AVX2_BYTES) % AVX2_BYTES) / w.elemBytes

/-- Three-phase loop peeling decomposition for a buffer `b`:
    - `prologue`: `[0, prologueCount)` (masked or scalar peel to 32-byte boundary)
    - `main`: `vecIters` full-width 32-byte aligned YMM iterations covering
      `[prologueCount, prologueCount + vecIters * numLanes)`
    - `epilogue`: `[epilogueStart, b.len)` (`epilogueCount < numLanes`, guarded by `tailMask`). -/
structure PeelPlan where
  prologueCount : Nat
  vecIters      : Nat
  epilogueCount : Nat
  deriving DecidableEq, Repr

/-- Compute the three-phase AVX2 loop peeling plan for buffer `b`. -/
def computePeelPlan (b : Buffer) : PeelPlan :=
  let misalign := alignMisalignElems b.base b.width
  let prologue := min b.len misalign
  let rem := b.len - prologue
  { prologueCount := prologue
    vecIters      := rem / b.width.numLanes
    epilogueCount := rem % b.width.numLanes }

/-- Element count covered by the main full-vector loop body. -/
def PeelPlan.mainElems (p : PeelPlan) (w : LaneWidth) : Nat :=
  p.vecIters * w.numLanes

/-- Starting element index of the masked epilogue. -/
def PeelPlan.epilogueStart (p : PeelPlan) (w : LaneWidth) : Nat :=
  p.prologueCount + p.mainElems w

/-- Theorem 25: `alignMisalignElems` is strictly less than `w.numLanes`. -/
theorem alignMisalignElems_lt_numLanes (base : Nat) (w : LaneWidth) :
    alignMisalignElems base w < w.numLanes := by
  unfold alignMisalignElems AVX2_BYTES
  cases w <;> simp [LaneWidth.elemBytes, LaneWidth.numLanes] <;> omega

/-- Theorem 26: Exact partition — `prologueCount + mainElems + epilogueCount = b.len`. -/
theorem peelPlan_partition_exact (b : Buffer) :
    let p := computePeelPlan b
    p.prologueCount + p.mainElems b.width + p.epilogueCount = b.len := by
  simp only [computePeelPlan, PeelPlan.mainElems]
  have hdiv : (b.len - min b.len (alignMisalignElems b.base b.width)) / b.width.numLanes *
      b.width.numLanes +
      (b.len - min b.len (alignMisalignElems b.base b.width)) % b.width.numLanes =
      b.len - min b.len (alignMisalignElems b.base b.width) := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hle : min b.len (alignMisalignElems b.base b.width) ≤ b.len := Nat.min_le_left _ _
  omega

/-- Theorem 27: The epilogue count is strictly less than `b.width.numLanes`. -/
theorem peelPlan_epilogue_lt_lanes (b : Buffer) :
    (computePeelPlan b).epilogueCount < b.width.numLanes := by
  simp only [computePeelPlan]
  exact Nat.mod_lt _ (numLanes_pos b.width)

/-- Theorem 28: Prologue count is strictly less than `b.width.numLanes` (fits in a single
    masked AVX2 vector!). -/
theorem peelPlan_prologue_lt_lanes (b : Buffer) :
    (computePeelPlan b).prologueCount < b.width.numLanes := by
  simp only [computePeelPlan]
  exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (alignMisalignElems_lt_numLanes b.base b.width)

/-- Theorem 29: Whenever the main loop executes (`vecIters > 0` or `prologueCount < b.len`)
    and `b.base` is naturally aligned to `b.width.elemBytes`, the main-body base address
    `elemBaseAddr b p.prologueCount` is strictly 32-byte YMM aligned! -/
theorem peelPlan_main_base_aligned32 (b : Buffer)
    (hnat : b.base % b.width.elemBytes = 0)
    (hhas_main : (computePeelPlan b).prologueCount < b.len) :
    elemBaseAddr b (computePeelPlan b).prologueCount % AVX2_BYTES = 0 := by
  rcases b with ⟨base, len, width⟩
  simp only [computePeelPlan, elemBaseAddr, alignMisalignElems, AVX2_BYTES] at *
  have hmin : min len ((32 - base % 32) % 32 / width.elemBytes) =
      (32 - base % 32) % 32 / width.elemBytes := by
    omega
  rw [hmin]
  cases width <;> simp only [LaneWidth.elemBytes] at hnat ⊢ <;> omega

/-- Theorem 30: Every main-body vector iteration `j < p.vecIters` starts at a 32-byte aligned
    address AND lies entirely within a single 4 KiB hardware page! -/
theorem peelPlan_main_iter_single_page (b : Buffer) (j k : Nat)
    (hnat : b.base % b.width.elemBytes = 0)
    (hj : j < (computePeelPlan b).vecIters) (hk : k < AVX2_BYTES) :
    let p := computePeelPlan b
    let iterAddr := elemBaseAddr b (p.prologueCount + j * b.width.numLanes)
    iterAddr % AVX2_BYTES = 0 ∧ pageOf (iterAddr + k) = pageOf iterAddr := by
  have hpart := peelPlan_partition_exact b
  have hpro_lt : (computePeelPlan b).prologueCount < b.len := by
    have hpos : 0 < b.width.numLanes := numLanes_pos b.width
    have h1_le : 1 ≤ (computePeelPlan b).vecIters := by omega
    have h1 : 1 * b.width.numLanes ≤ (computePeelPlan b).vecIters * b.width.numLanes :=
      Nat.mul_le_mul_right b.width.numLanes h1_le
    simp only [PeelPlan.mainElems] at hpart
    omega
  have hmain_align := peelPlan_main_base_aligned32 b hnat hpro_lt
  have hiter_eq : elemBaseAddr b ((computePeelPlan b).prologueCount + j * b.width.numLanes) =
      elemBaseAddr b (computePeelPlan b).prologueCount + j * AVX2_BYTES := by
    unfold elemBaseAddr
    rw [Nat.add_mul, Nat.mul_assoc, lane_width_product]
    omega
  have hiter_align : elemBaseAddr b ((computePeelPlan b).prologueCount + j * b.width.numLanes) %
      AVX2_BYTES = 0 := by
    rw [hiter_eq, Nat.add_mul_mod_self_right, hmain_align]
  exact ⟨hiter_align, aligned_avx2_single_page _ k hiter_align hk⟩

/-- Theorem 31: Every lane `l < numLanes` of every main-body iteration `j < p.vecIters` is
    strictly in-bounds (`< b.len`). -/
theorem peelPlan_main_lane_in_bounds (b : Buffer) (j l : Nat)
    (hj : j < (computePeelPlan b).vecIters) (hl : l < b.width.numLanes) :
    (computePeelPlan b).prologueCount + j * b.width.numLanes + l < b.len := by
  have hpart := peelPlan_partition_exact b
  simp only [PeelPlan.mainElems] at hpart
  have hstep : (j + 1) * b.width.numLanes ≤ (computePeelPlan b).vecIters * b.width.numLanes :=
    Nat.mul_le_mul_right b.width.numLanes hj
  rw [Nat.add_mul, Nat.one_mul] at hstep
  omega

/-- Pure scalar reference: read all `b.len` elements of buffer `b`. -/
def scalarReadBuffer (mem : Memory) (b : Buffer) : List Nat :=
  (List.range b.len).map (fun i => readBytesLE mem (elemBaseAddr b i) b.width.elemBytes)

/-- Execute `count` full-width (unmasked `allActiveMask`) AVX2 vector loads starting at element
    index `startIdx`. -/
def mainLoopVecLoad (mem : Memory) (b : Buffer) (startIdx : Nat) :
    Nat → MemOutcome (List Nat)
  | 0 => .ok []
  | iters + 1 =>
      match mainLoopVecLoad mem b startIdx iters with
      | .pageFault f => .pageFault f
      | .ok acc =>
          let pos := startIdx + iters * b.width.numLanes
          match vpmaskmovLoad mem (elemBaseAddr b pos) b.width (allActiveMask b.width) with
          | .pageFault f => .pageFault f
          | .ok vec => .ok (acc ++ vec)

/-- Full three-phase peeled AVX2 vector load of buffer `b`:
    1. Masked prologue load (`tailMask b.width p.prologueCount`, taking `p.prologueCount` lanes)
    2. Full-width 32-byte aligned main vector loop (`p.vecIters` iterations)
    3. Masked epilogue load (`tailMask b.width p.epilogueCount`, taking `p.epilogueCount` lanes). -/
def peeledVecLoad (mem : Memory) (b : Buffer) : MemOutcome (List Nat) :=
  let p := computePeelPlan b
  match vpmaskmovLoad mem (elemBaseAddr b 0) b.width (tailMask b.width p.prologueCount) with
  | .pageFault f => .pageFault f
  | .ok proVec =>
      match mainLoopVecLoad mem b p.prologueCount p.vecIters with
      | .pageFault f => .pageFault f
      | .ok mainVec =>
          let epiStart := p.epilogueStart b.width
          match vpmaskmovLoad mem (elemBaseAddr b epiStart) b.width
              (tailMask b.width p.epilogueCount) with
          | .pageFault f => .pageFault f
          | .ok epiVec =>
              .ok (proVec.take p.prologueCount ++ mainVec ++ epiVec.take p.epilogueCount)

/-- Helper: `take k` of `scalarMaskedLoad` with `tailMask w k` (for `k ≤ w.numLanes`) equals
    reading elements `[pos, pos + k)` directly. -/
theorem take_scalarMaskedLoad_tailMask (mem : Memory) (b : Buffer) (pos k : Nat)
    (hk : k ≤ b.width.numLanes) :
    (scalarMaskedLoad mem (elemBaseAddr b pos) b.width (tailMask b.width k) b.width.numLanes).take k =
      (List.range k).map (fun l => readBytesLE mem (elemBaseAddr b (pos + l)) b.width.elemBytes) := by
  unfold scalarMaskedLoad
  apply List.ext_getElem
  · simp [hk]
  · intro i hi1 hi2
    simp only [List.length_take, List.length_map, List.length_range] at hi1 hi2
    have hik : i < k := by omega
    have hin : i < b.width.numLanes := Nat.lt_of_lt_of_le hik hk
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    have hact : laneActive b.width ((tailMask b.width k).getD i 0) = true := by
      rw [tailMask_laneActive b.width k i hin]
      simp [hik]
    simp only [hact, ↓reduceIte]
    have haddr : elemBaseAddr b pos + i * b.width.elemBytes = elemBaseAddr b (pos + i) := by
      unfold elemBaseAddr
      rw [Nat.add_mul]
      omega
    rw [haddr]

/-- Helper: every lane of `allActiveMask w` is active. -/
theorem allActiveMask_laneActive (w : LaneWidth) (l : Nat) (hl : l < w.numLanes) :
    laneActive w ((allActiveMask w).getD l 0) = true := by
  unfold allActiveMask
  have hget : (List.replicate w.numLanes (activeMaskWord w)).getD l 0 = activeMaskWord w := by
    simp [List.getD_eq_getElem?_getD, hl]
  rw [hget]
  exact activeMaskWord_is_active w

/-- Helper: `scalarMaskedLoad` with `allActiveMask` equals reading `numLanes` consecutive elements. -/
theorem scalarMaskedLoad_allActive (mem : Memory) (b : Buffer) (pos : Nat) :
    scalarMaskedLoad mem (elemBaseAddr b pos) b.width (allActiveMask b.width) b.width.numLanes =
      (List.range b.width.numLanes).map
        (fun l => readBytesLE mem (elemBaseAddr b (pos + l)) b.width.elemBytes) := by
  unfold scalarMaskedLoad
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [allActiveMask_laneActive b.width i hi1]
    simp only [↓reduceIte]
    have haddr : elemBaseAddr b pos + i * b.width.elemBytes = elemBaseAddr b (pos + i) := by
      unfold elemBaseAddr
      rw [Nat.add_mul]
      omega
    rw [haddr]

/-- Helper: splitting `List.range (a + b)` mapped by `f`. -/
theorem map_range_add {α : Type} (a b : Nat) (f : Nat → α) :
    (List.range (a + b)).map f =
      (List.range a).map f ++ (List.range b).map (fun j => f (a + j)) := by
  induction b with
  | zero =>
      simp
  | succ b ih =>
      rw [← Nat.add_assoc, List.range_succ, List.map_append, List.map_singleton, ih,
          List.range_succ, List.map_append, List.map_singleton, List.append_assoc]

/-- Theorem 32: Main vector loop soundness — `mainLoopVecLoad` never faults and equals
    reading `[startIdx, startIdx + iters * numLanes)` scalar-by-scalar. -/
theorem mainLoopVecLoad_sound (mem : Memory) (b : Buffer) (startIdx iters : Nat)
    (hbound : startIdx + iters * b.width.numLanes ≤ b.len)
    (hmapped : BufferMapped mem b) :
    mainLoopVecLoad mem b startIdx iters =
      .ok ((List.range (iters * b.width.numLanes)).map
            (fun i => readBytesLE mem (elemBaseAddr b (startIdx + i)) b.width.elemBytes)) := by
  induction iters with
  | zero =>
      simp [mainLoopVecLoad]
  | succ k ih =>
      have hbound_prev : startIdx + k * b.width.numLanes ≤ b.len := by
        rw [Nat.add_mul, Nat.one_mul] at hbound
        omega
      unfold mainLoopVecLoad
      rw [ih hbound_prev]
      have hvec : vpmaskmovLoad mem (elemBaseAddr b (startIdx + k * b.width.numLanes)) b.width
          (allActiveMask b.width) =
          .ok (scalarMaskedLoad mem (elemBaseAddr b (startIdx + k * b.width.numLanes))
                b.width (allActiveMask b.width) b.width.numLanes) := by
        unfold vpmaskmovLoad
        apply vpmaskmovLoadAux_sound
        intro l hl _ j hj
        have hidx : startIdx + k * b.width.numLanes + l < b.len := by
          rw [Nat.add_mul, Nat.one_mul] at hbound
          omega
        have haddr : elemBaseAddr b (startIdx + k * b.width.numLanes) + l * b.width.elemBytes + j =
            elemByteAddr b (startIdx + k * b.width.numLanes + l) j := by
          unfold elemBaseAddr elemByteAddr
          rw [Nat.add_mul (startIdx + k * b.width.numLanes) l b.width.elemBytes]
          omega
        rw [haddr]
        exact elem_bytes_mapped mem b hmapped hidx hj
      dsimp only
      rw [hvec, scalarMaskedLoad_allActive]
      dsimp only
      congr 1
      rw [Nat.add_mul, Nat.one_mul, map_range_add]
      congr 1
      apply List.map_congr_left
      intro l _
      have hidx_eq : startIdx + (k * b.width.numLanes + l) =
          startIdx + k * b.width.numLanes + l := by omega
      rw [hidx_eq]

/-- Theorem 33: End-to-End Peeled AVX2 Vector Load Soundness —
    For ANY mapped buffer `b` (4×64 or 8×32, arbitrary alignment, arbitrary length, even ending
    flush against an unmapped 4 KiB guard page), `peeledVecLoad mem b` NEVER faults and returns
    the exact same element list as `scalarReadBuffer mem b`! -/
theorem peeledVecLoad_sound (mem : Memory) (b : Buffer) (hmapped : BufferMapped mem b) :
    peeledVecLoad mem b = .ok (scalarReadBuffer mem b) := by
  unfold peeledVecLoad
  dsimp only
  have hpart : (computePeelPlan b).prologueCount +
      (computePeelPlan b).vecIters * b.width.numLanes +
      (computePeelPlan b).epilogueCount = b.len :=
    peelPlan_partition_exact b
  have hpro_lt : (computePeelPlan b).prologueCount < b.width.numLanes :=
    peelPlan_prologue_lt_lanes b
  have hepi_lt : (computePeelPlan b).epilogueCount < b.width.numLanes :=
    peelPlan_epilogue_lt_lanes b
  have hpro_le_len : (computePeelPlan b).prologueCount ≤ b.len := by omega
  -- Phase 1: Prologue masked load
  have hpro_ok : vpmaskmovLoad mem (elemBaseAddr b 0) b.width
      (tailMask b.width (computePeelPlan b).prologueCount) =
      .ok (scalarMaskedLoad mem (elemBaseAddr b 0) b.width
            (tailMask b.width (computePeelPlan b).prologueCount) b.width.numLanes) := by
    unfold vpmaskmovLoad
    apply vpmaskmovLoadAux_sound
    intro l hl hact k hk
    rw [tailMask_laneActive b.width (computePeelPlan b).prologueCount l hl] at hact
    have hlt : l < (computePeelPlan b).prologueCount := of_decide_eq_true hact
    have hidx : l < b.len := Nat.lt_of_lt_of_le hlt hpro_le_len
    have haddr : elemBaseAddr b 0 + l * b.width.elemBytes + k = elemByteAddr b l k := by
      unfold elemBaseAddr elemByteAddr
      omega
    rw [haddr]
    exact elem_bytes_mapped mem b hmapped hidx hk
  rw [hpro_ok]
  -- Phase 2: Main full-vector loop
  have hmain_bound : (computePeelPlan b).prologueCount +
      (computePeelPlan b).vecIters * b.width.numLanes ≤ b.len := by omega
  rw [mainLoopVecLoad_sound mem b (computePeelPlan b).prologueCount
        (computePeelPlan b).vecIters hmain_bound hmapped]
  -- Phase 3: Epilogue masked load
  have hepi_rem : b.len - (computePeelPlan b).epilogueStart b.width =
      (computePeelPlan b).epilogueCount := by
    unfold PeelPlan.epilogueStart PeelPlan.mainElems
    omega
  have hepi_ok : vpmaskmovLoad mem (elemBaseAddr b ((computePeelPlan b).epilogueStart b.width))
      b.width (tailMask b.width (computePeelPlan b).epilogueCount) =
      .ok (scalarMaskedLoad mem (elemBaseAddr b ((computePeelPlan b).epilogueStart b.width))
            b.width (tailMask b.width (computePeelPlan b).epilogueCount) b.width.numLanes) := by
    rw [← hepi_rem]
    exact vpmaskmovLoad_tail_page_safe mem b ((computePeelPlan b).epilogueStart b.width) hmapped
  rw [hepi_ok]
  dsimp only
  congr 1
  -- Reassemble the 3 slices into `scalarReadBuffer mem b`
  rw [take_scalarMaskedLoad_tailMask mem b 0 (computePeelPlan b).prologueCount
        (Nat.le_of_lt hpro_lt)]
  rw [take_scalarMaskedLoad_tailMask mem b ((computePeelPlan b).epilogueStart b.width)
        (computePeelPlan b).epilogueCount (Nat.le_of_lt hepi_lt)]
  unfold scalarReadBuffer
  rw [← hpart, map_range_add, map_range_add]
  congr 1
  congr 1
  apply List.map_congr_left
  intro l _
  simp

/-! === PART 5: CONCRETE NEGATIVE-CONTROL REFUTATION THEOREMS (`¬ ...`) === -/

/-- Test memory with page 0 (`[0, 4096)`) mapped and page 1 (`[4096, 8192)`) UNMAPPED (guard page).
    Each byte at address `a` stores `(a % 251) + 1`. -/
def guardPageMem : Memory :=
  { readByte   := fun a => (a % 251) + 1
    pageMapped := fun p => p == 0 }

/-- 4×64-bit buffer of 3 elements ending flush at byte 4096 (`[4072, 4096)`). -/
def buf4x64PageEdge : Buffer :=
  { base := 4072, len := 3, width := .w64 }

/-- 8×32-bit buffer of 5 elements ending flush at byte 4096 (`[4076, 4096)`). -/
def buf8x32PageEdge : Buffer :=
  { base := 4076, len := 5, width := .w32 }

/-- Negative Control 1 (Unmasked 4×64 Tail Load Refutation):
    Issuing an unmasked 4×64 vector load (`allActiveMask .w64`) on a 3-element buffer ending
    flush at the 4 KiB page boundary faults on unmapped page 1 — no `.ok` result exists. -/
theorem neg_ctrl_unmasked_4x64_tail_load_faults :
    ¬ (∃ v, vpmaskmovLoad guardPageMem buf4x64PageEdge.base .w64 (allActiveMask .w64) = .ok v) := by
  intro ⟨v, hv⟩
  have hfault :
      vpmaskmovLoad guardPageMem buf4x64PageEdge.base .w64 (allActiveMask .w64) =
        .pageFault 4096 := by
    decide
  rw [hfault] at hv
  cases hv

/-- Negative Control 2 (Unmasked 8×32 Tail Store Refutation):
    Issuing an unmasked 8×32 vector store (`allActiveMask .w32`) on a 5-element buffer ending
    flush at the 4 KiB page boundary faults at address 4096 — no `.ok` memory exists. -/
theorem neg_ctrl_unmasked_8x32_tail_store_faults :
    ¬ (∃ m', vpmaskmovStore guardPageMem buf8x32PageEdge.base .w32 (allActiveMask .w32)
        [1, 2, 3, 4, 5, 6, 7, 8] = .ok m') := by
  intro ⟨m', hm'⟩
  have hfault :
      vpmaskmovStore guardPageMem buf8x32PageEdge.base .w32 (allActiveMask .w32)
        [1, 2, 3, 4, 5, 6, 7, 8] = .pageFault 4096 := by
    rfl
  rw [hfault] at hm'
  cases hm'

/-- Negative Control 3 (Off-by-One Tail Mask Refutation):
    An off-by-one mask (`rem + 1`, e.g. using `≤` instead of `<`) on `buf4x64PageEdge` (`len = 3`)
    activates lane 3 at byte 4096 and triggers `#PF` on the guard page. -/
theorem neg_ctrl_off_by_one_tail_mask_faults :
    ¬ (∃ v, vpmaskmovLoad guardPageMem buf4x64PageEdge.base .w64
        (tailMask .w64 (buf4x64PageEdge.len + 1)) = .ok v) := by
  intro ⟨v, hv⟩
  have hfault :
      vpmaskmovLoad guardPageMem buf4x64PageEdge.base .w64
        (tailMask .w64 (buf4x64PageEdge.len + 1)) = .pageFault 4096 := by
    decide
  rw [hfault] at hv
  cases hv

/-- Negative Control 4 (Width-Mismatched Sign-Bit Mask Refutation):
    Using a 32-bit sign bit (`2^31`) in a 64-bit (`w64`) mask fails to activate the 64-bit lane
    because `VPMASKMOVQ` / `VPGATHERQQ` checks bit 63, not bit 31. -/
theorem neg_ctrl_w32_signbit_inactive_for_w64 :
    ¬ (laneActive .w64 (activeMaskWord .w32) = true) := by
  decide

/-- Negative Control 5 (Unmasked OOB Gather Index Refutation):
    A `VPGATHERDD` (8×32) with an unmasked out-of-bounds index `5` on a 5-element buffer ending
    flush at byte 4096 triggers `#PF` at byte 4096. -/
theorem neg_ctrl_unmasked_oob_gather_faults :
    ¬ (∃ v, vpgatherLoad guardPageMem buf8x32PageEdge.base .w32
        [0, 1, 5, 2, 3, 4, 0, 1] (allActiveMask .w32) [9, 9, 9, 9, 9, 9, 9, 9] = .ok v) := by
  intro ⟨v, hv⟩
  have hfault :
      vpgatherLoad guardPageMem buf8x32PageEdge.base .w32
        [0, 1, 5, 2, 3, 4, 0, 1] (allActiveMask .w32) [9, 9, 9, 9, 9, 9, 9, 9] =
        .pageFault 4096 := by
    decide
  rw [hfault] at hv
  cases hv

/-- Negative Control 6 (Unaligned 32-Byte Vector Straddles Page Boundary Refutation):
    Without alignment peeling, a 16-byte aligned (not 32-byte aligned) YMM access at byte 4080
    straddles the 4096-byte page boundary, refuting single-page containment. -/
theorem neg_ctrl_unaligned_avx2_straddles_page :
    ¬ (∀ k, k < AVX2_BYTES → pageOf (4080 + k) = pageOf 4080) := by
  intro h
  have h16 : pageOf (4080 + 16) = pageOf 4080 := h 16 (by decide)
  have hne : pageOf (4080 + 16) ≠ pageOf 4080 := by decide
  exact hne h16

/-! === PART 6: EXECUTABLE `rfl` / `decide` WITNESSES === -/

/-- Witness 1: Masked 4×64 tail load on `buf4x64PageEdge` (`[4072, 4096)`, page 1 unmapped)
    succeeds without faulting and zeroes lane 3. -/
theorem witness_4x64_tail_load_at_page_boundary :
    vpmaskmovLoad guardPageMem buf4x64PageEdge.base .w64 (tailMask .w64 3) =
      .ok [readBytesLE guardPageMem 4072 8,
           readBytesLE guardPageMem 4080 8,
           readBytesLE guardPageMem 4088 8,
           0] := by
  rfl

/-- Witness 2: Masked 8×32 tail load on `buf8x32PageEdge` (`[4076, 4096)`, page 1 unmapped)
    succeeds without faulting and zeroes lanes 5, 6, 7. -/
theorem witness_8x32_tail_load_at_page_boundary :
    vpmaskmovLoad guardPageMem buf8x32PageEdge.base .w32 (tailMask .w32 5) =
      .ok [readBytesLE guardPageMem 4076 4,
           readBytesLE guardPageMem 4080 4,
           readBytesLE guardPageMem 4084 4,
           readBytesLE guardPageMem 4088 4,
           readBytesLE guardPageMem 4092 4,
           0, 0, 0] := by
  rfl

/-- Witness 3: Masked 4×64 tail store at page boundary succeeds without faulting and leaves
    byte 4096 (unmapped guard page) untouched. -/
theorem witness_4x64_tail_store_preserves_guard_byte :
    (match vpmaskmovStore guardPageMem buf4x64PageEdge.base .w64 (tailMask .w64 3)
        [0x11, 0x22, 0x33, 0xFF] with
      | .ok m' => (m'.readByte 4072, m'.readByte 4080, m'.readByte 4088, m'.readByte 4096)
      | .pageFault _ => (0, 0, 0, 0)) =
      (0x11, 0x22, 0x33, guardPageMem.readByte 4096) := by
  rfl

/-- Witness 4: Bounds-checked `VPGATHERDD` (8×32) with OOB indices (`5`, `99`, `1024`) in lanes
    2, 5, 7 guarded by `gatherMask` succeeds without faulting and preserves `src` in masked-off
    lanes. -/
theorem witness_8x32_gather_oob_masked_safe :
    vpgatherLoad guardPageMem buf8x32PageEdge.base .w32
      [0, 1, 5, 2, 3, 99, 4, 1024]
      (gatherMask .w32 [0, 1, 5, 2, 3, 99, 4, 1024] 5)
      [100, 101, 102, 103, 104, 105, 106, 107] =
      .ok [readBytesLE guardPageMem 4076 4,
           readBytesLE guardPageMem 4080 4,
           102,
           readBytesLE guardPageMem 4084 4,
           readBytesLE guardPageMem 4088 4,
           105,
           readBytesLE guardPageMem 4092 4,
           107] := by
  rfl

/-- Witness 5: Concrete loop peeling plan for an unaligned 4×64 buffer (`base = 4040`, `len = 7`,
    ending flush at byte `4096`): prologue = 3 elements (reaches `4064 % 32 = 0`), main = 1
    aligned vector (4 elements, `[4064, 4096)`), epilogue = 0 elements. -/
theorem witness_peel_plan_4x64_page_edge :
    computePeelPlan { base := 4040, len := 7, width := .w64 } =
      { prologueCount := 3, vecIters := 1, epilogueCount := 0 } := by
  decide

/-- Witness 6: Concrete end-to-end `peeledVecLoad` on an unaligned 8×32 buffer
    (`[4020, 4096)`, `len = 19`, prologue = 3, main = 2 × 8 = 16, epilogue = 0) ending flush
    at the unmapped guard page equals `scalarReadBuffer`. -/
theorem witness_peeled_load_8x32_page_edge :
    peeledVecLoad guardPageMem { base := 4020, len := 19, width := .w32 } =
      .ok (scalarReadBuffer guardPageMem { base := 4020, len := 19, width := .w32 }) := by
  rfl

/-! === PART 7: MASTER SOUNDNESS THEOREM & ZERO-TRUST AXIOM AUDIT === -/

/-- Master Soundness Theorem for Wave 89 (`w89_lean_07_x64_avx2_gather`):
    Combines:
      (1) 4×64 and 8×32 `VPMASKMOV*` tail-masked load no-fault page-boundary safety, exact scalar
          equivalence, and strict in-bounds byte footprint;
      (2) 4×64 and 8×32 `VPMASKMOV*` tail-masked store no-fault page-boundary safety and strict
          out-of-bounds frame preservation;
      (3) 4×64 and 8×32 `VPGATHER*` bounds-masked gather no-fault safety (suppressing `#PF` on
          arbitrary OOB indices in masked-off lanes) and strict in-bounds byte footprint;
      (4) Three-phase alignment loop peeling: exact index partitioning, 32-byte alignment and
          single-page containment of every main-body vector access, and end-to-end scalar
          equivalence of `peeledVecLoad` on any mapped buffer;
      (5) All six concrete negative-control refutation theorems (`¬ ...`). -/
theorem x64_avx2_gather_mask_bounds_master_soundness :
    (∀ (mem : Memory) (b : Buffer) (pos : Nat),
        BufferMapped mem b →
        vpmaskmovLoad mem (elemBaseAddr b pos) b.width (tailMask b.width (b.len - pos)) =
          .ok (scalarMaskedLoad mem (elemBaseAddr b pos) b.width
                (tailMask b.width (b.len - pos)) b.width.numLanes) ∧
        (∀ addr, addr ∈ vpmaskmovTouchedAddrs (elemBaseAddr b pos) b.width
            (tailMask b.width (b.len - pos)) → InBoundsByte b addr)) ∧
    (∀ (mem : Memory) (b : Buffer) (pos : Nat) (vals : List Nat),
        BufferMapped mem b →
        ∃ mem',
          vpmaskmovStore mem (elemBaseAddr b pos) b.width
            (tailMask b.width (b.len - pos)) vals = .ok mem' ∧
          mem'.pageMapped = mem.pageMapped ∧
          (∀ a, ¬ InBoundsByte b a → mem'.readByte a = mem.readByte a)) ∧
    (∀ (mem : Memory) (b : Buffer) (indices src : List Nat),
        indices.length = b.width.numLanes →
        BufferMapped mem b →
        vpgatherLoad mem b.base b.width indices (gatherMask b.width indices b.len) src =
          .ok (scalarMaskedGather mem b.base b.width indices
                (gatherMask b.width indices b.len) src b.width.numLanes) ∧
        (∀ addr, addr ∈ vpgatherTouchedAddrs b.base b.width indices
            (gatherMask b.width indices b.len) → InBoundsByte b addr)) ∧
    (∀ (mem : Memory) (b : Buffer),
        BufferMapped mem b →
        (let p := computePeelPlan b
         p.prologueCount + p.mainElems b.width + p.epilogueCount = b.len ∧
         p.prologueCount < b.width.numLanes ∧
         p.epilogueCount < b.width.numLanes) ∧
        (b.base % b.width.elemBytes = 0 →
          ∀ j k, j < (computePeelPlan b).vecIters → k < AVX2_BYTES →
            let iterAddr := elemBaseAddr b
              ((computePeelPlan b).prologueCount + j * b.width.numLanes)
            iterAddr % AVX2_BYTES = 0 ∧ pageOf (iterAddr + k) = pageOf iterAddr) ∧
        peeledVecLoad mem b = .ok (scalarReadBuffer mem b)) ∧
    (¬ (∃ v, vpmaskmovLoad guardPageMem buf4x64PageEdge.base .w64
          (allActiveMask .w64) = .ok v) ∧
     ¬ (∃ m', vpmaskmovStore guardPageMem buf8x32PageEdge.base .w32
          (allActiveMask .w32) [1, 2, 3, 4, 5, 6, 7, 8] = .ok m') ∧
     ¬ (∃ v, vpmaskmovLoad guardPageMem buf4x64PageEdge.base .w64
          (tailMask .w64 (buf4x64PageEdge.len + 1)) = .ok v) ∧
     ¬ (laneActive .w64 (activeMaskWord .w32) = true) ∧
     ¬ (∃ v, vpgatherLoad guardPageMem buf8x32PageEdge.base .w32
          [0, 1, 5, 2, 3, 4, 0, 1] (allActiveMask .w32) [9, 9, 9, 9, 9, 9, 9, 9] = .ok v) ∧
     ¬ (∀ k, k < AVX2_BYTES → pageOf (4080 + k) = pageOf 4080)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro mem b pos hmapped
    exact ⟨vpmaskmovLoad_tail_page_safe mem b pos hmapped,
           fun addr hmem => vpmaskmov_tail_footprint_in_bounds b pos addr hmem⟩
  · intro mem b pos vals hmapped
    exact vpmaskmovStore_tail_page_safe_and_frame mem b pos vals hmapped
  · intro mem b indices src hlen hmapped
    exact ⟨vpgatherLoad_page_safe mem b indices src hlen hmapped,
           fun addr hmem => vpgather_footprint_in_bounds b indices addr hlen hmem⟩
  · intro mem b hmapped
    refine ⟨⟨peelPlan_partition_exact b, peelPlan_prologue_lt_lanes b,
             peelPlan_epilogue_lt_lanes b⟩, ?_, peeledVecLoad_sound mem b hmapped⟩
    intro hnat j k hj hk
    exact peelPlan_main_iter_single_page b j k hnat hj hk
  · exact ⟨neg_ctrl_unmasked_4x64_tail_load_faults,
           neg_ctrl_unmasked_8x32_tail_store_faults,
           neg_ctrl_off_by_one_tail_mask_faults,
           neg_ctrl_w32_signbit_inactive_for_w64,
           neg_ctrl_unmasked_oob_gather_faults,
           neg_ctrl_unaligned_avx2_straddles_page⟩

end ZedVerify.X64Avx2GatherMaskBoundsSound

#print axioms ZedVerify.X64Avx2GatherMaskBoundsSound.vpmaskmovLoad_tail_page_safe
#print axioms ZedVerify.X64Avx2GatherMaskBoundsSound.vpmaskmovStore_tail_page_safe_and_frame
#print axioms ZedVerify.X64Avx2GatherMaskBoundsSound.vpgatherLoad_page_safe
#print axioms ZedVerify.X64Avx2GatherMaskBoundsSound.peeledVecLoad_sound
#print axioms ZedVerify.X64Avx2GatherMaskBoundsSound.x64_avx2_gather_mask_bounds_master_soundness
