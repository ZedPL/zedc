/-
  Wave O8 Lean 4.36.0 Formal Soundness Proofs (`w8_lean_arr_else`):
  Wave O4 Pillar 2 — Fused 1-Word `arr[i] else #outOfBounds -> d`,
  Read-Only Flat-Array Header Hoisting, & Overflow-Free Unsigned Affine BCE
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ArrElseHoistBceSound.lean
  Sources:
    - `zed/selfhost/stage1_driver/lower_arr_fast.zed`
    - `zed/selfhost/stage1_driver/ir_opt_licm_arr.zed`

  Zero-import, zero-trust formal proofs covering all three sub-pillars plus
  three explicit fail-closed negative-control counterexample theorems:

    Part 1 — Fused 1-Word `arr[i] else #outOfBounds -> d` & Post-Fast-Path
             `#outOfBounds` Tag-Check Jump Threading (`lower_arr_fast.zed`)
      - Positive:
          * `flat_arr_get_checked_fast_slow_equiv`
          * `post_fast_path_oob_tag_thread_sound`
          * `fused_one_word_arr_else_sound`

    Part 2 — Read-Only Loop-Invariant Flat-Array Header Hoisting
             (`meta & 16384 != 0`, `len`, `data`) with Null-Safe Preheader
             Diamond (`ir_opt_licm_arr.zed`)
      - Positive:
          * `preheader_diamond_null_safe`
          * `readonly_header_hoist_loop_sound`
      - Negative Control 1:
          * `neg_mutated_arr_in_loop_unsound`

    Part 3 — Overflow-Free Unsigned Affine Preheader BCE
             (`base <=u len && bound <=u len - base && iv0 <=u bound`,
              strict `iv <u bound`, step `+1`) & End-to-End Loop Soundness
      - Positive:
          * `unsigned_preheader_rejects_negative_inputs`
          * `unsigned_affine_preheader_bce_step_sound`
          * `unsigned_affine_preheader_bce_loop_sound`
      - Negative Control 2 (`<=` off-by-one bound):
          * `neg_le_off_by_one_bound_unsound`
      - Negative Control 3 (wrapped signed `base + iv` without `base <=u len`):
          * `neg_wrapped_signed_base_add_without_ule_unsound`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ArrElseHoistBceSound.lean
-/

namespace ZedVerify.ArrElseHoistBceSound

/-! ============================================================================
    Shared Flat-Array ABI Constants & Heap Model (`FLAT_ARR_ABI`)
    ============================================================================ -/

/-- Flat contiguous `S1Arr` metadata flag: bit 14 (`16384 = 1 << 14`). -/
def FLAT_META_BIT : BitVec 64 := BitVec.ofNat 64 16384

/-- Flat-array header byte offsets matching `FLAT_ARR_ABI` in `lower_arr_fast.zed`
    and `ir_opt_licm_arr.zed`. -/
def FLAT_OFF_RC   : Int := -16
def FLAT_OFF_META : Int := -8
def FLAT_OFF_LEN  : Int := 0
def FLAT_OFF_CAP  : Int := 8
def FLAT_OFF_DATA : Int := 16

/-- Success tag in 2-word `S1Word = (tag, val)` ABI (`0` = ok value). -/
def TAG_OK : BitVec 64 := 0#64

/-- A runtime `S1Arr` object in the heap (either flat contiguous when
    `(meta &&& 16384) != 0` or legacy 8-way trie when `(meta &&& 16384) == 0`). -/
structure ArrObj where
  metaWord : BitVec 64
  len     : BitVec 64
  dataPtr : BitVec 64
  /-- Backing storage indexed by element offset (flat buffer at `dataPtr` or
      legacy trie payload). -/
  elems   : Nat → BitVec 64

/-- A flat-array heap mapping non-null 64-bit array handles to `ArrObj` and
    mapping raw contiguous buffer pointers `dataPtr` to element storage. -/
structure ArrHeap where
  objs : BitVec 64 → Option ArrObj
  bufs : BitVec 64 → Nat → BitVec 64
  /-- Null pointer (`0#64`) is never a valid allocated array handle. -/
  null_unmapped : objs 0#64 = none
  /-- For every allocated flat array (`(meta &&& 16384) != 0`), direct memory
      reads at `[dataPtr + idx * 8]` agree with the logical `elems` array for
      all in-bounds indices `idx <u len`. -/
  flat_buf_coherent :
    ∀ (p : BitVec 64) (a : ArrObj),
      objs p = some a →
      (a.metaWord &&& FLAT_META_BIT) ≠ 0#64 →
      ∀ (i : Nat), i < a.len.toNat → bufs a.dataPtr i = a.elems i

/-- 2-word `S1Word` return value `(tag, val)` matching `s1_arr_get_checked`. -/
structure S1Word where
  tag : BitVec 64
  val : BitVec 64
  deriving DecidableEq, Repr

/-- Reference runtime semantics of `s1_arr_get_checked(arrPtr, idx, t_oob)`:
    - Null or unmapped `arrPtr` returns `(t_oob, 0#64)`.
    - Valid `arrPtr` with `idx <u len` (unsigned 64-bit) returns `(0#64, elems[idx])`.
    - Otherwise returns `(t_oob, 0#64)`. -/
def s1ArrGetChecked (h : ArrHeap) (arrPtr idx tOob : BitVec 64) : S1Word :=
  match h.objs arrPtr with
  | none => { tag := tOob, val := 0#64 }
  | some a =>
    if BitVec.ult idx a.len then
      { tag := TAG_OK, val := a.elems idx.toNat }
    else
      { tag := tOob, val := 0#64 }

/-- Unboxed `else #outOfBounds -> d` handler applied to a 2-word `S1Word`. -/
def evalElseOob (w : S1Word) (tOob d : BitVec 64) : BitVec 64 :=
  if w.tag == tOob then d else w.val


/-! ============================================================================
    Part 1: Fused 1-Word `arr[i] else #outOfBounds -> d` & Post-Fast-Path
            `#outOfBounds` Tag-Check Jump Threading (`lower_arr_fast.zed`)
    ============================================================================ -/

/-- Low-ZIR 2-word fast/slow diamond emitted by `emit_fast_flat_arr_get_checked`
    in `lower_arr_fast.zed` (lines 339–395):
    - Verifies `arrPtr != 0#64`, `([arrPtr - 8] &&& 16384) != 0#64`, and
      `idx <u [arrPtr + 0]`.
    - Fast path: loads `[[arrPtr + 16] + idx * 8]` and computes
      `fast_tag := arrPtr &&& 0#64` (keeping `arrPtr` live past `data_p` load
      for Perceus RC).
    - Slow path: calls `s1_arr_get_checked(arrPtr, idx, tOob)`. -/
def emitFastFlatArrGetChecked (h : ArrHeap) (arrPtr idx tOob : BitVec 64) : S1Word :=
  if arrPtr != 0#64 then
    match h.objs arrPtr with
    | none => s1ArrGetChecked h arrPtr idx tOob
    | some a =>
      if (a.metaWord &&& FLAT_META_BIT) != 0#64 then
        if BitVec.ult idx a.len then
          { tag := arrPtr &&& 0#64, val := h.bufs a.dataPtr idx.toNat }
        else
          s1ArrGetChecked h arrPtr idx tOob
      else
        s1ArrGetChecked h arrPtr idx tOob
  else
    s1ArrGetChecked h arrPtr idx tOob

/-- Helper: `arrPtr &&& 0#64 = 0#64` for every 64-bit pointer (the Perceus
    keepalive trick in `lower_arr_fast.zed:374` always produces `TAG_OK`). -/
private theorem bv64_and_zero (x : BitVec 64) : x &&& 0#64 = TAG_OK := by
  simp [TAG_OK]

/-- **Theorem 1a (`flat_arr_get_checked_fast_slow_equiv`)**:
    `emitFastFlatArrGetChecked` is observationally identical to `s1ArrGetChecked`
    for every heap `h`, array pointer `arrPtr` (null, flat, or legacy 8-way trie),
    index `idx`, and `#outOfBounds` atom tag `tOob`. -/
theorem flat_arr_get_checked_fast_slow_equiv
    (h : ArrHeap) (arrPtr idx tOob : BitVec 64) :
    emitFastFlatArrGetChecked h arrPtr idx tOob = s1ArrGetChecked h arrPtr idx tOob := by
  unfold emitFastFlatArrGetChecked
  by_cases hNz : (arrPtr != 0#64) = true
  · simp only [hNz, ↓reduceIte]
    cases hObj : h.objs arrPtr with
    | none => rfl
    | some a =>
      by_cases hFlat : ((a.metaWord &&& FLAT_META_BIT) != 0#64) = true
      · simp only [hFlat, ↓reduceIte]
        by_cases hBnd : BitVec.ult idx a.len = true
        · simp only [hBnd, ↓reduceIte, s1ArrGetChecked, hObj]
          have hFlatNe : (a.metaWord &&& FLAT_META_BIT) ≠ 0#64 := by
            simpa [bne_iff_ne] using hFlat
          have hLt : idx.toNat < a.len.toNat := by
            simpa [BitVec.ult] using hBnd
          rw [bv64_and_zero, h.flat_buf_coherent arrPtr a hObj hFlatNe idx.toNat hLt]
        · simp only [hBnd, Bool.false_eq_true, ↓reduceIte]
      · simp only [hFlat, Bool.false_eq_true, ↓reduceIte]
  · simp only [hNz, Bool.false_eq_true, ↓reduceIte]

/-- Post-fast-path `#outOfBounds` tag-check jump-threaded lowering:
    On the fast path, `fast_tag = arrPtr &&& 0#64 = 0#64 ≠ tOob`, so the
    post-merge `if tag == tOob then d else val` branch is bypassed completely
    and the fast path jumps directly to the normal continuation with `fast_val`.
    Only the slow path tests `slow.tag == tOob`. -/
def postFastPathTagThreadedArrElse (h : ArrHeap) (arrPtr idx tOob d : BitVec 64) : BitVec 64 :=
  if arrPtr != 0#64 then
    match h.objs arrPtr with
    | none => evalElseOob (s1ArrGetChecked h arrPtr idx tOob) tOob d
    | some a =>
      if (a.metaWord &&& FLAT_META_BIT) != 0#64 then
        if BitVec.ult idx a.len then
          -- Fast path jumps straight to continuation: NO tag phi, NO `tag == tOob` check!
          h.bufs a.dataPtr idx.toNat
        else
          evalElseOob (s1ArrGetChecked h arrPtr idx tOob) tOob d
      else
        evalElseOob (s1ArrGetChecked h arrPtr idx tOob) tOob d
  else
    evalElseOob (s1ArrGetChecked h arrPtr idx tOob) tOob d

/-- **Theorem 1b (`post_fast_path_oob_tag_thread_sound`)**:
    Whenever `tOob ≠ 0#64` (every Zed atom tag ID is non-zero), jump-threading
    the post-fast-path `#outOfBounds` tag check past the merge block produces
    the exact same 64-bit word as `evalElseOob (emitFastFlatArrGetChecked ...)`. -/
theorem post_fast_path_oob_tag_thread_sound
    (h : ArrHeap) (arrPtr idx tOob d : BitVec 64)
    (hOobNz : tOob ≠ TAG_OK) :
    postFastPathTagThreadedArrElse h arrPtr idx tOob d =
      evalElseOob (emitFastFlatArrGetChecked h arrPtr idx tOob) tOob d := by
  unfold postFastPathTagThreadedArrElse emitFastFlatArrGetChecked
  by_cases hNz : (arrPtr != 0#64) = true
  · simp only [hNz, ↓reduceIte]
    cases hObj : h.objs arrPtr with
    | none => rfl
    | some a =>
      by_cases hFlat : ((a.metaWord &&& FLAT_META_BIT) != 0#64) = true
      · simp only [hFlat, ↓reduceIte]
        by_cases hBnd : BitVec.ult idx a.len = true
        · simp only [hBnd, ↓reduceIte, evalElseOob, bv64_and_zero]
          have hBeqFalse : (TAG_OK == tOob) = false := beq_false_of_ne (Ne.symm hOobNz)
          simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte]
        · simp only [hBnd, Bool.false_eq_true, ↓reduceIte]
      · simp only [hFlat, Bool.false_eq_true, ↓reduceIte]
  · simp only [hNz, Bool.false_eq_true, ↓reduceIte]

/-- Fused 1-word `arr[i] else #outOfBounds -> d` lowering:
    - Eliminates the 2-word `S1Word` `(tag, val)` phi entirely.
    - On null `arrPtr == 0#64`: jumps directly to default `d` (zero C calls).
    - On flat arrays (`(meta &&& 16384) != 0`):
        * `idx <u len` → direct load `[dataPtr + idx * 8]` (1 word, zero tag check).
        * `¬(idx <u len)` → jumps directly to default `d` (zero C calls, zero tag check).
    - On legacy 8-way trie arrays (`(meta &&& 16384) == 0`):
        falls back to `evalElseOob (s1ArrGetChecked h arrPtr idx tOob) tOob d`. -/
def fusedOneWordArrElse (h : ArrHeap) (arrPtr idx tOob d : BitVec 64) : BitVec 64 :=
  if arrPtr != 0#64 then
    match h.objs arrPtr with
    | none => d
    | some a =>
      if (a.metaWord &&& FLAT_META_BIT) != 0#64 then
        if BitVec.ult idx a.len then
          h.bufs a.dataPtr idx.toNat
        else
          d
      else
        evalElseOob (s1ArrGetChecked h arrPtr idx tOob) tOob d
  else
    d

/-- **Theorem 1c (`fused_one_word_arr_else_sound`)**:
    For every heap `h`, pointer `arrPtr`, index `idx`, default value `d`, and
    non-zero `#outOfBounds` tag `tOob ≠ 0#64`, the fused 1-word lowering
    `fusedOneWordArrElse` returns the exact same 64-bit word as the reference
    2-word `s1ArrGetChecked` followed by `else #outOfBounds -> d`. -/
theorem fused_one_word_arr_else_sound
    (h : ArrHeap) (arrPtr idx tOob d : BitVec 64)
    (hOobNz : tOob ≠ TAG_OK) :
    fusedOneWordArrElse h arrPtr idx tOob d =
      evalElseOob (s1ArrGetChecked h arrPtr idx tOob) tOob d := by
  unfold fusedOneWordArrElse
  by_cases hNz : (arrPtr != 0#64) = true
  · simp only [hNz, ↓reduceIte]
    cases hObj : h.objs arrPtr with
    | none =>
      simp [s1ArrGetChecked, hObj, evalElseOob]
    | some a =>
      by_cases hFlat : ((a.metaWord &&& FLAT_META_BIT) != 0#64) = true
      · simp only [hFlat, ↓reduceIte]
        by_cases hBnd : BitVec.ult idx a.len = true
        · simp only [hBnd, ↓reduceIte, s1ArrGetChecked, hObj, evalElseOob]
          have hBeqFalse : (TAG_OK == tOob) = false := beq_false_of_ne (Ne.symm hOobNz)
          have hFlatNe : (a.metaWord &&& FLAT_META_BIT) ≠ 0#64 := by
            simpa [bne_iff_ne] using hFlat
          have hLt : idx.toNat < a.len.toNat := by
            simpa [BitVec.ult] using hBnd
          simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte]
          exact h.flat_buf_coherent arrPtr a hObj hFlatNe idx.toNat hLt
        · simp only [hBnd, Bool.false_eq_true, ↓reduceIte, s1ArrGetChecked, hObj,
                     evalElseOob, beq_self_eq_true]
      · simp only [hFlat, Bool.false_eq_true, ↓reduceIte]
  · simp only [hNz, Bool.false_eq_true, ↓reduceIte]
    have hZero : arrPtr = 0#64 := by
      cases hEq : (arrPtr == 0#64)
      · exfalso; apply hNz; simp [bne, hEq]
      · exact eq_of_beq hEq
    subst hZero
    simp [s1ArrGetChecked, h.null_unmapped, evalElseOob]


/-! ============================================================================
    Part 2: Read-Only Loop-Invariant Flat-Array Header Hoisting with
            Null-Safe Preheader Diamond (`ir_opt_licm_arr.zed`)
    ============================================================================ -/

/-- Hoisted flat-array header snapshot loaded once in the loop preheader
    (`FLAT_OFF_META = -8`, `FLAT_OFF_LEN = 0`, `FLAT_OFF_DATA = 16`). -/
structure HoistedFlatHeader where
  isFlat  : Bool
  len     : BitVec 64
  dataPtr : BitVec 64
  deriving DecidableEq, Repr

/-- Execution outcome of a memory-accessing preheader or loop: either `.ok v`
    or `.fault` (null-pointer dereference). -/
inductive SafeRes (α : Type) where
  | ok (v : α)
  | fault
  deriving DecidableEq, Repr

/-- Null-safe preheader diamond:
    - Checks `arrPtr != 0#64` BEFORE dereferencing `meta` (`-8`), `len` (`0`),
      or `dataPtr` (`16`).
    - When `arrPtr == 0#64`, skips all memory loads and yields the safe sentinel
      `{ isFlat := false, len := 0#64, dataPtr := 0#64 }` with ZERO faults.
    - When `arrPtr != 0#64` and `h.objs arrPtr = some a`, loads `meta`, `len`,
      and `dataPtr` once into SSA values dominating the loop body. -/
def preheaderHoistDiamond (h : ArrHeap) (arrPtr : BitVec 64) : SafeRes HoistedFlatHeader :=
  if arrPtr != 0#64 then
    match h.objs arrPtr with
    | none => .fault
    | some a =>
      .ok {
        isFlat  := (a.metaWord &&& FLAT_META_BIT) != 0#64,
        len     := a.len,
        dataPtr := a.dataPtr
      }
  else
    .ok { isFlat := false, len := 0#64, dataPtr := 0#64 }

/-- Single-iteration fused 1-word `arr[i] else #outOfBounds -> d` using the
    hoisted preheader header `(isFlat, len, dataPtr)`. -/
def bodyGetWithHoistedHeader
    (h : ArrHeap) (hdr : HoistedFlatHeader) (arrPtr idx tOob d : BitVec 64) : BitVec 64 :=
  if hdr.isFlat then
    if BitVec.ult idx hdr.len then
      h.bufs hdr.dataPtr idx.toNat
    else
      d
  else
    evalElseOob (s1ArrGetChecked h arrPtr idx tOob) tOob d

/-- Unhoisted `n`-iteration loop: on each iteration `k = 0, ..., n - 1`, reads
    `arr[idxOf k] else #outOfBounds -> d` reloading `meta`, `len`, `dataPtr`
    freshly from the current heap, then advances the heap via `step`. -/
def runLoopUnhoisted
    (step : ArrHeap → Nat → ArrHeap)
    (idxOf : Nat → BitVec 64)
    (arrPtr tOob d : BitVec 64) :
    Nat → ArrHeap → List (BitVec 64)
  | 0, _ => []
  | n + 1, h =>
    let v := fusedOneWordArrElse h arrPtr (idxOf 0) tOob d
    v :: runLoopUnhoisted (fun h' k => step h' (k + 1)) (fun k => idxOf (k + 1))
           arrPtr tOob d n (step h 0)

/-- Hoisted `n`-iteration loop body (after the null-safe preheader diamond has
    already produced `hdr`). -/
def runLoopWithHeader
    (step : ArrHeap → Nat → ArrHeap)
    (idxOf : Nat → BitVec 64)
    (hdr : HoistedFlatHeader)
    (arrPtr tOob d : BitVec 64) :
    Nat → ArrHeap → List (BitVec 64)
  | 0, _ => []
  | n + 1, h =>
    let v := bodyGetWithHoistedHeader h hdr arrPtr (idxOf 0) tOob d
    v :: runLoopWithHeader (fun h' k => step h' (k + 1)) (fun k => idxOf (k + 1))
           hdr arrPtr tOob d n (step h 0)

/-- Complete hoisted loop: runs the null-safe preheader diamond ONCE, then
    executes `n` iterations reusing the hoisted header. -/
def runLoopHoisted
    (step : ArrHeap → Nat → ArrHeap)
    (idxOf : Nat → BitVec 64)
    (arrPtr tOob d : BitVec 64)
    (n : Nat) (h0 : ArrHeap) : SafeRes (List (BitVec 64)) :=
  match preheaderHoistDiamond h0 arrPtr with
  | .fault => .fault
  | .ok hdr => .ok (runLoopWithHeader step idxOf hdr arrPtr tOob d n h0)

/-- Read-only loop-invariance condition (`arr_invariant_and_unmutated` in
    `ir_opt_licm_arr.zed`): `step` never mutates the `ArrObj` metadata, length,
    or `dataPtr` stored at `arrPtr` (and preserves `h.objs arrPtr` across
    iterations). -/
def HeaderInvariant (arrPtr : BitVec 64) (step : ArrHeap → Nat → ArrHeap) : Prop :=
  ∀ (h : ArrHeap) (k : Nat), (step h k).objs arrPtr = h.objs arrPtr

/-- **Theorem 2a (`preheader_diamond_null_safe`)**:
    When `arrPtr = 0#64` (null handle), the null-safe preheader diamond NEVER
    faults (even for 0-trip or multi-trip loops), produces `isFlat = false`, and
    the hoisted loop yields the exact same result trace (all `d`) as the
    unhoisted loop! -/
theorem preheader_diamond_null_safe
    (step : ArrHeap → Nat → ArrHeap)
    (idxOf : Nat → BitVec 64)
    (tOob d : BitVec 64)
    (n : Nat) (h0 : ArrHeap) :
    preheaderHoistDiamond h0 0#64 = .ok { isFlat := false, len := 0#64, dataPtr := 0#64 } ∧
    runLoopHoisted step idxOf 0#64 tOob d n h0 =
      .ok (runLoopUnhoisted step idxOf 0#64 tOob d n h0) := by
  have hDiamond :
      preheaderHoistDiamond h0 0#64 =
        .ok { isFlat := false, len := 0#64, dataPtr := 0#64 } := by
    simp [preheaderHoistDiamond]
  refine ⟨hDiamond, ?_⟩
  unfold runLoopHoisted
  rw [hDiamond]
  dsimp only
  congr 1
  clear hDiamond
  induction n generalizing h0 step idxOf with
  | zero => rfl
  | succ n ih =>
    simp only [runLoopWithHeader, runLoopUnhoisted, bodyGetWithHoistedHeader,
               fusedOneWordArrElse, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
               s1ArrGetChecked, h0.null_unmapped, evalElseOob, beq_self_eq_true]
    congr 1
    exact ih (fun h' k => step h' (k + 1)) (fun k => idxOf (k + 1)) (step h0 0)

/-- Single-iteration equivalence when `hdr` matches `h.objs arrPtr`. -/
private theorem bodyGetWithHoistedHeader_eq
    (h : ArrHeap) (arrPtr idx tOob d : BitVec 64) (a : ArrObj)
    (hObj : h.objs arrPtr = some a) :
    let hdr : HoistedFlatHeader :=
      { isFlat := (a.metaWord &&& FLAT_META_BIT) != 0#64, len := a.len, dataPtr := a.dataPtr }
    bodyGetWithHoistedHeader h hdr arrPtr idx tOob d =
      fusedOneWordArrElse h arrPtr idx tOob d := by
  intro hdr
  have hArrNz : arrPtr ≠ 0#64 := by
    intro hZ
    rw [hZ, h.null_unmapped] at hObj
    cases hObj
  have hArrNzB : (arrPtr != 0#64) = true := by
    simpa [bne_iff_ne] using hArrNz
  unfold bodyGetWithHoistedHeader fusedOneWordArrElse
  simp only [hdr, hArrNzB, ↓reduceIte, hObj]

/-- **Theorem 2b (`readonly_header_hoist_loop_sound`)**:
    For ANY read-only loop `step` satisfying `HeaderInvariant arrPtr step`,
    ANY trip count `n : Nat`, ANY index schedule `idxOf`, and ANY heap `h0`
    where either `arrPtr = 0#64` (null-safe diamond) or `arrPtr` is a valid
    mapped handle (`h0.objs arrPtr = some a`), the hoisted loop NEVER faults
    and returns the EXACT same `List (BitVec 64)` trace as the unhoisted loop! -/
theorem readonly_header_hoist_loop_sound
    (step : ArrHeap → Nat → ArrHeap)
    (idxOf : Nat → BitVec 64)
    (arrPtr tOob d : BitVec 64)
    (n : Nat) (h0 : ArrHeap)
    (hSafePtr : arrPtr = 0#64 ∨ ∃ a : ArrObj, h0.objs arrPtr = some a)
    (hInv : HeaderInvariant arrPtr step) :
    runLoopHoisted step idxOf arrPtr tOob d n h0 =
      .ok (runLoopUnhoisted step idxOf arrPtr tOob d n h0) := by
  rcases hSafePtr with rfl | ⟨a, hObj0⟩
  · exact (preheader_diamond_null_safe step idxOf tOob d n h0).2
  · have hArrNz : arrPtr ≠ 0#64 := by
      intro hZ
      rw [hZ, h0.null_unmapped] at hObj0
      cases hObj0
    have hArrNzB : (arrPtr != 0#64) = true := by
      simpa [bne_iff_ne] using hArrNz
    have hDiamond :
        preheaderHoistDiamond h0 arrPtr =
          .ok { isFlat := (a.metaWord &&& FLAT_META_BIT) != 0#64,
                len := a.len,
                dataPtr := a.dataPtr } := by
      simp [preheaderHoistDiamond, hArrNzB, hObj0]
    unfold runLoopHoisted
    rw [hDiamond]
    dsimp only
    congr 1
    clear hDiamond hArrNz hArrNzB
    induction n generalizing h0 step idxOf with
    | zero => rfl
    | succ n ih =>
      simp only [runLoopWithHeader, runLoopUnhoisted]
      have hHead := bodyGetWithHoistedHeader_eq h0 arrPtr (idxOf 0) tOob d a hObj0
      rw [hHead]
      congr 1
      have hObj1 : (step h0 0).objs arrPtr = some a := by
        rw [hInv h0 0, hObj0]
      have hInvShift : HeaderInvariant arrPtr (fun h' k => step h' (k + 1)) := by
        intro h' k
        exact hInv h' (k + 1)
      exact ih (fun h' k => step h' (k + 1)) (fun k => idxOf (k + 1)) (step h0 0) hInvShift hObj1

/-- **Negative Control 1 (`neg_mutated_arr_in_loop_unsound`)**:
    If the loop body mutates `arr` (e.g., `push` growing `len` from `2` to `3`
    and reallocating `dataPtr` from `100#64` to `200#64` with elements
    `[10, 20, 30]`), hoisting `(meta, len, dataPtr)` into the preheader is
    UNSOUND: on iteration 1 reading `idx = 2`, the unhoisted loop reloads the
    new `len = 3` and returns `30#64`, whereas the hoisted loop uses stale
    `len = 2` and returns the OOB default `999#64` (`[10, 999] ≠ [10, 30]`).
    Proves `arr_invariant_and_unmutated` is strictly REQUIRED! -/
theorem neg_mutated_arr_in_loop_unsound :
    let arrP : BitVec 64 := 16#64
    let tOob : BitVec 64 := 7#64
    let dVal : BitVec 64 := 999#64
    let bufOld : Nat → BitVec 64 := fun i => if i == 0 then 10#64 else if i == 1 then 20#64 else 0#64
    let bufNew : Nat → BitVec 64 := fun i => if i == 0 then 10#64 else if i == 1 then 20#64 else 30#64
    let a0 : ArrObj := { metaWord := FLAT_META_BIT, len := 2#64, dataPtr := 100#64, elems := bufOld }
    let a1 : ArrObj := { metaWord := FLAT_META_BIT, len := 3#64, dataPtr := 200#64, elems := bufNew }
    let h0 : ArrHeap := {
      objs := fun p => if p == arrP then some a0 else none,
      bufs := fun bp => if bp == 100#64 then bufOld else bufNew,
      null_unmapped := by decide,
      flat_buf_coherent := by
        intro p a hObj _ i _
        by_cases hp : (p == arrP) = true
        · simp only [hp, ↓reduceIte, Option.some.injEq] at hObj
          subst hObj
          simp [a0]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hObj
          cases hObj
    }
    let h1 : ArrHeap := {
      objs := fun p => if p == arrP then some a1 else none,
      bufs := fun bp => if bp == 100#64 then bufOld else bufNew,
      null_unmapped := by decide,
      flat_buf_coherent := by
        intro p a hObj _ i _
        by_cases hp : (p == arrP) = true
        · simp only [hp, ↓reduceIte, Option.some.injEq] at hObj
          subst hObj
          simp [a1]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hObj
          cases hObj
    }
    let mutStep : ArrHeap → Nat → ArrHeap := fun _ _ => h1
    let idxOf : Nat → BitVec 64 := fun k => if k == 0 then 0#64 else 2#64
    runLoopUnhoisted mutStep idxOf arrP tOob dVal 2 h0 = [10#64, 30#64] ∧
    runLoopHoisted mutStep idxOf arrP tOob dVal 2 h0 = .ok [10#64, 999#64] ∧
    runLoopHoisted mutStep idxOf arrP tOob dVal 2 h0 ≠
      .ok (runLoopUnhoisted mutStep idxOf arrP tOob dVal 2 h0) := by
  decide


/-! ============================================================================
    Part 3: Overflow-Free Unsigned Affine Preheader BCE & End-to-End Soundness
            (`ir_opt_licm_arr.zed`)
    ============================================================================ -/

/-- Overflow-free unsigned affine preheader guard:
    `base ≤u len ∧ bound ≤u (len - base) ∧ iv0 ≤u bound`.
    Notice that because `base ≤u len` is checked FIRST, `len - base` cannot
    underflow unsigned 64-bit arithmetic, so `base + bound ≤ len < 2^64` is
    guaranteed with ZERO possibility of wraparound! -/
def unsignedAffinePreheaderGuard (base bound iv0 len : BitVec 64) : Bool :=
  BitVec.ule base len && BitVec.ule bound (len - base) && BitVec.ule iv0 bound

/-- Helper: exact unsigned-to-signed conversion when `x.toNat < 2^63`. -/
private theorem bv64_toInt_of_lt_half (x : BitVec 64) (h : x.toNat < 2 ^ 63) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt]
  have hCmp : 2 * x.toNat < 2 ^ 64 := by omega
  simp [hCmp]

/-- Helper: if `x.toNat < 2^63` then `0 ≤ x.toInt`. -/
private theorem bv64_nonneg_of_lt_half (x : BitVec 64) (h : x.toNat < 2 ^ 63) :
    0 ≤ x.toInt := by
  rw [bv64_toInt_of_lt_half x h]
  omega

/-- Helper: exact `toNat` decomposition of `unsignedAffinePreheaderGuard`. -/
private theorem unsignedAffinePreheaderGuard_nat
    (base bound iv0 len : BitVec 64)
    (hGuard : unsignedAffinePreheaderGuard base bound iv0 len = true) :
    base.toNat ≤ len.toNat ∧
    bound.toNat ≤ len.toNat - base.toNat ∧
    iv0.toNat ≤ bound.toNat := by
  unfold unsignedAffinePreheaderGuard at hGuard
  simp only [Bool.and_eq_true] at hGuard
  rcases hGuard with ⟨⟨hBase, hBound⟩, hIv0⟩
  have hBaseNat : base.toNat ≤ len.toNat := by
    simpa [BitVec.ule] using hBase
  have hSubNat : (len - base).toNat = len.toNat - base.toNat := by
    rw [BitVec.toNat_sub]
    have hLenLt : len.toNat < 2 ^ 64 := len.isLt
    omega
  have hBoundNat : bound.toNat ≤ len.toNat - base.toNat := by
    have hB : bound.toNat ≤ (len - base).toNat := by
      simpa [BitVec.ule] using hBound
    omega
  have hIv0Nat : iv0.toNat ≤ bound.toNat := by
    simpa [BitVec.ule] using hIv0
  exact ⟨hBaseNat, hBoundNat, hIv0Nat⟩

/-- **Theorem 3a (`unsigned_preheader_rejects_negative_inputs`)**:
    For any valid signed-length array (`len.toNat < 2^63`), the unsigned
    preheader guard `base <=u len && bound <=u len - base && iv0 <=u bound`
    AUTOMATICALLY rejects every negative signed input:
    1. If `unsignedAffinePreheaderGuard base bound iv0 len = true`, then
       `0 ≤ base.toInt`, `0 ≤ bound.toInt`, and `0 ≤ iv0.toInt`.
    2. Contrapositively, if `base.toInt < 0 ∨ bound.toInt < 0 ∨ iv0.toInt < 0`,
       then `unsignedAffinePreheaderGuard base bound iv0 len = false`! -/
theorem unsigned_preheader_rejects_negative_inputs
    (base bound iv0 len : BitVec 64)
    (hLenSigned : len.toNat < 2 ^ 63) :
    (unsignedAffinePreheaderGuard base bound iv0 len = true →
      0 ≤ base.toInt ∧ 0 ≤ bound.toInt ∧ 0 ≤ iv0.toInt) ∧
    ((base.toInt < 0 ∨ bound.toInt < 0 ∨ iv0.toInt < 0) →
      unsignedAffinePreheaderGuard base bound iv0 len = false) := by
  have hPos :
      unsignedAffinePreheaderGuard base bound iv0 len = true →
        0 ≤ base.toInt ∧ 0 ≤ bound.toInt ∧ 0 ≤ iv0.toInt := by
    intro hGuard
    obtain ⟨hBase, hBound, hIv0⟩ := unsignedAffinePreheaderGuard_nat base bound iv0 len hGuard
    refine ⟨?_, ?_, ?_⟩
    · exact bv64_nonneg_of_lt_half base (by omega)
    · exact bv64_nonneg_of_lt_half bound (by omega)
    · exact bv64_nonneg_of_lt_half iv0 (by omega)
  refine ⟨hPos, ?_⟩
  intro hNeg
  cases hG : unsignedAffinePreheaderGuard base bound iv0 len with
  | false => rfl
  | true =>
    obtain ⟨hB, hBd, hI⟩ := hPos hG
    omega

/-- Unchecked direct flat-array load using the hoisted `dataPtr` (ZERO bounds
    check, ZERO `#outOfBounds` tag check, ZERO C call). -/
def uncheckedHoistedFlatLoad (h : ArrHeap) (dataPtr idx : BitVec 64) : BitVec 64 :=
  h.bufs dataPtr idx.toNat

/-- **Theorem 3b (`unsigned_affine_preheader_bce_step_sound`)**:
    Suppose `len.toNat < 2^63` and `unsignedAffinePreheaderGuard base bound iv0 len = true`.
    For EVERY iteration `k : Nat` of the unit-step (`+ 1#64`) loop with strict
    exit condition `iv <u bound` (i.e. `iv0.toNat + k < bound.toNat`):
    Let `iv := iv0 + BitVec.ofNat 64 k` and `idx := base + iv`. Then:
    1. `BitVec.ult iv bound = true` (strict loop condition holds, no IV wrap),
    2. `(iv + 1#64).toNat = iv.toNat + 1` (next step `+1` does not overflow),
    3. `BitVec.ult idx len = true` (unsigned in-bounds),
    4. `0 ≤ idx.toInt ∧ idx.toInt < len.toInt` AND `idx.toInt = base.toInt + iv.toInt`
       (exact overflow-free signed in-bounds),
    5. On any mapped flat array `a` with `a.len = len`, `s1ArrGetChecked` returns
       `TAG_OK`, and `fusedOneWordArrElse` is identical to `uncheckedHoistedFlatLoad`! -/
theorem unsigned_affine_preheader_bce_step_sound
    (h : ArrHeap) (arrPtr : BitVec 64) (a : ArrObj)
    (base bound iv0 tOob d : BitVec 64) (k : Nat)
    (hObj : h.objs arrPtr = some a)
    (hFlat : (a.metaWord &&& FLAT_META_BIT) ≠ 0#64)
    (hLenSigned : a.len.toNat < 2 ^ 63)
    (hGuard : unsignedAffinePreheaderGuard base bound iv0 a.len = true)
    (hk : iv0.toNat + k < bound.toNat) :
    let iv  := iv0 + BitVec.ofNat 64 k
    let idx := base + iv
    BitVec.ult iv bound = true ∧
    (iv + 1#64).toNat = iv.toNat + 1 ∧
    BitVec.ult idx a.len = true ∧
    (0 ≤ idx.toInt ∧ idx.toInt < a.len.toInt ∧ idx.toInt = base.toInt + iv.toInt) ∧
    (s1ArrGetChecked h arrPtr idx tOob).tag = TAG_OK ∧
    fusedOneWordArrElse h arrPtr idx tOob d = uncheckedHoistedFlatLoad h a.dataPtr idx := by
  obtain ⟨hBase, hBound, hIv0⟩ := unsignedAffinePreheaderGuard_nat base bound iv0 a.len hGuard
  have hBoundLt : bound.toNat < 2 ^ 63 := by omega
  have hKLt : k < 2 ^ 64 := by omega
  have hIvNat : (iv0 + BitVec.ofNat 64 k).toNat = iv0.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hModK : k % 2 ^ 64 = k := Nat.mod_eq_of_lt hKLt
    rw [hModK]
    exact Nat.mod_eq_of_lt (by omega)
  have hIvUlt : BitVec.ult (iv0 + BitVec.ofNat 64 k) bound = true := by
    simp only [BitVec.ult, decide_eq_true_eq]
    omega
  have hIvStep : ((iv0 + BitVec.ofNat 64 k) + 1#64).toNat = (iv0 + BitVec.ofNat 64 k).toNat + 1 := by
    rw [BitVec.toNat_add]
    have hOne : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [hOne]
    exact Nat.mod_eq_of_lt (by omega)
  have hIdxNat : (base + (iv0 + BitVec.ofNat 64 k)).toNat = base.toNat + (iv0.toNat + k) := by
    rw [BitVec.toNat_add, hIvNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hIdxLtLen : (base + (iv0 + BitVec.ofNat 64 k)).toNat < a.len.toNat := by omega
  have hIdxUlt : BitVec.ult (base + (iv0 + BitVec.ofNat 64 k)) a.len = true := by
    simp only [BitVec.ult, decide_eq_true_eq]
    exact hIdxLtLen
  have hBaseInt : base.toInt = (base.toNat : Int) := bv64_toInt_of_lt_half base (by omega)
  have hIvInt : (iv0 + BitVec.ofNat 64 k).toInt = ((iv0 + BitVec.ofNat 64 k).toNat : Int) :=
    bv64_toInt_of_lt_half _ (by omega)
  have hIdxInt : (base + (iv0 + BitVec.ofNat 64 k)).toInt =
      ((base + (iv0 + BitVec.ofNat 64 k)).toNat : Int) :=
    bv64_toInt_of_lt_half _ (by omega)
  have hLenInt : a.len.toInt = (a.len.toNat : Int) := bv64_toInt_of_lt_half a.len hLenSigned
  have hSigned :
      0 ≤ (base + (iv0 + BitVec.ofNat 64 k)).toInt ∧
      (base + (iv0 + BitVec.ofNat 64 k)).toInt < a.len.toInt ∧
      (base + (iv0 + BitVec.ofNat 64 k)).toInt = base.toInt + (iv0 + BitVec.ofNat 64 k).toInt := by
    rw [hIdxInt, hLenInt, hBaseInt, hIvInt, hIdxNat, hIvNat]
    omega
  have hArrNz : arrPtr ≠ 0#64 := by
    intro hZ
    rw [hZ, h.null_unmapped] at hObj
    cases hObj
  have hArrNzB : (arrPtr != 0#64) = true := by simpa [bne_iff_ne] using hArrNz
  have hFlatB : ((a.metaWord &&& FLAT_META_BIT) != 0#64) = true := by simpa [bne_iff_ne] using hFlat
  refine ⟨hIvUlt, hIvStep, hIdxUlt, hSigned, ?_, ?_⟩
  · simp only [s1ArrGetChecked, hObj, hIdxUlt, ↓reduceIte]
  · simp only [fusedOneWordArrElse, uncheckedHoistedFlatLoad, hArrNzB, hObj, hFlatB, hIdxUlt, ↓reduceIte]

/-- Unchecked hoisted+BCE loop runner: performs ZERO bounds checks, ZERO header
    reloads, and ZERO `#outOfBounds` checks across `n` unit-step iterations
    starting from `iv`. -/
def runLoopHoistedBce
    (step : ArrHeap → Nat → ArrHeap)
    (dataPtr base : BitVec 64) :
    Nat → BitVec 64 → ArrHeap → List (BitVec 64)
  | 0, _, _ => []
  | n + 1, iv, h =>
    let v := uncheckedHoistedFlatLoad h dataPtr (base + iv)
    v :: runLoopHoistedBce (fun h' k => step h' (k + 1)) dataPtr base n (iv + 1#64) (step h 0)

/-- **Theorem 3c (`unsigned_affine_preheader_bce_loop_sound`)**:
    End-to-end Wave O4 Pillar 2 composition theorem combining Part 1 (fused
    1-word `arr[i] else #outOfBounds -> d`), Part 2 (read-only header hoisting),
    and Part 3 (overflow-free unsigned affine preheader BCE):
    For any valid flat array `a` (`len < 2^63`), any read-only loop `step`
    (`HeaderInvariant arrPtr step`), and any `base, bound, iv0` passing
    `unsignedAffinePreheaderGuard base bound iv0 a.len`, running the full
    `n = bound.toNat - iv0.toNat` unit-step iterations with ZERO header reloads,
    ZERO bounds checks, and ZERO `#outOfBounds` tag checks produces the EXACT
    same result list as the unoptimized checked `arr[base + iv] else #outOfBounds -> d` loop! -/
theorem unsigned_affine_preheader_bce_loop_sound
    (step : ArrHeap → Nat → ArrHeap)
    (arrPtr base bound iv0 tOob d : BitVec 64)
    (h0 : ArrHeap) (a : ArrObj)
    (hObj0 : h0.objs arrPtr = some a)
    (hFlat : (a.metaWord &&& FLAT_META_BIT) ≠ 0#64)
    (hLenSigned : a.len.toNat < 2 ^ 63)
    (hInv : HeaderInvariant arrPtr step)
    (hGuard : unsignedAffinePreheaderGuard base bound iv0 a.len = true) :
    let n := bound.toNat - iv0.toNat
    runLoopHoistedBce step a.dataPtr base n iv0 h0 =
      runLoopUnhoisted step (fun k => base + (iv0 + BitVec.ofNat 64 k)) arrPtr tOob d n h0 := by
  obtain ⟨hBase, hBound, hIv0⟩ := unsignedAffinePreheaderGuard_nat base bound iv0 a.len hGuard
  -- Prove generalized induction for any remaining count `m` with `iv.toNat + m ≤ bound.toNat`.
  suffices hGen :
      ∀ (m : Nat) (iv : BitVec 64) (h : ArrHeap) (st : ArrHeap → Nat → ArrHeap),
        h.objs arrPtr = some a →
        HeaderInvariant arrPtr st →
        iv.toNat + m ≤ bound.toNat →
        runLoopHoistedBce st a.dataPtr base m iv h =
          runLoopUnhoisted st (fun k => base + (iv + BitVec.ofNat 64 k)) arrPtr tOob d m h by
    exact hGen (bound.toNat - iv0.toNat) iv0 h0 step hObj0 hInv (by omega)
  intro m
  induction m with
  | zero =>
    intro iv h st _ _ _
    rfl
  | succ m ih =>
    intro iv h st hObj hStInv hRem
    simp only [runLoopHoistedBce, runLoopUnhoisted]
    have hIvUle : BitVec.ule iv bound = true := by
      simp only [BitVec.ule, decide_eq_true_eq]
      omega
    have hGuardIv : unsignedAffinePreheaderGuard base bound iv a.len = true := by
      unfold unsignedAffinePreheaderGuard
      simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq]
      have hSubNat : (a.len - base).toNat = a.len.toNat - base.toNat := by
        rw [BitVec.toNat_sub]
        have hLt : a.len.toNat < 2 ^ 64 := a.len.isLt
        omega
      refine ⟨⟨hBase, ?_⟩, by omega⟩
      omega
    have hStep0 :=
      unsigned_affine_preheader_bce_step_sound h arrPtr a base bound iv tOob d 0
        hObj hFlat hLenSigned hGuardIv (by omega)
    have hHead : uncheckedHoistedFlatLoad h a.dataPtr (base + iv) =
        fusedOneWordArrElse h arrPtr (base + (iv + BitVec.ofNat 64 0)) tOob d := by
      have hZ : iv + BitVec.ofNat 64 0 = iv := by simp
      simpa [hZ] using hStep0.2.2.2.2.2.symm
    rw [hHead]
    congr 1
    have hObj1 : (st h 0).objs arrPtr = some a := by
      rw [hStInv h 0, hObj]
    have hStInv1 : HeaderInvariant arrPtr (fun h' k => st h' (k + 1)) := by
      intro h' k
      exact hStInv h' (k + 1)
    have hIvSuccNat : (iv + 1#64).toNat = iv.toNat + 1 := by
      rw [BitVec.toNat_add]
      have hOne : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [hOne]
      exact Nat.mod_eq_of_lt (by omega)
    have hTail := ih (iv + 1#64) (st h 0) (fun h' k => st h' (k + 1)) hObj1 hStInv1 (by omega)
    have hIdxEq : (fun k => base + (iv + 1#64 + BitVec.ofNat 64 k)) =
                  (fun k => base + (iv + BitVec.ofNat 64 (k + 1))) := by
      funext k
      congr 1
      have h1 : BitVec.ofNat 64 (k + 1) = 1#64 + BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm]
      rw [h1, BitVec.add_assoc]
    rw [hIdxEq] at hTail
    exact hTail


/-! ============================================================================
    Negative Controls 2 & 3 (Bounds-Check Elimination Counterexamples)
    ============================================================================ -/

/-- **Negative Control 2 (`neg_le_off_by_one_bound_unsound`)**:
    Even when `unsignedAffinePreheaderGuard base bound iv0 len = true` holds
    (`len = 4`, `base = 1`, `bound = 3`, `iv0 = 0`), replacing the strict loop
    condition `iv <u bound` with non-strict `iv <=u bound` admits the off-by-one
    iteration `iv = 3`:
    - `BitVec.ule iv bound = true` (`3 <=u 3`),
    - `base + iv = 4 = len`, which is OUT OF BOUNDS (`BitVec.ult 4 4 = false`),
    - `s1ArrGetChecked` returns `#outOfBounds` (`7#64`),
    - `fusedOneWordArrElse` returns default `999#64`,
    - `uncheckedHoistedFlatLoad` reads garbage `4242#64` past the buffer end!
    Proves strict `<u` (NOT `<=u`) is strictly REQUIRED! -/
theorem neg_le_off_by_one_bound_unsound :
    let arrP : BitVec 64 := 16#64
    let tOob : BitVec 64 := 7#64
    let dVal : BitVec 64 := 999#64
    let len  : BitVec 64 := 4#64
    let base : BitVec 64 := 1#64
    let bnd  : BitVec 64 := 3#64
    let iv0  : BitVec 64 := 0#64
    let iv   : BitVec 64 := 3#64
    let mem  : Nat → BitVec 64 := fun i => if i < 4 then BitVec.ofNat 64 (i + 10) else 4242#64
    let a    : ArrObj := { metaWord := FLAT_META_BIT, len := len, dataPtr := 100#64, elems := mem }
    let h    : ArrHeap := {
      objs := fun p => if p == arrP then some a else none,
      bufs := fun _ => mem,
      null_unmapped := by decide,
      flat_buf_coherent := by
        intro p obj hObj _ i _
        by_cases hp : (p == arrP) = true
        · simp only [hp, ↓reduceIte, Option.some.injEq] at hObj
          subst hObj; rfl
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hObj
          cases hObj
    }
    unsignedAffinePreheaderGuard base bnd iv0 len = true ∧
    BitVec.ule iv bnd = true ∧
    BitVec.ult (base + iv) len = false ∧
    (s1ArrGetChecked h arrP (base + iv) tOob).tag = tOob ∧
    fusedOneWordArrElse h arrP (base + iv) tOob dVal = dVal ∧
    uncheckedHoistedFlatLoad h a.dataPtr (base + iv) = 4242#64 ∧
    fusedOneWordArrElse h arrP (base + iv) tOob dVal ≠
      uncheckedHoistedFlatLoad h a.dataPtr (base + iv) := by
  decide

/-- **Negative Control 3 (`neg_wrapped_signed_base_add_without_ule_unsound`)**:
    If `base <=u len` is omitted from the preheader guard, then for `len = 10`,
    `base = 2^63 - 2` (positive signed `i64`!), `bound = 4`, `iv0 = 0`, `iv = 2`:
    - `len - base` wraps unsigned (`2^63 + 12`), so `BitVec.ule bound (len - base) = true`
      FALSELY PASSES!
    - `BitVec.ule iv0 bound = true` and `BitVec.ult iv bound = true` PASS!
    - Even a naive wrapped signed check `(base + bound).toInt ≤ len.toInt`
      (`-9223372036854775806 ≤ 10`) FALSELY PASSES!
    - Yet `BitVec.ule base len = false`, `(base + iv).toInt = -2^63 < 0` (signed
      overflow wrap!), `BitVec.ult (base + iv) len = false`, `s1ArrGetChecked`
      returns `#outOfBounds`, and `fusedOneWordArrElse` (`999#64`) diverges from
      `uncheckedHoistedFlatLoad` (`7777#64`)!
    Proves `base <=u len` is strictly REQUIRED! -/
theorem neg_wrapped_signed_base_add_without_ule_unsound :
    let arrP : BitVec 64 := 16#64
    let tOob : BitVec 64 := 7#64
    let dVal : BitVec 64 := 999#64
    let len  : BitVec 64 := 10#64
    let base : BitVec 64 := BitVec.ofInt 64 (2 ^ 63 - 2)
    let bnd  : BitVec 64 := 4#64
    let iv0  : BitVec 64 := 0#64
    let iv   : BitVec 64 := 2#64
    let mem  : Nat → BitVec 64 := fun i => if i < 10 then BitVec.ofNat 64 (i + 1) else 7777#64
    let a    : ArrObj := { metaWord := FLAT_META_BIT, len := len, dataPtr := 100#64, elems := mem }
    let h    : ArrHeap := {
      objs := fun p => if p == arrP then some a else none,
      bufs := fun _ => mem,
      null_unmapped := by decide,
      flat_buf_coherent := by
        intro p obj hObj _ i _
        by_cases hp : (p == arrP) = true
        · simp only [hp, ↓reduceIte, Option.some.injEq] at hObj
          subst hObj; rfl
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hObj
          cases hObj
    }
    BitVec.ule base len = false ∧
    unsignedAffinePreheaderGuard base bnd iv0 len = false ∧
    BitVec.ule bnd (len - base) = true ∧
    BitVec.ule iv0 bnd = true ∧
    BitVec.ult iv bnd = true ∧
    0 ≤ base.toInt ∧
    (base + bnd).toInt ≤ len.toInt ∧
    (base + iv).toInt < 0 ∧
    BitVec.ult (base + iv) len = false ∧
    (s1ArrGetChecked h arrP (base + iv) tOob).tag = tOob ∧
    fusedOneWordArrElse h arrP (base + iv) tOob dVal = dVal ∧
    uncheckedHoistedFlatLoad h a.dataPtr (base + iv) = 7777#64 ∧
    fusedOneWordArrElse h arrP (base + iv) tOob dVal ≠
      uncheckedHoistedFlatLoad h a.dataPtr (base + iv) := by
  decide


/-! ============================================================================
    Zero-Trust Axiom Verification Guards (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.ArrElseHoistBceSound.flat_arr_get_checked_fast_slow_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrElseHoistBceSound.flat_arr_get_checked_fast_slow_equiv

/--
info: 'ZedVerify.ArrElseHoistBceSound.post_fast_path_oob_tag_thread_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrElseHoistBceSound.post_fast_path_oob_tag_thread_sound

/--
info: 'ZedVerify.ArrElseHoistBceSound.fused_one_word_arr_else_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrElseHoistBceSound.fused_one_word_arr_else_sound

/--
info: 'ZedVerify.ArrElseHoistBceSound.preheader_diamond_null_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrElseHoistBceSound.preheader_diamond_null_safe

/--
info: 'ZedVerify.ArrElseHoistBceSound.readonly_header_hoist_loop_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrElseHoistBceSound.readonly_header_hoist_loop_sound

/--
info: 'ZedVerify.ArrElseHoistBceSound.neg_mutated_arr_in_loop_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrElseHoistBceSound.neg_mutated_arr_in_loop_unsound

/--
info: 'ZedVerify.ArrElseHoistBceSound.unsigned_preheader_rejects_negative_inputs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrElseHoistBceSound.unsigned_preheader_rejects_negative_inputs

/--
info: 'ZedVerify.ArrElseHoistBceSound.unsigned_affine_preheader_bce_step_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrElseHoistBceSound.unsigned_affine_preheader_bce_step_sound

/--
info: 'ZedVerify.ArrElseHoistBceSound.unsigned_affine_preheader_bce_loop_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrElseHoistBceSound.unsigned_affine_preheader_bce_loop_sound

/--
info: 'ZedVerify.ArrElseHoistBceSound.neg_le_off_by_one_bound_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrElseHoistBceSound.neg_le_off_by_one_bound_unsound

/--
info: 'ZedVerify.ArrElseHoistBceSound.neg_wrapped_signed_base_add_without_ule_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrElseHoistBceSound.neg_wrapped_signed_base_add_without_ule_unsound

end ZedVerify.ArrElseHoistBceSound
