/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Multi-Field `with` (`s1_box_set`) RC/BigInt Fusion & String/Bytes LICM+BCE Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/WithStrOptSound.lean

  Complete zero-trust formal proofs covering two compiler optimization pillars plus
  six explicit fail-closed negative-control counterexample theorems:

    Part 1 — Multi-Field `with` (`s1_box_set`) RC/BigInt Fusion & Raw-Store Replacement
      - Positive:
          * `dropElem_fixnum_noop`
          * `s1_box_set_unique_preserves_rc1`
          * `s1_box_set_same_field_dse_unique_sound`
          * `s1_box_set_same_field_dse_any_rc_sound`
          * `fresh_alloc_raw_store_sound`
          * `fresh_alloc_diff_field_raw_store_sound`
          * `fresh_alloc_chain_raw_store_sound`
          * `prior_fixnum_overwrite_raw_store_sound`
          * `multi_field_with_fixnum_slot_raw_store_sound`
      - Negative Controls:
          * `neg_raw_store_opaque_rc_slot_leaks`
          * `neg_raw_store_opaque_bigint_slot_leaks`
          * `neg_dse_checked_bigint_leaks`

    Part 2 — Immutable `S1Str`/`S1Bytes` `[h + 0]` Length LICM & Body-Dominated `iv <u len` BCE
      - Positive:
          * `imm_str_len_invariant_step`
          * `imm_bytes_len_invariant_step`
          * `imm_handle_len_invariant_steps`
          * `imm_str_bytes_licm_hoist_sound`
          * `body_dominated_ult_bce_sound`
          * `bitvec64_iv_step_no_wrap`
          * `imm_str_bytes_loop_licm_bce_sound`
      - Negative Controls:
          * `neg_header_block_bce_unsound_at_iv_eq_len`
          * `neg_null_handle_hoist_unsound`
          * `neg_mut_buf_len_hoist_unsound`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/WithStrOptSound.lean
-/

namespace ZedVerify.WithStrOptSound

/-! ============================================================================
    Part 1: Reference-Counted Heap Box Model (`Box { rc, rcMask, slots }`)
            with BigInt-Tagged Scalar Drop (`dropElem`) & `s1_box_set` Fusion
    ============================================================================ -/

/-- Heap object identifier. -/
abbrev ObjId := Nat

/-- Runtime word stored in a box slot, matching `zed/selfhost/stage1_driver/rt_shim.c`:
    - `fixnum n`: unboxed scalar (small int, `f64` bits, bool, or zero-init word `0`) —
      neither an RC heap pointer nor a heap-allocated BigInt.
    - `rcPtr id`: reference-counted heap object pointer (governed by `rcMask` bit = 1).
    - `bigInt id`: heap-allocated `S1BigInt` produced by `IR_INT_CHECKED` overflow
      (governed by `s1_int_drop` / `s1_int_dup` when `g_s1_bigint_active != 0`). -/
inductive SlotVal where
  | fixnum (n : Int)
  | rcPtr (id : ObjId)
  | bigInt (id : ObjId)
  deriving DecidableEq, Repr

/-- Extract bit `f` from a 64-bit-style `rcMask` bitmask (`(rcMask >>> f) &&& 1 == 1`). -/
def maskBit (rcMask f : Nat) : Bool :=
  ((rcMask >>> f) &&& 1) == 1

/-- Perceus heap box: reference count `rc`, pointer bitmask `rcMask`, and payload `slots`. -/
structure Box where
  rc     : Nat
  rcMask : Nat
  slots  : Array SlotVal
  deriving DecidableEq, Repr

/-- Runtime heap state:
    - `boxes`: map from box `ObjId` to `Box` (`rc = 0` means freed/unallocated).
    - `childRc`: reference count map for child RC objects and heap-allocated `S1BigInt`s.
    - `bigintActive`: models runtime global `g_s1_bigint_active != 0`. -/
structure Heap where
  boxes        : ObjId → Box
  childRc      : ObjId → Nat
  bigintActive : Bool

/-- Update a single box in the heap. -/
def setBox (h : Heap) (bid : ObjId) (b : Box) : Heap :=
  { h with boxes := fun x => if x == bid then b else h.boxes x }

/-- Update a single child/BigInt refcount in the heap. -/
def setChildRc (h : Heap) (cid : ObjId) (newRc : Nat) : Heap :=
  { h with childRc := fun x => if x == cid then newRc else h.childRc x }

/-- Update a single slot `f` of box `bid` (in bounds). -/
def setBoxSlot (h : Heap) (bid : ObjId) (f : Nat) (v : SlotVal) : Heap :=
  let b := h.boxes bid
  setBox h bid { b with slots := b.slots.setIfInBounds f v }

/-- Exact model of `s1_drop_elem(v, is_rc)` in `rt_shim.c`:
    - If `isRc = true`: drops `rcPtr id` (`childRc id - 1`); no-op on `fixnum` / `bigInt`.
    - If `isRc = false` and `h.bigintActive = true`: drops `bigInt id` (`childRc id - 1`);
      no-op on `fixnum` / `rcPtr`.
    - If `isRc = false` and `h.bigintActive = false`: no-op. -/
def dropElem (h : Heap) (v : SlotVal) (isRc : Bool) : Heap :=
  if isRc then
    match v with
    | .rcPtr cid => setChildRc h cid (h.childRc cid - 1)
    | _ => h
  else if h.bigintActive then
    match v with
    | .bigInt cid => setChildRc h cid (h.childRc cid - 1)
    | _ => h
  else
    h

/-- Exact model of `s1_dup_elem(v, is_rc)` in `rt_shim.c`:
    - If `isRc = true`: increments `childRc cid` for `rcPtr cid`.
    - If `isRc = false` and `h.bigintActive = true`: increments `childRc cid` for `bigInt cid`.
    - Otherwise no-op. -/
def dupElem (h : Heap) (v : SlotVal) (isRc : Bool) : Heap :=
  if isRc then
    match v with
    | .rcPtr cid => setChildRc h cid (h.childRc cid + 1)
    | _ => h
  else if h.bigintActive then
    match v with
    | .bigInt cid => setChildRc h cid (h.childRc cid + 1)
    | _ => h
  else
    h

/-- Dup every slot `k ≠ skipPos` in a box's slot list (used by CoW clone path of `s1_box_set`). -/
def dupOtherSlotsAux (h : Heap) (rcMask skipPos idx : Nat) : List SlotVal → Heap
  | [] => h
  | v :: vs =>
      let h1 := if idx == skipPos then h else dupElem h v (maskBit rcMask idx)
      dupOtherSlotsAux h1 rcMask skipPos (idx + 1) vs

/-- Model of `s1_box_alloc(nw, rcMask)`: allocates a fresh unique (`rc = 1`) zero-initialized
    box at `bid` with `nw` slots set to `.fixnum 0`. -/
def s1BoxAlloc (h : Heap) (bid : ObjId) (nw rcMask : Nat) : Heap :=
  setBox h bid { rc := 1, rcMask := rcMask, slots := Array.replicate nw (.fixnum 0) }

/-- Exact model of `s1_box_set(src_ptr, nw, fpos, val_w)` in `rt_shim.c`:
    - Out-of-bounds `fpos ≥ slots.size`: returns `(bid, h)` unchanged.
    - Unique fast path (`rc == 1`): overwrites slot `fpos` in place with `val`, calls
      `dropElem old (maskBit rcMask fpos)`, and returns `bid`.
    - Shared CoW slow path (`rc ≠ 1`): allocates `cloneId` with `rc = 1`, copies slots
      with `fpos := val`, dups every slot `k ≠ fpos`, decrements `bid.rc`, and returns `cloneId`. -/
def s1BoxSet (h : Heap) (bid : ObjId) (fpos : Nat) (val : SlotVal) (cloneId : ObjId) :
    ObjId × Heap :=
  let b := h.boxes bid
  if fpos < b.slots.size then
    if b.rc == 1 then
      let old := b.slots.getD fpos (.fixnum 0)
      let h1 := setBoxSlot h bid fpos val
      let h2 := dropElem h1 old (maskBit b.rcMask fpos)
      (bid, h2)
    else
      let newSlots := b.slots.setIfInBounds fpos val
      let h1 := dupOtherSlotsAux h b.rcMask fpos 0 b.slots.toList
      let h2 := setBox h1 bid { b with rc := b.rc - 1 }
      let h3 := setBox h2 cloneId { rc := 1, rcMask := b.rcMask, slots := newSlots }
      (cloneId, h3)
  else
    (bid, h)

/-- Model of raw `IR_STORE_I64 [bid + fpos*8], val`:
    directly overwrites slot `fpos` of box `bid` with zero RC traffic (no `dropElem`,
    no `rc == 1` check, no CoW clone). -/
def rawStoreI64 (h : Heap) (bid : ObjId) (fpos : Nat) (val : SlotVal) : Heap :=
  setBoxSlot h bid fpos val

/-- Helper: overwriting the same index twice in an `Array` collapses to the second write. -/
theorem array_setIfInBounds_same (a : Array SlotVal) (f : Nat) (v1 v2 : SlotVal) :
    (a.setIfInBounds f v1).setIfInBounds f v2 = a.setIfInBounds f v2 := by
  by_cases hf : f < a.size
  · apply Array.ext
    · simp [Array.setIfInBounds, hf]
    · intro i hi1 hi2
      by_cases hi : i = f
      · subst hi
        simp [Array.setIfInBounds, hf]
      · simp [Array.setIfInBounds, hf]
  · simp [Array.setIfInBounds, hf]

/-- Helper: `setBoxSlot` on the same `(bid, f)` twice collapses to the second write. -/
theorem setBoxSlot_same (h : Heap) (bid : ObjId) (f : Nat) (v1 v2 : SlotVal) :
    setBoxSlot (setBoxSlot h bid f v1) bid f v2 = setBoxSlot h bid f v2 := by
  cases h with
  | mk boxes childRc bi =>
      simp only [setBoxSlot, setBox, beq_self_eq_true, ↓reduceIte, array_setIfInBounds_same]
      congr 1
      funext x
      by_cases hx : x = bid
      · subst hx; simp
      · have hNe : (x == bid) = false := beq_false_of_ne hx
        simp [hNe]

/-- Helper: `dropElem` never modifies `boxes` or `bigintActive`. -/
theorem dropElem_boxes (h : Heap) (v : SlotVal) (isRc : Bool) :
    (dropElem h v isRc).boxes = h.boxes := by
  unfold dropElem
  split
  · cases v <;> rfl
  · split
    · cases v <;> rfl
    · rfl

/-- Helper: `dropElem` commutes with `setBoxSlot`. -/
theorem setBoxSlot_dropElem_comm (h : Heap) (bid : ObjId) (f : Nat) (v old : SlotVal)
    (isRc : Bool) :
    setBoxSlot (dropElem h old isRc) bid f v = dropElem (setBoxSlot h bid f v) old isRc := by
  cases h with
  | mk boxes childRc bi =>
      cases isRc <;> cases bi <;> cases old <;> rfl

/-- **Theorem 1a (`dropElem_fixnum_noop`)**:
    `dropElem` on any fixnum scalar `.fixnum n` is an exact heap identity regardless of
    the slot's `rcMask` bit or whether `g_s1_bigint_active` is enabled. -/
theorem dropElem_fixnum_noop (h : Heap) (n : Int) (isRc : Bool) :
    dropElem h (.fixnum n) isRc = h := by
  unfold dropElem
  split
  · rfl
  · split <;> rfl

/--
info: 'ZedVerify.WithStrOptSound.dropElem_fixnum_noop' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.dropElem_fixnum_noop

/-- **Theorem 1b (`s1_box_set_unique_preserves_rc1`)**:
    On a unique box (`rc = 1`), `s1BoxSet` updates in place, returns the exact same `bid`,
    preserves `rc = 1`, `rcMask`, and `slots.size`, and stores `val` at slot `fpos`. -/
theorem s1_box_set_unique_preserves_rc1
    (h : Heap) (bid : ObjId) (fpos : Nat) (val : SlotVal) (cloneId : ObjId)
    (hUnique : (h.boxes bid).rc = 1)
    (hBound : fpos < (h.boxes bid).slots.size) :
    let (resId, h') := s1BoxSet h bid fpos val cloneId
    resId = bid ∧
    (h'.boxes bid).rc = 1 ∧
    (h'.boxes bid).rcMask = (h.boxes bid).rcMask ∧
    (h'.boxes bid).slots.size = (h.boxes bid).slots.size ∧
    (h'.boxes bid).slots.getD fpos (.fixnum 0) = val := by
  simp only [s1BoxSet, hBound, ↓reduceIte, hUnique, beq_self_eq_true]
  rw [dropElem_boxes]
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩
  · simp [setBoxSlot, setBox, hUnique]
  · simp [setBoxSlot, setBox]
  · simp [setBoxSlot, setBox, Array.setIfInBounds, hBound]
  · simp [setBoxSlot, setBox, Array.setIfInBounds, hBound, Array.getD]

/--
info: 'ZedVerify.WithStrOptSound.s1_box_set_unique_preserves_rc1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.s1_box_set_unique_preserves_rc1

/-- **Theorem 1c (`s1_box_set_same_field_dse_unique_sound`)**:
    Same-field dead-store elimination (`f1 == f2`) on a unique box (`rc = 1`):
    When `v1 = .fixnum n` (non-RC, non-BigInt scalar), eliding the first `s1_box_set(bid, f, v1)`
    before `s1_box_set(res1, f, v2)` produces the EXACT same returned pointer, box refcounts,
    child/BigInt refcounts, and slot contents as executing both calls. -/
theorem s1_box_set_same_field_dse_unique_sound
    (h : Heap) (bid : ObjId) (f : Nat) (n : Int) (v2 : SlotVal) (c1 c2 : ObjId)
    (hUnique : (h.boxes bid).rc = 1)
    (hBound : f < (h.boxes bid).slots.size) :
    let (r1, h1) := s1BoxSet h bid f (.fixnum n) c1
    let (r2, h2) := s1BoxSet h1 r1 f v2 c2
    (r2, h2) = s1BoxSet h bid f v2 c2 := by
  simp only [s1BoxSet, hBound, ↓reduceIte, hUnique, beq_self_eq_true]
  have hBoxes : (dropElem (setBoxSlot h bid f (.fixnum n))
      ((h.boxes bid).slots.getD f (.fixnum 0)) (maskBit (h.boxes bid).rcMask f)).boxes =
      (setBoxSlot h bid f (.fixnum n)).boxes := dropElem_boxes _ _ _
  have hSize : ((setBoxSlot h bid f (.fixnum n)).boxes bid).slots.size =
      (h.boxes bid).slots.size := by
    simp [setBoxSlot, setBox, Array.setIfInBounds, hBound]
  have hRc : ((setBoxSlot h bid f (.fixnum n)).boxes bid).rc = 1 := by
    simp [setBoxSlot, setBox, hUnique]
  have hGet : ((setBoxSlot h bid f (.fixnum n)).boxes bid).slots.getD f (.fixnum 0) = .fixnum n := by
    simp [setBoxSlot, setBox, Array.setIfInBounds, hBound, Array.getD]
  rw [hBoxes, hSize, hRc, hGet]
  simp only [hBound, ↓reduceIte, beq_self_eq_true, dropElem_fixnum_noop]
  rw [setBoxSlot_dropElem_comm, setBoxSlot_same]

/--
info: 'ZedVerify.WithStrOptSound.s1_box_set_same_field_dse_unique_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.s1_box_set_same_field_dse_unique_sound

/-- **Theorem 1d (`s1_box_set_same_field_dse_any_rc_sound`)**:
    Same-field dead-store elimination (`f1 == f2`) holds for ANY box refcount (`rc = 1` OR
    shared `rc > 1` CoW clone!) whenever `v1 = .fixnum n`: the first `s1_box_set` always
    yields a unique box (`rc = 1`) holding `.fixnum n` at slot `f`, so the second `s1_box_set`
    overwrites `f` in place and drops `.fixnum n` (a no-op), producing the exact same heap
    and pointer as a single `s1_box_set(bid, f, v2, c1)`. -/
theorem s1_box_set_same_field_dse_any_rc_sound
    (h : Heap) (bid : ObjId) (f : Nat) (n : Int) (v2 : SlotVal) (c1 c2 : ObjId)
    (hBound : f < (h.boxes bid).slots.size) :
    let (r1, h1) := s1BoxSet h bid f (.fixnum n) c1
    let (r2, h2) := s1BoxSet h1 r1 f v2 c2
    (r2, h2) = s1BoxSet h bid f v2 c1 := by
  by_cases hUnique : (h.boxes bid).rc = 1
  · have hEq := s1_box_set_same_field_dse_unique_sound h bid f n v2 c1 c2 hUnique hBound
    have hCloneIrrel : s1BoxSet h bid f v2 c2 = s1BoxSet h bid f v2 c1 := by
      simp [s1BoxSet, hBound, hUnique]
    simpa [hCloneIrrel] using hEq
  · have hRcFalse : ((h.boxes bid).rc == 1) = false := beq_false_of_ne hUnique
    simp only [s1BoxSet, hBound, ↓reduceIte, hRcFalse, Bool.false_eq_true]
    have hSizeClone :
        ((setBox (setBox (dupOtherSlotsAux h (h.boxes bid).rcMask f 0 (h.boxes bid).slots.toList)
            bid { (h.boxes bid) with rc := (h.boxes bid).rc - 1 })
          c1 { rc := 1, rcMask := (h.boxes bid).rcMask,
               slots := (h.boxes bid).slots.setIfInBounds f (.fixnum n) }).boxes c1).slots.size =
        (h.boxes bid).slots.size := by
      simp [setBox, Array.setIfInBounds, hBound]
    have hRcClone :
        ((setBox (setBox (dupOtherSlotsAux h (h.boxes bid).rcMask f 0 (h.boxes bid).slots.toList)
            bid { (h.boxes bid) with rc := (h.boxes bid).rc - 1 })
          c1 { rc := 1, rcMask := (h.boxes bid).rcMask,
               slots := (h.boxes bid).slots.setIfInBounds f (.fixnum n) }).boxes c1).rc = 1 := by
      simp [setBox]
    have hGetClone :
        ((setBox (setBox (dupOtherSlotsAux h (h.boxes bid).rcMask f 0 (h.boxes bid).slots.toList)
            bid { (h.boxes bid) with rc := (h.boxes bid).rc - 1 })
          c1 { rc := 1, rcMask := (h.boxes bid).rcMask,
               slots := (h.boxes bid).slots.setIfInBounds f (.fixnum n) }).boxes c1).slots.getD
          f (.fixnum 0) = .fixnum n := by
      simp [setBox, Array.setIfInBounds, hBound, Array.getD]
    rw [hSizeClone, hRcClone, hGetClone]
    simp only [hBound, ↓reduceIte, beq_self_eq_true, dropElem_fixnum_noop]
    congr 1
    simp only [setBoxSlot, setBox, beq_self_eq_true, ↓reduceIte, array_setIfInBounds_same]
    congr 1
    funext x
    by_cases hx : x = c1
    · subst hx; simp
    · have hNe : (x == c1) = false := beq_false_of_ne hx
      simp [hNe]

/--
info: 'ZedVerify.WithStrOptSound.s1_box_set_same_field_dse_any_rc_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.s1_box_set_same_field_dse_any_rc_sound

/-- **Theorem 1e (`fresh_alloc_raw_store_sound`)**:
    On a freshly allocated zeroed box `h1 := s1BoxAlloc h bid nw rcMask`, replacing
    `s1_box_set(bid, f, v)` with raw `IR_STORE_I64` (`rawStoreI64 h1 bid f v`) preserves
    exact heap state, exact RC counts, and zero leaks (for any `f < nw`, in particular
    when `maskBit rcMask f = false`). -/
theorem fresh_alloc_raw_store_sound
    (h : Heap) (bid : ObjId) (nw rcMask f : Nat) (v : SlotVal) (cloneId : ObjId)
    (hf : f < nw) (_hMaskZero : maskBit rcMask f = false) :
    let h1 := s1BoxAlloc h bid nw rcMask
    s1BoxSet h1 bid f v cloneId = (bid, rawStoreI64 h1 bid f v) := by
  have hSize : ((s1BoxAlloc h bid nw rcMask).boxes bid).slots.size = nw := by
    simp [s1BoxAlloc, setBox]
  have hRc : ((s1BoxAlloc h bid nw rcMask).boxes bid).rc = 1 := by
    simp [s1BoxAlloc, setBox]
  have hOld : ((s1BoxAlloc h bid nw rcMask).boxes bid).slots.getD f (.fixnum 0) = .fixnum 0 := by
    simp [s1BoxAlloc, setBox, Array.getD, hf]
  simp only [s1BoxSet, hSize, hf, ↓reduceIte, hRc, beq_self_eq_true, hOld,
             dropElem_fixnum_noop, rawStoreI64]

/--
info: 'ZedVerify.WithStrOptSound.fresh_alloc_raw_store_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.fresh_alloc_raw_store_sound

/-- Helper: writing slot `f1` does not disturb slot `f2` when `f1 ≠ f2`. -/
theorem setBoxSlot_getD_ne
    (h : Heap) (bid : ObjId) (f1 f2 : Nat) (v1 : SlotVal)
    (hNe : f1 ≠ f2) (hf2 : f2 < (h.boxes bid).slots.size) :
    ((setBoxSlot h bid f1 v1).boxes bid).slots.getD f2 (.fixnum 0) =
    (h.boxes bid).slots.getD f2 (.fixnum 0) := by
  by_cases hf1 : f1 < (h.boxes bid).slots.size
  · simp [setBoxSlot, setBox, Array.setIfInBounds, hf1, hf2, Array.getD, hNe]
  · simp [setBoxSlot, setBox, Array.setIfInBounds, hf1]

/-- **Theorem 1f (`fresh_alloc_diff_field_raw_store_sound`)**:
    In a two-field `with` chain (`f1 ≠ f2`) rooted at a fresh zeroed `s1_box_alloc(nw, rcMask)`
    with `maskBit rcMask f2 = false`, after writing `f1` (via `s1_box_set` or `rawStoreI64`),
    replacing the second `s1_box_set(bid, f2, v2)` with `rawStoreI64` produces the EXACT
    same returned pointer and heap state (exact RC counts, zero leaks). -/
theorem fresh_alloc_diff_field_raw_store_sound
    (h : Heap) (bid : ObjId) (nw rcMask f1 f2 : Nat) (v1 v2 : SlotVal) (c1 c2 : ObjId)
    (hf1 : f1 < nw) (hf2 : f2 < nw) (hNe : f1 ≠ f2)
    (_hMaskZero : maskBit rcMask f2 = false) :
    let h0 := s1BoxAlloc h bid nw rcMask
    let (r1, h1) := s1BoxSet h0 bid f1 v1 c1
    s1BoxSet h1 r1 f2 v2 c2 = (bid, rawStoreI64 h1 bid f2 v2) := by
  have hSize0 : ((s1BoxAlloc h bid nw rcMask).boxes bid).slots.size = nw := by
    simp [s1BoxAlloc, setBox]
  have hRc0 : ((s1BoxAlloc h bid nw rcMask).boxes bid).rc = 1 := by
    simp [s1BoxAlloc, setBox]
  have hOld1 : ((s1BoxAlloc h bid nw rcMask).boxes bid).slots.getD f1 (.fixnum 0) = .fixnum 0 := by
    simp [s1BoxAlloc, setBox, Array.getD, hf1]
  have hOld2 : ((s1BoxAlloc h bid nw rcMask).boxes bid).slots.getD f2 (.fixnum 0) = .fixnum 0 := by
    simp [s1BoxAlloc, setBox, Array.getD, hf2]
  simp only [s1BoxSet, hSize0, hf1, ↓reduceIte, hRc0, beq_self_eq_true, hOld1,
             dropElem_fixnum_noop]
  have hSize1 : ((setBoxSlot (s1BoxAlloc h bid nw rcMask) bid f1 v1).boxes bid).slots.size = nw := by
    simp [setBoxSlot, setBox, s1BoxAlloc, Array.setIfInBounds, hf1]
  have hRc1 : ((setBoxSlot (s1BoxAlloc h bid nw rcMask) bid f1 v1).boxes bid).rc = 1 := by
    simp [setBoxSlot, setBox, s1BoxAlloc]
  have hSlot2 : ((setBoxSlot (s1BoxAlloc h bid nw rcMask) bid f1 v1).boxes bid).slots.getD
      f2 (.fixnum 0) = .fixnum 0 := by
    have h := setBoxSlot_getD_ne (s1BoxAlloc h bid nw rcMask) bid f1 f2 v1 hNe (by omega)
    rw [h, hOld2]
  simp only [hSize1, hf2, ↓reduceIte, hRc1, beq_self_eq_true, hSlot2,
             dropElem_fixnum_noop, rawStoreI64]

/--
info: 'ZedVerify.WithStrOptSound.fresh_alloc_diff_field_raw_store_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.fresh_alloc_diff_field_raw_store_sound

/-- Execute a chain of `(fpos, val)` updates using `s1BoxSet`. -/
def execBoxSetChain (h : Heap) (bid : ObjId) : List (Nat × SlotVal) → ObjId × Heap
  | [] => (bid, h)
  | (f, v) :: rest =>
      let (r1, h1) := s1BoxSet h bid f v bid
      execBoxSetChain h1 r1 rest

/-- Execute a chain of `(fpos, val)` updates using fused `rawStoreI64`. -/
def execRawStoreChain (h : Heap) (bid : ObjId) : List (Nat × SlotVal) → ObjId × Heap
  | [] => (bid, h)
  | (f, v) :: rest =>
      execRawStoreChain (rawStoreI64 h bid f v) bid rest

/-- Predicate: every field in `updates` is in bounds `< nw`, fields are pairwise distinct,
    and every slot referenced by `updates` currently holds `.fixnum _` in box `bid`. -/
def allTargetSlotsFixnum (h : Heap) (bid : ObjId) : List (Nat × SlotVal) → Prop
  | [] => True
  | (f, _) :: rest =>
      f < (h.boxes bid).slots.size ∧
      (∃ n : Int, (h.boxes bid).slots.getD f (.fixnum 0) = .fixnum n) ∧
      (∀ p ∈ rest, p.1 ≠ f) ∧
      allTargetSlotsFixnum h bid rest

/-- Helper: `rawStoreI64` preserves `allTargetSlotsFixnum` for the remaining distinct fields. -/
theorem rawStoreI64_preserves_target_fixnums
    (h : Heap) (bid : ObjId) (f : Nat) (v : SlotVal) (rest : List (Nat × SlotVal))
    (hf : f < (h.boxes bid).slots.size)
    (hDisj : ∀ p ∈ rest, p.1 ≠ f)
    (hRest : allTargetSlotsFixnum h bid rest) :
    allTargetSlotsFixnum (rawStoreI64 h bid f v) bid rest := by
  induction rest with
  | nil => trivial
  | cons p ps ih =>
      rcases p with ⟨f', v'⟩
      rcases hRest with ⟨hf', hFix, hNoDup, hTail⟩
      have hNe : f ≠ f' := Ne.symm (hDisj (f', v') (by simp))
      have hSize : ((rawStoreI64 h bid f v).boxes bid).slots.size = (h.boxes bid).slots.size := by
        simp [rawStoreI64, setBoxSlot, setBox, Array.setIfInBounds, hf]
      refine ⟨by omega, ?_, hNoDup, ih (fun q hq => hDisj q (by simp [hq])) hTail⟩
      rcases hFix with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hGet := setBoxSlot_getD_ne h bid f f' v hNe hf'
      simpa [rawStoreI64, hn] using hGet

/-- **Theorem 1g (`fresh_alloc_chain_raw_store_sound`)**:
    Arbitrary-length multi-field `with` chain fusion on any unique box whose target slots
    are pairwise distinct and hold fixnums (in particular, any fresh `s1_box_alloc(nw, rcMask)`!):
    fusing the entire `s1_box_set` chain into raw `IR_STORE_I64` stores produces the
    EXACT same pointer and heap state (exact RC counts, zero leaks). -/
theorem fresh_alloc_chain_raw_store_sound
    (h : Heap) (bid : ObjId) (updates : List (Nat × SlotVal))
    (hUnique : (h.boxes bid).rc = 1)
    (hTargets : allTargetSlotsFixnum h bid updates) :
    execBoxSetChain h bid updates = execRawStoreChain h bid updates := by
  induction updates generalizing h with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨f, v⟩
      rcases hTargets with ⟨hf, ⟨n, hFix⟩, hDisj, hRest⟩
      simp only [execBoxSetChain, execRawStoreChain, s1BoxSet, hf, ↓reduceIte, hUnique,
                 beq_self_eq_true, hFix, dropElem_fixnum_noop]
      have hRc1 : ((rawStoreI64 h bid f v).boxes bid).rc = 1 := by
        simp [rawStoreI64, setBoxSlot, setBox, hUnique]
      have hRest' := rawStoreI64_preserves_target_fixnums h bid f v rest hf hDisj hRest
      exact ih (rawStoreI64 h bid f v) hRc1 hRest'

/--
info: 'ZedVerify.WithStrOptSound.fresh_alloc_chain_raw_store_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.fresh_alloc_chain_raw_store_sound

/-- Helper: `s1BoxSet` on any in-bounds field ALWAYS returns a unique (`rc = 1`) box
    of the same size whose `fpos` slot holds `val`. -/
theorem s1_box_set_post_unique_and_slot
    (h : Heap) (bid : ObjId) (fpos : Nat) (val : SlotVal) (c0 : ObjId)
    (hf : fpos < (h.boxes bid).slots.size) :
    let res := s1BoxSet h bid fpos val c0
    (res.2.boxes res.1).rc = 1 ∧
    (res.2.boxes res.1).slots.size = (h.boxes bid).slots.size ∧
    (res.2.boxes res.1).slots.getD fpos (.fixnum 0) = val := by
  by_cases hU : (h.boxes bid).rc = 1
  · simp only [s1BoxSet, hf, ↓reduceIte, hU, beq_self_eq_true]
    rw [dropElem_boxes]
    refine ⟨?_, ?_, ?_⟩
    · simp [setBoxSlot, setBox, hU]
    · simp [setBoxSlot, setBox, Array.setIfInBounds, hf]
    · simp [setBoxSlot, setBox, Array.setIfInBounds, hf, Array.getD]
  · have hF : ((h.boxes bid).rc == 1) = false := beq_false_of_ne hU
    simp only [s1BoxSet, hf, ↓reduceIte, hF, Bool.false_eq_true, setBox, beq_self_eq_true]
    refine ⟨trivial, ?_, ?_⟩
    · simp [Array.setIfInBounds, hf]
    · simp [Array.setIfInBounds, hf, Array.getD]

/-- **Theorem 1h (`prior_fixnum_overwrite_raw_store_sound`)**:
    If slot `f2` of a box was previously overwritten by a fixnum scalar `.fixnum n` via
    `s1_box_set` (establishing `rc = 1` on the resulting box `r0` AND storing `.fixnum n`
    at `f2`), and then a distinct field `f1 ≠ f2` is updated via `s1_box_set`, then replacing
    a subsequent `s1_box_set` to `f2` with `rawStoreI64` preserves exact RC counts, zero leaks,
    and exact heap state — regardless of `rcMask` bit `f2` or `bigintActive`! -/
theorem prior_fixnum_overwrite_raw_store_sound
    (h : Heap) (bid : ObjId) (f1 f2 : Nat) (n : Int) (v1 v2 : SlotVal) (c0 c1 c2 : ObjId)
    (hf1 : f1 < (h.boxes bid).slots.size)
    (hf2 : f2 < (h.boxes bid).slots.size)
    (hNe : f1 ≠ f2) :
    let (r0, h0) := s1BoxSet h bid f2 (.fixnum n) c0
    let (r1, h1) := s1BoxSet h0 r0 f1 v1 c1
    s1BoxSet h1 r1 f2 v2 c2 = (r1, rawStoreI64 h1 r1 f2 v2) := by
  have hPost := s1_box_set_post_unique_and_slot h bid f2 (.fixnum n) c0 hf2
  cases hRes0 : s1BoxSet h bid f2 (.fixnum n) c0 with
  | mk r0 h0 =>
      rw [hRes0] at hPost
      dsimp only at hPost
      rcases hPost with ⟨hRc0, hSz0, hSlot0⟩
      have hf1' : f1 < (h0.boxes r0).slots.size := by omega
      have hf2' : f2 < (h0.boxes r0).slots.size := by omega
      dsimp only
      have hStep1 : s1BoxSet h0 r0 f1 v1 c1 =
          (r0, dropElem (setBoxSlot h0 r0 f1 v1) ((h0.boxes r0).slots.getD f1 (.fixnum 0))
            (maskBit (h0.boxes r0).rcMask f1)) := by
        simp [s1BoxSet, hf1', hRc0]
      rw [hStep1]
      dsimp only
      let h1 := dropElem (setBoxSlot h0 r0 f1 v1) ((h0.boxes r0).slots.getD f1 (.fixnum 0))
          (maskBit (h0.boxes r0).rcMask f1)
      have hBoxes1 : h1.boxes = (setBoxSlot h0 r0 f1 v1).boxes := dropElem_boxes _ _ _
      have hSz1 : (h1.boxes r0).slots.size = (h0.boxes r0).slots.size := by
        rw [hBoxes1]; simp [setBoxSlot, setBox, Array.setIfInBounds, hf1']
      have hRc1 : (h1.boxes r0).rc = 1 := by
        rw [hBoxes1]; simp [setBoxSlot, setBox, hRc0]
      have hSlot2 : (h1.boxes r0).slots.getD f2 (.fixnum 0) = .fixnum n := by
        rw [hBoxes1]
        have hGet := setBoxSlot_getD_ne h0 r0 f1 f2 v1 hNe hf2'
        rw [hGet, hSlot0]
      change s1BoxSet h1 r0 f2 v2 c2 = (r0, rawStoreI64 h1 r0 f2 v2)
      simp only [s1BoxSet, hSz1, hf2', ↓reduceIte, hRc1, beq_self_eq_true, hSlot2,
                 dropElem_fixnum_noop, rawStoreI64]

/--
info: 'ZedVerify.WithStrOptSound.prior_fixnum_overwrite_raw_store_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.prior_fixnum_overwrite_raw_store_sound

/-- **Theorem 1i (`multi_field_with_fixnum_slot_raw_store_sound`)**:
    General single-step soundness rule for `s1_box_set` -> `IR_STORE_I64` lowering:
    Whenever box `bid` is uniquely owned (`rc = 1`), `f < slots.size`, and slot `f` currently
    holds ANY fixnum scalar `.fixnum n`, `s1_box_set(bid, f, v)` is observationally and
    structurally identical to `rawStoreI64(bid, f, v)` (zero RC traffic, zero leaks). -/
theorem multi_field_with_fixnum_slot_raw_store_sound
    (h : Heap) (bid : ObjId) (f : Nat) (n : Int) (v : SlotVal) (cloneId : ObjId)
    (hUnique : (h.boxes bid).rc = 1)
    (hBound : f < (h.boxes bid).slots.size)
    (hSlotFix : (h.boxes bid).slots.getD f (.fixnum 0) = .fixnum n) :
    s1BoxSet h bid f v cloneId = (bid, rawStoreI64 h bid f v) := by
  simp only [s1BoxSet, hBound, ↓reduceIte, hUnique, beq_self_eq_true, hSlotFix,
             dropElem_fixnum_noop, rawStoreI64]

/--
info: 'ZedVerify.WithStrOptSound.multi_field_with_fixnum_slot_raw_store_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.multi_field_with_fixnum_slot_raw_store_sound

/-! ### Part 1 Negative Controls (Proving Every Guard Is Necessary) -/

/-- **Negative Control 1a (`neg_raw_store_opaque_rc_slot_leaks`)**:
    Replacing `s1_box_set` with `IR_STORE_I64` (`rawStoreI64`) on an opaque unique box
    (`rc = 1`, `rcMask` bit 0 = 1) whose slot 0 holds a live RC pointer `.rcPtr 7` with
    `childRc 7 = 1` LEAKS object 7:
    - `s1BoxSet` drops `.rcPtr 7`, reducing `childRc 7` from `1` to `0` (freed).
    - `rawStoreI64` leaves `childRc 7 = 1 ≠ 0` even though slot 0 now holds `.fixnum 42`! -/
theorem neg_raw_store_opaque_rc_slot_leaks :
    let initBox : Box := { rc := 1, rcMask := 1, slots := #[.rcPtr 7] }
    let h0 : Heap := {
      boxes := fun x => if x == 1 then initBox else { rc := 0, rcMask := 0, slots := #[] }
      childRc := fun x => if x == 7 then 1 else 0
      bigintActive := false
    }
    let (_, hSafe) := s1BoxSet h0 1 0 (.fixnum 42) 99
    let hRaw := rawStoreI64 h0 1 0 (.fixnum 42)
    hSafe.childRc 7 = 0 ∧
    hRaw.childRc 7 = 1 ∧
    hRaw.childRc 7 ≠ hSafe.childRc 7 := by
  decide

/--
info: 'ZedVerify.WithStrOptSound.neg_raw_store_opaque_rc_slot_leaks' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.neg_raw_store_opaque_rc_slot_leaks

/-- **Negative Control 1b (`neg_raw_store_opaque_bigint_slot_leaks`)**:
    Replacing `s1_box_set` with `IR_STORE_I64` (`rawStoreI64`) on an opaque unique box
    (`rc = 1`, `rcMask` bit 0 = 0, `bigintActive = true`) whose slot 0 holds a live
    `S1BigInt` (`.bigInt 9`, `childRc 9 = 1`) LEAKS BigInt 9:
    - `s1BoxSet` calls `dropElem (.bigInt 9) false`, freeing BigInt 9 (`childRc 9 = 0`).
    - `rawStoreI64` skips `s1_int_drop`, leaving `childRc 9 = 1 ≠ 0`! -/
theorem neg_raw_store_opaque_bigint_slot_leaks :
    let initBox : Box := { rc := 1, rcMask := 0, slots := #[.bigInt 9] }
    let h0 : Heap := {
      boxes := fun x => if x == 1 then initBox else { rc := 0, rcMask := 0, slots := #[] }
      childRc := fun x => if x == 9 then 1 else 0
      bigintActive := true
    }
    let (_, hSafe) := s1BoxSet h0 1 0 (.fixnum 42) 99
    let hRaw := rawStoreI64 h0 1 0 (.fixnum 42)
    hSafe.childRc 9 = 0 ∧
    hRaw.childRc 9 = 1 ∧
    hRaw.childRc 9 ≠ hSafe.childRc 9 := by
  decide

/--
info: 'ZedVerify.WithStrOptSound.neg_raw_store_opaque_bigint_slot_leaks' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.neg_raw_store_opaque_bigint_slot_leaks

/-- **Negative Control 1c (`neg_dse_checked_bigint_leaks`)**:
    Same-field DSE (`f1 == f2`) when `v1 = .bigInt 11` (an owned `IR_INT_CHECKED` BigInt
    value with `childRc 11 = 1`, `bigintActive = true`) LEAKS BigInt 11:
    - Original 2-call sequence (`s1BoxSet(..., v1)` then `s1BoxSet(..., v2)`) consumes and
      drops `v1`, leaving `childRc 11 = 0`.
    - Eliding the first `s1BoxSet` never drops `v1`, leaving `childRc 11 = 1 ≠ 0`! -/
theorem neg_dse_checked_bigint_leaks :
    let initBox : Box := { rc := 1, rcMask := 0, slots := #[.fixnum 0] }
    let h0 : Heap := {
      boxes := fun x => if x == 1 then initBox else { rc := 0, rcMask := 0, slots := #[] }
      childRc := fun x => if x == 11 then 1 else 0
      bigintActive := true
    }
    let (r1, h1) := s1BoxSet h0 1 0 (.bigInt 11) 98
    let (_, hOrig) := s1BoxSet h1 r1 0 (.fixnum 99) 99
    let (_, hBadDse) := s1BoxSet h0 1 0 (.fixnum 99) 99
    hOrig.childRc 11 = 0 ∧
    hBadDse.childRc 11 = 1 ∧
    hBadDse.childRc 11 ≠ hOrig.childRc 11 := by
  decide

/--
info: 'ZedVerify.WithStrOptSound.neg_dse_checked_bigint_leaks' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.neg_dse_checked_bigint_leaks


/-! ============================================================================
    Part 2: Immutable `S1Str` / `S1Bytes` `[h + 0]` Length LICM Hoisting &
            Body-Dominated `iv <u len` Bounds-Check Elimination (BCE) Soundness
    ============================================================================ -/

/-- Memory handle identifier. -/
abbrev HandleId := Nat

/-- Runtime memory object classification matching `rt_shim.c`:
    - `nullPtr`: handle `0` (dereferencing `[h + 0]` traps).
    - `immStr len bytes`: immutable `S1Str` (`[h + 0] = len`, `bytes` immutable).
    - `immBytes len bytes`: immutable `S1Bytes` (`[h + 0] = len`, `bytes` immutable).
    - `mutBuf len bytes`: mutable buffer/array whose `[h + 0]` length can be modified in a loop. -/
inductive MemObj where
  | nullPtr
  | immStr (len : Nat) (bytes : Array UInt8)
  | immBytes (len : Nat) (bytes : Array UInt8)
  | mutBuf (len : Nat) (bytes : Array UInt8)
  deriving DecidableEq, Repr

/-- Predicate: object is an immutable non-null `S1Str` or `S1Bytes`. -/
def MemObj.isImmStrOrBytes : MemObj → Bool
  | .immStr _ _ => true
  | .immBytes _ _ => true
  | _ => false

/-- Memory state mapping each `HandleId` to its `MemObj`. -/
abbrev MemState := HandleId → MemObj

/-- Load length word `[h + 0]` from memory: returns `none` on `nullPtr` (trap/segfault),
    or `some len` on any non-null object. -/
def loadLen (m : MemState) (h : HandleId) : Option Nat :=
  match m h with
  | .nullPtr => none
  | .immStr len _ => some len
  | .immBytes len _ => some len
  | .mutBuf len _ => some len

/-- Load byte array payload `[h + 8 ..]` from memory. -/
def loadBytes (m : MemState) (h : HandleId) : Option (Array UInt8) :=
  match m h with
  | .nullPtr => none
  | .immStr _ bs => some bs
  | .immBytes _ bs => some bs
  | .mutBuf _ bs => some bs

/-- Legal runtime memory step inside a loop body:
    - `pureOp`: register-only computation (no memory writes).
    - `resizeMutBuf target newLen newBytes`: mutates a `mutBuf` handle (by runtime immutability
      of `S1Str` and `S1Bytes`, immutable objects are NEVER mutated in place). -/
inductive LoopMemOp where
  | pureOp
  | resizeMutBuf (target : HandleId) (newLen : Nat) (newBytes : Array UInt8)
  deriving DecidableEq, Repr

/-- Execute one `LoopMemOp` on `MemState`, preserving immutability of `S1Str` and `S1Bytes`. -/
def execMemOp (m : MemState) : LoopMemOp → MemState
  | .pureOp => m
  | .resizeMutBuf target newLen newBytes =>
      fun x =>
        if x == target then
          match m x with
          | .mutBuf _ _ => .mutBuf newLen newBytes
          | other => other
        else
          m x

/-- Execute a sequence of `LoopMemOp`s. -/
def execMemOps (m : MemState) : List LoopMemOp → MemState
  | [] => m
  | op :: ops => execMemOps (execMemOp m op) ops

/-- **Theorem 2a (`imm_str_len_invariant_step`)**:
    Any single `LoopMemOp` preserves both `m h` and `loadLen m h = some len` for an
    immutable `S1Str` handle. -/
theorem imm_str_len_invariant_step
    (m : MemState) (h : HandleId) (len : Nat) (bs : Array UInt8) (op : LoopMemOp)
    (hStr : m h = .immStr len bs) :
    execMemOp m op h = .immStr len bs ∧ loadLen (execMemOp m op) h = some len := by
  cases op with
  | pureOp =>
      simp [execMemOp, loadLen, hStr]
  | resizeMutBuf target newLen newBytes =>
      by_cases hEq : h = target
      · subst hEq
        simp [execMemOp, loadLen, hStr]
      · have hNe : (h == target) = false := beq_false_of_ne hEq
        simp [execMemOp, loadLen, hNe, hStr]

/--
info: 'ZedVerify.WithStrOptSound.imm_str_len_invariant_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.imm_str_len_invariant_step

/-- **Theorem 2b (`imm_bytes_len_invariant_step`)**:
    Any single `LoopMemOp` preserves both `m h` and `loadLen m h = some len` for an
    immutable `S1Bytes` handle. -/
theorem imm_bytes_len_invariant_step
    (m : MemState) (h : HandleId) (len : Nat) (bs : Array UInt8) (op : LoopMemOp)
    (hBytes : m h = .immBytes len bs) :
    execMemOp m op h = .immBytes len bs ∧ loadLen (execMemOp m op) h = some len := by
  cases op with
  | pureOp =>
      simp [execMemOp, loadLen, hBytes]
  | resizeMutBuf target newLen newBytes =>
      by_cases hEq : h = target
      · subst hEq
        simp [execMemOp, loadLen, hBytes]
      · have hNe : (h == target) = false := beq_false_of_ne hEq
        simp [execMemOp, loadLen, hNe, hBytes]

/--
info: 'ZedVerify.WithStrOptSound.imm_bytes_len_invariant_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.imm_bytes_len_invariant_step

/-- **Theorem 2c (`imm_handle_len_invariant_steps`)**:
    Across ANY arbitrary sequence of loop body memory operations `ops`, an immutable
    `S1Str` or `S1Bytes` handle `h` retains its exact object and `[h + 0]` length. -/
theorem imm_handle_len_invariant_steps
    (m : MemState) (h : HandleId) (ops : List LoopMemOp)
    (hImm : (m h).isImmStrOrBytes = true) :
    execMemOps m ops h = m h ∧ loadLen (execMemOps m ops) h = loadLen m h := by
  induction ops generalizing m with
  | nil =>
      exact ⟨rfl, rfl⟩
  | cons op ops ih =>
      have hStep : execMemOp m op h = m h := by
        cases hObj : m h with
        | nullPtr => simp [MemObj.isImmStrOrBytes, hObj] at hImm
        | mutBuf _ _ => simp [MemObj.isImmStrOrBytes, hObj] at hImm
        | immStr len bs => exact (imm_str_len_invariant_step m h len bs op hObj).1
        | immBytes len bs => exact (imm_bytes_len_invariant_step m h len bs op hObj).1
      have hImm1 : (execMemOp m op h).isImmStrOrBytes = true := by
        rw [hStep]; exact hImm
      have ⟨hRecObj, hRecLen⟩ := ih (execMemOp m op) hImm1
      refine ⟨?_, ?_⟩
      · simp only [execMemOps]; rw [hRecObj, hStep]
      · simp only [execMemOps]; rw [hRecLen]; simp [loadLen, hStep]

/--
info: 'ZedVerify.WithStrOptSound.imm_handle_len_invariant_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.imm_handle_len_invariant_steps

/-- Unhoisted loop-length trace: reloads `[h + 0]` on every iteration before executing `op`. -/
def collectLenUnhoisted (m : MemState) (h : HandleId) : List LoopMemOp → Option (List Nat)
  | [] => some []
  | op :: ops =>
      match loadLen m h with
      | none => none
      | some len =>
          match collectLenUnhoisted (execMemOp m op) h ops with
          | none => none
          | some rest => some (len :: rest)

/-- Hoisted (LICM) loop-length trace: loads `[h + 0]` ONCE in the preheader and reuses `len0`
    across every iteration (even when `ops` is non-empty or empty). -/
def collectLenHoisted (m : MemState) (h : HandleId) (ops : List LoopMemOp) : Option (List Nat) :=
  match loadLen m h with
  | none => none
  | some len0 => some (List.replicate ops.length len0)

/-- **Theorem 2d (`imm_str_bytes_licm_hoist_sound`)**:
    Hoisting `[h + 0]` length load out of a loop into the preheader is 100% sound
    (produces the exact same per-iteration length sequence and never introduces a fault)
    whenever `h` is a non-null immutable `S1Str` or `S1Bytes` handle. -/
theorem imm_str_bytes_licm_hoist_sound
    (m : MemState) (h : HandleId) (ops : List LoopMemOp)
    (hImm : (m h).isImmStrOrBytes = true) :
    collectLenHoisted m h ops = collectLenUnhoisted m h ops := by
  induction ops generalizing m with
  | nil =>
      cases hObj : m h with
      | nullPtr => simp [MemObj.isImmStrOrBytes, hObj] at hImm
      | mutBuf _ _ => simp [MemObj.isImmStrOrBytes, hObj] at hImm
      | immStr len bs => simp [collectLenHoisted, collectLenUnhoisted, loadLen, hObj]
      | immBytes len bs => simp [collectLenHoisted, collectLenUnhoisted, loadLen, hObj]
  | cons op ops ih =>
      have hStep : execMemOp m op h = m h := by
        cases hObj : m h with
        | nullPtr => simp [MemObj.isImmStrOrBytes, hObj] at hImm
        | mutBuf _ _ => simp [MemObj.isImmStrOrBytes, hObj] at hImm
        | immStr len bs => exact (imm_str_len_invariant_step m h len bs op hObj).1
        | immBytes len bs => exact (imm_bytes_len_invariant_step m h len bs op hObj).1
      have hImm1 : (execMemOp m op h).isImmStrOrBytes = true := by
        rw [hStep]; exact hImm
      have hRec := ih (execMemOp m op) hImm1
      cases hObj : m h with
      | nullPtr => simp [MemObj.isImmStrOrBytes, hObj] at hImm
      | mutBuf _ _ => simp [MemObj.isImmStrOrBytes, hObj] at hImm
      | immStr len bs =>
          have hStep' : execMemOp m op h = .immStr len bs := by rw [hStep, hObj]
          simp only [collectLenHoisted, collectLenUnhoisted, loadLen, hObj, List.length_cons,
                     List.replicate_succ] at hRec ⊢
          rw [← hRec]
          simp [hStep']
      | immBytes len bs =>
          have hStep' : execMemOp m op h = .immBytes len bs := by rw [hStep, hObj]
          simp only [collectLenHoisted, collectLenUnhoisted, loadLen, hObj, List.length_cons,
                     List.replicate_succ] at hRec ⊢
          rw [← hRec]
          simp [hStep']

/--
info: 'ZedVerify.WithStrOptSound.imm_str_bytes_licm_hoist_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.imm_str_bytes_licm_hoist_sound

/-! ### Body-Dominated `iv <u len` BCE Soundness -/

/-- Bounds-checked byte load: checks unsigned `iv <u len` (`BitVec.ult iv len`) AND
    `iv.toNat < bytes.size`; returns `none` (`#outOfBounds` trap) if the check fails. -/
def checkedByteAt (iv len : BitVec 64) (bytes : Array UInt8) : Option UInt8 :=
  if BitVec.ult iv len then
    if h : iv.toNat < bytes.size then some bytes[iv.toNat] else none
  else
    none

/-- BCE-elided byte load: omits the runtime `iv <u len` bounds check and reads `bytes[iv]` directly. -/
def uncheckedByteAt (iv : BitVec 64) (bytes : Array UInt8) : Option UInt8 :=
  if h : iv.toNat < bytes.size then some bytes[iv.toNat] else none

/-- **Theorem 2e (`body_dominated_ult_bce_sound`)**:
    Inside a loop body dominated by the taken unsigned header branch `BitVec.ult iv len = true`
    (with backing array length `bytes.size = len.toNat`), eliminating the redundant `iv <u len`
    bounds check (`checkedByteAt` -> `uncheckedByteAt`) is 100% sound: both succeed without
    trapping and return the exact same byte `some bytes[iv.toNat]`. -/
theorem body_dominated_ult_bce_sound
    (iv len : BitVec 64) (bytes : Array UInt8)
    (hDom : BitVec.ult iv len = true)
    (hSize : bytes.size = len.toNat) :
    checkedByteAt iv len bytes = uncheckedByteAt iv bytes ∧
    ∃ (hIn : iv.toNat < bytes.size), uncheckedByteAt iv bytes = some bytes[iv.toNat] := by
  have hLt : iv.toNat < len.toNat := by
    simpa [BitVec.ult] using hDom
  have hIn : iv.toNat < bytes.size := by omega
  refine ⟨?_, ⟨hIn, ?_⟩⟩
  · simp [checkedByteAt, uncheckedByteAt, hDom]
  · simp [uncheckedByteAt, hIn]

/--
info: 'ZedVerify.WithStrOptSound.body_dominated_ult_bce_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.body_dominated_ult_bce_sound

/-- **Theorem 2f (`bitvec64_iv_step_no_wrap`)**:
    Unsigned `BitVec 64` induction-variable increment `iv + 1#64` cannot wrap around when
    guarded by `BitVec.ult iv len = true`: `(iv + 1#64).toNat = iv.toNat + 1 ≤ len.toNat`. -/
theorem bitvec64_iv_step_no_wrap
    (iv len : BitVec 64)
    (hLt : BitVec.ult iv len = true) :
    (iv + 1#64).toNat = iv.toNat + 1 ∧ (iv + 1#64).toNat ≤ len.toNat := by
  have hIvLt : iv.toNat < len.toNat := by simpa [BitVec.ult] using hLt
  have hLenBound : len.toNat < 2 ^ 64 := len.isLt
  have hNoWrap : iv.toNat + 1 < 2 ^ 64 := by omega
  have hAdd : (iv + 1#64).toNat = (iv.toNat + 1) % 2 ^ 64 := by
    simp [BitVec.toNat_add]
  rw [hAdd, Nat.mod_eq_of_lt hNoWrap]
  exact ⟨rfl, by omega⟩

/--
info: 'ZedVerify.WithStrOptSound.bitvec64_iv_step_no_wrap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.bitvec64_iv_step_no_wrap

/-- Unoptimized counted loop scanning an immutable string/bytes handle `h`:
    reloads `[h + 0]` on every header iteration, branches on `iv <u len`, and performs a
    checked byte load `checkedByteAt` in the body (accumulating a 64-bit checksum). -/
def runStrLoopUnhoisted (fuel : Nat) (m : MemState) (h : HandleId)
    (iv : BitVec 64) (acc : Nat) (bodyOp : LoopMemOp) : Option (Nat × MemState) :=
  match fuel with
  | 0 => some (acc, m)
  | fuel' + 1 =>
      match loadLen m h, loadBytes m h with
      | some lenNat, some bs =>
          let lenBv := BitVec.ofNat 64 lenNat
          if BitVec.ult iv lenBv then
            match checkedByteAt iv lenBv bs with
            | none => none
            | some b =>
                let m1 := execMemOp m bodyOp
                runStrLoopUnhoisted fuel' m1 h (iv + 1#64) (acc + b.toNat) bodyOp
          else
            some (acc, m)
      | _, _ => none

/-- Optimized loop (LICM + body-dominated BCE):
    loads `[h + 0]` ONCE in the preheader (`len0`), branches on `iv <u len0`, and executes
    the BCE-elided `uncheckedByteAt` inside the body. -/
def runStrLoopLicmBceAux (fuel : Nat) (m : MemState) (h : HandleId)
    (lenBv : BitVec 64) (bs : Array UInt8) (iv : BitVec 64) (acc : Nat)
    (bodyOp : LoopMemOp) : Option (Nat × MemState) :=
  match fuel with
  | 0 => some (acc, m)
  | fuel' + 1 =>
      if BitVec.ult iv lenBv then
        match uncheckedByteAt iv bs with
        | none => none
        | some b =>
            let m1 := execMemOp m bodyOp
            runStrLoopLicmBceAux fuel' m1 h lenBv bs (iv + 1#64) (acc + b.toNat) bodyOp
      else
        some (acc, m)

/-- Full LICM+BCE entry point (preheader hoist + loop). -/
def runStrLoopLicmBce (fuel : Nat) (m : MemState) (h : HandleId)
    (iv : BitVec 64) (acc : Nat) (bodyOp : LoopMemOp) : Option (Nat × MemState) :=
  match loadLen m h, loadBytes m h with
  | some lenNat, some bs =>
      runStrLoopLicmBceAux fuel m h (BitVec.ofNat 64 lenNat) bs iv acc bodyOp
  | _, _ => none

/-- Helper: inductive step equivalence between `runStrLoopLicmBceAux` and `runStrLoopUnhoisted`. -/
theorem runStrLoopLicmBceAux_eq_unhoisted
    (fuel : Nat) (m : MemState) (h : HandleId) (lenNat : Nat) (bs : Array UInt8)
    (iv : BitVec 64) (acc : Nat) (bodyOp : LoopMemOp)
    (hImm : (m h).isImmStrOrBytes = true)
    (hLen : loadLen m h = some lenNat)
    (hBytes : loadBytes m h = some bs)
    (hLenFit : lenNat < 2 ^ 64)
    (hBsSize : bs.size = lenNat) :
    runStrLoopLicmBceAux fuel m h (BitVec.ofNat 64 lenNat) bs iv acc bodyOp =
    runStrLoopUnhoisted fuel m h iv acc bodyOp := by
  induction fuel generalizing m iv acc with
  | zero => rfl
  | succ fuel' ih =>
      simp only [runStrLoopLicmBceAux, runStrLoopUnhoisted, hLen, hBytes]
      by_cases hUlt : BitVec.ult iv (BitVec.ofNat 64 lenNat) = true
      · have hBvToNat : (BitVec.ofNat 64 lenNat).toNat = lenNat := by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenFit]
        have hBce := body_dominated_ult_bce_sound iv (BitVec.ofNat 64 lenNat) bs hUlt
          (by rw [hBsSize, hBvToNat])
        simp only [hUlt, ↓reduceIte, hBce.1]
        rcases hBce.2 with ⟨hIn, hUnchk⟩
        rw [hUnchk]
        have hStepObj : execMemOp m bodyOp h = m h := by
          cases hObj : m h with
          | nullPtr => simp [MemObj.isImmStrOrBytes, hObj] at hImm
          | mutBuf _ _ => simp [MemObj.isImmStrOrBytes, hObj] at hImm
          | immStr l b => exact (imm_str_len_invariant_step m h l b bodyOp hObj).1
          | immBytes l b => exact (imm_bytes_len_invariant_step m h l b bodyOp hObj).1
        have hImm1 : (execMemOp m bodyOp h).isImmStrOrBytes = true := by
          rw [hStepObj]; exact hImm
        have hLen1 : loadLen (execMemOp m bodyOp) h = some lenNat := by
          simpa [loadLen, hStepObj] using hLen
        have hBytes1 : loadBytes (execMemOp m bodyOp) h = some bs := by
          simpa [loadBytes, hStepObj] using hBytes
        exact ih (execMemOp m bodyOp) (iv + 1#64) (acc + bs[iv.toNat].toNat) hImm1 hLen1 hBytes1
      · simp [hUlt]

/-- **Theorem 2g (`imm_str_bytes_loop_licm_bce_sound`)**:
    End-to-end soundness of combined `[h + 0]` length LICM hoisting AND body-dominated
    `iv <u len` BCE on any non-null immutable `S1Str` or `S1Bytes` handle `h` (with
    `len < 2^64` and `bs.size = len`): the optimized loop produces the EXACT same
    accumulator result and final memory state as the unoptimized loop for every fuel bound. -/
theorem imm_str_bytes_loop_licm_bce_sound
    (fuel : Nat) (m : MemState) (h : HandleId) (lenNat : Nat) (bs : Array UInt8)
    (iv : BitVec 64) (acc : Nat) (bodyOp : LoopMemOp)
    (hImm : (m h).isImmStrOrBytes = true)
    (hLen : loadLen m h = some lenNat)
    (hBytes : loadBytes m h = some bs)
    (hLenFit : lenNat < 2 ^ 64)
    (hBsSize : bs.size = lenNat) :
    runStrLoopLicmBce fuel m h iv acc bodyOp =
    runStrLoopUnhoisted fuel m h iv acc bodyOp := by
  simp only [runStrLoopLicmBce, hLen, hBytes]
  exact runStrLoopLicmBceAux_eq_unhoisted fuel m h lenNat bs iv acc bodyOp
    hImm hLen hBytes hLenFit hBsSize

/--
info: 'ZedVerify.WithStrOptSound.imm_str_bytes_loop_licm_bce_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.imm_str_bytes_loop_licm_bce_sound

/-! ### Part 2 Negative Controls (Proving Every Guard Is Necessary) -/

/-- Model of a raw memory read at `iv` from a backing buffer with adjacent sentinel byte
    (illustrating an out-of-bounds read when a header-block bounds check is unsoundly elided). -/
def headerRawReadWithAdjacent (iv : BitVec 64) (backingWithGuard : Array UInt8) : Option UInt8 :=
  if h : iv.toNat < backingWithGuard.size then some backingWithGuard[iv.toNat] else none

/-- **Negative Control 2a (`neg_header_block_bce_unsound_at_iv_eq_len`)**:
    A bounds-checked load placed in the **header block** (BEFORE the `iv <u len` exit branch)
    executes on the terminating iteration `iv == len` (`iv = 4#64`, `len = 4#64`):
    - `BitVec.ult 4#64 4#64 = false`, so the checked load traps (`none` / `#outOfBounds`).
    - Unsoundly eliding the bounds check in the header block reads past the 4-byte string
      into adjacent memory (`some 0xFF ≠ none`) — proving BCE MUST be restricted to blocks
      strictly dominated by the taken `iv <u len` branch! -/
theorem neg_header_block_bce_unsound_at_iv_eq_len :
    let strBytes : Array UInt8 := #[10, 20, 30, 40]
    let memWithAdjacent : Array UInt8 := #[10, 20, 30, 40, 0xFF]
    let len : BitVec 64 := 4#64
    let iv : BitVec 64 := 4#64
    BitVec.ult iv len = false ∧
    checkedByteAt iv len strBytes = none ∧
    headerRawReadWithAdjacent iv memWithAdjacent = some 0xFF ∧
    checkedByteAt iv len strBytes ≠ headerRawReadWithAdjacent iv memWithAdjacent := by
  decide

/--
info: 'ZedVerify.WithStrOptSound.neg_header_block_bce_unsound_at_iv_eq_len' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.neg_header_block_bce_unsound_at_iv_eq_len

/-- **Negative Control 2b (`neg_null_handle_hoist_unsound`)**:
    Hoisting `[h + 0]` into the preheader when `h` is `.nullPtr` (`0`) faults (`none`)
    even on a 0-trip loop (`ops = []`) where the unhoisted loop never dereferences `h`
    and succeeds (`some []`) — proving the non-null guard is strictly required! -/
theorem neg_null_handle_hoist_unsound :
    let mNull : MemState := fun _ => .nullPtr
    collectLenUnhoisted mNull 0 [] = some [] ∧
    collectLenHoisted mNull 0 [] = none ∧
    collectLenHoisted mNull 0 [] ≠ collectLenUnhoisted mNull 0 [] := by
  decide

/--
info: 'ZedVerify.WithStrOptSound.neg_null_handle_hoist_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.neg_null_handle_hoist_unsound

/-- **Negative Control 2c (`neg_mut_buf_len_hoist_unsound`)**:
    Hoisting `[h + 0]` across a loop body that mutates a `mutBuf` handle (shrinking its
    length from `4` to `1` on iteration 0) reads stale length `[4, 4]` instead of the true
    per-iteration lengths `[4, 1]` — proving immutability of `S1Str`/`S1Bytes` is strictly
    required for LICM soundness! -/
theorem neg_mut_buf_len_hoist_unsound :
    let mMut : MemState := fun x =>
      if x == 3 then .mutBuf 4 #[1, 2, 3, 4] else .nullPtr
    let ops : List LoopMemOp := [.resizeMutBuf 3 1 #[1], .pureOp]
    collectLenUnhoisted mMut 3 ops = some [4, 1] ∧
    collectLenHoisted mMut 3 ops = some [4, 4] ∧
    collectLenHoisted mMut 3 ops ≠ collectLenUnhoisted mMut 3 ops := by
  decide

/--
info: 'ZedVerify.WithStrOptSound.neg_mut_buf_len_hoist_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WithStrOptSound.neg_mut_buf_len_hoist_unsound

end ZedVerify.WithStrOptSound
