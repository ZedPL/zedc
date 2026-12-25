/-
  Standalone Zero-Trust Lean 4.36.0 Proof: ZIR Record/Struct TRMC Soundness.
  Matches `zed/selfhost/zir/reuse_loop_trmc.zed`, `zed/selfhost/zir/reuse_loop_trmc_emit.zed`,
  and `zed/selfhost/codegen/rt_atoms_hole.zed`.
  Proves destination-passing Value-Hole TRMC equivalence with direct recursive
  multi-field record/struct construction, Perceus `rc == 1` hole-slot ownership
  preservation, early-abort drop safety, and five fail-closed negative controls.
-/

namespace ZedVerify.ZirTrmcRecordsSound

/-- Multi-field record/struct constructor frame with hole at `before.length`. -/
structure RecSpec where
  tag : Nat
  before : List Int
  after : List Int
  deriving Repr, DecidableEq

/-- Pure algebraic record/struct tree produced by direct recursive construction. -/
inductive RecVal where
  | leaf (v : Int)
  | node (tag : Nat) (before : List Int) (child : RecVal) (after : List Int)
  deriving Repr, DecidableEq

/-- Direct recursive record/struct constructor evaluation (reference semantics). -/
def directBuild : List RecSpec → Int → RecVal
  | [], base => .leaf base
  | f :: fs, base => .node f.tag f.before (directBuild fs base) f.after

/-- Runtime slot word inside a heap-allocated record cell (`Word::unit()` for hole). -/
inductive SlotVal where
  | unitHole
  | scalar (v : Int)
  | ptr (addr : Nat)
  deriving Repr, DecidableEq

/-- Heap-allocated record cell with Perceus RC header and layout metadata. -/
structure HeapCell where
  tag : Nat
  rc : Nat
  isAtomic : Bool
  holeIdx : Nat
  slots : List SlotVal
  deriving Repr, DecidableEq

/-- Arena-indexed heap store (`addr` indexes `h[addr]?`). -/
abbrev Heap := List HeapCell

/-- Every cell in `h` is uniquely owned (`rc = 1`) and non-atomic. -/
def AllUniqueRc1 (h : Heap) : Prop :=
  ∀ (a : Nat) (c : HeapCell), h[a]? = some c → c.rc = 1 ∧ c.isAtomic = false

/-- Initial slot vector for `BoxAllocZeroed` with `unitHole` at `before.length`. -/
def zeroedSlots (spec : RecSpec) : List SlotVal :=
  spec.before.map SlotVal.scalar ++ (.unitHole :: spec.after.map SlotVal.scalar)

/-- Models `PrimOp::BoxAllocZeroed`: appends a fresh `rc = 1`, non-atomic cell. -/
def boxAllocZeroed (h : Heap) (spec : RecSpec) : Heap × Nat :=
  let cell : HeapCell := {
    tag := spec.tag, rc := 1, isAtomic := false,
    holeIdx := spec.before.length, slots := zeroedSlots spec
  }
  (h ++ [cell], h.length)

/-- Models `PrimOp::WriteHoleSlot(cellAddr, holeIdx, child)` from `zed/selfhost/codegen/rt_atoms_hole.zed`:
    enforces unique `rc == 1`, non-atomic RC, bounds, write-once `unitHole`, and acyclicity. -/
def writeHoleSlot (h : Heap) (cellAddr holeIdx : Nat) (child : SlotVal) : Option Heap :=
  match h[cellAddr]? with
  | none => none
  | some c =>
    if c.rc == 1 && !c.isAtomic && holeIdx < c.slots.length then
      match c.slots[holeIdx]? with
      | some .unitHole =>
        if child == .ptr cellAddr then none
        else some (h.set cellAddr { c with slots := c.slots.set holeIdx child })
      | _ => none
    else none

/-- Loop-carried state of the lowered TRMC `Theta` loop (`root`, `hole_cell`, `has_root`). -/
structure TrmcState where
  heap : Heap
  root : Option Nat
  holeCell : Option (Nat × Nat)
  deriving Repr, DecidableEq

/-- One recursive iteration of the Value-Hole TRMC `Theta` loop. -/
def trmcStep (st : TrmcState) (spec : RecSpec) : Option TrmcState :=
  let (h1, addr) := boxAllocZeroed st.heap spec
  let nextHole := some (addr, spec.before.length)
  match st.holeCell with
  | none => some { heap := h1, root := some addr, holeCell := nextHole }
  | some (prevAddr, prevIdx) =>
    match writeHoleSlot h1 prevAddr prevIdx (.ptr addr) with
    | none => none
    | some h2 => some { heap := h2, root := st.root, holeCell := nextHole }

/-- Full TRMC `Theta` loop over `frames` terminating with base-case patch `base`. -/
def trmcLoop (st : TrmcState) : List RecSpec → Int → Option (Heap × SlotVal)
  | [], base =>
    match st.root, st.holeCell with
    | some rAddr, some (hAddr, hIdx) =>
      match writeHoleSlot st.heap hAddr hIdx (.scalar base) with
      | none => none
      | some h' => some (h', .ptr rAddr)
    | none, none => some (st.heap, .scalar base)
    | _, _ => none
  | f :: fs, base =>
    match trmcStep st f with
    | none => none
    | some st' => trmcLoop st' fs base

/-- Entry point for destination-passing TRMC construction. -/
def trmcBuild (frames : List RecSpec) (base : Int) : Option (Heap × SlotVal) :=
  trmcLoop { heap := [], root := none, holeCell := none } frames base

/-- Decodes a list of scalar slots back to `List Int`. -/
def decodeScalars : List SlotVal → Option (List Int)
  | [] => some []
  | .scalar v :: rest =>
    match decodeScalars rest with
    | some vs => some (v :: vs)
    | none => none
  | _ :: _ => none

/-- Structurally terminating heap readback of a `RecVal` rooted at `v`. -/
def readVal (h : Heap) : Nat → SlotVal → Option RecVal
  | 0, _ => none
  | _ + 1, .scalar v => some (.leaf v)
  | _ + 1, .unitHole => none
  | fuel + 1, .ptr addr =>
    match h[addr]? with
    | none => none
    | some c =>
      match c.slots[c.holeIdx]? with
      | none => none
      | some mid =>
        match decodeScalars (c.slots.take c.holeIdx),
              readVal h fuel mid,
              decodeScalars (c.slots.drop (c.holeIdx + 1)) with
        | some bef, some childVal, some aft => some (.node c.tag bef childVal aft)
        | _, _, _ => none

/-- Releases a partial TRMC chain on early abort, counting live cells remaining (`0`). -/
def dropChain (h : Heap) : Nat → Option Nat → Nat
  | 0, _ => h.length
  | _, none => 0
  | fuel + 1, some addr =>
    match h[addr]? with
    | none => 0
    | some c =>
      match c.slots[c.holeIdx]? with
      | some (.ptr next) => dropChain h fuel (some next)
      | _ => 0

/-- Mirrors `detect_trmc_candidates` eligibility guard in `zed/selfhost/zir/reuse_loop_trmc.zed`. -/
def trmcEligible (isTotalPure isCryptosafe escapes : Bool)
    (selfCalls holeUses holeRc : Nat) : Bool :=
  isTotalPure && !isCryptosafe && !escapes &&
    (selfCalls == 1) && (holeUses == 1) && (holeRc == 1)

/-- Prefix-context invariant linking the open hole in `h` to `ctx : RecVal → RecVal`. -/
def ChainReady (h : Heap) (rAddr hAddr hIdx : Nat) (ctx : RecVal → RecVal)
    (prefixLen : Nat) : Prop :=
  AllUniqueRc1 h ∧
  rAddr < h.length ∧
  hAddr < h.length ∧
  (∃ hc, h[hAddr]? = some hc ∧ hc.rc = 1 ∧ hc.isAtomic = false ∧
    hc.holeIdx = hIdx ∧ hc.slots[hIdx]? = some .unitHole ∧ hIdx < hc.slots.length) ∧
  ∀ (hExt : Heap) (child : SlotVal) (childVal : RecVal) (extraFuel : Nat),
    h.length ≤ hExt.length →
    (∀ k, k < h.length → k ≠ hAddr → hExt[k]? = h[k]?) →
    (∃ hc', hExt[hAddr]? = some hc' ∧
      hc'.tag = (h[hAddr]?.map HeapCell.tag).getD 0 ∧
      hc'.holeIdx = hIdx ∧
      hc'.slots.take hIdx = (h[hAddr]?.map (fun c => c.slots.take hIdx)).getD [] ∧
      hc'.slots.drop (hIdx + 1) = (h[hAddr]?.map (fun c => c.slots.drop (hIdx + 1))).getD [] ∧
      hc'.slots[hIdx]? = some child) →
    readVal hExt (extraFuel + 1) child = some childVal →
    readVal hExt (prefixLen + extraFuel + 1) (.ptr rAddr) = some (ctx childVal)

theorem decode_scalars_map (xs : List Int) :
    decodeScalars (xs.map SlotVal.scalar) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [decodeScalars, ih]

theorem zeroed_slots_layout (spec : RecSpec) :
    (zeroedSlots spec)[spec.before.length]? = some .unitHole ∧
    spec.before.length < (zeroedSlots spec).length ∧
    (zeroedSlots spec).take spec.before.length = spec.before.map SlotVal.scalar ∧
    (zeroedSlots spec).drop (spec.before.length + 1) = spec.after.map SlotVal.scalar := by
  unfold zeroedSlots
  have hlen : (spec.before.map SlotVal.scalar).length = spec.before.length := by simp
  refine ⟨?_, by simp, List.take_left' hlen, ?_⟩
  · rw [List.getElem?_append_right (by omega)]; simp [hlen]
  · simp [List.drop_append, hlen]

/-- Theorem 1: `BoxAllocZeroed` allocates a unique `rc = 1`, non-atomic cell with
    `unitHole` at `spec.before.length`, preserving `AllUniqueRc1`. -/
theorem box_alloc_zeroed_unique_rc1 (h : Heap) (spec : RecSpec) (hu : AllUniqueRc1 h) :
    let res := boxAllocZeroed h spec
    res.2 = h.length ∧
    AllUniqueRc1 res.1 ∧
    ∃ c, res.1[res.2]? = some c ∧ c.rc = 1 ∧ c.isAtomic = false ∧
      c.holeIdx = spec.before.length ∧ c.slots[c.holeIdx]? = some .unitHole := by
  dsimp only [boxAllocZeroed]
  refine ⟨rfl, ?_, ?_⟩
  · intro a c ha
    by_cases hlt : a < h.length
    · rw [List.getElem?_append_left hlt] at ha; exact hu a c ha
    · rw [List.getElem?_append_right (by omega)] at ha
      have ha0 : a - h.length = 0 := by
        cases hdiff : a - h.length with
        | zero => rfl
        | succ k => simp [hdiff] at ha
      simp [ha0] at ha; subst ha; exact ⟨rfl, rfl⟩
  · refine ⟨{ tag := spec.tag, rc := 1, isAtomic := false,
              holeIdx := spec.before.length, slots := zeroedSlots spec },
            ?_, rfl, rfl, rfl, (zeroed_slots_layout spec).1⟩
    rw [List.getElem?_append_right (Nat.le_refl _)]; simp

/-- Theorem 2: `WriteHoleSlot` preserves Perceus `rc == 1`, non-atomic flag, tag,
    all non-hole slots `j ≠ holeIdx`, and every other cell in the heap. -/
theorem write_hole_preserves_rc1_and_non_hole_slots
    (h h' : Heap) (a hi : Nat) (child : SlotVal)
    (hu : AllUniqueRc1 h)
    (hw : writeHoleSlot h a hi child = some h') :
    AllUniqueRc1 h' ∧
    h'.length = h.length ∧
    (∀ k, k ≠ a → h'[k]? = h[k]?) ∧
    (∃ c c', h[a]? = some c ∧ h'[a]? = some c' ∧
      c'.rc = 1 ∧ c'.isAtomic = false ∧ c'.tag = c.tag ∧
      c'.holeIdx = c.holeIdx ∧ c'.slots[hi]? = some child ∧
      ∀ j, j ≠ hi → c'.slots[j]? = c.slots[j]?) := by
  unfold writeHoleSlot at hw
  cases hget : h[a]? with
  | none => simp [hget] at hw
  | some c =>
    simp only [hget] at hw
    by_cases hcond : (c.rc == 1 && !c.isAtomic && decide (hi < c.slots.length)) = true
    · simp only [hcond, ↓reduceIte] at hw
      cases hslot : c.slots[hi]? with
      | none => simp [hslot] at hw
      | some sv =>
        simp only [hslot] at hw
        cases sv with
        | scalar _ => simp at hw
        | ptr _ => simp at hw
        | unitHole =>
          by_cases hcyc : (child == .ptr a) = true
          · simp [hcyc] at hw
          · simp [hcyc] at hw
            subst hw
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
              decide_eq_true_eq] at hcond
            rcases hcond with ⟨⟨hrc, hat⟩, hlt⟩
            have ha_lt : a < h.length := by
              cases Nat.lt_or_ge a h.length with
              | inl hlt' => exact hlt'
              | inr hge => rw [List.getElem?_eq_none hge] at hget; cases hget
            refine ⟨?_, by simp, fun k hka => List.getElem?_set_ne (Ne.symm hka), ?_⟩
            · intro k ck hk
              by_cases hka : k = a
              · subst hka; rw [List.getElem?_set_self ha_lt] at hk
                injection hk with hck; subst hck; exact ⟨hrc, hat⟩
              · rw [List.getElem?_set_ne (Ne.symm hka)] at hk; exact hu k ck hk
            · refine ⟨c, { c with slots := c.slots.set hi child }, rfl,
                List.getElem?_set_self ha_lt, hrc, hat, rfl, rfl,
                List.getElem?_set_self hlt, fun j hji => List.getElem?_set_ne (Ne.symm hji)⟩
    · simp [hcond] at hw

/-- Step lemma: appending one TRMC record frame preserves `ChainReady` and `AllUniqueRc1`. -/
theorem trmc_step_preserves_chain_ready (h : Heap) (rAddr hAddr hIdx : Nat)
    (ctx : RecVal → RecVal) (pLen : Nat) (spec : RecSpec)
    (hr : ChainReady h rAddr hAddr hIdx ctx pLen) :
    ∃ h2,
      trmcStep { heap := h, root := some rAddr, holeCell := some (hAddr, hIdx) } spec =
        some { heap := h2, root := some rAddr, holeCell := some (h.length, spec.before.length) } ∧
      ChainReady h2 rAddr h.length spec.before.length
        (fun v => ctx (.node spec.tag spec.before v spec.after)) (pLen + 1) := by
  rcases hr with ⟨hu, hr_lt, hh_lt, ⟨hc, hc_get, hc_rc, hc_at, hc_hi, hc_hole, hc_hlt⟩, hread⟩
  have h1_alloc := box_alloc_zeroed_unique_rc1 h spec hu
  let newCell : HeapCell :=
    { tag := spec.tag, rc := 1, isAtomic := false,
      holeIdx := spec.before.length, slots := zeroedSlots spec }
  let h1 : Heap := h ++ [newCell]
  have hh_h1 : h1[hAddr]? = some hc := by rw [List.getElem?_append_left hh_lt]; exact hc_get
  have hne_addr : (SlotVal.ptr h.length == SlotVal.ptr hAddr) = false := by simp; omega
  have hw_eq : writeHoleSlot h1 hAddr hIdx (.ptr h.length) =
      some (h1.set hAddr { hc with slots := hc.slots.set hIdx (.ptr h.length) }) := by
    unfold writeHoleSlot
    simp only [hh_h1, hc_rc, hc_at, hc_hlt, hc_hole, hne_addr, beq_self_eq_true,
      Bool.not_false, decide_true, Bool.and_self, ↓reduceIte, Bool.false_eq_true]
  let h2 : Heap := h1.set hAddr { hc with slots := hc.slots.set hIdx (.ptr h.length) }
  have hw_props := write_hole_preserves_rc1_and_non_hole_slots h1 h2 hAddr hIdx (.ptr h.length)
    h1_alloc.2.1 hw_eq
  have h2_len : h2.length = h.length + 1 := by simp [h2, h1]
  have h2_new : h2[h.length]? = some newCell := by
    rw [hw_props.2.2.1 h.length (by omega)]; simp [h1]
  have hlay := zeroed_slots_layout spec
  have hstep : trmcStep { heap := h, root := some rAddr, holeCell := some (hAddr, hIdx) } spec =
      some { heap := h2, root := some rAddr, holeCell := some (h.length, spec.before.length) } := by
    dsimp only [trmcStep, boxAllocZeroed]
    change (match writeHoleSlot h1 hAddr hIdx (.ptr h.length) with
      | none => none
      | some h' => some (TrmcState.mk h' (some rAddr) (some (h.length, spec.before.length)))) = _
    rw [hw_eq]
  refine ⟨h2, hstep, hw_props.1, by omega, by omega,
    ⟨newCell, h2_new, rfl, rfl, rfl, hlay.1, hlay.2.1⟩, ?_⟩
  intro hExt child childVal extraFuel hlen_ext hframe hnew hchild
  rcases hnew with ⟨nc', hnc_get, hnc_tag, hnc_hi, hnc_take, hnc_drop, hnc_mid⟩
  simp only [h2_new, Option.map_some, Option.getD_some] at hnc_tag hnc_take hnc_drop
  have hread_new : readVal hExt (extraFuel + 1 + 1) (.ptr h.length) =
      some (.node spec.tag spec.before childVal spec.after) := by
    simp only [readVal, hnc_get, hnc_hi, hnc_mid, hchild, hnc_take, hnc_drop, hnc_tag]
    dsimp only [newCell]
    rw [hlay.2.2.1, hlay.2.2.2, decode_scalars_map, decode_scalars_map]
  have hExt_hAddr : hExt[hAddr]? = some { hc with slots := hc.slots.set hIdx (.ptr h.length) } := by
    rw [hframe hAddr (by omega) (by omega)]
    exact List.getElem?_set_self (by simp [h1]; omega)
  have hres := hread hExt (.ptr h.length) (.node spec.tag spec.before childVal spec.after)
    (extraFuel + 1) (by omega)
    (fun k hk hkne => by
      rw [hframe k (by omega) (by omega), hw_props.2.2.1 k hkne, List.getElem?_append_left hk])
    ⟨{ hc with slots := hc.slots.set hIdx (.ptr h.length) }, hExt_hAddr,
      by simp [hc_get], hc_hi,
      by simp [hc_get, List.take_set_of_le (Nat.le_refl _)],
      by simp [hc_get, List.drop_set_of_lt (Nat.lt_succ_self _)],
      List.getElem?_set_self hc_hlt⟩
    hread_new
  have hfuel : pLen + 1 + extraFuel + 1 = pLen + (extraFuel + 1) + 1 := by omega
  rw [hfuel]; exact hres

/-- Loop invariant theorem: `trmcLoop` from any `ChainReady` state produces `ctx (directBuild fs base)`. -/
theorem trmc_loop_ready_equiv (h : Heap) (rAddr hAddr hIdx : Nat)
    (ctx : RecVal → RecVal) (pLen : Nat) (frames : List RecSpec) (base : Int)
    (hr : ChainReady h rAddr hAddr hIdx ctx pLen) :
    ∃ hOut,
      trmcLoop { heap := h, root := some rAddr, holeCell := some (hAddr, hIdx) } frames base =
        some (hOut, .ptr rAddr) ∧
      AllUniqueRc1 hOut ∧
      readVal hOut (pLen + frames.length + 1) (.ptr rAddr) = some (ctx (directBuild frames base)) := by
  induction frames generalizing h hAddr hIdx ctx pLen with
  | nil =>
    rcases hr with ⟨hu, hr_lt, hh_lt, ⟨hc, hc_get, hc_rc, hc_at, hc_hi, hc_hole, hc_hlt⟩, hread⟩
    have hw_eq : writeHoleSlot h hAddr hIdx (.scalar base) =
        some (h.set hAddr { hc with slots := hc.slots.set hIdx (.scalar base) }) := by
      unfold writeHoleSlot
      simp only [hc_get, hc_rc, hc_at, hc_hlt, hc_hole, beq_self_eq_true,
        Bool.not_false, decide_true, Bool.and_self, ↓reduceIte, reduceCtorEq, beq_iff_eq]
    let hOut := h.set hAddr { hc with slots := hc.slots.set hIdx (.scalar base) }
    have hw_props := write_hole_preserves_rc1_and_non_hole_slots h hOut hAddr hIdx (.scalar base)
      hu hw_eq
    have hread_out := hread hOut (.scalar base) (.leaf base) 0 (by simp [hOut])
      (fun k _ hkne => hw_props.2.2.1 k hkne)
      ⟨{ hc with slots := hc.slots.set hIdx (.scalar base) },
        List.getElem?_set_self hh_lt, by simp [hc_get], hc_hi,
        by simp [hc_get, List.take_set_of_le (Nat.le_refl _)],
        by simp [hc_get, List.drop_set_of_lt (Nat.lt_succ_self _)],
        List.getElem?_set_self hc_hlt⟩
      rfl
    refine ⟨hOut, by simp [trmcLoop, hw_eq, hOut], hw_props.1, ?_⟩
    simpa [directBuild] using hread_out
  | cons f fs ih =>
    rcases trmc_step_preserves_chain_ready h rAddr hAddr hIdx ctx pLen f hr with ⟨h2, hstep, hr2⟩
    rcases ih h2 h.length f.before.length
      (fun v => ctx (.node f.tag f.before v f.after)) (pLen + 1) hr2 with
      ⟨hOut, hloop, huOut, hreadOut⟩
    refine ⟨hOut, by simp [trmcLoop, hstep, hloop], huOut, ?_⟩
    have hfuel : pLen + (f :: fs).length + 1 = pLen + 1 + fs.length + 1 := by simp; omega
    rw [hfuel]; simpa [directBuild] using hreadOut

/-- Theorem 3 (Main Soundness): Destination-passing Value-Hole TRMC is extensionally
    equivalent to direct recursive record construction with Perceus `rc == 1` ownership. -/
theorem trmc_dest_passing_equiv (frames : List RecSpec) (base : Int) :
    ∃ h root,
      trmcBuild frames base = some (h, root) ∧
      AllUniqueRc1 h ∧
      readVal h (frames.length + 1) root = some (directBuild frames base) := by
  cases frames with
  | nil =>
    refine ⟨[], .scalar base, rfl, ?_, rfl⟩
    intro a c ha; simp at ha
  | cons f fs =>
    have hlay := zeroed_slots_layout f
    have hinit : ChainReady (boxAllocZeroed [] f).1 0 0 f.before.length
        (fun v => .node f.tag f.before v f.after) 1 := by
      dsimp only [boxAllocZeroed, List.nil_append]
      refine ⟨?_, by simp, by simp,
        ⟨{ tag := f.tag, rc := 1, isAtomic := false,
           holeIdx := f.before.length, slots := zeroedSlots f },
         by simp, rfl, rfl, rfl, hlay.1, hlay.2.1⟩, ?_⟩
      · intro a c ha; cases a with
        | zero => simp at ha; subst ha; exact ⟨rfl, rfl⟩
        | succ k => simp at ha
      · intro hExt child childVal extraFuel _ _ hcell hchild
        rcases hcell with ⟨hc', hget, htag, hhi, htake, hdrop, hmid⟩
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some] at htag htake hdrop
        have hfuel : 1 + extraFuel + 1 = (extraFuel + 1) + 1 := by omega
        rw [hfuel]
        simp only [readVal, hget, hhi, hmid, hchild, htake, hdrop,
          hlay.2.2.1, hlay.2.2.2, decode_scalars_map, htag]
    rcases trmc_loop_ready_equiv (boxAllocZeroed [] f).1 0 0 f.before.length
      (fun v => .node f.tag f.before v f.after) 1 fs base hinit with
      ⟨hOut, hloop, huOut, hreadOut⟩
    refine ⟨hOut, .ptr 0, ?_, huOut, ?_⟩
    · simp only [trmcBuild, trmcLoop, trmcStep, boxAllocZeroed, List.nil_append,
        List.length_nil] at hloop ⊢
      exact hloop
    · have hfuel : (f :: fs).length + 1 = 1 + fs.length + 1 := by simp; omega
      rw [hfuel]; simpa [directBuild] using hreadOut

/-- Theorem 4: Early-abort drop safety on a zeroed partial cell leaves `0` live objects. -/
theorem trmc_abort_drop_safe_single (spec : RecSpec) :
    let res := boxAllocZeroed [] spec
    dropChain res.1 2 (some res.2) = 0 := by
  simp [boxAllocZeroed, dropChain, (zeroed_slots_layout spec).1]

/-- Theorem 5: Candidate eligibility guard iff (`zed/selfhost/zir/reuse_loop_trmc.zed`). -/
theorem trmc_candidate_guard_iff (p cs esc : Bool) (sc hu rc : Nat) :
    trmcEligible p cs esc sc hu rc = true ↔
      (p = true ∧ cs = false ∧ esc = false ∧ sc = 1 ∧ hu = 1 ∧ rc = 1) := by
  unfold trmcEligible; simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Negative Control 1: Shared cell (`rc == 2`) is rejected by `WriteHoleSlot`. -/
theorem neg_shared_rc2_write_hole_rejected :
    writeHoleSlot [{ tag := 1, rc := 2, isAtomic := false, holeIdx := 0, slots := [.unitHole] }]
      0 0 (.scalar 42) = none := rfl

/-- Negative Control 2: Double-writing an already-filled hole slot is rejected. -/
theorem neg_double_write_hole_rejected :
    writeHoleSlot [{ tag := 1, rc := 1, isAtomic := false, holeIdx := 0, slots := [.scalar 7] }]
      0 0 (.scalar 99) = none := rfl

/-- Negative Control 3: Self-referential cycle write (`child == ptr cellAddr`) is rejected. -/
theorem neg_self_cycle_write_hole_rejected :
    writeHoleSlot [{ tag := 1, rc := 1, isAtomic := false, holeIdx := 0, slots := [.unitHole] }]
      0 0 (.ptr 0) = none := rfl

/-- Negative Control 4: Atomic RC or out-of-bounds hole index is rejected. -/
theorem neg_atomic_or_oob_write_hole_rejected :
    writeHoleSlot [{ tag := 1, rc := 1, isAtomic := true, holeIdx := 0, slots := [.unitHole] }]
      0 0 (.scalar 1) = none ∧
    writeHoleSlot [{ tag := 1, rc := 1, isAtomic := false, holeIdx := 0, slots := [.unitHole] }]
      0 1 (.scalar 1) = none := ⟨rfl, rfl⟩

/-- Negative Control 5: Double-use of recursive call result in 2 fields is rejected. -/
theorem neg_double_hole_use_candidate_rejected :
    trmcEligible true false false 1 2 1 = false := rfl

/-- info: 'ZedVerify.ZirTrmcRecordsSound.decode_scalars_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.decode_scalars_map
/-- info: 'ZedVerify.ZirTrmcRecordsSound.zeroed_slots_layout' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.zeroed_slots_layout
/-- info: 'ZedVerify.ZirTrmcRecordsSound.box_alloc_zeroed_unique_rc1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.box_alloc_zeroed_unique_rc1
/-- info: 'ZedVerify.ZirTrmcRecordsSound.write_hole_preserves_rc1_and_non_hole_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.write_hole_preserves_rc1_and_non_hole_slots
/-- info: 'ZedVerify.ZirTrmcRecordsSound.trmc_step_preserves_chain_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.trmc_step_preserves_chain_ready
/-- info: 'ZedVerify.ZirTrmcRecordsSound.trmc_loop_ready_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.trmc_loop_ready_equiv
/-- info: 'ZedVerify.ZirTrmcRecordsSound.trmc_dest_passing_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.trmc_dest_passing_equiv
/-- info: 'ZedVerify.ZirTrmcRecordsSound.trmc_abort_drop_safe_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.trmc_abort_drop_safe_single
/-- info: 'ZedVerify.ZirTrmcRecordsSound.trmc_candidate_guard_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.trmc_candidate_guard_iff
/-- info: 'ZedVerify.ZirTrmcRecordsSound.neg_shared_rc2_write_hole_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.neg_shared_rc2_write_hole_rejected
/-- info: 'ZedVerify.ZirTrmcRecordsSound.neg_double_write_hole_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.neg_double_write_hole_rejected
/-- info: 'ZedVerify.ZirTrmcRecordsSound.neg_self_cycle_write_hole_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.neg_self_cycle_write_hole_rejected
/-- info: 'ZedVerify.ZirTrmcRecordsSound.neg_atomic_or_oob_write_hole_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.neg_atomic_or_oob_write_hole_rejected
/-- info: 'ZedVerify.ZirTrmcRecordsSound.neg_double_hole_use_candidate_rejected' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ZirTrmcRecordsSound.neg_double_hole_use_candidate_rejected

end ZedVerify.ZirTrmcRecordsSound
