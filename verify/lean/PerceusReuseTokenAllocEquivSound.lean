/-
  Perceus Reuse-Token Allocation & Constructor Specialization Soundness
  Repository: ZedPL/zedc
  Module: verify/lean/PerceusReuseTokenAllocEquivSound.lean

  Formalizes Perceus's dynamic reuse-token protocol (`reset(x)` followed by
  `reuse(rt, tag, layout, fields)` and constructor-specialized selective-write
  reuse `reuseSpecialized`) and proves:
    1. Exact `reset(x)` semantics: `rc(x) = 1` returns `ReuseToken.slot x layout`
       and transitions `x` to a raw `resetSlot`, while `rc(x) > 1` decrements
       `rc(x)` in place and returns `ReuseToken.none`.
    2. Exact size & layout matching (`arity`, `align`, `totalWords`) with safe
       free + fresh-alloc fallback on layout mismatch.
    3. Zero stale-field exposure (poison-independence non-interference and zero
       lingering `resetSlot` entries).
    4. Exact deep observational equivalence (`ObsTree`) to reference
       `drop` + `allocFresh` across results, ambient roots, and `n`-step O(1)
       iterated in-place reuse loops.
    5. Constructor specialization soundness (selective tag/field write elision)
       and strict write-count reduction, plus negative controls.
-/

namespace ZedVerify.PerceusReuseTokenAllocEquivSound

/-! ## Section 1: Addresses, Layouts, Values, Cells & Heap State -/

abbrev Addr := Nat
abbrev Tag  := Nat
def headerWords : Nat := 2

structure Layout where
  arity : Nat
  align : Nat
  deriving DecidableEq

def Layout.totalWords (l : Layout) : Nat := headerWords + l.arity
def layoutMatches (src dst : Layout) : Bool := decide (src.arity = dst.arity ∧ src.align = dst.align)

inductive Val where
  | imm (n : Nat)
  | ptr (a : Addr)
  deriving DecidableEq

structure Cell where
  tag    : Tag
  layout : Layout
  fields : List Val
  rc     : Nat
  deriving DecidableEq

inductive HeapSlot where
  | freed
  | live (c : Cell)
  | resetSlot (layout : Layout) (staleTag : Tag) (staleFields : List Val)
  deriving DecidableEq

inductive ReuseToken where
  | none
  | slot (addr : Addr) (layout : Layout)
  deriving DecidableEq

structure Heap where
  mem      : Addr → HeapSlot
  nextAddr : Addr

def Heap.write (h : Heap) (a : Addr) (s : HeapSlot) : Heap :=
  { h with mem := fun b => if b = a then s else h.mem b }

def Heap.allocFresh (h : Heap) (tag : Tag) (layout : Layout) (fields : List Val) : Addr × Heap :=
  let a := h.nextAddr
  (a, { mem := fun b => if b = a then .live { tag, layout, fields, rc := 1 } else h.mem b,
        nextAddr := a + 1 })

def decValRc (h : Heap) : Val → Heap
  | .imm _ => h
  | .ptr a =>
    match h.mem a with
    | .live c =>
      if c.rc ≤ 1 then h.write a .freed else h.write a (.live { c with rc := c.rc - 1 })
    | _ => h

def dropFields (h : Heap) : List Val → Heap
  | []      => h
  | v :: vs => dropFields (decValRc h v) vs

def Heap.noResetSlots (h : Heap) : Prop := ∀ a l t fs, h.mem a ≠ .resetSlot l t fs

/-! ## Section 2: Perceus `reset`, `reuse`, and Reference `drop` + `allocFresh` -/

def reset (h : Heap) (x : Addr) : ReuseToken × Heap :=
  match h.mem x with
  | .live c =>
    if c.rc = 1 then
      (.slot x c.layout, (dropFields h c.fields).write x (.resetSlot c.layout c.tag c.fields))
    else if c.rc > 1 then (.none, h.write x (.live { c with rc := c.rc - 1 }))
    else (.none, h)
  | _ => (.none, h)

def drop (h : Heap) (x : Addr) : Heap :=
  match h.mem x with
  | .live c =>
    if c.rc = 1 then (dropFields h c.fields).write x .freed
    else if c.rc > 1 then h.write x (.live { c with rc := c.rc - 1 })
    else h
  | _ => h

def reuse (h : Heap) (rt : ReuseToken) (tag : Tag) (layout : Layout) (fields : List Val) :
    Addr × Heap :=
  match rt with
  | .none => h.allocFresh tag layout fields
  | .slot addr tokLayout =>
    if layoutMatches tokLayout layout then
      (addr, h.write addr (.live { tag, layout, fields, rc := 1 }))
    else
      (h.write addr .freed).allocFresh tag layout fields

def resetReuse (h : Heap) (x : Addr) (tag : Tag) (layout : Layout) (fields : List Val) :
    Addr × Heap :=
  let (rt, h1) := reset h x
  reuse h1 rt tag layout fields

def dropFresh (h : Heap) (x : Addr) (tag : Tag) (layout : Layout) (fields : List Val) :
    Addr × Heap :=
  (drop h x).allocFresh tag layout fields

/-! ## Section 3: Layout Matching & Core Heap Lemmas -/

/-- Theorem 1: Two layouts have equal total word size iff they have equal arity. -/
theorem layout_totalWords_eq_iff (l1 l2 : Layout) :
    l1.totalWords = l2.totalWords ↔ l1.arity = l2.arity := by
  unfold Layout.totalWords headerWords; omega

/-- Theorem 2: `layoutMatches` holds iff both arity and alignment match exactly. -/
theorem layoutMatches_iff (l1 l2 : Layout) :
    layoutMatches l1 l2 = true ↔ l1.arity = l2.arity ∧ l1.align = l2.align := by
  simp [layoutMatches]

/-- Theorem 3: `layoutMatches` is equivalent to exact `Layout` equality. -/
theorem layoutMatches_eq_iff (l1 l2 : Layout) : layoutMatches l1 l2 = true ↔ l1 = l2 := by
  rw [layoutMatches_iff]
  exact ⟨fun ⟨h1, h2⟩ => by cases l1; cases l2; simp_all, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- Theorem 4: `layoutMatches` is reflexive, symmetric, and transitive. -/
theorem layoutMatches_equiv :
    (∀ l, layoutMatches l l = true) ∧
    (∀ l1 l2, layoutMatches l1 l2 = true → layoutMatches l2 l1 = true) ∧
    (∀ l1 l2 l3, layoutMatches l1 l2 = true → layoutMatches l2 l3 = true →
      layoutMatches l1 l3 = true) :=
  ⟨fun l => (layoutMatches_eq_iff l l).mpr rfl,
   fun l1 l2 h => (layoutMatches_eq_iff l2 l1).mpr ((layoutMatches_eq_iff l1 l2).mp h).symm,
   fun l1 l2 l3 h12 h23 => (layoutMatches_eq_iff l1 l3).mpr
     (((layoutMatches_eq_iff l1 l2).mp h12).trans ((layoutMatches_eq_iff l2 l3).mp h23))⟩

@[simp] theorem heap_write_self (h : Heap) (a : Addr) (s : HeapSlot) : (h.write a s).mem a = s := by
  simp [Heap.write]
@[simp] theorem heap_write_ne (h : Heap) (a b : Addr) (s : HeapSlot) (hne : b ≠ a) :
    (h.write a s).mem b = h.mem b := by simp [Heap.write, hne]
@[simp] theorem heap_write_nextAddr (h : Heap) (a : Addr) (s : HeapSlot) :
    (h.write a s).nextAddr = h.nextAddr := rfl
@[simp] theorem heap_write_overwrite (h : Heap) (a : Addr) (s1 s2 : HeapSlot) :
    (h.write a s1).write a s2 = h.write a s2 := by
  cases h; simp only [Heap.write]; congr 1; funext b; by_cases hba : b = a <;> simp [hba]

private theorem decValRc_nextAddr (h : Heap) (v : Val) : (decValRc h v).nextAddr = h.nextAddr := by
  cases v with
  | imm _ => rfl
  | ptr a =>
    simp only [decValRc]
    cases h.mem a with
    | freed => rfl | resetSlot _ _ _ => rfl
    | live c => by_cases hrc : c.rc ≤ 1 <;> simp [hrc]

/-- Theorem 5: Releasing child references never advances `nextAddr`. -/
theorem dropFields_nextAddr (h : Heap) (vs : List Val) : (dropFields h vs).nextAddr = h.nextAddr := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih => simp only [dropFields]; rw [ih, decValRc_nextAddr]

private theorem decValRc_preserves_noResetSlots (h : Heap) (v : Val) (hnr : h.noResetSlots) :
    (decValRc h v).noResetSlots := by
  cases v with
  | imm _ => exact hnr
  | ptr a =>
    intro b l t fs; simp only [decValRc]
    cases h.mem a with
    | freed => exact hnr b l t fs | resetSlot _ _ _ => exact hnr b l t fs
    | live c => by_cases hrc : c.rc ≤ 1 <;> by_cases hba : b = a <;> simp [hrc, Heap.write, hba, hnr b l t fs]

private theorem dropFields_preserves_noResetSlots (h : Heap) (vs : List Val) (hnr : h.noResetSlots) :
    (dropFields h vs).noResetSlots := by
  induction vs generalizing h with
  | nil => exact hnr
  | cons v vs ih => exact ih (decValRc h v) (decValRc_preserves_noResetSlots h v hnr)

/-! ## Section 4: `reset` & `reuse` Operational Properties -/

/-- Theorem 6: `rc(x) = 1` returns `.slot x c.layout` and stores `.resetSlot` at `x`. -/
theorem reset_unique_returns_token (h : Heap) (x : Addr) (c : Cell)
    (hx : h.mem x = .live c) (hrc : c.rc = 1) :
    reset h x = (.slot x c.layout, (dropFields h c.fields).write x (.resetSlot c.layout c.tag c.fields)) := by
  simp [reset, hx, hrc]

/-- Theorem 7: `rc(x) > 1` returns `.none` and decrements `rc(x)` by 1. -/
theorem reset_shared_returns_none (h : Heap) (x : Addr) (c : Cell)
    (hx : h.mem x = .live c) (hrc : c.rc > 1) :
    reset h x = (.none, h.write x (.live { c with rc := c.rc - 1 })) := by
  have hne : c.rc ≠ 1 := by omega
  simp [reset, hx, hne, hrc]

/-- Theorem 8: Shared `reset` preserves tag, layout, and fields with `rc' ≥ 1`. -/
theorem reset_shared_preserves_tag_fields_layout (h : Heap) (x : Addr) (c : Cell)
    (hx : h.mem x = .live c) (hrc : c.rc > 1) :
    ∃ c', (reset h x).2.mem x = .live c' ∧ c'.tag = c.tag ∧ c'.layout = c.layout ∧
      c'.fields = c.fields ∧ c'.rc = c.rc - 1 ∧ c'.rc ≥ 1 := by
  rw [reset_shared_returns_none h x c hx hrc]
  exact ⟨{ c with rc := c.rc - 1 }, by simp, rfl, rfl, rfl, rfl, by show c.rc - 1 ≥ 1; omega⟩

/-- Theorem 9: For `rc(x) = 1`, `reset(x)` and `drop(x)` agree off `x` and on `nextAddr`. -/
theorem reset_unique_agrees_with_drop_off_target (h : Heap) (x : Addr) (c : Cell)
    (hx : h.mem x = .live c) (hrc : c.rc = 1) :
    (∀ a, a ≠ x → (reset h x).2.mem a = (drop h x).mem a) ∧ (reset h x).2.nextAddr = (drop h x).nextAddr := by
  simp only [reset, drop, hx, hrc, ↓reduceIte]
  exact ⟨fun a hne => by simp [Heap.write, hne], rfl⟩

/-- Theorem 10: For `rc(x) > 1`, `reset(x)` produces the exact same heap as `drop(x)`. -/
theorem reset_shared_eq_drop (h : Heap) (x : Addr) (c : Cell)
    (hx : h.mem x = .live c) (hrc : c.rc > 1) : (reset h x).2 = drop h x := by
  have hne : c.rc ≠ 1 := by omega
  simp [reset, drop, hx, hne, hrc]

/-- Theorem 11: `reuse` writes in place iff `rt = .slot addr tokLayout ∧ tokLayout = layout`. -/
theorem reuse_in_place_iff (h : Heap) (rt : ReuseToken) (tag : Tag) (layout : Layout) (fields : List Val) :
    (reuse h rt tag layout fields).2.nextAddr = h.nextAddr ↔
    ∃ addr tokLayout, rt = .slot addr tokLayout ∧ tokLayout = layout := by
  cases rt with
  | none => simp [reuse, Heap.allocFresh]
  | slot addr tokLayout =>
    unfold reuse
    by_cases hm : layoutMatches tokLayout layout = true
    · simp only [hm, ↓reduceIte, heap_write_nextAddr, true_iff]
      exact ⟨addr, tokLayout, rfl, (layoutMatches_eq_iff tokLayout layout).mp hm⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Heap.allocFresh, heap_write_nextAddr]
      exact ⟨fun hcontr => by simp at hcontr, fun ⟨_, _, hEq, hLay⟩ => by
        injection hEq with _ hTL; subst hTL; rw [hLay] at hm
        exact absurd ((layoutMatches_eq_iff layout layout).mpr rfl) hm⟩

/-- Theorem 12: In-place reuse guarantees exact arity, alignment, and total word-size match. -/
theorem reuse_in_place_exact_layout_match (h : Heap) (addr : Addr) (tokLayout : Layout)
    (tag : Tag) (layout : Layout) (fields : List Val)
    (hm : layoutMatches tokLayout layout = true) (hlen : fields.length = layout.arity) :
    let (p, h') := reuse h (.slot addr tokLayout) tag layout fields
    p = addr ∧ ∃ c', h'.mem p = .live c' ∧ c'.layout = tokLayout ∧
      c'.layout.arity = tokLayout.arity ∧ c'.layout.align = tokLayout.align ∧
      c'.layout.totalWords = tokLayout.totalWords ∧ c'.fields.length = tokLayout.arity ∧ c'.rc = 1 := by
  have hEq : tokLayout = layout := (layoutMatches_eq_iff tokLayout layout).mp hm
  simp only [reuse, hm, ↓reduceIte]
  exact ⟨trivial, { tag, layout, fields, rc := 1 }, by simp,
    hEq.symm, by rw [hEq], by rw [hEq], by rw [hEq], by rw [hlen, hEq], rfl⟩

/-- Theorem 13: In-place reuse has zero heap allocation growth (`nextAddr` unchanged). -/
theorem reuse_in_place_zero_alloc_growth (h : Heap) (addr : Addr) (tokLayout : Layout)
    (tag : Tag) (layout : Layout) (fields : List Val) (hm : layoutMatches tokLayout layout = true) :
    (reuse h (.slot addr tokLayout) tag layout fields).2.nextAddr = h.nextAddr := by simp [reuse, hm]

/-- Theorem 14: On layout mismatch, `reuse` frees the token slot and allocates freshly. -/
theorem reuse_mismatch_frees_and_allocates_fresh (h : Heap) (addr : Addr) (tokLayout : Layout)
    (tag : Tag) (layout : Layout) (fields : List Val) (hne : tokLayout ≠ layout) :
    reuse h (.slot addr tokLayout) tag layout fields = (h.write addr .freed).allocFresh tag layout fields := by
  have hm : layoutMatches tokLayout layout = false := by
    cases hcase : layoutMatches tokLayout layout with
    | false => rfl | true => exact absurd ((layoutMatches_eq_iff tokLayout layout).mp hcase) hne
  simp [reuse, hm]

/-- Theorem 15: Pairing `reset` with `reuse` leaves zero `resetSlot` entries in the heap. -/
theorem resetReuse_leaves_no_reset_slot (h : Heap) (x : Addr)
    (tag : Tag) (layout : Layout) (fields : List Val) (hnr : h.noResetSlots) :
    (resetReuse h x tag layout fields).2.noResetSlots := by
  unfold resetReuse reset
  cases hmx : h.mem x with
  | freed =>
    intro a l t fs; simp only [reuse, Heap.allocFresh]
    by_cases hax : a = h.nextAddr <;> simp [hax, hnr a l t fs]
  | resetSlot l0 t0 fs0 => exact absurd hmx (hnr x l0 t0 fs0)
  | live c =>
    by_cases hrc1 : c.rc = 1
    · simp only [hrc1, ↓reduceIte]
      have hnr1 := dropFields_preserves_noResetSlots h c.fields hnr
      by_cases hm : layoutMatches c.layout layout = true
      · simp only [reuse, hm, ↓reduceIte, heap_write_overwrite]
        intro a l t fs; by_cases hax : a = x <;> simp [hax, hnr1 a l t fs]
      · simp only [reuse, hm, Bool.false_eq_true, ↓reduceIte, heap_write_overwrite, Heap.allocFresh]
        intro a l t fs
        by_cases haN : a = (dropFields h c.fields).nextAddr
        · simp [haN]
        · by_cases hax : a = x
          · subst hax; simp [haN]
          · simp [haN, hax, hnr1 a l t fs]
    · by_cases hrcGt : c.rc > 1
      · simp only [hrc1, hrcGt, ↓reduceIte, reuse, Heap.allocFresh]
        intro a l t fs
        by_cases haN : a = h.nextAddr
        · simp [haN]
        · by_cases hax : a = x
          · subst hax; simp [haN]
          · simp [haN, hax, hnr a l t fs]
      · simp only [hrc1, hrcGt, ↓reduceIte, reuse, Heap.allocFresh]
        intro a l t fs; by_cases haN : a = h.nextAddr <;> simp [haN, hnr a l t fs]

/-! ## Section 5: Zero Stale-Field Exposure & Poison Independence -/

/-- Theorem 16: Reading any field `i` of the reused cell yields `fields[i]?`. -/
theorem reuse_cell_fields_exact (h : Heap) (rt : ReuseToken) (tag : Tag)
    (layout : Layout) (fields : List Val) (i : Nat) :
    let (p, h') := reuse h rt tag layout fields
    ∃ c', h'.mem p = .live c' ∧ c'.tag = tag ∧ c'.layout = layout ∧
      c'.fields[i]? = fields[i]? ∧ c'.rc = 1 := by
  cases rt with
  | none => simp [reuse, Heap.allocFresh]
  | slot addr tokLayout =>
    by_cases hm : layoutMatches tokLayout layout = true <;> simp [reuse, hm, Heap.allocFresh]

/-- Theorem 17 (Zero Stale-Field Exposure / Poison Independence): Replacing stale tag/fields
    with arbitrary poison values yields the exact same post-reuse pointer and heap. -/
theorem reuse_zero_stale_exposure_noninterference (h : Heap) (addr : Addr) (tokLayout : Layout)
    (staleTag poisonTag : Tag) (staleFields poisonFields : List Val)
    (newTag : Tag) (newLayout : Layout) (newFields : List Val) :
    reuse (h.write addr (.resetSlot tokLayout staleTag staleFields))
      (.slot addr tokLayout) newTag newLayout newFields =
    reuse (h.write addr (.resetSlot tokLayout poisonTag poisonFields))
      (.slot addr tokLayout) newTag newLayout newFields := by
  by_cases hm : layoutMatches tokLayout newLayout = true <;> simp [reuse, hm]

/-! ## Section 6: Exact Equivalence Between `resetReuse` and `dropFresh` -/

/-- Theorem 18: When `rc(x) > 1`, `resetReuse` is structurally identical to `dropFresh`. -/
theorem resetReuse_shared_eq_dropFresh (h : Heap) (x : Addr) (c : Cell)
    (tag : Tag) (layout : Layout) (fields : List Val) (hx : h.mem x = .live c) (hrc : c.rc > 1) :
    resetReuse h x tag layout fields = dropFresh h x tag layout fields := by
  have hne : c.rc ≠ 1 := by omega
  simp [resetReuse, dropFresh, reset, drop, reuse, hx, hne, hrc]

/-- Theorem 19: When `rc(x) = 1` and layout mismatches, `resetReuse = dropFresh`. -/
theorem resetReuse_mismatch_eq_dropFresh (h : Heap) (x : Addr) (c : Cell)
    (tag : Tag) (layout : Layout) (fields : List Val)
    (hx : h.mem x = .live c) (hrc : c.rc = 1) (hne : c.layout ≠ layout) :
    resetReuse h x tag layout fields = dropFresh h x tag layout fields := by
  have hm : layoutMatches c.layout layout = false := by
    cases hcase : layoutMatches c.layout layout with
    | false => rfl | true => exact absurd ((layoutMatches_eq_iff c.layout layout).mp hcase) hne
  simp [resetReuse, dropFresh, reset, drop, reuse, hx, hrc, hm]

/-- Theorem 20: When `rc(x) = 1` and layout matches, `resetReuse` and `dropFresh` agree off `{x, nextAddr}`. -/
theorem resetReuse_unique_match_agrees_off_pair (h : Heap) (x : Addr) (c : Cell)
    (tag : Tag) (layout : Layout) (fields : List Val)
    (hx : h.mem x = .live c) (hrc : c.rc = 1) (hm : c.layout = layout)
    (a : Addr) (hax : a ≠ x) (haN : a ≠ (dropFields h c.fields).nextAddr) :
    (resetReuse h x tag layout fields).2.mem a = (dropFresh h x tag layout fields).2.mem a := by
  have hlm : layoutMatches c.layout layout = true := (layoutMatches_eq_iff c.layout layout).mpr hm
  simp [resetReuse, dropFresh, reset, drop, reuse, hx, hrc, hlm, Heap.allocFresh, Heap.write, hax, haN]

/-- Theorem 21: Across all regimes, the cell at `pOpt` equals the cell at `pRef`. -/
theorem resetReuse_same_result_cell (h : Heap) (x : Addr)
    (tag : Tag) (layout : Layout) (fields : List Val) :
    let (pOpt, hOpt) := resetReuse h x tag layout fields
    let (pRef, hRef) := dropFresh h x tag layout fields
    hOpt.mem pOpt = hRef.mem pRef := by
  unfold resetReuse dropFresh reset drop
  cases hmx : h.mem x with
  | freed => simp [reuse, Heap.allocFresh]
  | resetSlot _ _ _ => simp [reuse, Heap.allocFresh]
  | live c =>
    by_cases hrc1 : c.rc = 1
    · by_cases hm : layoutMatches c.layout layout = true <;> simp [hrc1, reuse, hm, Heap.allocFresh]
    · by_cases hrcGt : c.rc > 1 <;> simp [hrc1, hrcGt, reuse, Heap.allocFresh]

/-! ## Section 7: Deep Observational Equivalence (`ObsTree`) -/

inductive ObsTree where
  | cutoff
  | imm (n : Nat)
  | dangling
  | node (tag : Tag) (layout : Layout) (children : List ObsTree)

def observe : Nat → Heap → Val → ObsTree
  | 0, _, _ => .cutoff
  | _ + 1, _, .imm n => .imm n
  | d + 1, h, .ptr a =>
    match h.mem a with
    | .live c => .node c.tag c.layout (c.fields.map (observe d h))
    | _       => .dangling

def avoidsAddr : Nat → Heap → Addr → Val → Prop
  | 0, _, _, _ => True
  | _ + 1, _, _, .imm _ => True
  | d + 1, h, bad, .ptr a =>
    a ≠ bad ∧
    match h.mem a with
    | .live c => ∀ v ∈ c.fields, avoidsAddr d h bad v
    | _       => True

private theorem avoidsAddr_down (d : Nat) (h : Heap) (bad : Addr) :
    ∀ u, avoidsAddr (d + 1) h bad u → avoidsAddr d h bad u := by
  induction d with
  | zero => intro _ _; trivial
  | succ k ih =>
    intro u hu
    cases u with
    | imm _ => trivial
    | ptr a =>
      simp only [avoidsAddr] at hu ⊢; refine ⟨hu.1, ?_⟩
      cases hma : h.mem a with
      | freed => trivial | resetSlot _ _ _ => trivial
      | live c => rw [hma] at hu; exact fun w hw => ih w (hu.2 w hw)

/-- Theorem 22 (Heap Agreement): Heaps agreeing outside `{a1, a2}` give equal `observe` on avoiding roots. -/
theorem observe_eq_of_agree_off_pair (d : Nat) (h1 h2 : Heap) (a1 a2 : Addr)
    (hAgree : ∀ a, a ≠ a1 → a ≠ a2 → h1.mem a = h2.mem a) :
    ∀ v, avoidsAddr d h1 a1 v → avoidsAddr d h1 a2 v → observe d h1 v = observe d h2 v := by
  induction d with
  | zero => intro _ _ _; rfl
  | succ d ih =>
    intro v hAv1 hAv2
    cases v with
    | imm _ => rfl
    | ptr a =>
      simp only [avoidsAddr] at hAv1 hAv2
      obtain ⟨hne1, hSub1⟩ := hAv1; obtain ⟨hne2, hSub2⟩ := hAv2
      have hMem : h1.mem a = h2.mem a := hAgree a hne1 hne2
      simp only [observe]; rw [← hMem]
      cases hma : h1.mem a with
      | freed => rfl | resetSlot _ _ _ => rfl
      | live c =>
        rw [hma] at hSub1 hSub2; simp only []; congr 1
        have hMap : ∀ (vs : List Val), (∀ u ∈ vs, avoidsAddr d h1 a1 u) →
            (∀ u ∈ vs, avoidsAddr d h1 a2 u) → vs.map (observe d h1) = vs.map (observe d h2) := by
          intro vs h1s h2s
          induction vs with
          | nil => rfl
          | cons u us ihL =>
            simp only [List.map]; congr 1
            · exact ih u (h1s u (List.mem_cons_self ..)) (h2s u (List.mem_cons_self ..))
            · exact ihL (fun w hw => h1s w (List.mem_cons_of_mem u hw))
                        (fun w hw => h2s w (List.mem_cons_of_mem u hw))
        exact hMap c.fields hSub1 hSub2

/-- Theorem 23 (Ambient Root ObsEquiv): Any ambient root `r` avoiding `{x, nextAddr}` has identical `ObsTree`. -/
theorem resetReuse_ambient_root_obs_equiv (h : Heap) (x : Addr)
    (tag : Tag) (layout : Layout) (fields : List Val) (d : Nat) (r : Val)
    (hAvX : ∀ c, h.mem x = .live c → c.rc = 1 →
      avoidsAddr d (dropFields h c.fields) x r ∧
      avoidsAddr d (dropFields h c.fields) (dropFields h c.fields).nextAddr r) :
    observe d (resetReuse h x tag layout fields).2 r =
    observe d (dropFresh h x tag layout fields).2 r := by
  cases hmx : h.mem x with
  | freed => simp [resetReuse, dropFresh, reset, drop, reuse, hmx]
  | resetSlot _ _ _ => simp [resetReuse, dropFresh, reset, drop, reuse, hmx]
  | live c =>
    by_cases hrc1 : c.rc = 1
    · by_cases hm : c.layout = layout
      · obtain ⟨hX, hN⟩ := hAvX c hmx hrc1
        have hlm : layoutMatches c.layout layout = true := (layoutMatches_eq_iff c.layout layout).mpr hm
        have h1 := observe_eq_of_agree_off_pair d (dropFields h c.fields)
          (resetReuse h x tag layout fields).2 x (dropFields h c.fields).nextAddr
          (fun a hax _ => by simp [resetReuse, reset, reuse, hmx, hrc1, hlm, Heap.write, hax]) r hX hN
        have h2 := observe_eq_of_agree_off_pair d (dropFields h c.fields)
          (dropFresh h x tag layout fields).2 x (dropFields h c.fields).nextAddr
          (fun a hax haN => by simp [dropFresh, drop, Heap.allocFresh, hmx, hrc1, Heap.write, hax, haN]) r hX hN
        rw [← h1, h2]
      · rw [resetReuse_mismatch_eq_dropFresh h x c tag layout fields hmx hrc1 hm]
    · by_cases hrcGt : c.rc > 1
      · rw [resetReuse_shared_eq_dropFresh h x c tag layout fields hmx hrcGt]
      · simp [resetReuse, dropFresh, reset, drop, reuse, hmx, hrc1, hrcGt]

/-- Theorem 24 (Result ObsEquiv — Main Theorem): Across all three regimes, `resetReuse` and `dropFresh`
    return observationally identical `ObsTree`s at every depth `d`. -/
theorem resetReuse_result_obs_equiv (h : Heap) (x : Addr)
    (tag : Tag) (layout : Layout) (fields : List Val) (d : Nat)
    (hFieldsAv : ∀ c, h.mem x = .live c → c.rc = 1 →
      ∀ v ∈ fields, avoidsAddr d (dropFields h c.fields) x v ∧
        avoidsAddr d (dropFields h c.fields) (dropFields h c.fields).nextAddr v) :
    let (pOpt, hOpt) := resetReuse h x tag layout fields
    let (pRef, hRef) := dropFresh h x tag layout fields
    observe d hOpt (.ptr pOpt) = observe d hRef (.ptr pRef) := by
  cases d with
  | zero => rfl
  | succ d =>
    cases hmx : h.mem x with
    | freed => simp [resetReuse, dropFresh, reset, drop, reuse, hmx]
    | resetSlot _ _ _ => simp [resetReuse, dropFresh, reset, drop, reuse, hmx]
    | live c =>
      by_cases hrc1 : c.rc = 1
      · by_cases hm : c.layout = layout
        · have hlm : layoutMatches c.layout layout = true := (layoutMatches_eq_iff c.layout layout).mpr hm
          let hBase := dropFields h c.fields
          let cNew : Cell := { tag, layout, fields, rc := 1 }
          let hOpt' : Heap := hBase.write x (.live cNew)
          let hRef' : Heap := {
            mem := fun b => if b = hBase.nextAddr then .live cNew else (hBase.write x .freed).mem b,
            nextAddr := hBase.nextAddr + 1 }
          simp only [resetReuse, dropFresh, reset, drop, reuse, hmx, hrc1, ↓reduceIte,
            hlm, heap_write_overwrite, Heap.allocFresh, heap_write_nextAddr, observe, heap_write_self]
          congr 1
          have hSub : ∀ (vs : List Val),
              (∀ v ∈ vs, avoidsAddr (d + 1) hBase x v ∧ avoidsAddr (d + 1) hBase hBase.nextAddr v) →
              vs.map (observe d hOpt') = vs.map (observe d hRef') := by
            intro vs hvs
            induction vs with
            | nil => rfl
            | cons u us ihL =>
              simp only [List.map]; congr 1
              · obtain ⟨hX, hN⟩ := hvs u (List.mem_cons_self ..)
                have e1 := observe_eq_of_agree_off_pair d hBase hOpt' x hBase.nextAddr
                  (fun a hax _ => by simp [hOpt', Heap.write, hax]) u
                  (avoidsAddr_down d hBase x u hX) (avoidsAddr_down d hBase hBase.nextAddr u hN)
                have e2 := observe_eq_of_agree_off_pair d hBase hRef' x hBase.nextAddr
                  (fun a hax haN => by simp [hRef', Heap.write, hax, haN]) u
                  (avoidsAddr_down d hBase x u hX) (avoidsAddr_down d hBase hBase.nextAddr u hN)
                rw [← e1, e2]
              · exact ihL (fun w hw => hvs w (List.mem_cons_of_mem u hw))
          exact hSub fields (hFieldsAv c hmx hrc1)
        · rw [resetReuse_mismatch_eq_dropFresh h x c tag layout fields hmx hrc1 hm]
      · by_cases hrcGt : c.rc > 1
        · rw [resetReuse_shared_eq_dropFresh h x c tag layout fields hmx hrcGt]
        · simp [resetReuse, dropFresh, reset, drop, reuse, hmx, hrc1, hrcGt]

/-- Theorem 25 (Full Program-State ObsEquiv): Observing `(result :: env)` is identical. -/
theorem resetReuse_env_obs_equiv (h : Heap) (x : Addr)
    (tag : Tag) (layout : Layout) (fields : List Val) (d : Nat) (env : List Val)
    (hFieldsAv : ∀ c, h.mem x = .live c → c.rc = 1 →
      ∀ v ∈ fields, avoidsAddr d (dropFields h c.fields) x v ∧
        avoidsAddr d (dropFields h c.fields) (dropFields h c.fields).nextAddr v)
    (hEnvAv : ∀ r ∈ env, ∀ c, h.mem x = .live c → c.rc = 1 →
      avoidsAddr d (dropFields h c.fields) x r ∧
      avoidsAddr d (dropFields h c.fields) (dropFields h c.fields).nextAddr r) :
    let (pOpt, hOpt) := resetReuse h x tag layout fields
    let (pRef, hRef) := dropFresh h x tag layout fields
    (Val.ptr pOpt :: env).map (observe d hOpt) = (Val.ptr pRef :: env).map (observe d hRef) := by
  simp only [List.map]; congr 1
  · exact resetReuse_result_obs_equiv h x tag layout fields d hFieldsAv
  · induction env with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map]; congr 1
      · exact resetReuse_ambient_root_obs_equiv h x tag layout fields d r (hEnvAv r (List.mem_cons_self ..))
      · exact ih (fun u hu => hEnvAv u (List.mem_cons_of_mem r hu))

/-! ## Section 8: Constructor Specialization (Partial-Write Reuse) -/

def applyFieldMask (mask : Nat → Bool) (oldFields newFields : List Val) : List Val :=
  let rec go (idx : Nat) : List Val → List Val → List Val
    | [], _ => []
    | _, [] => []
    | o :: os, n :: ns => (if mask idx then n else o) :: go (idx + 1) os ns
  go 0 oldFields newFields

def countMaskWrites (mask : Nat → Bool) : Nat → Nat
  | 0     => 0
  | k + 1 => countMaskWrites mask k + (if mask k then 1 else 0)

def MaskSound (mask : Nat → Bool) (oldFields newFields : List Val) : Prop :=
  oldFields.length = newFields.length ∧ ∀ i, mask i = false → oldFields[i]? = newFields[i]?

def reuseSpecialized (h : Heap) (rt : ReuseToken) (writeTag : Bool) (mask : Nat → Bool)
    (tag : Tag) (layout : Layout) (fields : List Val) : Addr × Heap :=
  match rt with
  | .none => h.allocFresh tag layout fields
  | .slot addr tokLayout =>
    if layoutMatches tokLayout layout then
      match h.mem addr with
      | .resetSlot _ staleTag staleFields =>
        let finalTag := if writeTag then tag else staleTag
        let finalFields := applyFieldMask mask staleFields fields
        (addr, h.write addr (.live { tag := finalTag, layout, fields := finalFields, rc := 1 }))
      | _ => (addr, h.write addr (.live { tag, layout, fields, rc := 1 }))
    else (h.write addr .freed).allocFresh tag layout fields

def resetReuseSpecialized (h : Heap) (x : Addr) (writeTag : Bool) (mask : Nat → Bool)
    (tag : Tag) (layout : Layout) (fields : List Val) : Addr × Heap :=
  let (rt, h1) := reset h x
  reuseSpecialized h1 rt writeTag mask tag layout fields

private theorem applyFieldMask_go_length (mask : Nat → Bool) (idx : Nat)
    (os ns : List Val) (hlen : os.length = ns.length) :
    (applyFieldMask.go mask idx os ns).length = ns.length := by
  induction os generalizing idx ns with
  | nil => cases ns with | nil => rfl | cons _ _ => simp at hlen
  | cons o os ih =>
    cases ns with
    | nil => simp at hlen
    | cons n ns => simp only [applyFieldMask.go, List.length]; rw [ih (idx + 1) ns (by simpa using hlen)]

/-- Theorem 26: `applyFieldMask` preserves the exact arity / field list length. -/
theorem applyFieldMask_length (mask : Nat → Bool) (oldFields newFields : List Val)
    (hlen : oldFields.length = newFields.length) :
    (applyFieldMask mask oldFields newFields).length = newFields.length :=
  applyFieldMask_go_length mask 0 oldFields newFields hlen

private theorem applyFieldMask_go_sound (mask : Nat → Bool) (idx : Nat)
    (os ns : List Val) (hlen : os.length = ns.length)
    (hs : ∀ k, mask (idx + k) = false → os[k]? = ns[k]?) :
    applyFieldMask.go mask idx os ns = ns := by
  induction os generalizing idx ns with
  | nil => cases ns with | nil => rfl | cons _ _ => simp at hlen
  | cons o os ih =>
    cases ns with
    | nil => simp at hlen
    | cons n ns =>
      simp only [applyFieldMask.go]
      have hHead : (if mask idx then n else o) = n := by
        cases hm : mask idx with
        | true => rfl
        | false => have h0 := hs 0 (by simpa using hm); simp at h0; exact h0
      have hTail : applyFieldMask.go mask (idx + 1) os ns = ns := by
        apply ih (idx + 1) ns (by simpa using hlen)
        intro k hk
        have hIdx : idx + (k + 1) = idx + 1 + k := by omega
        simpa using hs (k + 1) (hIdx ▸ hk)
      rw [hHead, hTail]

/-- Theorem 27: Under `MaskSound`, `applyFieldMask` produces the exact `newFields`. -/
theorem applyFieldMask_sound (mask : Nat → Bool) (oldFields newFields : List Val)
    (hs : MaskSound mask oldFields newFields) :
    applyFieldMask mask oldFields newFields = newFields :=
  applyFieldMask_go_sound mask 0 oldFields newFields hs.1 (fun k hk => hs.2 k (by simpa using hk))

/-- Theorem 28 (Constructor Specialization Soundness): Valid `reuseSpecialized` equals full `reuse`. -/
theorem reuseSpecialized_eq_reuse (h : Heap) (rt : ReuseToken)
    (writeTag : Bool) (mask : Nat → Bool) (tag : Tag) (layout : Layout) (fields : List Val)
    (hSpec : ∀ addr tokLayout l0 staleTag staleFields,
      rt = .slot addr tokLayout → h.mem addr = .resetSlot l0 staleTag staleFields →
      (writeTag = false → staleTag = tag) ∧ MaskSound mask staleFields fields) :
    reuseSpecialized h rt writeTag mask tag layout fields = reuse h rt tag layout fields := by
  cases rt with
  | none => rfl
  | slot addr tokLayout =>
    unfold reuseSpecialized reuse
    by_cases hm : layoutMatches tokLayout layout = true
    · simp only [hm, ↓reduceIte]
      cases hma : h.mem addr with
      | freed => rfl | live _ => rfl
      | resetSlot l0 staleTag staleFields =>
        obtain ⟨hTag, hMask⟩ := hSpec addr tokLayout l0 staleTag staleFields rfl hma
        have hFT : (if writeTag then tag else staleTag) = tag := by
          cases wt : writeTag with | true => rfl | false => exact hTag wt
        simp [hFT, applyFieldMask_sound mask staleFields fields hMask]
    · simp [hm]

/-- Theorem 29 (Zero Stale-Field Exposure under Specialization): Field `i` equals `fields[i]?`. -/
theorem reuseSpecialized_zero_stale_exposure (h : Heap) (rt : ReuseToken)
    (writeTag : Bool) (mask : Nat → Bool) (tag : Tag) (layout : Layout) (fields : List Val) (i : Nat)
    (hSpec : ∀ addr tokLayout l0 staleTag staleFields,
      rt = .slot addr tokLayout → h.mem addr = .resetSlot l0 staleTag staleFields →
      (writeTag = false → staleTag = tag) ∧ MaskSound mask staleFields fields) :
    let (p, h') := reuseSpecialized h rt writeTag mask tag layout fields
    ∃ c', h'.mem p = .live c' ∧ c'.tag = tag ∧ c'.layout = layout ∧
      c'.fields[i]? = fields[i]? ∧ c'.rc = 1 := by
  rw [reuseSpecialized_eq_reuse h rt writeTag mask tag layout fields hSpec]
  exact reuse_cell_fields_exact h rt tag layout fields i

/-- Theorem 30 (End-to-End Specialized Reuse ObsEquiv): `resetReuseSpecialized` matches `dropFresh`. -/
theorem resetReuseSpecialized_obs_equiv_dropFresh (h : Heap) (x : Addr)
    (writeTag : Bool) (mask : Nat → Bool) (tag : Tag) (layout : Layout) (fields : List Val) (d : Nat)
    (hSpec : ∀ c, h.mem x = .live c → c.rc = 1 →
      (writeTag = false → c.tag = tag) ∧ MaskSound mask c.fields fields)
    (hFieldsAv : ∀ c, h.mem x = .live c → c.rc = 1 →
      ∀ v ∈ fields, avoidsAddr d (dropFields h c.fields) x v ∧
        avoidsAddr d (dropFields h c.fields) (dropFields h c.fields).nextAddr v) :
    let (pOpt, hOpt) := resetReuseSpecialized h x writeTag mask tag layout fields
    let (pRef, hRef) := dropFresh h x tag layout fields
    observe d hOpt (.ptr pOpt) = observe d hRef (.ptr pRef) := by
  have hEq : resetReuseSpecialized h x writeTag mask tag layout fields =
             resetReuse h x tag layout fields := by
    unfold resetReuseSpecialized resetReuse
    cases hmx : h.mem x with
    | freed => simp [reset, hmx, reuseSpecialized, reuse]
    | resetSlot _ _ _ => simp [reset, hmx, reuseSpecialized, reuse]
    | live c =>
      by_cases hrc1 : c.rc = 1
      · rw [reset_unique_returns_token h x c hmx hrc1]
        apply reuseSpecialized_eq_reuse
        intro addr tokLayout l0 staleTag staleFields hTok hMem
        injection hTok with hAddr _; subst hAddr
        simp [Heap.write] at hMem; obtain ⟨_, rfl, rfl⟩ := hMem; exact hSpec c hmx hrc1
      · by_cases hrcGt : c.rc > 1
        · rw [reset_shared_returns_none h x c hmx hrcGt]; rfl
        · simp [reset, hmx, hrc1, hrcGt, reuseSpecialized, reuse]
  rw [hEq]
  exact resetReuse_result_obs_equiv h x tag layout fields d hFieldsAv

/-- Theorem 31 (Write-Count Reduction): `countMaskWrites ≤ arity`, strict when any field is preserved. -/
theorem countMaskWrites_bounds (mask : Nat → Bool) (arity : Nat) :
    countMaskWrites mask arity ≤ arity ∧
    ((∃ i, i < arity ∧ mask i = false) → countMaskWrites mask arity < arity) := by
  induction arity with
  | zero => exact ⟨Nat.le_refl 0, fun ⟨_, hi, _⟩ => by omega⟩
  | succ k ih =>
    obtain ⟨hLe, hLt⟩ := ih
    refine ⟨by simp only [countMaskWrites]; cases mask k <;> simp <;> omega, ?_⟩
    rintro ⟨i, hi, hmi⟩
    simp only [countMaskWrites]
    by_cases hik : i = k
    · subst hik; rw [hmi]; simp; omega
    · have hStrict := hLt ⟨i, by omega, hmi⟩; cases mask k <;> simp <;> omega

/-! ## Section 9: Iterated `n`-Step In-Place Reuse Loop (O(1) Footprint) -/

def iterResetReuse (layout : Layout) (stepTag : Nat → Tag) (stepFields : Nat → List Val) :
    Nat → Addr → Heap → Addr × Heap
  | 0, x, h     => (x, h)
  | n + 1, x, h =>
    let (x', h') := resetReuse h x (stepTag n) layout (stepFields n)
    iterResetReuse layout stepTag stepFields n x' h'

def iterDropFresh (layout : Layout) (stepTag : Nat → Tag) (stepFields : Nat → List Val) :
    Nat → Addr → Heap → Addr × Heap
  | 0, x, h     => (x, h)
  | n + 1, x, h =>
    let (x', h') := dropFresh h x (stepTag n) layout (stepFields n)
    iterDropFresh layout stepTag stepFields n x' h'

def allImm (vs : List Val) : Prop := ∀ v ∈ vs, ∃ m, v = Val.imm m

private theorem dropFields_allImm (h : Heap) (vs : List Val) (hImm : allImm vs) :
    dropFields h vs = h := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨m, rfl⟩ := hImm v (List.mem_cons_self ..)
    exact ih (fun u hu => hImm u (List.mem_cons_of_mem _ hu))

/-- Theorem 32 (O(1) Footprint vs O(n) Allocation): `iterResetReuse` keeps `nextAddr` constant. -/
theorem iterated_resetReuse_zero_alloc_vs_dropFresh
    (layout : Layout) (stepTag : Nat → Tag) (stepFields : Nat → List Val)
    (hStepImm : ∀ k, allImm (stepFields k)) :
    ∀ (n : Nat) (x : Addr) (h : Heap) (c : Cell),
      h.mem x = .live c → c.rc = 1 → c.layout = layout → allImm c.fields →
      (iterResetReuse layout stepTag stepFields n x h).1 = x ∧
      (iterResetReuse layout stepTag stepFields n x h).2.nextAddr = h.nextAddr ∧
      (iterDropFresh layout stepTag stepFields n x h).2.nextAddr = h.nextAddr + n := by
  intro n
  induction n with
  | zero => intro x h c _ _ _ _; exact ⟨rfl, rfl, (Nat.add_zero h.nextAddr).symm⟩
  | succ k ih =>
    intro x h c hx hrc hlay hImm
    have hDrop := dropFields_allImm h c.fields hImm
    have hlm : layoutMatches c.layout layout = true := (layoutMatches_eq_iff c.layout layout).mpr hlay
    let c' : Cell := { tag := stepTag k, layout, fields := stepFields k, rc := 1 }
    have hStepOpt : resetReuse h x (stepTag k) layout (stepFields k) = (x, h.write x (.live c')) := by
      simp [resetReuse, reset, reuse, hx, hrc, hDrop, hlm, c']
    have hStepRef : dropFresh h x (stepTag k) layout (stepFields k) =
        (h.nextAddr, { mem := fun b => if b = h.nextAddr then .live c' else (h.write x .freed).mem b,
                       nextAddr := h.nextAddr + 1 }) := by
      simp [dropFresh, drop, Heap.allocFresh, hx, hrc, hDrop, c']
    simp only [iterResetReuse, iterDropFresh, hStepOpt, hStepRef]
    have ihOpt := ih x (h.write x (.live c')) c' (by simp) rfl rfl (hStepImm k)
    have ihRef := ih h.nextAddr
      { mem := fun b => if b = h.nextAddr then .live c' else (h.write x .freed).mem b,
        nextAddr := h.nextAddr + 1 } c' (by simp) rfl rfl (hStepImm k)
    refine ⟨ihOpt.1, by simpa using ihOpt.2.1, ?_⟩
    have hN : (iterDropFresh layout stepTag stepFields k h.nextAddr
      { mem := fun b => if b = h.nextAddr then .live c' else (h.write x .freed).mem b,
        nextAddr := h.nextAddr + 1 }).2.nextAddr = (h.nextAddr + 1) + k := ihRef.2.2
    rw [hN]; exact Nat.add_right_comm h.nextAddr 1 k

/-- Theorem 33 (Iterated `n`-Step ObsEquiv): `iterResetReuse` and `iterDropFresh` yield equal `ObsTree`s. -/
theorem iterated_resetReuse_obs_equiv
    (layout : Layout) (stepTag : Nat → Tag) (stepFields : Nat → List Val)
    (hStepImm : ∀ k, allImm (stepFields k)) :
    ∀ (n : Nat) (p1 p2 : Addr) (h1 h2 : Heap) (c : Cell) (d : Nat),
      h1.mem p1 = .live c → h2.mem p2 = .live c →
      c.rc = 1 → c.layout = layout → allImm c.fields →
      observe d (iterResetReuse layout stepTag stepFields n p1 h1).2
        (.ptr (iterResetReuse layout stepTag stepFields n p1 h1).1) =
      observe d (iterDropFresh layout stepTag stepFields n p2 h2).2
        (.ptr (iterDropFresh layout stepTag stepFields n p2 h2).1) := by
  intro n
  induction n with
  | zero =>
    intro p1 p2 h1 h2 c d hm1 hm2 _ _ hImm
    cases d with
    | zero => rfl
    | succ d' =>
      simp only [iterResetReuse, iterDropFresh, observe, hm1, hm2]; congr 1
      have hMapImm : ∀ (vs : List Val), allImm vs →
          vs.map (observe d' h1) = vs.map (observe d' h2) := by
        intro vs hvs
        induction vs with
        | nil => rfl
        | cons u us ihL =>
          obtain ⟨val, rfl⟩ := hvs u (List.mem_cons_self ..)
          simp only [List.map]; congr 1
          · cases d' <;> rfl
          · exact ihL (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
      exact hMapImm c.fields hImm
  | succ k ih =>
    intro p1 p2 h1 h2 c d hm1 hm2 hrc hlay hImm
    have hD1 := dropFields_allImm h1 c.fields hImm
    have hD2 := dropFields_allImm h2 c.fields hImm
    have hlm : layoutMatches c.layout layout = true := (layoutMatches_eq_iff c.layout layout).mpr hlay
    let c' : Cell := { tag := stepTag k, layout, fields := stepFields k, rc := 1 }
    have s1 : resetReuse h1 p1 (stepTag k) layout (stepFields k) = (p1, h1.write p1 (.live c')) := by
      simp [resetReuse, reset, reuse, hm1, hrc, hD1, hlm, c']
    have s2 : dropFresh h2 p2 (stepTag k) layout (stepFields k) =
        (h2.nextAddr, { mem := fun b => if b = h2.nextAddr then .live c' else (h2.write p2 .freed).mem b,
                        nextAddr := h2.nextAddr + 1 }) := by
      simp [dropFresh, drop, Heap.allocFresh, hm2, hrc, hD2, c']
    simp only [iterResetReuse, iterDropFresh, s1, s2]
    exact ih p1 h2.nextAddr _ _ c' d (by simp) (by simp) rfl rfl (hStepImm k)

/-! ## Section 10: Negative Controls -/

/-- Theorem 34 (Negative Control 1): Omitting `rc = 1` check corrupts live aliases. -/
theorem neg_shared_inplace_corrupts_alias :
    let lay : Layout := { arity := 1, align := 8 }
    let orig : Cell := { tag := 1, layout := lay, fields := [.imm 42], rc := 2 }
    let h : Heap := { mem := fun a => if a = 0 then .live orig else .freed, nextAddr := 1 }
    let hUnsafe := h.write 0 (.live { tag := 2, layout := lay, fields := [.imm 99], rc := 1 })
    observe 2 hUnsafe (.ptr 0) ≠ observe 2 (resetReuse h 0 2 lay [.imm 99]).2 (.ptr 0) := by
  dsimp only; intro hEq
  simp [observe, resetReuse, reset, reuse, Heap.write, Heap.allocFresh] at hEq

/-- Theorem 35 (Negative Control 2): Layout mismatch guard rejects undersized slot. -/
theorem neg_mismatch_inplace_violates_layout :
    let smallLay : Layout := { arity := 1, align := 8 }
    let bigLay   : Layout := { arity := 2, align := 8 }
    let h : Heap := { mem := fun a =>
      if a = 0 then .resetSlot smallLay 1 [.imm 10] else .freed, nextAddr := 1 }
    layoutMatches smallLay bigLay = false ∧
    (reuse h (.slot 0 smallLay) 2 bigLay [.imm 20, .imm 30]).1 = 1 ∧
    (reuse h (.slot 0 smallLay) 2 bigLay [.imm 20, .imm 30]).2.mem 0 = .freed := by decide

/-- Theorem 36 (Negative Control 3): Unsound specialization mask leaks stale field `777`. -/
theorem neg_unsound_mask_exposes_stale_field :
    let lay : Layout := { arity := 2, align := 8 }
    let h : Heap := { mem := fun a =>
      if a = 0 then .resetSlot lay 1 [.imm 777, .imm 2] else .freed, nextAddr := 1 }
    let badMask : Nat → Bool := fun i => i ≠ 0
    observe 2 (reuseSpecialized h (.slot 0 lay) false badMask 1 lay [.imm 999, .imm 2]).2
      (.ptr (reuseSpecialized h (.slot 0 lay) false badMask 1 lay [.imm 999, .imm 2]).1) ≠
    observe 2 (reuse h (.slot 0 lay) 1 lay [.imm 999, .imm 2]).2
      (.ptr (reuse h (.slot 0 lay) 1 lay [.imm 999, .imm 2]).1) := by
  dsimp only; intro hEq
  simp [observe, reuseSpecialized, reuse, applyFieldMask, applyFieldMask.go, Heap.write, layoutMatches] at hEq

end ZedVerify.PerceusReuseTokenAllocEquivSound
