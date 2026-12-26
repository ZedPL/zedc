/-
  IrOptV13FipReuseStackPromoteSound.lean
  V13 FIP Drop-Alloc Reuse Fusion & Non-Escaping Stack Promotion Soundness.

  Zero-trust Lean 4.36 formalization (pure Lean 4 core + Init, zero external imports):
    1. Perceus RC heap model (`rcAlloc`, `rcDup`, `rcDrop`, `rcReadField`, `rcWriteField`),
       well-formedness (`HeapWF`), live-cell accounting (`liveCount`), and UAF safety.
    2. V13 FIP drop-before-alloc reuse fusion (`fipDropAllocReuse`): in-place reuse when
       uniquely owned (`rc = 1`) and size-compatible, exact fallback when shared or
       size-mismatched, zero heap growth on reuse chains, and observational equivalence
       (`HeapObsEq`) to unoptimized `dropThenAlloc`.
    3. Non-escaping small-struct stack promotion (`execRegionStack` vs `execRegionHeap`):
       static RC-balance & escape verifier (`checkRegionOps`), exact trace observational
       equivalence, zero UAF, zero leaks, and heap preservation.
    4. Combined V13 pipeline composition (stack promotion + FIP drop-alloc reuse).
    5. Negative counterexample & rejection theorems proving necessity of every safety guard.
-/

namespace ZedVerify.IrOptV13FipReuseStackPromoteSound

/-! ## 1. Perceus RC Heap & Struct Cell Semantics -/

abbrev Word := Int
abbrev Addr := Nat
abbrev TypeTag := Nat
structure StructLayout where
  tag : TypeTag
  arity : Nat
  sizeBytes : Nat
  deriving Repr, DecidableEq
structure Cell where
  rc : Nat
  layout : StructLayout
  fields : List Word
  deriving Repr, DecidableEq
structure Heap where
  cells : Addr → Option Cell
  nextAddr : Addr
def updateCell (cells : Addr → Option Cell) (a : Addr) (v : Option Cell) : Addr → Option Cell :=
  fun x => if x == a then v else cells x

theorem updateCell_self (cells : Addr → Option Cell) (a : Addr) (v : Option Cell) :
    updateCell cells a v a = v := by simp [updateCell]

theorem updateCell_other (cells : Addr → Option Cell) (a x : Addr) (v : Option Cell)
    (hne : x ≠ a) : updateCell cells a v x = cells x := by
  simp [updateCell, beq_false_of_ne hne]

/-- Well-formedness: live cells lie below `nextAddr`, have `rc > 0`, and match `layout.arity`. -/
structure HeapWF (h : Heap) : Prop where
  bounded : ∀ a c, h.cells a = some c → a < h.nextAddr
  rcPos : ∀ a c, h.cells a = some c → c.rc > 0
  arityMatch : ∀ a c, h.cells a = some c → c.fields.length = c.layout.arity

theorem heapWF_update_some (h : Heap) (a : Addr) (c : Cell) (hwf : HeapWF h)
    (hlt : a < h.nextAddr) (hrc : c.rc > 0) (hlen : c.fields.length = c.layout.arity) :
    HeapWF { h with cells := updateCell h.cells a (some c) } := by
  refine ⟨?_, ?_, ?_⟩
  · intro x cx hx; dsimp only at hx ⊢
    by_cases heq : x = a
    · subst heq; exact hlt
    · rw [updateCell_other _ _ _ _ heq] at hx; exact hwf.bounded x cx hx
  · intro x cx hx; dsimp only at hx
    by_cases heq : x = a
    · subst heq; rw [updateCell_self] at hx; cases hx; exact hrc
    · rw [updateCell_other _ _ _ _ heq] at hx; exact hwf.rcPos x cx hx
  · intro x cx hx; dsimp only at hx
    by_cases heq : x = a
    · subst heq; rw [updateCell_self] at hx; cases hx; exact hlen
    · rw [updateCell_other _ _ _ _ heq] at hx; exact hwf.arityMatch x cx hx

theorem heapWF_update_none (h : Heap) (a : Addr) (hwf : HeapWF h) :
    HeapWF { h with cells := updateCell h.cells a none } := by
  refine ⟨?_, ?_, ?_⟩
  · intro x cx hx; dsimp only at hx ⊢
    by_cases heq : x = a
    · subst heq; rw [updateCell_self] at hx; cases hx
    · rw [updateCell_other _ _ _ _ heq] at hx; exact hwf.bounded x cx hx
  · intro x cx hx; dsimp only at hx
    by_cases heq : x = a
    · subst heq; rw [updateCell_self] at hx; cases hx
    · rw [updateCell_other _ _ _ _ heq] at hx; exact hwf.rcPos x cx hx
  · intro x cx hx; dsimp only at hx
    by_cases heq : x = a
    · subst heq; rw [updateCell_self] at hx; cases hx
    · rw [updateCell_other _ _ _ _ heq] at hx; exact hwf.arityMatch x cx hx
def liveCountAux (cells : Addr → Option Cell) : Nat → Nat
  | 0 => 0
  | n + 1 => liveCountAux cells n + (match cells n with | some _ => 1 | none => 0)
def liveCount (h : Heap) : Nat := liveCountAux h.cells h.nextAddr

theorem liveCountAux_update_ge (cells : Addr → Option Cell) (a : Addr) (v : Option Cell) :
    ∀ n, n ≤ a → liveCountAux (updateCell cells a v) n = liveCountAux cells n
  | 0, _ => rfl
  | n + 1, hle => by
    have hlt : n < a := Nat.lt_of_succ_le hle
    have ih := liveCountAux_update_ge cells a v n (Nat.le_of_lt hlt)
    simp [liveCountAux, ih, updateCell_other cells a n v (Nat.ne_of_lt hlt)]

theorem liveCountAux_update_some_to_none (cells : Addr → Option Cell) (a : Addr) (c : Cell)
    (hsome : cells a = some c) :
    ∀ n, a < n → liveCountAux (updateCell cells a none) n + 1 = liveCountAux cells n
  | 0, hlt => absurd hlt (Nat.not_lt_zero a)
  | n + 1, hlt => by
    by_cases heq : n = a
    · subst heq
      have hge := liveCountAux_update_ge cells n none n (Nat.le_refl n)
      simp [liveCountAux, hge, updateCell_self, hsome]
    · have ih := liveCountAux_update_some_to_none cells a c hsome n
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) (Ne.symm heq))
      simp [liveCountAux, updateCell_other cells a n none heq]
      omega

theorem liveCountAux_update_some_to_some (cells : Addr → Option Cell) (a : Addr) (c1 c2 : Cell)
    (hsome : cells a = some c1) :
    ∀ n, a < n → liveCountAux (updateCell cells a (some c2)) n = liveCountAux cells n
  | 0, hlt => absurd hlt (Nat.not_lt_zero a)
  | n + 1, hlt => by
    by_cases heq : n = a
    · subst heq
      have hge := liveCountAux_update_ge cells n (some c2) n (Nat.le_refl n)
      simp [liveCountAux, hge, updateCell_self, hsome]
    · have ih := liveCountAux_update_some_to_some cells a c1 c2 hsome n
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) (Ne.symm heq))
      simp [liveCountAux, ih, updateCell_other cells a n (some c2) heq]

theorem liveCountAux_congr (c1 c2 : Addr → Option Cell) :
    ∀ n, (∀ x, x < n → c1 x = c2 x) → liveCountAux c1 n = liveCountAux c2 n
  | 0, _ => rfl
  | n + 1, hEq => by
    have ih := liveCountAux_congr c1 c2 n (fun x hx => hEq x (Nat.lt_succ_of_lt hx))
    simp [liveCountAux, ih, hEq n (Nat.lt_succ_self n)]
def rcAlloc (h : Heap) (layout : StructLayout) (fields : List Word) : Addr × Heap :=
  let a := h.nextAddr
  let c : Cell := { rc := 1, layout := layout, fields := fields }
  (a, { cells := updateCell h.cells a (some c), nextAddr := a + 1 })
def rcDup (h : Heap) (a : Addr) : Option Heap :=
  match h.cells a with
  | none => none
  | some c => some { h with cells := updateCell h.cells a (some { c with rc := c.rc + 1 }) }
def rcDrop (h : Heap) (a : Addr) : Option Heap :=
  match h.cells a with
  | none => none
  | some c =>
    if c.rc ≤ 1 then some { h with cells := updateCell h.cells a none }
    else some { h with cells := updateCell h.cells a (some { c with rc := c.rc - 1 }) }
def rcReadField (h : Heap) (a : Addr) (idx : Nat) : Option Word :=
  match h.cells a with | none => none | some c => c.fields[idx]?
def rcWriteField (h : Heap) (a : Addr) (idx : Nat) (v : Word) : Option Heap :=
  match h.cells a with
  | none => none
  | some c =>
    if c.rc == 1 && decide (idx < c.fields.length) then
      some { h with cells := updateCell h.cells a (some { c with fields := c.fields.set idx v }) }
    else none

/-- Theorem 1: `rcAlloc` preserves `HeapWF` when `fields.length = layout.arity`. -/
theorem rcAlloc_wf (h : Heap) (hwf : HeapWF h) (layout : StructLayout) (fields : List Word)
    (hlen : fields.length = layout.arity) : HeapWF (rcAlloc h layout fields).2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a c hc; dsimp only [rcAlloc] at hc ⊢
    by_cases heq : a = h.nextAddr
    · subst heq; exact Nat.lt_succ_self _
    · rw [updateCell_other _ _ _ _ heq] at hc; exact Nat.lt_succ_of_lt (hwf.bounded a c hc)
  · intro a c hc; dsimp only [rcAlloc] at hc
    by_cases heq : a = h.nextAddr
    · subst heq; rw [updateCell_self] at hc; cases hc; exact Nat.zero_lt_one
    · rw [updateCell_other _ _ _ _ heq] at hc; exact hwf.rcPos a c hc
  · intro a c hc; dsimp only [rcAlloc] at hc
    by_cases heq : a = h.nextAddr
    · subst heq; rw [updateCell_self] at hc; cases hc; exact hlen
    · rw [updateCell_other _ _ _ _ heq] at hc; exact hwf.arityMatch a c hc

/-- Theorem 2: `rcDup` preserves `HeapWF`. -/
theorem rcDup_wf (h h' : Heap) (a : Addr) (hwf : HeapWF h) (hd : rcDup h a = some h') :
    HeapWF h' := by
  unfold rcDup at hd
  cases hca : h.cells a with
  | none => simp [hca] at hd
  | some c0 =>
    simp [hca] at hd; subst hd
    exact heapWF_update_some h a { c0 with rc := c0.rc + 1 } hwf
      (hwf.bounded a c0 hca) (Nat.succ_pos _) (hwf.arityMatch a c0 hca)

/-- Theorem 3: `rcDrop` preserves `HeapWF`. -/
theorem rcDrop_wf (h h' : Heap) (a : Addr) (hwf : HeapWF h) (hd : rcDrop h a = some h') :
    HeapWF h' := by
  unfold rcDrop at hd
  cases hca : h.cells a with
  | none => simp [hca] at hd
  | some c0 =>
    simp [hca] at hd
    by_cases hrc : c0.rc ≤ 1
    · simp [hrc] at hd; subst hd; exact heapWF_update_none h a hwf
    · simp [hrc] at hd; subst hd
      exact heapWF_update_some h a { c0 with rc := c0.rc - 1 } hwf
        (hwf.bounded a c0 hca) (Nat.sub_pos_of_lt (Nat.lt_of_not_le hrc)) (hwf.arityMatch a c0 hca)

/-- Theorem 4: `rcWriteField` preserves `HeapWF`. -/
theorem rcWriteField_wf (h h' : Heap) (a idx : Addr) (v : Word) (hwf : HeapWF h)
    (hw : rcWriteField h a idx v = some h') : HeapWF h' := by
  unfold rcWriteField at hw
  cases hca : h.cells a with
  | none => simp [hca] at hw
  | some c0 =>
    simp [hca] at hw; rcases hw with ⟨⟨_, _⟩, rfl⟩
    exact heapWF_update_some h a { c0 with fields := c0.fields.set idx v } hwf
      (hwf.bounded a c0 hca) (hwf.rcPos a c0 hca) (by simp [hwf.arityMatch a c0 hca])

/-- Theorem 5: `rcAlloc` increases `liveCount` by exactly 1. -/
theorem rcAlloc_liveCount (h : Heap) (layout : StructLayout) (fields : List Word) :
    liveCount (rcAlloc h layout fields).2 = liveCount h + 1 := by
  unfold liveCount rcAlloc
  simp only [liveCountAux, updateCell_self]
  rw [liveCountAux_update_ge h.cells h.nextAddr _ h.nextAddr (Nat.le_refl _)]

/-- Theorem 6: `rcDrop` of a unique (`rc = 1`) cell decreases `liveCount` by exactly 1. -/
theorem rcDrop_unique_liveCount (h h' : Heap) (a : Addr) (c : Cell) (hwf : HeapWF h)
    (hca : h.cells a = some c) (hrc : c.rc = 1) (hd : rcDrop h a = some h') :
    liveCount h' + 1 = liveCount h := by
  unfold rcDrop at hd; simp [hca, hrc] at hd; subst hd
  exact liveCountAux_update_some_to_none h.cells a c hca h.nextAddr (hwf.bounded a c hca)

/-- Theorem 7: `rcDrop` of a shared (`rc > 1`) cell preserves `liveCount`. -/
theorem rcDrop_shared_liveCount (h h' : Heap) (a : Addr) (c : Cell) (hwf : HeapWF h)
    (hca : h.cells a = some c) (hrc : c.rc > 1) (hd : rcDrop h a = some h') :
    liveCount h' = liveCount h := by
  unfold rcDrop at hd; have hnle : ¬ c.rc ≤ 1 := by omega
  simp [hca, hnle] at hd; subst hd
  exact liveCountAux_update_some_to_some h.cells a c _ hca h.nextAddr (hwf.bounded a c hca)

/-- Theorem 8: Dropping a unique cell safely rejects all subsequent reads/drops (zero UAF). -/
theorem rcDrop_unique_zero_uaf (h h' : Heap) (a idx : Addr) (c : Cell)
    (hca : h.cells a = some c) (hrc : c.rc = 1) (hd : rcDrop h a = some h') :
    rcReadField h' a idx = none ∧ rcDrop h' a = none := by
  unfold rcDrop at hd; simp [hca, hrc] at hd; subst hd
  simp [rcReadField, rcDrop, updateCell_self]

/-! ## 2. V13 FIP Drop-Before-Alloc Reuse Fusion -/
def reuseEligible (oldL newL : StructLayout) : Bool := oldL.sizeBytes == newL.sizeBytes
def dropThenAlloc (h : Heap) (oldAddr : Addr) (newLayout : StructLayout) (newFields : List Word) :
    Option (Addr × Heap) :=
  match rcDrop h oldAddr with
  | none => none
  | some h1 => some (rcAlloc h1 newLayout newFields)
def fipDropAllocReuse (h : Heap) (oldAddr : Addr) (newLayout : StructLayout)
    (newFields : List Word) : Option (Addr × Heap) :=
  match h.cells oldAddr with
  | none => none
  | some c =>
    if c.rc == 1 && reuseEligible c.layout newLayout then
      let cNew : Cell := { rc := 1, layout := newLayout, fields := newFields }
      some (oldAddr, { h with cells := updateCell h.cells oldAddr (some cNew) })
    else dropThenAlloc h oldAddr newLayout newFields

/-- Observational equivalence between post-transformation heaps `(a1, h1)` and `(a2, h2)`. -/
structure HeapObsEq (oldAddr : Addr) (a1 : Addr) (h1 : Heap) (a2 : Addr) (h2 : Heap) : Prop where
  wf1 : HeapWF h1
  wf2 : HeapWF h2
  liveEq : liveCount h1 = liveCount h2
  resultCellEq : h1.cells a1 = h2.cells a2
  otherCellsEq : ∀ x, x ≠ oldAddr → x ≠ a1 → x ≠ a2 → h1.cells x = h2.cells x

/-- Theorem 9: `fipDropAllocReuse` preserves `HeapWF` across fast and fallback paths. -/
theorem fipDropAllocReuse_wf (h h' : Heap) (oldAddr resAddr : Addr)
    (newLayout : StructLayout) (newFields : List Word)
    (hwf : HeapWF h) (hlen : newFields.length = newLayout.arity)
    (hfip : fipDropAllocReuse h oldAddr newLayout newFields = some (resAddr, h')) :
    HeapWF h' := by
  unfold fipDropAllocReuse at hfip
  cases hca : h.cells oldAddr with
  | none => simp [hca] at hfip
  | some c =>
    rw [hca] at hfip; dsimp only at hfip
    split at hfip
    · injection hfip with hpair; injection hpair with _ hh; subst hh
      exact heapWF_update_some h oldAddr { rc := 1, layout := newLayout, fields := newFields }
        hwf (hwf.bounded oldAddr c hca) Nat.zero_lt_one hlen
    · unfold dropThenAlloc at hfip
      cases hd : rcDrop h oldAddr with
      | none => simp [hd] at hfip
      | some h1 =>
        rw [hd] at hfip; injection hfip with hpair
        have hh : h' = (rcAlloc h1 newLayout newFields).2 := (congrArg Prod.snd hpair).symm
        subst hh
        exact rcAlloc_wf h1 (rcDrop_wf h h1 oldAddr hwf hd) newLayout newFields hlen

/-- Theorem 10: FIP fast path reuses `oldAddr` in place with zero `nextAddr` growth. -/
theorem fipDropAllocReuse_fast_zero_growth (h : Heap) (oldAddr : Addr) (c : Cell)
    (newLayout : StructLayout) (newFields : List Word)
    (hca : h.cells oldAddr = some c) (hrc : c.rc = 1)
    (hsize : reuseEligible c.layout newLayout = true) :
    ∃ h', fipDropAllocReuse h oldAddr newLayout newFields = some (oldAddr, h') ∧
      h'.nextAddr = h.nextAddr := by
  let cNew : Cell := { rc := 1, layout := newLayout, fields := newFields }
  refine ⟨{ h with cells := updateCell h.cells oldAddr (some cNew) }, ?_, rfl⟩
  simp [fipDropAllocReuse, hca, hrc, hsize, cNew]

/-- Theorem 11: FIP fast path strictly preserves `liveCount` (zero leaks). -/
theorem fipDropAllocReuse_fast_liveCount (h h' : Heap) (oldAddr resAddr : Addr) (c : Cell)
    (newLayout : StructLayout) (newFields : List Word) (hwf : HeapWF h)
    (hca : h.cells oldAddr = some c) (hrc : c.rc = 1)
    (hsize : reuseEligible c.layout newLayout = true)
    (hfip : fipDropAllocReuse h oldAddr newLayout newFields = some (resAddr, h')) :
    liveCount h' = liveCount h := by
  simp [fipDropAllocReuse, hca, hrc, hsize] at hfip; rcases hfip with ⟨_, rfl⟩
  exact liveCountAux_update_some_to_some h.cells oldAddr c _ hca h.nextAddr (hwf.bounded oldAddr c hca)

/-- Theorem 12: FIP fast path reads return the exact newly written fields. -/
theorem fipDropAllocReuse_fast_read_sound (h h' : Heap) (oldAddr resAddr idx : Addr) (c : Cell)
    (newLayout : StructLayout) (newFields : List Word)
    (hca : h.cells oldAddr = some c) (hrc : c.rc = 1)
    (hsize : reuseEligible c.layout newLayout = true)
    (hfip : fipDropAllocReuse h oldAddr newLayout newFields = some (resAddr, h')) :
    rcReadField h' resAddr idx = newFields[idx]? := by
  simp [fipDropAllocReuse, hca, hrc, hsize] at hfip; rcases hfip with ⟨rfl, rfl⟩
  simp [rcReadField, updateCell_self]

/-- Theorem 13: FIP fast path leaves every other live cell `x ≠ oldAddr` untouched. -/
theorem fipDropAllocReuse_fast_preserves_other (h h' : Heap) (oldAddr resAddr x : Addr) (c : Cell)
    (newLayout : StructLayout) (newFields : List Word)
    (hca : h.cells oldAddr = some c) (hrc : c.rc = 1)
    (hsize : reuseEligible c.layout newLayout = true) (hne : x ≠ oldAddr)
    (hfip : fipDropAllocReuse h oldAddr newLayout newFields = some (resAddr, h')) :
    h'.cells x = h.cells x := by
  simp [fipDropAllocReuse, hca, hrc, hsize] at hfip; rcases hfip with ⟨_, rfl⟩
  exact updateCell_other h.cells oldAddr x _ hne

/-- Theorem 14: Main FIP observational equivalence theorem (`HeapObsEq` vs `dropThenAlloc`). -/
theorem fipDropAllocReuse_obs_eq_dropThenAlloc (h : Heap) (oldAddr : Addr) (c : Cell)
    (newLayout : StructLayout) (newFields : List Word)
    (hwf : HeapWF h) (hca : h.cells oldAddr = some c) (hrc : c.rc = 1)
    (hsize : reuseEligible c.layout newLayout = true)
    (hlen : newFields.length = newLayout.arity) :
    ∃ aRef hRef aFip hFip,
      dropThenAlloc h oldAddr newLayout newFields = some (aRef, hRef) ∧
      fipDropAllocReuse h oldAddr newLayout newFields = some (aFip, hFip) ∧
      HeapObsEq oldAddr aRef hRef aFip hFip := by
  let h1 : Heap := { h with cells := updateCell h.cells oldAddr none }
  have hd : rcDrop h oldAddr = some h1 := by simp [rcDrop, hca, hrc, h1]
  let pRef := rcAlloc h1 newLayout newFields
  let cNew : Cell := { rc := 1, layout := newLayout, fields := newFields }
  let hFip : Heap := { h with cells := updateCell h.cells oldAddr (some cNew) }
  refine ⟨pRef.1, pRef.2, oldAddr, hFip, by simp [dropThenAlloc, hd, pRef],
    by simp [fipDropAllocReuse, hca, hrc, hsize, hFip, cNew], ?_⟩
  have hwfRef : HeapWF pRef.2 := rcAlloc_wf h1 (rcDrop_wf h h1 oldAddr hwf hd) newLayout newFields hlen
  have hwfFip : HeapWF hFip :=
    heapWF_update_some h oldAddr cNew hwf (hwf.bounded oldAddr c hca) Nat.zero_lt_one hlen
  have hlive1 := rcDrop_unique_liveCount h h1 oldAddr c hwf hca hrc hd
  have hliveRef : liveCount pRef.2 = liveCount h1 + 1 := rcAlloc_liveCount h1 newLayout newFields
  have hliveFip : liveCount hFip = liveCount h :=
    liveCountAux_update_some_to_some h.cells oldAddr c cNew hca h.nextAddr (hwf.bounded oldAddr c hca)
  refine ⟨hwfRef, hwfFip, by omega, by simp [pRef, rcAlloc, hFip, cNew, updateCell_self], ?_⟩
  intro x hneOld hneRef _
  have hneNext : x ≠ h.nextAddr := by simpa [pRef, rcAlloc, h1] using hneRef
  simp [pRef, rcAlloc, h1, hFip, updateCell_other _ _ _ _ hneNext, updateCell_other _ _ _ _ hneOld]

/-- Theorem 15: Shared cells (`rc > 1`) fall back identically to `dropThenAlloc`. -/
theorem fipDropAllocReuse_shared_fallback_exact (h : Heap) (oldAddr : Addr) (c : Cell)
    (newLayout : StructLayout) (newFields : List Word)
    (hca : h.cells oldAddr = some c) (hrc : c.rc > 1) :
    fipDropAllocReuse h oldAddr newLayout newFields = dropThenAlloc h oldAddr newLayout newFields := by
  have hne : (c.rc == 1) = false := beq_false_of_ne (by omega)
  simp [fipDropAllocReuse, hca, hne]

/-- Theorem 16: Size-mismatched layouts fall back identically to `dropThenAlloc`. -/
theorem fipDropAllocReuse_size_mismatch_fallback_exact (h : Heap) (oldAddr : Addr) (c : Cell)
    (newLayout : StructLayout) (newFields : List Word)
    (hca : h.cells oldAddr = some c) (hmis : c.layout.sizeBytes ≠ newLayout.sizeBytes) :
    fipDropAllocReuse h oldAddr newLayout newFields = dropThenAlloc h oldAddr newLayout newFields := by
  have hre : reuseEligible c.layout newLayout = false := beq_false_of_ne hmis
  simp [fipDropAllocReuse, hca, hre]
def fipReuseChain (h : Heap) (addr : Addr) : List (StructLayout × List Word) → Option (Addr × Heap)
  | [] => some (addr, h)
  | (lay, flds) :: rest =>
    match fipDropAllocReuse h addr lay flds with
    | none => none
    | some (addr', h') => fipReuseChain h' addr' rest

/-- Theorem 17: An arbitrary-length chain of size-compatible FIP reuses on a unique cell
    executes with zero `nextAddr` growth, constant `liveCount`, and preserves `HeapWF`. -/
theorem fipReuseChain_zero_growth (h : Heap) (addr : Addr) (c : Cell)
    (updates : List (StructLayout × List Word))
    (hwf : HeapWF h) (hca : h.cells addr = some c) (hrc : c.rc = 1)
    (hallSize : ∀ p ∈ updates, p.1.sizeBytes = c.layout.sizeBytes)
    (hallArity : ∀ p ∈ updates, p.2.length = p.1.arity) :
    ∃ h', fipReuseChain h addr updates = some (addr, h') ∧
      h'.nextAddr = h.nextAddr ∧ liveCount h' = liveCount h ∧ HeapWF h' := by
  induction updates generalizing h c with
  | nil => exact ⟨h, rfl, rfl, rfl, hwf⟩
  | cons p rest ih =>
    rcases p with ⟨lay, flds⟩
    have hsizeEq : lay.sizeBytes = c.layout.sizeBytes := hallSize (lay, flds) (by simp)
    have hsize : reuseEligible c.layout lay = true := by simp [reuseEligible, hsizeEq]
    have harity : flds.length = lay.arity := hallArity (lay, flds) (by simp)
    let c1 : Cell := { rc := 1, layout := lay, fields := flds }
    let h1 : Heap := { h with cells := updateCell h.cells addr (some c1) }
    have hfip1 : fipDropAllocReuse h addr lay flds = some (addr, h1) := by
      simp [fipDropAllocReuse, hca, hrc, hsize, h1, c1]
    have hwf1 := fipDropAllocReuse_wf h h1 addr addr lay flds hwf harity hfip1
    have hlive1 := fipDropAllocReuse_fast_liveCount h h1 addr addr c lay flds hwf hca hrc hsize hfip1
    have hca1 : h1.cells addr = some c1 := by simp [h1, updateCell_self]
    obtain ⟨h', hchain, hnext, hlive, hwf'⟩ := ih h1 c1 hwf1 hca1 rfl
      (fun q hq => by simpa [c1, hsizeEq] using hallSize q (by simp [hq]))
      (fun q hq => hallArity q (by simp [hq]))
    refine ⟨h', by simp [fipReuseChain, hfip1, hchain], by simpa [h1] using hnext, by omega, hwf'⟩

/-! ## 3. Non-Escaping Small-Struct Stack Promotion -/
def maxStackStructBytes : Nat := 64
def maxStackStructArity : Nat := 8
def stackPromoteEligible (layout : StructLayout) : Bool :=
  decide (layout.sizeBytes ≤ maxStackStructBytes) && decide (layout.arity ≤ maxStackStructArity)
inductive RegionOp where
  | read (idx : Nat)
  | write (idx : Nat) (val : Word)
  | dup
  | drop
  | escape
  | sideEffect (x : Word)
  deriving Repr, DecidableEq

/-- Static non-escape and RC-balance verifier tracking abstract `rc` from `1` to `1`. -/
def checkRegionOps (rc : Nat) : List RegionOp → Option Nat
  | [] => if rc == 1 then some 1 else none
  | .read _ :: rest => if rc > 0 then checkRegionOps rc rest else none
  | .write _ _ :: rest => if rc == 1 then checkRegionOps rc rest else none
  | .dup :: rest => if rc > 0 then checkRegionOps (rc + 1) rest else none
  | .drop :: rest => if rc > 1 then checkRegionOps (rc - 1) rest else none
  | .escape :: _ => none
  | .sideEffect _ :: rest => checkRegionOps rc rest
def opsFieldsInBounds (arity : Nat) : List RegionOp → Bool
  | [] => true
  | .read idx :: rest => decide (idx < arity) && opsFieldsInBounds arity rest
  | .write idx _ :: rest => decide (idx < arity) && opsFieldsInBounds arity rest
  | .dup :: rest => opsFieldsInBounds arity rest
  | .drop :: rest => opsFieldsInBounds arity rest
  | .escape :: rest => opsFieldsInBounds arity rest
  | .sideEffect _ :: rest => opsFieldsInBounds arity rest
def execOpsHeap (h : Heap) (a : Addr) (trace : List Word) :
    List RegionOp → Option (List Word × Heap)
  | [] => some (trace, h)
  | .read idx :: rest =>
    match rcReadField h a idx with | none => none | some v => execOpsHeap h a (trace ++ [v]) rest
  | .write idx v :: rest =>
    match rcWriteField h a idx v with | none => none | some h' => execOpsHeap h' a trace rest
  | .dup :: rest =>
    match rcDup h a with | none => none | some h' => execOpsHeap h' a trace rest
  | .drop :: rest =>
    match rcDrop h a with | none => none | some h' => execOpsHeap h' a trace rest
  | .escape :: _ => none
  | .sideEffect x :: rest => execOpsHeap h a (trace ++ [x]) rest
def execRegionHeap (h : Heap) (layout : StructLayout) (initFields : List Word)
    (ops : List RegionOp) : Option (List Word × Heap) :=
  let (a, h1) := rcAlloc h layout initFields
  match execOpsHeap h1 a [] ops with
  | none => none
  | some (tr, h2) => match rcDrop h2 a with | none => none | some h3 => some (tr, h3)
def execOpsStack (fields : List Word) (trace : List Word) :
    List RegionOp → Option (List Word × List Word)
  | [] => some (trace, fields)
  | .read idx :: rest =>
    match fields[idx]? with | none => none | some v => execOpsStack fields (trace ++ [v]) rest
  | .write idx v :: rest =>
    if decide (idx < fields.length) then execOpsStack (fields.set idx v) trace rest else none
  | .dup :: rest => execOpsStack fields trace rest
  | .drop :: rest => execOpsStack fields trace rest
  | .escape :: _ => none
  | .sideEffect x :: rest => execOpsStack fields (trace ++ [x]) rest
def execRegionStack (h : Heap) (initFields : List Word) (ops : List RegionOp) :
    Option (List Word × Heap) :=
  match execOpsStack initFields [] ops with | none => none | some (tr, _) => some (tr, h)

/-- Theorem 18: Stepwise bisimulation between `execOpsHeap` and `execOpsStack`. -/
theorem execOps_bisim (ops : List RegionOp) :
    ∀ (h : Heap) (a : Addr) (layout : StructLayout) (rc : Nat) (fields trace : List Word),
      h.cells a = some { rc := rc, layout := layout, fields := fields } →
      rc > 0 → fields.length = layout.arity →
      checkRegionOps rc ops = some 1 → opsFieldsInBounds layout.arity ops = true →
      ∃ tr fieldsEnd hEnd,
        execOpsHeap h a trace ops = some (tr, hEnd) ∧
        execOpsStack fields trace ops = some (tr, fieldsEnd) ∧
        hEnd.nextAddr = h.nextAddr ∧
        hEnd.cells a = some { rc := 1, layout := layout, fields := fieldsEnd } ∧
        fieldsEnd.length = layout.arity ∧ (∀ x, x ≠ a → hEnd.cells x = h.cells x) := by
  induction ops with
  | nil =>
    intro h a layout rc fields trace hca _ hlen hchk _
    simp [checkRegionOps] at hchk; subst hchk
    exact ⟨trace, fields, h, rfl, rfl, rfl, hca, hlen, fun _ _ => rfl⟩
  | cons op rest ih =>
    intro h a layout rc fields trace hca hrcPos hlen hchk hbounds
    cases op with
    | read idx =>
      simp [checkRegionOps, hrcPos] at hchk
      simp [opsFieldsInBounds] at hbounds; rcases hbounds with ⟨hidx, hrestB⟩
      have hget : fields[idx]? = some fields[idx] := List.getElem?_eq_getElem (by omega)
      obtain ⟨tr, fEnd, hEnd, hH, hS, hN, hC, hL, hO⟩ :=
        ih h a layout rc fields (trace ++ [fields[idx]]) hca hrcPos hlen hchk hrestB
      exact ⟨tr, fEnd, hEnd, by simp [execOpsHeap, rcReadField, hca, hget, hH],
        by simp [execOpsStack, hget, hS], hN, hC, hL, hO⟩
    | write idx v =>
      simp [checkRegionOps] at hchk; rcases hchk with ⟨rfl, hchk'⟩
      simp [opsFieldsInBounds] at hbounds; rcases hbounds with ⟨hidx, hrestB⟩
      have hidxF : idx < fields.length := by omega
      let fields' := fields.set idx v
      let c' : Cell := { rc := 1, layout := layout, fields := fields' }
      let h' : Heap := { h with cells := updateCell h.cells a (some c') }
      obtain ⟨tr, fEnd, hEnd, hH, hS, hN, hC, hL, hO⟩ :=
        ih h' a layout 1 fields' trace (by simp [h', c', updateCell_self]) Nat.zero_lt_one
          (by simp [fields', hlen]) hchk' hrestB
      refine ⟨tr, fEnd, hEnd, by simp [execOpsHeap, rcWriteField, hca, hidxF, h', c', fields', hH],
        by simp [execOpsStack, hidxF, fields', hS], by simpa [h'] using hN, hC, hL, ?_⟩
      intro x hne; rw [hO x hne]; exact updateCell_other h.cells a x _ hne
    | dup =>
      simp [checkRegionOps, hrcPos] at hchk; simp [opsFieldsInBounds] at hbounds
      let c' : Cell := { rc := rc + 1, layout := layout, fields := fields }
      let h' : Heap := { h with cells := updateCell h.cells a (some c') }
      obtain ⟨tr, fEnd, hEnd, hH, hS, hN, hC, hL, hO⟩ :=
        ih h' a layout (rc + 1) fields trace (by simp [h', c', updateCell_self]) (Nat.succ_pos _)
          hlen hchk hbounds
      refine ⟨tr, fEnd, hEnd, by simp [execOpsHeap, rcDup, hca, h', c', hH],
        by simp [execOpsStack, hS], by simpa [h'] using hN, hC, hL, ?_⟩
      intro x hne; rw [hO x hne]; exact updateCell_other h.cells a x _ hne
    | drop =>
      simp [checkRegionOps] at hchk; rcases hchk with ⟨hgt1, hchk'⟩
      simp [opsFieldsInBounds] at hbounds; have hnle : ¬ rc ≤ 1 := by omega
      let c' : Cell := { rc := rc - 1, layout := layout, fields := fields }
      let h' : Heap := { h with cells := updateCell h.cells a (some c') }
      obtain ⟨tr, fEnd, hEnd, hH, hS, hN, hC, hL, hO⟩ :=
        ih h' a layout (rc - 1) fields trace (by simp [h', c', updateCell_self]) (by omega)
          hlen hchk' hbounds
      refine ⟨tr, fEnd, hEnd, by simp [execOpsHeap, rcDrop, hca, hnle, h', c', hH],
        by simp [execOpsStack, hS], by simpa [h'] using hN, hC, hL, ?_⟩
      intro x hne; rw [hO x hne]; exact updateCell_other h.cells a x _ hne
    | escape => simp [checkRegionOps] at hchk
    | sideEffect x =>
      simp [checkRegionOps] at hchk; simp [opsFieldsInBounds] at hbounds
      obtain ⟨tr, fEnd, hEnd, hH, hS, hN, hC, hL, hO⟩ :=
        ih h a layout rc fields (trace ++ [x]) hca hrcPos hlen hchk hbounds
      exact ⟨tr, fEnd, hEnd, by simp [execOpsHeap, hH], by simp [execOpsStack, hS], hN, hC, hL, hO⟩

/-- Theorem 19: Stack promotion leaves the Perceus heap verbatim unchanged. -/
theorem execRegionStack_heap_invariant (h h' : Heap) (initFields : List Word)
    (ops : List RegionOp) (tr : List Word)
    (hS : execRegionStack h initFields ops = some (tr, h')) :
    h' = h ∧ liveCount h' = liveCount h ∧ h'.nextAddr = h.nextAddr := by
  unfold execRegionStack at hS
  cases he : execOpsStack initFields [] ops with
  | none => simp [he] at hS
  | some p => simp [he] at hS; rcases hS with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl⟩

/-- Theorem 20: Main stack-promotion soundness — exact trace equivalence, zero UAF,
    zero leaks, and full restoration of all pre-existing heap cells. -/
theorem execRegion_stack_promote_sound (h : Heap) (layout : StructLayout) (initFields : List Word)
    (ops : List RegionOp) (hwf : HeapWF h) (hlen : initFields.length = layout.arity)
    (hchk : checkRegionOps 1 ops = some 1) (hbounds : opsFieldsInBounds layout.arity ops = true) :
    ∃ tr hHeap,
      execRegionHeap h layout initFields ops = some (tr, hHeap) ∧
      execRegionStack h initFields ops = some (tr, h) ∧
      liveCount hHeap = liveCount h ∧
      hHeap.cells h.nextAddr = none ∧
      (∀ x, x < h.nextAddr → hHeap.cells x = h.cells x) ∧
      HeapWF hHeap := by
  let a := h.nextAddr
  let c0 : Cell := { rc := 1, layout := layout, fields := initFields }
  let h1 : Heap := { cells := updateCell h.cells a (some c0), nextAddr := a + 1 }
  obtain ⟨tr, fEnd, hEnd, hH, hS, hN, hC, _, hO⟩ :=
    execOps_bisim ops h1 a layout 1 initFields [] (by simp [h1, c0, updateCell_self])
      Nat.zero_lt_one hlen hchk hbounds
  let hHeap : Heap := { hEnd with cells := updateCell hEnd.cells a none }
  have hDrop : rcDrop hEnd a = some hHeap := by simp [rcDrop, hC, hHeap]
  have hNextHeap : hHeap.nextAddr = h.nextAddr + 1 := by simpa [hHeap, h1, a] using hN
  have hFreed : hHeap.cells a = none := updateCell_self hEnd.cells a none
  have hOther : ∀ x, x ≠ a → hHeap.cells x = h.cells x := fun x hne => by
    calc hHeap.cells x = hEnd.cells x := updateCell_other hEnd.cells a x none hne
      _ = h1.cells x := hO x hne
      _ = h.cells x := updateCell_other h.cells a x _ hne
  have hPrior : ∀ x, x < a → hHeap.cells x = h.cells x := fun x hlt => hOther x (Nat.ne_of_lt hlt)
  have hLive : liveCount hHeap = liveCount h := by
    unfold liveCount; rw [hNextHeap]; simp only [liveCountAux]
    have hF : hHeap.cells h.nextAddr = none := hFreed
    rw [hF]; simp only [Nat.add_zero]
    exact liveCountAux_congr hHeap.cells h.cells h.nextAddr hPrior
  have hwfHeap : HeapWF hHeap := by
    refine ⟨?_, ?_, ?_⟩
    · intro x cx hx
      by_cases heq : x = a
      · subst heq; rw [hFreed] at hx; cases hx
      · rw [hOther x heq] at hx
        rw [hNextHeap]; exact Nat.lt_succ_of_lt (hwf.bounded x cx hx)
    · intro x cx hx
      by_cases heq : x = a
      · subst heq; rw [hFreed] at hx; cases hx
      · rw [hOther x heq] at hx; exact hwf.rcPos x cx hx
    · intro x cx hx
      by_cases heq : x = a
      · subst heq; rw [hFreed] at hx; cases hx
      · rw [hOther x heq] at hx; exact hwf.arityMatch x cx hx
  exact ⟨tr, hHeap, by simp [execRegionHeap, rcAlloc, a, h1, c0, hH, hDrop],
    by simp [execRegionStack, hS], hLive, hFreed, hPrior, hwfHeap⟩
def v13StackPromotePass (h : Heap) (layout : StructLayout) (initFields : List Word)
    (ops : List RegionOp) : Option (List Word × Heap) :=
  if stackPromoteEligible layout && (checkRegionOps 1 ops).isSome &&
     opsFieldsInBounds layout.arity ops then
    execRegionStack h initFields ops
  else execRegionHeap h layout initFields ops

/-- Theorem 21: `v13StackPromotePass` preserves trace, `liveCount`, and `HeapWF`. -/
theorem v13StackPromotePass_sound (h : Heap) (layout : StructLayout) (initFields : List Word)
    (ops : List RegionOp) (hwf : HeapWF h) (hlen : initFields.length = layout.arity) :
    (stackPromoteEligible layout = true →
      checkRegionOps 1 ops = some 1 → opsFieldsInBounds layout.arity ops = true →
      ∃ tr hHeap,
        execRegionHeap h layout initFields ops = some (tr, hHeap) ∧
        v13StackPromotePass h layout initFields ops = some (tr, h) ∧
        liveCount hHeap = liveCount h ∧ HeapWF hHeap) ∧
    (stackPromoteEligible layout = false →
      v13StackPromotePass h layout initFields ops = execRegionHeap h layout initFields ops) := by
  constructor
  · intro helig hchk hbounds
    obtain ⟨tr, hHeap, hH, hS, hLive, _, _, hwfH⟩ :=
      execRegion_stack_promote_sound h layout initFields ops hwf hlen hchk hbounds
    exact ⟨tr, hHeap, hH, by simp [v13StackPromotePass, helig, hchk, hbounds, hS], hLive, hwfH⟩
  · intro hnelig; simp [v13StackPromotePass, hnelig]

/-! ## 4. Combined V13 Pipeline (Stack Promotion + FIP Drop-Alloc Reuse) -/
def refRegionThenDropAlloc (h : Heap) (localLayout : StructLayout) (localInit : List Word)
    (ops : List RegionOp) (outerAddr : Addr) (outerLayout : StructLayout)
    (outerFields : List Word) : Option (List Word × Addr × Heap) :=
  match execRegionHeap h localLayout localInit ops with
  | none => none
  | some (tr, h1) =>
    match dropThenAlloc h1 outerAddr outerLayout outerFields with
    | none => none | some (a2, h2) => some (tr, a2, h2)
def v13StackPromoteThenFipReuse (h : Heap) (localLayout : StructLayout) (localInit : List Word)
    (ops : List RegionOp) (outerAddr : Addr) (outerLayout : StructLayout)
    (outerFields : List Word) : Option (List Word × Addr × Heap) :=
  match v13StackPromotePass h localLayout localInit ops with
  | none => none
  | some (tr, h1) =>
    match fipDropAllocReuse h1 outerAddr outerLayout outerFields with
    | none => none | some (a2, h2) => some (tr, a2, h2)

/-- Theorem 22: Combined V13 pipeline soundness — exact trace equivalence, result-cell
    equivalence, zero leaks, and zero `nextAddr` growth across both optimizations. -/
theorem v13Combined_obs_eq_and_zero_growth (h : Heap)
    (localLayout : StructLayout) (localInit : List Word) (ops : List RegionOp)
    (outerAddr : Addr) (cOuter : Cell) (outerLayout : StructLayout) (outerFields : List Word)
    (hwf : HeapWF h) (hLocalArity : localInit.length = localLayout.arity)
    (hLocalElig : stackPromoteEligible localLayout = true)
    (hLocalChk : checkRegionOps 1 ops = some 1)
    (hLocalBounds : opsFieldsInBounds localLayout.arity ops = true)
    (hOuterCell : h.cells outerAddr = some cOuter) (hOuterRc : cOuter.rc = 1)
    (hOuterSize : reuseEligible cOuter.layout outerLayout = true)
    (hOuterArity : outerFields.length = outerLayout.arity) :
    ∃ tr aRef hRef hV13,
      refRegionThenDropAlloc h localLayout localInit ops outerAddr outerLayout outerFields =
        some (tr, aRef, hRef) ∧
      v13StackPromoteThenFipReuse h localLayout localInit ops outerAddr outerLayout outerFields =
        some (tr, outerAddr, hV13) ∧
      hV13.nextAddr = h.nextAddr ∧ liveCount hV13 = liveCount h ∧
      liveCount hRef = liveCount hV13 ∧ hRef.cells aRef = hV13.cells outerAddr ∧
      HeapWF hRef ∧ HeapWF hV13 := by
  obtain ⟨tr, hMid, hRegHeap, hRegStack, hLiveMid, _, hMidPrior, hwfMid⟩ :=
    execRegion_stack_promote_sound h localLayout localInit ops hwf hLocalArity hLocalChk hLocalBounds
  have hMidOuter : hMid.cells outerAddr = some cOuter := by
    rw [hMidPrior outerAddr (hwf.bounded outerAddr cOuter hOuterCell), hOuterCell]
  obtain ⟨aRef, hRef, aMidFip, hMidFip, hDropRef, hFipMid, hObsMid⟩ :=
    fipDropAllocReuse_obs_eq_dropThenAlloc hMid outerAddr cOuter outerLayout outerFields
      hwfMid hMidOuter hOuterRc hOuterSize hOuterArity
  obtain ⟨hV13, hFipV13, hNextV13⟩ :=
    fipDropAllocReuse_fast_zero_growth h outerAddr cOuter outerLayout outerFields
      hOuterCell hOuterRc hOuterSize
  have hwfV13 := fipDropAllocReuse_wf h hV13 outerAddr outerAddr outerLayout outerFields hwf hOuterArity hFipV13
  have hLiveV13 := fipDropAllocReuse_fast_liveCount h hV13 outerAddr outerAddr cOuter outerLayout outerFields
    hwf hOuterCell hOuterRc hOuterSize hFipV13
  have hLiveMidFip := fipDropAllocReuse_fast_liveCount hMid hMidFip outerAddr aMidFip cOuter outerLayout outerFields
    hwfMid hMidOuter hOuterRc hOuterSize hFipMid
  have hLiveRef : liveCount hRef = liveCount hV13 := by have := hObsMid.liveEq; omega
  have hV13Pass : v13StackPromotePass h localLayout localInit ops = some (tr, h) := by
    simp [v13StackPromotePass, hLocalElig, hLocalChk, hLocalBounds, hRegStack]
  have hCellV13 : hV13.cells outerAddr = some { rc := 1, layout := outerLayout, fields := outerFields } := by
    simp [fipDropAllocReuse, hOuterCell, hOuterRc, hOuterSize] at hFipV13
    rcases hFipV13 with rfl; simp [updateCell_self]
  have hCellRef : hRef.cells aRef = some { rc := 1, layout := outerLayout, fields := outerFields } := by
    simp [dropThenAlloc, rcDrop, hMidOuter, hOuterRc, rcAlloc] at hDropRef
    rcases hDropRef with ⟨rfl, rfl⟩; simp [updateCell_self]
  exact ⟨tr, aRef, hRef, hV13, by simp [refRegionThenDropAlloc, hRegHeap, hDropRef],
    by simp [v13StackPromoteThenFipReuse, hV13Pass, hFipV13], hNextV13, hLiveV13, hLiveRef,
    by rw [hCellRef, hCellV13], hObsMid.wf1, hwfV13⟩

/-! ## 5. Negative Counterexamples & Rejection Theorems -/

/-- Unchecked (buggy) FIP reuse omitting the `rc = 1` uniqueness guard. -/
def unsafeUncheckedFipReuse (h : Heap) (oldAddr : Addr) (newLayout : StructLayout)
    (newFields : List Word) : Heap :=
  let cNew : Cell := { rc := 1, layout := newLayout, fields := newFields }
  { h with cells := updateCell h.cells oldAddr (some cNew) }

/-- Theorem 23 (Counterexample 1): Omitting `rc = 1` corrupts aliased shared objects,
    whereas guarded `fipDropAllocReuse` preserves the original aliased value. -/
theorem counterexample_fip_reuse_shared_corrupts_alias :
    let lay : StructLayout := { tag := 1, arity := 1, sizeBytes := 8 }
    let h0 : Heap := { cells := fun _ => none, nextAddr := 0 }
    let (a, h1) := rcAlloc h0 lay [42]
    ∃ hShared hUnsafe aSafe hSafe,
      rcDup h1 a = some hShared ∧
      hUnsafe = unsafeUncheckedFipReuse hShared a lay [999] ∧
      fipDropAllocReuse hShared a lay [999] = some (aSafe, hSafe) ∧
      rcReadField hUnsafe a 0 = some 999 ∧
      rcReadField hSafe a 0 = some 42 ∧ aSafe ≠ a := by
  let lay : StructLayout := { tag := 1, arity := 1, sizeBytes := 8 }
  let h0 : Heap := { cells := fun _ => none, nextAddr := 0 }
  let h1 : Heap := (rcAlloc h0 lay [42]).2
  let cShared : Cell := { rc := 2, layout := lay, fields := [42] }
  let hShared : Heap := { h1 with cells := updateCell h1.cells 0 (some cShared) }
  let hUnsafe := unsafeUncheckedFipReuse hShared 0 lay [999]
  let cDec : Cell := { rc := 1, layout := lay, fields := [42] }
  let hDrop : Heap := { hShared with cells := updateCell hShared.cells 0 (some cDec) }
  let hSafe : Heap := (rcAlloc hDrop lay [999]).2
  refine ⟨hShared, hUnsafe, 1, hSafe, ?_, rfl, ?_, ?_, ?_, by decide⟩
  · simp [rcDup, h1, h0, rcAlloc, updateCell_self, hShared, cShared, lay]
  · simp [fipDropAllocReuse, hShared, cShared, h1, h0, rcAlloc, updateCell_self,
      dropThenAlloc, rcDrop, hDrop, cDec, hSafe, lay]
  · simp [hUnsafe, unsafeUncheckedFipReuse, rcReadField, updateCell_self]
  · simp [hSafe, rcAlloc, hDrop, hShared, h1, h0, rcReadField,
      updateCell_other _ 1 0 _ (by decide), updateCell_self, cDec]

/-- Theorem 24 (Counterexample 2): Size-mismatched layouts (`16` vs `32` bytes) are
    rejected by `reuseEligible`, forcing safe fallback instead of in-place overwrite. -/
theorem counterexample_fip_reuse_size_mismatch_rejected :
    let oldL : StructLayout := { tag := 1, arity := 2, sizeBytes := 16 }
    let newL : StructLayout := { tag := 2, arity := 4, sizeBytes := 32 }
    let h0 : Heap := { cells := fun _ => none, nextAddr := 0 }
    let (a, h1) := rcAlloc h0 oldL [1, 2]
    reuseEligible oldL newL = false ∧
    ∃ aRes hRes, fipDropAllocReuse h1 a newL [10, 20, 30, 40] = some (aRes, hRes) ∧
      aRes ≠ a ∧ hRes.cells a = none := by
  let oldL : StructLayout := { tag := 1, arity := 2, sizeBytes := 16 }
  let newL : StructLayout := { tag := 2, arity := 4, sizeBytes := 32 }
  let h0 : Heap := { cells := fun _ => none, nextAddr := 0 }
  let h1 : Heap := (rcAlloc h0 oldL [1, 2]).2
  let hDrop : Heap := { h1 with cells := updateCell h1.cells 0 none }
  let hRes : Heap := (rcAlloc hDrop newL [10, 20, 30, 40]).2
  refine ⟨by decide, 1, hRes, ?_, by decide, ?_⟩
  · simp [fipDropAllocReuse, h1, h0, rcAlloc, updateCell_self, reuseEligible, oldL, newL,
      dropThenAlloc, rcDrop, hDrop, hRes]
  · simp [hRes, rcAlloc, hDrop, h1, h0, updateCell_other _ 1 0 _ (by decide), updateCell_self]

/-- Theorem 25 (Counterexample 3): FIP reuse on a dangling address is rejected (`none`). -/
theorem counterexample_fip_reuse_dangling_uaf_rejected :
    let lay : StructLayout := { tag := 1, arity := 1, sizeBytes := 8 }
    let hEmpty : Heap := { cells := fun _ => none, nextAddr := 0 }
    fipDropAllocReuse hEmpty 0 lay [7] = none := by
  simp [fipDropAllocReuse]

/-- Theorem 26 (Counterexample 4): Escaping region is rejected by `checkRegionOps`. -/
theorem counterexample_stack_promote_escape_rejected :
    checkRegionOps 1 [.read 0, .escape, .read 0] = none := rfl

/-- Theorem 27 (Counterexample 5): Premature `drop` before `read` is rejected by
    `checkRegionOps` and faults (`none`) on UAF in heap execution. -/
theorem counterexample_stack_promote_premature_drop_uaf :
    let lay : StructLayout := { tag := 1, arity := 1, sizeBytes := 8 }
    let h0 : Heap := { cells := fun _ => none, nextAddr := 0 }
    checkRegionOps 1 [.drop, .read 0] = none ∧
    execRegionHeap h0 lay [11] [.drop, .read 0] = none := by
  exact ⟨rfl, by simp [execRegionHeap, rcAlloc, execOpsHeap, rcDrop, rcReadField, updateCell_self]⟩

/-- Theorem 28 (Counterexample 6): Unbalanced `dup` leaks memory on scope exit
    (`liveCount` increases by 1) and is rejected by `checkRegionOps`. -/
theorem counterexample_stack_promote_unbalanced_dup_leak :
    let lay : StructLayout := { tag := 1, arity := 1, sizeBytes := 8 }
    let h0 : Heap := { cells := fun _ => none, nextAddr := 0 }
    checkRegionOps 1 [.dup, .read 0] = none ∧
    ∃ tr hEnd, execRegionHeap h0 lay [55] [.dup, .read 0] = some (tr, hEnd) ∧
      liveCount hEnd = liveCount h0 + 1 := by
  let lay : StructLayout := { tag := 1, arity := 1, sizeBytes := 8 }
  let h0 : Heap := { cells := fun _ => none, nextAddr := 0 }
  let h1 : Heap := (rcAlloc h0 lay [55]).2
  let c2 : Cell := { rc := 2, layout := lay, fields := [55] }
  let h2 : Heap := { h1 with cells := updateCell h1.cells 0 (some c2) }
  let cEnd : Cell := { rc := 1, layout := lay, fields := [55] }
  let hEnd : Heap := { h2 with cells := updateCell h2.cells 0 (some cEnd) }
  refine ⟨rfl, [55], hEnd, ?_, ?_⟩
  · simp [execRegionHeap, rcAlloc, execOpsHeap, rcDup, rcReadField, rcDrop,
      updateCell_self, h0, h1, h2, c2, hEnd, cEnd, lay]
  · simp [liveCount, liveCountAux, hEnd, h2, h1, h0, rcAlloc, updateCell_self]

/-- Theorem 29 (Counterexample 7): Writing a field while `rc = 2` is rejected by both
    `checkRegionOps` and `execRegionHeap`. -/
theorem counterexample_stack_promote_write_while_shared_rejected :
    let lay : StructLayout := { tag := 1, arity := 1, sizeBytes := 8 }
    let h0 : Heap := { cells := fun _ => none, nextAddr := 0 }
    checkRegionOps 1 [.dup, .write 0 99, .drop] = none ∧
    execRegionHeap h0 lay [10] [.dup, .write 0 99, .drop] = none := by
  exact ⟨rfl, by simp [execRegionHeap, rcAlloc, execOpsHeap, rcDup, rcWriteField, updateCell_self]⟩

/-- Theorem 30 (Counterexample 8): Oversized struct (`128 > 64` bytes) is rejected. -/
theorem counterexample_stack_promote_oversized_rejected :
    stackPromoteEligible { tag := 3, arity := 4, sizeBytes := 128 } = false := by decide

/-- Theorem 31 (Counterexample 9): High-arity struct (`16 > 8` fields) is rejected. -/
theorem counterexample_stack_promote_high_arity_rejected :
    stackPromoteEligible { tag := 4, arity := 16, sizeBytes := 64 } = false := by decide

/-- Theorem 32 (Counterexample 10): Double-dropping a unique cell fails on second drop. -/
theorem counterexample_double_drop_uaf_rejected :
    let lay : StructLayout := { tag := 1, arity := 1, sizeBytes := 8 }
    let h0 : Heap := { cells := fun _ => none, nextAddr := 0 }
    let (a, h1) := rcAlloc h0 lay [5]
    ∃ h2, rcDrop h1 a = some h2 ∧ rcDrop h2 a = none := by
  let lay : StructLayout := { tag := 1, arity := 1, sizeBytes := 8 }
  let h0 : Heap := { cells := fun _ => none, nextAddr := 0 }
  let h1 : Heap := (rcAlloc h0 lay [5]).2
  let h2 : Heap := { h1 with cells := updateCell h1.cells 0 none }
  exact ⟨h2, by simp [rcDrop, h1, h0, rcAlloc, updateCell_self, h2, lay],
    by simp [rcDrop, h2, updateCell_self]⟩

/-- Theorem 33 (Counterexample 11): Out-of-bounds field access is rejected by
    `opsFieldsInBounds` and faults (`none`) in both heap and stack execution. -/
theorem counterexample_oob_field_access_rejected :
    let lay : StructLayout := { tag := 1, arity := 2, sizeBytes := 16 }
    let h0 : Heap := { cells := fun _ => none, nextAddr := 0 }
    opsFieldsInBounds lay.arity [.read 2] = false ∧
    execRegionHeap h0 lay [1, 2] [.read 2] = none ∧
    execRegionStack h0 [1, 2] [.read 2] = none := by
  exact ⟨by decide,
    by simp [execRegionHeap, rcAlloc, execOpsHeap, rcReadField, updateCell_self],
    by simp [execRegionStack, execOpsStack]⟩

end ZedVerify.IrOptV13FipReuseStackPromoteSound
