/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex L1 / L2 / L3 — Fail-Closed Semilattice Merge Laws, Cody-Waite Trig Range
  Reduction Error Bounds, and Checked Tensor Layout Index-Bounds Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexL1L2L3LatticeTrigLayoutSound.lean

  Source References:
    - L1: zed/lib/lattices/calm_lattices.zed (fail-closed bounded join-semilattices)
    - L2: zed/lib/math.zed (4-part Cody-Waite `pi/2` range reduction in `sin_det_f64`)
    - L3: zed/lib/ml/torch/tensor.zed (checked strided N-D tensor layout indexing)

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`)
  formalization with positive soundness/preservation theorems and negative-control
  impossibility/counterexample theorems across all three domains.
-/

namespace ZedVerify.CodexL1L2L3LatticeTrigLayoutSound

/-- Decidable equality on `Except` for executable kernel-checked `decide` witnesses. -/
instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .error e1, .error e2 =>
    match decEq e1 e2 with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .ok a1, .ok a2 =>
    match decEq a1 a2 with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .error _, .ok _ => isFalse (by intro h; cases h)
  | .ok _, .error _ => isFalse (by intro h; cases h)

/-! ============================================================================
    PART 1 (CODEX L1): FAIL-CLOSED SEMILATTICE MERGE LAWS
    ============================================================================ -/

/-- Fail-closed error taxonomy for semilattice validation and merge. -/
inductive MergeErr where
  | malformedBounds
  | valueOutOfRange
  | unsortedOrDuplicate
  | overflowInvariantBroken
  | cardinalityExceeded
  | carrierMismatch
  | paramMismatch
  deriving DecidableEq, Repr

/-- Strictly ascending integer list (canonical, sorted, duplicate-free). -/
inductive StrictSorted : List Int → Prop where
  | nil : StrictSorted []
  | cons {x : Int} {xs : List Int} :
      (∀ y ∈ xs, x < y) → StrictSorted xs → StrictSorted (x :: xs)

/-- Executable decidable check for strict ascending order. -/
def isStrictSortedAux : Int → List Int → Bool
  | _, [] => true
  | prev, x :: xs => decide (prev < x) && isStrictSortedAux x xs

def isStrictSorted : List Int → Bool
  | [] => true
  | x :: xs => isStrictSortedAux x xs

theorem isStrictSortedAux_sound :
    ∀ (prev : Int) (xs : List Int),
      isStrictSortedAux prev xs = true → (∀ y ∈ xs, prev < y) ∧ StrictSorted xs
  | _, [], _ => ⟨(fun _ h => nomatch h), StrictSorted.nil⟩
  | prev, x :: xs, h => by
    simp only [isStrictSortedAux, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := isStrictSortedAux_sound x xs h.2
    refine ⟨?_, StrictSorted.cons ih.1 ih.2⟩
    intro y hy
    cases List.mem_cons.mp hy with
    | inl hEq => rw [hEq]; exact h.1
    | inr hMem => exact Int.lt_trans h.1 (ih.1 y hMem)

theorem isStrictSortedAux_complete :
    ∀ (prev : Int) (xs : List Int),
      (∀ y ∈ xs, prev < y) → StrictSorted xs → isStrictSortedAux prev xs = true
  | _, [], _, _ => rfl
  | prev, x :: xs, hlt, hs => by
    cases hs with
    | cons hxt htail =>
      simp only [isStrictSortedAux, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlt x List.mem_cons_self, isStrictSortedAux_complete x xs hxt htail⟩

theorem isStrictSorted_iff (xs : List Int) :
    isStrictSorted xs = true ↔ StrictSorted xs := by
  cases xs with
  | nil => exact ⟨fun _ => StrictSorted.nil, fun _ => rfl⟩
  | cons x xs =>
    constructor
    · intro h
      have haux := isStrictSortedAux_sound x xs h
      exact StrictSorted.cons haux.1 haux.2
    · intro h
      cases h with
      | cons hxt htail => exact isStrictSortedAux_complete x xs hxt htail

/-- Extensionality for strictly sorted integer lists. -/
theorem strictSorted_ext :
    ∀ {xs ys : List Int},
      StrictSorted xs → StrictSorted ys → (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, heq => by
    have hmem : y ∈ ([] : List Int) := (heq y).mpr List.mem_cons_self
    cases hmem
  | x :: xs, [], _, _, heq => by
    have hmem : x ∈ ([] : List Int) := (heq x).mp List.mem_cons_self
    cases hmem
  | x :: xs, y :: ys, hx, hy, heq => by
    cases hx with
    | cons hltx hxs =>
      cases hy with
      | cons hlty hys =>
        have hxy : x = y := by
          have hxin : x ∈ y :: ys := (heq x).mp List.mem_cons_self
          have hyin : y ∈ x :: xs := (heq y).mpr List.mem_cons_self
          cases List.mem_cons.mp hxin with
          | inl h => exact h
          | inr h =>
            have h1 : y < x := hlty x h
            cases List.mem_cons.mp hyin with
            | inl h' => exact h'.symm
            | inr h' =>
              have h2 : x < y := hltx y h'
              omega
        subst hxy
        congr 1
        apply strictSorted_ext hxs hys
        intro z
        constructor
        · intro hz
          have h1 : z ∈ x :: ys := (heq z).mp (List.mem_cons_of_mem x hz)
          cases List.mem_cons.mp h1 with
          | inl hEq =>
            have hlt : x < z := hltx z hz
            omega
          | inr hMem => exact hMem
        · intro hz
          have h1 : z ∈ x :: xs := (heq z).mpr (List.mem_cons_of_mem x hz)
          cases List.mem_cons.mp h1 with
          | inl hEq =>
            have hlt : x < z := hlty z hz
            omega
          | inr hMem => exact hMem

/-- Sorted deduplicating insertion into a strictly ascending list. -/
def listInsert (a : Int) : List Int → List Int
  | [] => [a]
  | x :: xs =>
    if a < x then a :: x :: xs
    else if a == x then x :: xs
    else x :: listInsert a xs

/-- Sorted deduplicating union of two integer lists. -/
def listUnion : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, ys => listInsert x (listUnion xs ys)

theorem mem_listInsert (a z : Int) :
    ∀ xs : List Int, z ∈ listInsert a xs ↔ z = a ∨ z ∈ xs
  | [] => by simp [listInsert]
  | x :: xs => by
    unfold listInsert
    split
    · simp [List.mem_cons]
    · split
      · rename_i hlt heq
        have hax : a = x := beq_iff_eq.mp heq
        subst hax
        simp only [List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · intro h
          cases h with
          | inl hza => exact Or.inl hza
          | inr hmem => exact hmem
      · rename_i hlt hne
        simp only [List.mem_cons, mem_listInsert a z xs]
        constructor
        · intro h
          rcases h with rfl | hza | hzxs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hza
          · exact Or.inr (Or.inr hzxs)
        · intro h
          rcases h with hza | rfl | hzxs
          · exact Or.inr (Or.inl hza)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hzxs)

theorem strictSorted_listInsert (a : Int) :
    ∀ {xs : List Int}, StrictSorted xs → StrictSorted (listInsert a xs)
  | [], _ => StrictSorted.cons (fun _ h => nomatch h) StrictSorted.nil
  | x :: xs, h => by
    cases h with
    | cons hltx hxs =>
      unfold listInsert
      split
      · rename_i hax
        refine StrictSorted.cons ?_ (StrictSorted.cons hltx hxs)
        intro y hy
        cases List.mem_cons.mp hy with
        | inl hEq => rw [hEq]; exact hax
        | inr hMem => exact Int.lt_trans hax (hltx y hMem)
      · split
        · exact StrictSorted.cons hltx hxs
        · rename_i hnotlt hnoteq
          have hxa : x < a := by
            have hne : a ≠ x := fun heq => hnoteq (beq_iff_eq.mpr heq)
            omega
          refine StrictSorted.cons ?_ (strictSorted_listInsert a hxs)
          intro y hy
          cases (mem_listInsert a y xs).mp hy with
          | inl hEq => rw [hEq]; exact hxa
          | inr hMem => exact hltx y hMem

theorem mem_listUnion (z : Int) :
    ∀ xs ys : List Int, z ∈ listUnion xs ys ↔ z ∈ xs ∨ z ∈ ys
  | [], ys => by simp [listUnion]
  | x :: xs, ys => by
    simp only [listUnion, mem_listInsert, mem_listUnion z xs ys, List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | hxs | hys
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hxs)
      · exact Or.inr hys
    · intro h
      rcases h with (rfl | hxs) | hys
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxs)
      · exact Or.inr (Or.inr hys)

theorem strictSorted_listUnion :
    ∀ (xs ys : List Int), StrictSorted ys → StrictSorted (listUnion xs ys)
  | [], _, hys => hys
  | x :: xs, ys, hys => strictSorted_listInsert x (strictSorted_listUnion xs ys hys)

theorem listUnion_comm {xs ys : List Int}
    (hx : StrictSorted xs) (hy : StrictSorted ys) :
    listUnion xs ys = listUnion ys xs := by
  apply strictSorted_ext (strictSorted_listUnion xs ys hy) (strictSorted_listUnion ys xs hx)
  intro z
  simp only [mem_listUnion]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem listUnion_assoc {xs ys zs : List Int}
    (hz : StrictSorted zs) :
    listUnion (listUnion xs ys) zs = listUnion xs (listUnion ys zs) := by
  apply strictSorted_ext
    (strictSorted_listUnion (listUnion xs ys) zs hz)
    (strictSorted_listUnion xs (listUnion ys zs) (strictSorted_listUnion ys zs hz))
  intro z
  simp only [mem_listUnion]
  constructor
  · intro h
    rcases h with (hx | hy') | hz'
    · exact Or.inl hx
    · exact Or.inr (Or.inl hy')
    · exact Or.inr (Or.inr hz')
  · intro h
    rcases h with hx | hy' | hz'
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hy')
    · exact Or.inr hz'

theorem listUnion_idem {xs : List Int} (hx : StrictSorted xs) :
    listUnion xs xs = xs := by
  apply strictSorted_ext (strictSorted_listUnion xs xs hx) hx
  intro z
  simp only [mem_listUnion]
  exact ⟨fun h => h.elim id id, fun h => Or.inl h⟩

/-- Length monotonicity for strictly sorted subset inclusion. -/
theorem length_le_of_subset_strictSorted :
    ∀ {xs ys : List Int},
      StrictSorted xs → StrictSorted ys → (∀ z ∈ xs, z ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, [], _, _, hsub => by
    have hmem : x ∈ ([] : List Int) := hsub x List.mem_cons_self
    cases hmem
  | x :: xs, y :: ys, hx, hy, hsub => by
    cases hx with
    | cons hltx hxs =>
      cases hy with
      | cons hlty hys =>
        have hxin : x ∈ y :: ys := hsub x List.mem_cons_self
        cases List.mem_cons.mp hxin with
        | inl hEq =>
          subst hEq
          have ih : xs.length ≤ ys.length := by
            apply length_le_of_subset_strictSorted hxs hys
            intro z hz
            have hzin : z ∈ x :: ys := hsub z (List.mem_cons_of_mem x hz)
            cases List.mem_cons.mp hzin with
            | inl hzx => have := hltx z hz; omega
            | inr hzm => exact hzm
          exact Nat.succ_le_succ ih
        | inr hMem =>
          have hyx : y < x := hlty x hMem
          have ih : (x :: xs).length ≤ ys.length := by
            apply length_le_of_subset_strictSorted (StrictSorted.cons hltx hxs) hys
            intro z hz
            have hzin : z ∈ y :: ys := hsub z hz
            cases List.mem_cons.mp hzin with
            | inl hzy =>
              cases List.mem_cons.mp hz with
              | inl hzx => omega
              | inr hzm => have := hltx z hzm; omega
            | inr hzm => exact hzm
          exact Nat.le_trans ih (Nat.le_succ _)

/-- Tagged carrier for bounded join-semilattices (mirroring `calm_lattices.zed`). -/
inductive LatticeVal where
  | maxInt (val lo hi : Int)
  | minInt (val lo hi : Int)
  | boolOr (val : Bool)
  | boundedSet (elems : List Int) (maxCard : Nat) (overflowed : Bool)
  deriving DecidableEq, Repr

/-- Semantic validity invariant for a `LatticeVal`. -/
def ValidLattice : LatticeVal → Prop
  | .maxInt v lo hi => lo ≤ hi ∧ lo ≤ v ∧ v ≤ hi
  | .minInt v lo hi => lo ≤ hi ∧ lo ≤ v ∧ v ≤ hi
  | .boolOr _ => True
  | .boundedSet elems maxCard overflowed =>
      StrictSorted elems ∧
      (overflowed = true → elems = []) ∧
      (overflowed = false → elems.length ≤ maxCard)

/-- Fail-closed executable validator rejecting any malformed lattice input. -/
def validateLattice : LatticeVal → Except MergeErr Unit
  | .maxInt v lo hi =>
      if ¬ (lo ≤ hi) then .error .malformedBounds
      else if ¬ (lo ≤ v ∧ v ≤ hi) then .error .valueOutOfRange
      else .ok ()
  | .minInt v lo hi =>
      if ¬ (lo ≤ hi) then .error .malformedBounds
      else if ¬ (lo ≤ v ∧ v ≤ hi) then .error .valueOutOfRange
      else .ok ()
  | .boolOr _ => .ok ()
  | .boundedSet elems maxCard overflowed =>
      if isStrictSorted elems = false then .error .unsortedOrDuplicate
      else if overflowed && !elems.isEmpty then .error .overflowInvariantBroken
      else if !overflowed && decide (maxCard < elems.length) then .error .cardinalityExceeded
      else .ok ()

theorem validateLattice_ok_iff (x : LatticeVal) :
    validateLattice x = .ok () ↔ ValidLattice x := by
  cases x with
  | maxInt v lo hi =>
    unfold validateLattice ValidLattice
    by_cases h1 : lo ≤ hi
    · by_cases h2 : lo ≤ v ∧ v ≤ hi
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  | minInt v lo hi =>
    unfold validateLattice ValidLattice
    by_cases h1 : lo ≤ hi
    · by_cases h2 : lo ≤ v ∧ v ≤ hi
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  | boolOr b =>
    simp [validateLattice, ValidLattice]
  | boundedSet elems maxCard overflowed =>
    unfold validateLattice ValidLattice
    constructor
    · intro h
      cases hss : isStrictSorted elems with
      | false => simp [hss] at h
      | true =>
        simp only [hss] at h
        have hSorted : StrictSorted elems := (isStrictSorted_iff elems).mp hss
        cases overflowed with
        | true =>
          cases elems with
          | nil =>
            exact ⟨hSorted, fun _ => rfl, (fun hf => nomatch hf)⟩
          | cons e es =>
            simp at h
        | false =>
          by_cases hcard : maxCard < elems.length
          · simp [hcard] at h
          · exact ⟨hSorted, (fun ht => nomatch ht), fun _ => Nat.le_of_not_lt hcard⟩
    · intro ⟨hSorted, hovT, hovF⟩
      have hss : isStrictSorted elems = true := (isStrictSorted_iff elems).mpr hSorted
      simp only [hss]
      cases overflowed with
      | true =>
        have hnil : elems = [] := hovT rfl
        subst hnil
        rfl
      | false =>
        have hle : elems.length ≤ maxCard := hovF rfl
        have hnot : ¬ (maxCard < elems.length) := Nat.not_lt_of_le hle
        simp [hnot]

/-- Raw merge on already-validated compatible carriers. -/
def mergeCore : LatticeVal → LatticeVal → Except MergeErr LatticeVal
  | .maxInt v1 lo1 hi1, .maxInt v2 lo2 hi2 =>
      if lo1 == lo2 && hi1 == hi2 then .ok (.maxInt (max v1 v2) lo1 hi1)
      else .error .paramMismatch
  | .minInt v1 lo1 hi1, .minInt v2 lo2 hi2 =>
      if lo1 == lo2 && hi1 == hi2 then .ok (.minInt (min v1 v2) lo1 hi1)
      else .error .paramMismatch
  | .boolOr b1, .boolOr b2 => .ok (.boolOr (b1 || b2))
  | .boundedSet e1 m1 o1, .boundedSet e2 m2 o2 =>
      if m1 == m2 then
        if o1 || o2 then .ok (.boundedSet [] m1 true)
        else
          let u := listUnion e1 e2
          if decide (u.length ≤ m1) then .ok (.boundedSet u m1 false)
          else .ok (.boundedSet [] m1 true)
      else .error .paramMismatch
  | _, _ => .error .carrierMismatch

/-- Fail-closed semilattice merge: validates both operands before dispatching. -/
def mergeChecked (a b : LatticeVal) : Except MergeErr LatticeVal :=
  match validateLattice a with
  | .error e => .error e
  | .ok () =>
    match validateLattice b with
    | .error e => .error e
    | .ok () => mergeCore a b

/-- Carrier and parameter compatibility relation. -/
def Compatible : LatticeVal → LatticeVal → Prop
  | .maxInt _ lo1 hi1, .maxInt _ lo2 hi2 => lo1 = lo2 ∧ hi1 = hi2
  | .minInt _ lo1 hi1, .minInt _ lo2 hi2 => lo1 = lo2 ∧ hi1 = hi2
  | .boolOr _, .boolOr _ => True
  | .boundedSet _ m1 _, .boundedSet _ m2 _ => m1 = m2
  | _, _ => False

/-- Induced semilattice ordering `a ⊑ b`. -/
def LatticeLe : LatticeVal → LatticeVal → Prop
  | .maxInt v1 lo1 hi1, .maxInt v2 lo2 hi2 => lo1 = lo2 ∧ hi1 = hi2 ∧ v1 ≤ v2
  | .minInt v1 lo1 hi1, .minInt v2 lo2 hi2 => lo1 = lo2 ∧ hi1 = hi2 ∧ v2 ≤ v1
  | .boolOr b1, .boolOr b2 => b1 = true → b2 = true
  | .boundedSet e1 m1 o1, .boundedSet e2 m2 o2 =>
      m1 = m2 ∧ (o2 = true ∨ (o1 = false ∧ ∀ z ∈ e1, z ∈ e2))
  | _, _ => False

/-- Theorem 1 (L1): Fail-closed rejection when left operand is malformed. -/
theorem mergeChecked_rejects_malformed_left {a b : LatticeVal} (h : ¬ ValidLattice a) :
    ∃ e, mergeChecked a b = .error e := by
  unfold mergeChecked
  cases hv : validateLattice a with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    cases u
    exact absurd ((validateLattice_ok_iff a).mp hv) h

/-- Theorem 2 (L1): Fail-closed rejection when right operand is malformed. -/
theorem mergeChecked_rejects_malformed_right {a b : LatticeVal}
    (ha : ValidLattice a) (hb : ¬ ValidLattice b) :
    ∃ e, mergeChecked a b = .error e := by
  unfold mergeChecked
  rw [(validateLattice_ok_iff a).mpr ha]
  cases hv : validateLattice b with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    cases u
    exact absurd ((validateLattice_ok_iff b).mp hv) hb

/-- Theorem 3 (L1): Fail-closed rejection on incompatible carriers or parameters. -/
theorem mergeChecked_rejects_incompatible {a b : LatticeVal}
    (ha : ValidLattice a) (hb : ValidLattice b) (hinc : ¬ Compatible a b) :
    ∃ e, mergeChecked a b = .error e := by
  unfold mergeChecked
  rw [(validateLattice_ok_iff a).mpr ha, (validateLattice_ok_iff b).mpr hb]
  cases a <;> cases b <;> simp only [mergeCore, Compatible] at hinc ⊢
  all_goals try exact ⟨.carrierMismatch, rfl⟩
  · rename_i v1 lo1 hi1 v2 lo2 hi2
    have hcond : (lo1 == lo2 && hi1 == hi2) = false := by
      cases hc : (lo1 == lo2 && hi1 == hi2)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact absurd hc hinc
    simp [hcond]
  · rename_i v1 lo1 hi1 v2 lo2 hi2
    have hcond : (lo1 == lo2 && hi1 == hi2) = false := by
      cases hc : (lo1 == lo2 && hi1 == hi2)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact absurd hc hinc
    simp [hcond]
  · exact absurd trivial hinc
  · rename_i e1 m1 o1 e2 m2 o2
    have hcond : (m1 == m2) = false := beq_false_of_ne hinc
    simp [hcond]

/-- Theorem 4 (L1): Closure — any successful `mergeChecked` produces a valid lattice value. -/
theorem mergeChecked_preserves_valid {a b c : LatticeVal}
    (h : mergeChecked a b = .ok c) : ValidLattice c := by
  unfold mergeChecked at h
  cases hva : validateLattice a with
  | error _ => simp [hva] at h
  | ok ua =>
    cases ua
    simp only [hva] at h
    cases hvb : validateLattice b with
    | error _ => simp [hvb] at h
    | ok ub =>
      cases ub
      simp only [hvb] at h
      have ha : ValidLattice a := (validateLattice_ok_iff a).mp hva
      have hb : ValidLattice b := (validateLattice_ok_iff b).mp hvb
      cases a <;> cases b <;> simp only [mergeCore] at h
      all_goals try cases h
      · rename_i v1 lo1 hi1 v2 lo2 hi2
        by_cases hcond : (lo1 == lo2 && hi1 == hi2) = true
        · simp only [hcond, ↓reduceIte, Except.ok.injEq] at h
          subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, rfl⟩
          rcases ha with ⟨hlh, h1l, h1h⟩
          rcases hb with ⟨_, h2l, h2h⟩
          unfold ValidLattice
          omega
        · simp [hcond] at h
      · rename_i v1 lo1 hi1 v2 lo2 hi2
        by_cases hcond : (lo1 == lo2 && hi1 == hi2) = true
        · simp only [hcond, ↓reduceIte, Except.ok.injEq] at h
          subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, rfl⟩
          rcases ha with ⟨hlh, h1l, h1h⟩
          rcases hb with ⟨_, h2l, h2h⟩
          unfold ValidLattice
          omega
        · simp [hcond] at h
      · trivial
      · rename_i e1 m1 o1 e2 m2 o2
        by_cases hm : (m1 == m2) = true
        · simp only [hm, ↓reduceIte] at h
          by_cases ho : (o1 || o2) = true
          · simp only [ho, ↓reduceIte, Except.ok.injEq] at h
            subst h
            exact ⟨StrictSorted.nil, fun _ => rfl, (fun hf => nomatch hf)⟩
          · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hlen : decide ((listUnion e1 e2).length ≤ m1) = true
            · simp only [hlen, ↓reduceIte, Except.ok.injEq] at h
              subst h
              rcases hb with ⟨hs2, _, _⟩
              exact ⟨strictSorted_listUnion e1 e2 hs2, (fun ht => nomatch ht),
                     fun _ => of_decide_eq_true hlen⟩
            · simp only [hlen, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
              subst h
              exact ⟨StrictSorted.nil, fun _ => rfl, (fun hf => nomatch hf)⟩
        · simp [hm] at h

/-- Theorem 5 (L1): Semilattice Idempotence (`mergeChecked a a = .ok a` for all valid `a`). -/
theorem mergeChecked_idem {a : LatticeVal} (ha : ValidLattice a) :
    mergeChecked a a = .ok a := by
  unfold mergeChecked
  rw [(validateLattice_ok_iff a).mpr ha]
  cases a with
  | maxInt v lo hi =>
    simp only [mergeCore, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    congr 1; congr 1; omega
  | minInt v lo hi =>
    simp only [mergeCore, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    congr 1; congr 1; omega
  | boolOr b =>
    cases b <;> rfl
  | boundedSet elems maxCard overflowed =>
    rcases ha with ⟨hs, hovT, hovF⟩
    simp only [mergeCore, beq_self_eq_true, ↓reduceIte]
    cases overflowed with
    | true =>
      have hnil : elems = [] := hovT rfl
      subst hnil
      rfl
    | false =>
      have hle : elems.length ≤ maxCard := hovF rfl
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, listUnion_idem hs,
                 decide_eq_true hle]

/-- Theorem 6 (L1): Semilattice Commutativity (`mergeChecked a b = mergeChecked b a` for valid `a, b`). -/
theorem mergeChecked_comm {a b : LatticeVal}
    (ha : ValidLattice a) (hb : ValidLattice b) :
    mergeChecked a b = mergeChecked b a := by
  unfold mergeChecked
  rw [(validateLattice_ok_iff a).mpr ha, (validateLattice_ok_iff b).mpr hb]
  cases a <;> cases b <;> simp only [mergeCore]
  · rename_i v1 lo1 hi1 v2 lo2 hi2
    by_cases h1 : lo1 = lo2 ∧ hi1 = hi2
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      congr 1; congr 1; omega
    · have hc1 : (lo1 == lo2 && hi1 == hi2) = false := by
        cases h : (lo1 == lo2 && hi1 == hi2)
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h h1
      have hc2 : (lo2 == lo1 && hi2 == hi1) = false := by
        cases h : (lo2 == lo1 && hi2 == hi1)
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact absurd ⟨h.1.symm, h.2.symm⟩ h1
      simp [hc1, hc2]
  · rename_i v1 lo1 hi1 v2 lo2 hi2
    by_cases h1 : lo1 = lo2 ∧ hi1 = hi2
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      congr 1; congr 1; omega
    · have hc1 : (lo1 == lo2 && hi1 == hi2) = false := by
        cases h : (lo1 == lo2 && hi1 == hi2)
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h h1
      have hc2 : (lo2 == lo1 && hi2 == hi1) = false := by
        cases h : (lo2 == lo1 && hi2 == hi1)
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact absurd ⟨h.1.symm, h.2.symm⟩ h1
      simp [hc1, hc2]
  · rename_i b1 b2
    cases b1 <;> cases b2 <;> rfl
  · rename_i e1 m1 o1 e2 m2 o2
    by_cases hm : m1 = m2
    · subst hm
      rcases ha with ⟨hs1, _, _⟩
      rcases hb with ⟨hs2, _, _⟩
      simp only [beq_self_eq_true, ↓reduceIte, Bool.or_comm o1 o2, listUnion_comm hs1 hs2]
    · have h1 : (m1 == m2) = false := beq_false_of_ne hm
      have h2 : (m2 == m1) = false := beq_false_of_ne (Ne.symm hm)
      simp [h1, h2]

/-- Theorem 7 (L1): Semilattice Associativity for valid compatible triples. -/
theorem mergeChecked_assoc {a b c : LatticeVal}
    (ha : ValidLattice a) (hb : ValidLattice b) (hc : ValidLattice c)
    (hab : Compatible a b) (hbc : Compatible b c) :
    (mergeChecked a b >>= fun ab => mergeChecked ab c) =
    (mergeChecked b c >>= fun bc => mergeChecked a bc) := by
  have hL : ∀ x y, ValidLattice x → ValidLattice y → mergeChecked x y = mergeCore x y := by
    intro x y hx hy
    unfold mergeChecked
    rw [(validateLattice_ok_iff x).mpr hx, (validateLattice_ok_iff y).mpr hy]
  cases a <;> cases b <;> cases c <;> simp only [Compatible] at hab hbc
  · rename_i v1 lo1 hi1 v2 lo2 hi2 v3 lo3 hi3
    rcases hab with ⟨rfl, rfl⟩
    rcases hbc with ⟨rfl, rfl⟩
    rw [hL _ _ ha hb, hL _ _ hb hc]
    simp only [mergeCore, beq_self_eq_true, Bool.and_self, ↓reduceIte, bind, Except.bind]
    have habV : ValidLattice (.maxInt (max v1 v2) lo1 hi1) := by
      rcases ha with ⟨h0, h1, h2⟩; rcases hb with ⟨_, h3, h4⟩; unfold ValidLattice; omega
    have hbcV : ValidLattice (.maxInt (max v2 v3) lo1 hi1) := by
      rcases hb with ⟨h0, h1, h2⟩; rcases hc with ⟨_, h3, h4⟩; unfold ValidLattice; omega
    rw [hL _ _ habV hc, hL _ _ ha hbcV]
    simp only [mergeCore, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    congr 1; congr 1; omega
  · rename_i v1 lo1 hi1 v2 lo2 hi2 v3 lo3 hi3
    rcases hab with ⟨rfl, rfl⟩
    rcases hbc with ⟨rfl, rfl⟩
    rw [hL _ _ ha hb, hL _ _ hb hc]
    simp only [mergeCore, beq_self_eq_true, Bool.and_self, ↓reduceIte, bind, Except.bind]
    have habV : ValidLattice (.minInt (min v1 v2) lo1 hi1) := by
      rcases ha with ⟨h0, h1, h2⟩; rcases hb with ⟨_, h3, h4⟩; unfold ValidLattice; omega
    have hbcV : ValidLattice (.minInt (min v2 v3) lo1 hi1) := by
      rcases hb with ⟨h0, h1, h2⟩; rcases hc with ⟨_, h3, h4⟩; unfold ValidLattice; omega
    rw [hL _ _ habV hc, hL _ _ ha hbcV]
    simp only [mergeCore, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    congr 1; congr 1; omega
  · rename_i b1 b2 b3
    cases b1 <;> cases b2 <;> cases b3 <;> rfl
  · rename_i e1 m1 o1 e2 m2 o2 e3 m3 o3
    subst hab; subst hbc
    have hvalid_top : ValidLattice (.boundedSet [] m1 true) :=
      ⟨StrictSorted.nil, fun _ => rfl, (fun hf => nomatch hf)⟩
    rw [hL _ _ ha hb, hL _ _ hb hc]
    have hs2 : StrictSorted e2 := hb.1
    have hs3 : StrictSorted e3 := hc.1
    simp only [mergeCore, beq_self_eq_true, ↓reduceIte]
    cases o1 <;> cases o2 <;> cases o3
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases h12 : (listUnion e1 e2).length ≤ m1
      · by_cases h23 : (listUnion e2 e3).length ≤ m1
        · simp only [decide_eq_true h12, decide_eq_true h23, ↓reduceIte, bind, Except.bind]
          have hv12 : ValidLattice (.boundedSet (listUnion e1 e2) m1 false) :=
            ⟨strictSorted_listUnion e1 e2 hs2, (fun ht => nomatch ht), fun _ => h12⟩
          have hv23 : ValidLattice (.boundedSet (listUnion e2 e3) m1 false) :=
            ⟨strictSorted_listUnion e2 e3 hs3, (fun ht => nomatch ht), fun _ => h23⟩
          rw [hL _ _ hv12 hc, hL _ _ ha hv23]
          simp only [mergeCore, beq_self_eq_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                     listUnion_assoc hs3]
        · simp only [decide_eq_true h12, decide_eq_false h23, Bool.false_eq_true, ↓reduceIte,
                     bind, Except.bind]
          have hv12 : ValidLattice (.boundedSet (listUnion e1 e2) m1 false) :=
            ⟨strictSorted_listUnion e1 e2 hs2, (fun ht => nomatch ht), fun _ => h12⟩
          rw [hL _ _ hv12 hc, hL _ _ ha hvalid_top]
          simp only [mergeCore, beq_self_eq_true, Bool.or_self, Bool.or_true,
                     Bool.false_eq_true, ↓reduceIte]
          have hsub : ∀ z ∈ listUnion e2 e3, z ∈ listUnion (listUnion e1 e2) e3 := by
            intro z hz
            rw [listUnion_assoc hs3, mem_listUnion]
            exact Or.inr hz
          have hle23 : (listUnion e2 e3).length ≤ (listUnion (listUnion e1 e2) e3).length :=
            length_le_of_subset_strictSorted
              (strictSorted_listUnion e2 e3 hs3)
              (strictSorted_listUnion (listUnion e1 e2) e3 hs3) hsub
          have hnot123 : ¬ (listUnion (listUnion e1 e2) e3).length ≤ m1 := by omega
          simp [decide_eq_false hnot123]
      · by_cases h23 : (listUnion e2 e3).length ≤ m1
        · simp only [decide_eq_false h12, decide_eq_true h23, Bool.false_eq_true, ↓reduceIte,
                     bind, Except.bind]
          have hv23 : ValidLattice (.boundedSet (listUnion e2 e3) m1 false) :=
            ⟨strictSorted_listUnion e2 e3 hs3, (fun ht => nomatch ht), fun _ => h23⟩
          rw [hL _ _ hvalid_top hc, hL _ _ ha hv23]
          simp only [mergeCore, beq_self_eq_true, Bool.true_or, Bool.or_self,
                     Bool.false_eq_true, ↓reduceIte]
          have hsub : ∀ z ∈ listUnion e1 e2, z ∈ listUnion e1 (listUnion e2 e3) := by
            intro z hz
            rw [← listUnion_assoc hs3, mem_listUnion]
            exact Or.inl hz
          have hle12 : (listUnion e1 e2).length ≤ (listUnion e1 (listUnion e2 e3)).length :=
            length_le_of_subset_strictSorted
              (strictSorted_listUnion e1 e2 hs2)
              (strictSorted_listUnion e1 (listUnion e2 e3) (strictSorted_listUnion e2 e3 hs3)) hsub
          have hnot123 : ¬ (listUnion e1 (listUnion e2 e3)).length ≤ m1 := by omega
          simp [decide_eq_false hnot123]
        · simp only [decide_eq_false h12, decide_eq_false h23, Bool.false_eq_true, ↓reduceIte,
                     bind, Except.bind]
          rw [hL _ _ hvalid_top hc, hL _ _ ha hvalid_top]
          simp [mergeCore]
    · simp only [Bool.or_self, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h12 : (listUnion e1 e2).length ≤ m1
      · simp only [decide_eq_true h12, ↓reduceIte, bind, Except.bind]
        have hv12 : ValidLattice (.boundedSet (listUnion e1 e2) m1 false) :=
          ⟨strictSorted_listUnion e1 e2 hs2, (fun ht => nomatch ht), fun _ => h12⟩
        rw [hL _ _ hv12 hc, hL _ _ ha hvalid_top]
        simp [mergeCore]
      · simp only [decide_eq_false h12, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
        rw [hL _ _ hvalid_top hc, hL _ _ ha hvalid_top]
        simp [mergeCore]
    · simp only [Bool.or_true, Bool.true_or, ↓reduceIte, bind, Except.bind]
      rw [hL _ _ hvalid_top hc, hL _ _ ha hvalid_top]
      simp [mergeCore]
    · simp only [Bool.or_true, ↓reduceIte, bind, Except.bind]
      rw [hL _ _ hvalid_top hc, hL _ _ ha hvalid_top]
      simp [mergeCore]
    · simp only [Bool.true_or, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases h23 : (listUnion e2 e3).length ≤ m1
      · simp only [decide_eq_true h23, ↓reduceIte, bind, Except.bind]
        have hv23 : ValidLattice (.boundedSet (listUnion e2 e3) m1 false) :=
          ⟨strictSorted_listUnion e2 e3 hs3, (fun ht => nomatch ht), fun _ => h23⟩
        rw [hL _ _ hvalid_top hc, hL _ _ ha hv23]
        simp [mergeCore]
      · simp only [decide_eq_false h23, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
        rw [hL _ _ hvalid_top hc, hL _ _ ha hvalid_top]
        simp [mergeCore]
    · simp only [Bool.true_or, Bool.or_true, ↓reduceIte, bind, Except.bind]
      rw [hL _ _ hvalid_top hc, hL _ _ ha hvalid_top]
      simp [mergeCore]
    · simp only [Bool.true_or, ↓reduceIte, bind, Except.bind]
      rw [hL _ _ hvalid_top hc, hL _ _ ha hvalid_top]
      simp [mergeCore]
    · simp only [Bool.true_or, ↓reduceIte, bind, Except.bind]
      rw [hL _ _ hvalid_top hc, hL _ _ ha hvalid_top]
      simp [mergeCore]

/-- Theorem 8 (L1): Upper-bound and least-upper-bound soundness of `mergeChecked`. -/
theorem mergeChecked_lub {a b c u : LatticeVal}
    (h : mergeChecked a b = .ok c) (hu : ValidLattice u)
    (hau : LatticeLe a u) (hbu : LatticeLe b u) :
    LatticeLe a c ∧ LatticeLe b c ∧ LatticeLe c u := by
  unfold mergeChecked at h
  cases hva : validateLattice a with
  | error _ => simp [hva] at h
  | ok ua =>
    cases ua; simp only [hva] at h
    cases hvb : validateLattice b with
    | error _ => simp [hvb] at h
    | ok ub =>
      cases ub; simp only [hvb] at h
      have hb : ValidLattice b := (validateLattice_ok_iff b).mp hvb
      cases a <;> cases b <;> cases u <;> simp only [mergeCore, LatticeLe] at h hau hbu
      all_goals try cases h
      all_goals try exact absurd hau False.elim
      · rename_i v1 lo1 hi1 v2 lo2 hi2 v3 lo3 hi3
        by_cases hcond : (lo1 == lo2 && hi1 == hi2) = true
        · simp only [hcond, ↓reduceIte, Except.ok.injEq] at h
          subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, rfl⟩
          rcases hau with ⟨rfl, rfl, h13⟩
          rcases hbu with ⟨_, _, h23⟩
          refine ⟨⟨rfl, rfl, by omega⟩, ⟨rfl, rfl, by omega⟩, ⟨rfl, rfl, by omega⟩⟩
        · simp [hcond] at h
      · rename_i v1 lo1 hi1 v2 lo2 hi2 v3 lo3 hi3
        by_cases hcond : (lo1 == lo2 && hi1 == hi2) = true
        · simp only [hcond, ↓reduceIte, Except.ok.injEq] at h
          subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, rfl⟩
          rcases hau with ⟨rfl, rfl, h13⟩
          rcases hbu with ⟨_, _, h23⟩
          refine ⟨⟨rfl, rfl, by omega⟩, ⟨rfl, rfl, by omega⟩, ⟨rfl, rfl, by omega⟩⟩
        · simp [hcond] at h
      · rename_i b1 b2 b3
        cases b1 <;> cases b2 <;> cases b3 <;> simp_all [LatticeLe]
      · rename_i e1 m1 o1 e2 m2 o2 e3 m3 o3
        by_cases hm : (m1 == m2) = true
        · have hmEq : m1 = m2 := beq_iff_eq.mp hm
          subst hmEq
          simp only [hm, ↓reduceIte] at h
          rcases hau with ⟨rfl, hau'⟩
          rcases hbu with ⟨_, hbu'⟩
          by_cases ho : (o1 || o2) = true
          · simp only [ho, ↓reduceIte, Except.ok.injEq] at h
            subst h
            refine ⟨⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inl rfl⟩, ⟨rfl, ?_⟩⟩
            cases o3 with
            | true => exact Or.inl rfl
            | false =>
              cases o1 <;> cases o2 <;> simp at ho
              · rcases hbu' with hf | ⟨hf, _⟩ <;> cases hf
              · rcases hau' with hf | ⟨hf, _⟩ <;> cases hf
              · rcases hau' with hf | ⟨hf, _⟩ <;> cases hf
          · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
            have ho1 : o1 = false := by cases o1 <;> simp_all
            have ho2 : o2 = false := by cases o2 <;> simp_all
            subst ho1; subst ho2
            by_cases hlen : decide ((listUnion e1 e2).length ≤ m1) = true
            · simp only [hlen, ↓reduceIte, Except.ok.injEq] at h
              subst h
              refine ⟨⟨rfl, Or.inr ⟨rfl, fun z hz => (mem_listUnion z e1 e2).mpr (Or.inl hz)⟩⟩,
                      ⟨rfl, Or.inr ⟨rfl, fun z hz => (mem_listUnion z e1 e2).mpr (Or.inr hz)⟩⟩,
                      ⟨rfl, ?_⟩⟩
              cases o3 with
              | true => exact Or.inl rfl
              | false =>
                rcases hau' with hf | ⟨_, hsub1⟩
                · cases hf
                rcases hbu' with hf | ⟨_, hsub2⟩
                · cases hf
                refine Or.inr ⟨rfl, fun z hz => ?_⟩
                cases (mem_listUnion z e1 e2).mp hz with
                | inl h1 => exact hsub1 z h1
                | inr h2 => exact hsub2 z h2
            · simp only [hlen, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
              subst h
              refine ⟨⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inl rfl⟩, ⟨rfl, ?_⟩⟩
              cases o3 with
              | true => exact Or.inl rfl
              | false =>
                rcases hau' with hf | ⟨_, hsub1⟩
                · cases hf
                rcases hbu' with hf | ⟨_, hsub2⟩
                · cases hf
                rcases hu with ⟨hs3, _, hlen3⟩
                rcases hb with ⟨hs2, _, _⟩
                have hsubU : ∀ z ∈ listUnion e1 e2, z ∈ e3 := by
                  intro z hz
                  cases (mem_listUnion z e1 e2).mp hz with
                  | inl h1 => exact hsub1 z h1
                  | inr h2 => exact hsub2 z h2
                have hleU : (listUnion e1 e2).length ≤ e3.length :=
                  length_le_of_subset_strictSorted
                    (strictSorted_listUnion e1 e2 hs2) hs3 hsubU
                have hleM : (listUnion e1 e2).length ≤ m1 := Nat.le_trans hleU (hlen3 rfl)
                exact absurd (decide_eq_true hleM) hlen
        · simp [hm] at h

/-- Theorem 9 (L1): Poset antisymmetry of `LatticeLe` on valid elements. -/
theorem latticeLe_antisymm {a b : LatticeVal}
    (ha : ValidLattice a) (hb : ValidLattice b)
    (hab : LatticeLe a b) (hba : LatticeLe b a) : a = b := by
  cases a <;> cases b <;> simp only [LatticeLe] at hab hba
  · rename_i v1 lo1 hi1 v2 lo2 hi2
    rcases hab with ⟨rfl, rfl, h1⟩; rcases hba with ⟨_, _, h2⟩
    have : v1 = v2 := by omega
    subst this; rfl
  · rename_i v1 lo1 hi1 v2 lo2 hi2
    rcases hab with ⟨rfl, rfl, h1⟩; rcases hba with ⟨_, _, h2⟩
    have : v1 = v2 := by omega
    subst this; rfl
  · rename_i b1 b2
    cases b1 <;> cases b2 <;> simp_all
  · rename_i e1 m1 o1 e2 m2 o2
    rcases hab with ⟨rfl, h1⟩; rcases hba with ⟨_, h2⟩
    rcases ha with ⟨hs1, hovT1, _⟩
    rcases hb with ⟨hs2, hovT2, _⟩
    cases o1 <;> cases o2
    · rcases h1 with hf | ⟨_, hsub1⟩; · cases hf
      rcases h2 with hf | ⟨_, hsub2⟩; · cases hf
      have heq : e1 = e2 := strictSorted_ext hs1 hs2 (fun z => ⟨hsub1 z, hsub2 z⟩)
      subst heq; rfl
    · rcases h2 with hf | ⟨hf, _⟩ <;> cases hf
    · rcases h1 with hf | ⟨hf, _⟩ <;> cases hf
    · rw [hovT1 rfl, hovT2 rfl]

/-- Negative Control 1 (L1): Unvalidated raw `mergeCore` accepts malformed bounds `(lo > hi)` and
    unsorted/duplicate sets, whereas `mergeChecked` rejects them fail-closed. -/
theorem neg_l1_malformed_inputs_rejected :
    mergeChecked (.maxInt 5 10 0) (.maxInt 5 10 0) = .error .malformedBounds ∧
    mergeChecked (.boundedSet [3, 1] 4 false) (.boundedSet [2] 4 false) = .error .unsortedOrDuplicate ∧
    mergeChecked (.boundedSet [1, 2, 3] 2 false) (.boundedSet [1] 2 false) = .error .cardinalityExceeded ∧
    mergeChecked (.maxInt 1 0 5) (.minInt 1 0 5) = .error .carrierMismatch := by
  decide

/-- Negative Control 2 (L1): Raw truncation (`List.take maxCard`) breaks commutativity on
    bounded sets, whereas `mergeChecked` (with explicit overflow-to-top) is commutative. -/
def buggyTruncMerge (xs ys : List Int) (maxCard : Nat) : List Int :=
  (xs ++ ys).take maxCard

theorem neg_l1_truncation_breaks_comm :
    buggyTruncMerge [1, 2] [3, 4] 2 ≠ buggyTruncMerge [3, 4] [1, 2] 2 ∧
    mergeChecked (.boundedSet [1, 2] 2 false) (.boundedSet [3, 4] 2 false) =
    mergeChecked (.boundedSet [3, 4] 2 false) (.boundedSet [1, 2] 2 false) := by
  decide


/-! ============================================================================
    PART 2 (CODEX L2): CODY-WAITE TRIG RANGE REDUCTION ERROR BOUNDS
    ============================================================================ -/

/-- Exact rational number `num / den` with strictly positive denominator `den > 0`. -/
structure QVal where
  num : Int
  den : Nat
  denPos : 0 < den
  deriving DecidableEq, Repr

namespace QVal

def ofInt (n : Int) : QVal := ⟨n, 1, Nat.zero_lt_one⟩
def zero : QVal := ofInt 0
def one : QVal := ofInt 1

def neg (a : QVal) : QVal := ⟨-a.num, a.den, a.denPos⟩
def abs (a : QVal) : QVal := ⟨(a.num.natAbs : Int), a.den, a.denPos⟩

def add (a b : QVal) : QVal :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.denPos b.denPos⟩

def sub (a b : QVal) : QVal := add a (neg b)

def scaleInt (k : Int) (a : QVal) : QVal :=
  ⟨k * a.num, a.den, a.denPos⟩

def half (a : QVal) : QVal :=
  ⟨a.num, a.den * 2, Nat.mul_pos a.denPos (by decide)⟩

def eqv (a b : QVal) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def le (a b : QVal) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : QVal) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : QVal) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance (a b : QVal) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : QVal) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

private theorem den_pos_int (a : QVal) : (0 : Int) < (a.den : Int) :=
  Int.natCast_pos.mpr a.denPos

theorem eqv_refl (a : QVal) : eqv a a := rfl
theorem eqv_symm {a b : QVal} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : QVal} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := Int.ne_of_gt (den_pos_int b)
  apply Int.eq_of_mul_eq_mul_right hb
  calc
    a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
    _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]

theorem le_trans {a b c : QVal} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have hb : (0 : Int) < (b.den : Int) := den_pos_int b
  have hmul : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg c.den)
    have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg a.den)
    have eq1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) :=
      Int.mul_right_comm _ _ _
    have eq2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
      Int.mul_right_comm _ _ _
    have eq3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) :=
      Int.mul_right_comm _ _ _
    omega
  exact Int.le_of_mul_le_mul_right hmul hb

theorem le_of_eqv_left {a b c : QVal} (heq : eqv a b) (hle : le b c) : le a c := by
  have hle' : le a b := by unfold eqv at heq; unfold le; omega
  exact le_trans hle' hle

theorem le_of_eqv_right {a b c : QVal} (hle : le a b) (heq : eqv b c) : le a c := by
  have hle' : le b c := by unfold eqv at heq; unfold le; omega
  exact le_trans hle hle'

theorem abs_eqv_of_eqv {a b : QVal} (h : eqv a b) : eqv (abs a) (abs b) := by
  unfold eqv abs at *
  have h1 : (a.num * (b.den : Int)).natAbs = (b.num * (a.den : Int)).natAbs := by rw [h]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  have h2 : ((a.num.natAbs * b.den : Nat) : Int) = ((b.num.natAbs * a.den : Nat) : Int) :=
    congrArg Int.ofNat h1
  simpa [Int.natCast_mul] using h2

theorem abs_add_le (a b : QVal) : le (abs (add a b)) (add (abs a) (abs b)) := by
  unfold le abs add
  simp only [Int.natCast_mul]
  have htri : (((a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs : Int)) ≤
      ((a.num * (b.den : Int)).natAbs : Int) + ((b.num * (a.den : Int)).natAbs : Int) :=
    Int.ofNat_le.mpr (Int.natAbs_add_le _ _)
  have hmul1 : ((a.num * (b.den : Int)).natAbs : Int) = (a.num.natAbs : Int) * (b.den : Int) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  have hmul2 : ((b.num * (a.den : Int)).natAbs : Int) = (b.num.natAbs : Int) * (a.den : Int) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  rw [hmul1, hmul2] at htri
  have hnn : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg a.den) (Int.natCast_nonneg b.den)
  exact Int.mul_le_mul_of_nonneg_right htri hnn

private theorem mul4_swap23 (x y z w : Int) : x * y * (z * w) = x * z * (y * w) := by
  calc
    x * y * (z * w) = x * y * z * w := (Int.mul_assoc _ _ _).symm
    _ = x * z * y * w := by rw [Int.mul_right_comm x y z]
    _ = x * z * (y * w) := Int.mul_assoc _ _ _

private theorem mul4_swap_pairs (x y z w : Int) : x * y * (z * w) = x * w * (y * z) := by
  rw [Int.mul_comm z w, mul4_swap23]

theorem add_le_add {a b c d : QVal} (h1 : le a b) (h2 : le c d) :
    le (add a c) (add b d) := by
  unfold le add at *
  simp only [Int.natCast_mul]
  have h1' : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
             b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1
      (Int.mul_nonneg (Int.natCast_nonneg c.den) (Int.natCast_nonneg d.den))
  have h2' : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
             d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2
      (Int.mul_nonneg (Int.natCast_nonneg a.den) (Int.natCast_nonneg b.den))
  rw [Int.add_mul, Int.add_mul]
  rw [mul4_swap23 a.num c.den b.den d.den]
  rw [mul4_swap_pairs c.num a.den b.den d.den, Int.mul_comm (a.den : Int) (b.den : Int)]
  rw [mul4_swap23 b.num d.den a.den c.den, Int.mul_comm (d.den : Int) (c.den : Int)]
  rw [mul4_swap_pairs d.num b.den a.den c.den, Int.mul_comm (b.den : Int) (a.den : Int)]
  exact Int.add_le_add h1' h2'

theorem abs_scaleInt (k : Int) (a : QVal) :
    abs (scaleInt k a) = scaleInt (k.natAbs : Int) (abs a) := by
  unfold abs scaleInt
  dsimp only
  congr 1
  rw [Int.natAbs_mul, Int.natCast_mul]

theorem scaleInt_le_of_nonneg {k : Int} (hk : 0 ≤ k) {a b : QVal} (h : le a b) :
    le (scaleInt k a) (scaleInt k b) := by
  unfold le scaleInt at *
  rw [Int.mul_assoc, Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_left h hk

theorem scaleInt_mono_left {k1 k2 : Int} (hk : k1 ≤ k2) {a : QVal} (ha : le zero a) :
    le (scaleInt k1 a) (scaleInt k2 a) := by
  unfold le scaleInt zero ofInt at *
  have ha' : 0 ≤ a.num := by simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at ha; exact ha
  have h1 : k1 * a.num ≤ k2 * a.num := Int.mul_le_mul_of_nonneg_right hk ha'
  exact Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg a.den)

theorem abs_nonneg (a : QVal) : le zero (abs a) := by
  unfold le zero ofInt abs
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.natCast_nonneg a.num.natAbs

-- Clean compositional algebraic laws on `QVal.eqv` (avoids monolithic polynomial expansion)

theorem add_comm (a b : QVal) : eqv (add a b) (add b a) := by
  unfold eqv add
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * (b.den : Int)), Int.mul_comm (b.den : Int) (a.den : Int)]

theorem add_congr {a1 a2 b1 b2 : QVal} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (add a1 b1) (add a2 b2) := by
  unfold eqv add at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  rw [mul4_swap23 a1.num b1.den a2.den b2.den, ha]
  rw [mul4_swap_pairs b1.num a1.den a2.den b2.den, hb]
  rw [mul4_swap23 a2.num b2.den a1.den b1.den, Int.mul_comm (b2.den : Int) (b1.den : Int)]
  rw [mul4_swap_pairs b2.num a2.den a1.den b1.den, Int.mul_comm (a2.den : Int) (a1.den : Int)]

theorem neg_congr {a b : QVal} (h : eqv a b) : eqv (neg a) (neg b) := by
  unfold eqv neg at *
  rw [Int.neg_mul, Int.neg_mul, h]

theorem sub_congr {a1 a2 b1 b2 : QVal} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (sub a1 b1) (sub a2 b2) :=
  add_congr ha (neg_congr hb)

theorem add_assoc (a b c : QVal) : eqv (add (add a b) c) (add a (add b c)) := by
  unfold eqv add
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc]
  have h1 : a.num * ((b.den : Int) * ((c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))))) =
      a.num * ((b.den : Int) * ((c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))))) := rfl
  have _ := h1
  -- Cancel the common denominator factor `a.den * b.den * c.den` cleanly
  have t1 : b.num * ((a.den : Int) * ((c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))))) =
      b.num * ((c.den : Int) * ((a.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))))) := by
    congr 1; rw [Int.mul_left_comm (a.den : Int) (c.den : Int)]
  have t2 : c.num * ((a.den : Int) * ((b.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))))) =
      c.num * ((b.den : Int) * ((a.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))))) := by
    congr 1; rw [Int.mul_left_comm (a.den : Int) (b.den : Int)]
  rw [t1, t2, Int.add_assoc]

theorem add_zero_right (a : QVal) : eqv (add a zero) a := by
  unfold eqv add zero ofInt
  simp

theorem add_neg_self (a : QVal) : eqv (add a (neg a)) zero := by
  unfold eqv add neg zero ofInt
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]
  omega

theorem sub_add_cancel (a b : QVal) : eqv (add b (sub a b)) a := by
  have h1 : eqv (add b (sub a b)) (add (add b (neg b)) a) := by
    refine eqv_trans ?_ (eqv_symm (add_assoc b (neg b) a))
    exact add_congr (eqv_refl b) (add_comm a (neg b))
  have h2 : eqv (add (add b (neg b)) a) (add zero a) :=
    add_congr (add_neg_self b) (eqv_refl a)
  exact eqv_trans h1 (eqv_trans h2 (eqv_trans (add_comm zero a) (add_zero_right a)))

theorem neg_add (a b : QVal) : eqv (neg (add a b)) (add (neg a) (neg b)) := by
  unfold eqv neg add
  simp only [Int.natCast_mul, Int.neg_mul, Int.neg_add]

theorem neg_neg (a : QVal) : eqv (neg (neg a)) a := by
  unfold eqv neg
  rw [Int.neg_neg]

theorem scaleInt_add (n : Int) (a b : QVal) :
    eqv (scaleInt n (add a b)) (add (scaleInt n a) (scaleInt n b)) := by
  unfold eqv scaleInt add
  simp only [Int.natCast_mul, Int.mul_add, Int.mul_assoc]

theorem scaleInt_neg (n : Int) (a : QVal) :
    eqv (scaleInt n (neg a)) (neg (scaleInt n a)) := by
  unfold eqv scaleInt neg
  rw [Int.mul_neg]

theorem scaleInt_sub (n : Int) (a b : QVal) :
    eqv (scaleInt n (sub a b)) (sub (scaleInt n a) (scaleInt n b)) := by
  unfold sub
  exact eqv_trans (scaleInt_add n a (neg b)) (add_congr (eqv_refl _) (scaleInt_neg n b))

theorem sub_sub_eq_sub_add (a b c : QVal) :
    eqv (sub (sub a b) c) (sub a (add b c)) := by
  unfold sub
  exact eqv_trans (add_assoc a (neg b) (neg c)) (add_congr (eqv_refl a) (eqv_symm (neg_add b c)))

theorem sub_cancel_left (y a b : QVal) :
    eqv (sub (sub y a) (sub y b)) (sub b a) := by
  unfold sub
  -- `(y + -a) + -(y + -b) = (y + -a) + (-y + b) = (y + -y) + (b + -a) = b + -a`
  have s1 : eqv (add (add y (neg a)) (neg (add y (neg b))))
                (add (add y (neg a)) (add (neg y) b)) :=
    add_congr (eqv_refl _) (eqv_trans (neg_add y (neg b)) (add_congr (eqv_refl _) (neg_neg b)))
  have s2 : eqv (add (add y (neg a)) (add (neg y) b))
                (add (add y (neg y)) (add b (neg a))) := by
    have p1 := add_assoc y (neg a) (add (neg y) b)
    have p2 : eqv (add (neg a) (add (neg y) b)) (add (neg y) (add b (neg a))) :=
      eqv_trans (eqv_symm (add_assoc (neg a) (neg y) b))
        (eqv_trans (add_congr (add_comm (neg a) (neg y)) (eqv_refl b))
          (eqv_trans (add_assoc (neg y) (neg a) b) (add_congr (eqv_refl _) (add_comm (neg a) b))))
    exact eqv_trans p1 (eqv_trans (add_congr (eqv_refl y) p2) (eqv_symm (add_assoc y (neg y) (add b (neg a)))))
  have s3 : eqv (add (add y (neg y)) (add b (neg a))) (add b (neg a)) :=
    eqv_trans (add_congr (add_neg_self y) (eqv_refl _))
      (eqv_trans (add_comm zero _) (add_zero_right _))
  exact eqv_trans s1 (eqv_trans s2 s3)

theorem add_four_same (r : QVal) :
    eqv (add (add (add r r) r) r) (scaleInt 4 r) := by
  unfold eqv add scaleInt
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc]
  have e1 : r.num * ((r.den : Int) * ((r.den : Int) * ((r.den : Int) * (r.den : Int)))) =
      r.num * ((r.den : Int) * ((r.den : Int) * ((r.den : Int) * (r.den : Int)))) := rfl
  have _ := e1
  omega

end QVal

/-- 4-part Cody-Waite `pi/2` range reduction (mirroring `zed/lib/math.zed:sin_det_f64`):
    `r = y - n * c1 - n * c2 - n * c3 - n * c4`. -/
def codyWaite4 (y : QVal) (n : Int) (c1 c2 c3 c4 : QVal) : QVal :=
  QVal.sub
    (QVal.sub
      (QVal.sub
        (QVal.sub y (QVal.scaleInt n c1))
        (QVal.scaleInt n c2))
      (QVal.scaleInt n c3))
    (QVal.scaleInt n c4)

/-- Sum of the 4 Cody-Waite parts `C = c1 + c2 + c3 + c4`. -/
def cwSum4 (c1 c2 c3 c4 : QVal) : QVal :=
  QVal.add (QVal.add (QVal.add c1 c2) c3) c4

/-- Exact mathematical reduced argument `r_exact = y - n * P`. -/
def exactReduce (y : QVal) (n : Int) (P : QVal) : QVal :=
  QVal.sub y (QVal.scaleInt n P)

/-- Helper: `codyWaite4 y n c1 c2 c3 c4` equals `y - n * (c1 + c2 + c3 + c4)`. -/
theorem codyWaite4_eqv_sub_sum (y c1 c2 c3 c4 : QVal) (n : Int) :
    QVal.eqv (codyWaite4 y n c1 c2 c3 c4) (QVal.sub y (QVal.scaleInt n (cwSum4 c1 c2 c3 c4))) := by
  unfold codyWaite4 cwSum4
  have h1 := QVal.sub_sub_eq_sub_add y (QVal.scaleInt n c1) (QVal.scaleInt n c2)
  have h2 : QVal.eqv
      (QVal.sub (QVal.sub (QVal.sub y (QVal.scaleInt n c1)) (QVal.scaleInt n c2)) (QVal.scaleInt n c3))
      (QVal.sub y (QVal.add (QVal.add (QVal.scaleInt n c1) (QVal.scaleInt n c2)) (QVal.scaleInt n c3))) :=
    QVal.eqv_trans (QVal.sub_congr h1 (QVal.eqv_refl _)) (QVal.sub_sub_eq_sub_add _ _ _)
  have h3 : QVal.eqv
      (QVal.sub (QVal.sub (QVal.sub (QVal.sub y (QVal.scaleInt n c1)) (QVal.scaleInt n c2))
        (QVal.scaleInt n c3)) (QVal.scaleInt n c4))
      (QVal.sub y (QVal.add (QVal.add (QVal.add (QVal.scaleInt n c1) (QVal.scaleInt n c2))
        (QVal.scaleInt n c3)) (QVal.scaleInt n c4))) :=
    QVal.eqv_trans (QVal.sub_congr h2 (QVal.eqv_refl _)) (QVal.sub_sub_eq_sub_add _ _ _)
  have hs12 := QVal.eqv_symm (QVal.scaleInt_add n c1 c2)
  have hs123 := QVal.eqv_trans (QVal.add_congr hs12 (QVal.eqv_refl _))
    (QVal.eqv_symm (QVal.scaleInt_add n (QVal.add c1 c2) c3))
  have hs1234 := QVal.eqv_trans (QVal.add_congr hs123 (QVal.eqv_refl _))
    (QVal.eqv_symm (QVal.scaleInt_add n (QVal.add (QVal.add c1 c2) c3) c4))
  exact QVal.eqv_trans h3 (QVal.sub_congr (QVal.eqv_refl y) hs1234)

/-- Theorem 10 (L2): Exact algebraic error identity for 4-part Cody-Waite reduction:
    `codyWaite4 y n c1 c2 c3 c4 - exactReduce y n P = n * (P - (c1 + c2 + c3 + c4))`. -/
theorem codyWaite4_diff_exact (y P c1 c2 c3 c4 : QVal) (n : Int) :
    QVal.eqv
      (QVal.sub (codyWaite4 y n c1 c2 c3 c4) (exactReduce y n P))
      (QVal.scaleInt n (QVal.sub P (cwSum4 c1 c2 c3 c4))) := by
  unfold exactReduce
  have h1 := QVal.sub_congr (codyWaite4_eqv_sub_sum y c1 c2 c3 c4 n) (QVal.eqv_refl (QVal.sub y (QVal.scaleInt n P)))
  have h2 := QVal.sub_cancel_left y (QVal.scaleInt n (cwSum4 c1 c2 c3 c4)) (QVal.scaleInt n P)
  have h3 := QVal.eqv_symm (QVal.scaleInt_sub n P (cwSum4 c1 c2 c3 c4))
  exact QVal.eqv_trans h1 (QVal.eqv_trans h2 h3)

/-- Theorem 11 (L2): Exact Cody-Waite approximation error bound:
    if `|P - (c1 + c2 + c3 + c4)| ≤ eps` and `|n| ≤ N`, then
    `|codyWaite4 y n c1 c2 c3 c4 - (y - n * P)| ≤ N * eps`. -/
theorem codyWaite4_error_bound (y P c1 c2 c3 c4 eps : QVal) (n : Int) (N : Nat)
    (heps : QVal.le (QVal.abs (QVal.sub P (cwSum4 c1 c2 c3 c4))) eps)
    (hn : n.natAbs ≤ N) :
    QVal.le
      (QVal.abs (QVal.sub (codyWaite4 y n c1 c2 c3 c4) (exactReduce y n P)))
      (QVal.scaleInt (N : Int) eps) := by
  have hdiff := codyWaite4_diff_exact y P c1 c2 c3 c4 n
  have habsEq : QVal.eqv
      (QVal.abs (QVal.sub (codyWaite4 y n c1 c2 c3 c4) (exactReduce y n P)))
      (QVal.scaleInt (n.natAbs : Int) (QVal.abs (QVal.sub P (cwSum4 c1 c2 c3 c4)))) := by
    rw [← QVal.abs_scaleInt]
    exact QVal.abs_eqv_of_eqv hdiff
  have hstep1 : QVal.le
      (QVal.scaleInt (n.natAbs : Int) (QVal.abs (QVal.sub P (cwSum4 c1 c2 c3 c4))))
      (QVal.scaleInt (n.natAbs : Int) eps) :=
    QVal.scaleInt_le_of_nonneg (Int.natCast_nonneg n.natAbs) heps
  have hepsNonneg : QVal.le QVal.zero eps := QVal.le_trans (QVal.abs_nonneg _) heps
  have hstep2 : QVal.le
      (QVal.scaleInt (n.natAbs : Int) eps)
      (QVal.scaleInt (N : Int) eps) :=
    QVal.scaleInt_mono_left (Int.ofNat_le.mpr hn) hepsNonneg
  exact QVal.le_of_eqv_left habsEq (QVal.le_trans hstep1 hstep2)

/-- Theorem 12 (L2): Residual containment theorem:
    if `|y - n * P| ≤ P / 2` and `|P - C| ≤ eps` and `|n| ≤ N`, then
    `|codyWaite4 y n c1 c2 c3 c4| ≤ P / 2 + N * eps`. -/
theorem codyWaite4_residual_containment (y P c1 c2 c3 c4 eps : QVal) (n : Int) (N : Nat)
    (hexact : QVal.le (QVal.abs (exactReduce y n P)) (QVal.half P))
    (heps : QVal.le (QVal.abs (QVal.sub P (cwSum4 c1 c2 c3 c4))) eps)
    (hn : n.natAbs ≤ N) :
    QVal.le
      (QVal.abs (codyWaite4 y n c1 c2 c3 c4))
      (QVal.add (QVal.half P) (QVal.scaleInt (N : Int) eps)) := by
  have hsplit : QVal.eqv
      (codyWaite4 y n c1 c2 c3 c4)
      (QVal.add (exactReduce y n P) (QVal.sub (codyWaite4 y n c1 c2 c3 c4) (exactReduce y n P))) :=
    QVal.eqv_symm (QVal.sub_add_cancel (codyWaite4 y n c1 c2 c3 c4) (exactReduce y n P))
  have habsSplit := QVal.abs_eqv_of_eqv hsplit
  have htri := QVal.abs_add_le
    (exactReduce y n P)
    (QVal.sub (codyWaite4 y n c1 c2 c3 c4) (exactReduce y n P))
  have herr := codyWaite4_error_bound y P c1 c2 c3 c4 eps n N heps hn
  exact QVal.le_of_eqv_left habsSplit (QVal.le_trans htri (QVal.add_le_add hexact herr))

/-- Rounded 4-part Cody-Waite subtraction with per-step floating-point rounding errors `e1..e4`. -/
def codyWaite4Rounded (y : QVal) (n : Int) (c1 c2 c3 c4 e1 e2 e3 e4 : QVal) : QVal :=
  let r1 := QVal.add (QVal.sub y (QVal.scaleInt n c1)) e1
  let r2 := QVal.add (QVal.sub r1 (QVal.scaleInt n c2)) e2
  let r3 := QVal.add (QVal.sub r2 (QVal.scaleInt n c3)) e3
  QVal.add (QVal.sub r3 (QVal.scaleInt n c4)) e4

/-- Helper: pull additive rounding error out of one `sub`-then-`add` step. -/
private theorem sub_add_pull (x e s e' : QVal) :
    QVal.eqv (QVal.add (QVal.sub (QVal.add x e) s) e')
             (QVal.add (QVal.sub x s) (QVal.add e e')) := by
  unfold QVal.sub
  -- `((x + e) + -s) + e' = ((x + -s) + e) + e' = (x + -s) + (e + e')`
  have h1 : QVal.eqv (QVal.add (QVal.add x e) (QVal.neg s))
                     (QVal.add (QVal.add x (QVal.neg s)) e) :=
    QVal.eqv_trans (QVal.add_assoc x e (QVal.neg s))
      (QVal.eqv_trans (QVal.add_congr (QVal.eqv_refl x) (QVal.add_comm e (QVal.neg s)))
        (QVal.eqv_symm (QVal.add_assoc x (QVal.neg s) e)))
  exact QVal.eqv_trans (QVal.add_congr h1 (QVal.eqv_refl e'))
    (QVal.add_assoc (QVal.add x (QVal.neg s)) e e')

/-- Helper: `codyWaite4Rounded` decomposes into exact `codyWaite4` plus sum of 4 rounding errors. -/
theorem codyWaite4Rounded_decomp (y c1 c2 c3 c4 e1 e2 e3 e4 : QVal) (n : Int) :
    QVal.eqv
      (codyWaite4Rounded y n c1 c2 c3 c4 e1 e2 e3 e4)
      (QVal.add (codyWaite4 y n c1 c2 c3 c4) (QVal.add (QVal.add (QVal.add e1 e2) e3) e4)) := by
  unfold codyWaite4Rounded codyWaite4
  have s2 := sub_add_pull (QVal.sub y (QVal.scaleInt n c1)) e1 (QVal.scaleInt n c2) e2
  have s3 := QVal.eqv_trans
    (QVal.add_congr (QVal.sub_congr s2 (QVal.eqv_refl _)) (QVal.eqv_refl e3))
    (sub_add_pull _ (QVal.add e1 e2) (QVal.scaleInt n c3) e3)
  exact QVal.eqv_trans
    (QVal.add_congr (QVal.sub_congr s3 (QVal.eqv_refl _)) (QVal.eqv_refl e4))
    (sub_add_pull _ (QVal.add (QVal.add e1 e2) e3) (QVal.scaleInt n c4) e4)

/-- Theorem 13 (L2): Total error bound under 4-step floating-point rounding perturbations:
    if `|P - C| ≤ eps`, `|n| ≤ N`, and each step rounding error satisfies `|eᵢ| ≤ rho`, then
    `|codyWaite4Rounded y n c1..c4 e1..e4 - (y - n * P)| ≤ N * eps + 4 * rho`. -/
theorem codyWaite4_rounded_error_bound
    (y P c1 c2 c3 c4 e1 e2 e3 e4 eps rho : QVal) (n : Int) (N : Nat)
    (heps : QVal.le (QVal.abs (QVal.sub P (cwSum4 c1 c2 c3 c4))) eps)
    (hn : n.natAbs ≤ N)
    (he1 : QVal.le (QVal.abs e1) rho)
    (he2 : QVal.le (QVal.abs e2) rho)
    (he3 : QVal.le (QVal.abs e3) rho)
    (he4 : QVal.le (QVal.abs e4) rho) :
    QVal.le
      (QVal.abs (QVal.sub (codyWaite4Rounded y n c1 c2 c3 c4 e1 e2 e3 e4) (exactReduce y n P)))
      (QVal.add (QVal.scaleInt (N : Int) eps) (QVal.scaleInt 4 rho)) := by
  let errSum := QVal.add (QVal.add (QVal.add e1 e2) e3) e4
  have hdecomp : QVal.eqv
      (QVal.sub (codyWaite4Rounded y n c1 c2 c3 c4 e1 e2 e3 e4) (exactReduce y n P))
      (QVal.add (QVal.sub (codyWaite4 y n c1 c2 c3 c4) (exactReduce y n P)) errSum) := by
    have hA := QVal.sub_congr (codyWaite4Rounded_decomp y c1 c2 c3 c4 e1 e2 e3 e4 n) (QVal.eqv_refl (exactReduce y n P))
    unfold QVal.sub
    have hB : QVal.eqv
        (QVal.add (QVal.add (codyWaite4 y n c1 c2 c3 c4) errSum) (QVal.neg (exactReduce y n P)))
        (QVal.add (QVal.add (codyWaite4 y n c1 c2 c3 c4) (QVal.neg (exactReduce y n P))) errSum) :=
      QVal.eqv_trans (QVal.add_assoc _ _ _)
        (QVal.eqv_trans (QVal.add_congr (QVal.eqv_refl _) (QVal.add_comm _ _))
          (QVal.eqv_symm (QVal.add_assoc _ _ _)))
    exact QVal.eqv_trans hA hB
  have h1 := QVal.abs_eqv_of_eqv hdecomp
  have h2 := QVal.abs_add_le (QVal.sub (codyWaite4 y n c1 c2 c3 c4) (exactReduce y n P)) errSum
  have hcw := codyWaite4_error_bound y P c1 c2 c3 c4 eps n N heps hn
  have hsum12 : QVal.le (QVal.abs (QVal.add e1 e2)) (QVal.add rho rho) :=
    QVal.le_trans (QVal.abs_add_le e1 e2) (QVal.add_le_add he1 he2)
  have hsum123 : QVal.le (QVal.abs (QVal.add (QVal.add e1 e2) e3)) (QVal.add (QVal.add rho rho) rho) :=
    QVal.le_trans (QVal.abs_add_le (QVal.add e1 e2) e3) (QVal.add_le_add hsum12 he3)
  have hsum4 : QVal.le (QVal.abs errSum) (QVal.add (QVal.add (QVal.add rho rho) rho) rho) :=
    QVal.le_trans (QVal.abs_add_le (QVal.add (QVal.add e1 e2) e3) e4) (QVal.add_le_add hsum123 he4)
  have hsum4' : QVal.le (QVal.abs errSum) (QVal.scaleInt 4 rho) :=
    QVal.le_of_eqv_right hsum4 (QVal.add_four_same rho)
  exact QVal.le_of_eqv_left h1 (QVal.le_trans h2 (QVal.add_le_add hcw hsum4'))

/-- Quadrant evaluation `sin(q * pi/2 + r)` from odd `sinK` and even `cosK` kernels. -/
def evalSinQuad (sinK cosK : QVal → QVal) (n : Int) (r : QVal) : QVal :=
  let q := n % 4
  if q == 0 then sinK r
  else if q == 1 then cosK r
  else if q == 2 then QVal.neg (sinK r)
  else QVal.neg (cosK r)

/-- Theorem 14 (L2): Quadrant reduction `n % 4` is canonical in `[0, 3]` and `2*pi`-periodic. -/
theorem quadrant_mod4_canonical_and_periodic (sinK cosK : QVal → QVal) (n m : Int) (r : QVal) :
    (0 ≤ n % 4 ∧ n % 4 < 4) ∧
    evalSinQuad sinK cosK (n + 4 * m) r = evalSinQuad sinK cosK n r := by
  constructor
  · omega
  · unfold evalSinQuad
    have hmod : (n + 4 * m) % 4 = n % 4 := by omega
    rw [hmod]

/-- Theorem 15 (L2): Odd symmetry `sin(-x) = -sin(x)` across all 4 quadrants when `sinK` is odd
    and `cosK` is even. -/
theorem evalSinQuad_odd_symmetry (sinK cosK : QVal → QVal)
    (hSinOdd : ∀ r, QVal.eqv (sinK (QVal.neg r)) (QVal.neg (sinK r)))
    (hCosEven : ∀ r, QVal.eqv (cosK (QVal.neg r)) (cosK r))
    (n : Int) (r : QVal) :
    QVal.eqv (evalSinQuad sinK cosK (-n) (QVal.neg r)) (QVal.neg (evalSinQuad sinK cosK n r)) := by
  unfold evalSinQuad
  have hq : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hq with h0 | h1 | h2 | h3
  · have hn : (-n) % 4 = 0 := by omega
    simp only [h0, hn, beq_self_eq_true, ↓reduceIte]
    exact hSinOdd r
  · have hn : (-n) % 4 = 3 := by omega
    simp only [h1, hn]
    exact QVal.neg_congr (hCosEven r)
  · have hn : (-n) % 4 = 2 := by omega
    simp only [h2, hn]
    exact QVal.neg_congr (hSinOdd r)
  · have hn : (-n) % 4 = 1 := by omega
    simp only [h3, hn]
    exact QVal.eqv_trans (hCosEven r) (QVal.eqv_symm (QVal.neg_neg (cosK r)))

/-- Negative Control 3 (L2): Concrete kernel-checked counterexample proving 1-part `pi/2`
    subtraction exceeds tolerance `1/1000` at `n = 10000`, whereas 4-part Cody-Waite stays
    strictly within `1/1000` (using exact rational decimal expansion of `pi/2`). -/
theorem neg_l2_one_part_exceeds_tol_four_part_passes :
    let P  : QVal := ⟨157079632679, 100000000000, by decide⟩
    let c1 : QVal := ⟨15707, 10000, by decide⟩
    let c2 : QVal := ⟨963, 10000000, by decide⟩
    let c3 : QVal := ⟨267, 10000000000, by decide⟩
    let c4 : QVal := ⟨9, 100000000000, by decide⟩
    let tol : QVal := ⟨1, 1000, by decide⟩
    let n : Int := 10000
    let y : QVal := QVal.scaleInt n P
    QVal.lt tol (QVal.abs (QVal.sub (QVal.sub y (QVal.scaleInt n c1)) (exactReduce y n P))) ∧
    QVal.le (QVal.abs (QVal.sub (codyWaite4 y n c1 c2 c3 c4) (exactReduce y n P))) tol := by
  decide

/-- Negative Control 4 (L2): Omitting the quadrant sign flip for `q ∈ {2, 3}` breaks odd symmetry. -/
def buggyEvalSinQuadNoNeg (sinK cosK : QVal → QVal) (n : Int) (r : QVal) : QVal :=
  let q := n % 4
  if q == 0 || q == 2 then sinK r else cosK r

theorem neg_l2_missing_quadrant_sign_breaks_oddness :
    let idK : QVal → QVal := fun r => r
    let oneK : QVal → QVal := fun _ => QVal.one
    ¬ QVal.eqv
        (buggyEvalSinQuadNoNeg idK oneK (-1) (QVal.neg QVal.one))
        (QVal.neg (buggyEvalSinQuadNoNeg idK oneK 1 QVal.one)) := by
  decide


/-! ============================================================================
    PART 3 (CODEX L3): CHECKED TENSOR LAYOUT INDEX-BOUNDS SOUNDNESS
    ============================================================================ -/

/-- Fail-closed error taxonomy for checked N-D tensor layout indexing. -/
inductive LayoutErr where
  | invalidLayout
  | rankMismatch
  | outOfBounds
  deriving DecidableEq, Repr

/-- Strided N-D tensor layout descriptor (mirroring `zed/lib/ml/torch/tensor.zed`). -/
structure TensorLayout where
  shape : List Nat
  strides : List Int
  offset : Int
  bufLen : Nat
  deriving DecidableEq, Repr

/-- Total element count of a tensor shape. -/
def shapeNumel : List Nat → Nat
  | [] => 1
  | d :: ds => d * shapeNumel ds

/-- Row-major C-contiguous strides for a shape. -/
def contiguousStrides : List Nat → List Nat
  | [] => []
  | _ :: ds => shapeNumel ds :: contiguousStrides ds

/-- Minimum reachable offset contribution of one axis with extent `d > 0` and signed stride `s`. -/
def axisMin (d : Nat) (s : Int) : Int :=
  if 0 ≤ s then 0 else ((d - 1 : Nat) : Int) * s

/-- Maximum reachable offset contribution of one axis with extent `d > 0` and signed stride `s`. -/
def axisMax (d : Nat) (s : Int) : Int :=
  if 0 ≤ s then ((d - 1 : Nat) : Int) * s else 0

/-- Sum of minimum axis contributions across `(shape, strides)`. -/
def sumAxisMin : List Nat → List Int → Int
  | [], [] => 0
  | d :: ds, s :: ss => axisMin d s + sumAxisMin ds ss
  | _, _ => 0

/-- Sum of maximum axis contributions across `(shape, strides)`. -/
def sumAxisMax : List Nat → List Int → Int
  | [], [] => 0
  | d :: ds, s :: ss => axisMax d s + sumAxisMax ds ss
  | _, _ => 0

/-- Checked tensor layout invariant: rank-aligned, and if non-empty then the entire reachable
    signed-stride address envelope `[offset + sumAxisMin, offset + sumAxisMax]` lies inside
    `[0, bufLen - 1]`. -/
def CheckedLayout (L : TensorLayout) : Prop :=
  L.shape.length = L.strides.length ∧
  (shapeNumel L.shape > 0 →
    0 ≤ L.offset + sumAxisMin L.shape L.strides ∧
    L.offset + sumAxisMax L.shape L.strides < (L.bufLen : Int))

/-- Executable decidable layout check matching `CheckedLayout`. -/
def checkLayoutBool (L : TensorLayout) : Bool :=
  decide (L.shape.length = L.strides.length) &&
  (decide (shapeNumel L.shape = 0) ||
    (decide (0 ≤ L.offset + sumAxisMin L.shape L.strides) &&
     decide (L.offset + sumAxisMax L.shape L.strides < (L.bufLen : Int))))

theorem checkLayoutBool_iff (L : TensorLayout) :
    checkLayoutBool L = true ↔ CheckedLayout L := by
  unfold checkLayoutBool CheckedLayout
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨hlen, hrest⟩
    refine ⟨hlen, fun hpos => ?_⟩
    cases hrest with
    | inl hz => omega
    | inr hbounds => exact hbounds
  · intro ⟨hlen, himp⟩
    refine ⟨hlen, ?_⟩
    by_cases hz : shapeNumel L.shape = 0
    · exact Or.inl hz
    · exact Or.inr (himp (Nat.pos_of_ne_zero hz))

/-- Coordinate-wise in-bounds predicate: `0 ≤ idx < dim` for every axis. -/
inductive InBounds : List Nat → List Int → Prop where
  | nil : InBounds [] []
  | cons {d : Nat} {ds : List Nat} {i : Int} {is : List Int} :
      0 ≤ i → i < (d : Int) → InBounds ds is → InBounds (d :: ds) (i :: is)

/-- Raw strided inner product `∑ i, indices[i] * strides[i]`. -/
def dotStrides : List Int → List Int → Int
  | [], [] => 0
  | i :: is, s :: ss => i * s + dotStrides is ss
  | _, _ => 0

/-- Raw physical offset computation `offset + dotStrides indices strides`. -/
def rawIndexOffset (L : TensorLayout) (indices : List Int) : Int :=
  L.offset + dotStrides indices L.strides

/-- Helper: check all coordinates are in-bounds and accumulate offset. -/
def checkedDotAux : List Nat → List Int → List Int → Except LayoutErr Int
  | [], [], [] => .ok 0
  | d :: ds, s :: ss, i :: is =>
      if decide (0 ≤ i) && decide (i < (d : Int)) then
        match checkedDotAux ds ss is with
        | .error e => .error e
        | .ok rest => .ok (i * s + rest)
      else .error .outOfBounds
  | _, _, _ => .error .rankMismatch

/-- Fail-closed checked tensor index lookup: validates layout, rank, and every coordinate bound. -/
def checkedIndexOffset (L : TensorLayout) (indices : List Int) : Except LayoutErr Int :=
  if checkLayoutBool L = false then .error .invalidLayout
  else if indices.length != L.shape.length then .error .rankMismatch
  else
    match checkedDotAux L.shape L.strides indices with
    | .error e => .error e
    | .ok dot => .ok (L.offset + dot)

theorem inBounds_implies_numel_pos :
    ∀ {ds : List Nat} {is : List Int}, InBounds ds is → shapeNumel ds > 0
  | [], [], .nil => Nat.zero_lt_one
  | d :: ds, i :: is, .cons hi0 hid hrest => by
    unfold shapeNumel
    have hd : d > 0 := by omega
    exact Nat.mul_pos hd (inBounds_implies_numel_pos hrest)

/-- Theorem 16 (L3): Signed-stride envelope theorem:
    for every in-bounds coordinate vector, `dotStrides` lies in `[sumAxisMin, sumAxisMax]`. -/
theorem dotStrides_in_envelope :
    ∀ {ds : List Nat} {ss : List Int} {is : List Int},
      ds.length = ss.length → InBounds ds is →
      sumAxisMin ds ss ≤ dotStrides is ss ∧ dotStrides is ss ≤ sumAxisMax ds ss
  | [], [], [], _, .nil => ⟨Int.le_refl 0, Int.le_refl 0⟩
  | d :: ds, s :: ss, i :: is, hlen, .cons hi0 hid hrest => by
    have hlen' : ds.length = ss.length := Nat.succ.inj hlen
    have ih := dotStrides_in_envelope hlen' hrest
    unfold sumAxisMin sumAxisMax dotStrides axisMin axisMax
    have hd1 : i ≤ ((d - 1 : Nat) : Int) := by omega
    by_cases hs : 0 ≤ s
    · simp only [hs, ↓reduceIte]
      have hlo : 0 ≤ i * s := Int.mul_nonneg hi0 hs
      have hhi : i * s ≤ ((d - 1 : Nat) : Int) * s := Int.mul_le_mul_of_nonneg_right hd1 hs
      omega
    · simp only [hs, ↓reduceIte]
      have hsneg : 0 ≤ -s := by omega
      have hhi : i * s ≤ 0 := by
        have := Int.mul_nonneg hi0 hsneg
        have heq : i * (-s) = -(i * s) := Int.mul_neg i s
        omega
      have hlo : ((d - 1 : Nat) : Int) * s ≤ i * s := by
        have := Int.mul_le_mul_of_nonneg_right hd1 hsneg
        have heq1 : i * (-s) = -(i * s) := Int.mul_neg i s
        have heq2 : ((d - 1 : Nat) : Int) * (-s) = -(((d - 1 : Nat) : Int) * s) := Int.mul_neg _ _
        omega
      omega

/-- Theorem 17 (L3): Physical memory-safety soundness:
    for any `CheckedLayout L` and any in-bounds `indices`, `0 ≤ rawIndexOffset L indices < L.bufLen`. -/
theorem checkedLayout_safe_offset {L : TensorLayout} {indices : List Int}
    (hL : CheckedLayout L) (hib : InBounds L.shape indices) :
    0 ≤ rawIndexOffset L indices ∧ rawIndexOffset L indices < (L.bufLen : Int) := by
  have hpos := inBounds_implies_numel_pos hib
  rcases hL with ⟨hlen, hbounds⟩
  rcases hbounds hpos with ⟨hmin, hmax⟩
  rcases dotStrides_in_envelope hlen hib with ⟨hdmin, hdmax⟩
  unfold rawIndexOffset
  omega

theorem checkedDotAux_ok_iff :
    ∀ {ds : List Nat} {ss is : List Int},
      ds.length = ss.length → ds.length = is.length →
      (∀ off, checkedDotAux ds ss is = .ok off ↔ InBounds ds is ∧ off = dotStrides is ss)
  | [], [], [], _, _, off => by
    unfold checkedDotAux dotStrides
    constructor
    · intro h; cases h; exact ⟨InBounds.nil, rfl⟩
    · intro ⟨_, h⟩; subst h; rfl
  | d :: ds, s :: ss, i :: is, hlen1, hlen2, off => by
    have h1 : ds.length = ss.length := Nat.succ.inj hlen1
    have h2 : ds.length = is.length := Nat.succ.inj hlen2
    unfold checkedDotAux dotStrides
    constructor
    · intro h
      by_cases hb : (decide (0 ≤ i) && decide (i < (d : Int))) = true
      · simp only [hb, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        cases hrec : checkedDotAux ds ss is with
        | error e => simp [hrec] at h
        | ok rest =>
          simp only [hrec, Except.ok.injEq] at h
          have ih := (checkedDotAux_ok_iff h1 h2 rest).mp hrec
          exact ⟨InBounds.cons hb.1 hb.2 ih.1, by omega⟩
      · simp [hb] at h
    · intro ⟨hib, hoff⟩
      cases hib with
      | cons hi0 hid hrest =>
        have hb : (decide (0 ≤ i) && decide (i < (d : Int))) = true := by
          simp [hi0, hid]
        simp only [hb, ↓reduceIte]
        have hrec := (checkedDotAux_ok_iff h1 h2 (dotStrides is ss)).mpr ⟨hrest, rfl⟩
        rw [hrec, hoff]

/-- Theorem 18 (L3): End-to-end soundness of `checkedIndexOffset`:
    every `.ok off` returned by `checkedIndexOffset L indices` is strictly within `[0, L.bufLen)`. -/
theorem checkedIndexOffset_sound {L : TensorLayout} {indices : List Int} {off : Int}
    (h : checkedIndexOffset L indices = .ok off) :
    0 ≤ off ∧ off < (L.bufLen : Int) ∧ off = rawIndexOffset L indices := by
  unfold checkedIndexOffset at h
  cases hchk : checkLayoutBool L with
  | false => simp [hchk] at h
  | true =>
    simp only [hchk, Bool.true_eq_false, ↓reduceIte] at h
    have hL : CheckedLayout L := (checkLayoutBool_iff L).mp hchk
    by_cases hr : (indices.length != L.shape.length) = true
    · simp [hr] at h
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
      have hlenI : L.shape.length = indices.length := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hr
        exact hr.symm
      cases hdot : checkedDotAux L.shape L.strides indices with
      | error e => simp [hdot] at h
      | ok d =>
        simp only [hdot, Except.ok.injEq] at h
        have ⟨hib, hd⟩ := (checkedDotAux_ok_iff hL.1 hlenI d).mp hdot
        have hsafe := checkedLayout_safe_offset hL hib
        have hoff : off = rawIndexOffset L indices := by
          unfold rawIndexOffset; omega
        rw [hoff]
        exact ⟨hsafe.1, hsafe.2, rfl⟩

/-- Theorem 19 (L3): Fail-closed rejection on rank mismatch or invalid layout. -/
theorem checkedIndexOffset_rejects_rank_mismatch {L : TensorLayout} {indices : List Int}
    (hL : CheckedLayout L) (hne : indices.length ≠ L.shape.length) :
    checkedIndexOffset L indices = .error .rankMismatch := by
  unfold checkedIndexOffset
  rw [(checkLayoutBool_iff L).mpr hL]
  have hbn : (indices.length != L.shape.length) = true := bne_iff_ne.mpr hne
  simp [hbn]

/-- Helper: contiguous strides length matches shape length. -/
theorem contiguousStrides_length (shape : List Nat) :
    (contiguousStrides shape).length = shape.length := by
  induction shape with
  | nil => rfl
  | cons d ds ih => simp [contiguousStrides, ih]

/-- Helper: `sumAxisMin` for contiguous (non-negative) strides is `0`. -/
theorem sumAxisMin_contiguous (shape : List Nat) :
    sumAxisMin shape ((contiguousStrides shape).map Int.ofNat) = 0 := by
  induction shape with
  | nil => rfl
  | cons d ds ih =>
    unfold contiguousStrides List.map sumAxisMin axisMin
    have hnn : (0 : Int) ≤ Int.ofNat (shapeNumel ds) := Int.natCast_nonneg _
    simp only [hnn, ↓reduceIte, Int.zero_add]
    exact ih

/-- Helper: `sumAxisMax` for non-empty contiguous strides equals `shapeNumel shape - 1`. -/
theorem sumAxisMax_contiguous :
    ∀ (shape : List Nat), shapeNumel shape > 0 →
      sumAxisMax shape ((contiguousStrides shape).map Int.ofNat) + 1 = (shapeNumel shape : Int)
  | [], _ => rfl
  | d :: ds, hpos => by
    unfold shapeNumel at hpos
    have hd : d > 0 := by
      cases d with
      | zero => simp at hpos
      | succ _ => exact Nat.succ_pos _
    have hds : shapeNumel ds > 0 := by
      cases h : shapeNumel ds with
      | zero => rw [h, Nat.mul_zero] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
      | succ _ => exact Nat.succ_pos _
    have ih := sumAxisMax_contiguous ds hds
    simp only [contiguousStrides, List.map, sumAxisMax, axisMax, shapeNumel, Int.ofNat_eq_natCast]
    have hnn : (0 : Int) ≤ (shapeNumel ds : Int) := Int.natCast_nonneg _
    simp only [hnn, ↓reduceIte]
    have hmul : ((d - 1 : Nat) : Int) * (shapeNumel ds : Int) + (shapeNumel ds : Int) =
        ((d * shapeNumel ds : Nat) : Int) := by
      rw [Int.natCast_mul]
      have hdEq : ((d - 1 : Nat) : Int) + 1 = (d : Int) := by omega
      calc
        ((d - 1 : Nat) : Int) * (shapeNumel ds : Int) + (shapeNumel ds : Int)
            = ((d - 1 : Nat) : Int) * (shapeNumel ds : Int) + 1 * (shapeNumel ds : Int) := by
                rw [Int.one_mul]
        _ = (((d - 1 : Nat) : Int) + 1) * (shapeNumel ds : Int) := (Int.add_mul _ _ _).symm
        _ = (d : Int) * (shapeNumel ds : Int) := by rw [hdEq]
    omega

/-- Theorem 20 (L3): Row-major contiguous layout with `shapeNumel shape ≤ bufLen` is always `CheckedLayout`. -/
theorem contiguous_layout_checked (shape : List Nat) (bufLen : Nat)
    (hbuf : shapeNumel shape ≤ bufLen) :
    CheckedLayout ⟨shape, (contiguousStrides shape).map Int.ofNat, 0, bufLen⟩ := by
  unfold CheckedLayout
  dsimp only
  refine ⟨by simp [contiguousStrides_length], fun hpos => ?_⟩
  rw [sumAxisMin_contiguous shape]
  have hmax := sumAxisMax_contiguous shape hpos
  omega

/-- Theorem 21 (L3): Injectivity (zero-aliasing) of row-major contiguous indexing:
    distinct in-bounds N-D indices map to distinct physical buffer offsets. -/
theorem contiguous_dotStrides_injective :
    ∀ {shape : List Nat} {i1 i2 : List Int},
      InBounds shape i1 → InBounds shape i2 →
      dotStrides i1 ((contiguousStrides shape).map Int.ofNat) =
      dotStrides i2 ((contiguousStrides shape).map Int.ofNat) →
      i1 = i2
  | [], [], [], .nil, .nil, _ => rfl
  | d :: ds, a :: as, b :: bs, .cons ha0 had has, .cons hb0 hbd hbs, heq => by
    unfold contiguousStrides List.map dotStrides at heq
    have hlen : ds.length = ((contiguousStrides ds).map Int.ofNat).length := by
      simp [contiguousStrides_length]
    have hpos : shapeNumel ds > 0 := inBounds_implies_numel_pos has
    have hmin := sumAxisMin_contiguous ds
    have hmax := sumAxisMax_contiguous ds hpos
    have hba := dotStrides_in_envelope hlen has
    have hbb := dotStrides_in_envelope hlen hbs
    rw [hmin] at hba hbb
    have hA_lo : 0 ≤ dotStrides as ((contiguousStrides ds).map Int.ofNat) := hba.1
    have hA_hi : dotStrides as ((contiguousStrides ds).map Int.ofNat) < Int.ofNat (shapeNumel ds) := by
      change dotStrides as ((contiguousStrides ds).map Int.ofNat) < (shapeNumel ds : Int); omega
    have hB_lo : 0 ≤ dotStrides bs ((contiguousStrides ds).map Int.ofNat) := hbb.1
    have hB_hi : dotStrides bs ((contiguousStrides ds).map Int.ofNat) < Int.ofNat (shapeNumel ds) := by
      change dotStrides bs ((contiguousStrides ds).map Int.ofNat) < (shapeNumel ds : Int); omega
    have hab : a = b := by
      by_cases hlt : a < b
      · have hstep : (a + 1) * Int.ofNat (shapeNumel ds) ≤ b * Int.ofNat (shapeNumel ds) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
        rw [Int.add_mul, Int.one_mul] at hstep
        omega
      · by_cases hgt : b < a
        · have hstep : (b + 1) * Int.ofNat (shapeNumel ds) ≤ a * Int.ofNat (shapeNumel ds) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
          rw [Int.add_mul, Int.one_mul] at hstep
          omega
        · omega
    subst hab
    have hrestEq :
        dotStrides as ((contiguousStrides ds).map Int.ofNat) =
        dotStrides bs ((contiguousStrides ds).map Int.ofNat) := by omega
    have htail := contiguous_dotStrides_injective has hbs hrestEq
    subst htail
    rfl

/-- Theorem 22 (L3): Zero-copy 2D transpose preserves `CheckedLayout` exactly. -/
theorem transpose2d_preserves_checked (d0 d1 : Nat) (s0 s1 off : Int) (bufLen : Nat)
    (h : CheckedLayout ⟨[d0, d1], [s0, s1], off, bufLen⟩) :
    CheckedLayout ⟨[d1, d0], [s1, s0], off, bufLen⟩ := by
  unfold CheckedLayout at *
  dsimp only at h ⊢
  rcases h with ⟨_, hbounds⟩
  refine ⟨rfl, fun hpos => ?_⟩
  have hpos' : shapeNumel [d0, d1] > 0 := by
    simp only [shapeNumel, Nat.mul_one] at hpos ⊢
    rw [Nat.mul_comm]; exact hpos
  rcases hbounds hpos' with ⟨hmin, hmax⟩
  simp only [sumAxisMin, sumAxisMax] at hmin hmax ⊢
  omega

/-- Theorem 23 (L3): Zero-copy broadcasting along a new leading axis with stride `0`
    preserves `CheckedLayout` for any broadcast extent `k`. -/
theorem broadcast_leading_preserves_checked (L : TensorLayout) (k : Nat)
    (h : CheckedLayout L) :
    CheckedLayout ⟨k :: L.shape, 0 :: L.strides, L.offset, L.bufLen⟩ := by
  unfold CheckedLayout at *
  dsimp only at *
  rcases h with ⟨hlen, hbounds⟩
  refine ⟨by simp [hlen], fun hpos => ?_⟩
  unfold shapeNumel at hpos
  have hposL : shapeNumel L.shape > 0 := by
    cases h0 : shapeNumel L.shape with
    | zero => rw [h0, Nat.mul_zero] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
    | succ _ => exact Nat.succ_pos _
  rcases hbounds hposL with ⟨hmin, hmax⟩
  unfold sumAxisMin sumAxisMax axisMin axisMax
  simp only [Int.le_refl, ↓reduceIte, Int.mul_zero, Int.zero_add]
  exact ⟨hmin, hmax⟩

/-- Theorem 24 (L3): Zero-copy slicing on the leading axis `[start, start + len)` with
    `start + len ≤ d` preserves `CheckedLayout`. -/
theorem slice_leading_preserves_checked
    (d len start : Nat) (ds : List Nat) (s : Int) (ss : List Int) (off : Int) (bufLen : Nat)
    (hL : CheckedLayout ⟨d :: ds, s :: ss, off, bufLen⟩)
    (hslice : start + len ≤ d) :
    CheckedLayout ⟨len :: ds, s :: ss, off + (start : Int) * s, bufLen⟩ := by
  unfold CheckedLayout at *
  dsimp only at hL ⊢
  rcases hL with ⟨hlen, hbounds⟩
  refine ⟨by simpa using hlen, fun hpos => ?_⟩
  unfold shapeNumel at hpos
  have hlenPos : len > 0 := by
    cases len with
    | zero => simp at hpos
    | succ _ => exact Nat.succ_pos _
  have hdsPos : shapeNumel ds > 0 := by
    cases h0 : shapeNumel ds with
    | zero => rw [h0, Nat.mul_zero] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
    | succ _ => exact Nat.succ_pos _
  have hdPos : d > 0 := by omega
  have hposOrig : shapeNumel (d :: ds) > 0 := Nat.mul_pos hdPos hdsPos
  rcases hbounds hposOrig with ⟨hmin, hmax⟩
  simp only [sumAxisMin, sumAxisMax, axisMin, axisMax] at hmin hmax ⊢
  by_cases hs : 0 ≤ s
  · simp only [hs, ↓reduceIte] at hmin hmax ⊢
    have h1 : 0 ≤ (start : Int) * s := Int.mul_nonneg (Int.natCast_nonneg start) hs
    have h2 : ((start : Int) + ((len - 1 : Nat) : Int)) * s ≤ ((d - 1 : Nat) : Int) * s :=
      Int.mul_le_mul_of_nonneg_right (by omega) hs
    rw [Int.add_mul] at h2
    omega
  · simp only [hs, ↓reduceIte] at hmin hmax ⊢
    have hsneg : 0 ≤ -s := by omega
    have h1 : (start : Int) * s ≤ 0 := by
      have := Int.mul_nonneg (Int.natCast_nonneg start) hsneg
      have heq : (start : Int) * (-s) = -((start : Int) * s) := Int.mul_neg _ _
      omega
    have h2 : ((d - 1 : Nat) : Int) * s ≤ ((start : Int) + ((len - 1 : Nat) : Int)) * s := by
      have := Int.mul_le_mul_of_nonneg_right (c := -s) (a := (start : Int) + ((len - 1 : Nat) : Int))
        (b := ((d - 1 : Nat) : Int)) (by omega) hsneg
      have e1 : ((start : Int) + ((len - 1 : Nat) : Int)) * (-s) =
          -(((start : Int) + ((len - 1 : Nat) : Int)) * s) := Int.mul_neg _ _
      have e2 : ((d - 1 : Nat) : Int) * (-s) = -(((d - 1 : Nat) : Int) * s) := Int.mul_neg _ _
      omega
    rw [Int.add_mul] at h2
    omega

/-- Negative Control 5 (L3): Unchecked stride `[3, 1]` on a `2×2` tensor with `bufLen = 4`
    produces out-of-bounds physical offset `4 ≥ 4` on in-bounds index `[1, 1]`, whereas
    `checkedIndexOffset` rejects the layout fail-closed with `.invalidLayout`. -/
theorem neg_l3_unchecked_stride_oob_blocked :
    let badL : TensorLayout := ⟨[2, 2], [3, 1], 0, 4⟩
    rawIndexOffset badL [1, 1] = 4 ∧
    checkedIndexOffset badL [1, 1] = .error .invalidLayout := by
  decide

/-- Negative Control 6 (L3): Negative coordinate and rank mismatch are rejected fail-closed. -/
theorem neg_l3_oob_and_rank_mismatch_rejected :
    let goodL : TensorLayout := ⟨[2, 2], [2, 1], 0, 4⟩
    checkedIndexOffset goodL [-1, 0] = .error .outOfBounds ∧
    checkedIndexOffset goodL [2, 0] = .error .outOfBounds ∧
    checkedIndexOffset goodL [0] = .error .rankMismatch ∧
    checkedIndexOffset goodL [1, 1] = .ok 3 := by
  decide


/-! ============================================================================
    PART 4: MASTER END-TO-END COMPOSITION THEOREM
    ============================================================================ -/

/-- Theorem 25 (Master): Unified soundness across Codex L1 (fail-closed semilattice merge),
    L2 (4-part Cody-Waite trig range reduction error & rounding bounds), and
    L3 (checked strided tensor layout memory-safety soundness). -/
theorem codex_l1_l2_l3_master_sound
    -- L1 inputs
    {a b c : LatticeVal} (ha : ValidLattice a) (hb : ValidLattice b) (hc : ValidLattice c)
    (hab : Compatible a b) (hbc : Compatible b c)
    -- L2 inputs
    (y P c1 c2 c3 c4 e1 e2 e3 e4 eps rho : QVal) (n : Int) (N : Nat)
    (heps : QVal.le (QVal.abs (QVal.sub P (cwSum4 c1 c2 c3 c4))) eps)
    (hn : n.natAbs ≤ N)
    (he1 : QVal.le (QVal.abs e1) rho) (he2 : QVal.le (QVal.abs e2) rho)
    (he3 : QVal.le (QVal.abs e3) rho) (he4 : QVal.le (QVal.abs e4) rho)
    -- L3 inputs
    {L : TensorLayout} {indices : List Int} {off : Int}
    (hIdx : checkedIndexOffset L indices = .ok off) :
    -- L1 conclusions: idempotence, commutativity, associativity
    (mergeChecked a a = .ok a ∧
     mergeChecked a b = mergeChecked b a ∧
     (mergeChecked a b >>= fun ab => mergeChecked ab c) =
     (mergeChecked b c >>= fun bc => mergeChecked a bc)) ∧
    -- L2 conclusion: 4-part Cody-Waite + 4-step rounding total error bound
    QVal.le
      (QVal.abs (QVal.sub (codyWaite4Rounded y n c1 c2 c3 c4 e1 e2 e3 e4) (exactReduce y n P)))
      (QVal.add (QVal.scaleInt (N : Int) eps) (QVal.scaleInt 4 rho)) ∧
    -- L3 conclusion: checked physical buffer offset is strictly within `[0, L.bufLen)`
    (0 ≤ off ∧ off < (L.bufLen : Int)) := by
  refine ⟨⟨mergeChecked_idem ha, mergeChecked_comm ha hb, mergeChecked_assoc ha hb hc hab hbc⟩,
          codyWaite4_rounded_error_bound y P c1 c2 c3 c4 e1 e2 e3 e4 eps rho n N
            heps hn he1 he2 he3 he4,
          ⟨(checkedIndexOffset_sound hIdx).1, (checkedIndexOffset_sound hIdx).2.1⟩⟩

end ZedVerify.CodexL1L2L3LatticeTrigLayoutSound

#print axioms ZedVerify.CodexL1L2L3LatticeTrigLayoutSound.mergeChecked_assoc
#print axioms ZedVerify.CodexL1L2L3LatticeTrigLayoutSound.codyWaite4_rounded_error_bound
#print axioms ZedVerify.CodexL1L2L3LatticeTrigLayoutSound.checkedIndexOffset_sound
#print axioms ZedVerify.CodexL1L2L3LatticeTrigLayoutSound.codex_l1_l2_l3_master_sound
