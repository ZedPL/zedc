/-
  Zero-Trust Lean 4.36.0 Formalization — FP² `@inPlace` Reuse & Perceus Drop-Specialization
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PerceusFipReuseSound.lean

  Self-contained, zero-`sorry`, zero-`admit`, zero-custom-axiom (`Init` only, no Mathlib)
  formal proofs covering five Beyond-Perceus & FP² (`@inPlace`) memory-safety pillars
  plus fail-closed negative controls:

    Section 1 — Acyclic Value Heap, Exact RC Well-Formedness & Uniqueness
      * `rc_exact_no_dangling`
      * `rc_one_unique_single_ref`
      * `rc_one_unique_root_no_heap_alias`
      * `acyclic_heap_no_cycle`
      * `drop_addr_preserves_rc_exact_and_acyclic`

    Section 2 — Reuse-Token Soundness (`drop_reuse` + `alloc_reuse`)
      * `reuse_in_place_preserves_exact_rc`
      * `reuse_zero_net_alloc`
      * `reuse_semantic_equiv_copy_alloc_drop`
      * `reuse_shared_fallback_preserves_exact_rc`

    Section 3 — Drop-Specialization Soundness
      * `drop_spec_equiv_perceus_drop_alloc`
      * `drop_spec_preserves_zero_leak`
      * `drop_spec_keep_field_preserves_rc_exact`

    Section 4 — FP² `@inPlace` Contract Preservation & Composition
      * `fip_reuse_step_is_fip`
      * `fip_composition_zero_alloc`
      * `fip_pipeline_and_iter_zero_alloc`

    Section 5 — Arena Uniqueness for Cyclic & Union-Find Graphs
      * `arena_index_safety`
      * `arena_uf_find_and_union_safe`
      * `arena_cyclic_graph_acyclic_rc`

    Section 6 — Fail-Closed Negative Controls
      * `neg_unchecked_reuse_shared_breaks_rc_exact`
      * `neg_copy_alloc_spikes_peak_heap`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/PerceusFipReuseSound.lean
-/

namespace ZedVerify.PerceusFipReuseSound

/-! ============================================================================
    Section 1: Acyclic Value Heap, Exact RC Well-Formedness & Uniqueness
    ============================================================================ -/

/-- Heap cell address. -/
abbrev Addr := Nat

/-- Field stored inside a heap-allocated constructor value: either an unboxed
    scalar word or a reference-counted pointer to a child heap address. -/
inductive FieldVal where
  | scalar (v : Int)
  | ptr    (a : Addr)
  deriving DecidableEq, Repr

/-- Heap constructor value with constructor tag and ordered field list. -/
structure Val where
  tag    : Nat
  fields : List FieldVal
  deriving DecidableEq, Repr

/-- Perceus value heap mapping each address to an optional `(refcount, value)` pair. -/
abbrev Heap := Addr → Option (Nat × Val)

/-- Overwrite heap slot `a` with `some cell`. -/
def heapSet (h : Heap) (a : Addr) (cell : Nat × Val) : Heap :=
  fun x => if x = a then some cell else h x

/-- Free / clear heap slot `a` to `none`. -/
def heapRemove (h : Heap) (a : Addr) : Heap :=
  fun x => if x = a then none else h x

/-- Extract all child pointer addresses from a field list (preserving multiplicity). -/
def ptrFields : List FieldVal → List Addr
  | [] => []
  | .scalar _ :: fs => ptrFields fs
  | .ptr c :: fs => c :: ptrFields fs

/-- Count occurrences of `target` in an address list. -/
def countAddr (xs : List Addr) (target : Addr) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => (if x = target then 1 else 0) + countAddr rest target

/-- Count occurrences of `.ptr target` in a constructor's field list. -/
def countFieldPtr (fields : List FieldVal) (target : Addr) : Nat :=
  countAddr (ptrFields fields) target

/-- Incoming pointer count contributed by heap cell `a` toward `target`. -/
def cellIncoming (h : Heap) (a target : Addr) : Nat :=
  match h a with
  | none => 0
  | some (_, v) => countFieldPtr v.fields target

/-- Total incoming pointer count to `target` from all live heap slots in `[0, bound)`. -/
def heapIncoming (h : Heap) (target : Addr) : Nat → Nat
  | 0 => 0
  | n + 1 => heapIncoming h target n + cellIncoming h n target

/-- Number of live (allocated) heap cells in `[0, bound)`. -/
def liveCount (h : Heap) : Nat → Nat
  | 0 => 0
  | n + 1 => liveCount h n + (if (h n).isSome then 1 else 0)

/-- Finite support predicate: no live objects exist at or above `bound`. -/
def boundedHeap (h : Heap) (bound : Nat) : Prop :=
  ∀ a, bound ≤ a → h a = none

/-- Exact RC well-formedness with an explicit list of `pending` drop addresses:
    every live object's RC equals its exact incoming pointer count from
    `roots`, `pending`, and live heap slots (and is `≥ 1`), and every dead slot
    has `0` incoming references (zero dangling pointers). -/
def rcExactWith (h : Heap) (roots pending : List Addr) (bound : Nat) : Prop :=
  boundedHeap h bound ∧
  (∀ a : Addr,
    match h a with
    | none => countAddr roots a + countAddr pending a + heapIncoming h a bound = 0
    | some (rc, _) =>
        rc = countAddr roots a + countAddr pending a + heapIncoming h a bound ∧ rc ≥ 1)

/-- Exact RC well-formedness (`rc_exact`): every live object's RC equals its exact
    incoming pointer count from `roots` + live heap slots, with zero dangling references. -/
def rc_exact (h : Heap) (roots : List Addr) (bound : Nat) : Prop :=
  rcExactWith h roots [] bound

/-- Acyclicity witness: a strict topological ranking where every child pointer
    has strictly smaller rank than its parent object. -/
def hasRank (h : Heap) (rank : Addr → Nat) : Prop :=
  ∀ a rc v c, h a = some (rc, v) → FieldVal.ptr c ∈ v.fields → rank c < rank a

/-- Acyclic heap predicate: admits a strict topological ranking on all heap edges. -/
def acyclicHeap (h : Heap) : Prop :=
  ∃ rank : Addr → Nat, hasRank h rank

/-- Non-empty directed pointer path in heap `h` from `src` to `dst`. -/
inductive HeapPathPlus (h : Heap) : Addr → Addr → Prop where
  | edge {a b rc v} :
      h a = some (rc, v) → FieldVal.ptr b ∈ v.fields → HeapPathPlus h a b
  | step {a b c rc v} :
      h a = some (rc, v) → FieldVal.ptr b ∈ v.fields → HeapPathPlus h b c → HeapPathPlus h a c

/-- No dangling heap-to-heap pointers: every pointer field of every live cell points
    to a live cell. -/
def noDanglingHeap (h : Heap) : Prop :=
  ∀ a rc v c, h a = some (rc, v) → FieldVal.ptr c ∈ v.fields →
    ∃ rc_c v_c, h c = some (rc_c, v_c) ∧ rc_c ≥ 1

/-! ### Basic Counting, Incoming-Edge, Live-Count, and Ranking Lemmas -/

private theorem mem_ptrFields_iff (fs : List FieldVal) (c : Addr) :
    c ∈ ptrFields fs ↔ FieldVal.ptr c ∈ fs := by
  induction fs with
  | nil => simp [ptrFields]
  | cons f rest ih =>
      cases f with
      | scalar w => simp [ptrFields, ih]
      | ptr a =>
          simp only [ptrFields, List.mem_cons, FieldVal.ptr.injEq, ih]

private theorem countAddr_append (xs ys : List Addr) (t : Addr) :
    countAddr (xs ++ ys) t = countAddr xs t + countAddr ys t := by
  induction xs with
  | nil => simp [countAddr]
  | cons x rest ih =>
      simp only [List.cons_append, countAddr, ih]
      omega

private theorem countAddr_pos_iff_mem (xs : List Addr) (t : Addr) :
    0 < countAddr xs t ↔ t ∈ xs := by
  induction xs with
  | nil => simp [countAddr]
  | cons x rest ih =>
      simp only [countAddr, List.mem_cons]
      by_cases hx : x = t
      · subst hx; simp; omega
      · simp [hx, Ne.symm hx, ih]

private theorem countAddr_eq_zero_iff_not_mem (xs : List Addr) (t : Addr) :
    countAddr xs t = 0 ↔ t ∉ xs := by
  constructor
  · intro h0 hm
    have hPos := (countAddr_pos_iff_mem xs t).mpr hm
    omega
  · intro hnm
    cases hc : countAddr xs t with
    | zero => rfl
    | succ k =>
        have hm := (countAddr_pos_iff_mem xs t).mp (by omega)
        exact absurd hm hnm

private theorem cellIncoming_le_heapIncoming (h : Heap) (a target bound : Nat)
    (ha : a < bound) :
    cellIncoming h a target ≤ heapIncoming h target bound := by
  induction bound with
  | zero => omega
  | succ n ih =>
      simp only [heapIncoming]
      by_cases hEq : a = n
      · subst hEq; omega
      · have hlt : a < n := by omega
        have hSub := ih hlt
        omega

private theorem heapIncoming_eq_zero_iff (h : Heap) (target bound : Nat) :
    heapIncoming h target bound = 0 ↔ ∀ a, a < bound → cellIncoming h a target = 0 := by
  induction bound with
  | zero =>
      simp [heapIncoming]
  | succ n ih =>
      simp only [heapIncoming]
      constructor
      · intro h0 a ha
        have hLeft : heapIncoming h target n = 0 := by omega
        have hRight : cellIncoming h n target = 0 := by omega
        by_cases hEq : a = n
        · subst hEq; exact hRight
        · exact ih.mp hLeft a (by omega)
      · intro hall
        have hLeft : heapIncoming h target n = 0 :=
          ih.mpr (fun a ha => hall a (by omega))
        have hRight : cellIncoming h n target = 0 := hall n (by omega)
        omega

private theorem heapIncoming_heapSet_same_fields (h : Heap) (a : Addr)
    (rc rc' : Nat) (v : Val) (target bound : Nat) (ha : h a = some (rc, v)) :
    heapIncoming (heapSet h a (rc', v)) target bound = heapIncoming h target bound := by
  induction bound with
  | zero => rfl
  | succ n ih =>
      simp only [heapIncoming, ih]
      congr 1
      unfold cellIncoming heapSet
      by_cases hEq : n = a
      · subst hEq; simp [ha]
      · simp [hEq]

private theorem heapIncoming_heapRemove (h : Heap) (a : Nat)
    (rc : Nat) (v : Val) (target bound : Nat)
    (hlt : a < bound) (ha : h a = some (rc, v)) :
    heapIncoming (heapRemove h a) target bound + countFieldPtr v.fields target =
      heapIncoming h target bound := by
  induction bound with
  | zero => omega
  | succ n ih =>
      simp only [heapIncoming]
      by_cases hEq : a = n
      · subst hEq
        have hRest : heapIncoming (heapRemove h a) target a = heapIncoming h target a := by
          have hAux : ∀ k : Nat, k ≤ a → heapIncoming (heapRemove h a) target k = heapIncoming h target k := by
            intro k hk
            induction k with
            | zero => rfl
            | succ m ihm =>
                simp only [heapIncoming, ihm (by omega)]
                congr 1
                have hne : m ≠ a := by omega
                simp [cellIncoming, heapRemove, hne]
          exact hAux a (Nat.le_refl a)
        rw [hRest]
        simp [cellIncoming, heapRemove, ha]
      · have hlt' : a < n := by omega
        have hSub := ih hlt'
        have hNe : n ≠ a := Ne.symm hEq
        have hCell : cellIncoming (heapRemove h a) n target = cellIncoming h n target := by
          simp [cellIncoming, heapRemove, hNe]
        rw [hCell]
        omega

private theorem heapIncoming_heapSet_from_none (h : Heap) (a : Nat)
    (rc : Nat) (v : Val) (target bound : Nat)
    (hlt : a < bound) (ha : h a = none) :
    heapIncoming (heapSet h a (rc, v)) target bound =
      heapIncoming h target bound + countFieldPtr v.fields target := by
  induction bound with
  | zero => omega
  | succ n ih =>
      simp only [heapIncoming]
      by_cases hEq : a = n
      · subst hEq
        have hRest : heapIncoming (heapSet h a (rc, v)) target a = heapIncoming h target a := by
          have hAux : ∀ k : Nat, k ≤ a → heapIncoming (heapSet h a (rc, v)) target k = heapIncoming h target k := by
            intro k hk
            induction k with
            | zero => rfl
            | succ m ihm =>
                simp only [heapIncoming, ihm (by omega)]
                congr 1
                have hne : m ≠ a := by omega
                simp [cellIncoming, heapSet, hne]
          exact hAux a (Nat.le_refl a)
        rw [hRest]
        simp [cellIncoming, heapSet, ha]
      · have hlt' : a < n := by omega
        have hSub := ih hlt'
        have hNe : n ≠ a := Ne.symm hEq
        have hCell : cellIncoming (heapSet h a (rc, v)) n target = cellIncoming h n target := by
          simp [cellIncoming, heapSet, hNe]
        rw [hCell, hSub]
        omega

private theorem heapIncoming_heapSet_above (h : Heap) (a : Nat) (cell : Nat × Val)
    (target bound : Nat) (hge : bound ≤ a) :
    heapIncoming (heapSet h a cell) target bound = heapIncoming h target bound := by
  induction bound with
  | zero => rfl
  | succ n ih =>
      simp only [heapIncoming, ih (by omega)]
      congr 1
      have hne : n ≠ a := by omega
      simp [cellIncoming, heapSet, hne]

private theorem liveCount_heapSet_from_none (h : Heap) (a : Nat) (cell : Nat × Val)
    (bound : Nat) (hlt : a < bound) (ha : h a = none) :
    liveCount (heapSet h a cell) bound = liveCount h bound + 1 := by
  induction bound with
  | zero => omega
  | succ n ih =>
      simp only [liveCount]
      by_cases hEq : a = n
      · subst hEq
        have hRest : liveCount (heapSet h a cell) a = liveCount h a := by
          have hAux : ∀ k : Nat, k ≤ a → liveCount (heapSet h a cell) k = liveCount h k := by
            intro k hk
            induction k with
            | zero => rfl
            | succ m ihm =>
                simp only [liveCount, ihm (by omega)]
                have hne : m ≠ a := by omega
                simp [heapSet, hne]
          exact hAux a (Nat.le_refl a)
        rw [hRest]
        simp [heapSet, ha]
      · have hSub := ih (by omega)
        have hNe : n ≠ a := Ne.symm hEq
        simp only [heapSet, hNe, ↓reduceIte]
        omega

private theorem liveCount_heapSet_from_some (h : Heap) (a : Nat) (old cell : Nat × Val)
    (bound : Nat) (ha : h a = some old) :
    liveCount (heapSet h a cell) bound = liveCount h bound := by
  induction bound with
  | zero => rfl
  | succ n ih =>
      simp only [liveCount, ih]
      by_cases hEq : n = a
      · subst hEq; simp [heapSet, ha]
      · simp [heapSet, hEq]

private theorem liveCount_heapRemove_from_some (h : Heap) (a : Nat) (old : Nat × Val)
    (bound : Nat) (hlt : a < bound) (ha : h a = some old) :
    liveCount (heapRemove h a) bound + 1 = liveCount h bound := by
  induction bound with
  | zero => omega
  | succ n ih =>
      simp only [liveCount]
      by_cases hEq : a = n
      · subst hEq
        have hRest : liveCount (heapRemove h a) a = liveCount h a := by
          have hAux : ∀ k : Nat, k ≤ a → liveCount (heapRemove h a) k = liveCount h k := by
            intro k hk
            induction k with
            | zero => rfl
            | succ m ihm =>
                simp only [liveCount, ihm (by omega)]
                have hne : m ≠ a := by omega
                simp [heapRemove, hne]
          exact hAux a (Nat.le_refl a)
        rw [hRest]
        simp [heapRemove, ha]
      · have hSub := ih (by omega)
        have hNe : n ≠ a := Ne.symm hEq
        simp only [heapRemove, hNe, ↓reduceIte]
        omega

private theorem liveCount_mono (h1 h2 : Heap) (bound : Nat)
    (hSub : ∀ a, a < bound → (h1 a).isSome = true → (h2 a).isSome = true) :
    liveCount h1 bound ≤ liveCount h2 bound := by
  induction bound with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      simp only [liveCount]
      have hPrev := ih (fun a ha => hSub a (by omega))
      have hN := hSub n (by omega)
      cases h1n : h1 n with
      | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          omega
      | some _ =>
          have h2s : (h2 n).isSome = true := hN (by simp [h1n])
          simp only [Option.isSome_some, ↓reduceIte, h2s]
          omega

private theorem liveCount_congr (h1 h2 : Heap) (bound : Nat)
    (hEq : ∀ a, a < bound → (h1 a).isSome = (h2 a).isSome) :
    liveCount h1 bound = liveCount h2 bound := by
  induction bound with
  | zero => rfl
  | succ n ih =>
      simp only [liveCount, ih (fun a ha => hEq a (by omega)), hEq n (by omega)]

private theorem liveCount_heapSet_above (h : Heap) (a : Addr) (cell : Nat × Val)
    (bound : Nat) (hge : bound ≤ a) :
    liveCount (heapSet h a cell) bound = liveCount h bound := by
  apply liveCount_congr
  intro x hx
  have hne : x ≠ a := by omega
  simp [heapSet, hne]

private theorem liveCount_heapSet_at_bound (h : Heap) (cell : Nat × Val) (bound : Nat) :
    liveCount (heapSet h bound cell) (bound + 1) = liveCount h bound + 1 := by
  simp only [liveCount, liveCount_heapSet_above h bound cell bound (Nat.le_refl bound)]
  simp [heapSet]

private def maxRankUpTo (rank : Addr → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxRankUpTo rank n) (rank n)

private theorem le_maxRankUpTo (rank : Addr → Nat) :
    ∀ (n x : Nat), x < n → rank x ≤ maxRankUpTo rank n
  | 0, _, h => by omega
  | n + 1, x, h => by
      simp only [maxRankUpTo]
      by_cases hEq : x = n
      · subst hEq; exact Nat.le_max_right _ _
      · exact Nat.le_trans (le_maxRankUpTo rank n x (by omega)) (Nat.le_max_left _ _)

private theorem hasRank_heapRemove (h : Heap) (rank : Addr → Nat) (a : Addr)
    (hRank : hasRank h rank) :
    hasRank (heapRemove h a) rank := by
  intro x rc v c hx hc
  by_cases hEq : x = a
  · simp [heapRemove, hEq] at hx
  · simp [heapRemove, hEq] at hx
    exact hRank x rc v c hx hc

private theorem hasRank_heapSet_unreferenced (h : Heap) (rank : Addr → Nat)
    (bound dst : Nat) (rcNew : Nat) (newVal : Val)
    (hBound : boundedHeap h bound)
    (hRank : hasRank h rank)
    (hNoInc : heapIncoming h dst bound = 0)
    (hChildren : ∀ c, FieldVal.ptr c ∈ newVal.fields → c < bound ∧ c ≠ dst) :
    hasRank (heapSet h dst (rcNew, newVal))
      (fun x => if x = dst then maxRankUpTo rank bound + 1 else rank x) := by
  intro x rc v c hx hc
  by_cases hX : x = dst
  · subst hX
    simp only [heapSet, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hx
    rcases hx with ⟨_, rfl⟩
    have ⟨hLt, hNe⟩ := hChildren c hc
    have hLe := le_maxRankUpTo rank bound c hLt
    simp only [hNe, ↓reduceIte]
    omega
  · simp only [heapSet, hX, ↓reduceIte] at hx
    have hXLt : x < bound := by
      cases Nat.lt_or_ge x bound with
      | inl hlt => exact hlt
      | inr hge =>
          have hNone := hBound x hge
          rw [hNone] at hx
          cases hx
    have hCell0 : cellIncoming h x dst = 0 :=
      (heapIncoming_eq_zero_iff h dst bound).mp hNoInc x hXLt
    have hCNe : c ≠ dst := by
      intro hCDst
      subst hCDst
      simp only [cellIncoming, hx, countFieldPtr] at hCell0
      have hNotMem := (countAddr_eq_zero_iff_not_mem (ptrFields v.fields) c).mp hCell0
      exact hNotMem ((mem_ptrFields_iff v.fields c).mpr hc)
    simp only [hX, hCNe, ↓reduceIte]
    exact hRank x rc v c hx hc

/-! ### Pillar 1 Main Theorems -/

/-- **Theorem 1 (`rc_exact_no_dangling`)**:
    In any `rc_exact` heap, there are ZERO dangling references:
    1. Every root `r ∈ roots` points to a live cell with `rc ≥ 1` and `r < bound`.
    2. Every pointer field `.ptr c` inside any live heap object points to a live cell
       with `rc ≥ 1` and `c < bound` (`noDanglingHeap h`). -/
theorem rc_exact_no_dangling (h : Heap) (roots : List Addr) (bound : Nat)
    (hExact : rc_exact h roots bound) :
    (∀ r ∈ roots, ∃ rc v, h r = some (rc, v) ∧ rc ≥ 1 ∧ r < bound) ∧
    noDanglingHeap h := by
  rcases hExact with ⟨hBound, hMatch⟩
  constructor
  · intro r hr
    have hPos : 0 < countAddr roots r := (countAddr_pos_iff_mem roots r).mpr hr
    have hR := hMatch r
    cases hLookup : h r with
    | none =>
        rw [hLookup] at hR
        simp [countAddr] at hR
        omega
    | some cell =>
        rcases cell with ⟨rc, v⟩
        rw [hLookup] at hR
        have hLt : r < bound := by
          cases Nat.lt_or_ge r bound with
          | inl hlt => exact hlt
          | inr hge =>
              have hNone := hBound r hge
              rw [hNone] at hLookup
              cases hLookup
        exact ⟨rc, v, rfl, hR.2, hLt⟩
  · intro a rc v c ha hc
    have hALt : a < bound := by
      cases Nat.lt_or_ge a bound with
      | inl hlt => exact hlt
      | inr hge =>
          have hNone := hBound a hge
          rw [hNone] at ha
          cases ha
    have hCellPos : 0 < cellIncoming h a c := by
      simp only [cellIncoming, ha, countFieldPtr]
      exact (countAddr_pos_iff_mem (ptrFields v.fields) c).mpr ((mem_ptrFields_iff v.fields c).mpr hc)
    have hIncPos : 0 < heapIncoming h c bound :=
      Nat.lt_of_lt_of_le hCellPos (cellIncoming_le_heapIncoming h a c bound hALt)
    have hC := hMatch c
    cases hLookup : h c with
    | none =>
        rw [hLookup] at hC
        simp [countAddr] at hC
        omega
    | some cell =>
        rcases cell with ⟨rc_c, v_c⟩
        rw [hLookup] at hC
        exact ⟨rc_c, v_c, rfl, hC.2⟩

/--
info: 'ZedVerify.PerceusFipReuseSound.rc_exact_no_dangling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.rc_exact_no_dangling

/-- **Theorem 2 (`rc_one_unique_single_ref`)**:
    Zero-aliasing uniqueness: in any `rc_exact` heap, if a live object `a` has `rc == 1`,
    then there is strictly ONE single live reference to `a` across the entire program
    (either exactly one root reference and zero heap references, or zero root references
    and exactly one heap reference). -/
theorem rc_one_unique_single_ref (h : Heap) (roots : List Addr) (bound : Nat)
    (a : Addr) (v : Val)
    (hExact : rc_exact h roots bound)
    (ha : h a = some (1, v)) :
    (countAddr roots a = 1 ∧ heapIncoming h a bound = 0) ∨
    (countAddr roots a = 0 ∧ heapIncoming h a bound = 1) := by
  have hA := hExact.2 a
  rw [ha] at hA
  simp only [countAddr, Nat.add_zero] at hA
  omega

/--
info: 'ZedVerify.PerceusFipReuseSound.rc_one_unique_single_ref' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.rc_one_unique_single_ref

/-- **Theorem 3 (`rc_one_unique_root_no_heap_alias`)**:
    When a uniquely owned (`rc == 1`) object `a` is held in `roots`, `a` appears
    strictly once in `roots` (`countAddr roots a = 1`), `a < bound`, and NO live
    heap object anywhere in the heap points to `a`. -/
theorem rc_one_unique_root_no_heap_alias (h : Heap) (roots : List Addr) (bound : Nat)
    (a : Addr) (v : Val)
    (hExact : rc_exact h roots bound)
    (ha : h a = some (1, v))
    (hRoot : a ∈ roots) :
    countAddr roots a = 1 ∧
    heapIncoming h a bound = 0 ∧
    a < bound ∧
    (∀ b rc_b v_b, h b = some (rc_b, v_b) → FieldVal.ptr a ∉ v_b.fields) := by
  have hPos : 0 < countAddr roots a := (countAddr_pos_iff_mem roots a).mpr hRoot
  have hUnique := rc_one_unique_single_ref h roots bound a v hExact ha
  have hSplit : countAddr roots a = 1 ∧ heapIncoming h a bound = 0 := by
    rcases hUnique with h1 | h2
    · exact h1
    · omega
  have hALt : a < bound := by
    cases Nat.lt_or_ge a bound with
    | inl hlt => exact hlt
    | inr hge =>
        have hNone := hExact.1 a hge
        rw [hNone] at ha
        cases ha
  refine ⟨hSplit.1, hSplit.2, hALt, ?_⟩
  intro b rc_b v_b hb hMem
  have hBLt : b < bound := by
    cases Nat.lt_or_ge b bound with
    | inl hlt => exact hlt
    | inr hge =>
        have hNone := hExact.1 b hge
        rw [hNone] at hb
        cases hb
  have hCell0 : cellIncoming h b a = 0 :=
    (heapIncoming_eq_zero_iff h a bound).mp hSplit.2 b hBLt
  simp only [cellIncoming, hb, countFieldPtr] at hCell0
  have hNotMem := (countAddr_eq_zero_iff_not_mem (ptrFields v_b.fields) a).mp hCell0
  exact hNotMem ((mem_ptrFields_iff v_b.fields a).mpr hMem)

/--
info: 'ZedVerify.PerceusFipReuseSound.rc_one_unique_root_no_heap_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.rc_one_unique_root_no_heap_alias

private theorem hasRank_path_lt {h : Heap} {rank : Addr → Nat}
    (hRank : hasRank h rank) {a b : Addr} (hp : HeapPathPlus h a b) :
    rank b < rank a := by
  induction hp with
  | edge ha hc => exact hRank _ _ _ _ ha hc
  | step ha hc _ ih => exact Nat.lt_trans ih (hRank _ _ _ _ ha hc)

/-- **Theorem 4 (`acyclic_heap_no_cycle`)**:
    In any acyclic heap (`acyclicHeap h`), no address can reach itself via a
    non-empty pointer path (in particular, no self-loops and no reference cycles). -/
theorem acyclic_heap_no_cycle (h : Heap) (hAcyc : acyclicHeap h) (a : Addr) :
    ¬ HeapPathPlus h a a := by
  rcases hAcyc with ⟨rank, hRank⟩
  intro hCycle
  have hLt := hasRank_path_lt hRank hCycle
  omega

/--
info: 'ZedVerify.PerceusFipReuseSound.acyclic_heap_no_cycle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.acyclic_heap_no_cycle

/-! ### Recursive Perceus Drop (`dropAddr`) & RC Increment (`incFields`) -/

/-- Apply a single-address drop operation across all pointer fields of a list. -/
def dropList (dropOne : Heap → Addr → Heap) (h : Heap) : List FieldVal → Heap
  | [] => h
  | .scalar _ :: fs => dropList dropOne h fs
  | .ptr c :: fs => dropList dropOne (dropOne h c) fs

/-- Recursive Perceus `drop(a)` bounded by structural recursion fuel `fuel`
    (guaranteed complete whenever `rank a < fuel` in an acyclic heap). -/
def dropAddr (fuel : Nat) (h : Heap) (a : Addr) : Heap :=
  match fuel with
  | 0 => h
  | fuel' + 1 =>
      match h a with
      | none => h
      | some (rc, v) =>
          if rc ≤ 1 then
            dropList (dropAddr fuel') (heapRemove h a) v.fields
          else
            heapSet h a (rc - 1, v)

/-- Increment the reference count of a live heap cell `a` by 1. -/
def incAddr (h : Heap) (a : Addr) : Heap :=
  match h a with
  | none => h
  | some (rc, v) => heapSet h a (rc + 1, v)

/-- Increment reference counts of every pointer field in `fields`. -/
def incFields (h : Heap) : List FieldVal → Heap
  | [] => h
  | .scalar _ :: fs => incFields h fs
  | .ptr c :: fs => incFields (incAddr h c) fs

private theorem incAddr_at (h : Heap) (c x : Addr) :
    incAddr h c x =
      match h x with
      | none => none
      | some (rc, v) => some (rc + (if c = x then 1 else 0), v) := by
  unfold incAddr
  cases hc : h c with
  | none =>
      by_cases hEq : c = x
      · subst hEq; simp [hc]
      · simp only [hEq, ↓reduceIte, Nat.add_zero]
        cases h x <;> rfl
  | some cell =>
      rcases cell with ⟨rc_c, v_c⟩
      unfold heapSet
      by_cases hEq : c = x
      · subst hEq; simp [hc]
      · have hNe : x ≠ c := Ne.symm hEq
        simp only [hNe, hEq, ↓reduceIte, Nat.add_zero]
        cases h x <;> rfl

private theorem incFields_at (h : Heap) (fs : List FieldVal) (x : Addr) :
    incFields h fs x =
      match h x with
      | none => none
      | some (rc, v) => some (rc + countFieldPtr fs x, v) := by
  induction fs generalizing h with
  | nil =>
      simp only [incFields, countFieldPtr, ptrFields, countAddr, Nat.add_zero]
      cases h x <;> rfl
  | cons f rest ih =>
      cases f with
      | scalar w =>
          simp only [incFields, countFieldPtr, ptrFields]
          exact ih h
      | ptr c =>
          simp only [incFields, countFieldPtr, ptrFields, countAddr]
          rw [ih (incAddr h c), incAddr_at]
          cases h x with
          | none => rfl
          | some cell =>
              rcases cell with ⟨rc, v⟩
              simp only [countFieldPtr, Option.some.injEq, Prod.mk.injEq, and_true]
              omega

private theorem incFields_bounded (h : Heap) (fs : List FieldVal) (bound : Nat)
    (hBound : boundedHeap h bound) :
    boundedHeap (incFields h fs) bound := by
  intro a ha
  rw [incFields_at, hBound a ha]

private theorem incFields_hasRank (h : Heap) (fs : List FieldVal) (rank : Addr → Nat)
    (hRank : hasRank h rank) :
    hasRank (incFields h fs) rank := by
  intro a rc v c ha hc
  rw [incFields_at] at ha
  cases hOld : h a with
  | none => rw [hOld] at ha; cases ha
  | some cell =>
      rcases cell with ⟨rc0, v0⟩
      rw [hOld] at ha
      simp only [Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨_, rfl⟩
      exact hRank a rc0 v0 c hOld hc

private theorem incFields_heapIncoming (h : Heap) (fs : List FieldVal) (target bound : Nat) :
    heapIncoming (incFields h fs) target bound = heapIncoming h target bound := by
  induction bound with
  | zero => rfl
  | succ n ih =>
      simp only [heapIncoming, ih]
      congr 1
      unfold cellIncoming
      rw [incFields_at]
      cases h n <;> rfl

private theorem incFields_liveCount (h : Heap) (fs : List FieldVal) (bound : Nat) :
    liveCount (incFields h fs) bound = liveCount h bound := by
  apply liveCount_congr
  intro a _
  rw [incFields_at]
  cases h a <;> rfl

private theorem heapRemove_incFields (h : Heap) (fs : List FieldVal) (a : Addr)
    (hNotMem : a ∉ ptrFields fs) :
    heapRemove (incFields h fs) a = incFields (heapRemove h a) fs := by
  funext x
  by_cases hEq : x = a
  · subst hEq
    simp only [heapRemove, ↓reduceIte]
    rw [incFields_at]
    simp [heapRemove]
  · simp only [heapRemove, hEq, ↓reduceIte]
    rw [incFields_at, incFields_at]
    simp [heapRemove, hEq]

private theorem rcExactWith_step_remove (h : Heap) (rank : Addr → Nat)
    (roots rest : List Addr) (bound : Nat) (a : Addr) (v : Val)
    (hRank : hasRank h rank)
    (hExact : rcExactWith h roots (a :: rest) bound)
    (ha : h a = some (1, v)) :
    rcExactWith (heapRemove h a) roots (ptrFields v.fields ++ rest) bound := by
  rcases hExact with ⟨hBound, hMatch⟩
  have hALt : a < bound := by
    cases Nat.lt_or_ge a bound with
    | inl hlt => exact hlt
    | inr hge =>
        have hNone := hBound a hge
        rw [hNone] at ha
        cases ha
  have hA := hMatch a
  rw [ha] at hA
  simp only [countAddr, ↓reduceIte] at hA
  have hNoSelf : a ∉ ptrFields v.fields := by
    intro hSelf
    have hMem := (mem_ptrFields_iff v.fields a).mp hSelf
    have hLt := hRank a 1 v a ha hMem
    omega
  have hSelfCnt : countFieldPtr v.fields a = 0 :=
    (countAddr_eq_zero_iff_not_mem (ptrFields v.fields) a).mpr hNoSelf
  constructor
  · intro x hx
    unfold heapRemove
    by_cases hEq : x = a
    · simp [hEq]
    · simp [hEq, hBound x hx]
  · intro x
    have hIncRem := heapIncoming_heapRemove h a 1 v x bound hALt ha
    by_cases hEq : x = a
    · subst hEq
      simp only [heapRemove, ↓reduceIte]
      rw [countAddr_append]
      unfold countFieldPtr at hSelfCnt
      omega
    · simp only [heapRemove, hEq, ↓reduceIte]
      have hX := hMatch x
      have hNe : a ≠ x := Ne.symm hEq
      simp only [countAddr, hNe, ↓reduceIte, Nat.zero_add] at hX
      rw [countAddr_append]
      unfold countFieldPtr at hIncRem
      cases hLookup : h x with
      | none =>
          rw [hLookup] at hX
          omega
      | some cell =>
          rcases cell with ⟨rc_x, v_x⟩
          rw [hLookup] at hX
          exact ⟨by omega, hX.2⟩

private theorem dropAddr_preserves_rcExactWith :
    ∀ (fuel : Nat) (h : Heap) (rank : Addr → Nat)
      (roots rest : List Addr) (bound : Nat) (a : Addr),
      hasRank h rank →
      rank a < fuel →
      rcExactWith h roots (a :: rest) bound →
      rcExactWith (dropAddr fuel h a) roots rest bound ∧
      hasRank (dropAddr fuel h a) rank ∧
      (∀ x, h x = none → dropAddr fuel h a x = none) ∧
      (∀ x rc v, dropAddr fuel h a x = some (rc, v) → ∃ rc0, h x = some (rc0, v) ∧ rc ≤ rc0)
  | 0, _, _, _, _, _, _, _, hFuel, _ => by omega
  | fuel' + 1, h, rank, roots, rest, bound, a, hRank, hFuel, hExact => by
      have hA := hExact.2 a
      cases ha : h a with
      | none =>
          rw [ha] at hA
          simp only [countAddr, ↓reduceIte] at hA
          omega
      | some cell =>
          rcases cell with ⟨rc, v⟩
          rw [ha] at hA
          by_cases hRc1 : rc ≤ 1
          · have hRcEq : rc = 1 := by omega
            subst hRcEq
            have hRemExact : rcExactWith (heapRemove h a) roots (ptrFields v.fields ++ rest) bound :=
              rcExactWith_step_remove h rank roots rest bound a v hRank hExact ha
            have hRemRank : hasRank (heapRemove h a) rank :=
              hasRank_heapRemove h rank a hRank
            have hChildFuel : ∀ c, c ∈ ptrFields v.fields → rank c < fuel' := by
              intro c hc
              have hMem := (mem_ptrFields_iff v.fields c).mp hc
              have hLt := hRank a 1 v c ha hMem
              omega
            have hDropList :
                ∀ (fs : List FieldVal) (hCur : Heap),
                  hasRank hCur rank →
                  (∀ c, c ∈ ptrFields fs → rank c < fuel') →
                  rcExactWith hCur roots (ptrFields fs ++ rest) bound →
                  rcExactWith (dropList (dropAddr fuel') hCur fs) roots rest bound ∧
                  hasRank (dropList (dropAddr fuel') hCur fs) rank ∧
                  (∀ x, hCur x = none → dropList (dropAddr fuel') hCur fs x = none) ∧
                  (∀ x rc' v', dropList (dropAddr fuel') hCur fs x = some (rc', v') →
                    ∃ rc0, hCur x = some (rc0, v') ∧ rc' ≤ rc0) := by
              intro fs
              induction fs with
              | nil =>
                  intro hCur hCurRank _ hCurExact
                  exact ⟨hCurExact, hCurRank, fun _ hx => hx, fun _ rc' _ hx => ⟨rc', hx, Nat.le_refl rc'⟩⟩
              | cons f fs' ihFs =>
                  intro hCur hCurRank hCF hCurExact
                  cases f with
                  | scalar w =>
                      simp only [dropList, ptrFields] at hCF hCurExact ⊢
                      exact ihFs hCur hCurRank hCF hCurExact
                  | ptr c =>
                      simp only [dropList, ptrFields, List.cons_append] at hCF hCurExact ⊢
                      have hC : rank c < fuel' := hCF c (by simp)
                      have hStep := dropAddr_preserves_rcExactWith fuel' hCur rank roots
                        (ptrFields fs' ++ rest) bound c hCurRank hC hCurExact
                      rcases hStep with ⟨hEx1, hRk1, hNone1, hSub1⟩
                      have hNext := ihFs (dropAddr fuel' hCur c) hRk1
                        (fun d hd => hCF d (by simp [hd])) hEx1
                      rcases hNext with ⟨hEx2, hRk2, hNone2, hSub2⟩
                      refine ⟨hEx2, hRk2, fun x hx => hNone2 x (hNone1 x hx), ?_⟩
                      intro x rc' v' hx
                      rcases hSub2 x rc' v' hx with ⟨rc1, h1, hLe1⟩
                      rcases hSub1 x rc1 v' h1 with ⟨rc0, h0, hLe0⟩
                      exact ⟨rc0, h0, Nat.le_trans hLe1 hLe0⟩
            rcases hDropList v.fields (heapRemove h a) hRemRank hChildFuel hRemExact with
              ⟨hExFin, hRkFin, hNoneFin, hSubFin⟩
            simp only [dropAddr, ha, hRc1, ↓reduceIte]
            refine ⟨hExFin, hRkFin, ?_, ?_⟩
            · intro x hx
              apply hNoneFin
              by_cases hEq : x = a
              · simp [heapRemove, hEq]
              · simp [heapRemove, hEq, hx]
            · intro x rc' v' hx
              rcases hSubFin x rc' v' hx with ⟨rc0, h0, hLe⟩
              by_cases hEq : x = a
              · simp [heapRemove, hEq] at h0
              · simp [heapRemove, hEq] at h0
                exact ⟨rc0, h0, hLe⟩
          · -- Shared case: `rc ≥ 2`
            simp only [dropAddr, ha, hRc1, ↓reduceIte]
            refine ⟨?_, ?_, ?_, ?_⟩
            · constructor
              · intro x hx
                unfold heapSet
                by_cases hEq : x = a
                · subst hEq
                  have hNone := hExact.1 x hx
                  rw [hNone] at ha
                  cases ha
                · simp [hEq, hExact.1 x hx]
              · intro x
                rw [heapIncoming_heapSet_same_fields h a rc (rc - 1) v x bound ha]
                by_cases hEq : x = a
                · subst hEq
                  simp only [heapSet, ↓reduceIte]
                  simp only [countAddr, ↓reduceIte] at hA
                  omega
                · simp only [heapSet, hEq, ↓reduceIte]
                  have hX := hExact.2 x
                  have hNe : a ≠ x := Ne.symm hEq
                  simp only [countAddr, hNe, ↓reduceIte, Nat.zero_add] at hX
                  exact hX
            · intro x rc' v' c hx hc
              by_cases hEq : x = a
              · subst hEq
                simp only [heapSet, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hx
                rcases hx with ⟨_, rfl⟩
                exact hRank x rc v c ha hc
              · simp only [heapSet, hEq, ↓reduceIte] at hx
                exact hRank x rc' v' c hx hc
            · intro x hx
              by_cases hEq : x = a
              · subst hEq; rw [ha] at hx; cases hx
              · simp [heapSet, hEq, hx]
            · intro x rc' v' hx
              by_cases hEq : x = a
              · subst hEq
                simp only [heapSet, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hx
                rcases hx with ⟨rfl, rfl⟩
                exact ⟨rc, ha, by omega⟩
              · simp only [heapSet, hEq, ↓reduceIte] at hx
                exact ⟨rc', hx, Nat.le_refl rc'⟩

private theorem rcExact_cons_to_pending (h : Heap) (a : Addr) (roots : List Addr) (bound : Nat)
    (hExact : rc_exact h (a :: roots) bound) :
    rcExactWith h roots [a] bound := by
  rcases hExact with ⟨hBound, hMatch⟩
  refine ⟨hBound, fun x => ?_⟩
  have hX := hMatch x
  simp only [countAddr, Nat.add_zero] at hX ⊢
  cases hLookup : h x with
  | none => rw [hLookup] at hX; omega
  | some cell =>
      rcases cell with ⟨rc, v⟩
      rw [hLookup] at hX
      exact ⟨by omega, hX.2⟩

/-- **Theorem 5 (`drop_addr_preserves_rc_exact_and_acyclic`)**:
    Dropping a root `a` via recursive `dropAddr` on an acyclic `rc_exact` heap
    preserves `rc_exact`, preserves `acyclicHeap`, and never increases `liveCount`. -/
theorem drop_addr_preserves_rc_exact_and_acyclic
    (fuel : Nat) (h : Heap) (rank : Addr → Nat) (a : Addr) (roots : List Addr) (bound : Nat)
    (hRank : hasRank h rank)
    (hFuel : rank a < fuel)
    (hExact : rc_exact h (a :: roots) bound) :
    let h' := dropAddr fuel h a
    rc_exact h' roots bound ∧
    acyclicHeap h' ∧
    liveCount h' bound ≤ liveCount h bound := by
  have hPend := rcExact_cons_to_pending h a roots bound hExact
  rcases dropAddr_preserves_rcExactWith fuel h rank roots [] bound a hRank hFuel hPend with
    ⟨hEx', hRk', _, hSub⟩
  refine ⟨hEx', ⟨rank, hRk'⟩, ?_⟩
  apply liveCount_mono
  intro x _ hx
  cases hLook : dropAddr fuel h a x with
  | none => rw [hLook] at hx; cases hx
  | some cell =>
      rcases cell with ⟨rc, v⟩
      rcases hSub x rc v hLook with ⟨rc0, h0, _⟩
      simp [h0]

/--
info: 'ZedVerify.PerceusFipReuseSound.drop_addr_preserves_rc_exact_and_acyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.drop_addr_preserves_rc_exact_and_acyclic


/-! ============================================================================
    Section 2: Reuse-Token Soundness (`drop_reuse` + `alloc_reuse`)
    ============================================================================ -/

/-- Reuse token emitted by `dropReuse`: either a uniquely reclaimed slot `(addr, arity)`
    available for immediate in-place overwrite, or `.none` when the dropped cell was shared. -/
inductive ReuseToken where
  | none
  | slot (addr : Addr) (arity : Nat)
  deriving DecidableEq, Repr

/-- Result of a constructor allocation (`allocReuse`, `allocFresh`, or `dropSpecUpdate`). -/
structure AllocResult where
  heap        : Heap
  bound       : Nat
  addr        : Addr
  freshAllocs : Nat

/-- Perceus `drop_reuse(a)`:
    - If `rc(a) == 1`: recursively drops children, releases `a` from the live heap,
      and emits a reuse token `ReuseToken.slot a v.fields.length`.
    - If `rc(a) > 1`: decrements `rc(a)` and emits `ReuseToken.none`. -/
def dropReuse (fuel : Nat) (h : Heap) (a : Addr) : Heap × ReuseToken :=
  match fuel with
  | 0 => (h, .none)
  | fuel' + 1 =>
      match h a with
      | none => (h, .none)
      | some (rc, v) =>
          if rc ≤ 1 then
            (dropList (dropAddr fuel') (heapRemove h a) v.fields, .slot a v.fields.length)
          else
            (heapSet h a (rc - 1, v), .none)

/-- Perceus `alloc_reuse(tok, tag, fields)`:
    Consumes a same-size reuse token in place with `0` fresh heap allocations;
    otherwise allocates a fresh cell at `bound` (`1` fresh heap allocation). -/
def allocReuse (h : Heap) (bound : Nat) (tok : ReuseToken)
    (tag : Nat) (fields : List FieldVal) : AllocResult :=
  let newVal : Val := { tag := tag, fields := fields }
  match tok with
  | .slot a arity =>
      if fields.length = arity then
        let h1 := incFields h fields
        let h2 := heapSet h1 a (1, newVal)
        { heap := h2, bound := bound, addr := a, freshAllocs := 0 }
      else
        let h1 := incFields h fields
        let h2 := heapSet h1 bound (1, newVal)
        { heap := h2, bound := bound + 1, addr := bound, freshAllocs := 1 }
  | .none =>
      let h1 := incFields h fields
      let h2 := heapSet h1 bound (1, newVal)
      { heap := h2, bound := bound + 1, addr := bound, freshAllocs := 1 }

/-- Standard fresh allocation (`alloc_fresh`) at `bound`. -/
def allocFresh (h : Heap) (bound : Nat) (tag : Nat) (fields : List FieldVal) : AllocResult :=
  allocReuse h bound .none tag fields

/-- Pure mathematical tree value (erasing all heap addresses) for observational equivalence. -/
inductive SemVal where
  | scalar (v : Int)
  | ctor   (tag : Nat) (args : List SemVal)
  deriving Repr

/-- Helper lifting an optional field evaluator across a list of fields. -/
def evalFieldList (f : FieldVal → Option SemVal) : List FieldVal → Option (List SemVal)
  | [] => some []
  | x :: xs =>
      match f x, evalFieldList f xs with
      | some v, some vs => some (v :: vs)
      | _, _ => none

/-- Fuel-indexed semantic evaluation of a `FieldVal` in heap `h` to a `SemVal`. -/
def evalField (h : Heap) : Nat → FieldVal → Option SemVal
  | _, .scalar v => some (.scalar v)
  | 0, .ptr _ => none
  | fuel + 1, .ptr a =>
      match h a with
      | none => none
      | some (_, val) =>
          match evalFieldList (evalField h fuel) val.fields with
          | none => none
          | some args => some (.ctor val.tag args)

private theorem dropReuse_fst_eq_dropAddr (fuel : Nat) (h : Heap) (a : Addr) :
    (dropReuse fuel h a).1 = dropAddr fuel h a := by
  cases fuel with
  | zero => rfl
  | succ fuel' =>
      unfold dropReuse dropAddr
      cases h a with
      | none => rfl
      | some cell =>
          rcases cell with ⟨rc, v⟩
          by_cases hle : rc ≤ 1 <;> simp [hle]

private theorem alloc_at_free_slot_preserves_rc_exact
    (h : Heap) (rank : Addr → Nat) (roots : List Addr) (bound dst : Nat)
    (newTag : Nat) (newFields : List FieldVal)
    (hRank : hasRank h rank)
    (hExact : rc_exact h roots bound)
    (hDstLt : dst < bound)
    (hDstNone : h dst = none)
    (hNewLive : ∀ c, c ∈ ptrFields newFields → c ∈ roots) :
    let h1 := incFields h newFields
    let h2 := heapSet h1 dst (1, { tag := newTag, fields := newFields })
    rc_exact h2 (dst :: roots) bound ∧
    acyclicHeap h2 ∧
    liveCount h2 bound = liveCount h bound + 1 := by
  rcases hExact with ⟨hBound, hMatch⟩
  have hDstZero := hMatch dst
  rw [hDstNone] at hDstZero
  simp only [countAddr, Nat.add_zero] at hDstZero
  have hDstNotRoot : countAddr roots dst = 0 := by omega
  have hDstNoInc : heapIncoming h dst bound = 0 := by omega
  have hDstNotInNew : dst ∉ ptrFields newFields := by
    intro hIn
    have hInR := hNewLive dst hIn
    have hPos := (countAddr_pos_iff_mem roots dst).mpr hInR
    omega
  have hNewLtNe : ∀ c, FieldVal.ptr c ∈ newFields → c < bound ∧ c ≠ dst := by
    intro c hc
    have hMemP := (mem_ptrFields_iff newFields c).mpr hc
    have hInR := hNewLive c hMemP
    have ⟨_, _, _, _, hCLt⟩ := (rc_exact_no_dangling h roots bound ⟨hBound, hMatch⟩).1 c hInR
    have hCNe : c ≠ dst := by
      intro hEq; subst hEq; exact hDstNotInNew hMemP
    exact ⟨hCLt, hCNe⟩
  have h1None : incFields h newFields dst = none := by
    rw [incFields_at, hDstNone]
  have h1NoInc : heapIncoming (incFields h newFields) dst bound = 0 := by
    rw [incFields_heapIncoming]; exact hDstNoInc
  refine ⟨?_, ?_, ?_⟩
  · -- rc_exact
    constructor
    · intro x hx
      unfold heapSet
      have hne : x ≠ dst := by omega
      simp only [hne, ↓reduceIte]
      exact incFields_bounded h newFields bound hBound x hx
    · intro x
      have hIncSet :=
        heapIncoming_heapSet_from_none (incFields h newFields) dst 1
          { tag := newTag, fields := newFields } x bound hDstLt h1None
      rw [hIncSet, incFields_heapIncoming]
      by_cases hX : x = dst
      · subst hX
        simp only [heapSet, ↓reduceIte, countAddr, Nat.add_zero]
        have hCnt0 : countFieldPtr newFields x = 0 :=
          (countAddr_eq_zero_iff_not_mem (ptrFields newFields) x).mpr hDstNotInNew
        omega
      · simp only [heapSet, hX, ↓reduceIte]
        rw [incFields_at]
        have hNe : dst ≠ x := Ne.symm hX
        simp only [countAddr, hNe, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        have hOld := hMatch x
        simp only [countAddr, Nat.add_zero] at hOld
        cases hLook : h x with
        | none =>
            rw [hLook] at hOld
            have hCnt0 : countFieldPtr newFields x = 0 := by
              apply (countAddr_eq_zero_iff_not_mem (ptrFields newFields) x).mpr
              intro hMem
              have hInR := hNewLive x hMem
              have hPos := (countAddr_pos_iff_mem roots x).mpr hInR
              omega
            omega
        | some cell =>
            rcases cell with ⟨rc_x, v_x⟩
            rw [hLook] at hOld
            exact ⟨by omega, by omega⟩
  · -- acyclicHeap
    exact ⟨_, hasRank_heapSet_unreferenced (incFields h newFields) rank bound dst 1
      { tag := newTag, fields := newFields }
      (incFields_bounded h newFields bound hBound)
      (incFields_hasRank h newFields rank hRank)
      h1NoInc hNewLtNe⟩
  · -- liveCount
    rw [liveCount_heapSet_from_none (incFields h newFields) dst
      (1, { tag := newTag, fields := newFields }) bound hDstLt h1None]
    rw [incFields_liveCount]

private theorem alloc_fresh_preserves_rc_exact
    (h : Heap) (rank : Addr → Nat) (roots : List Addr) (bound : Nat)
    (newTag : Nat) (newFields : List FieldVal)
    (hRank : hasRank h rank)
    (hExact : rc_exact h roots bound)
    (hNewLive : ∀ c, c ∈ ptrFields newFields → c ∈ roots) :
    let res := allocFresh h bound newTag newFields
    res.addr = bound ∧
    res.bound = bound + 1 ∧
    res.freshAllocs = 1 ∧
    rc_exact res.heap (bound :: roots) (bound + 1) ∧
    acyclicHeap res.heap ∧
    liveCount res.heap (bound + 1) = liveCount h bound + 1 := by
  have hExact1 : rc_exact h roots (bound + 1) := by
    rcases hExact with ⟨hBound, hMatch⟩
    refine ⟨fun a ha => hBound a (by omega), fun a => ?_⟩
    have hA := hMatch a
    have hCell0 : cellIncoming h bound a = 0 := by
      simp [cellIncoming, hBound bound (Nat.le_refl bound)]
    simp only [heapIncoming, hCell0, Nat.add_zero]
    exact hA
  have hBoundNone : h bound = none := hExact.1 bound (Nat.le_refl bound)
  have hRes := alloc_at_free_slot_preserves_rc_exact h rank roots (bound + 1) bound
    newTag newFields hRank hExact1 (by omega) hBoundNone hNewLive
  have hLiveB : liveCount h (bound + 1) = liveCount h bound := by
    simp [liveCount, hBoundNone]
  refine ⟨rfl, rfl, rfl, hRes.1, hRes.2.1, ?_⟩
  simpa [allocFresh, allocReuse, hLiveB] using hRes.2.2

/-- **Theorem 6 (`reuse_in_place_preserves_exact_rc`)**:
    When `dropReuse` drops a uniquely owned root `a` (`rc(a) == 1`) and emits reuse token
    `tok(a)` consumed by a same-size constructor allocation `allocReuse(tok(a), newTag, newFields)`
    whose pointer fields come from live surviving `roots`:
    1. `dropReuse` emits `ReuseToken.slot a oldVal.fields.length`,
    2. `allocReuse` reuses address `a` in place (`res.addr = a`),
    3. The resulting heap preserves exact RC well-formedness (`rc_exact`),
    4. The resulting heap remains acyclic (`acyclicHeap`),
    5. Zero dangling references (zero UAF) exist in roots or heap fields. -/
theorem reuse_in_place_preserves_exact_rc
    (fuel : Nat) (h : Heap) (rank : Addr → Nat) (a : Addr) (oldVal : Val)
    (roots : List Addr) (bound : Nat) (newTag : Nat) (newFields : List FieldVal)
    (hRank : hasRank h rank)
    (hFuel : rank a < fuel)
    (hExact : rc_exact h (a :: roots) bound)
    (ha : h a = some (1, oldVal))
    (hSameSize : newFields.length = oldVal.fields.length)
    (hNewLive : ∀ c, c ∈ ptrFields newFields → c ∈ roots) :
    let (hMid, tok) := dropReuse fuel h a
    let res := allocReuse hMid bound tok newTag newFields
    tok = .slot a oldVal.fields.length ∧
    res.addr = a ∧
    rc_exact res.heap (res.addr :: roots) res.bound ∧
    acyclicHeap res.heap ∧
    (∀ r ∈ res.addr :: roots, ∃ rc v, res.heap r = some (rc, v) ∧ rc ≥ 1 ∧ r < res.bound) ∧
    noDanglingHeap res.heap := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
      have hALt : a < bound := by
        cases Nat.lt_or_ge a bound with
        | inl hlt => exact hlt
        | inr hge =>
            have hNone := hExact.1 a hge
            rw [hNone] at ha
            cases ha
      have hPend := rcExact_cons_to_pending h a roots bound hExact
      rcases dropAddr_preserves_rcExactWith (fuel' + 1) h rank roots [] bound a hRank hFuel hPend with
        ⟨hMidExact, hMidRank, _, _⟩
      have hMidEq : (dropReuse (fuel' + 1) h a).1 = dropAddr (fuel' + 1) h a :=
        dropReuse_fst_eq_dropAddr (fuel' + 1) h a
      have hTok : (dropReuse (fuel' + 1) h a).2 = .slot a oldVal.fields.length := by
        simp [dropReuse, ha]
      -- Show `a` is freed (`none`) in `hMid`:
      have hMidANone : dropAddr (fuel' + 1) h a a = none := by
        have hRem := rcExactWith_step_remove h rank roots [] bound a oldVal hRank hPend ha
        have hRemRank := hasRank_heapRemove h rank a hRank
        have hChildFuel : ∀ c, c ∈ ptrFields oldVal.fields → rank c < fuel' := by
          intro c hc
          have hMem := (mem_ptrFields_iff oldVal.fields c).mp hc
          have hLt := hRank a 1 oldVal c ha hMem
          omega
        have hPreserveNone :
            ∀ (fs : List FieldVal) (hCur : Heap),
              hasRank hCur rank →
              (∀ c, c ∈ ptrFields fs → rank c < fuel') →
              rcExactWith hCur roots (ptrFields fs) bound →
              hCur a = none →
              dropList (dropAddr fuel') hCur fs a = none := by
          intro fs
          induction fs with
          | nil => intro _ _ _ _ h0; exact h0
          | cons f fs' ihFs =>
              intro hCur hCurRk hCF hCurEx h0
              cases f with
              | scalar _ => exact ihFs hCur hCurRk hCF hCurEx h0
              | ptr c =>
                  simp only [dropList, ptrFields] at hCF hCurEx ⊢
                  have hStep := dropAddr_preserves_rcExactWith fuel' hCur rank roots
                    (ptrFields fs') bound c hCurRk (hCF c (by simp)) hCurEx
                  exact ihFs (dropAddr fuel' hCur c) hStep.2.1
                    (fun d hd => hCF d (by simp [hd])) hStep.1 (hStep.2.2.1 a h0)
        simp only [dropAddr, ha, Nat.le_refl, ↓reduceIte]
        apply hPreserveNone oldVal.fields (heapRemove h a) hRemRank hChildFuel
          (by simpa using hRem)
        simp [heapRemove]
      have hAlloc := alloc_at_free_slot_preserves_rc_exact
        (dropAddr (fuel' + 1) h a) rank roots bound a newTag newFields
        hMidRank hMidExact hALt hMidANone hNewLive
      have hResEq :
          allocReuse (dropReuse (fuel' + 1) h a).1 bound (dropReuse (fuel' + 1) h a).2 newTag newFields =
          { heap := heapSet (incFields (dropAddr (fuel' + 1) h a) newFields) a
                      (1, { tag := newTag, fields := newFields })
            bound := bound
            addr := a
            freshAllocs := 0 } := by
        rw [hMidEq, hTok]
        simp [allocReuse, hSameSize]
      dsimp only
      rw [hResEq, hTok]
      have hNoDang := rc_exact_no_dangling _ (a :: roots) bound hAlloc.1
      exact ⟨rfl, rfl, hAlloc.1, hAlloc.2.1, hNoDang.1, hNoDang.2⟩

/--
info: 'ZedVerify.PerceusFipReuseSound.reuse_in_place_preserves_exact_rc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.reuse_in_place_preserves_exact_rc

/-! ### Commutation Lemma between `dropAddr` and `incFields` (for Exact Semantic & Live-Count Equivalence) -/

private theorem dropAddr_incFields_comm :
    ∀ (fuel : Nat) (h : Heap) (rank : Addr → Nat)
      (roots rest : List Addr) (bound : Nat) (a : Addr) (newFields : List FieldVal),
      hasRank h rank →
      rank a < fuel →
      rcExactWith h roots (a :: rest) bound →
      (∀ c, c ∈ ptrFields newFields → c ∈ roots) →
      dropAddr fuel (incFields h newFields) a = incFields (dropAddr fuel h a) newFields
  | 0, _, _, _, _, _, _, _, _, hFuel, _, _ => by omega
  | fuel' + 1, h, rank, roots, rest, bound, a, newFields, hRank, hFuel, hExact, hNewRoots => by
      have hA := hExact.2 a
      cases ha : h a with
      | none =>
          rw [ha] at hA
          simp only [countAddr, ↓reduceIte] at hA
          omega
      | some cell =>
          rcases cell with ⟨rc, v⟩
          rw [ha] at hA
          have hIncA : incFields h newFields a = some (rc + countFieldPtr newFields a, v) := by
            rw [incFields_at, ha]
          by_cases hRc1 : rc ≤ 1
          · have hRcEq : rc = 1 := by omega
            subst hRcEq
            simp only [countAddr, ↓reduceIte] at hA
            have hANotRoots : a ∉ roots :=
              (countAddr_eq_zero_iff_not_mem roots a).mp (by omega)
            have hANotNew : a ∉ ptrFields newFields := fun hm => hANotRoots (hNewRoots a hm)
            have hCntA0 : countFieldPtr newFields a = 0 :=
              (countAddr_eq_zero_iff_not_mem (ptrFields newFields) a).mpr hANotNew
            simp only [dropAddr, ha, hIncA, hCntA0, Nat.add_zero, Nat.le_refl, ↓reduceIte]
            rw [heapRemove_incFields h newFields a hANotNew]
            have hRemExact := rcExactWith_step_remove h rank roots rest bound a v hRank hExact ha
            have hRemRank := hasRank_heapRemove h rank a hRank
            have hChildFuel : ∀ c, c ∈ ptrFields v.fields → rank c < fuel' := by
              intro c hc
              have hMem := (mem_ptrFields_iff v.fields c).mp hc
              have hLt := hRank a 1 v c ha hMem
              omega
            have hCommList :
                ∀ (fs : List FieldVal) (hCur : Heap),
                  hasRank hCur rank →
                  (∀ c, c ∈ ptrFields fs → rank c < fuel') →
                  rcExactWith hCur roots (ptrFields fs ++ rest) bound →
                  dropList (dropAddr fuel') (incFields hCur newFields) fs =
                    incFields (dropList (dropAddr fuel') hCur fs) newFields := by
              intro fs
              induction fs with
              | nil => intros; rfl
              | cons f fs' ihFs =>
                  intro hCur hCurRk hCF hCurEx
                  cases f with
                  | scalar _ =>
                      simp only [dropList, ptrFields] at hCF hCurEx ⊢
                      exact ihFs hCur hCurRk hCF hCurEx
                  | ptr c =>
                      simp only [dropList, ptrFields, List.cons_append] at hCF hCurEx ⊢
                      rw [dropAddr_incFields_comm fuel' hCur rank roots (ptrFields fs' ++ rest)
                            bound c newFields hCurRk (hCF c (by simp)) hCurEx hNewRoots]
                      have hStep := dropAddr_preserves_rcExactWith fuel' hCur rank roots
                        (ptrFields fs' ++ rest) bound c hCurRk (hCF c (by simp)) hCurEx
                      exact ihFs (dropAddr fuel' hCur c) hStep.2.1
                        (fun d hd => hCF d (by simp [hd])) hStep.1
            exact hCommList v.fields (heapRemove h a) hRemRank hChildFuel hRemExact
          · -- Shared case: `rc ≥ 2`
            have hNotLe : ¬ (rc + countFieldPtr newFields a ≤ 1) := by omega
            simp only [dropAddr, ha, hIncA, hRc1, hNotLe, ↓reduceIte]
            funext x
            by_cases hX : x = a
            · subst hX
              simp only [heapSet, ↓reduceIte]
              rw [incFields_at]
              simp only [heapSet, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
              omega
            · simp only [heapSet, hX, ↓reduceIte]
              rw [incFields_at, incFields_at]
              simp [heapSet, hX]

private theorem dropAddr_heapSet_unreferenced_frame :
    ∀ (fuel : Nat) (h1 h2 : Heap) (rank : Addr → Nat)
      (roots rest : List Addr) (bound : Nat) (skip a : Addr),
      (∀ x, x ≠ skip → h1 x = h2 x) →
      h2 skip = none →
      hasRank h2 rank →
      rank a < fuel →
      rcExactWith h2 roots (a :: rest) bound →
      (∀ x, x ≠ skip → dropAddr fuel h1 a x = dropAddr fuel h2 a x) ∧
      dropAddr fuel h1 a skip = h1 skip
  | 0, h1, h2, _, _, _, _, skip, _, hAgree, _, _, _, _ =>
      ⟨hAgree, rfl⟩
  | fuel' + 1, h1, h2, rank, roots, rest, bound, skip, a, hAgree, hSkipNone, hRank, hFuel, hExact => by
      have hA := hExact.2 a
      cases ha2 : h2 a with
      | none =>
          rw [ha2] at hA
          simp only [countAddr, ↓reduceIte] at hA
          omega
      | some cell =>
          rcases cell with ⟨rc, v⟩
          rw [ha2] at hA
          have hANeSkip : a ≠ skip := by
            intro hEq; subst hEq; rw [hSkipNone] at ha2; cases ha2
          have ha1 : h1 a = some (rc, v) := by rw [hAgree a hANeSkip, ha2]
          by_cases hRc1 : rc ≤ 1
          · have hRcEq : rc = 1 := by omega
            subst hRcEq
            simp only [dropAddr, ha1, ha2, Nat.le_refl, ↓reduceIte]
            have hRemExact := rcExactWith_step_remove h2 rank roots rest bound a v hRank hExact ha2
            have hRemRank := hasRank_heapRemove h2 rank a hRank
            have hRemAgree : ∀ x, x ≠ skip → heapRemove h1 a x = heapRemove h2 a x := by
              intro x hx
              by_cases hEq : x = a
              · simp [heapRemove, hEq]
              · simp [heapRemove, hEq, hAgree x hx]
            have hRemSkipNone : heapRemove h2 a skip = none := by
              simp [heapRemove, Ne.symm hANeSkip, hSkipNone]
            have hRemSkip1 : heapRemove h1 a skip = h1 skip := by
              simp [heapRemove, Ne.symm hANeSkip]
            have hChildFuel : ∀ c, c ∈ ptrFields v.fields → rank c < fuel' := by
              intro c hc
              have hMem := (mem_ptrFields_iff v.fields c).mp hc
              have hLt := hRank a 1 v c ha2 hMem
              omega
            have hFrameList :
                ∀ (fs : List FieldVal) (k1 k2 : Heap),
                  (∀ x, x ≠ skip → k1 x = k2 x) →
                  k2 skip = none →
                  hasRank k2 rank →
                  (∀ c, c ∈ ptrFields fs → rank c < fuel') →
                  rcExactWith k2 roots (ptrFields fs ++ rest) bound →
                  (∀ x, x ≠ skip →
                    dropList (dropAddr fuel') k1 fs x = dropList (dropAddr fuel') k2 fs x) ∧
                  dropList (dropAddr fuel') k1 fs skip = k1 skip := by
              intro fs
              induction fs with
              | nil =>
                  intro k1 k2 hAg _ _ _ _
                  exact ⟨hAg, rfl⟩
              | cons f fs' ihFs =>
                  intro k1 k2 hAg hSN hRk hCF hEx
                  cases f with
                  | scalar _ =>
                      simp only [dropList, ptrFields] at hCF hEx ⊢
                      exact ihFs k1 k2 hAg hSN hRk hCF hEx
                  | ptr c =>
                      simp only [dropList, ptrFields, List.cons_append] at hCF hEx ⊢
                      have hStepFrame := dropAddr_heapSet_unreferenced_frame fuel' k1 k2 rank roots
                        (ptrFields fs' ++ rest) bound skip c hAg hSN hRk (hCF c (by simp)) hEx
                      have hStepEx := dropAddr_preserves_rcExactWith fuel' k2 rank roots
                        (ptrFields fs' ++ rest) bound c hRk (hCF c (by simp)) hEx
                      have hNext := ihFs (dropAddr fuel' k1 c) (dropAddr fuel' k2 c)
                        hStepFrame.1 (hStepEx.2.2.1 skip hSN) hStepEx.2.1
                        (fun d hd => hCF d (by simp [hd])) hStepEx.1
                      exact ⟨hNext.1, by rw [hNext.2, hStepFrame.2]⟩
            have hRes := hFrameList v.fields (heapRemove h1 a) (heapRemove h2 a)
              hRemAgree hRemSkipNone hRemRank hChildFuel hRemExact
            exact ⟨hRes.1, by rw [hRes.2, hRemSkip1]⟩
          · simp only [dropAddr, ha1, ha2, hRc1, ↓reduceIte]
            refine ⟨?_, ?_⟩
            · intro x hx
              by_cases hEq : x = a
              · simp [heapSet, hEq]
              · simp [heapSet, hEq, hAgree x hx]
            · simp [heapSet, Ne.symm hANeSkip]

/-- Key structural identity connecting copy-alloc+drop with reuse:
    `allocFresh` followed by `dropAddr a` yields `heapSet hBase bound (1, newVal)`
    while `dropReuse a` followed by `allocReuse` yields `heapSet hBase a (1, newVal)`
    for the exact same base heap `hBase = incFields (dropAddr fuel h a) newFields`. -/
private theorem copy_alloc_drop_eq_heapSet_base
    (fuel : Nat) (h : Heap) (rank : Addr → Nat) (a : Addr) (oldVal : Val)
    (roots : List Addr) (bound : Nat) (newTag : Nat) (newFields : List FieldVal)
    (hRank : hasRank h rank)
    (hFuel : rank a < fuel)
    (hExact : rc_exact h (a :: roots) bound)
    (_ha : h a = some (1, oldVal))
    (hNewLive : ∀ c, c ∈ ptrFields newFields → c ∈ roots) :
    let resAlloc := allocFresh h bound newTag newFields
    let hCopy := dropAddr fuel resAlloc.heap a
    let hBase := incFields (dropAddr fuel h a) newFields
    hCopy = heapSet hBase bound (1, { tag := newTag, fields := newFields }) := by
  have hPend := rcExact_cons_to_pending h a roots bound hExact
  have hIncBound : incFields h newFields bound = none := by
    rw [incFields_at, hExact.1 bound (Nat.le_refl bound)]
  -- Show `dropAddr` ignores the fresh slot at `bound` via `dropAddr_heapSet_unreferenced_frame`
  -- with virtual root list `ptrFields newFields ++ roots`:
  have hExactInc :
      ∀ x, x ≠ bound →
        heapSet (incFields h newFields) bound (1, { tag := newTag, fields := newFields }) x =
          incFields h newFields x := by
    intro x hx; simp [heapSet, hx]
  have hIncExactWith :
      rcExactWith (incFields h newFields) (ptrFields newFields ++ roots) [a] bound := by
    rcases hExact with ⟨hBound, hMatch⟩
    refine ⟨incFields_bounded h newFields bound hBound, fun x => ?_⟩
    rw [incFields_at, incFields_heapIncoming, countAddr_append]
    have hX := hMatch x
    simp only [countAddr, Nat.add_zero] at hX ⊢
    cases hLook : h x with
    | none =>
        rw [hLook] at hX
        have hCnt0 : countFieldPtr newFields x = 0 := by
          apply (countAddr_eq_zero_iff_not_mem (ptrFields newFields) x).mpr
          intro hMem
          have hInR := hNewLive x hMem
          have hPos := (countAddr_pos_iff_mem roots x).mpr hInR
          omega
        unfold countFieldPtr at hCnt0
        omega
    | some cell =>
        rcases cell with ⟨rc_x, v_x⟩
        rw [hLook] at hX
        unfold countFieldPtr
        exact ⟨by omega, by omega⟩
  have hFrame := dropAddr_heapSet_unreferenced_frame fuel
    (heapSet (incFields h newFields) bound (1, { tag := newTag, fields := newFields }))
    (incFields h newFields) rank (ptrFields newFields ++ roots) [] bound bound a
    hExactInc hIncBound (incFields_hasRank h newFields rank hRank) hFuel hIncExactWith
  have hComm := dropAddr_incFields_comm fuel h rank roots [] bound a newFields
    hRank hFuel hPend hNewLive
  dsimp only [allocFresh, allocReuse]
  funext x
  by_cases hX : x = bound
  · subst hX
    rw [hFrame.2]
    simp [heapSet]
  · rw [hFrame.1 x hX, hComm]
    simp [heapSet, hX]

/-- **Theorem 7 (`reuse_zero_net_alloc`)**:
    When `dropReuse` emits `tok(a)` on a uniquely owned node (`rc == 1`) and `allocReuse`
    consumes it for a same-size constructor:
    1. `allocReuse` performs **0** fresh heap allocations (`resReuse.freshAllocs = 0`)
       versus **1** for `allocFresh` (`resAlloc.freshAllocs = 1`),
    2. Address-space bound does not grow (`resReuse.bound = bound` vs `bound + 1`),
    3. Final live heap size never exceeds the initial heap size (`liveCount resReuse.heap bound ≤ liveCount h bound`),
    4. Exact final live-object count equals copy-alloc + drop (`liveCount resReuse.heap bound = liveCount hCopy (bound + 1)`). -/
theorem reuse_zero_net_alloc
    (fuel : Nat) (h : Heap) (rank : Addr → Nat) (a : Addr) (oldVal : Val)
    (roots : List Addr) (bound : Nat) (newTag : Nat) (newFields : List FieldVal)
    (hRank : hasRank h rank)
    (hFuel : rank a < fuel)
    (hExact : rc_exact h (a :: roots) bound)
    (ha : h a = some (1, oldVal))
    (hSameSize : newFields.length = oldVal.fields.length)
    (hNewLive : ∀ c, c ∈ ptrFields newFields → c ∈ roots) :
    let (hMid, tok) := dropReuse fuel h a
    let resReuse := allocReuse hMid bound tok newTag newFields
    let resAlloc := allocFresh h bound newTag newFields
    let hCopy := dropAddr fuel resAlloc.heap a
    resReuse.freshAllocs = 0 ∧
    resAlloc.freshAllocs = 1 ∧
    resReuse.bound = bound ∧
    resAlloc.bound = bound + 1 ∧
    liveCount resReuse.heap bound ≤ liveCount h bound ∧
    liveCount resReuse.heap bound = liveCount hCopy (bound + 1) := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
      have hALt : a < bound := by
        cases Nat.lt_or_ge a bound with
        | inl hlt => exact hlt
        | inr hge =>
            have hNone := hExact.1 a hge
            rw [hNone] at ha
            cases ha
      have hPend := rcExact_cons_to_pending h a roots bound hExact
      have hMidEq : (dropReuse (fuel' + 1) h a).1 = dropAddr (fuel' + 1) h a :=
        dropReuse_fst_eq_dropAddr (fuel' + 1) h a
      have hTok : (dropReuse (fuel' + 1) h a).2 = .slot a oldVal.fields.length := by
        simp [dropReuse, ha]
      have hCopyEq := copy_alloc_drop_eq_heapSet_base (fuel' + 1) h rank a oldVal roots bound
        newTag newFields hRank hFuel hExact ha hNewLive
      -- Show `liveCount (dropAddr (fuel' + 1) h a) bound + 1 ≤ liveCount h bound`:
      have hRem := rcExactWith_step_remove h rank roots [] bound a oldVal hRank hPend ha
      have hRemRank := hasRank_heapRemove h rank a hRank
      have hChildFuel : ∀ c, c ∈ ptrFields oldVal.fields → rank c < fuel' := by
        intro c hc
        have hMem := (mem_ptrFields_iff oldVal.fields c).mp hc
        have hLt := hRank a 1 oldVal c ha hMem
        omega
      have hMidSubRem :
          ∀ (fs : List FieldVal) (hCur : Heap),
            hasRank hCur rank →
            (∀ c, c ∈ ptrFields fs → rank c < fuel') →
            rcExactWith hCur roots (ptrFields fs) bound →
            (∀ x, hCur x = none → dropList (dropAddr fuel') hCur fs x = none) ∧
            liveCount (dropList (dropAddr fuel') hCur fs) bound ≤ liveCount hCur bound := by
        intro fs
        induction fs with
        | nil => intro hCur _ _ _; exact ⟨fun _ hx => hx, Nat.le_refl _⟩
        | cons f fs' ihFs =>
            intro hCur hCurRk hCF hCurEx
            cases f with
            | scalar _ => exact ihFs hCur hCurRk hCF hCurEx
            | ptr c =>
                simp only [dropList, ptrFields] at hCF hCurEx ⊢
                have hStep := dropAddr_preserves_rcExactWith fuel' hCur rank roots
                  (ptrFields fs') bound c hCurRk (hCF c (by simp)) hCurEx
                have hNext := ihFs (dropAddr fuel' hCur c) hStep.2.1
                  (fun d hd => hCF d (by simp [hd])) hStep.1
                refine ⟨fun x hx => hNext.1 x (hStep.2.2.1 x hx), ?_⟩
                have hMono : liveCount (dropAddr fuel' hCur c) bound ≤ liveCount hCur bound := by
                  apply liveCount_mono
                  intro x _ hx
                  cases hLook : dropAddr fuel' hCur c x with
                  | none => rw [hLook] at hx; cases hx
                  | some cell =>
                      rcases cell with ⟨rc', v'⟩
                      rcases hStep.2.2.2 x rc' v' hLook with ⟨rc0, h0, _⟩
                      simp [h0]
                exact Nat.le_trans hNext.2 hMono
      have hSub := hMidSubRem oldVal.fields (heapRemove h a) hRemRank hChildFuel (by simpa using hRem)
      have hMidANone : dropAddr (fuel' + 1) h a a = none := by
        simp only [dropAddr, ha, Nat.le_refl, ↓reduceIte]
        exact hSub.1 a (by simp [heapRemove])
      have hMidLiveLe : liveCount (dropAddr (fuel' + 1) h a) bound ≤ liveCount (heapRemove h a) bound := by
        simp only [dropAddr, ha, Nat.le_refl, ↓reduceIte]
        exact hSub.2
      have hRemLive := liveCount_heapRemove_from_some h a (1, oldVal) bound hALt ha
      have hBaseANone : incFields (dropAddr (fuel' + 1) h a) newFields a = none := by
        rw [incFields_at, hMidANone]
      have hReuseLive :
          liveCount (heapSet (incFields (dropAddr (fuel' + 1) h a) newFields) a
            (1, { tag := newTag, fields := newFields })) bound =
          liveCount (dropAddr (fuel' + 1) h a) bound + 1 := by
        rw [liveCount_heapSet_from_none _ a _ bound hALt hBaseANone, incFields_liveCount]
      have hCopyLive :
          liveCount (heapSet (incFields (dropAddr (fuel' + 1) h a) newFields) bound
            (1, { tag := newTag, fields := newFields })) (bound + 1) =
          liveCount (dropAddr (fuel' + 1) h a) bound + 1 := by
        rw [liveCount_heapSet_at_bound, incFields_liveCount]
      dsimp only
      dsimp only at hCopyEq
      rw [hCopyEq, hMidEq, hTok]
      simp only [allocReuse, allocFresh, hSameSize, ↓reduceIte]
      rw [hReuseLive, hCopyLive]
      refine ⟨trivial, trivial, trivial, trivial, by omega, rfl⟩

/--
info: 'ZedVerify.PerceusFipReuseSound.reuse_zero_net_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.reuse_zero_net_alloc

/-! ### Semantic Evaluation Helper Lemmas -/

private theorem evalFieldList_congr (f g : FieldVal → Option SemVal) (fs : List FieldVal)
    (hEq : ∀ x ∈ fs, f x = g x) :
    evalFieldList f fs = evalFieldList g fs := by
  induction fs with
  | nil => rfl
  | cons x xs ih =>
      simp only [evalFieldList, hEq x (by simp), ih (fun y hy => hEq y (by simp [hy]))]

private theorem evalField_some_of_rank (h : Heap) (rank : Addr → Nat)
    (hRank : hasRank h rank) (hNoDang : noDanglingHeap h) :
    ∀ (fuel : Nat) (f : FieldVal),
      (∀ a, f = .ptr a → (∃ rc v, h a = some (rc, v)) ∧ rank a < fuel) →
      ∃ sv, evalField h fuel f = some sv
  | fuel, .scalar w, _ => ⟨.scalar w, by cases fuel <;> rfl⟩
  | 0, .ptr a, hPre => by
      have ⟨_, hLt⟩ := hPre a rfl
      omega
  | fuel' + 1, .ptr a, hPre => by
      have ⟨⟨rc, v, ha⟩, hLt⟩ := hPre a rfl
      have hFields :
          ∀ (fs : List FieldVal),
            (∀ c, FieldVal.ptr c ∈ fs → (∃ rc_c v_c, h c = some (rc_c, v_c)) ∧ rank c < fuel') →
            ∃ svs, evalFieldList (evalField h fuel') fs = some svs := by
        intro fs
        induction fs with
        | nil => intro _; exact ⟨[], rfl⟩
        | cons f rest ihFs =>
            intro hF
            have hHead : ∃ sv, evalField h fuel' f = some sv := by
              apply evalField_some_of_rank h rank hRank hNoDang fuel' f
              intro c hEq; subst hEq
              exact hF c (by simp)
            have hTail : ∃ svs, evalFieldList (evalField h fuel') rest = some svs :=
              ihFs (fun c hc => hF c (by simp [hc]))
            rcases hHead with ⟨sv, hSv⟩
            rcases hTail with ⟨svs, hSvs⟩
            exact ⟨sv :: svs, by simp [evalFieldList, hSv, hSvs]⟩
      have hSub := hFields v.fields (fun c hc => by
        rcases hNoDang a rc v c ha hc with ⟨rc_c, v_c, hC, _⟩
        have hRk := hRank a rc v c ha hc
        exact ⟨⟨rc_c, v_c, hC⟩, by omega⟩)
      rcases hSub with ⟨svs, hSvs⟩
      exact ⟨.ctor v.tag svs, by simp [evalField, ha, hSvs]⟩

private theorem evalField_heapSet_unreferenced (h : Heap) (dst : Addr) (cell : Nat × Val)
    (hNoDang : noDanglingHeap h) (hDstNone : h dst = none) :
    ∀ (fuel : Nat) (f : FieldVal),
      (∀ x, f = .ptr x → h x ≠ none) →
      evalField (heapSet h dst cell) fuel f = evalField h fuel f
  | fuel, .scalar w, _ => by cases fuel <;> rfl
  | 0, .ptr _, _ => rfl
  | fuel' + 1, .ptr x, hLive => by
      have hxLive : h x ≠ none := hLive x rfl
      have hNe : x ≠ dst := fun hEq => by subst hEq; exact hxLive hDstNone
      cases hx : h x with
      | none => exact absurd hx hxLive
      | some ccell =>
          rcases ccell with ⟨rc, v⟩
          simp only [evalField, heapSet, hNe, ↓reduceIte, hx]
          have hListEq :
              evalFieldList (evalField (heapSet h dst cell) fuel') v.fields =
              evalFieldList (evalField h fuel') v.fields := by
            apply evalFieldList_congr
            intro g hg
            apply evalField_heapSet_unreferenced h dst cell hNoDang hDstNone fuel' g
            intro c hEq; subst hEq
            rcases hNoDang x rc v c hx hg with ⟨rc_c, v_c, hc, _⟩
            simp [hc]
          rw [hListEq]

/-- **Theorem 8 (`reuse_semantic_equiv_copy_alloc_drop`)**:
    In-place reuse (`dropReuse` + `allocReuse`) is observationally & semantically
    equivalent to standard copy-alloc + drop (`allocFresh` + `dropAddr`):
    1. Every surviving heap slot `x ≠ a ∧ x ≠ bound` has identical `(rc, Val)` in both heaps,
    2. For ANY fuel `n`, every surviving root `r ∈ roots` evaluates to the identical `SemVal`,
    3. For ANY fuel `n`, the newly built object evaluates identically at `a` (reuse) vs `bound` (copy-alloc),
    4. With sufficient fuel (`maxRankUpTo rank bound + 2`), both evaluate to a concrete `some sv`
       (non-vacuous semantic value equivalence!). -/
theorem reuse_semantic_equiv_copy_alloc_drop
    (fuel : Nat) (h : Heap) (rank : Addr → Nat) (a : Addr) (oldVal : Val)
    (roots : List Addr) (bound : Nat) (newTag : Nat) (newFields : List FieldVal)
    (hRank : hasRank h rank)
    (hFuel : rank a < fuel)
    (hExact : rc_exact h (a :: roots) bound)
    (ha : h a = some (1, oldVal))
    (hSameSize : newFields.length = oldVal.fields.length)
    (hNewLive : ∀ c, c ∈ ptrFields newFields → c ∈ roots) :
    let (hMid, tok) := dropReuse fuel h a
    let resReuse := allocReuse hMid bound tok newTag newFields
    let resAlloc := allocFresh h bound newTag newFields
    let hCopy := dropAddr fuel resAlloc.heap a
    (∀ x, x ≠ a → x ≠ bound → resReuse.heap x = hCopy x) ∧
    (∀ n, ∀ r ∈ roots, evalField resReuse.heap n (.ptr r) = evalField hCopy n (.ptr r)) ∧
    (∀ n, evalField resReuse.heap n (.ptr resReuse.addr) = evalField hCopy n (.ptr resAlloc.addr)) ∧
    (∃ sv,
      evalField resReuse.heap (maxRankUpTo rank bound + 2) (.ptr resReuse.addr) = some sv ∧
      evalField hCopy (maxRankUpTo rank bound + 2) (.ptr resAlloc.addr) = some sv) := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
      have hMidEq : (dropReuse (fuel' + 1) h a).1 = dropAddr (fuel' + 1) h a :=
        dropReuse_fst_eq_dropAddr (fuel' + 1) h a
      have hTok : (dropReuse (fuel' + 1) h a).2 = .slot a oldVal.fields.length := by
        simp [dropReuse, ha]
      have hCopyEq := copy_alloc_drop_eq_heapSet_base (fuel' + 1) h rank a oldVal roots bound
        newTag newFields hRank hFuel hExact ha hNewLive
      have hPend := rcExact_cons_to_pending h a roots bound hExact
      rcases dropAddr_preserves_rcExactWith (fuel' + 1) h rank roots [] bound a hRank hFuel hPend with
        ⟨hMidExact, hMidRank, _, _⟩
      -- Prove `hBase` properties
      let hBase := incFields (dropAddr (fuel' + 1) h a) newFields
      let newCell : Nat × Val := (1, { tag := newTag, fields := newFields })
      have hBaseNoDang : noDanglingHeap hBase := by
        intro x rc v c hx hc
        simp only [hBase] at hx
        rw [incFields_at] at hx
        cases hOld : dropAddr (fuel' + 1) h a x with
        | none => rw [hOld] at hx; cases hx
        | some cell =>
            rcases cell with ⟨rc0, v0⟩
            rw [hOld] at hx
            simp only [Option.some.injEq, Prod.mk.injEq] at hx
            rcases hx with ⟨_, rfl⟩
            have hNoD := (rc_exact_no_dangling _ roots bound hMidExact).2 x rc0 v0 c hOld hc
            rcases hNoD with ⟨rc_c, v_c, hC, hGe⟩
            refine ⟨rc_c + countFieldPtr newFields c, v_c, ?_, by omega⟩
            simp only [hBase]
            rw [incFields_at, hC]
      have hBaseBoundNone : hBase bound = none := by
        simp only [hBase]
        rw [incFields_at, hMidExact.1 bound (Nat.le_refl bound)]
      have hBaseANone : hBase a = none := by
        have hRem := rcExactWith_step_remove h rank roots [] bound a oldVal hRank hPend ha
        have hRemRank := hasRank_heapRemove h rank a hRank
        have hChildFuel : ∀ c, c ∈ ptrFields oldVal.fields → rank c < fuel' := by
          intro c hc
          have hMem := (mem_ptrFields_iff oldVal.fields c).mp hc
          have hLt := hRank a 1 oldVal c ha hMem
          omega
        have hPreserveNone :
            ∀ (fs : List FieldVal) (hCur : Heap),
              hasRank hCur rank →
              (∀ c, c ∈ ptrFields fs → rank c < fuel') →
              rcExactWith hCur roots (ptrFields fs) bound →
              hCur a = none →
              dropList (dropAddr fuel') hCur fs a = none := by
          intro fs
          induction fs with
          | nil => intro _ _ _ _ h0; exact h0
          | cons f fs' ihFs =>
              intro hCur hCurRk hCF hCurEx h0
              cases f with
              | scalar _ => exact ihFs hCur hCurRk hCF hCurEx h0
              | ptr c =>
                  simp only [dropList, ptrFields] at hCF hCurEx ⊢
                  have hStep := dropAddr_preserves_rcExactWith fuel' hCur rank roots
                    (ptrFields fs') bound c hCurRk (hCF c (by simp)) hCurEx
                  exact ihFs (dropAddr fuel' hCur c) hStep.2.1
                    (fun d hd => hCF d (by simp [hd])) hStep.1 (hStep.2.2.1 a h0)
        have hMidA : dropAddr (fuel' + 1) h a a = none := by
          simp only [dropAddr, ha, Nat.le_refl, ↓reduceIte]
          apply hPreserveNone oldVal.fields (heapRemove h a) hRemRank hChildFuel
            (by simpa using hRem)
          simp [heapRemove]
        simp only [hBase]
        rw [incFields_at, hMidA]
      have hRootLiveBase : ∀ r ∈ roots, hBase r ≠ none := by
        intro r hr
        rcases (rc_exact_no_dangling _ roots bound hMidExact).1 r hr with ⟨rc_r, v_r, hR, _, _⟩
        simp only [hBase]
        rw [incFields_at, hR]
        simp
      have hReuseHeapEq :
          (allocReuse (dropReuse (fuel' + 1) h a).1 bound (dropReuse (fuel' + 1) h a).2 newTag newFields).heap =
          heapSet hBase a newCell := by
        rw [hMidEq, hTok]
        simp [allocReuse, hSameSize, hBase, newCell]
      have hReuseAddrEq :
          (allocReuse (dropReuse (fuel' + 1) h a).1 bound (dropReuse (fuel' + 1) h a).2 newTag newFields).addr = a := by
        rw [hMidEq, hTok]
        simp [allocReuse, hSameSize]
      have hCopyHeapEq :
          dropAddr (fuel' + 1) (allocFresh h bound newTag newFields).heap a =
          heapSet hBase bound newCell := hCopyEq
      have hEvalRootEq : ∀ n, ∀ r ∈ roots,
          evalField (heapSet hBase a newCell) n (.ptr r) =
          evalField (heapSet hBase bound newCell) n (.ptr r) := by
        intro n r hr
        rw [evalField_heapSet_unreferenced hBase a newCell hBaseNoDang hBaseANone n (.ptr r)
              (fun _ hEq => by cases hEq; exact hRootLiveBase r hr)]
        rw [evalField_heapSet_unreferenced hBase bound newCell hBaseNoDang hBaseBoundNone n (.ptr r)
              (fun _ hEq => by cases hEq; exact hRootLiveBase r hr)]
      have hEvalNewEq : ∀ n,
          evalField (heapSet hBase a newCell) n (.ptr a) =
          evalField (heapSet hBase bound newCell) n (.ptr bound) := by
        intro n
        cases n with
        | zero => rfl
        | succ n' =>
            simp only [evalField, heapSet, ↓reduceIte, newCell]
            have hListReuse :
                evalFieldList (evalField (heapSet hBase a newCell) n') newFields =
                evalFieldList (evalField hBase n') newFields := by
              apply evalFieldList_congr
              intro g hg
              apply evalField_heapSet_unreferenced hBase a newCell hBaseNoDang hBaseANone n' g
              intro c hEq; subst hEq
              exact hRootLiveBase c (hNewLive c ((mem_ptrFields_iff newFields c).mpr hg))
            have hListCopy :
                evalFieldList (evalField (heapSet hBase bound newCell) n') newFields =
                evalFieldList (evalField hBase n') newFields := by
              apply evalFieldList_congr
              intro g hg
              apply evalField_heapSet_unreferenced hBase bound newCell hBaseNoDang hBaseBoundNone n' g
              intro c hEq; subst hEq
              exact hRootLiveBase c (hNewLive c ((mem_ptrFields_iff newFields c).mpr hg))
            rw [hListReuse, hListCopy]
      -- Construct explicit non-`none` `SemVal` at fuel `maxRankUpTo rank bound + 2`:
      have hReuseInfo := reuse_in_place_preserves_exact_rc (fuel' + 1) h rank a oldVal roots bound
        newTag newFields hRank hFuel hExact ha hSameSize hNewLive
      have hBaseRank : hasRank hBase rank := incFields_hasRank _ newFields rank hMidRank
      have hALt : a < bound := by
        cases Nat.lt_or_ge a bound with
        | inl hlt => exact hlt
        | inr hge =>
            have hNone := hExact.1 a hge
            rw [hNone] at ha
            cases ha
      have hBaseNoIncA : heapIncoming hBase a bound = 0 := by
        have hA := hMidExact.2 a
        have hMidA : dropAddr (fuel' + 1) h a a = none := by
          cases hLook : dropAddr (fuel' + 1) h a a with
          | none => rfl
          | some _ =>
              have hEq := hBaseANone
              simp only [hBase] at hEq
              rw [incFields_at, hLook] at hEq
              cases hEq
        rw [hMidA] at hA
        simp only [hBase, incFields_heapIncoming]
        omega
      have hANotNew : a ∉ ptrFields newFields := by
        intro hm
        have hInR := hNewLive a hm
        have hLive := hRootLiveBase a hInR
        exact hLive hBaseANone
      have hChildrenOk : ∀ c, FieldVal.ptr c ∈ newFields → c < bound ∧ c ≠ a := by
        intro c hc
        have hMemP := (mem_ptrFields_iff newFields c).mpr hc
        have hInR := hNewLive c hMemP
        have ⟨_, _, _, _, hCLt⟩ := (rc_exact_no_dangling _ roots bound hMidExact).1 c hInR
        exact ⟨hCLt, fun hEq => hANotNew (hEq ▸ hMemP)⟩
      let rank' : Addr → Nat := fun x => if x = a then maxRankUpTo rank bound + 1 else rank x
      have hRank' : hasRank (heapSet hBase a newCell) rank' :=
        hasRank_heapSet_unreferenced hBase rank bound a 1 { tag := newTag, fields := newFields }
          (incFields_bounded _ newFields bound hMidExact.1) hBaseRank hBaseNoIncA hChildrenOk
      have hNoDangReuse : noDanglingHeap (heapSet hBase a newCell) := by
        rw [← hReuseHeapEq]
        exact hReuseInfo.2.2.2.2.2
      have hExistsSv :
          ∃ sv, evalField (heapSet hBase a newCell) (maxRankUpTo rank bound + 2) (.ptr a) = some sv := by
        apply evalField_some_of_rank (heapSet hBase a newCell) rank' hRank' hNoDangReuse
        intro x hEq; cases hEq
        refine ⟨⟨1, { tag := newTag, fields := newFields }, by simp [heapSet, newCell]⟩, ?_⟩
        simp [rank']
      dsimp only
      rw [hReuseHeapEq, hReuseAddrEq, hCopyHeapEq]
      refine ⟨?_, hEvalRootEq, hEvalNewEq, ?_⟩
      · intro x hxa hxb
        simp [heapSet, hxa, hxb]
      · rcases hExistsSv with ⟨sv, hSv⟩
        exact ⟨sv, hSv, by dsimp only [allocFresh, allocReuse]; rw [← hEvalNewEq]; exact hSv⟩

/--
info: 'ZedVerify.PerceusFipReuseSound.reuse_semantic_equiv_copy_alloc_drop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.reuse_semantic_equiv_copy_alloc_drop

/-- **Theorem 9 (`reuse_shared_fallback_preserves_exact_rc`)**:
    When `dropReuse` drops a SHARED root `a` (`rc(a) ≥ 2`), it emits `ReuseToken.none`,
    `allocReuse` allocates a fresh cell at `bound` (leaving the shared cell `a` intact with
    `rc - 1 ≥ 1` and its original `Val` untouched — zero alias corruption!), and preserves
    `rc_exact` and `acyclicHeap`. -/
theorem reuse_shared_fallback_preserves_exact_rc
    (fuel : Nat) (h : Heap) (rank : Addr → Nat) (a : Addr) (rc : Nat) (oldVal : Val)
    (roots : List Addr) (bound : Nat) (newTag : Nat) (newFields : List FieldVal)
    (hRank : hasRank h rank)
    (hFuel : rank a < fuel)
    (hExact : rc_exact h (a :: roots) bound)
    (ha : h a = some (rc, oldVal))
    (hShared : 2 ≤ rc)
    (hNewLive : ∀ c, c ∈ ptrFields newFields → c ∈ roots) :
    let (hMid, tok) := dropReuse fuel h a
    let res := allocReuse hMid bound tok newTag newFields
    tok = .none ∧
    res.addr = bound ∧
    res.freshAllocs = 1 ∧
    rc_exact res.heap (bound :: roots) (bound + 1) ∧
    acyclicHeap res.heap ∧
    (∃ rc', res.heap a = some (rc', oldVal) ∧ rc' ≥ 1) := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
      have hNotLe : ¬ (rc ≤ 1) := by omega
      have hPend := rcExact_cons_to_pending h a roots bound hExact
      rcases dropAddr_preserves_rcExactWith (fuel' + 1) h rank roots [] bound a hRank hFuel hPend with
        ⟨hMidExact, hMidRank, _, _⟩
      have hMidEq : (dropReuse (fuel' + 1) h a).1 = dropAddr (fuel' + 1) h a :=
        dropReuse_fst_eq_dropAddr (fuel' + 1) h a
      have hTok : (dropReuse (fuel' + 1) h a).2 = .none := by
        simp [dropReuse, ha, hNotLe]
      have hAlloc := alloc_fresh_preserves_rc_exact
        (dropAddr (fuel' + 1) h a) rank roots bound newTag newFields
        hMidRank hMidExact hNewLive
      have hALt : a < bound := by
        cases Nat.lt_or_ge a bound with
        | inl hlt => exact hlt
        | inr hge =>
            have hNone := hExact.1 a hge
            rw [hNone] at ha
            cases ha
      have hANeB : a ≠ bound := Nat.ne_of_lt hALt
      have hMidA : dropAddr (fuel' + 1) h a a = some (rc - 1, oldVal) := by
        simp [dropAddr, ha, hNotLe, heapSet]
      dsimp only
      rw [hMidEq, hTok]
      change ReuseToken.none = ReuseToken.none ∧ _
      refine ⟨rfl, hAlloc.1, hAlloc.2.2.1, hAlloc.2.2.2.1, hAlloc.2.2.2.2.1, ?_⟩
      refine ⟨(rc - 1) + countFieldPtr newFields a, ?_, by omega⟩
      simp only [allocReuse, heapSet, hANeB, ↓reduceIte]
      rw [incFields_at, hMidA]

/--
info: 'ZedVerify.PerceusFipReuseSound.reuse_shared_fallback_preserves_exact_rc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.reuse_shared_fallback_preserves_exact_rc


/-! ============================================================================
    Section 3: Drop-Specialization Soundness
    ============================================================================ -/

/-- Drop-specialized update (`dropSpecUpdate`):
    Specializes `drop` + `alloc` on a uniquely owned node (`rc == 1`, matching arity)
    to directly drop old children and immediately overwrite fields in-place with
    ZERO reuse-token branch and ZERO intermediate shell deallocation (`rc` stays `1`).
    Falls back to standard drop + fresh allocation when shared (`rc > 1`) or arity differs. -/
def dropSpecUpdate (fuel : Nat) (h : Heap) (bound : Nat) (a : Addr)
    (newTag : Nat) (newFields : List FieldVal) : AllocResult :=
  match fuel with
  | 0 => allocFresh h bound newTag newFields
  | fuel' + 1 =>
      match h a with
      | none => allocFresh h bound newTag newFields
      | some (rc, oldVal) =>
          if rc == 1 && newFields.length == oldVal.fields.length then
            let h1 := dropList (dropAddr fuel') h oldVal.fields
            let h2 := incFields h1 newFields
            let h3 := heapSet h2 a (1, { tag := newTag, fields := newFields })
            { heap := h3, bound := bound, addr := a, freshAllocs := 0 }
          else
            let h1 := dropAddr (fuel' + 1) h a
            allocFresh h1 bound newTag newFields

/-- **Theorem 10 (`drop_spec_equiv_perceus_drop_alloc`)**:
    Drop-specialization (`dropSpecUpdate`) produces the EXACT same `AllocResult`
    (identical heap, bound, returned address, and fresh allocation count) as standard
    Perceus `dropReuse` + `allocReuse`, for BOTH unique (`rc == 1`) and shared (`rc > 1`)
    nodes! -/
theorem drop_spec_equiv_perceus_drop_alloc
    (fuel : Nat) (h : Heap) (rank : Addr → Nat) (a : Addr)
    (roots : List Addr) (bound : Nat) (newTag : Nat) (newFields : List FieldVal)
    (hRank : hasRank h rank)
    (hFuel : rank a < fuel)
    (hExact : rc_exact h (a :: roots) bound) :
    let (hMid, tok) := dropReuse fuel h a
    dropSpecUpdate fuel h bound a newTag newFields =
      allocReuse hMid bound tok newTag newFields := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
      have hPend := rcExact_cons_to_pending h a roots bound hExact
      have hA := hExact.2 a
      cases ha : h a with
      | none =>
          rw [ha] at hA
          simp only [countAddr, ↓reduceIte] at hA
          omega
      | some cell =>
          rcases cell with ⟨rc, oldVal⟩
          rw [ha] at hA
          by_cases hUnique : rc = 1
          · subst hUnique
            by_cases hArity : newFields.length = oldVal.fields.length
            · -- Specialized unique-owner same-arity fast path!
              simp only [dropSpecUpdate, dropReuse, allocReuse, ha, hArity,
                         beq_self_eq_true, Bool.and_self, Nat.le_refl, ↓reduceIte]
              congr 1
              -- Prove `dropList (dropAddr fuel') h oldVal.fields` agrees with
              -- `dropList (dropAddr fuel') (heapRemove h a) oldVal.fields` at all `x ≠ a`:
              have hRem := rcExactWith_step_remove h rank roots [] bound a oldVal hRank hPend ha
              have hRemRank := hasRank_heapRemove h rank a hRank
              have hChildFuel : ∀ c, c ∈ ptrFields oldVal.fields → rank c < fuel' := by
                intro c hc
                have hMem := (mem_ptrFields_iff oldVal.fields c).mp hc
                have hLt := hRank a 1 oldVal c ha hMem
                omega
              have hFrameList :
                  ∀ (fs : List FieldVal) (k1 k2 : Heap),
                    (∀ x, x ≠ a → k1 x = k2 x) →
                    k2 a = none →
                    hasRank k2 rank →
                    (∀ c, c ∈ ptrFields fs → rank c < fuel') →
                    rcExactWith k2 roots (ptrFields fs) bound →
                    ∀ x, x ≠ a →
                      dropList (dropAddr fuel') k1 fs x = dropList (dropAddr fuel') k2 fs x := by
                intro fs
                induction fs with
                | nil => intro _ _ hAg _ _ _ _ x hx; exact hAg x hx
                | cons f fs' ihFs =>
                    intro k1 k2 hAg hSN hRk hCF hEx
                    cases f with
                    | scalar _ => exact ihFs k1 k2 hAg hSN hRk hCF hEx
                    | ptr c =>
                        simp only [dropList, ptrFields] at hCF hEx ⊢
                        have hStepF := dropAddr_heapSet_unreferenced_frame fuel' k1 k2 rank roots
                          (ptrFields fs') bound a c hAg hSN hRk (hCF c (by simp)) hEx
                        have hStepEx := dropAddr_preserves_rcExactWith fuel' k2 rank roots
                          (ptrFields fs') bound c hRk (hCF c (by simp)) hEx
                        exact ihFs (dropAddr fuel' k1 c) (dropAddr fuel' k2 c)
                          hStepF.1 (hStepEx.2.2.1 a hSN) hStepEx.2.1
                          (fun d hd => hCF d (by simp [hd])) hStepEx.1
              have hAgree := hFrameList oldVal.fields h (heapRemove h a)
                (fun x hx => by simp [heapRemove, hx]) (by simp [heapRemove])
                hRemRank hChildFuel (by simpa using hRem)
              funext x
              by_cases hX : x = a
              · simp [heapSet, hX]
              · simp only [heapSet, hX, ↓reduceIte]
                rw [incFields_at, incFields_at, hAgree x hX]
            · -- Unique owner, arity mismatch: both fall back to fresh allocation
              have hBeqFalse : (newFields.length == oldVal.fields.length) = false :=
                beq_false_of_ne hArity
              simp [dropSpecUpdate, dropReuse, allocReuse, allocFresh, dropAddr, ha, hArity, hBeqFalse]
          · -- Shared owner (`rc ≥ 2`): both fall back to decrement + fresh allocation
            have hRcGe2 : 2 ≤ rc := by omega
            have hNotLe : ¬ (rc ≤ 1) := by omega
            have hBeqFalse : (rc == 1) = false := beq_false_of_ne hUnique
            simp [dropSpecUpdate, dropReuse, allocReuse, allocFresh, dropAddr, ha, hNotLe, hBeqFalse]

/--
info: 'ZedVerify.PerceusFipReuseSound.drop_spec_equiv_perceus_drop_alloc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.drop_spec_equiv_perceus_drop_alloc

/-- **Theorem 11 (`drop_spec_preserves_zero_leak`)**:
    Specializing `drop` on a uniquely owned node (`rc == 1`, same arity):
    1. Preserves `rc_exact` and `acyclicHeap` with `0` fresh heap allocations,
    2. Frees EVERY uniquely-owned old child `c ∈ ptrFields oldVal.fields` not kept in `roots`
       (`res.heap c = none` — zero leaked children!),
    3. Is observationally & semantically equivalent to copy-alloc + drop. -/
theorem drop_spec_preserves_zero_leak
    (fuel : Nat) (h : Heap) (rank : Addr → Nat) (a : Addr) (oldVal : Val)
    (roots : List Addr) (bound : Nat) (newTag : Nat) (newFields : List FieldVal)
    (hRank : hasRank h rank)
    (hFuel : rank a < fuel)
    (hExact : rc_exact h (a :: roots) bound)
    (ha : h a = some (1, oldVal))
    (hSameSize : newFields.length = oldVal.fields.length)
    (hNewLive : ∀ c, c ∈ ptrFields newFields → c ∈ roots) :
    let res := dropSpecUpdate fuel h bound a newTag newFields
    let resAlloc := allocFresh h bound newTag newFields
    let hCopy := dropAddr fuel resAlloc.heap a
    res.addr = a ∧
    res.freshAllocs = 0 ∧
    rc_exact res.heap (a :: roots) bound ∧
    acyclicHeap res.heap ∧
    liveCount res.heap bound ≤ liveCount h bound ∧
    (∀ c, c ∈ ptrFields oldVal.fields →
          c ∉ roots →
          heapIncoming h c bound = countFieldPtr oldVal.fields c →
          res.heap c = none) ∧
    (∀ n, evalField res.heap n (.ptr res.addr) = evalField hCopy n (.ptr resAlloc.addr)) := by
  have hEq := drop_spec_equiv_perceus_drop_alloc fuel h rank a roots bound newTag newFields
    hRank hFuel hExact
  have hReuse := reuse_in_place_preserves_exact_rc fuel h rank a oldVal roots bound newTag newFields
    hRank hFuel hExact ha hSameSize hNewLive
  have hZero := reuse_zero_net_alloc fuel h rank a oldVal roots bound newTag newFields
    hRank hFuel hExact ha hSameSize hNewLive
  have hSem := reuse_semantic_equiv_copy_alloc_drop fuel h rank a oldVal roots bound newTag newFields
    hRank hFuel hExact ha hSameSize hNewLive
  dsimp only at hEq hReuse hZero hSem ⊢
  rw [hEq]
  refine ⟨hReuse.2.1, hZero.1, ?_, hReuse.2.2.2.1, hZero.2.2.2.2.1, ?_, hSem.2.2.1⟩
  · simpa [hReuse.2.1, hZero.2.2.1] using hReuse.2.2.1
  · -- Prove zero leak of every uniquely-owned old child `c`:
    intro c hcMem hcNotRoots hcOnlyFromA
    -- In `hMid = dropAddr fuel h a`, `c` has 0 roots and 0 heap incoming pointers -> `hMid c = none`!
    cases fuel with
    | zero => omega
    | succ fuel' =>
        have hPend := rcExact_cons_to_pending h a roots bound hExact
        have hMidEq : (dropReuse (fuel' + 1) h a).1 = dropAddr (fuel' + 1) h a :=
          dropReuse_fst_eq_dropAddr (fuel' + 1) h a
        have hTok : (dropReuse (fuel' + 1) h a).2 = .slot a oldVal.fields.length := by
          simp [dropReuse, ha]
        have hALt : a < bound := by
          cases Nat.lt_or_ge a bound with
          | inl hlt => exact hlt
          | inr hge =>
              have hNone := hExact.1 a hge
              rw [hNone] at ha
              cases ha
        have hCNeA : c ≠ a := by
          intro hCA; subst hCA
          have hLt := hRank c 1 oldVal c ha ((mem_ptrFields_iff oldVal.fields c).mp hcMem)
          omega
        -- In `heapRemove h a`, `heapIncoming (heapRemove h a) c bound = 0`!
        have hIncRem := heapIncoming_heapRemove h a 1 oldVal c bound hALt ha
        have hIncRem0 : heapIncoming (heapRemove h a) c bound = 0 := by omega
        -- `dropList` only removes cells or decreases RCs, never adds incoming edges!
        have hIncMid0 : heapIncoming (dropAddr (fuel' + 1) h a) c bound = 0 := by
          have hRem := rcExactWith_step_remove h rank roots [] bound a oldVal hRank hPend ha
          have hRemRank := hasRank_heapRemove h rank a hRank
          have hChildFuel : ∀ d, d ∈ ptrFields oldVal.fields → rank d < fuel' := by
            intro d hd
            have hLt := hRank a 1 oldVal d ha ((mem_ptrFields_iff oldVal.fields d).mp hd)
            omega
          have hMonoInc :
              ∀ (fs : List FieldVal) (hCur : Heap),
                hasRank hCur rank →
                (∀ d, d ∈ ptrFields fs → rank d < fuel') →
                rcExactWith hCur roots (ptrFields fs) bound →
                heapIncoming hCur c bound = 0 →
                heapIncoming (dropList (dropAddr fuel') hCur fs) c bound = 0 := by
            intro fs
            induction fs with
            | nil => intro _ _ _ _ h0; exact h0
            | cons f fs' ihFs =>
                intro hCur hCurRk hCF hCurEx h0
                cases f with
                | scalar _ => exact ihFs hCur hCurRk hCF hCurEx h0
                | ptr d =>
                    simp only [dropList, ptrFields] at hCF hCurEx ⊢
                    have hStep := dropAddr_preserves_rcExactWith fuel' hCur rank roots
                      (ptrFields fs') bound d hCurRk (hCF d (by simp)) hCurEx
                    have hStepInc0 : heapIncoming (dropAddr fuel' hCur d) c bound = 0 := by
                      apply (heapIncoming_eq_zero_iff _ c bound).mpr
                      intro x hx
                      have hOld0 := (heapIncoming_eq_zero_iff hCur c bound).mp h0 x hx
                      cases hLook : dropAddr fuel' hCur d x with
                      | none => simp [cellIncoming, hLook]
                      | some cell =>
                          rcases cell with ⟨rc', v'⟩
                          rcases hStep.2.2.2 x rc' v' hLook with ⟨rc0, hOldX, _⟩
                          simp only [cellIncoming, hLook]
                          simpa [cellIncoming, hOldX] using hOld0
                    exact ihFs (dropAddr fuel' hCur d) hStep.2.1
                      (fun e he => hCF e (by simp [he])) hStep.1 hStepInc0
          simp only [dropAddr, ha, Nat.le_refl, ↓reduceIte]
          exact hMonoInc oldVal.fields (heapRemove h a) hRemRank hChildFuel
            (by simpa using hRem) hIncRem0
        -- By `rc_exact` of `hMid` with `roots`, `hMid c` MUST be `none`!
        rcases dropAddr_preserves_rcExactWith (fuel' + 1) h rank roots [] bound a hRank hFuel hPend with
          ⟨hMidEx, _, _, _⟩
        have hMidCNone : dropAddr (fuel' + 1) h a c = none := by
          have hC := hMidEx.2 c
          have hRootsC0 : countAddr roots c = 0 :=
            (countAddr_eq_zero_iff_not_mem roots c).mpr hcNotRoots
          cases hLook : dropAddr (fuel' + 1) h a c with
          | none => rfl
          | some cell =>
              rcases cell with ⟨rc_c, v_c⟩
              rw [hLook] at hC
              simp only [countAddr, hRootsC0, hIncMid0, Nat.add_zero] at hC
              omega
        rw [hMidEq, hTok]
        simp only [allocReuse, hSameSize, ↓reduceIte, heapSet, hCNeA]
        rw [incFields_at, hMidCNone]

/--
info: 'ZedVerify.PerceusFipReuseSound.drop_spec_preserves_zero_leak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.drop_spec_preserves_zero_leak

/-- Selective field-retention drop-specialization (`dropSpecKeepHead`):
    When updating a uniquely-owned node `(keep :: oldRest)` to `(keep :: newRest)`,
    retains slot 0 (`keep`) directly in-place with ZERO `dup`/`drop` traffic on `keep`,
    drops only `oldRest`, increments only `newRest`, and overwrites in-place! -/
def dropSpecKeepHead (fuel : Nat) (h : Heap) (bound : Nat) (a : Addr)
    (newTag : Nat) (newRest : List FieldVal) : AllocResult :=
  match fuel with
  | 0 => allocFresh h bound newTag newRest
  | fuel' + 1 =>
      match h a with
      | none => allocFresh h bound newTag newRest
      | some (rc, oldVal) =>
          match oldVal.fields with
          | keep :: oldRest =>
              if rc == 1 && newRest.length == oldRest.length then
                let h1 := dropList (dropAddr fuel') h oldRest
                let h2 := incFields h1 newRest
                let h3 := heapSet h2 a (1, { tag := newTag, fields := keep :: newRest })
                { heap := h3, bound := bound, addr := a, freshAllocs := 0 }
              else
                let h1 := dropAddr (fuel' + 1) h a
                allocFresh h1 bound newTag (keep :: newRest)
          | [] => allocFresh h bound newTag newRest

/-- **Theorem 12 (`drop_spec_keep_field_preserves_rc_exact`)**:
    Selective field-retention drop-specialization on a uniquely owned node
    `oldVal.fields = keep :: oldRest` updated to `keep :: newRest` (even when `keep = .ptr k`
    is uniquely owned by `a` and NOT in `roots`!):
    1. Performs `0` fresh heap allocations (`freshAllocs = 0`) and reuses `a`,
    2. Preserves `rc_exact` and `acyclicHeap`,
    3. Keeps a uniquely owned retained child `k` (`rc(k) = 1`, `k ∉ ptrFields newRest`)
       at `rc(k) = 1` with zero refcount churn (never bumped to `2` or freed!). -/
theorem drop_spec_keep_field_preserves_rc_exact
    (fuel : Nat) (h : Heap) (rank : Addr → Nat) (a : Addr)
    (oldTag : Nat) (keep : FieldVal) (oldRest : List FieldVal)
    (roots : List Addr) (bound : Nat) (newTag : Nat) (newRest : List FieldVal)
    (hRank : hasRank h rank)
    (hFuel : rank a < fuel)
    (hExact : rc_exact h (a :: roots) bound)
    (ha : h a = some (1, { tag := oldTag, fields := keep :: oldRest }))
    (hSameSize : newRest.length = oldRest.length)
    (hNewLive : ∀ c, c ∈ ptrFields newRest → c ∈ roots) :
    let res := dropSpecKeepHead fuel h bound a newTag newRest
    res.addr = a ∧
    res.freshAllocs = 0 ∧
    rc_exact res.heap (a :: roots) bound ∧
    acyclicHeap res.heap ∧
    (∀ k v_k, keep = .ptr k → h k = some (1, v_k) → k ∉ ptrFields newRest →
      res.heap k = some (1, v_k)) := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
      have hALt : a < bound := by
        cases Nat.lt_or_ge a bound with
        | inl hlt => exact hlt
        | inr hge =>
            have hNone := hExact.1 a hge
            rw [hNone] at ha
            cases ha
      have hPend := rcExact_cons_to_pending h a roots bound hExact
      have hRem := rcExactWith_step_remove h rank roots [] bound a
        { tag := oldTag, fields := keep :: oldRest } hRank hPend ha
      have hRemRank := hasRank_heapRemove h rank a hRank
      -- Shift `ptrFields [keep]` from `pending` into virtual `roots` (`roots' = ptrFields [keep] ++ roots`):
      have hShift :
          rcExactWith (heapRemove h a) (ptrFields [keep] ++ roots) (ptrFields oldRest) bound := by
        rcases hRem with ⟨hB, hM⟩
        refine ⟨hB, fun x => ?_⟩
        have hX := hM x
        have hSplitPtr : ptrFields (keep :: oldRest) = ptrFields [keep] ++ ptrFields oldRest := by
          cases keep <;> rfl
        rw [hSplitPtr, List.append_nil, countAddr_append] at hX
        rw [countAddr_append]
        cases hLook : heapRemove h a x with
        | none => rw [hLook] at hX; omega
        | some cell =>
            rcases cell with ⟨rc_x, v_x⟩
            rw [hLook] at hX
            exact ⟨by omega, hX.2⟩
      have hChildFuel : ∀ c, c ∈ ptrFields oldRest → rank c < fuel' := by
        intro c hc
        have hMem : FieldVal.ptr c ∈ keep :: oldRest :=
          List.mem_cons_of_mem keep ((mem_ptrFields_iff oldRest c).mp hc)
        have hLt := hRank a 1 { tag := oldTag, fields := keep :: oldRest } c ha hMem
        omega
      -- Run `dropList` on `heapRemove h a` AND show frame equality with `dropList` on `h` for `x ≠ a`:
      have hDropAndFrame :
          ∀ (fs : List FieldVal) (k1 k2 : Heap),
            (∀ x, x ≠ a → k1 x = k2 x) →
            k2 a = none →
            hasRank k2 rank →
            (∀ c, c ∈ ptrFields fs → rank c < fuel') →
            rcExactWith k2 (ptrFields [keep] ++ roots) (ptrFields fs) bound →
            rcExactWith (dropList (dropAddr fuel') k2 fs) (ptrFields [keep] ++ roots) [] bound ∧
            hasRank (dropList (dropAddr fuel') k2 fs) rank ∧
            dropList (dropAddr fuel') k2 fs a = none ∧
            (∀ x, x ≠ a →
              dropList (dropAddr fuel') k1 fs x = dropList (dropAddr fuel') k2 fs x) := by
        intro fs
        induction fs with
        | nil =>
            intro k1 k2 hAg hAN hRk _ hEx
            exact ⟨hEx, hRk, hAN, hAg⟩
        | cons f fs' ihFs =>
            intro k1 k2 hAg hAN hRk hCF hEx
            cases f with
            | scalar _ => exact ihFs k1 k2 hAg hAN hRk hCF hEx
            | ptr c =>
                simp only [dropList, ptrFields] at hCF hEx ⊢
                have hStepEx := dropAddr_preserves_rcExactWith fuel' k2 rank
                  (ptrFields [keep] ++ roots) (ptrFields fs') bound c hRk (hCF c (by simp)) hEx
                have hStepF := dropAddr_heapSet_unreferenced_frame fuel' k1 k2 rank
                  (ptrFields [keep] ++ roots) (ptrFields fs') bound a c hAg hAN hRk (hCF c (by simp)) hEx
                exact ihFs (dropAddr fuel' k1 c) (dropAddr fuel' k2 c)
                  hStepF.1 (hStepEx.2.2.1 a hAN) hStepEx.2.1
                  (fun d hd => hCF d (by simp [hd])) hStepEx.1
      rcases hDropAndFrame oldRest h (heapRemove h a)
        (fun x hx => by simp [heapRemove, hx]) (by simp [heapRemove]) hRemRank hChildFuel hShift with
        ⟨hMidEx, hMidRk, hMidANone, hMidAgree⟩
      let hMid2 := dropList (dropAddr fuel') (heapRemove h a) oldRest
      let hMid1 := dropList (dropAddr fuel') h oldRest
      -- Show final heap equals `heapSet (incFields hMid2 newRest) a (1, {tag := newTag, fields := keep :: newRest})`:
      have hFinalEq :
          heapSet (incFields hMid1 newRest) a (1, { tag := newTag, fields := keep :: newRest }) =
          heapSet (incFields hMid2 newRest) a (1, { tag := newTag, fields := keep :: newRest }) := by
        funext x
        by_cases hX : x = a
        · simp [heapSet, hX]
        · simp only [heapSet, hX, ↓reduceIte]
          rw [incFields_at, incFields_at]
          simp only [hMid1, hMid2, hMidAgree x hX]
      -- Now prove `rc_exact` and `acyclicHeap` on `heapSet (incFields hMid2 newRest) a (...)`:
      have hANotVirtual : a ∉ ptrFields [keep] ++ roots := by
        have hMidA := hMidEx.2 a
        rw [hMidANone] at hMidA
        simp only [countAddr, Nat.add_zero] at hMidA
        exact (countAddr_eq_zero_iff_not_mem (ptrFields [keep] ++ roots) a).mp (by omega)
      have hMidANoInc : heapIncoming hMid2 a bound = 0 := by
        have hMidA := hMidEx.2 a
        rw [hMidANone] at hMidA
        simp only [countAddr, Nat.add_zero] at hMidA
        simp only [hMid2]
        omega
      have hANotNewRest : a ∉ ptrFields newRest := by
        intro hm
        exact hANotVirtual (List.mem_append_right _ (hNewLive a hm))
      have hInc2ANone : incFields hMid2 newRest a = none := by
        rw [incFields_at]
        simp only [hMid2, hMidANone]
      have hResExact :
          rc_exact (heapSet (incFields hMid2 newRest) a (1, { tag := newTag, fields := keep :: newRest }))
            (a :: roots) bound := by
        rcases hMidEx with ⟨hMidB, hMidM⟩
        constructor
        · intro x hx
          have hne : x ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hALt hx)
          simp only [heapSet, hne, ↓reduceIte]
          exact incFields_bounded hMid2 newRest bound hMidB x hx
        · intro x
          have hIncSet := heapIncoming_heapSet_from_none (incFields hMid2 newRest) a 1
            { tag := newTag, fields := keep :: newRest } x bound hALt hInc2ANone
          rw [hIncSet, incFields_heapIncoming]
          have hSplitNew :
              countFieldPtr (keep :: newRest) x =
              countAddr (ptrFields [keep]) x + countFieldPtr newRest x := by
            cases keep with
            | scalar _ => simp [countFieldPtr, ptrFields, countAddr]
            | ptr k => simp [countFieldPtr, ptrFields, countAddr]
          rw [hSplitNew]
          have hOld := hMidM x
          rw [countAddr_append] at hOld
          simp only [countAddr, Nat.add_zero] at hOld
          by_cases hX : x = a
          · subst hX
            simp only [heapSet, ↓reduceIte, countAddr, Nat.add_zero]
            have hKeep0 : countAddr (ptrFields [keep]) x = 0 := by
              apply (countAddr_eq_zero_iff_not_mem _ x).mpr
              intro hm; exact hANotVirtual (List.mem_append_left _ hm)
            have hNew0 : countFieldPtr newRest x = 0 :=
              (countAddr_eq_zero_iff_not_mem _ x).mpr hANotNewRest
            have hRoots0 : countAddr roots x = 0 := by
              apply (countAddr_eq_zero_iff_not_mem _ x).mpr
              intro hm; exact hANotVirtual (List.mem_append_right _ hm)
            omega
          · simp only [heapSet, hX, ↓reduceIte]
            rw [incFields_at]
            have hNe : a ≠ x := Ne.symm hX
            simp only [countAddr, hNe, ↓reduceIte, Nat.zero_add, Nat.add_zero]
            cases hLook : hMid2 x with
            | none =>
                simp only [hMid2] at hLook ⊢
                rw [hLook] at hOld
                have hNew0 : countFieldPtr newRest x = 0 := by
                  apply (countAddr_eq_zero_iff_not_mem _ x).mpr
                  intro hm
                  have hInR := hNewLive x hm
                  have hPos := (countAddr_pos_iff_mem roots x).mpr hInR
                  omega
                omega
            | some cell =>
                rcases cell with ⟨rc_x, v_x⟩
                simp only [hMid2] at hLook ⊢
                rw [hLook] at hOld
                exact ⟨by omega, by omega⟩
      have hResAcyc :
          acyclicHeap (heapSet (incFields hMid2 newRest) a (1, { tag := newTag, fields := keep :: newRest })) := by
        have hNoDangMid := (rc_exact_no_dangling hMid2 (ptrFields [keep] ++ roots) bound hMidEx).1
        have hChildrenOk : ∀ c, FieldVal.ptr c ∈ keep :: newRest → c < bound ∧ c ≠ a := by
          intro c hc
          have hMemV : c ∈ ptrFields [keep] ++ roots := by
            rcases List.mem_cons.mp hc with hEq | hInRest
            · cases keep with
              | scalar _ => cases hEq
              | ptr k =>
                  cases hEq
                  exact List.mem_append_left _ (by simp [ptrFields])
            · exact List.mem_append_right _ (hNewLive c ((mem_ptrFields_iff newRest c).mpr hInRest))
          have ⟨_, _, _, _, hCLt⟩ := hNoDangMid c hMemV
          exact ⟨hCLt, fun hEq => hANotVirtual (hEq ▸ hMemV)⟩
        exact ⟨_, hasRank_heapSet_unreferenced (incFields hMid2 newRest) rank bound a 1
          { tag := newTag, fields := keep :: newRest }
          (incFields_bounded hMid2 newRest bound hMidEx.1)
          (incFields_hasRank hMid2 newRest rank hMidRk)
          (by rw [incFields_heapIncoming]; exact hMidANoInc)
          hChildrenOk⟩
      -- Prove retained unique child `k` keeps `rc = 1` and exact value `v_k`!
      have hKeepUnique :
          ∀ k v_k, keep = .ptr k → h k = some (1, v_k) → k ∉ ptrFields newRest →
            heapSet (incFields hMid2 newRest) a (1, { tag := newTag, fields := keep :: newRest }) k =
              some (1, v_k) := by
        intro k v_k hKeepEq hk hkNotNew
        subst hKeepEq
        have hKNeA : k ≠ a := by
          intro hEq; subst hEq
          have hLt := hRank k 1 { tag := oldTag, fields := .ptr k :: oldRest } k ha (by simp)
          omega
        -- In `h`, `k` had `rc = 1`, and `a` pointed to `k` once in slot 0, so `k ∉ roots`,
        -- `k ∉ ptrFields oldRest`, and `heapIncoming (heapRemove h a) k bound = 0`!
        have hKExact := hExact.2 k
        rw [hk] at hKExact
        have hCellA : 1 ≤ cellIncoming h a k := by
          simp only [cellIncoming, ha, countFieldPtr, ptrFields, countAddr, ↓reduceIte]
          omega
        have hIncA := cellIncoming_le_heapIncoming h a k bound hALt
        have hIncRem := heapIncoming_heapRemove h a 1 { tag := oldTag, fields := .ptr k :: oldRest } k bound hALt ha
        simp only [countFieldPtr, ptrFields, countAddr, ↓reduceIte] at hIncRem
        have hRootsK0 : countAddr roots k = 0 := by
          simp only [countAddr, Ne.symm hKNeA, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hKExact
          omega
        have hIncRemK0 : heapIncoming (heapRemove h a) k bound = 0 := by
          simp only [countAddr, Ne.symm hKNeA, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hKExact
          omega
        -- In `hMid2`, `k ∈ ptrFields [.ptr k] ++ roots`, so `hMid2 k` is live (`some (rc_m, v_m)`),
        -- AND `hMid2` only decreased RCs from `heapRemove h a` (where `k` had `(1, v_k)`),
        -- so `rc_m ≤ 1` and `rc_m ≥ 1`, hence `rc_m = 1` and `v_m = v_k`!
        have hSubMid :
            ∀ (fs : List FieldVal) (hCur : Heap),
              hasRank hCur rank →
              (∀ d, d ∈ ptrFields fs → rank d < fuel') →
              rcExactWith hCur (ptrFields [.ptr k] ++ roots) (ptrFields fs) bound →
              ∀ rc' v', dropList (dropAddr fuel') hCur fs k = some (rc', v') →
                ∃ rc0, hCur k = some (rc0, v') ∧ rc' ≤ rc0 := by
          intro fs
          induction fs with
          | nil => intro _ _ _ _ rc' _ h0; exact ⟨rc', h0, Nat.le_refl _⟩
          | cons f fs' ihFs =>
              intro hCur hCurRk hCF hCurEx rc' v' hLook
              cases f with
              | scalar _ => exact ihFs hCur hCurRk hCF hCurEx rc' v' hLook
              | ptr d =>
                  simp only [dropList, ptrFields] at hCF hCurEx hLook
                  have hStep := dropAddr_preserves_rcExactWith fuel' hCur rank
                    (ptrFields [.ptr k] ++ roots) (ptrFields fs') bound d hCurRk (hCF d (by simp)) hCurEx
                  rcases ihFs (dropAddr fuel' hCur d) hStep.2.1
                    (fun e he => hCF e (by simp [he])) hStep.1 rc' v' hLook with ⟨rc1, h1, hLe1⟩
                  rcases hStep.2.2.2 k rc1 v' h1 with ⟨rc0, h0, hLe0⟩
                  exact ⟨rc0, h0, Nat.le_trans hLe1 hLe0⟩
        have hMidKLive := (rc_exact_no_dangling hMid2 (ptrFields [.ptr k] ++ roots) bound hMidEx).1 k
          (List.mem_append_left _ (by simp [ptrFields]))
        rcases hMidKLive with ⟨rc_m, v_m, hMidK, hRcGe1, _⟩
        rcases hSubMid oldRest (heapRemove h a) hRemRank hChildFuel hShift rc_m v_m hMidK with
          ⟨rc0, hRemK, hLe0⟩
        simp only [heapRemove, hKNeA, ↓reduceIte, hk, Option.some.injEq, Prod.mk.injEq] at hRemK
        rcases hRemK with ⟨rfl, rfl⟩
        have hRcEq1 : rc_m = 1 := by omega
        subst hRcEq1
        have hCntNew0 : countFieldPtr newRest k = 0 :=
          (countAddr_eq_zero_iff_not_mem (ptrFields newRest) k).mpr hkNotNew
        simp only [heapSet, hKNeA, ↓reduceIte]
        rw [incFields_at]
        simp only [hMidK, hCntNew0, Nat.add_zero]
      dsimp only [dropSpecKeepHead]
      simp only [ha, hSameSize, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rw [hFinalEq]
      exact ⟨trivial, trivial, hResExact, hResAcyc, hKeepUnique⟩

/--
info: 'ZedVerify.PerceusFipReuseSound.drop_spec_keep_field_preserves_rc_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.drop_spec_keep_field_preserves_rc_exact


/-! ============================================================================
    Section 4: FP² `@inPlace` Contract Preservation & Composition
    ============================================================================ -/

/-- Instrumented runtime state for FP² (`@inPlace`) zero-allocation & peak-heap contracts. -/
structure FipState where
  heap        : Heap
  roots       : List Addr
  bound       : Nat
  freshAllocs : Nat
  peakLive    : Nat

/-- Well-formed FIP state: exact RC, acyclic heap, and `liveCount ≤ peakLive`. -/
def FipState.wellFormed (st : FipState) : Prop :=
  rc_exact st.heap st.roots st.bound ∧
  acyclicHeap st.heap ∧
  liveCount st.heap st.bound ≤ st.peakLive

/-- Construct an initial FIP state with `freshAllocs = 0` and `peakLive = liveCount h bound`. -/
def initFipState (h : Heap) (roots : List Addr) (bound : Nat) : FipState :=
  { heap := h
    roots := roots
    bound := bound
    freshAllocs := 0
    peakLive := liveCount h bound }

/-- FP² `@inPlace` (FIP) net-zero-allocation contract for a state transformer `f`:
    from any well-formed state `st`, `f` preserves well-formedness, performs `0` fresh
    allocations, causes `0` address-space growth, never increases live heap size, and
    keeps peak heap size bounded by `st.peakLive`. -/
def IsFipFn (f : FipState → FipState) : Prop :=
  ∀ st : FipState, st.wellFormed →
    (f st).wellFormed ∧
    (f st).freshAllocs = st.freshAllocs ∧
    (f st).bound = st.bound ∧
    liveCount (f st).heap (f st).bound ≤ liveCount st.heap st.bound ∧
    (f st).peakLive ≤ st.peakLive

/-- Concrete FIP primitive step: inspects the head root `a`; if `rc(a) == 1`, same arity,
    and all `newFields` pointers reside in surviving `roots`, executes `dropReuse` + `allocReuse`
    tracking the intermediate peak live count across both micro-steps; otherwise performs a no-op. -/
def fipReuseStep (fuel newTag : Nat) (newFields : List FieldVal) (st : FipState) : FipState :=
  match st.roots with
  | [] => st
  | a :: rest =>
      match st.heap a with
      | some (rc, oldVal) =>
          if rc == 1 && newFields.length == oldVal.fields.length &&
             (ptrFields newFields).all (fun c => rest.contains c) then
            let (hMid, tok) := dropReuse fuel st.heap a
            let peak1 := max st.peakLive (liveCount hMid st.bound)
            let res := allocReuse hMid st.bound tok newTag newFields
            let peak2 := max peak1 (liveCount res.heap res.bound)
            { heap := res.heap
              roots := res.addr :: rest
              bound := res.bound
              freshAllocs := st.freshAllocs + res.freshAllocs
              peakLive := peak2 }
          else st
      | none => st

/-- **Theorem 13 (`fip_reuse_step_is_fip`)**:
    When `fuel` exceeds the maximum rank of live objects (so recursive drops complete),
    `fipReuseStep` satisfies the full FP² `@inPlace` (`IsFipFn`) contract:
    0 fresh allocations, preserved `rc_exact` & `acyclicHeap`, and intermediate peak live
    count between `dropReuse` and `allocReuse` NEVER exceeds `st.peakLive`! -/
theorem fip_reuse_step_is_fip (fuel newTag : Nat) (newFields : List FieldVal)
    (st : FipState) (hWf : st.wellFormed)
    (hRankFuel : ∃ rank, hasRank st.heap rank ∧ ∀ a, a < st.bound → rank a < fuel) :
    let st' := fipReuseStep fuel newTag newFields st
    st'.wellFormed ∧
    st'.freshAllocs = st.freshAllocs ∧
    st'.bound = st.bound ∧
    liveCount st'.heap st'.bound ≤ liveCount st.heap st.bound ∧
    st'.peakLive ≤ st.peakLive := by
  rcases hWf with ⟨hExact, hAcyc, hPeak⟩
  rcases hRankFuel with ⟨rank, hRank, hFuelAll⟩
  dsimp only [fipReuseStep]
  cases hRoots : st.roots with
  | nil =>
      exact ⟨⟨hExact, hAcyc, hPeak⟩, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | cons a rest =>
      dsimp only
      rw [hRoots] at hExact
      cases ha : st.heap a with
      | none =>
          dsimp only
          exact ⟨⟨by rw [hRoots]; exact hExact, hAcyc, hPeak⟩, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
      | some cell =>
          dsimp only
          rcases cell with ⟨rc, oldVal⟩
          by_cases hCond :
              (rc == 1 && newFields.length == oldVal.fields.length &&
               (ptrFields newFields).all (fun c => rest.contains c)) = true
          · simp only [hCond, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at hCond
            rcases hCond with ⟨⟨rfl, hArity⟩, hNewLive⟩
            have hALt : a < st.bound := by
              cases Nat.lt_or_ge a st.bound with
              | inl hlt => exact hlt
              | inr hge =>
                  have hNone := hExact.1 a hge
                  rw [hNone] at ha
                  cases ha
            have hFuelA : rank a < fuel := hFuelAll a hALt
            have hReuse := reuse_in_place_preserves_exact_rc fuel st.heap rank a oldVal rest
              st.bound newTag newFields hRank hFuelA hExact ha hArity hNewLive
            have hZero := reuse_zero_net_alloc fuel st.heap rank a oldVal rest
              st.bound newTag newFields hRank hFuelA hExact ha hArity hNewLive
            have hDrop := drop_addr_preserves_rc_exact_and_acyclic fuel st.heap rank a rest
              st.bound hRank hFuelA hExact
            have hMidEq : (dropReuse fuel st.heap a).1 = dropAddr fuel st.heap a :=
              dropReuse_fst_eq_dropAddr fuel st.heap a
            have hMidLe : liveCount (dropReuse fuel st.heap a).1 st.bound ≤ liveCount st.heap st.bound := by
              rw [hMidEq]; exact hDrop.2.2
            dsimp only at hReuse hZero
            have hBoundEq : (allocReuse (dropReuse fuel st.heap a).1 st.bound
                (dropReuse fuel st.heap a).2 newTag newFields).bound = st.bound := hZero.2.2.1
            have hFresh0 : (allocReuse (dropReuse fuel st.heap a).1 st.bound
                (dropReuse fuel st.heap a).2 newTag newFields).freshAllocs = 0 := hZero.1
            have hLiveLe : liveCount (allocReuse (dropReuse fuel st.heap a).1 st.bound
                (dropReuse fuel st.heap a).2 newTag newFields).heap st.bound ≤
                liveCount st.heap st.bound := hZero.2.2.2.2.1
            refine ⟨⟨hReuse.2.2.1, hReuse.2.2.2.1, Nat.le_max_right _ _⟩, ?_, hBoundEq, ?_, ?_⟩
            · simp [hFresh0]
            · rw [hBoundEq]; exact hLiveLe
            · rw [hBoundEq]
              omega
          · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
            exact ⟨⟨by rw [hRoots]; exact hExact, hAcyc, hPeak⟩, trivial, trivial, Nat.le_refl _, Nat.le_refl _⟩

/--
info: 'ZedVerify.PerceusFipReuseSound.fip_reuse_step_is_fip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.fip_reuse_step_is_fip

/-- **Theorem 14 (`fip_composition_zero_alloc`)**:
    Composing any two net-zero-allocation FIP functions `f` and `g` yields a
    net-zero-allocation FIP function `g ∘ f` with:
    1. `IsFipFn (fun st => g (f st))`,
    2. Starting from `st0 = initFipState h roots bound` (`initial_heap_size = liveCount h bound`):
       - `0` net fresh allocations (`freshAllocs = 0`),
       - `rc_exact` and `acyclicHeap` preserved,
       - final live heap size `≤ initial_heap_size`,
       - **bounded peak heap size `≤ initial_heap_size`** (`peakLive ≤ liveCount h bound`). -/
theorem fip_composition_zero_alloc (f g : FipState → FipState)
    (hf : IsFipFn f) (hg : IsFipFn g) :
    IsFipFn (fun st => g (f st)) ∧
    (∀ h roots bound,
      rc_exact h roots bound →
      acyclicHeap h →
      let st0 := initFipState h roots bound
      let stFin := g (f st0)
      rc_exact stFin.heap stFin.roots stFin.bound ∧
      acyclicHeap stFin.heap ∧
      stFin.freshAllocs = 0 ∧
      stFin.bound = bound ∧
      liveCount stFin.heap stFin.bound ≤ liveCount h bound ∧
      stFin.peakLive ≤ liveCount h bound) := by
  have hComp : IsFipFn (fun st => g (f st)) := by
    intro st hWf
    rcases hf st hWf with ⟨hWf1, hAlloc1, hBound1, hLive1, hPeak1⟩
    rcases hg (f st) hWf1 with ⟨hWf2, hAlloc2, hBound2, hLive2, hPeak2⟩
    refine ⟨hWf2, ?_, ?_, ?_, ?_⟩
    · rw [hAlloc2, hAlloc1]
    · rw [hBound2, hBound1]
    · exact Nat.le_trans hLive2 hLive1
    · exact Nat.le_trans hPeak2 hPeak1
  refine ⟨hComp, ?_⟩
  intro h roots bound hExact hAcyc
  have hWf0 : (initFipState h roots bound).wellFormed :=
    ⟨hExact, hAcyc, Nat.le_refl _⟩
  rcases hComp (initFipState h roots bound) hWf0 with
    ⟨⟨hExFin, hAcFin, _⟩, hAllocFin, hBoundFin, hLiveFin, hPeakFin⟩
  exact ⟨hExFin, hAcFin, hAllocFin, hBoundFin, hLiveFin, hPeakFin⟩

/--
info: 'ZedVerify.PerceusFipReuseSound.fip_composition_zero_alloc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.fip_composition_zero_alloc

/-- Sequential pipeline composition of a list of FIP functions. -/
def runFipPipeline : List (FipState → FipState) → FipState → FipState
  | [], st => st
  | f :: fs, st => runFipPipeline fs (f st)

/-- `n`-iteration `@inPlace` loop of a FIP body `f`. -/
def fipIterate (f : FipState → FipState) : Nat → FipState → FipState
  | 0, st => st
  | n + 1, st => fipIterate f n (f st)

/-- **Theorem 15 (`fip_pipeline_and_iter_zero_alloc`)**:
    Both arbitrary-length pipelines `runFipPipeline fs` of FIP functions and arbitrary
    `n`-iteration `@inPlace` loops `fipIterate f n` satisfy `IsFipFn` (0 net allocations,
    preserved `rc_exact` & `acyclicHeap`, and peak heap size bounded by `initial_heap_size`). -/
theorem fip_pipeline_and_iter_zero_alloc :
    (∀ fs : List (FipState → FipState), (∀ f ∈ fs, IsFipFn f) → IsFipFn (runFipPipeline fs)) ∧
    (∀ (f : FipState → FipState) (n : Nat), IsFipFn f → IsFipFn (fipIterate f n)) := by
  constructor
  · intro fs hAll
    induction fs with
    | nil =>
        intro st hWf
        exact ⟨hWf, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
    | cons f rest ih =>
        have hf : IsFipFn f := hAll f (by simp)
        have hRest : IsFipFn (runFipPipeline rest) := ih (fun g hg => hAll g (by simp [hg]))
        exact (fip_composition_zero_alloc f (runFipPipeline rest) hf hRest).1
  · intro f n hf
    induction n with
    | zero =>
        intro st hWf
        exact ⟨hWf, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
    | succ k ih =>
        exact (fip_composition_zero_alloc f (fipIterate f k) hf ih).1

/--
info: 'ZedVerify.PerceusFipReuseSound.fip_pipeline_and_iter_zero_alloc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.fip_pipeline_and_iter_zero_alloc


/-! ============================================================================
    Section 5: Arena Uniqueness for Cyclic & Union-Find Graphs
    ============================================================================ -/

/-- Node inside an array-backed index arena (models Union-Find parent indices and
    general cyclic directed graph edges using bounded `Nat` indices instead of RC pointers). -/
structure ArenaNode where
  parent  : Nat
  payload : Int
  deriving DecidableEq, Repr

/-- Array-backed index arena with explicit RC header and allocation counter. -/
structure IndexArena where
  nodes      : Array ArenaNode
  rc         : Nat
  allocCount : Nat
  deriving DecidableEq, Repr

/-- Index-safety well-formedness: EVERY node's `parent`/edge index is strictly `< nodes.size`. -/
def ArenaWf (a : IndexArena) : Prop :=
  ∀ i (hi : i < a.nodes.size), (a.nodes[i]'hi).parent < a.nodes.size

/-- Serialize an arena's node array into pure `.scalar` `FieldVal` words for storage
    as a single flat object in the Perceus `Heap` (ZERO `.ptr` RC edges!). -/
def arenaToFields : List ArenaNode → List FieldVal
  | [] => []
  | n :: ns => .scalar (Int.ofNat n.parent) :: .scalar n.payload :: arenaToFields ns

/-- Perceus heap `Val` encoding of an `IndexArena`. -/
def arenaToVal (tag : Nat) (a : IndexArena) : Val :=
  { tag := tag, fields := arenaToFields a.nodes.toList }

/-- Checked read of node `idx` from an `IndexArena`. -/
def arenaGet (a : IndexArena) (idx : Nat) : Option ArenaNode :=
  a.nodes[idx]?

/-- In-place parent/edge update on an `IndexArena`:
    - When `rc == 1` (unique owner): updates `nodes[idx]` in place (`0` allocations).
    - When `rc ≠ 1` (shared owner): COW-clones the array (`+1` allocation). -/
def arenaSetParent (a : IndexArena) (idx newParent : Nat) : IndexArena :=
  if a.rc == 1 then
    if h : idx < a.nodes.size then
      let old := a.nodes[idx]'h
      { a with nodes := a.nodes.set idx { old with parent := newParent } h }
    else a
  else
    if h : idx < a.nodes.size then
      let old := a.nodes[idx]'h
      { nodes := a.nodes.set idx { old with parent := newParent } h
        rc := 1
        allocCount := a.allocCount + 1 }
    else a

/-- Update the arena's backing heap slot in place inside the Perceus `Heap`. -/
def heapUpdateArena (h : Heap) (arenaAddr tag : Addr) (a' : IndexArena) : Heap :=
  heapSet h arenaAddr (1, arenaToVal tag a')

/-- Fuel-bounded Union-Find root lookup (`find`) following integer `parent` indices. -/
def ufFind (fuel : Nat) (a : IndexArena) (idx : Nat) : Nat :=
  match fuel with
  | 0 => idx
  | fuel' + 1 =>
      match a.nodes[idx]? with
      | none => idx
      | some node =>
          if node.parent == idx then idx
          else ufFind fuel' a node.parent

/-- Union-Find `union(u, v)` on an `IndexArena`: links `find(u)`'s parent to `find(v)`. -/
def ufUnion (fuel : Nat) (a : IndexArena) (u v : Nat) : IndexArena :=
  let ru := ufFind fuel a u
  let rv := ufFind fuel a v
  arenaSetParent a ru rv

private theorem arenaToFields_no_ptrs (ns : List ArenaNode) (x : Addr) :
    FieldVal.ptr x ∉ arenaToFields ns := by
  induction ns with
  | nil => simp [arenaToFields]
  | cons n rest ih =>
      simp only [arenaToFields, List.mem_cons, reduceCtorEq, false_or]
      exact ih

private theorem arenaToFields_ptrFields_nil (ns : List ArenaNode) :
    ptrFields (arenaToFields ns) = [] := by
  induction ns with
  | nil => rfl
  | cons n rest ih => simp [arenaToFields, ptrFields, ih]

private theorem arenaToVal_countFieldPtr_zero (tag : Nat) (a : IndexArena) (x : Addr) :
    countFieldPtr (arenaToVal tag a).fields x = 0 := by
  simp [arenaToVal, countFieldPtr, arenaToFields_ptrFields_nil, countAddr]

private theorem arenaSetParent_unique_props (a : IndexArena) (idx newParent : Nat)
    (hWf : ArenaWf a) (hRc1 : a.rc = 1)
    (hIdx : idx < a.nodes.size) (hPar : newParent < a.nodes.size) :
    let a' := arenaSetParent a idx newParent
    a'.rc = 1 ∧
    a'.allocCount = a.allocCount ∧
    a'.nodes.size = a.nodes.size ∧
    ArenaWf a' ∧
    arenaGet a' idx = some { (a.nodes[idx]'hIdx) with parent := newParent } := by
  have hEq : arenaSetParent a idx newParent =
      { a with nodes := a.nodes.set idx { (a.nodes[idx]'hIdx) with parent := newParent } hIdx } := by
    simp [arenaSetParent, hRc1, hIdx]
  dsimp only
  rw [hEq]
  refine ⟨hRc1, rfl, by simp, ?_, ?_⟩
  · intro i hi
    simp only [Array.size_set] at hi ⊢
    by_cases hIEq : i = idx
    · subst hIEq
      simp [Array.getElem_set_self, hPar]
    · simp only [Array.getElem_set_ne hIdx hi (Ne.symm hIEq)]
      exact hWf i hi
  · unfold arenaGet
    have hIdx' : idx < (a.nodes.set idx { (a.nodes[idx]'hIdx) with parent := newParent } hIdx).size := by
      simpa using hIdx
    rw [getElem?_pos _ idx hIdx']
    simp [Array.getElem_set_self]

/-- **Theorem 16 (`arena_index_safety`)**:
    An array-backed index arena (`idx < len`, `ArenaWf a`) with unique owner (`rc == 1`)
    stored at `arenaAddr` in an acyclic `rc_exact` Perceus heap updates in place via
    `arenaSetParent` with:
    1. `0` fresh heap allocations (`a'.allocCount = a.allocCount`),
    2. Preserved unique ownership (`a'.rc = 1`) and array length (`a'.nodes.size = a.nodes.size`),
    3. Preserved index-bounds invariant `ArenaWf a'` and zero out-of-bounds accesses
       (reads at `idx` and every valid index `< len` always return `some`, never `none`),
    4. Exact RC well-formedness (`rc_exact h' (arenaAddr :: roots) bound`) and unchanged `liveCount`,
    5. **ZERO cycles in the RC heap graph** (`acyclicHeap h'`, even when `newParent = idx` or
       when the update introduces a logical graph cycle!). -/
theorem arena_index_safety
    (h : Heap) (roots : List Addr) (bound arenaAddr tag : Nat)
    (a : IndexArena) (idx newParent : Nat)
    (hExact : rc_exact h (arenaAddr :: roots) bound)
    (hAcyc : acyclicHeap h)
    (hArenaCell : h arenaAddr = some (1, arenaToVal tag a))
    (hWf : ArenaWf a)
    (hRc1 : a.rc = 1)
    (hIdx : idx < a.nodes.size)
    (hPar : newParent < a.nodes.size) :
    let a' := arenaSetParent a idx newParent
    let h' := heapUpdateArena h arenaAddr tag a'
    a'.allocCount = a.allocCount ∧
    a'.rc = 1 ∧
    a'.nodes.size = a.nodes.size ∧
    ArenaWf a' ∧
    arenaGet a' idx = some { (a.nodes[idx]'hIdx) with parent := newParent } ∧
    (∀ j, j < a'.nodes.size → arenaGet a' j ≠ none) ∧
    rc_exact h' (arenaAddr :: roots) bound ∧
    acyclicHeap h' ∧
    liveCount h' bound = liveCount h bound := by
  rcases arenaSetParent_unique_props a idx newParent hWf hRc1 hIdx hPar with
    ⟨hRc', hAlloc', hSize', hWf', hGetIdx⟩
  let a' := arenaSetParent a idx newParent
  let h' := heapUpdateArena h arenaAddr tag a'
  have hALt : arenaAddr < bound := by
    cases Nat.lt_or_ge arenaAddr bound with
    | inl hlt => exact hlt
    | inr hge =>
        have hNone := hExact.1 arenaAddr hge
        rw [hNone] at hArenaCell
        cases hArenaCell
  -- Both `arenaToVal tag a` and `arenaToVal tag a'` have ZERO RC pointers, so
  -- `heapIncoming h' x bound = heapIncoming h x bound` for EVERY `x : Addr`!
  have hIncEq : ∀ x, heapIncoming h' x bound = heapIncoming h x bound := by
    intro x
    have hAux : ∀ k, heapIncoming h' x k = heapIncoming h x k := by
      intro k
      induction k with
      | zero => rfl
      | succ n ih =>
          simp only [heapIncoming, ih]
          congr 1
          unfold cellIncoming h' heapUpdateArena heapSet
          by_cases hEq : n = arenaAddr
          · subst hEq
            simp [hArenaCell, arenaToVal_countFieldPtr_zero]
          · simp [hEq]
    exact hAux bound
  have hExact' : rc_exact h' (arenaAddr :: roots) bound := by
    rcases hExact with ⟨hBound, hMatch⟩
    constructor
    · intro x hx
      have hNe : x ≠ arenaAddr := by omega
      simp [h', heapUpdateArena, heapSet, hNe, hBound x hx]
    · intro x
      rw [hIncEq x]
      have hX := hMatch x
      by_cases hEq : x = arenaAddr
      · subst hEq
        rw [hArenaCell] at hX
        simp only [h', heapUpdateArena, heapSet, ↓reduceIte]
        exact hX
      · simp only [h', heapUpdateArena, heapSet, hEq, ↓reduceIte]
        exact hX
  have hAcyc' : acyclicHeap h' := by
    rcases hAcyc with ⟨rank, hRank⟩
    refine ⟨rank, fun x rc v c hx hc => ?_⟩
    by_cases hEq : x = arenaAddr
    · subst hEq
      simp only [h', heapUpdateArena, heapSet, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hx
      rcases hx with ⟨_, rfl⟩
      exact absurd hc (arenaToFields_no_ptrs a'.nodes.toList c)
    · simp only [h', heapUpdateArena, heapSet, hEq, ↓reduceIte] at hx
      exact hRank x rc v c hx hc
  have hLive' : liveCount h' bound = liveCount h bound :=
    liveCount_heapSet_from_some h arenaAddr (1, arenaToVal tag a) (1, arenaToVal tag a') bound hArenaCell
  refine ⟨hAlloc', hRc', hSize', hWf', hGetIdx, ?_, hExact', hAcyc', hLive'⟩
  intro j hj
  unfold arenaGet
  rw [getElem?_pos _ j hj]
  simp

/--
info: 'ZedVerify.PerceusFipReuseSound.arena_index_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.arena_index_safety

private theorem ufFind_in_bounds (a : IndexArena) (hWf : ArenaWf a) :
    ∀ (fuel idx : Nat), idx < a.nodes.size → ufFind fuel a idx < a.nodes.size
  | 0, idx, hIdx => hIdx
  | fuel' + 1, idx, hIdx => by
      unfold ufFind
      rw [getElem?_pos a.nodes idx hIdx]
      by_cases hSelf : ((a.nodes[idx]'hIdx).parent == idx) = true
      · simp [hSelf, hIdx]
      · simp only [hSelf, Bool.false_eq_true, ↓reduceIte]
        exact ufFind_in_bounds a hWf fuel' (a.nodes[idx]'hIdx).parent (hWf idx hIdx)

/-- **Theorem 17 (`arena_uf_find_and_union_safe`)**:
    Union-Find `ufFind` and `ufUnion` on any well-formed, uniquely owned (`rc == 1`)
    `IndexArena`:
    1. Stay strictly in-bounds (`ufFind fuel a u < len` and `ufFind fuel a v < len`)
       for arbitrary traversal `fuel`, even on cyclic parent arrays (zero OOB!),
    2. `ufUnion` mutates in-place with `0` heap allocations, preserves `rc == 1`,
       preserves array length, and preserves `ArenaWf`. -/
theorem arena_uf_find_and_union_safe (fuel : Nat) (a : IndexArena) (u v : Nat)
    (hWf : ArenaWf a) (hRc1 : a.rc = 1)
    (hu : u < a.nodes.size) (hv : v < a.nodes.size) :
    let ru := ufFind fuel a u
    let rv := ufFind fuel a v
    let a' := ufUnion fuel a u v
    ru < a.nodes.size ∧
    rv < a.nodes.size ∧
    a'.allocCount = a.allocCount ∧
    a'.rc = 1 ∧
    a'.nodes.size = a.nodes.size ∧
    ArenaWf a' := by
  have hRu : ufFind fuel a u < a.nodes.size := ufFind_in_bounds a hWf fuel u hu
  have hRv : ufFind fuel a v < a.nodes.size := ufFind_in_bounds a hWf fuel v hv
  have hUpd := arenaSetParent_unique_props a (ufFind fuel a u) (ufFind fuel a v) hWf hRc1 hRu hRv
  exact ⟨hRu, hRv, hUpd.2.1, hUpd.1, hUpd.2.2.1, hUpd.2.2.2.1⟩

/--
info: 'ZedVerify.PerceusFipReuseSound.arena_uf_find_and_union_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.arena_uf_find_and_union_safe

/-- **Theorem 18 (`arena_cyclic_graph_acyclic_rc`)**:
    Explicit constructive witness proving that a uniquely-owned (`rc == 1`) `IndexArena`
    simultaneously encoding BOTH a logical 2-cycle (`0 → 1 → 0`) AND a Union-Find root
    self-loop (`2 → 2`) is:
    1. Strictly index-safe (`ArenaWf`),
    2. Logically cyclic (`parent[0] = 1 ∧ parent[1] = 0 ∧ parent[2] = 2`),
    3. Strictly `rc_exact` and `acyclicHeap` in the Perceus RC heap (ZERO RC cycles:
       `¬ HeapPathPlus h 0 0`)! -/
theorem arena_cyclic_graph_acyclic_rc :
    let cycArena : IndexArena := {
      nodes := #[
        { parent := 1, payload := 10 },
        { parent := 0, payload := 20 },
        { parent := 2, payload := 30 }
      ]
      rc := 1
      allocCount := 0
    }
    let h : Heap := fun x => if x = 0 then some (1, arenaToVal 7 cycArena) else none
    ArenaWf cycArena ∧
    (cycArena.nodes[0]?.map (·.parent) = some 1 ∧
     cycArena.nodes[1]?.map (·.parent) = some 0 ∧
     cycArena.nodes[2]?.map (·.parent) = some 2) ∧
    rc_exact h [0] 1 ∧
    acyclicHeap h ∧
    ¬ HeapPathPlus h 0 0 := by
  let cycArena : IndexArena := {
    nodes := #[
      { parent := 1, payload := 10 },
      { parent := 0, payload := 20 },
      { parent := 2, payload := 30 }
    ]
    rc := 1
    allocCount := 0
  }
  let h : Heap := fun x => if x = 0 then some (1, arenaToVal 7 cycArena) else none
  have hWf : ArenaWf cycArena := by
    intro i hi
    have hi3 : i < 3 := hi
    match i, hi3 with
    | 0, _ => simp [cycArena]
    | 1, _ => simp [cycArena]
    | 2, _ => simp [cycArena]
  have hAcyc : acyclicHeap h := by
    refine ⟨fun _ => 0, fun a rc v c ha hc => ?_⟩
    by_cases h0 : a = 0
    · subst h0
      simp only [h, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨_, rfl⟩
      exact absurd hc (arenaToFields_no_ptrs cycArena.nodes.toList c)
    · simp [h, h0] at ha
  have hExact : rc_exact h [0] 1 := by
    constructor
    · intro a ha
      have hne : a ≠ 0 := by omega
      simp [h, hne]
    · intro a
      by_cases h0 : a = 0
      · subst h0
        simp [h, countAddr, heapIncoming, cellIncoming, arenaToVal_countFieldPtr_zero]
      · have hNe0 : 0 ≠ a := Ne.symm h0
        simp [h, h0, hNe0, countAddr, heapIncoming, cellIncoming, arenaToVal_countFieldPtr_zero]
  refine ⟨hWf, ⟨rfl, rfl, rfl⟩, hExact, hAcyc, acyclic_heap_no_cycle h hAcyc 0⟩

/--
info: 'ZedVerify.PerceusFipReuseSound.arena_cyclic_graph_acyclic_rc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.arena_cyclic_graph_acyclic_rc


/-! ============================================================================
    Section 6: Fail-Closed Negative Controls
    ============================================================================ -/

/-- Buggy unchecked in-place reuse that omits the `rc == 1` uniqueness guard. -/
def buggyUncheckedReuse (h : Heap) (a : Addr) (newTag : Nat) (newFields : List FieldVal) : Heap :=
  heapSet h a (1, { tag := newTag, fields := newFields })

/-- **Negative Control 1 (`neg_unchecked_reuse_shared_breaks_rc_exact`)**:
    Overwriting a shared heap cell `a = 0` (`rc = 2`, referenced twice in `roots = [0, 0]`)
    in place without checking `rc == 1` violates `rc_exact` (leaving `rc = 1` with 2 live
    root aliases — causing UAF / double-free on the second drop!) and silently corrupts
    the surviving alias's semantic value (`tag 1 → tag 2`). -/
theorem neg_unchecked_reuse_shared_breaks_rc_exact :
    let vOrig : Val := { tag := 1, fields := [.scalar 42] }
    let h0 : Heap := fun x => if x = 0 then some (2, vOrig) else none
    let hBad := buggyUncheckedReuse h0 0 2 [.scalar 99]
    rc_exact h0 [0, 0] 1 ∧
    ¬ rc_exact hBad [0, 0] 1 ∧
    evalField h0 2 (.ptr 0) = some (.ctor 1 [.scalar 42]) ∧
    evalField hBad 2 (.ptr 0) = some (.ctor 2 [.scalar 99]) ∧
    evalField hBad 2 (.ptr 0) ≠ evalField h0 2 (.ptr 0) := by
  let vOrig : Val := { tag := 1, fields := [.scalar 42] }
  let h0 : Heap := fun x => if x = 0 then some (2, vOrig) else none
  let hBad := buggyUncheckedReuse h0 0 2 [.scalar 99]
  have hEx0 : rc_exact h0 [0, 0] 1 := by
    constructor
    · intro a ha
      have hne : a ≠ 0 := by omega
      simp [h0, hne]
    · intro a
      by_cases hA : a = 0
      · subst hA
        simp [h0, vOrig, countAddr, heapIncoming, cellIncoming, countFieldPtr, ptrFields]
      · have hNe : 0 ≠ a := Ne.symm hA
        simp [h0, hA, hNe, vOrig, countAddr, heapIncoming, cellIncoming, countFieldPtr, ptrFields]
  have hNotExBad : ¬ rc_exact hBad [0, 0] 1 := by
    intro hExBad
    have h0Check := hExBad.2 0
    simp only [hBad, buggyUncheckedReuse, heapSet, ↓reduceIte, countAddr, heapIncoming,
               cellIncoming, countFieldPtr, ptrFields] at h0Check
    omega
  have hEv0 : evalField h0 2 (.ptr 0) = some (.ctor 1 [.scalar 42]) := rfl
  have hEvBad : evalField hBad 2 (.ptr 0) = some (.ctor 2 [.scalar 99]) := rfl
  refine ⟨hEx0, hNotExBad, hEv0, hEvBad, ?_⟩
  intro hEq
  rw [hEvBad, hEv0] at hEq
  cases hEq

/--
info: 'ZedVerify.PerceusFipReuseSound.neg_unchecked_reuse_shared_breaks_rc_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.neg_unchecked_reuse_shared_breaks_rc_exact

/-- **Negative Control 2 (`neg_copy_alloc_spikes_peak_heap`)**:
    Unlike FIP in-place reuse (`peakLive ≤ initial_heap_size`), standard `allocFresh` + `dropAddr`
    spikes the intermediate live heap count strictly ABOVE `initial_heap_size` (`L + 1 > L`),
    violating the FP² bounded-peak contract! -/
theorem neg_copy_alloc_spikes_peak_heap :
    let vOrig : Val := { tag := 1, fields := [.scalar 10] }
    let h0 : Heap := fun x => if x = 0 then some (1, vOrig) else none
    let initLive := liveCount h0 1
    let resAlloc := allocFresh h0 1 2 [.scalar 20]
    let midCopyLive := liveCount resAlloc.heap resAlloc.bound
    let (hMidReuse, tok) := dropReuse 2 h0 0
    let resReuse := allocReuse hMidReuse 1 tok 2 [.scalar 20]
    let peakReuse := max (max initLive (liveCount hMidReuse 1)) (liveCount resReuse.heap resReuse.bound)
    initLive = 1 ∧
    midCopyLive = 2 ∧
    initLive < midCopyLive ∧
    peakReuse = 1 ∧
    peakReuse ≤ initLive := by
  decide

/--
info: 'ZedVerify.PerceusFipReuseSound.neg_copy_alloc_spikes_peak_heap' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.PerceusFipReuseSound.neg_copy_alloc_spikes_peak_heap

end ZedVerify.PerceusFipReuseSound
