/-
  Wave 91 — Formal Zero-Trust Lean 4 Soundness & Termination Proof
  Task: w91_lean_16_egraph_ac_term
  Repository: ZedPL/zedc
  Module: verify/lean/w91/AcEgraphHashconsTerminationSound.lean

  Termination and Congruence Preservation of Finite AC E-Graph Rewriting
  Modulo Associativity and Commutativity:
    1. Algebraic AC monoid carriers (`AcMonoid`) and canonical multiset-sorted
       argument lists (`sortIds`): proves `PermCount xs ys → sortIds xs = sortIds ys`
       and `evalList` invariance under arbitrary AC permutations.
    2. Finite e-class partition states (`PartitionWF`) over a bounded universe `0 .. N - 1`:
       proves union-merge well-formedness, equivalence coarsening, exact least-equivalence
       unification, and the exact Lyapunov potential drop
       `numClasses N (mergeClasses rep a b) + 1 = numClasses N rep` whenever `rep a ≠ rep b`.
    3. AC e-nodes (`leaf`, `unary`, `bin`, `ac`), canonical hash-cons keys (`canonNode`),
       and semantic congruence soundness (`evalNode_canon_eq`, `evalNode_eq_of_congruent`).
    4. Finite AC e-graph hash-cons congruence closure (`findCollision`, `repairStep`,
       `rebuildFuel`): proves soundness, completeness of collision detection, well-formedness
       and semantic soundness preservation, and guaranteed convergence to `CongruenceClosed`
       within `fuel ≥ numClasses g.numIds g.rep` steps.
    5. Well-founded strong normalization (`WellFounded`) of finite AC e-graph rewriting
       (including nested AC flattening and sound class merges), non-existence of infinite
       strict rewrite chains, and bounded step count `≤ numClasses`.
    6. Concrete executable witnesses verified by kernel reduction (`rfl` / `decide`).
    7. Negative counterexample theorems proving necessity of associativity, commutativity,
       finite e-class bounding, and post-merge congruence rebuilding.

  Zero-Trust Guarantee:
    ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `partial`,
    ZERO `native_decide`, ZERO external imports (pure core Lean 4).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/w91/AcEgraphHashconsTerminationSound.lean
-/

namespace ZedVerify.AcEgraphHashconsTerminationSound

/-! ## Section 1: Algebraic AC Carriers & Canonical Multiset-Sorted IDs -/

/-- Supported associative-commutative operator tags in the e-graph. -/
inductive AcOp where
  | add
  | mul
  | bitAnd
  | bitOr
  | bitXor
  deriving DecidableEq, Repr

/-- An associative, commutative monoid carrier `(α, op, unit)`. -/
structure AcMonoid (α : Type) where
  op            : α → α → α
  unit          : α
  op_assoc      : ∀ x y z, op (op x y) z = op x (op y z)
  op_comm       : ∀ x y, op x y = op y x
  op_unit_left  : ∀ x, op unit x = x
  op_unit_right : ∀ x, op x unit = x

/-- Evaluate a list of carrier values left-to-right under an AC monoid. -/
def evalList {α : Type} (M : AcMonoid α) : List α → α
  | []      => M.unit
  | x :: xs => M.op x (evalList M xs)

theorem evalList_nil {α : Type} (M : AcMonoid α) :
    evalList M [] = M.unit := rfl

theorem evalList_cons {α : Type} (M : AcMonoid α) (x : α) (xs : List α) :
    evalList M (x :: xs) = M.op x (evalList M xs) := rfl

theorem evalList_singleton {α : Type} (M : AcMonoid α) (x : α) :
    evalList M [x] = x := by
  simp [evalList, M.op_unit_right]

theorem evalList_append {α : Type} (M : AcMonoid α) (xs ys : List α) :
    evalList M (xs ++ ys) = M.op (evalList M xs) (evalList M ys) := by
  induction xs with
  | nil =>
    simp [evalList, M.op_unit_left]
  | cons x xs ih =>
    simp [evalList, ih, M.op_assoc]

/-- Count occurrences of a natural-number e-class ID in a list. -/
def countId (k : Nat) : List Nat → Nat
  | []      => 0
  | x :: xs => (if x = k then 1 else 0) + countId k xs

/-- Two ID lists represent the same finite multiset when every ID has equal multiplicity. -/
def PermCount (xs ys : List Nat) : Prop :=
  ∀ k, countId k xs = countId k ys

theorem permCount_refl (xs : List Nat) : PermCount xs xs :=
  fun _ => rfl

theorem permCount_symm {xs ys : List Nat} (h : PermCount xs ys) : PermCount ys xs :=
  fun k => (h k).symm

theorem permCount_trans {xs ys zs : List Nat}
    (h1 : PermCount xs ys) (h2 : PermCount ys zs) : PermCount xs zs :=
  fun k => (h1 k).trans (h2 k)

theorem countId_append (k : Nat) (xs ys : List Nat) :
    countId k (xs ++ ys) = countId k xs + countId k ys := by
  induction xs with
  | nil => simp [countId]
  | cons x xs ih =>
    simp [countId, ih, Nat.add_assoc]

theorem countId_pos_iff_mem (k : Nat) (xs : List Nat) :
    0 < countId k xs ↔ k ∈ xs := by
  induction xs with
  | nil =>
    simp [countId]
  | cons x xs ih =>
    constructor
    · intro h
      by_cases hxk : x = k
      · subst hxk
        exact List.Mem.head _
      · simp [countId, hxk] at h
        exact List.Mem.tail _ (ih.mp h)
    · intro h
      cases h with
      | head =>
        simp only [countId, ite_true]
        omega
      | tail _ hmem =>
        have hpos := ih.mpr hmem
        simp only [countId]
        omega

/-- Ascending sortedness predicate on `List Nat`. -/
inductive IsSorted : List Nat → Prop where
  | nil : IsSorted []
  | single (x : Nat) : IsSorted [x]
  | cons {x y : Nat} {xs : List Nat} (hxy : x ≤ y) (hrest : IsSorted (y :: xs)) :
      IsSorted (x :: y :: xs)

theorem isSorted_tail {x : Nat} {xs : List Nat} (h : IsSorted (x :: xs)) : IsSorted xs := by
  cases h with
  | single => exact IsSorted.nil
  | cons _ hrest => exact hrest

theorem isSorted_head_le_mem {x y : Nat} {xs : List Nat}
    (h : IsSorted (x :: xs)) (hy : y ∈ x :: xs) : x ≤ y := by
  induction xs generalizing x with
  | nil =>
    cases hy with
    | head => exact Nat.le_refl _
    | tail _ hnil => cases hnil
  | cons z zs ih =>
    cases h with
    | cons hxz hrest =>
      cases hy with
      | head => exact Nat.le_refl _
      | tail _ hmem =>
        exact Nat.le_trans hxz (ih hrest hmem)

/-- Ordered insertion into an ascending `List Nat`. -/
def insertId (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertId x ys

/-- Canonical insertion sort for AC argument ID lists. -/
def sortIds : List Nat → List Nat
  | []      => []
  | x :: xs => insertId x (sortIds xs)

theorem countId_insertId (k x : Nat) (xs : List Nat) :
    countId k (insertId x xs) = (if x = k then 1 else 0) + countId k xs := by
  induction xs with
  | nil =>
    simp [insertId, countId]
  | cons y ys ih =>
    unfold insertId
    split
    · simp [countId]
    · simp only [countId, ih]
      omega

theorem permCount_sortIds (xs : List Nat) : PermCount (sortIds xs) xs := by
  induction xs with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    simp [sortIds, countId_insertId, countId, ih k]

theorem isSorted_insertId (x : Nat) {xs : List Nat} (h : IsSorted xs) :
    IsSorted (insertId x xs) := by
  induction h with
  | nil =>
    exact IsSorted.single x
  | single y =>
    unfold insertId
    split
    · next hxy => exact IsSorted.cons hxy (IsSorted.single y)
    · next hxy =>
      have hyx : y ≤ x := Nat.le_of_not_ge hxy
      exact IsSorted.cons hyx (IsSorted.single x)
  | @cons y z zs hyz hrest ih =>
    unfold insertId
    by_cases hxy : x ≤ y
    · simp only [hxy, ite_true]
      exact IsSorted.cons hxy (IsSorted.cons hyz hrest)
    · simp only [hxy, ite_false]
      have hyx : y ≤ x := Nat.le_of_not_ge hxy
      by_cases hxz : x ≤ z
      · simp only [insertId, hxz, ite_true] at ih ⊢
        exact IsSorted.cons hyx ih
      · simp only [insertId, hxz, ite_false] at ih ⊢
        exact IsSorted.cons hyz ih

theorem isSorted_sortIds (xs : List Nat) : IsSorted (sortIds xs) := by
  induction xs with
  | nil => exact IsSorted.nil
  | cons x xs ih => exact isSorted_insertId x ih

/-- Two sorted ID lists with identical element multiplicities are syntactically equal. -/
theorem sorted_eq_of_permCount {xs ys : List Nat}
    (hxs : IsSorted xs) (hys : IsSorted ys) (hp : PermCount xs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have h0 := hp y
      simp only [countId, ite_true] at h0
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h0 := hp x
      simp only [countId, ite_true] at h0
      omega
    | cons y ys =>
      have hx_pos : 0 < countId x (y :: ys) := by
        rw [← hp x]
        simp only [countId, ite_true]
        omega
      have hy_pos : 0 < countId y (x :: xs) := by
        rw [hp y]
        simp only [countId, ite_true]
        omega
      have hx_mem : x ∈ y :: ys := (countId_pos_iff_mem x (y :: ys)).mp hx_pos
      have hy_mem : y ∈ x :: xs := (countId_pos_iff_mem y (x :: xs)).mp hy_pos
      have hyx : y ≤ x := isSorted_head_le_mem hys hx_mem
      have hxy : x ≤ y := isSorted_head_le_mem hxs hy_mem
      have heq : x = y := Nat.le_antisymm hxy hyx
      subst heq
      have hp_tail : PermCount xs ys := by
        intro k
        have hk := hp k
        simp only [countId] at hk
        omega
      have htail : xs = ys := ih (isSorted_tail hxs) (isSorted_tail hys) hp_tail
      rw [htail]

/-- Canonical AC key uniqueness: equal multisets always produce identical sorted ID lists. -/
theorem sortIds_eq_of_permCount {xs ys : List Nat} (hp : PermCount xs ys) :
    sortIds xs = sortIds ys :=
  sorted_eq_of_permCount (isSorted_sortIds xs) (isSorted_sortIds ys)
    (permCount_trans (permCount_sortIds xs) (permCount_trans hp (permCount_symm (permCount_sortIds ys))))

/-- Sorting an already-sorted list is idempotent. -/
theorem sortIds_idem (xs : List Nat) : sortIds (sortIds xs) = sortIds xs :=
  sortIds_eq_of_permCount (permCount_sortIds xs)

/-- Evaluating `insertId` under any AC monoid commutes with `M.op`. -/
theorem evalList_map_insertId {α : Type} (M : AcMonoid α) (env : Nat → α)
    (x : Nat) (xs : List Nat) :
    evalList M ((insertId x xs).map env) = M.op (env x) (evalList M (xs.map env)) := by
  induction xs with
  | nil =>
    simp [insertId, evalList]
  | cons y ys ih =>
    unfold insertId
    split
    · simp [evalList]
    · simp only [List.map_cons, evalList, ih]
      rw [← M.op_assoc, M.op_comm (env y) (env x), M.op_assoc]

/-- Canonical sorting preserves AC monoid denotation for any valuation `env`. -/
theorem evalList_map_sortIds {α : Type} (M : AcMonoid α) (env : Nat → α) (xs : List Nat) :
    evalList M ((sortIds xs).map env) = evalList M (xs.map env) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [sortIds, evalList_map_insertId, evalList, ih]

/-- Fundamental AC Multiset Invariance: equal multiset IDs denote identical values. -/
theorem evalList_map_eq_of_permCount {α : Type} (M : AcMonoid α) (env : Nat → α)
    {xs ys : List Nat} (hp : PermCount xs ys) :
    evalList M (xs.map env) = evalList M (ys.map env) := by
  rw [← evalList_map_sortIds M env xs, ← evalList_map_sortIds M env ys]
  rw [sortIds_eq_of_permCount hp]

/-- Mapping an equivalence-preserving function preserves `evalList`. -/
theorem evalList_map_congr {α : Type} (M : AcMonoid α) {f g : Nat → α} {xs : List Nat}
    (h : ∀ x ∈ xs, f x = g x) :
    evalList M (xs.map f) = evalList M (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, evalList]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem mem_insertId_iff (x y : Nat) (xs : List Nat) :
    y ∈ insertId x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil =>
    simp [insertId]
  | cons z zs ih =>
    unfold insertId
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · intro h
        rcases h with rfl | rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)
      · intro h
        rcases h with rfl | rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)

theorem mem_sortIds_iff (y : Nat) (xs : List Nat) :
    y ∈ sortIds xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortIds]
  | cons x xs ih =>
    simp [sortIds, mem_insertId_iff, ih]

/-! ## Section 2: Finite E-Class Partition & Strict Lyapunov Potential Decrease -/

/-- Well-formedness of a canonical representative map `rep` over finite e-classes `0 .. N - 1`. -/
structure PartitionWF (N : Nat) (rep : Nat → Nat) : Prop where
  inBounds : ∀ i, i < N → rep i < N
  idem     : ∀ i, i < N → rep (rep i) = rep i

/-- Equivalence relation induced by a partition representative map. -/
def ClassEquiv (rep : Nat → Nat) (x y : Nat) : Prop :=
  rep x = rep y

theorem classEquiv_refl (rep : Nat → Nat) (x : Nat) : ClassEquiv rep x x := rfl
theorem classEquiv_symm {rep : Nat → Nat} {x y : Nat} (h : ClassEquiv rep x y) :
    ClassEquiv rep y x := h.symm
theorem classEquiv_trans {rep : Nat → Nat} {x y z : Nat}
    (h1 : ClassEquiv rep x y) (h2 : ClassEquiv rep y z) : ClassEquiv rep x z :=
  h1.trans h2

/-- Initial discrete partition where every e-class is its own representative. -/
def initRep : Nat → Nat := fun i => i

theorem initRep_wf (N : Nat) : PartitionWF N initRep where
  inBounds _ hi := hi
  idem _ _ := rfl

/-- Merge the equivalence class of `b` into the equivalence class of `a`. -/
def mergeClasses (rep : Nat → Nat) (a b : Nat) : Nat → Nat :=
  let ra := rep a
  let rb := rep b
  fun i => if rep i = rb then ra else rep i

/-- Well-formedness preservation under class merge. -/
theorem mergeClasses_wellFormed {N : Nat} {rep : Nat → Nat} (hWF : PartitionWF N rep)
    {a b : Nat} (ha : a < N) (_hb : b < N) :
    PartitionWF N (mergeClasses rep a b) where
  inBounds i hi := by
    unfold mergeClasses
    split
    · exact hWF.inBounds a ha
    · exact hWF.inBounds i hi
  idem i hi := by
    unfold mergeClasses
    split
    · rw [hWF.idem a ha]
      by_cases hab : rep a = rep b
      · simp [hab]
      · simp [hab]
    · next hne =>
      rw [hWF.idem i hi]
      simp [hne]

/-- Merging two classes monotonically coarsens the equivalence relation. -/
theorem mergeClasses_coarsens (rep : Nat → Nat) (a b x y : Nat)
    (h : rep x = rep y) :
    mergeClasses rep a b x = mergeClasses rep a b y := by
  unfold mergeClasses
  rw [h]

/-- Merging `a` and `b` unifies `a` and `b` in the resulting partition. -/
theorem mergeClasses_unifies (rep : Nat → Nat) (a b : Nat) :
    mergeClasses rep a b a = mergeClasses rep a b b := by
  unfold mergeClasses
  by_cases hab : rep a = rep b
  · simp [hab]
  · simp [hab]

/-- Exact least-equivalence property: any coarser relation `R` unifying `a` and `b`
    contains every equivalence produced by `mergeClasses rep a b`. -/
theorem mergeClasses_least {N : Nat} {rep : Nat → Nat} {R : Nat → Nat → Prop}
    (_hRefl : ∀ x, R x x)
    (hSymm : ∀ x y, R x y → R y x)
    (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hContains : ∀ x y, x < N → y < N → rep x = rep y → R x y)
    {a b : Nat} (ha : a < N) (hb : b < N) (hab : R a b)
    (_hWF : PartitionWF N rep) :
    ∀ x y, x < N → y < N → mergeClasses rep a b x = mergeClasses rep a b y → R x y := by
  intro x y hx hy hxy
  unfold mergeClasses at hxy
  split at hxy <;> split at hxy
  · next hxb hyb =>
    exact hContains x y hx hy (hxb.trans hyb.symm)
  · next hxb _ =>
    have hxb_rel : R x b := hContains x b hx hb hxb
    have hay_rel : R a y := hContains a y ha hy hxy
    exact hTrans x b y hxb_rel (hTrans b a y (hSymm a b hab) hay_rel)
  · next _ hyb =>
    have hxa_rel : R x a := hContains x a hx ha hxy
    have hby_rel : R b y := hContains b y hb hy hyb.symm
    exact hTrans x a y hxa_rel (hTrans a b y hab hby_rel)
  · exact hContains x y hx hy hxy

/-- Count the number of canonical root representatives in `0 .. n - 1`. -/
def countRootsAux (rep : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => countRootsAux rep n + (if rep n = n then 1 else 0)

/-- The number of distinct equivalence classes in a finite partition over `0 .. N - 1`.
    This serves as the exact Lyapunov potential proving strong normalization. -/
def numClasses (N : Nat) (rep : Nat → Nat) : Nat :=
  countRootsAux rep N

theorem countRootsAux_le (rep : Nat → Nat) (n : Nat) :
    countRootsAux rep n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold countRootsAux
    split <;> omega

theorem numClasses_le (N : Nat) (rep : Nat → Nat) :
    numClasses N rep ≤ N :=
  countRootsAux_le rep N

/-- Helper lemma: if `f` and `g` agree on root-status at every `i < n` except at a single
    index `r < n` where `f r = r` and `g r ≠ r`, then `countRootsAux g n + 1 = countRootsAux f n`. -/
theorem countRootsAux_drop_one {f g : Nat → Nat} {r : Nat} :
    ∀ n,
      (∀ i, i < n → i ≠ r → (f i = i ↔ g i = i)) →
      (r < n → f r = r ∧ g r ≠ r) →
      if r < n then countRootsAux g n + 1 = countRootsAux f n
      else countRootsAux g n = countRootsAux f n := by
  intro n
  induction n with
  | zero =>
    intro _ _
    simp [countRootsAux]
  | succ k ih =>
    intro hAgree hAtR
    have hAgreePrev : ∀ i, i < k → i ≠ r → (f i = i ↔ g i = i) :=
      fun i hi hne => hAgree i (Nat.lt_succ_of_lt hi) hne
    have hAtRPrev : r < k → f r = r ∧ g r ≠ r :=
      fun hr => hAtR (Nat.lt_succ_of_lt hr)
    have hIH := ih hAgreePrev hAtRPrev
    by_cases hrk : r < k
    · have hr_lt_succ : r < k + 1 := Nat.lt_succ_of_lt hrk
      have hkne : k ≠ r := Nat.ne_of_gt hrk
      have hk_iff := hAgree k (Nat.lt_succ_self k) hkne
      simp only [hrk, ite_true] at hIH
      simp only [hr_lt_succ, ite_true]
      unfold countRootsAux
      by_cases hfk : f k = k
      · have hgk : g k = k := hk_iff.mp hfk
        simp only [hgk, hfk, ite_true]
        omega
      · have hgk : g k ≠ k := fun h => hfk (hk_iff.mpr h)
        simp only [hgk, hfk, ite_false]
        omega
    · by_cases hreq : r = k
      · subst hreq
        have hr_lt_succ : r < r + 1 := Nat.lt_succ_self r
        have ⟨hfr, hgr⟩ := hAtR hr_lt_succ
        simp only [hrk, ite_false] at hIH
        simp only [hr_lt_succ, ite_true]
        unfold countRootsAux
        simp only [hgr, hfr, ite_false, ite_true]
        omega
      · have hnot : ¬ (r < k + 1) := by omega
        have hkne : k ≠ r := fun h => hreq h.symm
        have hk_iff := hAgree k (Nat.lt_succ_self k) hkne
        simp only [hrk, ite_false] at hIH
        simp only [hnot, ite_false]
        unfold countRootsAux
        by_cases hfk : f k = k
        · have hgk : g k = k := hk_iff.mp hfk
          simp only [hgk, hfk, ite_true]
          omega
        · have hgk : g k ≠ k := fun h => hfk (hk_iff.mpr h)
          simp only [hgk, hfk, ite_false]
          omega

/-- Exact Lyapunov Potential Drop Theorem:
    Merging two distinct equivalence classes (`rep a ≠ rep b`) decreases `numClasses`
    by strictly and exactly 1. -/
theorem numClasses_merge_eq {N : Nat} {rep : Nat → Nat} (hWF : PartitionWF N rep)
    {a b : Nat} (ha : a < N) (hb : b < N) (hne : rep a ≠ rep b) :
    numClasses N (mergeClasses rep a b) + 1 = numClasses N rep := by
  have hrb_lt : rep b < N := hWF.inBounds b hb
  have hdrop := countRootsAux_drop_one (f := rep) (g := mergeClasses rep a b) (r := rep b) N
    (fun i _ hine => by
      unfold mergeClasses
      constructor
      · intro hfi
        have hne_rb : rep i ≠ rep b := by rw [hfi]; exact hine
        simp only [hne_rb, ite_false]
        exact hfi
      · intro hgi
        by_cases hri : rep i = rep b
        · simp only [hri, ite_true] at hgi
          have hira : rep (rep a) = rep a := hWF.idem a ha
          rw [← hgi, hira] at hri
          exact absurd hri hne
        · simp only [hri, ite_false] at hgi
          exact hgi)
    (fun _ => by
      constructor
      · exact hWF.idem b hb
      · unfold mergeClasses
        rw [hWF.idem b hb]
        simp only [ite_true]
        exact hne)
  simp only [hrb_lt, ite_true] at hdrop
  exact hdrop

/-- Strict inequality corollary for well-founded termination proofs. -/
theorem numClasses_merge_lt {N : Nat} {rep : Nat → Nat} (hWF : PartitionWF N rep)
    {a b : Nat} (ha : a < N) (hb : b < N) (hne : rep a ≠ rep b) :
    numClasses N (mergeClasses rep a b) < numClasses N rep := by
  have h := numClasses_merge_eq hWF ha hb hne
  omega

/-! ## Section 3: AC E-Nodes, Hash-Cons Canonicalization, and Congruence Soundness -/

/-- E-nodes in a finite AC e-graph.
    - `leaf`: constant or variable symbol
    - `unary`: unary operator applied to one e-class
    - `bin`: non-AC binary operator applied to two e-classes
    - `ac`: variadic associative-commutative operator over a list of child e-classes -/
inductive ENode where
  | leaf  (tag : Nat)
  | unary (op : Nat) (child : Nat)
  | bin   (op : Nat) (lhs rhs : Nat)
  | ac    (op : AcOp) (args : List Nat)
  deriving DecidableEq, Repr

/-- Well-formedness of an e-node: all referenced child e-classes lie in `[0, N)`. -/
def NodeWF (N : Nat) : ENode → Prop
  | .leaf _       => True
  | .unary _ c    => c < N
  | .bin _ l r    => l < N ∧ r < N
  | .ac _ args    => ∀ c ∈ args, c < N

/-- Hash-cons canonicalization modulo AC:
    replaces every child ID with its canonical representative and sorts AC argument lists. -/
def canonNode (rep : Nat → Nat) : ENode → ENode
  | .leaf t     => .leaf t
  | .unary f c  => .unary f (rep c)
  | .bin f l r  => .bin f (rep l) (rep r)
  | .ac op args => .ac op (sortIds (args.map rep))

/-- Canonicalizing a well-formed node preserves `NodeWF`. -/
theorem canonNode_wf {N : Nat} {rep : Nat → Nat} (hWF : PartitionWF N rep)
    {n : ENode} (hn : NodeWF N n) : NodeWF N (canonNode rep n) := by
  cases n with
  | leaf t => trivial
  | unary f c => exact hWF.inBounds c hn
  | bin f l r => exact ⟨hWF.inBounds l hn.1, hWF.inBounds r hn.2⟩
  | ac op args =>
    intro c hc
    have hc' : c ∈ args.map rep := (mem_sortIds_iff c (args.map rep)).mp hc
    rcases List.mem_map.mp hc' with ⟨a, ha, rfl⟩
    exact hWF.inBounds a (hn a ha)

/-- Mapping a function that fixes every element of a list returns the list unchanged. -/
theorem map_eq_self_of_fixed {f : Nat → Nat} {ys : List Nat}
    (h : ∀ c ∈ ys, f c = c) : ys.map f = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons]
    rw [h y (List.Mem.head _), ih (fun c hc => h c (List.Mem.tail _ hc))]

/-- Mapping `rep` over a sorted list of already-canonical IDs is identity. -/
theorem map_rep_sortIds_idem {N : Nat} {rep : Nat → Nat} (hWF : PartitionWF N rep)
    {xs : List Nat} (hxs : ∀ c ∈ xs, c < N) :
    (sortIds (xs.map rep)).map rep = sortIds (xs.map rep) := by
  apply map_eq_self_of_fixed
  intro c hc
  have hc' : c ∈ xs.map rep := (mem_sortIds_iff c (xs.map rep)).mp hc
  rcases List.mem_map.mp hc' with ⟨a, ha, rfl⟩
  exact hWF.idem a (hxs a ha)

/-- Canonicalization is idempotent on well-formed e-nodes. -/
theorem canonNode_idem {N : Nat} {rep : Nat → Nat} (hWF : PartitionWF N rep)
    {n : ENode} (hn : NodeWF N n) :
    canonNode rep (canonNode rep n) = canonNode rep n := by
  cases n with
  | leaf t => rfl
  | unary f c =>
    simp only [canonNode]
    rw [hWF.idem c hn]
  | bin f l r =>
    simp only [canonNode]
    rw [hWF.idem l hn.1, hWF.idem r hn.2]
  | ac op args =>
    simp only [canonNode]
    rw [map_rep_sortIds_idem hWF hn, sortIds_idem]

/-- Two e-nodes are AC-congruent under `rep` iff they have identical canonical hash-cons keys. -/
def NodeCongruent (rep : Nat → Nat) (n1 n2 : ENode) : Prop :=
  canonNode rep n1 = canonNode rep n2

/-- AC permutation congruence: any two AC nodes whose canonicalized argument lists
    share the same multiset counts are AC-congruent. -/
theorem nodeCongruent_ac_of_permCount (rep : Nat → Nat) (op : AcOp)
    {xs ys : List Nat} (hp : PermCount (xs.map rep) (ys.map rep)) :
    NodeCongruent rep (.ac op xs) (.ac op ys) := by
  simp only [NodeCongruent, canonNode]
  rw [sortIds_eq_of_permCount hp]

/-- Semantic interpretation for all e-node constructors over carrier `α`. -/
structure Interp (α : Type) where
  leafVal  : Nat → α
  unaryVal : Nat → α → α
  binVal   : Nat → α → α → α
  acMonoid : AcOp → AcMonoid α

/-- Evaluate an e-node under interpretation `I` and e-class valuation `env`. -/
def evalNode {α : Type} (I : Interp α) (env : Nat → α) : ENode → α
  | .leaf t     => I.leafVal t
  | .unary f c  => I.unaryVal f (env c)
  | .bin f l r  => I.binVal f (env l) (env r)
  | .ac op args => evalList (I.acMonoid op) (args.map env)

/-- An e-class valuation `env` respects partition `rep` on `0 .. N - 1` when every
    e-class evaluates identically to its canonical representative. -/
def EnvRespects {α : Type} (N : Nat) (rep : Nat → Nat) (env : Nat → α) : Prop :=
  ∀ i, i < N → env (rep i) = env i

theorem envRespects_eq {α : Type} {N : Nat} {rep : Nat → Nat} {env : Nat → α}
    (hResp : EnvRespects N rep env) {x y : Nat} (hx : x < N) (hy : y < N)
    (heq : rep x = rep y) : env x = env y := by
  rw [← hResp x hx, ← hResp y hy, heq]

/-- Fundamental Canonicalization Soundness Theorem:
    AC-canonicalizing any well-formed e-node preserves its semantic denotation. -/
theorem evalNode_canon_eq {α : Type} (I : Interp α) {N : Nat} {rep : Nat → Nat}
    {env : Nat → α} (hResp : EnvRespects N rep env) {n : ENode} (hn : NodeWF N n) :
    evalNode I env (canonNode rep n) = evalNode I env n := by
  cases n with
  | leaf t => rfl
  | unary f c =>
    simp only [canonNode, evalNode]
    rw [hResp c hn]
  | bin f l r =>
    simp only [canonNode, evalNode]
    rw [hResp l hn.1, hResp r hn.2]
  | ac op args =>
    simp only [canonNode, evalNode]
    rw [evalList_map_sortIds (I.acMonoid op) env (args.map rep)]
    rw [List.map_map]
    exact evalList_map_congr (I.acMonoid op) (fun c hc => hResp c (hn c hc))

/-- Congruence Soundness Corollary:
    If two well-formed e-nodes collide after AC hash-cons canonicalization,
    they denote identical values in every model respecting `rep`. -/
theorem evalNode_eq_of_congruent {α : Type} (I : Interp α) {N : Nat} {rep : Nat → Nat}
    {env : Nat → α} (hResp : EnvRespects N rep env)
    {n1 n2 : ENode} (h1 : NodeWF N n1) (h2 : NodeWF N n2)
    (hCong : NodeCongruent rep n1 n2) :
    evalNode I env n1 = evalNode I env n2 := by
  rw [← evalNode_canon_eq I hResp h1, ← evalNode_canon_eq I hResp h2, hCong]

/-- Semantic soundness of `mergeClasses`: merging two classes `a, b` whose valuations
    agree (`env a = env b`) preserves `EnvRespects`. -/
theorem envRespects_merge {α : Type} {N : Nat} {rep : Nat → Nat} {env : Nat → α}
    (hResp : EnvRespects N rep env) {a b : Nat} (ha : a < N) (hb : b < N)
    (heq : env a = env b) :
    EnvRespects N (mergeClasses rep a b) env := by
  intro i hi
  unfold mergeClasses
  split
  · next hrib =>
    calc env (rep a) = env a := hResp a ha
      _ = env b := heq
      _ = env (rep b) := (hResp b hb).symm
      _ = env (rep i) := by rw [hrib]
      _ = env i := hResp i hi
  · exact hResp i hi

/-! ## Section 4: Finite AC E-Graph, Hash-Cons Congruence Closure & Preservation -/

/-- A finite AC e-graph over e-classes `0 .. numIds - 1` with partition `rep`
    and a finite hash-cons table `entries` mapping e-nodes to their owning e-class. -/
structure EGraph where
  numIds  : Nat
  rep     : Nat → Nat
  entries : List (ENode × Nat)

/-- Structural well-formedness of a finite AC e-graph. -/
structure EGraphWF (g : EGraph) : Prop where
  partWF    : PartitionWF g.numIds g.rep
  entriesWF : ∀ p ∈ g.entries, NodeWF g.numIds p.1 ∧ p.2 < g.numIds

/-- Semantic soundness of a finite AC e-graph under interpretation `I` and valuation `env`. -/
structure EGraphSound {α : Type} (I : Interp α) (env : Nat → α) (g : EGraph) : Prop where
  envResp      : EnvRespects g.numIds g.rep env
  entriesSound : ∀ p ∈ g.entries, evalNode I env p.1 = env p.2

/-- Hash-cons congruence closure invariant:
    no two entries with equal AC-canonicalized e-nodes reside in distinct e-classes. -/
def CongruenceClosed (g : EGraph) : Prop :=
  ∀ p1 ∈ g.entries, ∀ p2 ∈ g.entries,
    canonNode g.rep p1.1 = canonNode g.rep p2.1 → g.rep p1.2 = g.rep p2.2

/-- Scan a candidate list `ys` for an entry colliding with `p1` under `rep`. -/
def findCollisionAgainst (rep : Nat → Nat) (p1 : ENode × Nat) :
    List (ENode × Nat) → Option (Nat × Nat)
  | []       => none
  | p2 :: ys =>
    if canonNode rep p1.1 == canonNode rep p2.1 && rep p1.2 != rep p2.2 then
      some (p1.2, p2.2)
    else
      findCollisionAgainst rep p1 ys

/-- Scan `xs` against `all` to locate any hash-cons congruence violation. -/
def findCollisionAux (rep : Nat → Nat) (all : List (ENode × Nat)) :
    List (ENode × Nat) → Option (Nat × Nat)
  | []       => none
  | p1 :: xs =>
    match findCollisionAgainst rep p1 all with
    | some pair => some pair
    | none      => findCollisionAux rep all xs

/-- Executable hash-cons collision detector for an e-graph. -/
def findCollision (g : EGraph) : Option (Nat × Nat) :=
  findCollisionAux g.rep g.entries g.entries

theorem findCollisionAgainst_some {rep : Nat → Nat} {p1 : ENode × Nat}
    {ys : List (ENode × Nat)} {c1 c2 : Nat}
    (h : findCollisionAgainst rep p1 ys = some (c1, c2)) :
    c1 = p1.2 ∧ ∃ p2 ∈ ys, p2.2 = c2 ∧
      canonNode rep p1.1 = canonNode rep p2.1 ∧ rep p1.2 ≠ rep p2.2 := by
  induction ys with
  | nil =>
    simp [findCollisionAgainst] at h
  | cons p2 ys ih =>
    unfold findCollisionAgainst at h
    by_cases hcond : (canonNode rep p1.1 == canonNode rep p2.1 && rep p1.2 != rep p2.2) = true
    · simp only [hcond, ite_true] at h
      have hpair : p1.2 = c1 ∧ p2.2 = c2 := by
        cases h; exact ⟨rfl, rfl⟩
      rcases hpair with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      exact ⟨rfl, p2, List.Mem.head _, rfl, hcond.1, hcond.2⟩
    · simp [hcond] at h
      rcases ih h with ⟨hc1, p, hp_mem, hp2, hcan, hne⟩
      exact ⟨hc1, p, List.Mem.tail _ hp_mem, hp2, hcan, hne⟩

theorem findCollisionAgainst_none {rep : Nat → Nat} {p1 : ENode × Nat}
    {ys : List (ENode × Nat)}
    (h : findCollisionAgainst rep p1 ys = none) :
    ∀ p2 ∈ ys, canonNode rep p1.1 = canonNode rep p2.1 → rep p1.2 = rep p2.2 := by
  induction ys with
  | nil =>
    intro _ hmem; cases hmem
  | cons p2 ys ih =>
    unfold findCollisionAgainst at h
    by_cases hcond : (canonNode rep p1.1 == canonNode rep p2.1 && rep p1.2 != rep p2.2) = true
    · simp only [hcond, ite_true] at h
      cases h
    · simp [hcond] at h
      intro p hp hcan
      cases hp with
      | head =>
        by_cases hne : rep p1.2 = rep p2.2
        · exact hne
        · exfalso
          apply hcond
          simp [hcan, hne]
      | tail _ hp_tail =>
        exact ih h p hp_tail hcan

theorem findCollisionAux_some {rep : Nat → Nat} {all xs : List (ENode × Nat)} {c1 c2 : Nat}
    (h : findCollisionAux rep all xs = some (c1, c2)) :
    ∃ p1 ∈ xs, ∃ p2 ∈ all,
      p1.2 = c1 ∧ p2.2 = c2 ∧
      canonNode rep p1.1 = canonNode rep p2.1 ∧ rep p1.2 ≠ rep p2.2 := by
  induction xs with
  | nil =>
    simp [findCollisionAux] at h
  | cons p1 xs ih =>
    unfold findCollisionAux at h
    cases h1 : findCollisionAgainst rep p1 all with
    | some pair =>
      rw [h1] at h
      have hpeq : pair = (c1, c2) := by cases h; rfl
      subst hpeq
      rcases findCollisionAgainst_some h1 with ⟨hc1, p2, hp2_mem, hp2_id, hcan, hne⟩
      exact ⟨p1, List.Mem.head _, p2, hp2_mem, hc1.symm, hp2_id, hcan, hne⟩
    | none =>
      rw [h1] at h
      rcases ih h with ⟨q1, hq1, q2, hq2, hc1, hc2, hcan, hne⟩
      exact ⟨q1, List.Mem.tail _ hq1, q2, hq2, hc1, hc2, hcan, hne⟩

theorem findCollisionAux_none {rep : Nat → Nat} {all xs : List (ENode × Nat)}
    (h : findCollisionAux rep all xs = none) :
    ∀ p1 ∈ xs, ∀ p2 ∈ all,
      canonNode rep p1.1 = canonNode rep p2.1 → rep p1.2 = rep p2.2 := by
  induction xs with
  | nil =>
    intro _ hmem; cases hmem
  | cons p1 xs ih =>
    unfold findCollisionAux at h
    cases h1 : findCollisionAgainst rep p1 all with
    | some pair =>
      rw [h1] at h
      cases h
    | none =>
      rw [h1] at h
      intro q1 hq1 q2 hq2 hcan
      cases hq1 with
      | head => exact findCollisionAgainst_none h1 q2 hq2 hcan
      | tail _ hq1_tail => exact ih h q1 hq1_tail q2 hq2 hcan

/-- Soundness of collision detection. -/
theorem findCollision_some {g : EGraph} {c1 c2 : Nat}
    (h : findCollision g = some (c1, c2)) :
    ∃ p1 ∈ g.entries, ∃ p2 ∈ g.entries,
      p1.2 = c1 ∧ p2.2 = c2 ∧
      canonNode g.rep p1.1 = canonNode g.rep p2.1 ∧ g.rep c1 ≠ g.rep c2 := by
  rcases findCollisionAux_some h with ⟨p1, hp1, p2, hp2, hc1, hc2, hcan, hne⟩
  subst hc1; subst hc2
  exact ⟨p1, hp1, p2, hp2, rfl, rfl, hcan, hne⟩

/-- Completeness of collision detection: `none` implies full `CongruenceClosed`. -/
theorem findCollision_none_iff_closed (g : EGraph) :
    findCollision g = none ↔ CongruenceClosed g := by
  constructor
  · intro h
    exact findCollisionAux_none h
  · intro hClosed
    cases h : findCollision g with
    | none => rfl
    | some pair =>
      rcases pair with ⟨c1, c2⟩
      rcases findCollision_some h with ⟨p1, hp1, p2, hp2, hc1, hc2, hcan, hne⟩
      have heq := hClosed p1 hp1 p2 hp2 hcan
      rw [hc1, hc2] at heq
      exact absurd heq hne

/-- Single congruence repair step: if a hash-cons collision exists, merge the two classes. -/
def repairStep (g : EGraph) : EGraph :=
  match findCollision g with
  | none          => g
  | some (c1, c2) => { g with rep := mergeClasses g.rep c1 c2 }

/-- Repair step preserves `EGraphWF`. -/
theorem repairStep_wf {g : EGraph} (hWF : EGraphWF g) : EGraphWF (repairStep g) := by
  unfold repairStep
  cases h : findCollision g with
  | none => exact hWF
  | some pair =>
    rcases pair with ⟨c1, c2⟩
    rcases findCollision_some h with ⟨p1, hp1, p2, hp2, hc1, hc2, _, _⟩
    have hc1_lt : c1 < g.numIds := hc1 ▸ (hWF.entriesWF p1 hp1).2
    have hc2_lt : c2 < g.numIds := hc2 ▸ (hWF.entriesWF p2 hp2).2
    exact {
      partWF := mergeClasses_wellFormed hWF.partWF hc1_lt hc2_lt
      entriesWF := hWF.entriesWF
    }

/-- Repair step preserves `EGraphSound` in every AC model. -/
theorem repairStep_sound {α : Type} {I : Interp α} {env : Nat → α} {g : EGraph}
    (hWF : EGraphWF g) (hSound : EGraphSound I env g) :
    EGraphSound I env (repairStep g) := by
  unfold repairStep
  cases h : findCollision g with
  | none => exact hSound
  | some pair =>
    rcases pair with ⟨c1, c2⟩
    rcases findCollision_some h with ⟨p1, hp1, p2, hp2, hc1, hc2, hcan, _⟩
    have h1_wf : NodeWF g.numIds p1.1 := (hWF.entriesWF p1 hp1).1
    have h2_wf : NodeWF g.numIds p2.1 := (hWF.entriesWF p2 hp2).1
    have hc1_lt : c1 < g.numIds := hc1 ▸ (hWF.entriesWF p1 hp1).2
    have hc2_lt : c2 < g.numIds := hc2 ▸ (hWF.entriesWF p2 hp2).2
    have heval_eq : evalNode I env p1.1 = evalNode I env p2.1 :=
      evalNode_eq_of_congruent I hSound.envResp h1_wf h2_wf hcan
    have henv_eq : env c1 = env c2 := by
      rw [← hc1, ← hc2]
      rw [← hSound.entriesSound p1 hp1, ← hSound.entriesSound p2 hp2]
      exact heval_eq
    exact {
      envResp := envRespects_merge hSound.envResp hc1_lt hc2_lt henv_eq
      entriesSound := hSound.entriesSound
    }

/-- Repair step coarsens the equivalence relation. -/
theorem repairStep_coarsens (g : EGraph) (x y : Nat) (h : g.rep x = g.rep y) :
    (repairStep g).rep x = (repairStep g).rep y := by
  unfold repairStep
  cases findCollision g with
  | none => exact h
  | some pair => exact mergeClasses_coarsens g.rep pair.1 pair.2 x y h

/-- Every non-trivial repair step strictly decreases `numClasses` by 1. -/
theorem repairStep_decreases_classes {g : EGraph} (hWF : EGraphWF g)
    {c1 c2 : Nat} (h : findCollision g = some (c1, c2)) :
    numClasses (repairStep g).numIds (repairStep g).rep + 1 = numClasses g.numIds g.rep := by
  unfold repairStep
  rw [h]
  rcases findCollision_some h with ⟨p1, hp1, p2, hp2, hc1, hc2, _, hne⟩
  have hc1_lt : c1 < g.numIds := hc1 ▸ (hWF.entriesWF p1 hp1).2
  have hc2_lt : c2 < g.numIds := hc2 ▸ (hWF.entriesWF p2 hp2).2
  exact numClasses_merge_eq hWF.partWF hc1_lt hc2_lt hne

/-- Executable iterated congruence closure rebuild loop. -/
def rebuildFuel : Nat → EGraph → EGraph
  | 0, g     => g
  | k + 1, g =>
    match findCollision g with
    | none   => g
    | some _ => rebuildFuel k (repairStep g)

/-- Canonical total rebuild using the exact Lyapunov bound `numClasses g.numIds g.rep`. -/
def rebuild (g : EGraph) : EGraph :=
  rebuildFuel (numClasses g.numIds g.rep) g

theorem rebuildFuel_wf {g : EGraph} (hWF : EGraphWF g) (fuel : Nat) :
    EGraphWF (rebuildFuel fuel g) := by
  induction fuel generalizing g with
  | zero => exact hWF
  | succ k ih =>
    unfold rebuildFuel
    cases findCollision g with
    | none => exact hWF
    | some _ => exact ih (repairStep_wf hWF)

theorem rebuildFuel_sound {α : Type} {I : Interp α} {env : Nat → α}
    {g : EGraph} (hWF : EGraphWF g) (hSound : EGraphSound I env g) (fuel : Nat) :
    EGraphSound I env (rebuildFuel fuel g) := by
  induction fuel generalizing g with
  | zero => exact hSound
  | succ k ih =>
    unfold rebuildFuel
    cases findCollision g with
    | none => exact hSound
    | some _ => exact ih (repairStep_wf hWF) (repairStep_sound hWF hSound)

theorem rebuildFuel_coarsens (g : EGraph) (fuel : Nat) (x y : Nat) (h : g.rep x = g.rep y) :
    (rebuildFuel fuel g).rep x = (rebuildFuel fuel g).rep y := by
  induction fuel generalizing g with
  | zero => exact h
  | succ k ih =>
    unfold rebuildFuel
    cases findCollision g with
    | none => exact h
    | some _ => exact ih (repairStep g) (repairStep_coarsens g x y h)

theorem rebuildFuel_numIds (g : EGraph) (fuel : Nat) :
    (rebuildFuel fuel g).numIds = g.numIds := by
  induction fuel generalizing g with
  | zero => rfl
  | succ k ih =>
    unfold rebuildFuel
    cases h : findCollision g with
    | none => rfl
    | some _ =>
      have hStep : (repairStep g).numIds = g.numIds := by
        unfold repairStep; rw [h]
      rw [ih (repairStep g), hStep]

theorem rebuildFuel_numClasses_le {g : EGraph} (hWF : EGraphWF g) (fuel : Nat) :
    numClasses (rebuildFuel fuel g).numIds (rebuildFuel fuel g).rep ≤ numClasses g.numIds g.rep := by
  induction fuel generalizing g with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    unfold rebuildFuel
    cases h : findCollision g with
    | none => exact Nat.le_refl _
    | some pair =>
      dsimp only
      have hDec := repairStep_decreases_classes hWF h
      have hIH := ih (repairStep_wf hWF)
      omega

/-- Guaranteed Convergence & Termination Theorem:
    Whenever `numClasses g.numIds g.rep ≤ fuel`, `rebuildFuel fuel g` is guaranteed
    to reach a true `CongruenceClosed` fixpoint! -/
theorem rebuildFuel_congruenceClosed {g : EGraph} (hWF : EGraphWF g) (fuel : Nat)
    (hBound : numClasses g.numIds g.rep ≤ fuel) :
    CongruenceClosed (rebuildFuel fuel g) := by
  induction fuel generalizing g with
  | zero =>
    unfold rebuildFuel
    cases h : findCollision g with
    | none => exact (findCollision_none_iff_closed g).mp h
    | some pair =>
      have hDec := repairStep_decreases_classes hWF h
      omega
  | succ k ih =>
    unfold rebuildFuel
    cases h : findCollision g with
    | none => exact (findCollision_none_iff_closed g).mp h
    | some pair =>
      dsimp only
      have hDec := repairStep_decreases_classes hWF h
      have hNextBound : numClasses (repairStep g).numIds (repairStep g).rep ≤ k := by omega
      exact ih (repairStep_wf hWF) hNextBound

/-- Main Rebuild Theorem: `rebuild g` always terminates in `≤ numClasses` steps,
    preserving well-formedness, semantic soundness, and establishing `CongruenceClosed`. -/
theorem rebuild_spec {α : Type} {I : Interp α} {env : Nat → α} {g : EGraph}
    (hWF : EGraphWF g) (hSound : EGraphSound I env g) :
    EGraphWF (rebuild g) ∧
    EGraphSound I env (rebuild g) ∧
    CongruenceClosed (rebuild g) :=
  ⟨rebuildFuel_wf hWF _,
   rebuildFuel_sound hWF hSound _,
   rebuildFuel_congruenceClosed hWF _ (Nat.le_refl _)⟩

/-! ## Section 5: AC Flattening, Rewrite Steps & Well-Founded Strong Normalization -/

/-- Apply a sound class merge `a ≡ b` and immediately restore congruence closure. -/
def unionAndRebuild (g : EGraph) (a b : Nat) : EGraph :=
  rebuild { g with rep := mergeClasses g.rep a b }

theorem unionAndRebuild_spec {α : Type} {I : Interp α} {env : Nat → α} {g : EGraph}
    (hWF : EGraphWF g) (hSound : EGraphSound I env g)
    {a b : Nat} (ha : a < g.numIds) (hb : b < g.numIds) (heq : env a = env b) :
    EGraphWF (unionAndRebuild g a b) ∧
    EGraphSound I env (unionAndRebuild g a b) ∧
    CongruenceClosed (unionAndRebuild g a b) ∧
    (unionAndRebuild g a b).rep a = (unionAndRebuild g a b).rep b := by
  let g1 : EGraph := { g with rep := mergeClasses g.rep a b }
  have h1WF : EGraphWF g1 := {
    partWF := mergeClasses_wellFormed hWF.partWF ha hb
    entriesWF := hWF.entriesWF
  }
  have h1Sound : EGraphSound I env g1 := {
    envResp := envRespects_merge hSound.envResp ha hb heq
    entriesSound := hSound.entriesSound
  }
  rcases rebuild_spec h1WF h1Sound with ⟨h2WF, h2Sound, h2Closed⟩
  have hUnif1 : g1.rep a = g1.rep b := mergeClasses_unifies g.rep a b
  have hUnif2 : (unionAndRebuild g a b).rep a = (unionAndRebuild g a b).rep b :=
    rebuildFuel_coarsens g1 (numClasses g1.numIds g1.rep) a b hUnif1
  exact ⟨h2WF, h2Sound, h2Closed, hUnif2⟩

/-- Strictly decreasing class count when unifying two distinct e-classes. -/
theorem unionAndRebuild_decreases_classes {g : EGraph} (hWF : EGraphWF g)
    {a b : Nat} (ha : a < g.numIds) (hb : b < g.numIds) (hne : g.rep a ≠ g.rep b) :
    numClasses (unionAndRebuild g a b).numIds (unionAndRebuild g a b).rep <
      numClasses g.numIds g.rep := by
  unfold unionAndRebuild
  let g1 : EGraph := { g with rep := mergeClasses g.rep a b }
  have h1WF : EGraphWF g1 := {
    partWF := mergeClasses_wellFormed hWF.partWF ha hb
    entriesWF := hWF.entriesWF
  }
  have hDrop : numClasses g1.numIds g1.rep + 1 = numClasses g.numIds g.rep :=
    numClasses_merge_eq hWF.partWF ha hb hne
  have hLe : numClasses (rebuild g1).numIds (rebuild g1).rep ≤ numClasses g1.numIds g1.rep :=
    rebuildFuel_numClasses_le h1WF (numClasses g1.numIds g1.rep)
  exact Nat.lt_of_le_of_lt hLe (by omega)

/-- AC Flattening: given an AC node `ac op (pre ++ c :: post)` where e-class `c`
    already contains `ac op inner`, splicing `inner` in place of `c` yields
    `ac op (pre ++ inner ++ post)` with identical semantic denotation! -/
def flattenAcArgs (pre inner post : List Nat) : List Nat :=
  pre ++ inner ++ post

theorem evalNode_flattenAc {α : Type} (I : Interp α) {env : Nat → α}
    (op : AcOp) (pre inner post : List Nat) (c : Nat)
    (hc : evalNode I env (.ac op inner) = env c) :
    evalNode I env (.ac op (flattenAcArgs pre inner post)) =
      evalNode I env (.ac op (pre ++ c :: post)) := by
  unfold flattenAcArgs evalNode
  simp only [List.map_append, List.map_cons, evalList_append, evalList_cons]
  have hInner : evalList (I.acMonoid op) (inner.map env) = env c := hc
  rw [hInner, (I.acMonoid op).op_assoc]

/-- Adding a flattened AC e-node to an existing e-class `cls` and rebuilding
    preserves well-formedness, semantic soundness, and congruence closure. -/
def addFlattenedAcAndRebuild (g : EGraph) (op : AcOp)
    (pre inner post : List Nat) (cls : Nat) : EGraph :=
  rebuild { g with entries := (.ac op (flattenAcArgs pre inner post), cls) :: g.entries }

theorem addFlattenedAcAndRebuild_spec {α : Type} {I : Interp α} {env : Nat → α}
    {g : EGraph} (hWF : EGraphWF g) (hSound : EGraphSound I env g)
    (op : AcOp) (pre inner post : List Nat) (c cls : Nat)
    (hOuter : (.ac op (pre ++ c :: post), cls) ∈ g.entries)
    (hInner : (.ac op inner, c) ∈ g.entries) :
    EGraphWF (addFlattenedAcAndRebuild g op pre inner post cls) ∧
    EGraphSound I env (addFlattenedAcAndRebuild g op pre inner post cls) ∧
    CongruenceClosed (addFlattenedAcAndRebuild g op pre inner post cls) := by
  have hOuterWF := hWF.entriesWF _ hOuter
  have hInnerWF := hWF.entriesWF _ hInner
  have hFlatWF : NodeWF g.numIds (.ac op (flattenAcArgs pre inner post)) := by
    intro x hx
    unfold flattenAcArgs at hx
    rcases List.mem_append.mp hx with hpre_in | hpost
    · rcases List.mem_append.mp hpre_in with hpre | hin
      · exact hOuterWF.1 x (List.mem_append_left _ hpre)
      · exact hInnerWF.1 x hin
    · exact hOuterWF.1 x (List.mem_append_right _ (List.Mem.tail _ hpost))
  let g1 : EGraph := { g with entries := (.ac op (flattenAcArgs pre inner post), cls) :: g.entries }
  have h1WF : EGraphWF g1 := {
    partWF := hWF.partWF
    entriesWF := by
      intro p hp
      cases hp with
      | head => exact ⟨hFlatWF, hOuterWF.2⟩
      | tail _ hmem => exact hWF.entriesWF p hmem
  }
  have h1Sound : EGraphSound I env g1 := {
    envResp := hSound.envResp
    entriesSound := by
      intro p hp
      cases hp with
      | head =>
        have hcEq : evalNode I env (.ac op inner) = env c := hSound.entriesSound _ hInner
        have hOutEq : evalNode I env (.ac op (pre ++ c :: post)) = env cls :=
          hSound.entriesSound _ hOuter
        rw [evalNode_flattenAc I op pre inner post c hcEq, hOutEq]
      | tail _ hmem => exact hSound.entriesSound p hmem
  }
  exact rebuild_spec h1WF h1Sound

/-- A strict finite AC e-graph rewrite transition: either a sound merge of two distinct
    e-classes (followed by congruence rebuild) or a strict congruence repair step. -/
inductive StrictRewriteStep : EGraph → EGraph → Prop where
  | unionMerge {g : EGraph} (hWF : EGraphWF g)
      {a b : Nat} (ha : a < g.numIds) (hb : b < g.numIds) (hne : g.rep a ≠ g.rep b) :
      StrictRewriteStep g (unionAndRebuild g a b)
  | congruenceRepair {g : EGraph} (hWF : EGraphWF g)
      {c1 c2 : Nat} (hCol : findCollision g = some (c1, c2)) :
      StrictRewriteStep g (repairStep g)

/-- Every `StrictRewriteStep` strictly decreases the Lyapunov potential `numClasses`. -/
theorem strictRewriteStep_measure_lt {g g' : EGraph} (h : StrictRewriteStep g g') :
    numClasses g'.numIds g'.rep < numClasses g.numIds g.rep := by
  cases h with
  | unionMerge hWF ha hb hne =>
    exact unionAndRebuild_decreases_classes hWF ha hb hne
  | congruenceRepair hWF hCol =>
    have hDec := repairStep_decreases_classes hWF hCol
    omega

/-- Strong Normalization (Well-Founded Termination) Theorem:
    The reverse of `StrictRewriteStep` is well-founded, guaranteeing that EVERY
    finite AC e-graph rewriting sequence terminates in finitely many steps! -/
theorem strictRewriteStep_wellFounded :
    WellFounded (fun g' g => StrictRewriteStep g g') := by
  let measure : EGraph → Nat := fun g => numClasses g.numIds g.rep
  have hSub : Subrelation (fun g' g => StrictRewriteStep g g')
      (InvImage (· < ·) measure) :=
    fun h => strictRewriteStep_measure_lt h
  exact Subrelation.wf hSub (InvImage.wf measure Nat.lt_wfRel.wf)

/-- Non-Existence of Infinite Rewrite Chains:
    No infinite sequence of strict AC e-graph rewrite steps can exist. -/
theorem no_infinite_strict_rewrite_chain :
    ¬ ∃ seq : Nat → EGraph, ∀ i, StrictRewriteStep (seq i) (seq (i + 1)) := by
  rintro ⟨seq, hseq⟩
  have hDesc : ∀ k, numClasses (seq k).numIds (seq k).rep + k ≤
      numClasses (seq 0).numIds (seq 0).rep := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      have hStep := strictRewriteStep_measure_lt (hseq m)
      omega
  have hBoom := hDesc (numClasses (seq 0).numIds (seq 0).rep + 1)
  omega

/-- Reflexive-transitive closure of `StrictRewriteStep` with explicit step counter `k`. -/
inductive RewriteSeq : Nat → EGraph → EGraph → Prop where
  | refl (g : EGraph) : RewriteSeq 0 g g
  | step {k : Nat} {g1 g2 g3 : EGraph}
      (h : StrictRewriteStep g1 g2) (hrest : RewriteSeq k g2 g3) :
      RewriteSeq (k + 1) g1 g3

/-- Exact Finite Step Bound: any `k`-step rewrite sequence from `g` satisfies
    `k ≤ numClasses g.numIds g.rep ≤ g.numIds`. -/
theorem rewriteSeq_step_bound {k : Nat} {g g' : EGraph} (h : RewriteSeq k g g') :
    k ≤ numClasses g.numIds g.rep := by
  induction h with
  | refl g => exact Nat.zero_le _
  | step hStep _ ih =>
    have hLt := strictRewriteStep_measure_lt hStep
    omega

theorem rewriteSeq_le_numIds {k : Nat} {g g' : EGraph} (h : RewriteSeq k g g') :
    k ≤ g.numIds :=
  Nat.le_trans (rewriteSeq_step_bound h) (numClasses_le g.numIds g.rep)

/-! ## Section 6: Concrete Executable Witnesses (`rfl` / `decide`) -/

/-- Standard integer addition forms an `AcMonoid Int`. -/
def intAddMonoid : AcMonoid Int where
  op := (· + ·)
  unit := 0
  op_assoc := Int.add_assoc
  op_comm := Int.add_comm
  op_unit_left := Int.zero_add
  op_unit_right := Int.add_zero

/-- Standard integer multiplication forms an `AcMonoid Int`. -/
def intMulMonoid : AcMonoid Int where
  op := (· * ·)
  unit := 1
  op_assoc := Int.mul_assoc
  op_comm := Int.mul_comm
  op_unit_left := Int.one_mul
  op_unit_right := Int.mul_one

/-- Witness 1: Permuted AC argument lists `[2, 0, 1]` and `[0, 1, 2]` canonicalize
    to the exact same hash-cons key. -/
theorem witness_ac_perm_canon :
    canonNode initRep (.ac .add [2, 0, 1]) = canonNode initRep (.ac .add [0, 1, 2]) := by
  rfl

/-- Witness 2: Cascading congruence closure across a 7-class e-graph.
    Classes:
      0 = leaf 10, 1 = leaf 20, 2 = leaf 30
      3 = ac add [0, 1]
      4 = ac add [2, 0]
      5 = unary 7 3
      6 = unary 7 4
    Once classes 1 and 2 are merged (`1 ≡ 2`), `ac add [0, 1]` and `ac add [2, 0]`
    collide modulo commutativity (`[0, 1]` = `[0, 1]`), unifying `3 ≡ 4`, which in turn
    causes `unary 7 3` and `unary 7 4` to collide, unifying `5 ≡ 6`! -/
def witnessGraphInit : EGraph :=
  { numIds := 7
    rep := initRep
    entries :=
      [ (.leaf 10, 0)
      , (.leaf 20, 1)
      , (.leaf 30, 2)
      , (.ac .add [0, 1], 3)
      , (.ac .add [2, 0], 4)
      , (.unary 7 3, 5)
      , (.unary 7 4, 6)
      ] }

def witnessGraphAfterMerge : EGraph :=
  unionAndRebuild witnessGraphInit 1 2

theorem witness_initial_classes :
    numClasses witnessGraphInit.numIds witnessGraphInit.rep = 7 := by
  decide

theorem witness_cascade_unifies_ac_parents :
    witnessGraphAfterMerge.rep 3 = witnessGraphAfterMerge.rep 4 := by
  decide

theorem witness_cascade_unifies_grandparents :
    witnessGraphAfterMerge.rep 5 = witnessGraphAfterMerge.rep 6 := by
  decide

theorem witness_cascade_congruence_closed :
    findCollision witnessGraphAfterMerge = none := by
  decide

theorem witness_cascade_final_classes :
    numClasses witnessGraphAfterMerge.numIds witnessGraphAfterMerge.rep = 4 := by
  decide

/-- Witness 3: AC flattening merges nested `add(0, add(1, 2))` with `add(2, 0, 1)`. -/
def witnessNestedGraph : EGraph :=
  { numIds := 6
    rep := initRep
    entries :=
      [ (.leaf 1, 0)
      , (.leaf 2, 1)
      , (.leaf 3, 2)
      , (.ac .add [1, 2], 3)
      , (.ac .add [0, 3], 4)
      , (.ac .add [2, 0, 1], 5)
      ] }

def witnessFlattenedGraph : EGraph :=
  addFlattenedAcAndRebuild witnessNestedGraph .add [0] [1, 2] [] 4

theorem witness_flatten_unifies_nested_with_flat :
    witnessFlattenedGraph.rep 4 = witnessFlattenedGraph.rep 5 := by
  decide

theorem witness_flatten_congruence_closed :
    findCollision witnessFlattenedGraph = none := by
  decide

/-! ## Section 7: Negative Counterexample Theorems -/

/-- Counterexample 1: Non-associative operator (`Int.sub`) breaks AC flattening soundness.
    Reassociating `(10 - 3) - 2` to `10 - (3 - 2)` changes the value from `5` to `9`. -/
theorem counterexample_sub_not_assoc :
    ∃ a b c : Int, (a - b) - c ≠ a - (b - c) :=
  ⟨10, 3, 2, by decide⟩

/-- Counterexample 2: Associative-but-non-commutative 2×2 integer matrix multiplication.
    Proves that associativity + identity alone does NOT justify AC argument sorting! -/
structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq, Repr

def mat2Mul (x y : Mat2) : Mat2 :=
  { a11 := x.a11 * y.a11 + x.a12 * y.a21
    a12 := x.a11 * y.a12 + x.a12 * y.a22
    a21 := x.a21 * y.a11 + x.a22 * y.a21
    a22 := x.a21 * y.a12 + x.a22 * y.a22 }

theorem mat2Mul_assoc (x y z : Mat2) :
    mat2Mul (mat2Mul x y) z = mat2Mul x (mat2Mul y z) := by
  cases x; cases y; cases z
  simp only [mat2Mul, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega

theorem counterexample_mat2_assoc_not_comm :
    ∃ A B : Mat2, mat2Mul A B ≠ mat2Mul B A :=
  ⟨⟨1, 1, 0, 1⟩, ⟨1, 0, 1, 1⟩, by decide⟩

/-- Counterexample 3: Commutative-but-non-associative integer midpoint `(x + y) / 2`.
    Proves that commutativity alone does NOT justify AC flattening! -/
def intMidpoint (x y : Int) : Int := (x + y) / 2

theorem intMidpoint_comm (x y : Int) : intMidpoint x y = intMidpoint y x := by
  unfold intMidpoint
  rw [Int.add_comm]

theorem counterexample_midpoint_comm_not_assoc :
    ∃ a b c : Int, intMidpoint (intMidpoint a b) c ≠ intMidpoint a (intMidpoint b c) :=
  ⟨0, 2, 4, by decide⟩

/-- Counterexample 4: Without post-merge congruence rebuilding, merging child classes
    can leave an e-graph violating `CongruenceClosed`. -/
def witnessUnrebuiltGraph : EGraph :=
  { witnessGraphInit with rep := mergeClasses witnessGraphInit.rep 1 2 }

theorem counterexample_unrebuilt_violates_congruence :
    ¬ CongruenceClosed witnessUnrebuiltGraph := by
  intro hClosed
  have hNone : findCollision witnessUnrebuiltGraph = none :=
    (findCollision_none_iff_closed witnessUnrebuiltGraph).mpr hClosed
  have hSome : findCollision witnessUnrebuiltGraph = some (3, 4) := by decide
  rw [hSome] at hNone
  cases hNone

/-- Counterexample 5: Unbounded e-class allocation breaks termination.
    If rewriting is permitted to allocate a fresh e-class at each step (`numIds` grows),
    an infinite strictly-growing chain of well-formed e-graphs exists. -/
def growGraph (k : Nat) : EGraph :=
  { numIds := k + 1
    rep := initRep
    entries := [(.leaf k, k)] }

theorem counterexample_unbounded_alloc_infinite_chain :
    ∃ seq : Nat → EGraph,
      (∀ i, EGraphWF (seq i)) ∧
      (∀ i, (seq i).numIds < (seq (i + 1)).numIds) ∧
      (∀ i, numClasses (seq i).numIds (seq i).rep <
            numClasses (seq (i + 1)).numIds (seq (i + 1)).rep) := by
  refine ⟨growGraph, ?_, ?_, ?_⟩
  · intro i
    exact {
      partWF := initRep_wf (i + 1)
      entriesWF := by
        intro p hp
        cases hp with
        | head => exact ⟨trivial, Nat.lt_succ_self i⟩
        | tail _ hnil => cases hnil
    }
  · intro i
    exact Nat.lt_succ_self (i + 1)
  · intro i
    have hInit : ∀ n, countRootsAux initRep n = n := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih =>
        unfold countRootsAux
        simp [initRep, ih]
    unfold growGraph numClasses
    rw [hInit (i + 1), hInit (i + 2)]
    exact Nat.lt_succ_self (i + 1)

end ZedVerify.AcEgraphHashconsTerminationSound
