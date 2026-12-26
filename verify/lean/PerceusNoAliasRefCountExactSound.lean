/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w83_lean_10_perceus_zero_alias`):
  Zero-Aliasing Value-DAG Perceus Exact Reference-Counting Completeness
  (Zero Leaks, Zero Cycles, Zero Use-After-Free, Exact Last-Use Reclamation)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PerceusNoAliasRefCountExactSound.lean

  Self-contained, zero-import, zero-trust Lean 4.36.0 formalization proving:
    Part 1 — Multiset Counting & Root-List Helpers
    Part 2 — Value-DAG Heap Model, Strict Single-Write DAG Order & Acyclicity
    Part 3 — Exact Reference-Count Accounting & Perceus Well-Formedness
    Part 4 — Master Completeness: `live st p ↔ Reachable st p` (Zero Leaks & Zero UAF)
    Part 5 — Total Perceus Operational Semantics (`alloc`, `dup`, `read`, `project`,
             `uniqueUpdate`, and Exact Immediate `drop` Cascade)
    Part 6 — Exact Last-Use Reclamation, Multi-Step Program Completeness & Total Drain
    Part 7 — Fail-Closed Negative Controls & Executable Diamond-DAG Witnesses
    Part 8 — Composed Master Soundness Theorem & Kernel Axiom Audit

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/PerceusNoAliasRefCountExactSound.lean
-/

namespace ZedVerify.PerceusNoAliasRefCountExactSound

/-! ============================================================================
    Part 1: Multiset Counting & Root-List Helpers
    ============================================================================ -/

/-- Exact multiplicity of object ID `x` in list `xs`. -/
def countOcc (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if y == x then 1 else 0) + countOcc x ys

/-- Remove a single occurrence of `x` from `xs` (no-op if absent). -/
def removeOne (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y == x then ys else y :: removeOne x ys

theorem countOcc_nil (x : Nat) : countOcc x [] = 0 := rfl

theorem countOcc_cons_eq (x : Nat) (xs : List Nat) :
    countOcc x (x :: xs) = 1 + countOcc x xs := by
  simp [countOcc]

theorem countOcc_cons_ne {x y : Nat} (hne : y ≠ x) (xs : List Nat) :
    countOcc x (y :: xs) = countOcc x xs := by
  simp [countOcc, hne]

theorem countOcc_append (x : Nat) : ∀ xs ys : List Nat,
    countOcc x (xs ++ ys) = countOcc x xs + countOcc x ys
  | [], _ => by simp [countOcc]
  | _ :: xs, ys => by
      simp only [List.cons_append, countOcc, countOcc_append x xs ys]
      omega

theorem countOcc_pos_iff_mem (x : Nat) : ∀ xs : List Nat,
    countOcc x xs ≥ 1 ↔ x ∈ xs
  | [] => by simp [countOcc]
  | y :: ys => by
      by_cases h : y = x
      · subst h
        simp [countOcc]
      · simp only [countOcc, beq_iff_eq, h, ↓reduceIte, Nat.zero_add, List.mem_cons]
        exact ⟨fun hc => Or.inr ((countOcc_pos_iff_mem x ys).mp hc),
               fun hm => hm.elim (fun heq => False.elim (h heq.symm))
                                 (countOcc_pos_iff_mem x ys).mpr⟩

theorem countOcc_eq_zero_iff_not_mem (x : Nat) (xs : List Nat) :
    countOcc x xs = 0 ↔ x ∉ xs := by
  have h := countOcc_pos_iff_mem x xs
  constructor
  · intro hz hmem
    have hpos := h.mpr hmem
    omega
  · intro hnot
    by_cases hz : countOcc x xs = 0
    · exact hz
    · exact False.elim (hnot (h.mp (by omega)))

theorem countOcc_removeOne_eq (x : Nat) : ∀ xs : List Nat,
    x ∈ xs → countOcc x (removeOne x xs) + 1 = countOcc x xs
  | [], h => by cases h
  | y :: ys, h => by
      by_cases hy : y = x
      · subst hy
        simp [removeOne, countOcc]
        omega
      · simp only [removeOne, beq_iff_eq, hy, ↓reduceIte, countOcc, Nat.zero_add]
        have hmem : x ∈ ys := by
          rcases List.mem_cons.mp h with heq | htail
          · exact False.elim (hy heq.symm)
          · exact htail
        exact countOcc_removeOne_eq x ys hmem

theorem countOcc_removeOne_ne {x z : Nat} (hne : z ≠ x) : ∀ xs : List Nat,
    countOcc z (removeOne x xs) = countOcc z xs
  | [] => rfl
  | y :: ys => by
      by_cases hyx : y = x
      · subst hyx
        have hnez : y ≠ z := fun h => hne h.symm
        simp [removeOne, countOcc, hnez]
      · simp only [removeOne, beq_iff_eq, hyx, ↓reduceIte, countOcc]
        rw [countOcc_removeOne_ne hne ys]

theorem mem_of_mem_removeOne {x z : Nat} : ∀ {xs : List Nat},
    z ∈ removeOne x xs → z ∈ xs
  | [], h => by simp [removeOne] at h
  | y :: ys, h => by
      by_cases hyx : y = x
      · subst hyx
        simp [removeOne] at h
        exact List.mem_cons_of_mem y h
      · simp only [removeOne, beq_iff_eq, hyx, ↓reduceIte, List.mem_cons] at h ⊢
        rcases h with rfl | htail
        · exact Or.inl rfl
        · exact Or.inr (mem_of_mem_removeOne htail)

theorem countOcc_removeOne_sub (x : Nat) (xs : List Nat) (hmem : x ∈ xs) :
    countOcc x (removeOne x xs) = countOcc x xs - 1 := by
  have h := countOcc_removeOne_eq x xs hmem
  omega

/-! ============================================================================
    Part 2: Value-DAG Heap Model, Strict Single-Write DAG Order & Acyclicity
    ============================================================================ -/

/-- A heap-allocated immutable value node with an exact Perceus reference count,
    a list of child object references, and an integer payload. -/
structure Node where
  rc : Nat
  children : List Nat
  payload : Nat
  deriving DecidableEq, Repr

/-- Total map from object IDs (`Nat`) to optional live heap nodes. -/
abbrev Heap := Nat → Option Node

/-- Functional point update on a heap. -/
def setHeap (h : Heap) (p : Nat) (v : Option Node) : Heap :=
  fun q => if q == p then v else h q

theorem setHeap_eq (h : Heap) (p : Nat) (v : Option Node) :
    setHeap h p v p = v := by
  simp [setHeap]

theorem setHeap_ne (h : Heap) {p q : Nat} (hne : q ≠ p) (v : Option Node) :
    setHeap h p v q = h q := by
  simp [setHeap, hne]

/-- Reference count stored at `p` in heap `h` (`0` if unallocated/freed). -/
def rcOfHeap (h : Heap) (p : Nat) : Nat :=
  match h p with
  | none => 0
  | some n => n.rc

/-- Child pointer list of `p` in heap `h` (`[]` if unallocated/freed). -/
def childrenOfHeap (h : Heap) (p : Nat) : List Nat :=
  match h p with
  | none => []
  | some n => n.children

/-- Exact heap-internal incoming reference count for `p` from all nodes `< bound`. -/
def heapInDeg (h : Heap) : Nat → Nat → Nat
  | 0, _ => 0
  | bound + 1, p => heapInDeg h bound p + countOcc p (childrenOfHeap h bound)

/-- Sum of reference counts across all live nodes `< bound` (strict drop-cascade measure). -/
def totalRc (h : Heap) : Nat → Nat
  | 0 => 0
  | bound + 1 => totalRc h bound + rcOfHeap h bound

/-- Complete Perceus machine state: fresh allocation watermark, root list, and heap. -/
structure State where
  nextId : Nat
  roots : List Nat
  heap : Heap

/-- Empty initial state with no allocations and no roots. -/
def emptyState : State :=
  { nextId := 0, roots := [], heap := fun _ => none }

/-- Object `p` is currently live (allocated and not yet freed) in `st`. -/
def live (st : State) (p : Nat) : Prop :=
  (st.heap p).isSome = true

theorem live_iff_exists (st : State) (p : Nat) :
    live st p ↔ ∃ n, st.heap p = some n := by
  unfold live
  cases st.heap p with
  | none => simp
  | some n => simp

/-- Stored reference count of `p` in `st`. -/
def rcOf (st : State) (p : Nat) : Nat :=
  rcOfHeap st.heap p

/-- Exact total incoming reference count of `p` (roots + live heap parents). -/
def totalInDeg (st : State) (p : Nat) : Nat :=
  countOcc p st.roots + heapInDeg st.heap st.nextId p

/-- Strict single-write value-DAG discipline:
    every live node has ID `< nextId`, every root has ID `< nextId`,
    and every child edge strictly decreases object ID (`c < p`). -/
structure AcyclicDAG (nextId : Nat) (roots : List Nat) (h : Heap) : Prop where
  bounded : ∀ p, p ≥ nextId → h p = none
  rootsBound : ∀ r ∈ roots, r < nextId
  dagOrder : ∀ p n, h p = some n → ∀ c ∈ n.children, c < p

/-- Directed reachability path in heap `h` through live nodes. -/
inductive Path (h : Heap) : Nat → Nat → Prop where
  | refl : ∀ p n, h p = some n → Path h p p
  | step : ∀ p n c q, h p = some n → c ∈ n.children → Path h c q → Path h p q

/-- Object `q` is reachable from at least one live root in `st`. -/
def Reachable (st : State) (q : Nat) : Prop :=
  ∃ r ∈ st.roots, Path st.heap r q

theorem path_start_live {h : Heap} {p q : Nat} (hp : Path h p q) :
    (h p).isSome = true := by
  cases hp with
  | refl _ n hnode => simp [hnode]
  | step _ n _ _ hnode _ _ => simp [hnode]

theorem path_end_live {h : Heap} {p q : Nat} (hp : Path h p q) :
    (h q).isSome = true := by
  induction hp with
  | refl _ n hnode => simp [hnode]
  | step _ _ _ _ _ _ _ ih => exact ih

theorem path_trans {h : Heap} {a b c : Nat}
    (hab : Path h a b) (hbc : Path h b c) : Path h a c := by
  induction hab with
  | refl _ _ _ => exact hbc
  | step p n x _ hnode hmem _ ih => exact Path.step p n x c hnode hmem (ih hbc)

/-- Every path in a strict single-write DAG is non-increasing in object ID. -/
theorem path_le_of_dag {nextId : Nat} {roots : List Nat} {h : Heap}
    (hdag : AcyclicDAG nextId roots h) {p q : Nat} (hp : Path h p q) :
    q ≤ p := by
  induction hp with
  | refl _ _ _ => exact Nat.le_refl _
  | step p n c _ hnode hmem _ ih =>
      have hlt : c < p := hdag.dagOrder p n hnode c hmem
      omega

/-- **No-Cycles Theorem:** In any strict single-write value DAG, no non-trivial
    cycle `p → c →* p` can exist. -/
theorem dag_no_cycles {nextId : Nat} {roots : List Nat} {h : Heap}
    (hdag : AcyclicDAG nextId roots h) {p c : Nat} {n : Node}
    (hnode : h p = some n) (hmem : c ∈ n.children) (hback : Path h c p) :
    False := by
  have hlt : c < p := hdag.dagOrder p n hnode c hmem
  have hle : p ≤ c := path_le_of_dag hdag hback
  omega

/-- Helper: positive `heapInDeg` implies existence of a live parent `< bound` pointing to `p`. -/
theorem exists_parent_of_heapInDeg_pos (h : Heap) : ∀ (bound p : Nat),
    heapInDeg h bound p ≥ 1 →
    ∃ parent n, parent < bound ∧ h parent = some n ∧ p ∈ n.children
  | 0, _, hpos => by simp [heapInDeg] at hpos
  | bound + 1, p, hpos => by
      simp only [heapInDeg] at hpos
      by_cases hlast : countOcc p (childrenOfHeap h bound) ≥ 1
      · cases hnode : h bound with
        | none =>
            simp [childrenOfHeap, hnode, countOcc] at hlast
        | some n =>
            simp only [childrenOfHeap, hnode] at hlast
            have hmem : p ∈ n.children := (countOcc_pos_iff_mem p n.children).mp hlast
            exact ⟨bound, n, Nat.lt_succ_self bound, hnode, hmem⟩
      · have hprev : heapInDeg h bound p ≥ 1 := by omega
        rcases exists_parent_of_heapInDeg_pos h bound p hprev with ⟨parent, n, hlt, hnode, hmem⟩
        exact ⟨parent, n, Nat.lt_succ_of_lt hlt, hnode, hmem⟩

/-- Helper: `heapInDeg = 0` means no live node `< bound` has `p` as a child. -/
theorem no_parent_of_heapInDeg_zero (h : Heap) (bound p : Nat)
    (hzero : heapInDeg h bound p = 0) :
    ∀ parent n, parent < bound → h parent = some n → p ∉ n.children := by
  intro parent n hlt hnode hmem
  have hpos : heapInDeg h bound p ≥ 1 := by
    clear hzero
    induction bound with
    | zero => omega
    | succ k ih =>
        simp only [heapInDeg]
        by_cases heq : parent = k
        · subst heq
          have hc : countOcc p (childrenOfHeap h parent) ≥ 1 := by
            simp only [childrenOfHeap, hnode]
            exact (countOcc_pos_iff_mem p n.children).mpr hmem
          omega
        · have hlt' : parent < k := by omega
          have := ih hlt'
          omega
  omega

/-- Helper: `heapInDeg` is invariant when only the `rc` or `payload` of a node changes
    (i.e. `childrenOfHeap` agrees on all indices `< bound`). -/
theorem heapInDeg_congr_children (h1 h2 : Heap) : ∀ (bound p : Nat),
    (∀ i, i < bound → childrenOfHeap h1 i = childrenOfHeap h2 i) →
    heapInDeg h1 bound p = heapInDeg h2 bound p
  | 0, _, _ => rfl
  | bound + 1, p, hEq => by
      simp only [heapInDeg]
      rw [heapInDeg_congr_children h1 h2 bound p (fun i hi => hEq i (Nat.lt_succ_of_lt hi))]
      rw [hEq bound (Nat.lt_succ_self bound)]

/-- Helper: freeing node `x < bound` subtracts `countOcc p (childrenOfHeap h x)` from `heapInDeg`. -/
theorem heapInDeg_free_node (h : Heap) (x : Nat) : ∀ (bound p : Nat),
    x < bound →
    heapInDeg (setHeap h x none) bound p + countOcc p (childrenOfHeap h x) =
      heapInDeg h bound p
  | 0, _, hlt => by omega
  | bound + 1, p, hlt => by
      simp only [heapInDeg]
      by_cases heq : x = bound
      · subst heq
        have hcongr : heapInDeg (setHeap h x none) x p = heapInDeg h x p := by
          apply heapInDeg_congr_children
          intro i hi
          have hne : i ≠ x := by omega
          simp [childrenOfHeap, setHeap_ne h hne]
        have hnone : childrenOfHeap (setHeap h x none) x = [] := by
          simp [childrenOfHeap, setHeap_eq]
        rw [hcongr, hnone, countOcc_nil]
        omega
      · have hlt' : x < bound := by omega
        have hne : bound ≠ x := fun h => heq h.symm
        have hsame : childrenOfHeap (setHeap h x none) bound = childrenOfHeap h bound := by
          simp [childrenOfHeap, setHeap_ne h hne]
        have ih := heapInDeg_free_node h x bound p hlt'
        rw [hsame]
        omega

/-- Helper: `totalRc` is positive whenever some live node `< bound` has `rc ≥ 1`. -/
theorem totalRc_pos_of_live (h : Heap) : ∀ (bound x : Nat) (n : Node),
    x < bound → h x = some n → n.rc ≥ 1 → totalRc h bound ≥ 1
  | 0, _, _, hlt, _, _ => by omega
  | bound + 1, x, n, hlt, hnode, hrc => by
      simp only [totalRc]
      by_cases heq : x = bound
      · subst heq
        simp only [rcOfHeap, hnode]
        omega
      · have hlt' : x < bound := by omega
        have ih := totalRc_pos_of_live h bound x n hlt' hnode hrc
        omega

/-- Helper: decrementing `rc` of node `x < bound` by 1 decreases `totalRc` by 1. -/
theorem totalRc_dec_node (h : Heap) (x : Nat) (n : Node) (hnode : h x = some n)
    (hrc : n.rc ≥ 1) : ∀ (bound : Nat),
    x < bound →
    totalRc (setHeap h x (some { n with rc := n.rc - 1 })) bound + 1 = totalRc h bound
  | 0, hlt => by omega
  | bound + 1, hlt => by
      simp only [totalRc]
      by_cases heq : x = bound
      · subst heq
        have hcongr :
            totalRc (setHeap h x (some { n with rc := n.rc - 1 })) x = totalRc h x := by
          clear hlt
          induction x with
          | zero => rfl
          | succ k ih =>
              have hpref : ∀ m, m ≤ k + 1 →
                  totalRc (setHeap h (k + 1) (some { n with rc := n.rc - 1 })) m = totalRc h m := by
                intro m hm
                induction m with
                | zero => rfl
                | succ j ihj =>
                    simp only [totalRc]
                    have hne : j ≠ k + 1 := by omega
                    rw [ihj (by omega)]
                    simp [rcOfHeap, setHeap_ne h hne]
              exact hpref (k + 1) (Nat.le_refl _)
        rw [hcongr]
        simp only [rcOfHeap, setHeap_eq, hnode]
        omega
      · have hlt' : x < bound := by omega
        have hne : bound ≠ x := fun h => heq h.symm
        have ih := totalRc_dec_node h x n hnode hrc bound hlt'
        have hrcEq :
            rcOfHeap (setHeap h x (some { n with rc := n.rc - 1 })) bound = rcOfHeap h bound := by
          simp [rcOfHeap, setHeap_ne h hne]
        rw [hrcEq]
        omega

/-- Helper: freeing node `x < bound` with `rc = 1` decreases `totalRc` by 1. -/
theorem totalRc_free_rc1 (h : Heap) (x : Nat) (n : Node) (hnode : h x = some n)
    (hrc1 : n.rc = 1) : ∀ (bound : Nat),
    x < bound →
    totalRc (setHeap h x none) bound + 1 = totalRc h bound
  | 0, hlt => by omega
  | bound + 1, hlt => by
      simp only [totalRc]
      by_cases heq : x = bound
      · subst heq
        have hpref : ∀ m, m ≤ x → totalRc (setHeap h x none) m = totalRc h m := by
          intro m hm
          induction m with
          | zero => rfl
          | succ j ihj =>
              simp only [totalRc]
              have hne : j ≠ x := by omega
              rw [ihj (by omega)]
              simp [rcOfHeap, setHeap_ne h hne]
        rw [hpref x (Nat.le_refl x)]
        simp only [rcOfHeap, setHeap_eq, hnode, hrc1]
      · have hlt' : x < bound := by omega
        have hne : bound ≠ x := fun h => heq h.symm
        have ih := totalRc_free_rc1 h x n hnode hrc1 bound hlt'
        have hrcEq : rcOfHeap (setHeap h x none) bound = rcOfHeap h bound := by
          simp [rcOfHeap, setHeap_ne h hne]
        rw [hrcEq]
        omega

/-! ============================================================================
    Part 3: Exact Reference-Count Accounting & Perceus Well-Formedness
    ============================================================================ -/

/-- Full Perceus invariant on a single-write value-DAG machine state:
    1. `dag`: strict single-write DAG order (`c < p`) and allocation bounds.
    2. `rootsLive`: every root points to a live heap node (zero dangling roots).
    3. `childrenLive`: every child pointer of a live node points to a live node.
    4. `rcPos`: every live node has `rc ≥ 1`.
    5. `rcExact`: every object's stored `rc` equals its exact incoming edge count
       (roots + live heap parents). -/
structure WF (st : State) : Prop where
  dag : AcyclicDAG st.nextId st.roots st.heap
  rootsLive : ∀ r ∈ st.roots, live st r
  childrenLive : ∀ p n, st.heap p = some n → ∀ c ∈ n.children, live st c
  rcPos : ∀ p n, st.heap p = some n → n.rc ≥ 1
  rcExact : ∀ p, rcOf st p = totalInDeg st p

theorem wf_emptyState : WF emptyState where
  dag := {
    bounded := fun _ _ => rfl
    rootsBound := fun _ h => by cases h
    dagOrder := fun _ _ h => by cases h
  }
  rootsLive := fun _ h => by cases h
  childrenLive := fun _ _ h => by cases h
  rcPos := fun _ _ h => by cases h
  rcExact := fun _ => rfl

/-- Zero-Aliasing Uniqueness Lemma:
    If `p ∈ st.roots` and `rcOf st p = 1`, then `p` appears **exactly once** in
    `st.roots` and has **zero** live heap parents — so `p` has zero aliases anywhere! -/
theorem rc_one_root_zero_alias {st : State} (hwf : WF st) {p : Nat}
    (hmem : p ∈ st.roots) (hrc1 : rcOf st p = 1) :
    countOcc p st.roots = 1 ∧
    heapInDeg st.heap st.nextId p = 0 ∧
    (∀ parent n, parent < st.nextId → st.heap parent = some n → p ∉ n.children) := by
  have hexact := hwf.rcExact p
  unfold totalInDeg at hexact
  have hrootPos : countOcc p st.roots ≥ 1 := (countOcc_pos_iff_mem p st.roots).mpr hmem
  have hcount1 : countOcc p st.roots = 1 := by omega
  have hheap0 : heapInDeg st.heap st.nextId p = 0 := by omega
  exact ⟨hcount1, hheap0, no_parent_of_heapInDeg_zero st.heap st.nextId p hheap0⟩

/-! ============================================================================
    Part 4: Master Completeness (`live ↔ Reachable`): Zero Leaks & Zero UAF
    ============================================================================ -/

/-- **Zero Use-After-Free / Zero Dangling Pointers:**
    Every object reachable from roots is live in the heap. -/
theorem reachable_implies_live {st : State} {q : Nat} (hreach : Reachable st q) :
    live st q := by
  rcases hreach with ⟨_, _, hp⟩
  exact path_end_live hp

/-- **Zero Memory Leaks (Strong Induction on DAG Depth `nextId - p`):**
    In any well-formed single-write value DAG with exact Perceus reference counts,
    EVERY live heap object is reachable from the current roots. -/
theorem live_implies_reachable_aux {st : State} (hwf : WF st) :
    ∀ (d p : Nat), st.nextId - p ≤ d → live st p → Reachable st p
  | 0, p, hdist, hlive => by
      rcases (live_iff_exists st p).mp hlive with ⟨n, hnode⟩
      have hlt : p < st.nextId := by
        by_cases hge : p ≥ st.nextId
        · have hnone := hwf.dag.bounded p hge
          rw [hnone] at hnode
          cases hnode
        · omega
      omega
  | d + 1, p, hdist, hlive => by
      rcases (live_iff_exists st p).mp hlive with ⟨n, hnode⟩
      have hlt : p < st.nextId := by
        by_cases hge : p ≥ st.nextId
        · have hnone := hwf.dag.bounded p hge
          rw [hnone] at hnode
          cases hnode
        · omega
      have hrcPos : rcOf st p ≥ 1 := by
        simp only [rcOf, rcOfHeap, hnode]
        exact hwf.rcPos p n hnode
      have hexact : rcOf st p = countOcc p st.roots + heapInDeg st.heap st.nextId p :=
        hwf.rcExact p
      by_cases hroot : countOcc p st.roots ≥ 1
      · have hmem : p ∈ st.roots := (countOcc_pos_iff_mem p st.roots).mp hroot
        exact ⟨p, hmem, Path.refl p n hnode⟩
      · have hheapPos : heapInDeg st.heap st.nextId p ≥ 1 := by omega
        rcases exists_parent_of_heapInDeg_pos st.heap st.nextId p hheapPos with
          ⟨parent, pn, hparentLt, hparentNode, hchildMem⟩
        have hdagLt : p < parent := hwf.dag.dagOrder parent pn hparentNode p hchildMem
        have hparentDist : st.nextId - parent ≤ d := by omega
        have hparentLive : live st parent := (live_iff_exists st parent).mpr ⟨pn, hparentNode⟩
        rcases live_implies_reachable_aux hwf d parent hparentDist hparentLive with
          ⟨r, hrMem, hrPath⟩
        have hstep : Path st.heap parent p :=
          Path.step parent pn p p hparentNode hchildMem (Path.refl p n hnode)
        exact ⟨r, hrMem, path_trans hrPath hstep⟩

theorem live_implies_reachable {st : State} (hwf : WF st) {p : Nat} (hlive : live st p) :
    Reachable st p :=
  live_implies_reachable_aux hwf (st.nextId - p) p (Nat.le_refl _) hlive

/-- **Exact Perceus Reference-Counting Completeness (`live == reachable`):**
    Under Zed's cycle-free single-write value DAG discipline, the set of live
    heap objects equals the exact set of reachable objects — zero leaks and
    zero dangling pointers / use-after-free. -/
theorem live_iff_reachable {st : State} (hwf : WF st) (p : Nat) :
    live st p ↔ Reachable st p :=
  ⟨live_implies_reachable hwf, reachable_implies_live⟩

/-- **Total Reclamation on Empty Roots:**
    When no roots remain, EVERY heap slot is `none` (0 leaked objects). -/
theorem empty_roots_empty_heap {st : State} (hwf : WF st) (hempty : st.roots = []) :
    ∀ p, st.heap p = none := by
  intro p
  cases hnode : st.heap p with
  | none => rfl
  | some n =>
      have hlive : live st p := (live_iff_exists st p).mpr ⟨n, hnode⟩
      rcases live_implies_reachable hwf hlive with ⟨r, hrmem, _⟩
      rw [hempty] at hrmem
      cases hrmem

/-! ============================================================================
    Part 5: Total Perceus Operational Semantics
    ============================================================================ -/

/-- Increment reference count of a single live node `p` by 1. -/
def incOne (h : Heap) (p : Nat) : Heap :=
  match h p with
  | none => h
  | some n => setHeap h p (some { n with rc := n.rc + 1 })

/-- Increment reference counts of all object IDs in `cs` (respecting duplicates). -/
def incList (h : Heap) : List Nat → Heap
  | [] => h
  | c :: cs => incList (incOne h c) cs

theorem incOne_children (h : Heap) (p q : Nat) :
    childrenOfHeap (incOne h p) q = childrenOfHeap h q := by
  unfold incOne
  cases hnode : h p with
  | none => rfl
  | some n =>
      by_cases hqp : q = p
      · subst hqp
        simp [childrenOfHeap, setHeap_eq, hnode]
      · simp [childrenOfHeap, setHeap_ne h hqp]

theorem incOne_isSome (h : Heap) (p q : Nat) :
    (incOne h p q).isSome = (h q).isSome := by
  unfold incOne
  cases hnode : h p with
  | none => rfl
  | some n =>
      by_cases hqp : q = p
      · subst hqp
        simp [setHeap_eq, hnode]
      · simp [setHeap_ne h hqp]

theorem incOne_none_iff (h : Heap) (p q : Nat) :
    incOne h p q = none ↔ h q = none := by
  unfold incOne
  cases hnode : h p with
  | none => rfl
  | some n =>
      by_cases hqp : q = p
      · subst hqp
        simp [setHeap_eq, hnode]
      · simp [setHeap_ne h hqp]

theorem incOne_rc (h : Heap) (p q : Nat) (hlive : (h p).isSome = true) :
    rcOfHeap (incOne h p) q = rcOfHeap h q + (if p == q then 1 else 0) := by
  cases hnode : h p with
  | none => simp [hnode] at hlive
  | some n =>
      unfold incOne
      rw [hnode]
      by_cases hqp : q = p
      · subst hqp
        simp [rcOfHeap, setHeap_eq, hnode]
      · have hpq : ¬ (p = q) := fun h => hqp h.symm
        simp [rcOfHeap, setHeap_ne h hqp, hpq]

theorem incOne_rcPos (h : Heap) (p : Nat)
    (hpos : ∀ q n, h q = some n → n.rc ≥ 1) :
    ∀ q n, incOne h p q = some n → n.rc ≥ 1 := by
  intro q n hq
  cases hnode : h p with
  | none =>
      simp only [incOne, hnode] at hq
      exact hpos q n hq
  | some np =>
      simp only [incOne, hnode] at hq
      by_cases hqp : q = p
      · subst hqp
        rw [setHeap_eq] at hq
        injection hq with hEq
        rw [← hEq]
        dsimp only
        omega
      · rw [setHeap_ne h hqp] at hq
        exact hpos q n hq

theorem incOne_dagOrder (h : Heap) (p : Nat)
    (hdag : ∀ q n, h q = some n → ∀ c ∈ n.children, c < q) :
    ∀ q n, incOne h p q = some n → ∀ c ∈ n.children, c < q := by
  intro q n hq c hc
  cases hnode : h p with
  | none =>
      simp only [incOne, hnode] at hq
      exact hdag q n hq c hc
  | some np =>
      simp only [incOne, hnode] at hq
      by_cases hqp : q = p
      · subst hqp
        rw [setHeap_eq] at hq
        injection hq with hEq
        rw [← hEq] at hc
        exact hdag q np hnode c hc
      · rw [setHeap_ne h hqp] at hq
        exact hdag q n hq c hc

theorem incList_children (h : Heap) : ∀ (cs : List Nat) (q : Nat),
    childrenOfHeap (incList h cs) q = childrenOfHeap h q
  | [], _ => rfl
  | c :: cs, q => by
      simp only [incList, incList_children (incOne h c) cs q, incOne_children]

theorem incList_isSome (h : Heap) : ∀ (cs : List Nat) (q : Nat),
    (incList h cs q).isSome = (h q).isSome
  | [], _ => rfl
  | c :: cs, q => by
      simp only [incList, incList_isSome (incOne h c) cs q, incOne_isSome]

theorem incList_none_iff (h : Heap) : ∀ (cs : List Nat) (q : Nat),
    incList h cs q = none ↔ h q = none
  | [], _ => Iff.rfl
  | c :: cs, q => by
      simp only [incList, incList_none_iff (incOne h c) cs q, incOne_none_iff]

theorem incList_rc (h : Heap) : ∀ (cs : List Nat) (q : Nat),
    (∀ c ∈ cs, (h c).isSome = true) →
    rcOfHeap (incList h cs) q = rcOfHeap h q + countOcc q cs
  | [], q, _ => by simp [incList, countOcc]
  | c :: cs, q, hall => by
      simp only [incList, countOcc]
      have hcLive : (h c).isSome = true := hall c (List.mem_cons_self ..)
      have hcsLive : ∀ x ∈ cs, (incOne h c x).isSome = true := by
        intro x hx
        rw [incOne_isSome]
        exact hall x (List.mem_cons_of_mem c hx)
      rw [incList_rc (incOne h c) cs q hcsLive]
      rw [incOne_rc h c q hcLive]
      omega

theorem incList_rcPos (h : Heap) : ∀ (cs : List Nat),
    (∀ q n, h q = some n → n.rc ≥ 1) →
    ∀ q n, incList h cs q = some n → n.rc ≥ 1
  | [], hpos => hpos
  | c :: cs, hpos => incList_rcPos (incOne h c) cs (incOne_rcPos h c hpos)

theorem incList_dagOrder (h : Heap) : ∀ (cs : List Nat),
    (∀ q n, h q = some n → ∀ c ∈ n.children, c < q) →
    ∀ q n, incList h cs q = some n → ∀ c ∈ n.children, c < q
  | [], hdag => hdag
  | c :: cs, hdag => incList_dagOrder (incOne h c) cs (incOne_dagOrder h c hdag)

/-! ### 5.1 `opAlloc`: Single-Write Value Allocation -/

/-- Allocate a fresh immutable value node at `st.nextId` with children `cs` and `payload`. -/
def opAlloc (st : State) (cs : List Nat) (payload : Nat) : State :=
  let h1 := incList st.heap cs
  let h2 := setHeap h1 st.nextId (some { rc := 1, children := cs, payload := payload })
  { nextId := st.nextId + 1
    roots := st.nextId :: st.roots
    heap := h2 }

theorem wf_opAlloc {st : State} (hwf : WF st) (cs : List Nat) (payload : Nat)
    (hcsLive : ∀ c ∈ cs, live st c) :
    WF (opAlloc st cs payload) := by
  let h1 := incList st.heap cs
  let h2 := setHeap h1 st.nextId (some { rc := 1, children := cs, payload := payload })
  have hcsLt : ∀ c ∈ cs, c < st.nextId := by
    intro c hc
    have hliveC := hcsLive c hc
    rcases (live_iff_exists st c).mp hliveC with ⟨nc, hnc⟩
    by_cases hge : c ≥ st.nextId
    · rw [hwf.dag.bounded c hge] at hnc
      cases hnc
    · omega
  refine {
    dag := {
      bounded := fun p hp => by
        dsimp only [opAlloc] at hp ⊢
        have hne : p ≠ st.nextId := by omega
        rw [setHeap_ne h1 hne]
        exact (incList_none_iff st.heap cs p).mpr (hwf.dag.bounded p (by omega))
      rootsBound := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | htail
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hwf.dag.rootsBound r htail)
      dagOrder := fun p n hp c hc => by
        dsimp only [opAlloc] at hp
        by_cases hpeq : p = st.nextId
        · subst hpeq
          rw [setHeap_eq] at hp
          injection hp with hEq
          rw [← hEq] at hc
          exact hcsLt c hc
        · rw [setHeap_ne h1 hpeq] at hp
          exact incList_dagOrder st.heap cs hwf.dag.dagOrder p n hp c hc
    }
    rootsLive := fun r hr => by
      dsimp only [live, opAlloc] at hr ⊢
      rcases List.mem_cons.mp hr with rfl | htail
      · simp [setHeap_eq]
      · have hne : r ≠ st.nextId := by
          have hlt := hwf.dag.rootsBound r htail
          omega
        rw [setHeap_ne h1 hne, incList_isSome]
        exact hwf.rootsLive r htail
    childrenLive := fun p n hp c hc => by
      dsimp only [live, opAlloc] at hp ⊢
      by_cases hpeq : p = st.nextId
      · subst hpeq
        rw [setHeap_eq] at hp
        injection hp with hEq
        rw [← hEq] at hc
        have hne : c ≠ st.nextId := by
          have hlt := hcsLt c hc
          omega
        rw [setHeap_ne h1 hne, incList_isSome]
        exact hcsLive c hc
      · rw [setHeap_ne h1 hpeq] at hp
        have hclt : c < p := incList_dagOrder st.heap cs hwf.dag.dagOrder p n hp c hc
        have hplt : p < st.nextId := by
          by_cases hge : p ≥ st.nextId
          · have hnone : h1 p = none := (incList_none_iff st.heap cs p).mpr (hwf.dag.bounded p hge)
            rw [hnone] at hp
            cases hp
          · omega
        have hcne : c ≠ st.nextId := by omega
        rw [setHeap_ne h1 hcne, incList_isSome]
        have hchEq : childrenOfHeap h1 p = childrenOfHeap st.heap p :=
          incList_children st.heap cs p
        cases horig : st.heap p with
        | none =>
            have hnone : h1 p = none := (incList_none_iff st.heap cs p).mpr horig
            rw [hnone] at hp
            cases hp
        | some np =>
            simp only [childrenOfHeap, hp, horig] at hchEq
            rw [hchEq] at hc
            exact hwf.childrenLive p np horig c hc
    rcPos := fun p n hp => by
      dsimp only [opAlloc] at hp
      by_cases hpeq : p = st.nextId
      · subst hpeq
        rw [setHeap_eq] at hp
        injection hp with hEq
        rw [← hEq]
        dsimp only
        omega
      · rw [setHeap_ne h1 hpeq] at hp
        exact incList_rcPos st.heap cs hwf.rcPos p n hp
    rcExact := fun p => by
      change rcOfHeap h2 p =
        countOcc p (st.nextId :: st.roots) + heapInDeg h2 (st.nextId + 1) p
      have hdegPrefix : heapInDeg h2 st.nextId p = heapInDeg st.heap st.nextId p := by
        apply heapInDeg_congr_children
        intro i hi
        have hne : i ≠ st.nextId := by omega
        simp only [h2, childrenOfHeap, setHeap_ne h1 hne]
        exact incList_children st.heap cs i
      have hdegStep : heapInDeg h2 (st.nextId + 1) p =
          heapInDeg st.heap st.nextId p + countOcc p cs := by
        simp only [heapInDeg, hdegPrefix]
        simp [h2, childrenOfHeap, setHeap_eq]
      rw [hdegStep]
      by_cases hpeq : p = st.nextId
      · subst hpeq
        have hnotRoot : countOcc st.nextId st.roots = 0 := by
          apply (countOcc_eq_zero_iff_not_mem _ _).mpr
          intro hmem
          have hlt := hwf.dag.rootsBound st.nextId hmem
          omega
        have hnotChild : countOcc st.nextId cs = 0 := by
          apply (countOcc_eq_zero_iff_not_mem _ _).mpr
          intro hmem
          have hlt := hcsLt st.nextId hmem
          omega
        have hzeroOrig : heapInDeg st.heap st.nextId st.nextId = 0 := by
          have hex := hwf.rcExact st.nextId
          unfold rcOf totalInDeg at hex
          have hnone := hwf.dag.bounded st.nextId (Nat.le_refl _)
          simp only [rcOfHeap, hnone] at hex
          omega
        simp [h2, rcOfHeap, setHeap_eq, countOcc, hnotRoot, hnotChild, hzeroOrig]
      · have hne : st.nextId ≠ p := fun h => hpeq h.symm
        have hrc1 : rcOfHeap h2 p = rcOfHeap h1 p := by
          simp [h2, rcOfHeap, setHeap_ne h1 hpeq]
        rw [hrc1, incList_rc st.heap cs p hcsLive, countOcc_cons_ne hne]
        have hex := hwf.rcExact p
        unfold rcOf totalInDeg at hex
        omega
  }

/-! ### 5.2 `opDup`: Reference Duplication -/

/-- Duplicate a live root reference `p ∈ st.roots`. -/
def opDup (st : State) (p : Nat) : State :=
  { nextId := st.nextId
    roots := p :: st.roots
    heap := incOne st.heap p }

theorem wf_opDup {st : State} (hwf : WF st) {p : Nat} (hmem : p ∈ st.roots) :
    WF (opDup st p) := by
  have hliveP : (st.heap p).isSome = true := hwf.rootsLive p hmem
  refine {
    dag := {
      bounded := fun q hq => (incOne_none_iff st.heap p q).mpr (hwf.dag.bounded q hq)
      rootsBound := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | htail
        · exact hwf.dag.rootsBound r hmem
        · exact hwf.dag.rootsBound r htail
      dagOrder := incOne_dagOrder st.heap p hwf.dag.dagOrder
    }
    rootsLive := fun r hr => by
      change (incOne st.heap p r).isSome = true
      rw [incOne_isSome]
      rcases List.mem_cons.mp hr with rfl | htail
      · exact hliveP
      · exact hwf.rootsLive r htail
    childrenLive := fun q n hq c hc => by
      dsimp only [live, opDup] at hq ⊢
      rw [incOne_isSome]
      have hchEq : childrenOfHeap (incOne st.heap p) q = childrenOfHeap st.heap q :=
        incOne_children st.heap p q
      cases horig : st.heap q with
      | none =>
          have hnone := (incOne_none_iff st.heap p q).mpr horig
          rw [hnone] at hq
          cases hq
      | some nq =>
          simp only [childrenOfHeap, hq, horig] at hchEq
          rw [hchEq] at hc
          exact hwf.childrenLive q nq horig c hc
    rcPos := incOne_rcPos st.heap p hwf.rcPos
    rcExact := fun q => by
      change rcOfHeap (incOne st.heap p) q =
        countOcc q (p :: st.roots) + heapInDeg (incOne st.heap p) st.nextId q
      have hdeg : heapInDeg (incOne st.heap p) st.nextId q = heapInDeg st.heap st.nextId q :=
        heapInDeg_congr_children _ _ st.nextId q (fun i _ => incOne_children st.heap p i)
      rw [incOne_rc st.heap p q hliveP, hdeg]
      have hex := hwf.rcExact q
      unfold rcOf totalInDeg at hex
      simp only [countOcc]
      omega
  }

/-! ### 5.3 `opRead` & `opProject` & `opUniqueUpdate` -/

/-- Read the payload of root `p`. -/
def opRead (st : State) (p : Nat) : Option Nat :=
  match st.heap p with
  | none => none
  | some n => some n.payload

/-- **Zero Use-After-Free on Read:** Every root read in a well-formed state succeeds. -/
theorem opRead_safe {st : State} (hwf : WF st) {p : Nat} (hmem : p ∈ st.roots) :
    ∃ v, opRead st p = some v := by
  have hlive := hwf.rootsLive p hmem
  rcases (live_iff_exists st p).mp hlive with ⟨n, hnode⟩
  exact ⟨n.payload, by simp [opRead, hnode]⟩

/-- Project child `c` from a live root `p ∈ st.roots`, adding `c` as a new root. -/
def opProject (st : State) (p : Nat) (idx : Nat) : Option State :=
  match st.heap p with
  | none => none
  | some n =>
      match n.children[idx]? with
      | none => none
      | some c =>
          some { nextId := st.nextId
                 roots := c :: st.roots
                 heap := incOne st.heap c }

theorem wf_opProject {st st' : State} (hwf : WF st) {p idx : Nat}
    (hproj : opProject st p idx = some st') :
    WF st' := by
  cases hnode : st.heap p with
  | none => simp only [opProject, hnode] at hproj; cases hproj
  | some n =>
      simp only [opProject, hnode] at hproj
      cases hget : n.children[idx]? with
      | none => simp only [hget] at hproj; cases hproj
      | some c =>
          simp only [hget] at hproj
          injection hproj with hEq
          subst hEq
          have hcMem : c ∈ n.children := List.mem_of_getElem? hget
          have hcLive : (st.heap c).isSome = true := hwf.childrenLive p n hnode c hcMem
          have hcLt : c < st.nextId := by
            have hcp : c < p := hwf.dag.dagOrder p n hnode c hcMem
            have hpLt : p < st.nextId := by
              by_cases hge : p ≥ st.nextId
              · rw [hwf.dag.bounded p hge] at hnode; cases hnode
              · omega
            omega
          refine {
            dag := {
              bounded := fun q hq => (incOne_none_iff st.heap c q).mpr (hwf.dag.bounded q hq)
              rootsBound := fun r hr => by
                rcases List.mem_cons.mp hr with rfl | htail
                · exact hcLt
                · exact hwf.dag.rootsBound r htail
              dagOrder := incOne_dagOrder st.heap c hwf.dag.dagOrder
            }
            rootsLive := fun r hr => by
              change (incOne st.heap c r).isSome = true
              rw [incOne_isSome]
              rcases List.mem_cons.mp hr with rfl | htail
              · exact hcLive
              · exact hwf.rootsLive r htail
            childrenLive := fun q nq hq x hx => by
              dsimp only [live] at hq ⊢
              rw [incOne_isSome]
              have hchEq : childrenOfHeap (incOne st.heap c) q = childrenOfHeap st.heap q :=
                incOne_children st.heap c q
              cases horig : st.heap q with
              | none =>
                  have hnone := (incOne_none_iff st.heap c q).mpr horig
                  rw [hnone] at hq
                  cases hq
              | some no =>
                  simp only [childrenOfHeap, hq, horig] at hchEq
                  rw [hchEq] at hx
                  exact hwf.childrenLive q no horig x hx
            rcPos := incOne_rcPos st.heap c hwf.rcPos
            rcExact := fun q => by
              change rcOfHeap (incOne st.heap c) q =
                countOcc q (c :: st.roots) + heapInDeg (incOne st.heap c) st.nextId q
              have hdeg : heapInDeg (incOne st.heap c) st.nextId q = heapInDeg st.heap st.nextId q :=
                heapInDeg_congr_children _ _ st.nextId q (fun i _ => incOne_children st.heap c i)
              rw [incOne_rc st.heap c q hcLive, hdeg]
              have hex := hwf.rcExact q
              unfold rcOf totalInDeg at hex
              simp only [countOcc]
              omega
          }

/-- Zero-Aliasing In-Place Payload Update:
    When `rcOf st p = 1`, `p` has zero aliases, so its payload can be updated
    in-place with zero allocation and zero observation by any other object. -/
def opUniqueUpdate (st : State) (p : Nat) (newPayload : Nat) : State :=
  match st.heap p with
  | none => st
  | some n =>
      if n.rc == 1 then
        { st with heap := setHeap st.heap p (some { n with payload := newPayload }) }
      else
        st

theorem wf_opUniqueUpdate {st : State} (hwf : WF st) (p newPayload : Nat) :
    WF (opUniqueUpdate st p newPayload) := by
  unfold opUniqueUpdate
  cases hnode : st.heap p with
  | none => exact hwf
  | some n =>
      by_cases hrc : n.rc = 1
      · simp only [beq_iff_eq, hrc, ↓reduceIte]
        let h' := setHeap st.heap p (some { rc := 1, children := n.children, payload := newPayload })
        have hch : ∀ i, childrenOfHeap h' i = childrenOfHeap st.heap i := by
          intro i
          by_cases hi : i = p
          · subst hi; simp [h', childrenOfHeap, setHeap_eq, hnode]
          · simp [h', childrenOfHeap, setHeap_ne st.heap hi]
        have hisSome : ∀ q, (h' q).isSome = (st.heap q).isSome := by
          intro q
          by_cases hq : q = p
          · subst hq; simp [h', setHeap_eq, hnode]
          · simp [h', setHeap_ne st.heap hq]
        refine {
          dag := {
            bounded := fun q hq => by
              by_cases hqp : q = p
              · subst hqp
                rw [hwf.dag.bounded q hq] at hnode
                cases hnode
              · exact (setHeap_ne st.heap hqp _).trans (hwf.dag.bounded q hq)
            rootsBound := hwf.dag.rootsBound
            dagOrder := fun q nq hq c hc => by
              dsimp only at hq
              by_cases hqp : q = p
              · subst hqp
                rw [setHeap_eq] at hq
                injection hq with hEq
                rw [← hEq] at hc
                exact hwf.dag.dagOrder q n hnode c hc
              · rw [setHeap_ne st.heap hqp] at hq
                exact hwf.dag.dagOrder q nq hq c hc
          }
          rootsLive := fun r hr => by
            change (h' r).isSome = true
            rw [hisSome]
            exact hwf.rootsLive r hr
          childrenLive := fun q nq hq c hc => by
            change (h' c).isSome = true
            rw [hisSome]
            dsimp only at hq
            by_cases hqp : q = p
            · subst hqp
              rw [setHeap_eq] at hq
              injection hq with hEq
              rw [← hEq] at hc
              exact hwf.childrenLive q n hnode c hc
            · rw [setHeap_ne st.heap hqp] at hq
              exact hwf.childrenLive q nq hq c hc
          rcPos := fun q nq hq => by
            dsimp only at hq
            by_cases hqp : q = p
            · subst hqp
              rw [setHeap_eq] at hq
              injection hq with hEq
              rw [← hEq]
              dsimp only
              omega
            · rw [setHeap_ne st.heap hqp] at hq
              exact hwf.rcPos q nq hq
          rcExact := fun q => by
            change rcOfHeap h' q = countOcc q st.roots + heapInDeg h' st.nextId q
            rw [heapInDeg_congr_children h' st.heap st.nextId q (fun i _ => hch i)]
            have hrcEq : rcOfHeap h' q = rcOfHeap st.heap q := by
              by_cases hqp : q = p
              · subst hqp; simp [h', rcOfHeap, setHeap_eq, hnode, hrc]
              · simp [h', rcOfHeap, setHeap_ne st.heap hqp]
            rw [hrcEq]
            exact hwf.rcExact q
        }
      · simp only [beq_iff_eq, hrc, ↓reduceIte]
        exact hwf

/-! ### 5.4 `opDrop`: Total Immediate Perceus Drop Cascade -/

/-- Intermediate invariant during a Perceus drop cascade with pending worklist `wl`.
    Every pending drop token in `wl` accounts for exactly 1 reference count unit. -/
structure CascadeWF (nextId : Nat) (roots : List Nat) (h : Heap) (wl : List Nat) : Prop where
  dag : AcyclicDAG nextId roots h
  rootsLive : ∀ r ∈ roots, (h r).isSome = true
  wlLive : ∀ w ∈ wl, (h w).isSome = true
  childrenLive : ∀ p n, h p = some n → ∀ c ∈ n.children, (h c).isSome = true
  rcPos : ∀ p n, h p = some n → n.rc ≥ 1
  rcExact : ∀ p, rcOfHeap h p = countOcc p roots + heapInDeg h nextId p + countOcc p wl

/-- Single deterministic step of the Perceus drop worklist. -/
def dropStep (h : Heap) (x : Nat) (wl : List Nat) : Heap × List Nat :=
  match h x with
  | none => (h, wl)
  | some n =>
      if n.rc ≤ 1 then
        (setHeap h x none, n.children ++ wl)
      else
        (setHeap h x (some { n with rc := n.rc - 1 }), wl)

/-- Bounded fuel-driven Perceus drop loop (100% total, structurally terminating).
    We prove below that `fuel = totalRc h nextId` is ALWAYS sufficient for full
    completion (`wl = []`). -/
def dropLoop : Nat → Heap → List Nat → Heap × List Nat
  | 0, h, wl => (h, wl)
  | _, h, [] => (h, [])
  | fuel + 1, h, x :: wl =>
      let (h', wl') := dropStep h x wl
      dropLoop fuel h' wl'

/-- **Exact Perceus Drop Operation:**
    Removes one occurrence of `p` from `st.roots` and immediately runs the full
    Perceus drop cascade starting from `[p]` with exact fuel `totalRc st.heap st.nextId`. -/
def opDrop (st : State) (p : Nat) : State :=
  let roots' := removeOne p st.roots
  let (h', _) := dropLoop (totalRc st.heap st.nextId) st.heap [p]
  { nextId := st.nextId, roots := roots', heap := h' }

/-- Key single-step preservation & strict `totalRc` decrease for `dropStep`. -/
theorem dropStep_preserves_cascadeWF
    {nextId : Nat} {roots : List Nat} {h : Heap} {x : Nat} {wl : List Nat}
    (hcwf : CascadeWF nextId roots h (x :: wl)) :
    let res := dropStep h x wl
    CascadeWF nextId roots res.1 res.2 ∧
    totalRc res.1 nextId + 1 = totalRc h nextId := by
  have hxLive : (h x).isSome = true := hcwf.wlLive x (List.mem_cons_self ..)
  cases hnode : h x with
  | none => simp [hnode] at hxLive
  | some n =>
      have hxLt : x < nextId := by
        by_cases hge : x ≥ nextId
        · rw [hcwf.dag.bounded x hge] at hnode; cases hnode
        · omega
      have hrcPosN : n.rc ≥ 1 := hcwf.rcPos x n hnode
      unfold dropStep
      rw [hnode]
      by_cases hrc1 : n.rc ≤ 1
      · -- Case B: `n.rc = 1` → free `x` immediately and push `n.children` onto worklist!
        have hrcEq1 : n.rc = 1 := by omega
        simp only [hrc1, ↓reduceIte]
        have hexX := hcwf.rcExact x
        simp only [rcOfHeap, hnode, hrcEq1, countOcc_cons_eq] at hexX
        have hxNotRoot : x ∉ roots :=
          (countOcc_eq_zero_iff_not_mem x roots).mp (by omega)
        have hxNoParent : ∀ parent np, parent < nextId → h parent = some np → x ∉ np.children :=
          no_parent_of_heapInDeg_zero h nextId x (by omega)
        have hxNotWl : x ∉ wl :=
          (countOcc_eq_zero_iff_not_mem x wl).mp (by omega)
        have hxNotChild : x ∉ n.children := by
          intro hmem
          have hlt := hcwf.dag.dagOrder x n hnode x hmem
          omega
        let h' := setHeap h x none
        have hcwf' : CascadeWF nextId roots h' (n.children ++ wl) := {
          dag := {
            bounded := fun p hp => by
              dsimp only [h']
              have hne : p ≠ x := by omega
              rw [setHeap_ne h hne]
              exact hcwf.dag.bounded p hp
            rootsBound := hcwf.dag.rootsBound
            dagOrder := fun p np hp c hc => by
              dsimp only [h'] at hp
              by_cases hpx : p = x
              · subst hpx; rw [setHeap_eq] at hp; cases hp
              · rw [setHeap_ne h hpx] at hp
                exact hcwf.dag.dagOrder p np hp c hc
          }
          rootsLive := fun r hr => by
            have hne : r ≠ x := fun heq => hxNotRoot (heq ▸ hr)
            change (setHeap h x none r).isSome = true
            rw [setHeap_ne h hne]
            exact hcwf.rootsLive r hr
          wlLive := fun w hw => by
            change (setHeap h x none w).isSome = true
            rcases List.mem_append.mp hw with hcMem | hwlMem
            · have hne : w ≠ x := fun heq => hxNotChild (heq ▸ hcMem)
              rw [setHeap_ne h hne]
              exact hcwf.childrenLive x n hnode w hcMem
            · have hne : w ≠ x := fun heq => hxNotWl (heq ▸ hwlMem)
              rw [setHeap_ne h hne]
              exact hcwf.wlLive w (List.mem_cons_of_mem x hwlMem)
          childrenLive := fun p np hp c hc => by
            dsimp only [h'] at hp ⊢
            by_cases hpx : p = x
            · subst hpx; rw [setHeap_eq] at hp; cases hp
            · rw [setHeap_ne h hpx] at hp
              have hpLt : p < nextId := by
                by_cases hge : p ≥ nextId
                · rw [hcwf.dag.bounded p hge] at hp; cases hp
                · omega
              have hcne : c ≠ x := fun heq => hxNoParent p np hpLt hp (heq ▸ hc)
              rw [setHeap_ne h hcne]
              exact hcwf.childrenLive p np hp c hc
          rcPos := fun p np hp => by
            dsimp only [h'] at hp
            by_cases hpx : p = x
            · subst hpx; rw [setHeap_eq] at hp; cases hp
            · rw [setHeap_ne h hpx] at hp
              exact hcwf.rcPos p np hp
          rcExact := fun p => by
            have hdegFree : heapInDeg h' nextId p + countOcc p n.children = heapInDeg h nextId p := by
              have hd := heapInDeg_free_node h x nextId p hxLt
              simp only [childrenOfHeap, hnode] at hd
              exact hd
            have hexP := hcwf.rcExact p
            rw [countOcc_append]
            by_cases hpx : p = x
            · subst hpx
              have hrc0 : rcOfHeap h' p = 0 := by simp [h', rcOfHeap, setHeap_eq]
              have h0r : countOcc p roots = 0 := (countOcc_eq_zero_iff_not_mem p roots).mpr hxNotRoot
              have h0w : countOcc p wl = 0 := (countOcc_eq_zero_iff_not_mem p wl).mpr hxNotWl
              have h0c : countOcc p n.children = 0 :=
                (countOcc_eq_zero_iff_not_mem p n.children).mpr hxNotChild
              have h0d : heapInDeg h' nextId p = 0 := by omega
              rw [hrc0, h0r, h0w, h0c, h0d]
            · have hne : x ≠ p := fun heq => hpx heq.symm
              have hrcEq : rcOfHeap h' p = rcOfHeap h p := by
                simp [h', rcOfHeap, setHeap_ne h hpx]
              rw [hrcEq]
              rw [countOcc_cons_ne hne] at hexP
              omega
        }
        exact ⟨hcwf', totalRc_free_rc1 h x n hnode hrcEq1 nextId hxLt⟩
      · -- Case A: `n.rc > 1` → decrement `rc` by 1, keep node live.
        simp only [hrc1, ↓reduceIte]
        let h' := setHeap h x (some { n with rc := n.rc - 1 })
        have hch : ∀ i, childrenOfHeap h' i = childrenOfHeap h i := by
          intro i
          by_cases hi : i = x
          · subst hi; simp [h', childrenOfHeap, setHeap_eq, hnode]
          · simp [h', childrenOfHeap, setHeap_ne h hi]
        have hisSome : ∀ q, (h' q).isSome = (h q).isSome := by
          intro q
          by_cases hq : q = x
          · subst hq; simp [h', setHeap_eq, hnode]
          · simp [h', setHeap_ne h hq]
        have hcwf' : CascadeWF nextId roots h' wl := {
          dag := {
            bounded := fun p hp => by
              dsimp only [h']
              have hne : p ≠ x := by omega
              rw [setHeap_ne h hne]
              exact hcwf.dag.bounded p hp
            rootsBound := hcwf.dag.rootsBound
            dagOrder := fun p np hp c hc => by
              dsimp only [h'] at hp
              by_cases hpx : p = x
              · subst hpx
                rw [setHeap_eq] at hp
                injection hp with hEq
                rw [← hEq] at hc
                exact hcwf.dag.dagOrder p n hnode c hc
              · rw [setHeap_ne h hpx] at hp
                exact hcwf.dag.dagOrder p np hp c hc
          }
          rootsLive := fun r hr => by
            change (h' r).isSome = true
            rw [hisSome]
            exact hcwf.rootsLive r hr
          wlLive := fun w hw => by
            change (h' w).isSome = true
            rw [hisSome]
            exact hcwf.wlLive w (List.mem_cons_of_mem x hw)
          childrenLive := fun p np hp c hc => by
            change (h' c).isSome = true
            rw [hisSome]
            dsimp only [h'] at hp
            by_cases hpx : p = x
            · subst hpx
              rw [setHeap_eq] at hp
              injection hp with hEq
              rw [← hEq] at hc
              exact hcwf.childrenLive p n hnode c hc
            · rw [setHeap_ne h hpx] at hp
              exact hcwf.childrenLive p np hp c hc
          rcPos := fun p np hp => by
            dsimp only [h'] at hp
            by_cases hpx : p = x
            · subst hpx
              rw [setHeap_eq] at hp
              injection hp with hEq
              rw [← hEq]
              dsimp only
              omega
            · rw [setHeap_ne h hpx] at hp
              exact hcwf.rcPos p np hp
          rcExact := fun p => by
            have hdeg := heapInDeg_congr_children h' h nextId p (fun i _ => hch i)
            rw [hdeg]
            have hexP := hcwf.rcExact p
            by_cases hpx : p = x
            · subst hpx
              have hrcDec : rcOfHeap h' p = n.rc - 1 := by simp [h', rcOfHeap, setHeap_eq]
              simp only [rcOfHeap, hnode, countOcc_cons_eq] at hexP
              rw [hrcDec]
              omega
            · have hne : x ≠ p := fun heq => hpx heq.symm
              have hrcEq : rcOfHeap h' p = rcOfHeap h p := by
                simp [h', rcOfHeap, setHeap_ne h hpx]
              rw [hrcEq]
              rw [countOcc_cons_ne hne] at hexP
              omega
        }
        exact ⟨hcwf', totalRc_dec_node h x n hnode hrcPosN nextId hxLt⟩

/-- **Drop Loop Completeness & Exact Termination:**
    Starting from any `CascadeWF` state with `fuel ≥ totalRc h nextId`,
    `dropLoop` ALWAYS drains the worklist completely (`wl' = []`) and yields
    a fully well-formed `WF` state. -/
theorem dropLoop_complete : ∀ (fuel : Nat) {nextId : Nat} {roots : List Nat}
    {h : Heap} {wl : List Nat},
    CascadeWF nextId roots h wl →
    totalRc h nextId ≤ fuel →
    let res := dropLoop fuel h wl
    res.2 = [] ∧ WF { nextId := nextId, roots := roots, heap := res.1 }
  | 0, nextId, roots, h, wl, hcwf, hfuel => by
      cases wl with
      | nil =>
          refine ⟨rfl, {
            dag := hcwf.dag
            rootsLive := hcwf.rootsLive
            childrenLive := hcwf.childrenLive
            rcPos := hcwf.rcPos
            rcExact := fun p => by
              have hex := hcwf.rcExact p
              simp only [countOcc_nil, Nat.add_zero] at hex
              exact hex
          }⟩
      | cons x xs =>
          have hxLive := hcwf.wlLive x (List.mem_cons_self ..)
          cases hnode : h x with
          | none => simp [hnode] at hxLive
          | some n =>
              have hxLt : x < nextId := by
                by_cases hge : x ≥ nextId
                · rw [hcwf.dag.bounded x hge] at hnode; cases hnode
                · omega
              have hpos := totalRc_pos_of_live h nextId x n hxLt hnode (hcwf.rcPos x n hnode)
              omega
  | fuel + 1, nextId, roots, h, wl, hcwf, hfuel => by
      cases wl with
      | nil =>
          refine ⟨rfl, {
            dag := hcwf.dag
            rootsLive := hcwf.rootsLive
            childrenLive := hcwf.childrenLive
            rcPos := hcwf.rcPos
            rcExact := fun p => by
              have hex := hcwf.rcExact p
              simp only [countOcc_nil, Nat.add_zero] at hex
              exact hex
          }⟩
      | cons x xs =>
          simp only [dropLoop]
          have ⟨hcwf', hdec⟩ := dropStep_preserves_cascadeWF hcwf
          exact dropLoop_complete fuel hcwf' (by omega)

/-- **`opDrop` Preserves Full Perceus Well-Formedness (`WF`).** -/
theorem wf_opDrop {st : State} (hwf : WF st) {p : Nat} (hmem : p ∈ st.roots) :
    WF (opDrop st p) := by
  have hcwf0 : CascadeWF st.nextId (removeOne p st.roots) st.heap [p] := {
    dag := {
      bounded := hwf.dag.bounded
      rootsBound := fun r hr => hwf.dag.rootsBound r (mem_of_mem_removeOne hr)
      dagOrder := hwf.dag.dagOrder
    }
    rootsLive := fun r hr => hwf.rootsLive r (mem_of_mem_removeOne hr)
    wlLive := fun w hw => by
      simp only [List.mem_singleton] at hw
      subst hw
      exact hwf.rootsLive w hmem
    childrenLive := hwf.childrenLive
    rcPos := hwf.rcPos
    rcExact := fun q => by
      have hex := hwf.rcExact q
      unfold rcOf totalInDeg at hex
      by_cases hqp : q = p
      · subst hqp
        have hrem := countOcc_removeOne_eq q st.roots hmem
        simp only [countOcc, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · have hne : p ≠ q := fun heq => hqp heq.symm
        rw [countOcc_removeOne_ne hqp st.roots]
        simp only [countOcc, beq_iff_eq, hne, ↓reduceIte, Nat.add_zero]
        exact hex
  }
  have ⟨_, hwf'⟩ := dropLoop_complete (totalRc st.heap st.nextId) hcwf0 (Nat.le_refl _)
  exact hwf'

/-! ============================================================================
    Part 6: Exact Last-Use Reclamation, Multi-Step Completeness & Total Drain
    ============================================================================ -/

/-- **Exact Last-Use Reclamation Theorem:**
    After `st' = opDrop st p` on a well-formed single-write value DAG:
    1. `WF st'` holds.
    2. For every object `q`, `live st' q ↔ Reachable st' q` (zero leaks, zero UAF).
    3. Every object `q` that becomes unreachable after removing `p` from `roots`
       is **immediately freed** (`st'.heap q = none`).
    4. Every object `q` still reachable from the remaining roots stays live.
    5. In particular, if `p` was at its **exact last use** (`rcOf st p = 1`),
       then `p` is immediately freed (`st'.heap p = none`)! -/
theorem drop_exact_last_use_reclamation {st : State} (hwf : WF st) {p : Nat}
    (hmem : p ∈ st.roots) :
    let st' := opDrop st p
    WF st' ∧
    (∀ q, live st' q ↔ Reachable st' q) ∧
    (∀ q, ¬ Reachable st' q → st'.heap q = none) ∧
    (rcOf st p = 1 → st'.heap p = none) := by
  have hwf' : WF (opDrop st p) := wf_opDrop hwf hmem
  have hiff : ∀ q, live (opDrop st p) q ↔ Reachable (opDrop st p) q :=
    live_iff_reachable hwf'
  have hfreeUnreach : ∀ q, ¬ Reachable (opDrop st p) q → (opDrop st p).heap q = none := by
    intro q hunreach
    cases hnode : (opDrop st p).heap q with
    | none => rfl
    | some n =>
        have hlive : live (opDrop st p) q := (live_iff_exists _ q).mpr ⟨n, hnode⟩
        exact False.elim (hunreach ((hiff q).mp hlive))
  have hlastUse : rcOf st p = 1 → (opDrop st p).heap p = none := by
    intro hrc1
    have hstepNone : ∀ h x wl, h p = none → (dropStep h x wl).1 p = none := by
      intro h x wl hpNone
      unfold dropStep
      cases hx : h x with
      | none => exact hpNone
      | some nx =>
          have hne : p ≠ x := by
            intro heq; subst heq; rw [hpNone] at hx; cases hx
          by_cases hle : nx.rc ≤ 1
          · simp only [hle, ↓reduceIte]; exact (setHeap_ne h hne none).trans hpNone
          · simp only [hle, ↓reduceIte]; exact (setHeap_ne h hne _).trans hpNone
    have hloopNone : ∀ fuel h wl, h p = none → (dropLoop fuel h wl).1 p = none := by
      intro fuel
      induction fuel with
      | zero => intro h wl hpNone; exact hpNone
      | succ k ih =>
          intro h wl hpNone
          cases wl with
          | nil => exact hpNone
          | cons x xs =>
              simp only [dropLoop]
              exact ih _ _ (hstepNone h x xs hpNone)
    have hliveP := hwf.rootsLive p hmem
    rcases (live_iff_exists st p).mp hliveP with ⟨np, hnp⟩
    have hnpRc1 : np.rc = 1 := by
      simp only [rcOf, rcOfHeap, hnp] at hrc1
      exact hrc1
    have hpLt : p < st.nextId := hwf.dag.rootsBound p hmem
    have htotPos : totalRc st.heap st.nextId ≥ 1 :=
      totalRc_pos_of_live st.heap st.nextId p np hpLt hnp (by omega)
    unfold opDrop
    cases htot : totalRc st.heap st.nextId with
    | zero => omega
    | succ k =>
        simp only [dropLoop, dropStep, hnp, hnpRc1, Nat.le_refl, ↓reduceIte]
        exact hloopNone k _ _ (setHeap_eq st.heap p none)
  exact ⟨hwf', hiff, hfreeUnreach, hlastUse⟩

/-- Perceus abstract machine instructions for single-write value DAG programs. -/
inductive Instr where
  | alloc (cs : List Nat) (payload : Nat)
  | dup (p : Nat)
  | project (p : Nat) (idx : Nat)
  | uniqueUpdate (p : Nat) (newPayload : Nat)
  | drop (p : Nat)
  deriving DecidableEq, Repr

/-- Checked single-step execution of a Perceus instruction (returns `none` on
    precondition violation, ensuring fail-closed execution). -/
def execInstr (st : State) : Instr → Option State
  | .alloc cs payload =>
      if cs.all (fun c => (st.heap c).isSome) then
        some (opAlloc st cs payload)
      else
        none
  | .dup p =>
      if p ∈ st.roots then
        some (opDup st p)
      else
        none
  | .project p idx =>
      if p ∈ st.roots then
        opProject st p idx
      else
        none
  | .uniqueUpdate p newPayload =>
      if p ∈ st.roots then
        some (opUniqueUpdate st p newPayload)
      else
        none
  | .drop p =>
      if p ∈ st.roots then
        some (opDrop st p)
      else
        none

/-- Multi-step execution of a sequence of Perceus instructions. -/
def execProg (st : State) : List Instr → Option State
  | [] => some st
  | ins :: rest =>
      match execInstr st ins with
      | none => none
      | some st' => execProg st' rest

theorem wf_execInstr {st st' : State} (hwf : WF st) {ins : Instr}
    (hexec : execInstr st ins = some st') : WF st' := by
  cases ins with
  | alloc cs payload =>
      simp only [execInstr] at hexec
      split at hexec
      · next hall =>
          injection hexec with hEq
          subst hEq
          apply wf_opAlloc hwf cs payload
          intro c hc
          exact List.all_eq_true.mp hall c hc
      · cases hexec
  | dup p =>
      simp only [execInstr] at hexec
      split at hexec
      · next hmem =>
          injection hexec with hEq
          subst hEq
          exact wf_opDup hwf hmem
      · cases hexec
  | project p idx =>
      simp only [execInstr] at hexec
      split at hexec
      · exact wf_opProject hwf hexec
      · cases hexec
  | uniqueUpdate p newPayload =>
      simp only [execInstr] at hexec
      split at hexec
      · injection hexec with hEq
        subst hEq
        exact wf_opUniqueUpdate hwf p newPayload
      · cases hexec
  | drop p =>
      simp only [execInstr] at hexec
      split at hexec
      · next hmem =>
          injection hexec with hEq
          subst hEq
          exact wf_opDrop hwf hmem
      · cases hexec

/-- **Multi-Step Program Soundness & Completeness:**
    Every valid Perceus program starting from `emptyState` preserves `WF`,
    acyclicity, exact completeness (`live ↔ Reachable`), and zero use-after-free. -/
theorem execProg_wf {st st' : State} (hwf : WF st) : ∀ {prog : List Instr},
    execProg st prog = some st' → WF st'
  | [], hexec => by
      simp only [execProg] at hexec
      injection hexec with hEq
      subst hEq
      exact hwf
  | ins :: rest, hexec => by
      simp only [execProg] at hexec
      cases hstep : execInstr st ins with
      | none => rw [hstep] at hexec; cases hexec
      | some st1 =>
          rw [hstep] at hexec
          exact execProg_wf (wf_execInstr hwf hstep) hexec

theorem execProg_from_empty_complete {prog : List Instr} {st : State}
    (hexec : execProg emptyState prog = some st) :
    WF st ∧
    (∀ p, live st p ↔ Reachable st p) ∧
    (∀ r ∈ st.roots, ∃ v, opRead st r = some v) := by
  have hwf := execProg_wf wf_emptyState hexec
  exact ⟨hwf, live_iff_reachable hwf, fun r hr => opRead_safe hwf hr⟩

/-- Drain all remaining roots one by one using `opDrop`. -/
def drainRootsFuel : Nat → State → State
  | 0, st => st
  | fuel + 1, st =>
      match st.roots with
      | [] => st
      | r :: _ => drainRootsFuel fuel (opDrop st r)

def drainRoots (st : State) : State :=
  drainRootsFuel st.roots.length st

theorem removeOne_head (r : Nat) (rs : List Nat) :
    removeOne r (r :: rs) = rs := by
  simp [removeOne]

theorem drainRootsFuel_empty : ∀ (fuel : Nat) (st : State),
    WF st → st.roots.length ≤ fuel →
    WF (drainRootsFuel fuel st) ∧ (drainRootsFuel fuel st).roots = []
  | 0, st, hwf, hlen => by
      cases hroots : st.roots with
      | nil => exact ⟨hwf, hroots⟩
      | cons _ _ => simp [hroots] at hlen
  | fuel + 1, st, hwf, hlen => by
      unfold drainRootsFuel
      cases hroots : st.roots with
      | nil => exact ⟨hwf, hroots⟩
      | cons r rs =>
          have hmem : r ∈ st.roots := by simp [hroots]
          have hwf1 : WF (opDrop st r) := wf_opDrop hwf hmem
          have hroots1 : (opDrop st r).roots = rs := by
            simp only [opDrop, hroots, removeOne_head]
          have hlen1 : (opDrop st r).roots.length ≤ fuel := by
            rw [hroots1]
            simp [hroots] at hlen
            omega
          exact drainRootsFuel_empty fuel (opDrop st r) hwf1 hlen1

/-- **Total Zero-Leak Reclamation Theorem:**
    Draining all roots of ANY well-formed single-write value DAG frees 100% of
    heap objects (`∀ p, (drainRoots st).heap p = none`). -/
theorem drainRoots_zero_leaks {st : State} (hwf : WF st) :
    ∀ p, (drainRoots st).heap p = none := by
  have ⟨hwf', hempty⟩ := drainRootsFuel_empty st.roots.length st hwf (Nat.le_refl _)
  exact empty_roots_empty_heap hwf' hempty

/-! ============================================================================
    Part 7: Fail-Closed Negative Controls & Executable Diamond-DAG Witnesses
    ============================================================================ -/

/-- **Negative Control 1 (Necessity of Acyclicity):**
    A 2-node cyclic heap (`0 → [1]`, `1 → [0]`) with `roots = []` satisfies
    exact reference counting (`rc(0) = 1`, `rc(1) = 1`, `rc = totalInDeg`),
    `rootsLive`, `childrenLive`, and `rcPos`, yet BOTH nodes permanently leak
    (`live` but `¬ Reachable`). This proves Zed's single-write DAG guarantee is
    strictly necessary for leak-free reference counting. -/
def cyclicHeap : Heap
  | 0 => some { rc := 1, children := [1], payload := 10 }
  | 1 => some { rc := 1, children := [0], payload := 20 }
  | _ => none

def cyclicState : State :=
  { nextId := 2, roots := [], heap := cyclicHeap }

theorem cyclic_heap_leaks_witness :
    (∀ p, rcOf cyclicState p = totalInDeg cyclicState p) ∧
    (∀ p n, cyclicState.heap p = some n → n.rc ≥ 1) ∧
    (∀ p n, cyclicState.heap p = some n → ∀ c ∈ n.children, live cyclicState c) ∧
    live cyclicState 0 ∧ live cyclicState 1 ∧
    ¬ Reachable cyclicState 0 ∧ ¬ Reachable cyclicState 1 ∧
    ¬ AcyclicDAG cyclicState.nextId cyclicState.roots cyclicState.heap := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    match p with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  · intro p n hp
    match p with
    | 0 => dsimp only [cyclicState, cyclicHeap] at hp; injection hp with h; rw [← h]; decide
    | 1 => dsimp only [cyclicState, cyclicHeap] at hp; injection hp with h; rw [← h]; decide
    | _ + 2 => cases hp
  · intro p n hp c hc
    match p with
    | 0 =>
        injection hp with h; rw [← h] at hc
        simp only [List.mem_singleton] at hc; subst hc; rfl
    | 1 =>
        injection hp with h; rw [← h] at hc
        simp only [List.mem_singleton] at hc; subst hc; rfl
    | _ + 2 => cases hp
  · rfl
  · rfl
  · intro ⟨r, hr, _⟩; cases hr
  · intro ⟨r, hr, _⟩; cases hr
  · intro hdag
    have hlt : 1 < 0 := hdag.dagOrder 0 { rc := 1, children := [1], payload := 10 } rfl 1
      (List.mem_singleton_self 1)
    omega

/-- **Negative Control 2 (Anti-Premature-Free on Shared Object `rc = 2`):**
    Allocating node `0`, duplicating it (`roots = [0, 0]`, `rc = 2`), and dropping
    one root keeps node `0` live with `rc = 1` and payload readable. -/
def sharedDropProg : List Instr :=
  [ .alloc [] 42, .dup 0, .drop 0 ]

theorem shared_object_no_premature_free_witness :
    ∃ st, execProg emptyState sharedDropProg = some st ∧
      st.roots = [0] ∧
      rcOf st 0 = 1 ∧
      opRead st 0 = some 42 := by
  refine ⟨_, rfl, rfl, rfl, rfl⟩

/-- **Executable Witness (Diamond DAG Exact Cascade):**
    Build diamond DAG: `0` (leaf), `1 → [0]`, `2 → [0]` (so `rc(0) = 2`),
    `3 → [1, 2]`, drop intermediate roots `0, 1, 2` so only root `3` remains,
    then drop `3`. Kernel reduction verifies all 4 nodes `0, 1, 2, 3` are
    immediately freed in a single `opDrop` cascade! -/
def diamondCascadeProg : List Instr :=
  [ .alloc [] 100
  , .alloc [0] 200
  , .alloc [0] 300
  , .alloc [1, 2] 400
  , .drop 0
  , .drop 1
  , .drop 2
  , .drop 3
  ]

theorem diamond_dag_exact_cascade_witness :
    ∃ st, execProg emptyState diamondCascadeProg = some st ∧
      st.roots = [] ∧
      st.heap 0 = none ∧ st.heap 1 = none ∧ st.heap 2 = none ∧ st.heap 3 = none := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    Part 8: Composed Master Soundness Theorem & Kernel Axiom Audit
    ============================================================================ -/

/-- **Master Theorem (`perceus_zero_alias_exact_rc_master_soundness`):**
    In Zed's cycle-free single-write value DAG:
    1. **No Cycles:** No non-trivial cycle `p → c →* p` can exist in any well-formed state.
    2. **Exact Completeness (`live == reachable`):** Every heap object is live iff
       it is reachable from roots (zero memory leaks, zero dangling pointers).
    3. **Zero Use-After-Free:** Every root payload read succeeds.
    4. **Zero-Aliasing Uniqueness:** Every root with `rc = 1` has multiplicity 1 in
       roots and zero live heap parents.
    5. **Exact Last-Use Reclamation:** Dropping a root preserves `WF`, frees every
       newly unreachable object immediately, and frees `p` immediately whenever
       `rcOf st p = 1`.
    6. **Multi-Step Completeness:** Every valid program from `emptyState` maintains
       `live ↔ Reachable` and safe reads.
    7. **Total Zero-Leak Drain:** Draining all roots frees 100% of heap objects.
    8. **Fail-Closed Necessity:** Relaxing acyclicity admits a 2-node cyclic heap
       satisfying exact RC accounting that permanently leaks. -/
theorem perceus_zero_alias_exact_rc_master_soundness :
    (∀ (st : State) (p c : Nat) (n : Node),
      WF st → st.heap p = some n → c ∈ n.children → Path st.heap c p → False) ∧
    (∀ (st : State) (p : Nat), WF st → (live st p ↔ Reachable st p)) ∧
    (∀ (st : State) (r : Nat), WF st → r ∈ st.roots → ∃ v, opRead st r = some v) ∧
    (∀ (st : State) (p : Nat), WF st → p ∈ st.roots → rcOf st p = 1 →
      countOcc p st.roots = 1 ∧ heapInDeg st.heap st.nextId p = 0) ∧
    (∀ (st : State) (p : Nat), WF st → p ∈ st.roots →
      WF (opDrop st p) ∧
      (∀ q, live (opDrop st p) q ↔ Reachable (opDrop st p) q) ∧
      (rcOf st p = 1 → (opDrop st p).heap p = none)) ∧
    (∀ (prog : List Instr) (st : State),
      execProg emptyState prog = some st →
      WF st ∧ (∀ p, live st p ↔ Reachable st p)) ∧
    (∀ (st : State), WF st → ∀ p, (drainRoots st).heap p = none) ∧
    (live cyclicState 0 ∧ live cyclicState 1 ∧
      ¬ Reachable cyclicState 0 ∧ ¬ Reachable cyclicState 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st p c n hwf hnode hmem hback
    exact dag_no_cycles hwf.dag hnode hmem hback
  · intro st p hwf
    exact live_iff_reachable hwf p
  · intro st r hwf hr
    exact opRead_safe hwf hr
  · intro st p hwf hmem hrc1
    have ⟨hc1, hd0, _⟩ := rc_one_root_zero_alias hwf hmem hrc1
    exact ⟨hc1, hd0⟩
  · intro st p hwf hmem
    have ⟨hwf', hiff, _, hlast⟩ := drop_exact_last_use_reclamation hwf hmem
    exact ⟨hwf', hiff, hlast⟩
  · intro prog st hexec
    have ⟨hwf, hiff, _⟩ := execProg_from_empty_complete hexec
    exact ⟨hwf, hiff⟩
  · intro st hwf p
    exact drainRoots_zero_leaks hwf p
  · have ⟨_, _, _, hl0, hl1, hu0, hu1, _⟩ := cyclic_heap_leaks_witness
    exact ⟨hl0, hl1, hu0, hu1⟩

end ZedVerify.PerceusNoAliasRefCountExactSound

#print axioms ZedVerify.PerceusNoAliasRefCountExactSound.perceus_zero_alias_exact_rc_master_soundness
