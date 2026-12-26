/-
  Wave 87 — Zed Acyclic Single-Write Value DAG Exact Reference-Count Deallocation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PerceusAcyclicValueGraphExactFreeSound.lean

  Standalone zero-trust Lean 4.36 formalization proving that Zed's acyclic
  single-write value DAG discipline guarantees exact Perceus reference-count
  deallocation with full operational parity to stop-the-world tracing GC,
  without requiring any tracing garbage collector:

    1. Strict Acyclicity (`singleWriteDag_acyclic`):
       Every edge `u -> v` satisfies `v < u` (enforced by single-write
       allocation at monotonic `nextId`), ruling out all non-empty cycles.
    2. Zero Dangling Pointers (`wellFormed_no_dangling`):
       Every node reachable from `roots` is live in the heap.
    3. Zero Memory Leaks (`wellFormed_no_leaks`):
       Every live node in the heap is reachable from `roots` (proved by strong
       induction on DAG rank `nextId - v`).
    4. Exact Tracing-GC Parity (`wellFormed_exact_gc_parity`):
       `Live s.heap v ↔ RootReachable s v` for all object IDs `v`.
    5. Complete Operational Preservation:
       - `alloc_preserves_wellFormed`: single-write node allocation preserves
         acyclicity, closure, exact RC accounting, and positive RC.
       - `dup_preserves_wellFormed`: root duplication preserves all invariants.
       - `dropRoot_preserves_wellFormed`: terminating Perceus cascading drop
         (`dropWorklist`, proved terminating via lexicographic `(liveCount, work.length)`)
         preserves all invariants and immediately frees every newly unreachable node.
       - `drainRoots_frees_entire_heap`: draining all roots deterministically
         reclaims 100% of live heap cells (`liveCount = 0`).
    6. Fail-Closed Negative-Control Refutations (4 concrete counterexamples):
       - `neg_two_node_cycle_leaks`: 2-node cycle satisfies exact RC & closure
         but permanently leaks with empty roots.
       - `neg_self_cycle_leaks`: 1-node self-cycle satisfies exact RC & closure
         but permanently leaks with empty roots.
       - `neg_overcounted_rc_leaks_acyclic`: acyclic DAG with overcounted RC
         fails to reclaim node after dropping its sole root.
       - `neg_undercounted_rc_dangling_root`: acyclic DAG with undercounted RC
         prematurely frees a node still referenced by a remaining root.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/PerceusAcyclicValueGraphExactFreeSound.lean
-/

namespace ZedVerify.PerceusAcyclicValueGraphExactFreeSound

/-! ## Section 1: Finite Prefix Sums & Multiset List Counting -/

def countId (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if y == x then 1 else 0) + countId x ys

def removeOne (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y == x then ys else y :: removeOne x ys

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem countId_append (x : Nat) : ∀ xs ys : List Nat,
    countId x (xs ++ ys) = countId x xs + countId x ys
  | [], _ => by simp [countId]
  | _ :: xs, ys => by
      simp only [List.cons_append, countId, countId_append x xs ys]
      omega

theorem countId_pos_iff_mem (x : Nat) : ∀ xs : List Nat,
    countId x xs ≥ 1 ↔ x ∈ xs
  | [] => by simp [countId]
  | y :: ys => by
      by_cases h : y = x
      · subst h
        simp [countId]
      · simp only [countId, beq_iff_eq, h, ↓reduceIte, Nat.zero_add, List.mem_cons]
        exact ⟨fun hc => Or.inr ((countId_pos_iff_mem x ys).mp hc),
               fun hm => hm.elim (fun heq => False.elim (h heq.symm))
                                 (countId_pos_iff_mem x ys).mpr⟩

theorem countId_eq_zero_iff_not_mem (x : Nat) (xs : List Nat) :
    countId x xs = 0 ↔ x ∉ xs := by
  have h := countId_pos_iff_mem x xs
  constructor
  · intro h0 hm
    have h1 := h.mpr hm
    omega
  · intro hn
    cases hc : countId x xs with
    | zero => rfl
    | succ k =>
      have h1 : countId x xs ≥ 1 := by omega
      exact False.elim (hn (h.mp h1))

theorem countId_removeOne_eq (x : Nat) : ∀ xs : List Nat,
    x ∈ xs → countId x (removeOne x xs) + 1 = countId x xs
  | [], h => by cases h
  | y :: ys, h => by
      by_cases hyx : y = x
      · subst hyx
        simp [removeOne, countId, Nat.add_comm]
      · simp only [removeOne, countId, beq_iff_eq, hyx, ↓reduceIte, Nat.zero_add]
        have hmem : x ∈ ys := (List.mem_cons.mp h).resolve_left (Ne.symm hyx)
        exact countId_removeOne_eq x ys hmem

theorem countId_removeOne_ne {x y : Nat} (hne : y ≠ x) : ∀ xs : List Nat,
    countId y (removeOne x xs) = countId y xs
  | [] => rfl
  | z :: zs => by
      by_cases hzx : z = x
      · subst hzx
        have hzy : ¬ (z = y) := Ne.symm hne
        simp [removeOne, countId, beq_iff_eq, hzy]
      · simp only [removeOne, beq_iff_eq, hzx, ↓reduceIte, countId]
        rw [countId_removeOne_ne hne zs]

theorem mem_of_mem_removeOne {x y : Nat} : ∀ {xs : List Nat},
    y ∈ removeOne x xs → y ∈ xs
  | [], h => by cases h
  | z :: zs, h => by
      by_cases hzx : z = x
      · subst hzx
        simp only [removeOne, beq_self_eq_true, ↓reduceIte] at h
        exact List.mem_cons_of_mem z h
      · simp only [removeOne, beq_iff_eq, hzx, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | htail
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem z (mem_of_mem_removeOne htail)

theorem sumRange_congr {f g : Nat → Nat} : ∀ {n : Nat},
    (∀ i, i < n → f i = g i) → sumRange f n = sumRange g n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [sumRange]
      rw [sumRange_congr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_eq_zero_iff (f : Nat → Nat) : ∀ n : Nat,
    sumRange f n = 0 ↔ ∀ i, i < n → f i = 0
  | 0 => by simp [sumRange]
  | n + 1 => by
      simp only [sumRange, Nat.add_eq_zero_iff]
      rw [sumRange_eq_zero_iff f n]
      constructor
      · intro ⟨hprev, hlast⟩ i hi
        by_cases hlt : i < n
        · exact hprev i hlt
        · have heq : i = n := by omega
          subst heq
          exact hlast
      · intro hall
        exact ⟨fun i hi => hall i (Nat.lt_succ_of_lt hi), hall n (Nat.lt_succ_self n)⟩

theorem sumRange_pos_iff (f : Nat → Nat) : ∀ n : Nat,
    sumRange f n ≥ 1 ↔ ∃ i, i < n ∧ f i ≥ 1
  | 0 => by simp [sumRange]
  | n + 1 => by
      simp only [sumRange]
      constructor
      · intro hpos
        by_cases hlast : f n ≥ 1
        · exact ⟨n, Nat.lt_succ_self n, hlast⟩
        · have hprev : sumRange f n ≥ 1 := by omega
          rcases (sumRange_pos_iff f n).mp hprev with ⟨i, hi, hfi⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
      · rintro ⟨i, hi, hfi⟩
        by_cases hlt : i < n
        · have hprev : sumRange f n ≥ 1 := (sumRange_pos_iff f n).mpr ⟨i, hlt, hfi⟩
          omega
        · have heq : i = n := by omega
          subst heq
          omega

theorem sumRange_update {f g : Nat → Nat} {k : Nat} : ∀ {n : Nat},
    k < n → (∀ i, i ≠ k → g i = f i) → sumRange g n + f k = sumRange f n + g k
  | 0, hk, _ => by omega
  | n + 1, hk, hne => by
      simp only [sumRange]
      by_cases hkn : k = n
      · subst hkn
        have hprev : sumRange g k = sumRange f k :=
          sumRange_congr (fun i hi => hne i (by omega))
        rw [hprev]
        omega
      · have hlt : k < n := by omega
        have ih := sumRange_update (f := f) (g := g) (k := k) hlt hne
        have hlast : g n = f n := hne n (Ne.symm hkn)
        rw [hlast]
        omega

/-! ## Section 2: Single-Write Heap, Value DAG & Perceus Invariants -/

structure Cell where
  children : List Nat
  rc : Nat
  deriving Repr, DecidableEq

structure Heap where
  cells : Nat → Option Cell
  nextId : Nat

structure State where
  heap : Heap
  roots : List Nat

def Live (h : Heap) (id : Nat) : Prop :=
  (h.cells id).isSome = true

def liveCount (h : Heap) : Nat :=
  sumRange (fun id => if (h.cells id).isSome then 1 else 0) h.nextId

def heapInDeg (h : Heap) (v : Nat) : Nat :=
  sumRange (fun u => match h.cells u with
    | none => 0
    | some c => countId v c.children) h.nextId

def Bounded (h : Heap) : Prop :=
  ∀ id c, h.cells id = some c → id < h.nextId

/-- Single-write topological DAG discipline: every child pointer of a live node
    points strictly backward to an older object ID (`v < u`). -/
def SingleWriteDag (h : Heap) : Prop :=
  ∀ u c v, h.cells u = some c → v ∈ c.children → v < u

/-- Internal heap closure: every child of a live node is itself live. -/
def Closed (h : Heap) : Prop :=
  ∀ u c v, h.cells u = some c → v ∈ c.children → Live h v

/-- Root liveness: every root points to a live heap cell. -/
def RootsLive (h : Heap) (roots : List Nat) : Prop :=
  ∀ r, r ∈ roots → Live h r

/-- Exact Perceus reference-count accounting including an active drop worklist. -/
def ExactRCWithWork (h : Heap) (roots work : List Nat) : Prop :=
  ∀ v c, h.cells v = some c →
    c.rc = countId v roots + countId v work + heapInDeg h v

/-- Every live node holds a strictly positive reference count. -/
def PositiveRC (h : Heap) : Prop :=
  ∀ v c, h.cells v = some c → c.rc ≥ 1

/-- Generalized invariant preserved across every intermediate step of Perceus
    cascading deallocation. -/
structure WorklistWF (h : Heap) (roots work : List Nat) : Prop where
  bounded : Bounded h
  dag : SingleWriteDag h
  closed : Closed h
  rootsLive : RootsLive h roots
  workLive : RootsLive h work
  exactRC : ExactRCWithWork h roots work
  posRC : PositiveRC h

/-- Steady-state well-formedness (empty drop worklist). -/
def WellFormed (s : State) : Prop :=
  WorklistWF s.heap s.roots []

theorem live_iff_exists_cell {h : Heap} {id : Nat} :
    Live h id ↔ ∃ c, h.cells id = some c := by
  unfold Live
  cases h.cells id with
  | none => simp
  | some c => simp

theorem wellFormed_exactRC {s : State} (hwf : WellFormed s) {v : Nat} {c : Cell}
    (hc : s.heap.cells v = some c) :
    c.rc = countId v s.roots + heapInDeg s.heap v := by
  have h := hwf.exactRC v c hc
  simp [countId] at h
  exact h

/-! ## Section 3: Tracing GC Reachability, Acyclicity, Zero Leaks & Zero Dangling -/

/-- Direct heap edge `u -> v` between live nodes. -/
def Edge (h : Heap) (u v : Nat) : Prop :=
  ∃ c, h.cells u = some c ∧ v ∈ c.children

/-- Non-empty directed path in the heap value graph. -/
inductive ReachPlus (h : Heap) : Nat → Nat → Prop where
  | single {u v : Nat} : Edge h u v → ReachPlus h u v
  | step {u v w : Nat} : Edge h u v → ReachPlus h v w → ReachPlus h u w

/-- Reflexive-transitive reachability in the heap value graph. -/
inductive Reachable (h : Heap) : Nat → Nat → Prop where
  | refl (u : Nat) : Reachable h u u
  | step {u v w : Nat} : Edge h u v → Reachable h v w → Reachable h u w

/-- Tracing-GC oracle: `v` is reachable from some live root in `s.roots`. -/
def RootReachable (s : State) (v : Nat) : Prop :=
  ∃ r, r ∈ s.roots ∧ Reachable s.heap r v

theorem reachPlus_lt {h : Heap} (hdag : SingleWriteDag h) {u v : Nat}
    (hp : ReachPlus h u v) : v < u := by
  induction hp with
  | single hedge =>
    rcases hedge with ⟨c, hc, hmem⟩
    exact hdag _ c _ hc hmem
  | step hedge _ ih =>
    rcases hedge with ⟨c, hc, hmem⟩
    have hlt := hdag _ c _ hc hmem
    exact Nat.lt_trans ih hlt

/-- Theorem 1 (Strict Acyclicity): No non-empty cycle can exist in a single-write DAG. -/
theorem singleWriteDag_acyclic {h : Heap} (hdag : SingleWriteDag h) (u : Nat) :
    ¬ ReachPlus h u u := by
  intro hcyc
  exact Nat.lt_irrefl u (reachPlus_lt hdag hcyc)

theorem reachable_preserves_live {h : Heap} (hclosed : Closed h) {u v : Nat}
    (hreach : Reachable h u v) (hlive : Live h u) : Live h v := by
  induction hreach with
  | refl _ => exact hlive
  | step hedge _ ih =>
    rcases hedge with ⟨c, hc, hmem⟩
    exact ih (hclosed _ c _ hc hmem)

/-- Theorem 2 (Zero Dangling Pointers): Every root-reachable node is live. -/
theorem wellFormed_no_dangling {s : State} (hwf : WellFormed s) {v : Nat}
    (hr : RootReachable s v) : Live s.heap v := by
  rcases hr with ⟨r, hmem, hreach⟩
  exact reachable_preserves_live hwf.closed hreach (hwf.rootsLive r hmem)

theorem reachable_trans {h : Heap} {u v w : Nat}
    (h1 : Reachable h u v) (h2 : Reachable h v w) : Reachable h u w := by
  induction h1 with
  | refl _ => exact h2
  | step hedge _ ih => exact Reachable.step hedge (ih h2)

/-- Strong induction helper on DAG rank `d = s.heap.nextId - v`. -/
theorem wellFormed_no_leaks_aux {s : State} (hwf : WellFormed s) :
    ∀ d v, s.heap.nextId - v ≤ d → Live s.heap v → RootReachable s v
  | 0, v, hd, hlive => by
      rcases live_iff_exists_cell.mp hlive with ⟨c, hc⟩
      have hlt : v < s.heap.nextId := hwf.bounded v c hc
      omega
  | d + 1, v, hd, hlive => by
      rcases live_iff_exists_cell.mp hlive with ⟨c, hc⟩
      have hrc : c.rc = countId v s.roots + heapInDeg s.heap v :=
        wellFormed_exactRC hwf hc
      have hpos : c.rc ≥ 1 := hwf.posRC v c hc
      by_cases hroot : countId v s.roots ≥ 1
      · exact ⟨v, (countId_pos_iff_mem v s.roots).mp hroot, Reachable.refl v⟩
      · have hindeg : heapInDeg s.heap v ≥ 1 := by omega
        unfold heapInDeg at hindeg
        rcases (sumRange_pos_iff _ s.heap.nextId).mp hindeg with ⟨u, hult, hupos⟩
        cases hcu : s.heap.cells u with
        | none =>
          simp [hcu] at hupos
        | some cu =>
          simp [hcu] at hupos
          have hmem : v ∈ cu.children := (countId_pos_iff_mem v cu.children).mp hupos
          have hvlt : v < u := hwf.dag u cu v hcu hmem
          have hlive_u : Live s.heap u := live_iff_exists_cell.mpr ⟨cu, hcu⟩
          have hd_u : s.heap.nextId - u ≤ d := by omega
          rcases wellFormed_no_leaks_aux hwf d u hd_u hlive_u with ⟨r, hrmem, hrreach⟩
          have hedge : Edge s.heap u v := ⟨cu, hcu, hmem⟩
          exact ⟨r, hrmem, reachable_trans hrreach (Reachable.step hedge (Reachable.refl v))⟩

/-- Theorem 3 (Zero Memory Leaks): Every live node in a well-formed single-write
    value DAG is reachable from `roots`. -/
theorem wellFormed_no_leaks {s : State} (hwf : WellFormed s) {v : Nat}
    (hlive : Live s.heap v) : RootReachable s v :=
  wellFormed_no_leaks_aux hwf (s.heap.nextId - v) v (Nat.le_refl _) hlive

/-- Theorem 4 (Exact Tracing-GC Equivalence): Exact Perceus RC on an acyclic
    single-write DAG keeps alive the exact same set of nodes as stop-the-world
    tracing GC. -/
theorem wellFormed_exact_gc_parity {s : State} (hwf : WellFormed s) (v : Nat) :
    Live s.heap v ↔ RootReachable s v :=
  ⟨wellFormed_no_leaks hwf, wellFormed_no_dangling hwf⟩

theorem wellFormed_empty_roots_no_live {s : State} (hwf : WellFormed s)
    (hempty : s.roots = []) (v : Nat) : ¬ Live s.heap v := by
  intro hlive
  rcases wellFormed_no_leaks hwf hlive with ⟨r, hmem, _⟩
  rw [hempty] at hmem
  cases hmem

theorem wellFormed_empty_roots_liveCount_zero {s : State} (hwf : WellFormed s)
    (hempty : s.roots = []) : liveCount s.heap = 0 := by
  unfold liveCount
  apply (sumRange_eq_zero_iff _ s.heap.nextId).mpr
  intro i _
  have hn : ¬ Live s.heap i := wellFormed_empty_roots_no_live hwf hempty i
  unfold Live at hn
  cases hc : (s.heap.cells i).isSome with
  | false => rfl
  | true => exact False.elim (hn hc)

/-! ## Section 4: Operational Semantics — Single-Write Alloc, Dup & Perceus Drop -/

def setRc (h : Heap) (id : Nat) (newRc : Nat) : Heap :=
  { h with
    cells := fun k =>
      if k == id then
        match h.cells id with
        | none => none
        | some c => some { c with rc := newRc }
      else h.cells k }

def removeCell (h : Heap) (id : Nat) : Heap :=
  { h with cells := fun k => if k == id then none else h.cells k }

/-- Single-write allocation at fresh `id = s.heap.nextId`:
    children must already be live (hence `< nextId`), each child's RC increases
    by its multiplicity in `children`, and the new cell starts with `rc = 1`
    and is pushed onto `roots`. -/
def alloc (s : State) (children : List Nat) : State :=
  let newId := s.heap.nextId
  let newCells : Nat → Option Cell := fun k =>
    if k == newId then
      some { children := children, rc := 1 }
    else
      match s.heap.cells k with
      | none => none
      | some c => some { c with rc := c.rc + countId k children }
  { heap := { cells := newCells, nextId := newId + 1 }
    roots := newId :: s.roots }

/-- Root duplication: increments RC of a live object and pushes it to `roots`. -/
def dup (s : State) (x : Nat) : State :=
  match s.heap.cells x with
  | none => s
  | some c =>
    { heap := setRc s.heap x (c.rc + 1)
      roots := x :: s.roots }

theorem liveCount_setRc (h : Heap) (id newRc : Nat) :
    liveCount (setRc h id newRc) = liveCount h := by
  unfold liveCount
  apply sumRange_congr
  intro i _
  unfold setRc
  by_cases hi : i = id
  · subst hi
    simp only [beq_self_eq_true, ↓reduceIte]
    cases h.cells i <;> rfl
  · simp [beq_iff_eq, hi]

theorem liveCount_removeCell_lt {h : Heap} {id : Nat} {c : Cell}
    (hlt : id < h.nextId) (hc : h.cells id = some c) :
    liveCount (removeCell h id) + 1 = liveCount h := by
  unfold liveCount
  have hnext : (removeCell h id).nextId = h.nextId := rfl
  rw [hnext]
  have hupd := sumRange_update
    (f := fun k => if (h.cells k).isSome then 1 else 0)
    (g := fun k => if ((removeCell h id).cells k).isSome then 1 else 0)
    (k := id) hlt
    (fun i hne => by simp [removeCell, beq_iff_eq, hne])
  have hfn : (if (h.cells id).isSome then 1 else 0) = 1 := by simp [hc]
  have hgn : (if ((removeCell h id).cells id).isSome then 1 else 0) = 0 := by
    simp [removeCell]
  rw [hfn, hgn] at hupd
  omega

/-- Terminating Perceus cascading drop worklist.
    Every step either decrements `rc > 1` (keeping `liveCount` fixed while
    shrinking `work.length`) or frees a cell with `rc = 1` (strictly decreasing
    `liveCount`). -/
def dropWorklist (h : Heap) (work : List Nat) : Heap :=
  match work with
  | [] => h
  | x :: ws =>
    match _hc : h.cells x with
    | none => dropWorklist h ws
    | some c =>
      if c.rc > 1 then
        dropWorklist (setRc h x (c.rc - 1)) ws
      else
        if _hlt : x < h.nextId then
          dropWorklist (removeCell h x) (c.children ++ ws)
        else
          dropWorklist h ws
termination_by (liveCount h, work.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · rw [liveCount_setRc]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · have hdec := liveCount_removeCell_lt _hlt _hc
    exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

/-- Drop one occurrence of root `x` and immediately run Perceus cascading free. -/
def dropRoot (s : State) (x : Nat) : State :=
  { heap := dropWorklist s.heap [x]
    roots := removeOne x s.roots }

/-- Drain all roots sequentially, reclaiming the entire heap. -/
def drainRoots (s : State) : State :=
  match _hr : s.roots with
  | [] => s
  | r :: rs => drainRoots { heap := dropWorklist s.heap [r], roots := rs }
termination_by s.roots.length
decreasing_by
  simp [_hr]

/-! ## Section 5: Preservation & Exact Free Soundness Theorems -/

/-- Theorem 5 (`alloc_preserves_wellFormed`): Single-write allocation of a node
    whose children are live preserves all well-formedness invariants. -/
theorem alloc_preserves_wellFormed {s : State} {children : List Nat}
    (hwf : WellFormed s) (hch : ∀ c, c ∈ children → Live s.heap c) :
    WellFormed (alloc s children) := by
  have hlive_alloc : ∀ k, Live (alloc s children).heap k ↔ k = s.heap.nextId ∨ Live s.heap k := by
    intro k
    unfold Live alloc
    dsimp only
    by_cases hk : k = s.heap.nextId
    · subst hk; simp
    · simp only [beq_iff_eq, hk, ↓reduceIte, false_or]
      cases hck : s.heap.cells k <;> simp
  have hbounded : Bounded (alloc s children).heap := by
    intro id c hc
    unfold alloc at hc
    dsimp only at hc
    change id < s.heap.nextId + 1
    by_cases hid : id = s.heap.nextId
    · subst hid; omega
    · simp only [beq_iff_eq, hid, ↓reduceIte] at hc
      cases hck : s.heap.cells id with
      | none => simp [hck] at hc
      | some c0 =>
        have hlt := hwf.bounded id c0 hck
        omega
  have hdag : SingleWriteDag (alloc s children).heap := by
    intro u c v hc hmem
    unfold alloc at hc
    dsimp only at hc
    by_cases hu : u = s.heap.nextId
    · subst hu
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hc
      rw [← hc] at hmem
      rcases live_iff_exists_cell.mp (hch v hmem) with ⟨cv, hcv⟩
      exact hwf.bounded v cv hcv
    · simp only [beq_iff_eq, hu, ↓reduceIte] at hc
      cases hcu : s.heap.cells u with
      | none => simp [hcu] at hc
      | some c0 =>
        simp only [hcu, Option.some.injEq] at hc
        rw [← hc] at hmem
        exact hwf.dag u c0 v hcu hmem
  have hclosed : Closed (alloc s children).heap := by
    intro u c v hc hmem
    unfold alloc at hc
    dsimp only at hc
    by_cases hu : u = s.heap.nextId
    · subst hu
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hc
      rw [← hc] at hmem
      exact (hlive_alloc v).mpr (Or.inr (hch v hmem))
    · simp only [beq_iff_eq, hu, ↓reduceIte] at hc
      cases hcu : s.heap.cells u with
      | none => simp [hcu] at hc
      | some c0 =>
        simp only [hcu, Option.some.injEq] at hc
        rw [← hc] at hmem
        exact (hlive_alloc v).mpr (Or.inr (hwf.closed u c0 v hcu hmem))
  have hroots : RootsLive (alloc s children).heap (alloc s children).roots := by
    intro r hr
    unfold alloc at hr
    dsimp only at hr
    rcases List.mem_cons.mp hr with rfl | htail
    · exact (hlive_alloc s.heap.nextId).mpr (Or.inl rfl)
    · exact (hlive_alloc r).mpr (Or.inr (hwf.rootsLive r htail))
  have hindeg_alloc : ∀ v, heapInDeg (alloc s children).heap v =
      heapInDeg s.heap v + countId v children := by
    intro v
    unfold heapInDeg alloc
    dsimp only [sumRange]
    have hprefix : sumRange (fun u => match (if u == s.heap.nextId then some { children := children, rc := 1 }
        else match s.heap.cells u with
             | none => none
             | some c => some { c with rc := c.rc + countId u children }) with
        | none => 0
        | some c => countId v c.children) s.heap.nextId =
        sumRange (fun u => match s.heap.cells u with
        | none => 0
        | some c => countId v c.children) s.heap.nextId := by
      apply sumRange_congr
      intro i hi
      have hne : i ≠ s.heap.nextId := by omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      cases s.heap.cells i <;> rfl
    rw [hprefix]
    simp
  have hnewId_not_root : countId s.heap.nextId s.roots = 0 := by
    apply (countId_eq_zero_iff_not_mem s.heap.nextId s.roots).mpr
    intro hmem
    rcases live_iff_exists_cell.mp (hwf.rootsLive s.heap.nextId hmem) with ⟨c0, hc0⟩
    have hlt := hwf.bounded s.heap.nextId c0 hc0
    omega
  have hnewId_not_child : countId s.heap.nextId children = 0 := by
    apply (countId_eq_zero_iff_not_mem s.heap.nextId children).mpr
    intro hmem
    rcases live_iff_exists_cell.mp (hch s.heap.nextId hmem) with ⟨c0, hc0⟩
    have hlt := hwf.bounded s.heap.nextId c0 hc0
    omega
  have hnewId_indeg : heapInDeg s.heap s.heap.nextId = 0 := by
    unfold heapInDeg
    apply (sumRange_eq_zero_iff _ s.heap.nextId).mpr
    intro u hu
    cases hcu : s.heap.cells u with
    | none => rfl
    | some cu =>
      apply (countId_eq_zero_iff_not_mem s.heap.nextId cu.children).mpr
      intro hmem
      have hlt := hwf.dag u cu s.heap.nextId hcu hmem
      omega
  have hexact : ExactRCWithWork (alloc s children).heap (alloc s children).roots [] := by
    intro v c hc
    rw [hindeg_alloc v]
    unfold alloc at hc
    dsimp only at hc
    by_cases hv : v = s.heap.nextId
    · subst hv
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hc
      rw [← hc]
      simp [alloc, countId, hnewId_not_root, hnewId_indeg, hnewId_not_child]
    · simp only [beq_iff_eq, hv, ↓reduceIte] at hc
      cases hcv : s.heap.cells v with
      | none => simp [hcv] at hc
      | some c0 =>
        simp only [hcv, Option.some.injEq] at hc
        rw [← hc]
        have hold := wellFormed_exactRC hwf hcv
        have hnv : ¬ (s.heap.nextId = v) := Ne.symm hv
        simp only [alloc, countId, beq_iff_eq, hnv, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        omega
  have hpos : PositiveRC (alloc s children).heap := by
    intro v c hc
    unfold alloc at hc
    dsimp only at hc
    by_cases hv : v = s.heap.nextId
    · subst hv
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hc
      rw [← hc]
      simp
    · simp only [beq_iff_eq, hv, ↓reduceIte] at hc
      cases hcv : s.heap.cells v with
      | none => simp [hcv] at hc
      | some c0 =>
        simp only [hcv, Option.some.injEq] at hc
        rw [← hc]
        have h0 := hwf.posRC v c0 hcv
        dsimp only
        omega
  exact {
    bounded := hbounded
    dag := hdag
    closed := hclosed
    rootsLive := hroots
    workLive := fun _ h => by cases h
    exactRC := hexact
    posRC := hpos
  }

theorem heapInDeg_setRc (h : Heap) (x newRc v : Nat) :
    heapInDeg (setRc h x newRc) v = heapInDeg h v := by
  unfold heapInDeg setRc
  apply sumRange_congr
  intro u _
  by_cases hu : u = x
  · subst hu
    simp only [beq_self_eq_true, ↓reduceIte]
    cases h.cells u <;> rfl
  · simp [beq_iff_eq, hu]

theorem live_setRc_iff (h : Heap) (x newRc v : Nat) :
    Live (setRc h x newRc) v ↔ Live h v := by
  unfold Live setRc
  by_cases hv : v = x
  · subst hv
    simp only [beq_self_eq_true, ↓reduceIte]
    cases h.cells v <;> simp
  · simp [beq_iff_eq, hv]

/-- Theorem 6 (`dup_preserves_wellFormed`): Duplicating a live root preserves
    all well-formedness invariants. -/
theorem dup_preserves_wellFormed {s : State} {x : Nat}
    (hwf : WellFormed s) (hlive : Live s.heap x) :
    WellFormed (dup s x) := by
  rcases live_iff_exists_cell.mp hlive with ⟨cx, hcx⟩
  unfold dup
  simp only [hcx]
  refine {
    bounded := ?_
    dag := ?_
    closed := ?_
    rootsLive := ?_
    workLive := fun _ h => by cases h
    exactRC := ?_
    posRC := ?_
  }
  · intro id c hc
    unfold setRc at hc
    dsimp only at hc
    by_cases hid : id = x
    · subst hid; exact hwf.bounded id cx hcx
    · simp only [beq_iff_eq, hid, ↓reduceIte] at hc
      exact hwf.bounded id c hc
  · intro u c v hc hmem
    unfold setRc at hc
    dsimp only at hc
    by_cases hu : u = x
    · subst hu
      simp only [beq_self_eq_true, ↓reduceIte, hcx, Option.some.injEq] at hc
      rw [← hc] at hmem
      exact hwf.dag u cx v hcx hmem
    · simp only [beq_iff_eq, hu, ↓reduceIte] at hc
      exact hwf.dag u c v hc hmem
  · intro u c v hc hmem
    apply (live_setRc_iff s.heap x (cx.rc + 1) v).mpr
    unfold setRc at hc
    dsimp only at hc
    by_cases hu : u = x
    · subst hu
      simp only [beq_self_eq_true, ↓reduceIte, hcx, Option.some.injEq] at hc
      rw [← hc] at hmem
      exact hwf.closed u cx v hcx hmem
    · simp only [beq_iff_eq, hu, ↓reduceIte] at hc
      exact hwf.closed u c v hc hmem
  · intro r hr
    apply (live_setRc_iff s.heap x (cx.rc + 1) r).mpr
    rcases List.mem_cons.mp hr with rfl | htail
    · exact hlive
    · exact hwf.rootsLive r htail
  · intro v c hc
    rw [heapInDeg_setRc]
    unfold setRc at hc
    dsimp only at hc
    by_cases hv : v = x
    · subst hv
      simp only [beq_self_eq_true, ↓reduceIte, hcx, Option.some.injEq] at hc
      rw [← hc]
      have hold := wellFormed_exactRC hwf hcx
      simp only [countId, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · simp only [beq_iff_eq, hv, ↓reduceIte] at hc
      have hold := wellFormed_exactRC hwf hc
      have hxv : ¬ (x = v) := Ne.symm hv
      simp only [countId, beq_iff_eq, hxv, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      exact hold
  · intro v c hc
    unfold setRc at hc
    dsimp only at hc
    by_cases hv : v = x
    · subst hv
      simp only [beq_self_eq_true, ↓reduceIte, hcx, Option.some.injEq] at hc
      rw [← hc]
      dsimp only
      omega
    · simp only [beq_iff_eq, hv, ↓reduceIte] at hc
      exact hwf.posRC v c hc

theorem heapInDeg_removeCell {h : Heap} {x : Nat} {cx : Cell}
    (hlt : x < h.nextId) (hcx : h.cells x = some cx) (v : Nat) :
    heapInDeg (removeCell h x) v + countId v cx.children = heapInDeg h v := by
  unfold heapInDeg
  have hnext : (removeCell h x).nextId = h.nextId := rfl
  rw [hnext]
  have hupd := sumRange_update
    (f := fun u => match h.cells u with | none => 0 | some c => countId v c.children)
    (g := fun u => match (removeCell h x).cells u with | none => 0 | some c => countId v c.children)
    (k := x) hlt
    (fun i hne => by simp [removeCell, beq_iff_eq, hne])
  simp only [hcx, removeCell, beq_self_eq_true, ↓reduceIte, Nat.add_zero] at hupd
  exact hupd

theorem worklistWF_step_dec {h : Heap} {roots ws : List Nat} {x : Nat} {cx : Cell}
    (hwf : WorklistWF h roots (x :: ws)) (hcx : h.cells x = some cx) (hgt : cx.rc > 1) :
    WorklistWF (setRc h x (cx.rc - 1)) roots ws := by
  refine {
    bounded := ?_
    dag := ?_
    closed := ?_
    rootsLive := ?_
    workLive := ?_
    exactRC := ?_
    posRC := ?_
  }
  · intro id c hc
    unfold setRc at hc
    dsimp only at hc
    by_cases hid : id = x
    · subst hid; exact hwf.bounded id cx hcx
    · simp only [beq_iff_eq, hid, ↓reduceIte] at hc
      exact hwf.bounded id c hc
  · intro u c v hc hmem
    unfold setRc at hc
    dsimp only at hc
    by_cases hu : u = x
    · subst hu
      simp only [beq_self_eq_true, ↓reduceIte, hcx, Option.some.injEq] at hc
      rw [← hc] at hmem
      exact hwf.dag u cx v hcx hmem
    · simp only [beq_iff_eq, hu, ↓reduceIte] at hc
      exact hwf.dag u c v hc hmem
  · intro u c v hc hmem
    apply (live_setRc_iff h x (cx.rc - 1) v).mpr
    unfold setRc at hc
    dsimp only at hc
    by_cases hu : u = x
    · subst hu
      simp only [beq_self_eq_true, ↓reduceIte, hcx, Option.some.injEq] at hc
      rw [← hc] at hmem
      exact hwf.closed u cx v hcx hmem
    · simp only [beq_iff_eq, hu, ↓reduceIte] at hc
      exact hwf.closed u c v hc hmem
  · intro r hr
    exact (live_setRc_iff h x (cx.rc - 1) r).mpr (hwf.rootsLive r hr)
  · intro w hw
    exact (live_setRc_iff h x (cx.rc - 1) w).mpr (hwf.workLive w (List.mem_cons_of_mem x hw))
  · intro v c hc
    rw [heapInDeg_setRc]
    unfold setRc at hc
    dsimp only at hc
    by_cases hv : v = x
    · subst hv
      simp only [beq_self_eq_true, ↓reduceIte, hcx, Option.some.injEq] at hc
      rw [← hc]
      dsimp only
      have hold := hwf.exactRC v cx hcx
      simp only [countId, beq_self_eq_true, ↓reduceIte] at hold
      omega
    · simp only [beq_iff_eq, hv, ↓reduceIte] at hc
      have hold := hwf.exactRC v c hc
      have hxv : ¬ (x = v) := Ne.symm hv
      simp only [countId, beq_iff_eq, hxv, ↓reduceIte, Nat.zero_add] at hold
      exact hold
  · intro v c hc
    unfold setRc at hc
    dsimp only at hc
    by_cases hv : v = x
    · subst hv
      simp only [beq_self_eq_true, ↓reduceIte, hcx, Option.some.injEq] at hc
      rw [← hc]
      dsimp only
      omega
    · simp only [beq_iff_eq, hv, ↓reduceIte] at hc
      exact hwf.posRC v c hc

theorem worklistWF_step_free {h : Heap} {roots ws : List Nat} {x : Nat} {cx : Cell}
    (hwf : WorklistWF h roots (x :: ws)) (hcx : h.cells x = some cx) (hle : ¬ (cx.rc > 1)) :
    WorklistWF (removeCell h x) roots (cx.children ++ ws) := by
  have hxlt : x < h.nextId := hwf.bounded x cx hcx
  have hpos_x : cx.rc ≥ 1 := hwf.posRC x cx hcx
  have hrc1 : cx.rc = 1 := by omega
  have hex_x := hwf.exactRC x cx hcx
  simp only [countId, beq_self_eq_true, ↓reduceIte] at hex_x
  have hroot0 : countId x roots = 0 := by omega
  have hws0 : countId x ws = 0 := by omega
  have hindeg0 : heapInDeg h x = 0 := by omega
  have hx_not_roots : x ∉ roots := (countId_eq_zero_iff_not_mem x roots).mp hroot0
  have hx_not_ws : x ∉ ws := (countId_eq_zero_iff_not_mem x ws).mp hws0
  have hx_not_children : x ∉ cx.children := by
    intro hmem
    have hlt := hwf.dag x cx x hcx hmem
    exact Nat.lt_irrefl x hlt
  have hlive_rem : ∀ v, v ≠ x → Live h v → Live (removeCell h x) v := by
    intro v hne hlv
    unfold Live removeCell
    simp only [beq_iff_eq, hne, ↓reduceIte]
    exact hlv
  refine {
    bounded := ?_
    dag := ?_
    closed := ?_
    rootsLive := ?_
    workLive := ?_
    exactRC := ?_
    posRC := ?_
  }
  · intro id c hc
    unfold removeCell at hc
    dsimp only at hc
    by_cases hid : id = x
    · simp [hid] at hc
    · simp only [beq_iff_eq, hid, ↓reduceIte] at hc
      exact hwf.bounded id c hc
  · intro u c v hc hmem
    unfold removeCell at hc
    dsimp only at hc
    by_cases hu : u = x
    · simp [hu] at hc
    · simp only [beq_iff_eq, hu, ↓reduceIte] at hc
      exact hwf.dag u c v hc hmem
  · intro u c v hc hmem
    unfold removeCell at hc
    dsimp only at hc
    by_cases hu : u = x
    · simp [hu] at hc
    · simp only [beq_iff_eq, hu, ↓reduceIte] at hc
      have hne : v ≠ x := by
        intro hveq
        subst hveq
        have hult : u < h.nextId := hwf.bounded u c hc
        have hzero := (sumRange_eq_zero_iff _ h.nextId).mp hindeg0 u hult
        simp only [hc] at hzero
        exact (countId_eq_zero_iff_not_mem v c.children).mp hzero hmem
      exact hlive_rem v hne (hwf.closed u c v hc hmem)
  · intro r hr
    have hne : r ≠ x := fun h => hx_not_roots (h ▸ hr)
    exact hlive_rem r hne (hwf.rootsLive r hr)
  · intro w hw
    rcases List.mem_append.mp hw with hch | htail
    · have hne : w ≠ x := fun h => hx_not_children (h ▸ hch)
      exact hlive_rem w hne (hwf.closed x cx w hcx hch)
    · have hne : w ≠ x := fun h => hx_not_ws (h ▸ htail)
      exact hlive_rem w hne (hwf.workLive w (List.mem_cons_of_mem x htail))
  · intro v c hc
    unfold removeCell at hc
    dsimp only at hc
    by_cases hv : v = x
    · simp [hv] at hc
    · simp only [beq_iff_eq, hv, ↓reduceIte] at hc
      have hold := hwf.exactRC v c hc
      have hxv : ¬ (x = v) := Ne.symm hv
      simp only [countId, beq_iff_eq, hxv, ↓reduceIte, Nat.zero_add] at hold
      have hdec := heapInDeg_removeCell hxlt hcx v
      rw [countId_append]
      omega
  · intro v c hc
    unfold removeCell at hc
    dsimp only at hc
    by_cases hv : v = x
    · simp [hv] at hc
    · simp only [beq_iff_eq, hv, ↓reduceIte] at hc
      exact hwf.posRC v c hc

theorem dropWorklist_preserves_wellFormed (h : Heap) (roots work : List Nat)
    (hwf : WorklistWF h roots work) :
    WellFormed { heap := dropWorklist h work, roots := roots } := by
  match work with
  | [] =>
    rw [dropWorklist]
    exact hwf
  | x :: ws =>
    have hlive_x : Live h x := hwf.workLive x List.mem_cons_self
    rcases live_iff_exists_cell.mp hlive_x with ⟨cx, hcx⟩
    rw [dropWorklist]
    split
    · next hnone => rw [hcx] at hnone; cases hnone
    · next c hc =>
      rw [hcx] at hc
      injection hc with heq
      subst heq
      by_cases hgt : cx.rc > 1
      · simp only [hgt, ↓reduceIte]
        have hstep := worklistWF_step_dec hwf hcx hgt
        exact dropWorklist_preserves_wellFormed (setRc h x (cx.rc - 1)) roots ws hstep
      · have hxlt : x < h.nextId := hwf.bounded x cx hcx
        simp only [hgt, ↓reduceIte, hxlt, ↓reduceDIte]
        have hstep := worklistWF_step_free hwf hcx hgt
        exact dropWorklist_preserves_wellFormed (removeCell h x) roots (cx.children ++ ws) hstep
termination_by (liveCount h, work.length)
decreasing_by
  · rw [liveCount_setRc]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · have hdec := liveCount_removeCell_lt hxlt hcx
    exact Prod.Lex.left _ _ (by omega)

/-- Theorem 7 (`dropRoot_preserves_wellFormed`): Dropping a root triggers
    terminating Perceus cascading free and preserves `WellFormed`. -/
theorem dropRoot_preserves_wellFormed {s : State} {x : Nat}
    (hwf : WellFormed s) (hmem : x ∈ s.roots) :
    WellFormed (dropRoot s x) := by
  have hwork : WorklistWF s.heap (removeOne x s.roots) [x] := {
    bounded := hwf.bounded
    dag := hwf.dag
    closed := hwf.closed
    rootsLive := fun r hr => hwf.rootsLive r (mem_of_mem_removeOne hr)
    workLive := fun w hw => by
      simp only [List.mem_singleton] at hw
      subst hw
      exact hwf.rootsLive w hmem
    exactRC := fun v c hc => by
      have hold := wellFormed_exactRC hwf hc
      by_cases hv : v = x
      · subst hv
        have hrem := countId_removeOne_eq v s.roots hmem
        simp only [countId, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · have hrem := countId_removeOne_ne hv s.roots
        have hxv : ¬ (x = v) := Ne.symm hv
        simp only [countId, beq_iff_eq, hxv, ↓reduceIte, Nat.zero_add]
        omega
    posRC := hwf.posRC
  }
  exact dropWorklist_preserves_wellFormed s.heap (removeOne x s.roots) [x] hwork

/-- Theorem 8 (`dropRoot_exact_gc_parity`): After `dropRoot s x`, live cells
    match exact tracing-GC reachability from the remaining roots. -/
theorem dropRoot_exact_gc_parity {s : State} {x : Nat}
    (hwf : WellFormed s) (hmem : x ∈ s.roots) (v : Nat) :
    Live (dropRoot s x).heap v ↔ RootReachable (dropRoot s x) v :=
  wellFormed_exact_gc_parity (dropRoot_preserves_wellFormed hwf hmem) v

theorem drainRoots_preserves_wellFormed (s : State) (hwf : WellFormed s) :
    WellFormed (drainRoots s) ∧ (drainRoots s).roots = [] := by
  rw [drainRoots]
  split
  · next hr => exact ⟨hwf, hr⟩
  · next r rs hr =>
    have hmem : r ∈ s.roots := by rw [hr]; exact List.mem_cons_self
    have hdrop := dropRoot_preserves_wellFormed hwf hmem
    have hrem : removeOne r s.roots = rs := by
      rw [hr]
      simp [removeOne]
    have hnext : WellFormed { heap := dropWorklist s.heap [r], roots := rs } := by
      simpa [dropRoot, hrem] using hdrop
    exact drainRoots_preserves_wellFormed { heap := dropWorklist s.heap [r], roots := rs } hnext
termination_by s.roots.length
decreasing_by
  simp [*]

/-- Theorem 9 (`drainRoots_frees_entire_heap`): Draining all roots reclaims
    100% of live cells deterministically with zero tracing GC. -/
theorem drainRoots_frees_entire_heap (s : State) (hwf : WellFormed s) :
    liveCount (drainRoots s).heap = 0 ∧ ∀ v, ¬ Live (drainRoots s).heap v := by
  rcases drainRoots_preserves_wellFormed s hwf with ⟨hwf', hempty⟩
  exact ⟨wellFormed_empty_roots_liveCount_zero hwf' hempty,
         wellFormed_empty_roots_no_live hwf' hempty⟩

/-! ## Section 6: Fail-Closed Negative-Control Refutation Theorems -/

/-- Negative Control 1: Relaxing `SingleWriteDag` allows a 2-node cycle
    (`0 -> 1`, `1 -> 0`, `rc = 1` each, `roots = []`) that satisfies `Bounded`,
    `Closed`, `RootsLive`, `ExactRCWithWork`, and `PositiveRC`, yet leaks both
    nodes permanently under pure RC. -/
def twoNodeCycleHeap : Heap :=
  { cells := fun id =>
      if id == 0 then some { children := [1], rc := 1 }
      else if id == 1 then some { children := [0], rc := 1 }
      else none
    nextId := 2 }

def twoNodeCycleState : State :=
  { heap := twoNodeCycleHeap, roots := [] }

theorem neg_two_node_cycle_leaks :
    Bounded twoNodeCycleHeap ∧
    Closed twoNodeCycleHeap ∧
    RootsLive twoNodeCycleHeap [] ∧
    ExactRCWithWork twoNodeCycleHeap [] [] ∧
    PositiveRC twoNodeCycleHeap ∧
    ¬ SingleWriteDag twoNodeCycleHeap ∧
    Live twoNodeCycleHeap 0 ∧
    Live twoNodeCycleHeap 1 ∧
    ¬ RootReachable twoNodeCycleState 0 ∧
    ¬ RootReachable twoNodeCycleState 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id c hc
    unfold twoNodeCycleHeap at hc
    dsimp only at hc
    change id < 2
    split at hc
    · next h0 => simp only [beq_iff_eq] at h0; omega
    · split at hc
      · next h1 => simp only [beq_iff_eq] at h1; omega
      · cases hc
  · intro u c v hc hmem
    unfold twoNodeCycleHeap at hc
    dsimp only at hc
    split at hc
    · simp only [Option.some.injEq] at hc
      rw [← hc, List.mem_singleton] at hmem
      subst hmem
      simp [Live, twoNodeCycleHeap]
    · split at hc
      · simp only [Option.some.injEq] at hc
        rw [← hc, List.mem_singleton] at hmem
        subst hmem
        simp [Live, twoNodeCycleHeap]
      · cases hc
  · intro r hr; cases hr
  · intro v c hc
    unfold twoNodeCycleHeap at hc
    dsimp only at hc
    split at hc
    · next h0 =>
      simp only [beq_iff_eq] at h0
      subst h0
      simp only [Option.some.injEq] at hc
      rw [← hc]
      decide
    · split at hc
      · next h1 =>
        simp only [beq_iff_eq] at h1
        subst h1
        simp only [Option.some.injEq] at hc
        rw [← hc]
        decide
      · cases hc
  · intro v c hc
    unfold twoNodeCycleHeap at hc
    dsimp only at hc
    split at hc
    · simp only [Option.some.injEq] at hc; rw [← hc]; dsimp only; omega
    · split at hc
      · simp only [Option.some.injEq] at hc; rw [← hc]; dsimp only; omega
      · cases hc
  · intro hdag
    have hlt : 1 < 0 := hdag 0 { children := [1], rc := 1 } 1 (by rfl) (by simp)
    omega
  · simp [Live, twoNodeCycleHeap]
  · simp [Live, twoNodeCycleHeap]
  · rintro ⟨r, hr, _⟩; cases hr
  · rintro ⟨r, hr, _⟩; cases hr

/-- Negative Control 2: A single self-referential node (`0 -> 0`, `rc = 1`,
    `roots = []`) violates `SingleWriteDag`, satisfies `Closed` and exact RC,
    and leaks permanently. -/
def selfCycleHeap : Heap :=
  { cells := fun id => if id == 0 then some { children := [0], rc := 1 } else none
    nextId := 1 }

def selfCycleState : State :=
  { heap := selfCycleHeap, roots := [] }

theorem neg_self_cycle_leaks :
    Bounded selfCycleHeap ∧
    Closed selfCycleHeap ∧
    ExactRCWithWork selfCycleHeap [] [] ∧
    ¬ SingleWriteDag selfCycleHeap ∧
    Live selfCycleHeap 0 ∧
    ¬ RootReachable selfCycleState 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id c hc
    unfold selfCycleHeap at hc
    dsimp only at hc
    change id < 1
    split at hc
    · next h0 => simp only [beq_iff_eq] at h0; omega
    · cases hc
  · intro u c v hc hmem
    unfold selfCycleHeap at hc
    dsimp only at hc
    split at hc
    · simp only [Option.some.injEq] at hc
      rw [← hc, List.mem_singleton] at hmem
      subst hmem
      simp [Live, selfCycleHeap]
    · cases hc
  · intro v c hc
    unfold selfCycleHeap at hc
    dsimp only at hc
    split at hc
    · next h0 =>
      simp only [beq_iff_eq] at h0
      subst h0
      simp only [Option.some.injEq] at hc
      rw [← hc]
      decide
    · cases hc
  · intro hdag
    have hlt : 0 < 0 := hdag 0 { children := [0], rc := 1 } 0 (by rfl) (by simp)
    omega
  · simp [Live, selfCycleHeap]
  · rintro ⟨r, hr, _⟩; cases hr

/-- Negative Control 3: Even on a strictly acyclic DAG, overcounting `rc`
    (`rc = 2` for a node with only 1 root) causes `dropRoot` to leak the node
    after the sole root is dropped. -/
def overcountedHeap : Heap :=
  { cells := fun id => if id == 0 then some { children := [], rc := 2 } else none
    nextId := 1 }

def overcountedState : State :=
  { heap := overcountedHeap, roots := [0] }

theorem neg_overcounted_rc_leaks_acyclic :
    SingleWriteDag overcountedHeap ∧
    ¬ ExactRCWithWork overcountedHeap [0] [] ∧
    (dropRoot overcountedState 0).roots = [] ∧
    Live (dropRoot overcountedState 0).heap 0 ∧
    ¬ RootReachable (dropRoot overcountedState 0) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u c v hc hmem
    unfold overcountedHeap at hc
    dsimp only at hc
    split at hc
    · simp only [Option.some.injEq] at hc
      rw [← hc] at hmem
      cases hmem
    · cases hc
  · intro hex
    have h := hex 0 { children := [], rc := 2 } (by rfl)
    simp [countId, heapInDeg, sumRange, overcountedHeap] at h
  · rfl
  · simp [dropRoot, dropWorklist, setRc, overcountedState, overcountedHeap, Live]
  · rintro ⟨r, hr, _⟩
    cases hr

/-- Negative Control 4: On a strictly acyclic DAG, undercounting `rc`
    (`rc = 1` for a node held by 2 roots `[0, 0]`) causes `dropRoot` to
    prematurely free the node while the second root still references it
    (use-after-free / dangling root pointer). -/
def undercountedHeap : Heap :=
  { cells := fun id => if id == 0 then some { children := [], rc := 1 } else none
    nextId := 1 }

def undercountedState : State :=
  { heap := undercountedHeap, roots := [0, 0] }

theorem neg_undercounted_rc_dangling_root :
    SingleWriteDag undercountedHeap ∧
    ¬ ExactRCWithWork undercountedHeap [0, 0] [] ∧
    0 ∈ (dropRoot undercountedState 0).roots ∧
    ¬ Live (dropRoot undercountedState 0).heap 0 ∧
    ¬ RootsLive (dropRoot undercountedState 0).heap (dropRoot undercountedState 0).roots := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u c v hc hmem
    unfold undercountedHeap at hc
    dsimp only at hc
    split at hc
    · simp only [Option.some.injEq] at hc
      rw [← hc] at hmem
      cases hmem
    · cases hc
  · intro hex
    have h := hex 0 { children := [], rc := 1 } (by rfl)
    simp [countId, heapInDeg, sumRange, undercountedHeap] at h
  · simp [dropRoot, removeOne, undercountedState]
  · simp [dropRoot, dropWorklist, removeCell, undercountedState, undercountedHeap, Live]
  · intro hrl
    have hlive : Live (dropRoot undercountedState 0).heap 0 :=
      hrl 0 (by simp [dropRoot, removeOne, undercountedState])
    simp [dropRoot, dropWorklist, removeCell, undercountedState, undercountedHeap, Live] at hlive

/-! ## Section 7: Master Soundness Theorem & Zero-Trust Axiom Audit -/

theorem perceus_acyclic_value_graph_exact_free_master :
    (∀ h, SingleWriteDag h → ∀ u, ¬ ReachPlus h u u) ∧
    (∀ s, WellFormed s → ∀ v, Live s.heap v ↔ RootReachable s v) ∧
    (∀ s children, WellFormed s → (∀ c, c ∈ children → Live s.heap c) →
      WellFormed (alloc s children)) ∧
    (∀ s x, WellFormed s → Live s.heap x → WellFormed (dup s x)) ∧
    (∀ s x, WellFormed s → x ∈ s.roots →
      WellFormed (dropRoot s x) ∧
      ∀ v, Live (dropRoot s x).heap v ↔ RootReachable (dropRoot s x) v) ∧
    (∀ s, WellFormed s →
      liveCount (drainRoots s).heap = 0 ∧ ∀ v, ¬ Live (drainRoots s).heap v) ∧
    (¬ SingleWriteDag twoNodeCycleHeap ∧ Live twoNodeCycleHeap 0 ∧ ¬ RootReachable twoNodeCycleState 0) ∧
    (¬ SingleWriteDag selfCycleHeap ∧ Live selfCycleHeap 0 ∧ ¬ RootReachable selfCycleState 0) ∧
    (Live (dropRoot overcountedState 0).heap 0 ∧ ¬ RootReachable (dropRoot overcountedState 0) 0) ∧
    (0 ∈ (dropRoot undercountedState 0).roots ∧ ¬ Live (dropRoot undercountedState 0).heap 0) :=
  ⟨fun _ hdag u => singleWriteDag_acyclic hdag u,
   fun _ hwf v => wellFormed_exact_gc_parity hwf v,
   fun _ _ hwf hch => alloc_preserves_wellFormed hwf hch,
   fun _ _ hwf hlive => dup_preserves_wellFormed hwf hlive,
   fun _ _ hwf hmem => ⟨dropRoot_preserves_wellFormed hwf hmem, dropRoot_exact_gc_parity hwf hmem⟩,
   fun s hwf => drainRoots_frees_entire_heap s hwf,
   ⟨neg_two_node_cycle_leaks.2.2.2.2.2.1,
    neg_two_node_cycle_leaks.2.2.2.2.2.2.1,
    neg_two_node_cycle_leaks.2.2.2.2.2.2.2.2.1⟩,
   ⟨neg_self_cycle_leaks.2.2.2.1,
    neg_self_cycle_leaks.2.2.2.2.1,
    neg_self_cycle_leaks.2.2.2.2.2⟩,
   ⟨neg_overcounted_rc_leaks_acyclic.2.2.2.1,
    neg_overcounted_rc_leaks_acyclic.2.2.2.2⟩,
   ⟨neg_undercounted_rc_dangling_root.2.2.1,
    neg_undercounted_rc_dangling_root.2.2.2.1⟩⟩

#print axioms perceus_acyclic_value_graph_exact_free_master

end ZedVerify.PerceusAcyclicValueGraphExactFreeSound
