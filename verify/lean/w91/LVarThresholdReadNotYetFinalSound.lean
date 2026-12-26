/-!
# Quasi-Determinism of LVars Threshold Reads Returning `#notYetFinal` on Growing Lattices Without Retraction

Standalone, zero-import, zero-trust Lean 4 formalization (`w91_lean_11_lvar_notyetfinal`)
of quasi-determinism for monotone lattice variables (LVars) whose threshold reads return
Zed's `#notYetFinal` failure atom below threshold and never retract once a threshold
witness is observed on a growing conflict-free lattice.

## Formalized Model & Main Theorems
1. **Bounded Join-Semilattice with Conflict Top (`BoundedJoinLattice`)**:
   - Associativity, commutativity, idempotence, bottom identity, top absorption, and
     decidable partial order `leq a b = true ↔ join a b = b`.
   - Derived order laws (reflexivity, antisymmetry, transitivity, least upper bound,
     join monotonicity, top maximality).
   - Pairwise incompatibility (`PairwiseIncompatible T`): distinct thresholds in `T`
     join to `top`, guaranteeing at most one threshold is satisfied by any non-`top`
     lattice state.
2. **Zed Failure Atoms & Outcome Refinement (`ReadOutcome`, `OutcomeRefines`, `QuasiEq`)**:
   - Failure atoms `#notYetFinal`, `#latticeConflict`, and `#alreadyFrozen`.
   - Partial order `OutcomeRefines` capturing non-retracting progression from
     `#notYetFinal` to a unique `.ok t` (or `#latticeConflict`).
   - Quasi-determinism predicate `QuasiEq o1 o2`: any two succeeding reads agree on the
     exact same witness (`o1 = .ok v1 → o2 = .ok v2 → v1 = v2`).
3. **Growing-Lattice Store & Schedule Confluence**:
   - Multi-LVar functional store `Store L := Nat → L` with monotone `put` transitions.
   - Single-step and multi-step monotonicity (`runPuts_monotone`) and lattice non-retraction.
   - Commutativity of `put` (`stepPut_comm`), permutation invariance (`runPuts_perm_invariant`),
     and Church-Rosser diamond property (`store_diamond`).
   - Monotone `LVarState` with irreversible `freeze` barrier and pre-freeze `#notYetFinal`.
4. **Threshold Read Soundness, Non-Retraction & Quasi-Determinism**:
   - `thresholdRead_notYetFinal_iff`: exact characterization of `#notYetFinal`.
   - `thresholdRead_unique_witness`: unique witness selection under `PairwiseIncompatible`.
   - `thresholdRead_non_retraction`: once `.ok t` is observed, no growing conflict-free
     extension can retract to `#notYetFinal` or flip to another witness.
   - `thresholdRead_refines_monotone`: `leq s1 s2 = true → OutcomeRefines (read s1) (read s2)`.
   - `thresholdRead_order_independent`: permutation invariance over threshold lists.
   - `thresholdRead_quasi_deterministic`: any two reachable stores sharing a conflict-free
     upper bound (in particular, any two sub-schedules of a common pool of `put` ops)
     produce quasi-equal outcomes.
   - `store_notYetFinal_converges`: a `#notYetFinal` read on a prefix schedule
     converges to the exact witness `.ok t` once the remaining writes are applied.
   - `readPair_non_retraction` and `readPair_quasi_deterministic`: failure-atom
     short-circuiting composition across two LVars.
5. **Concrete Bounded Lattice Instances & Executable Witnesses (`rfl` / `decide`)**:
   - `FlatVal` (single-assignment IVar lattice with conflict `top`).
   - `QuorumLat` (3-node monotone bitmask lattice with conflict `top`).
   - Verified end-to-end execution traces via `rfl` and `decide`.
6. **Negative Counterexample Theorems**:
   - Refutation 1: Dropping `PairwiseIncompatible` breaks `QuasiEq`.
   - Refutation 2: Allowing retraction (`overwrite`) breaks `OutcomeRefines` and `QuasiEq`.
   - Refutation 3: Returning a default value instead of `#notYetFinal` breaks `QuasiEq`.
   - Refutation 4: Omitting the `top` conflict guard breaks threshold-list order
     independence and `QuasiEq`.
   - Refutation 5: Non-commutative updates (`last-writer-wins`) break schedule confluence.
-/

namespace ZedVerify.W91.LVarThresholdReadNotYetFinalSound

/-! ## Section 1: Bounded Join-Semilattice with Conflict Top -/

/-- A bounded join-semilattice with bottom `bot`, conflict top `top`,
    and a decidable partial order `leq` characterized by `join`. -/
class BoundedJoinLattice (L : Type) where
  bot : L
  top : L
  join : L → L → L
  leq : L → L → Bool
  join_assoc : ∀ a b c : L, join (join a b) c = join a (join b c)
  join_comm : ∀ a b : L, join a b = join b a
  join_idem : ∀ a : L, join a a = a
  join_bot_left : ∀ a : L, join bot a = a
  join_top_left : ∀ a : L, join top a = top
  leq_iff_join_eq : ∀ a b : L, leq a b = true ↔ join a b = b
  bot_ne_top : bot ≠ top

section LatticeAlgebra

variable {L : Type} [BoundedJoinLattice L]

theorem join_bot_right (a : L) :
    BoundedJoinLattice.join a BoundedJoinLattice.bot = a := by
  rw [BoundedJoinLattice.join_comm, BoundedJoinLattice.join_bot_left]

theorem join_top_right (a : L) :
    BoundedJoinLattice.join a BoundedJoinLattice.top = BoundedJoinLattice.top := by
  rw [BoundedJoinLattice.join_comm, BoundedJoinLattice.join_top_left]

theorem leq_refl (a : L) : BoundedJoinLattice.leq a a = true :=
  (BoundedJoinLattice.leq_iff_join_eq a a).2 (BoundedJoinLattice.join_idem a)

theorem leq_bot (a : L) : BoundedJoinLattice.leq BoundedJoinLattice.bot a = true :=
  (BoundedJoinLattice.leq_iff_join_eq BoundedJoinLattice.bot a).2
    (BoundedJoinLattice.join_bot_left a)

theorem leq_top (a : L) : BoundedJoinLattice.leq a BoundedJoinLattice.top = true :=
  (BoundedJoinLattice.leq_iff_join_eq a BoundedJoinLattice.top).2 (join_top_right a)

theorem leq_antisymm {a b : L}
    (hab : BoundedJoinLattice.leq a b = true)
    (hba : BoundedJoinLattice.leq b a = true) : a = b := by
  have h1 : BoundedJoinLattice.join a b = b := (BoundedJoinLattice.leq_iff_join_eq a b).1 hab
  have h2 : BoundedJoinLattice.join b a = a := (BoundedJoinLattice.leq_iff_join_eq b a).1 hba
  rw [← h2, BoundedJoinLattice.join_comm, h1]

theorem leq_trans {a b c : L}
    (hab : BoundedJoinLattice.leq a b = true)
    (hbc : BoundedJoinLattice.leq b c = true) :
    BoundedJoinLattice.leq a c = true := by
  have h1 : BoundedJoinLattice.join a b = b := (BoundedJoinLattice.leq_iff_join_eq a b).1 hab
  have h2 : BoundedJoinLattice.join b c = c := (BoundedJoinLattice.leq_iff_join_eq b c).1 hbc
  apply (BoundedJoinLattice.leq_iff_join_eq a c).2
  calc
    BoundedJoinLattice.join a c
        = BoundedJoinLattice.join a (BoundedJoinLattice.join b c) := by rw [h2]
    _ = BoundedJoinLattice.join (BoundedJoinLattice.join a b) c := by
          rw [BoundedJoinLattice.join_assoc]
    _ = BoundedJoinLattice.join b c := by rw [h1]
    _ = c := h2

theorem leq_join_left (a b : L) :
    BoundedJoinLattice.leq a (BoundedJoinLattice.join a b) = true := by
  apply (BoundedJoinLattice.leq_iff_join_eq a (BoundedJoinLattice.join a b)).2
  rw [← BoundedJoinLattice.join_assoc, BoundedJoinLattice.join_idem]

theorem leq_join_right (a b : L) :
    BoundedJoinLattice.leq b (BoundedJoinLattice.join a b) = true := by
  rw [BoundedJoinLattice.join_comm]
  exact leq_join_left b a

theorem join_lub {a b c : L}
    (hac : BoundedJoinLattice.leq a c = true)
    (hbc : BoundedJoinLattice.leq b c = true) :
    BoundedJoinLattice.leq (BoundedJoinLattice.join a b) c = true := by
  have h1 : BoundedJoinLattice.join a c = c := (BoundedJoinLattice.leq_iff_join_eq a c).1 hac
  have h2 : BoundedJoinLattice.join b c = c := (BoundedJoinLattice.leq_iff_join_eq b c).1 hbc
  apply (BoundedJoinLattice.leq_iff_join_eq (BoundedJoinLattice.join a b) c).2
  rw [BoundedJoinLattice.join_assoc, h2, h1]

theorem join_mono {a1 a2 b1 b2 : L}
    (ha : BoundedJoinLattice.leq a1 a2 = true)
    (hb : BoundedJoinLattice.leq b1 b2 = true) :
    BoundedJoinLattice.leq (BoundedJoinLattice.join a1 b1)
      (BoundedJoinLattice.join a2 b2) = true :=
  join_lub
    (leq_trans ha (leq_join_left a2 b2))
    (leq_trans hb (leq_join_right a2 b2))

theorem top_maximal {a : L}
    (h : BoundedJoinLattice.leq BoundedJoinLattice.top a = true) :
    a = BoundedJoinLattice.top :=
  (leq_antisymm h (leq_top a)).symm

theorem leq_top_iff_eq_top (a : L) :
    BoundedJoinLattice.leq BoundedJoinLattice.top a = true ↔
      a = BoundedJoinLattice.top := by
  constructor
  · exact top_maximal
  · intro h
    rw [h]
    exact leq_refl BoundedJoinLattice.top

theorem isTop_false_iff_ne_top (a : L) :
    BoundedJoinLattice.leq BoundedJoinLattice.top a = false ↔
      a ≠ BoundedJoinLattice.top := by
  constructor
  · intro hf heq
    rw [heq] at hf
    have ht : BoundedJoinLattice.leq (BoundedJoinLattice.top : L) BoundedJoinLattice.top = true :=
      leq_refl BoundedJoinLattice.top
    rw [ht] at hf
    contradiction
  · intro hne
    cases h : BoundedJoinLattice.leq BoundedJoinLattice.top a with
    | false => rfl
    | true => exact False.elim (hne (top_maximal h))

/-! ### Pairwise Incompatible Threshold Sets -/

/-- Two thresholds are incompatible when their join is the conflict top element. -/
def Incompatible (a b : L) : Prop :=
  BoundedJoinLattice.join a b = BoundedJoinLattice.top

/-- A threshold list is pairwise incompatible when any two distinct elements in the list
    join to `top`. (Duplicates of the same threshold are harmless.) -/
def PairwiseIncompatible (T : List L) : Prop :=
  ∀ t1 t2 : L, t1 ∈ T → t2 ∈ T → t1 ≠ t2 → Incompatible t1 t2

/-- Fundamental uniqueness lemma for pairwise incompatible threshold sets:
    on any conflict-free state `s ≠ top`, at most one threshold in `T` can be satisfied. -/
theorem incompatible_unique_match {T : List L} {s t1 t2 : L}
    (hInc : PairwiseIncompatible T)
    (hs : s ≠ BoundedJoinLattice.top)
    (ht1 : t1 ∈ T) (ht2 : t2 ∈ T)
    (hle1 : BoundedJoinLattice.leq t1 s = true)
    (hle2 : BoundedJoinLattice.leq t2 s = true) :
    t1 = t2 := by
  cases h : BoundedJoinLattice.leq t1 t2 with
  | true =>
    cases h' : BoundedJoinLattice.leq t2 t1 with
    | true => exact leq_antisymm h h'
    | false =>
      have hne : t1 ≠ t2 := by
        intro heq
        rw [heq, leq_refl] at h'
        contradiction
      have htop : BoundedJoinLattice.join t1 t2 = BoundedJoinLattice.top :=
        hInc t1 t2 ht1 ht2 hne
      have hleTop : BoundedJoinLattice.leq BoundedJoinLattice.top s = true := by
        rw [← htop]
        exact join_lub hle1 hle2
      exact False.elim (hs (top_maximal hleTop))
  | false =>
    have hne : t1 ≠ t2 := by
      intro heq
      rw [heq, leq_refl] at h
      contradiction
    have htop : BoundedJoinLattice.join t1 t2 = BoundedJoinLattice.top :=
      hInc t1 t2 ht1 ht2 hne
    have hleTop : BoundedJoinLattice.leq BoundedJoinLattice.top s = true := by
      rw [← htop]
      exact join_lub hle1 hle2
    exact False.elim (hs (top_maximal hleTop))

end LatticeAlgebra

/-! ## Section 2: Zed Failure Atoms, Outcome Refinement & Quasi-Determinism -/

/-- Zed failure atoms relevant to LVars threshold reads and freeze barriers. -/
inductive FailureAtom where
  | notYetFinal
  | latticeConflict
  | alreadyFrozen
  deriving DecidableEq, Repr

/-- Outcome of an LVar threshold read: either a committed witness `.ok v`
    or a Zed failure atom `.fail atom`. -/
inductive ReadOutcome (α : Type) where
  | ok (v : α)
  | fail (atom : FailureAtom)
  deriving DecidableEq, Repr

/-- Information-refinement partial order on `ReadOutcome`:
    `#notYetFinal` can refine to any outcome; `.ok v` can never retract to `#notYetFinal`
    or flip to `.ok v'` with `v' ≠ v`, and can only escalate to `#latticeConflict` if
    a conflicting write drives the lattice to `top`. -/
inductive OutcomeRefines {α : Type} : ReadOutcome α → ReadOutcome α → Prop where
  | refl (o : ReadOutcome α) : OutcomeRefines o o
  | fromNotYetFinal (o : ReadOutcome α) : OutcomeRefines (.fail .notYetFinal) o
  | toConflict (v : α) : OutcomeRefines (.ok v) (.fail .latticeConflict)

theorem outcomeRefines_refl {α : Type} (o : ReadOutcome α) : OutcomeRefines o o :=
  OutcomeRefines.refl o

theorem outcomeRefines_trans {α : Type} {o1 o2 o3 : ReadOutcome α}
    (h12 : OutcomeRefines o1 o2) (h23 : OutcomeRefines o2 o3) :
    OutcomeRefines o1 o3 := by
  cases h12 with
  | refl => exact h23
  | fromNotYetFinal => exact OutcomeRefines.fromNotYetFinal o3
  | toConflict v =>
    cases h23 with
    | refl => exact OutcomeRefines.toConflict v

theorem outcomeRefines_antisymm {α : Type} {o1 o2 : ReadOutcome α}
    (h12 : OutcomeRefines o1 o2) (h21 : OutcomeRefines o2 o1) :
    o1 = o2 := by
  cases h12 with
  | refl => rfl
  | fromNotYetFinal =>
    cases h21 with
    | refl => rfl
    | fromNotYetFinal => rfl
  | toConflict _ =>
    cases h21

/-- No-retraction consequence of `OutcomeRefines`: an `.ok v` outcome can never
    refine back to `#notYetFinal`. -/
theorem outcomeRefines_no_retract_to_notYetFinal {α : Type} {v : α} :
    ¬ OutcomeRefines (ReadOutcome.ok v) (ReadOutcome.fail .notYetFinal) := by
  intro h
  cases h

/-- Witness-stability consequence of `OutcomeRefines`: if `.ok v1` refines to `.ok v2`,
    then `v1 = v2`. -/
theorem outcomeRefines_ok_eq {α : Type} {v1 v2 : α}
    (h : OutcomeRefines (ReadOutcome.ok v1) (ReadOutcome.ok v2)) :
    v1 = v2 := by
  cases h
  rfl

/-- Quasi-deterministic agreement (Kuper & Newton): two outcomes are quasi-equal iff
    whenever both produce committed witnesses `.ok v1` and `.ok v2`, those witnesses
    are identical (`v1 = v2`). -/
def QuasiEq {α : Type} (o1 o2 : ReadOutcome α) : Prop :=
  ∀ v1 v2 : α, o1 = .ok v1 → o2 = .ok v2 → v1 = v2

theorem quasiEq_refl {α : Type} (o : ReadOutcome α) : QuasiEq o o := by
  intro v1 v2 h1 h2
  rw [h1] at h2
  injection h2

theorem quasiEq_symm {α : Type} {o1 o2 : ReadOutcome α} (h : QuasiEq o1 o2) :
    QuasiEq o2 o1 := by
  intro v1 v2 h1 h2
  exact (h v2 v1 h2 h1).symm

theorem quasiEq_notYetFinal_left {α : Type} (o : ReadOutcome α) :
    QuasiEq (.fail .notYetFinal) o := by
  intro _ _ h1 _
  cases h1

theorem quasiEq_notYetFinal_right {α : Type} (o : ReadOutcome α) :
    QuasiEq o (.fail .notYetFinal) := by
  intro _ _ _ h2
  cases h2

theorem quasiEq_of_common_upper_bound {α : Type} {o1 o2 oub : ReadOutcome α}
    (h1 : OutcomeRefines o1 oub) (h2 : OutcomeRefines o2 oub)
    (hNotConflict : oub ≠ .fail .latticeConflict) :
    QuasiEq o1 o2 := by
  intro v1 v2 heq1 heq2
  rw [heq1] at h1
  rw [heq2] at h2
  cases h1 with
  | refl =>
    cases h2 with
    | refl => rfl
  | toConflict =>
    exact False.elim (hNotConflict rfl)

/-! ## Section 3: Growing-Lattice Store, Permutations & Schedule Confluence -/

/-- List permutation relation in pure core Lean 4 (zero imports). -/
inductive Perm {α : Type} : List α → List α → Prop where
  | nil : Perm [] []
  | skip (x : α) {l1 l2 : List α} : Perm l1 l2 → Perm (x :: l1) (x :: l2)
  | swap (x y : α) (l : List α) : Perm (x :: y :: l) (y :: x :: l)
  | trans {l1 l2 l3 : List α} : Perm l1 l2 → Perm l2 l3 → Perm l1 l3

theorem perm_refl {α : Type} : ∀ l : List α, Perm l l
  | [] => Perm.nil
  | x :: xs => Perm.skip x (perm_refl xs)

theorem perm_symm {α : Type} {l1 l2 : List α} (h : Perm l1 l2) : Perm l2 l1 := by
  induction h with
  | nil => exact Perm.nil
  | skip x _ ih => exact Perm.skip x ih
  | swap x y l => exact Perm.swap y x l
  | trans _ _ ih1 ih2 => exact Perm.trans ih2 ih1

theorem perm_mem {α : Type} {l1 l2 : List α} (h : Perm l1 l2) {a : α} :
    a ∈ l1 ↔ a ∈ l2 := by
  induction h with
  | nil => exact Iff.rfl
  | skip x _ ih =>
    constructor
    · intro hm
      cases hm with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih.1 ht)
    · intro hm
      cases hm with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih.2 ht)
  | swap x y l =>
    constructor
    · intro hm
      cases hm with
      | head => exact List.Mem.tail _ (List.Mem.head _)
      | tail _ ht =>
        cases ht with
        | head => exact List.Mem.head _
        | tail _ ht2 => exact List.Mem.tail _ (List.Mem.tail _ ht2)
    · intro hm
      cases hm with
      | head => exact List.Mem.tail _ (List.Mem.head _)
      | tail _ ht =>
        cases ht with
        | head => exact List.Mem.head _
        | tail _ ht2 => exact List.Mem.tail _ (List.Mem.tail _ ht2)
  | trans _ _ ih1 ih2 => exact Iff.trans ih1 ih2

section GrowingStore

variable {L : Type} [BoundedJoinLattice L]

/-- Multi-LVar store mapping each LVar location `Nat` to its current lattice value. -/
abbrev Store (L : Type) := Nat → L

/-- Empty initial store mapping every location to `bot`. -/
def emptyStore : Store L := fun _ => BoundedJoinLattice.bot

/-- Pointwise lattice ordering on stores. -/
def StoreLeq (σ1 σ2 : Store L) : Prop :=
  ∀ k : Nat, BoundedJoinLattice.leq (σ1 k) (σ2 k) = true

theorem storeLeq_refl (σ : Store L) : StoreLeq σ σ :=
  fun k => leq_refl (σ k)

theorem storeLeq_trans {σ1 σ2 σ3 : Store L}
    (h12 : StoreLeq σ1 σ2) (h23 : StoreLeq σ2 σ3) : StoreLeq σ1 σ3 :=
  fun k => leq_trans (h12 k) (h23 k)

theorem storeLeq_empty (σ : Store L) : StoreLeq (emptyStore (L := L)) σ :=
  fun k => leq_bot (σ k)

/-- Monotone `put` write operation targeting location `loc` with delta `delta`. -/
structure PutOp (L : Type) where
  loc : Nat
  delta : L
  deriving DecidableEq, Repr

/-- Apply a single monotone `put` operation to a store. -/
def stepPut (σ : Store L) (op : PutOp L) : Store L :=
  fun k => if k = op.loc then BoundedJoinLattice.join (σ k) op.delta else σ k

/-- Execute a finite trace of `put` operations left-to-right. -/
def runPuts (σ : Store L) : List (PutOp L) → Store L
  | [] => σ
  | op :: ops => runPuts (stepPut σ op) ops

theorem runPuts_append (σ : Store L) (ops1 ops2 : List (PutOp L)) :
    runPuts σ (ops1 ++ ops2) = runPuts (runPuts σ ops1) ops2 := by
  induction ops1 generalizing σ with
  | nil => rfl
  | cons op rest ih =>
    simp [runPuts, ih]

theorem stepPut_monotone (σ : Store L) (op : PutOp L) :
    StoreLeq σ (stepPut σ op) := by
  intro k
  simp only [stepPut]
  by_cases hk : k = op.loc
  · simp [hk, leq_join_left]
  · simp [hk, leq_refl]

theorem runPuts_monotone (σ : Store L) (ops : List (PutOp L)) :
    StoreLeq σ (runPuts σ ops) := by
  induction ops generalizing σ with
  | nil => exact storeLeq_refl σ
  | cons op rest ih =>
    exact storeLeq_trans (stepPut_monotone σ op) (ih (stepPut σ op))

theorem stepPut_mono_store {σ1 σ2 : Store L} (h : StoreLeq σ1 σ2) (op : PutOp L) :
    StoreLeq (stepPut σ1 op) (stepPut σ2 op) := by
  intro k
  simp only [stepPut]
  by_cases hk : k = op.loc
  · simp only [hk, ↓reduceIte]
    exact join_mono (h op.loc) (leq_refl op.delta)
  · simp only [hk, ↓reduceIte]
    exact h k

theorem runPuts_mono_store {σ1 σ2 : Store L} (h : StoreLeq σ1 σ2) (ops : List (PutOp L)) :
    StoreLeq (runPuts σ1 ops) (runPuts σ2 ops) := by
  induction ops generalizing σ1 σ2 with
  | nil => exact h
  | cons op rest ih =>
    exact ih (stepPut_mono_store h op)

/-- Lattice non-retraction: any threshold satisfied at `σ k` remains satisfied after
    any sequence of `put` operations. -/
theorem store_no_retraction {σ : Store L} {k : Nat} {t : L}
    (hle : BoundedJoinLattice.leq t (σ k) = true) (ops : List (PutOp L)) :
    BoundedJoinLattice.leq t (runPuts σ ops k) = true :=
  leq_trans hle (runPuts_monotone σ ops k)

/-- Commutativity of any two `put` operations (both same-location and cross-location). -/
theorem stepPut_comm (σ : Store L) (op1 op2 : PutOp L) :
    stepPut (stepPut σ op1) op2 = stepPut (stepPut σ op2) op1 := by
  funext k
  unfold stepPut
  split <;> split
  · rw [BoundedJoinLattice.join_assoc, BoundedJoinLattice.join_comm op1.delta op2.delta,
        ← BoundedJoinLattice.join_assoc]
  · rfl
  · rfl
  · rfl

/-- Schedule confluence (permutation invariance): any two permutations of the same
    pool of `put` operations yield the exact same store. -/
theorem runPuts_perm_invariant {ops1 ops2 : List (PutOp L)} (h : Perm ops1 ops2) :
    ∀ σ : Store L, runPuts σ ops1 = runPuts σ ops2 := by
  induction h with
  | nil => intro σ; rfl
  | skip op _ ih =>
    intro σ
    simp only [runPuts]
    exact ih (stepPut σ op)
  | swap op1 op2 rest =>
    intro σ
    simp only [runPuts]
    rw [stepPut_comm σ op1 op2]
  | trans _ _ ih1 ih2 =>
    intro σ
    rw [ih1 σ, ih2 σ]

/-- Church-Rosser diamond property for arbitrary concurrent `put` traces. -/
theorem store_diamond (σ : Store L) (ops1 ops2 : List (PutOp L)) :
    ∃ σ_join : Store L,
      σ_join = runPuts (runPuts σ ops1) ops2 ∧
      σ_join = runPuts (runPuts σ ops2) ops1 ∧
      StoreLeq (runPuts σ ops1) σ_join ∧
      StoreLeq (runPuts σ ops2) σ_join := by
  refine ⟨runPuts (runPuts σ ops1) ops2, rfl, ?_, runPuts_monotone _ ops2, ?_⟩
  · rw [← runPuts_append, ← runPuts_append]
    have hcomm : ∀ a b : List (PutOp L), ∀ s : Store L,
        runPuts s (a ++ b) = runPuts s (b ++ a) := by
      intro a
      induction a with
      | nil =>
        intro b s
        simp [List.append_nil]
      | cons x xs ih =>
        intro b s
        have hstep : ∀ ys : List (PutOp L), ∀ s0 : Store L,
            runPuts (stepPut s0 x) ys = stepPut (runPuts s0 ys) x := by
          intro ys
          induction ys with
          | nil => intro s0; rfl
          | cons y ys' ihy =>
            intro s0
            simp only [runPuts]
            rw [stepPut_comm s0 x y]
            exact ihy (stepPut s0 y)
        calc
          runPuts s ((x :: xs) ++ b)
              = runPuts (stepPut s x) (xs ++ b) := rfl
          _ = runPuts (stepPut s x) (b ++ xs) := ih b (stepPut s x)
          _ = runPuts (runPuts (stepPut s x) b) xs := runPuts_append _ b xs
          _ = runPuts (stepPut (runPuts s b) x) xs := by rw [hstep b s]
          _ = runPuts (runPuts s b) (x :: xs) := rfl
          _ = runPuts s (b ++ (x :: xs)) := (runPuts_append s b (x :: xs)).symm
    exact hcomm ops1 ops2 σ
  · rw [← runPuts_append]
    have hle : StoreLeq (runPuts σ ops2) (runPuts (runPuts σ ops2) ops1) :=
      runPuts_monotone _ ops1
    have heq : runPuts (runPuts σ ops2) ops1 = runPuts σ (ops1 ++ ops2) := by
      rw [← runPuts_append]
      have hcomm : ∀ a b : List (PutOp L), ∀ s : Store L,
          runPuts s (a ++ b) = runPuts s (b ++ a) := by
        intro a
        induction a with
        | nil => intro b s; simp [List.append_nil]
        | cons x xs ih =>
          intro b s
          have hstep : ∀ ys : List (PutOp L), ∀ s0 : Store L,
              runPuts (stepPut s0 x) ys = stepPut (runPuts s0 ys) x := by
            intro ys
            induction ys with
            | nil => intro s0; rfl
            | cons y ys' ihy =>
              intro s0
              simp only [runPuts]
              rw [stepPut_comm s0 x y]
              exact ihy (stepPut s0 y)
          calc
            runPuts s ((x :: xs) ++ b)
                = runPuts (stepPut s x) (xs ++ b) := rfl
            _ = runPuts (stepPut s x) (b ++ xs) := ih b (stepPut s x)
            _ = runPuts (runPuts (stepPut s x) b) xs := runPuts_append _ b xs
            _ = runPuts (stepPut (runPuts s b) x) xs := by rw [hstep b s]
            _ = runPuts (runPuts s b) (x :: xs) := rfl
            _ = runPuts s (b ++ (x :: xs)) := (runPuts_append s b (x :: xs)).symm
      exact hcomm ops2 ops1 σ
    rw [← heq]
    exact hle

/-- Single-LVar state with an irreversible freeze barrier for exact-final reads. -/
structure LVarState (L : Type) where
  val : L
  frozen : Bool
  deriving DecidableEq, Repr

/-- Put on a single LVar: returns `#alreadyFrozen` if frozen, otherwise monotonically joins. -/
def lvarPut (st : LVarState L) (d : L) : ReadOutcome (LVarState L) :=
  if st.frozen then .fail .alreadyFrozen
  else .ok { val := BoundedJoinLattice.join st.val d, frozen := false }

/-- Freeze barrier on a single LVar. -/
def lvarFreeze (st : LVarState L) : LVarState L :=
  { val := st.val, frozen := true }

/-- Final-value read on a single LVar: strictly returns `#notYetFinal` before freeze. -/
def lvarReadFinal (st : LVarState L) : ReadOutcome L :=
  if st.frozen then .ok st.val else .fail .notYetFinal

omit [BoundedJoinLattice L] in
theorem lvarReadFinal_pre_freeze (v : L) :
    lvarReadFinal { val := v, frozen := false } = .fail .notYetFinal := rfl

omit [BoundedJoinLattice L] in
theorem lvarReadFinal_post_freeze (v : L) :
    lvarReadFinal (lvarFreeze { val := v, frozen := false }) = .ok v := rfl

theorem lvarPut_after_freeze_rejected (v d : L) :
    lvarPut (lvarFreeze { val := v, frozen := false }) d = .fail .alreadyFrozen := rfl

end GrowingStore

/-! ## Section 4: Threshold Reads Returning `#notYetFinal`, Non-Retraction & Quasi-Determinism -/

section ThresholdReads

variable {L : Type} [BoundedJoinLattice L]

/-- Linear scan of a threshold list `T` against lattice state `s`. -/
def scanThresholds (s : L) : List L → Option L
  | [] => none
  | t :: ts =>
    if BoundedJoinLattice.leq t s then some t
    else scanThresholds s ts

/-- LVars threshold read returning:
    - `.fail .latticeConflict` if `s = top`
    - `.ok t` if some threshold `t ∈ T` satisfies `t ≤ s`
    - `.fail .notYetFinal` if no threshold in `T` is yet satisfied. -/
def thresholdRead (T : List L) (s : L) : ReadOutcome L :=
  if BoundedJoinLattice.leq BoundedJoinLattice.top s then
    .fail .latticeConflict
  else
    match scanThresholds s T with
    | some t => .ok t
    | none => .fail .notYetFinal

/-- Single-threshold read helper. -/
def thresholdReadOne (t : L) (s : L) : ReadOutcome L :=
  thresholdRead [t] s

theorem scanThresholds_some_spec {s t : L} {T : List L}
    (h : scanThresholds s T = some t) :
    t ∈ T ∧ BoundedJoinLattice.leq t s = true := by
  induction T with
  | nil => simp [scanThresholds] at h
  | cons x xs ih =>
    simp only [scanThresholds] at h
    cases hx : BoundedJoinLattice.leq x s with
    | true =>
      rw [hx] at h
      simp at h
      subst h
      exact ⟨List.Mem.head _, hx⟩
    | false =>
      rw [hx] at h
      simp at h
      have ⟨hmem, hle⟩ := ih h
      exact ⟨List.Mem.tail _ hmem, hle⟩

theorem scanThresholds_none_iff {s : L} {T : List L} :
    scanThresholds s T = none ↔ ∀ t : L, t ∈ T → BoundedJoinLattice.leq t s = false := by
  induction T with
  | nil =>
    constructor
    · intro _ _ hmem
      cases hmem
    · intro _
      rfl
  | cons x xs ih =>
    constructor
    · intro hnone t hmem
      simp only [scanThresholds] at hnone
      cases hx : BoundedJoinLattice.leq x s with
      | true =>
        rw [hx] at hnone
        simp at hnone
      | false =>
        rw [hx] at hnone
        simp at hnone
        cases hmem with
        | head => exact hx
        | tail _ htail => exact ih.1 hnone t htail
    · intro hall
      simp only [scanThresholds]
      have hx : BoundedJoinLattice.leq x s = false := hall x (List.Mem.head _)
      rw [hx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih.2 (fun t ht => hall t (List.Mem.tail _ ht))

theorem scanThresholds_exists_some {s t : L} {T : List L}
    (hmem : t ∈ T) (hle : BoundedJoinLattice.leq t s = true) :
    ∃ t' : L, scanThresholds s T = some t' := by
  cases h : scanThresholds s T with
  | some t' => exact ⟨t', rfl⟩
  | none =>
    have hf := (scanThresholds_none_iff.1 h) t hmem
    rw [hle] at hf
    contradiction

/-- Exact characterization of when `thresholdRead` returns `#latticeConflict`. -/
theorem thresholdRead_conflict_iff (T : List L) (s : L) :
    thresholdRead T s = .fail .latticeConflict ↔ s = BoundedJoinLattice.top := by
  unfold thresholdRead
  cases htop : BoundedJoinLattice.leq BoundedJoinLattice.top s with
  | true =>
    simp only [↓reduceIte, true_iff]
    exact top_maximal htop
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases scanThresholds s T with
    | some _ =>
      constructor
      · intro h; cases h
      · intro heq
        exact False.elim ((isTop_false_iff_ne_top s).1 htop heq)
    | none =>
      constructor
      · intro h; cases h
      · intro heq
        exact False.elim ((isTop_false_iff_ne_top s).1 htop heq)

/-- Exact characterization of when `thresholdRead` returns `#notYetFinal`. -/
theorem thresholdRead_notYetFinal_iff (T : List L) (s : L) :
    thresholdRead T s = .fail .notYetFinal ↔
      s ≠ BoundedJoinLattice.top ∧ ∀ t : L, t ∈ T → BoundedJoinLattice.leq t s = false := by
  unfold thresholdRead
  cases htop : BoundedJoinLattice.leq BoundedJoinLattice.top s with
  | true =>
    simp only [↓reduceIte]
    constructor
    · intro h; cases h
    · intro ⟨hne, _⟩
      exact False.elim (hne (top_maximal htop))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : s ≠ BoundedJoinLattice.top := (isTop_false_iff_ne_top s).1 htop
    cases hscan : scanThresholds s T with
    | some t =>
      constructor
      · intro h; cases h
      · intro ⟨_, hall⟩
        have ⟨hmem, hle⟩ := scanThresholds_some_spec hscan
        have hf := hall t hmem
        rw [hle] at hf
        contradiction
    | none =>
      constructor
      · intro _
        exact ⟨hne, scanThresholds_none_iff.1 hscan⟩
      · intro _
        rfl

/-- Soundness of a committed witness `.ok t`. -/
theorem thresholdRead_ok_spec {T : List L} {s t : L}
    (h : thresholdRead T s = .ok t) :
    s ≠ BoundedJoinLattice.top ∧ t ∈ T ∧ BoundedJoinLattice.leq t s = true := by
  unfold thresholdRead at h
  cases htop : BoundedJoinLattice.leq BoundedJoinLattice.top s with
  | true =>
    rw [htop] at h
    simp at h
  | false =>
    rw [htop] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hscan : scanThresholds s T with
    | none =>
      rw [hscan] at h
      cases h
    | some t' =>
      rw [hscan] at h
      injection h with heq
      subst heq
      have ⟨hmem, hle⟩ := scanThresholds_some_spec hscan
      exact ⟨(isTop_false_iff_ne_top s).1 htop, hmem, hle⟩

/-- Uniqueness of threshold witness under `PairwiseIncompatible`:
    if any threshold `t ∈ T` is satisfied by conflict-free `s`, `thresholdRead T s`
    MUST return `.ok t` regardless of where `t` appears in `T`. -/
theorem thresholdRead_unique_witness {T : List L} {s t : L}
    (hInc : PairwiseIncompatible T)
    (hs : s ≠ BoundedJoinLattice.top)
    (hmem : t ∈ T)
    (hle : BoundedJoinLattice.leq t s = true) :
    thresholdRead T s = .ok t := by
  unfold thresholdRead
  have htop : BoundedJoinLattice.leq BoundedJoinLattice.top s = false :=
    (isTop_false_iff_ne_top s).2 hs
  rw [htop]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have ⟨t', hscan⟩ := scanThresholds_exists_some hmem hle
  rw [hscan]
  have ⟨hmem', hle'⟩ := scanThresholds_some_spec hscan
  have heq : t' = t := incompatible_unique_match hInc hs hmem' hmem hle' hle
  rw [heq]

/-- **Non-Retraction Theorem**: on a growing conflict-free lattice (`s1 ≤ s2`, `s2 ≠ top`),
    once `thresholdRead T s1` observes `.ok t`, it NEVER retracts to `#notYetFinal`
    and NEVER flips to another witness; `thresholdRead T s2` MUST return `.ok t`. -/
theorem thresholdRead_non_retraction {T : List L} {s1 s2 t : L}
    (hInc : PairwiseIncompatible T)
    (hle : BoundedJoinLattice.leq s1 s2 = true)
    (hs2 : s2 ≠ BoundedJoinLattice.top)
    (hread : thresholdRead T s1 = .ok t) :
    thresholdRead T s2 = .ok t := by
  have ⟨_, hmem, hts1⟩ := thresholdRead_ok_spec hread
  exact thresholdRead_unique_witness hInc hs2 hmem (leq_trans hts1 hle)

/-- **Outcome Refinement Monotonicity**: on any growing lattice (`s1 ≤ s2`),
    the threshold read outcome advances monotonically in `OutcomeRefines`. -/
theorem thresholdRead_refines_monotone {T : List L} {s1 s2 : L}
    (hInc : PairwiseIncompatible T)
    (hle : BoundedJoinLattice.leq s1 s2 = true) :
    OutcomeRefines (thresholdRead T s1) (thresholdRead T s2) := by
  cases h1 : thresholdRead T s1 with
  | fail atom =>
    cases atom with
    | notYetFinal =>
      exact OutcomeRefines.fromNotYetFinal (thresholdRead T s2)
    | latticeConflict =>
      have hs1Top : s1 = BoundedJoinLattice.top :=
        (thresholdRead_conflict_iff T s1).1 h1
      rw [hs1Top] at hle
      have hs2Top : s2 = BoundedJoinLattice.top := top_maximal hle
      have h2 : thresholdRead T s2 = .fail .latticeConflict :=
        (thresholdRead_conflict_iff T s2).2 hs2Top
      rw [h2]
      exact OutcomeRefines.refl _
    | alreadyFrozen =>
      unfold thresholdRead at h1
      cases htop : BoundedJoinLattice.leq BoundedJoinLattice.top s1 with
      | true => rw [htop] at h1; simp at h1
      | false =>
        rw [htop] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        cases hscan : scanThresholds s1 T with
        | some _ => rw [hscan] at h1; cases h1
        | none => rw [hscan] at h1; cases h1
  | ok t =>
    cases htop2 : BoundedJoinLattice.leq BoundedJoinLattice.top s2 with
    | true =>
      have hs2Top : s2 = BoundedJoinLattice.top := top_maximal htop2
      have h2 : thresholdRead T s2 = .fail .latticeConflict :=
        (thresholdRead_conflict_iff T s2).2 hs2Top
      rw [h2]
      exact OutcomeRefines.toConflict t
    | false =>
      have hs2Ne : s2 ≠ BoundedJoinLattice.top := (isTop_false_iff_ne_top s2).1 htop2
      have h2 : thresholdRead T s2 = .ok t :=
        thresholdRead_non_retraction hInc hle hs2Ne h1
      rw [h2]
      exact OutcomeRefines.refl _

/-- **Threshold-List Order Independence**: permuting a pairwise incompatible threshold
    list never changes the result of `thresholdRead`. -/
theorem thresholdRead_order_independent {T1 T2 : List L}
    (hInc1 : PairwiseIncompatible T1) (hPerm : Perm T1 T2) (s : L) :
    thresholdRead T1 s = thresholdRead T2 s := by
  have hInc2 : PairwiseIncompatible T2 := by
    intro a b ha hb hne
    exact hInc1 a b ((perm_mem hPerm).2 ha) ((perm_mem hPerm).2 hb) hne
  cases htop : BoundedJoinLattice.leq BoundedJoinLattice.top s with
  | true =>
    have hsTop : s = BoundedJoinLattice.top := top_maximal htop
    rw [(thresholdRead_conflict_iff T1 s).2 hsTop, (thresholdRead_conflict_iff T2 s).2 hsTop]
  | false =>
    have hsNe : s ≠ BoundedJoinLattice.top := (isTop_false_iff_ne_top s).1 htop
    cases h1 : thresholdRead T1 s with
    | ok t =>
      have ⟨_, hmem1, hle⟩ := thresholdRead_ok_spec h1
      have hmem2 : t ∈ T2 := (perm_mem hPerm).1 hmem1
      exact (thresholdRead_unique_witness hInc2 hsNe hmem2 hle).symm
    | fail atom =>
      cases atom with
      | notYetFinal =>
        have ⟨_, hall1⟩ := (thresholdRead_notYetFinal_iff T1 s).1 h1
        have hall2 : ∀ t : L, t ∈ T2 → BoundedJoinLattice.leq t s = false :=
          fun t ht2 => hall1 t ((perm_mem hPerm).2 ht2)
        exact ((thresholdRead_notYetFinal_iff T2 s).2 ⟨hsNe, hall2⟩).symm
      | latticeConflict =>
        have hsTop := (thresholdRead_conflict_iff T1 s).1 h1
        exact False.elim (hsNe hsTop)
      | alreadyFrozen =>
        unfold thresholdRead at h1
        rw [htop] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        cases hscan : scanThresholds s T1 with
        | some _ => rw [hscan] at h1; cases h1
        | none => rw [hscan] at h1; cases h1

/-- **Main Quasi-Determinism Theorem (Upper-Bound Form)**:
    If two lattice states `s1` and `s2` have any common conflict-free upper bound `ub`
    (`s1 ≤ ub`, `s2 ≤ ub`, `ub ≠ top`), then `thresholdRead T s1` and `thresholdRead T s2`
    are quasi-equal (`QuasiEq`). -/
theorem thresholdRead_quasi_deterministic {T : List L} {s1 s2 ub : L}
    (hInc : PairwiseIncompatible T)
    (h1 : BoundedJoinLattice.leq s1 ub = true)
    (h2 : BoundedJoinLattice.leq s2 ub = true)
    (hub : ub ≠ BoundedJoinLattice.top) :
    QuasiEq (thresholdRead T s1) (thresholdRead T s2) := by
  have href1 : OutcomeRefines (thresholdRead T s1) (thresholdRead T ub) :=
    thresholdRead_refines_monotone hInc h1
  have href2 : OutcomeRefines (thresholdRead T s2) (thresholdRead T ub) :=
    thresholdRead_refines_monotone hInc h2
  have hnc : thresholdRead T ub ≠ .fail .latticeConflict := by
    intro hc
    exact hub ((thresholdRead_conflict_iff T ub).1 hc)
  exact quasiEq_of_common_upper_bound href1 href2 hnc

/-- **Main Quasi-Determinism Theorem (Concurrent Store Schedules)**:
    Given any initial store `σ` and two concurrent write traces `ops1`, `ops2` whose
    combined store at location `k` is conflict-free (`runPuts σ (ops1 ++ ops2) k ≠ top`),
    threshold reads on `runPuts σ ops1 k` and `runPuts σ ops2 k` are quasi-equal! -/
theorem store_thresholdRead_quasi_deterministic
    {T : List L} {σ : Store L} {k : Nat} {ops1 ops2 : List (PutOp L)}
    (hInc : PairwiseIncompatible T)
    (hConflictFree : runPuts σ (ops1 ++ ops2) k ≠ BoundedJoinLattice.top) :
    QuasiEq (thresholdRead T (runPuts σ ops1 k))
            (thresholdRead T (runPuts σ ops2 k)) := by
  have ⟨σ_join, heq1, heq2, hle1, hle2⟩ := store_diamond σ ops1 ops2
  have hjoinEq : σ_join = runPuts σ (ops1 ++ ops2) := by
    rw [heq1, ← runPuts_append]
  have hne : σ_join k ≠ BoundedJoinLattice.top := by
    rw [hjoinEq]
    exact hConflictFree
  exact thresholdRead_quasi_deterministic hInc (hle1 k) (hle2 k) hne

/-- **Eventual Convergence from `#notYetFinal`**:
    If schedule `ops1` returns `#notYetFinal` at location `k`, while schedule `ops2`
    returns `.ok t`, and their combined execution is conflict-free at `k`, then
    extending `ops1` with `ops2` transitions `#notYetFinal` deterministically to `.ok t`. -/
theorem store_notYetFinal_converges
    {T : List L} {σ : Store L} {k : Nat} {ops1 ops2 : List (PutOp L)} {t : L}
    (hInc : PairwiseIncompatible T)
    (hConflictFree : runPuts σ (ops1 ++ ops2) k ≠ BoundedJoinLattice.top)
    (hread2 : thresholdRead T (runPuts σ ops2 k) = .ok t) :
    thresholdRead T (runPuts (runPuts σ ops1) ops2 k) = .ok t := by
  have ⟨σ_join, heq1, heq2, _, hle2⟩ := store_diamond σ ops1 ops2
  have hjoinEq : σ_join = runPuts σ (ops1 ++ ops2) := by
    rw [heq1, ← runPuts_append]
  have hne : σ_join k ≠ BoundedJoinLattice.top := by
    rw [hjoinEq]
    exact hConflictFree
  rw [← heq1]
  exact thresholdRead_non_retraction hInc (hle2 k) hne hread2

/-! ### Composed Two-LVar Threshold Read with `#notYetFinal` Failure Propagation -/

/-- Composed read of two LVars `(k1, k2)` with Zed failure-atom short-circuiting:
    returns `#latticeConflict` if either is conflicted, `#notYetFinal` if either is
    below threshold, and `.ok (t1, t2)` once both thresholds are reached. -/
def readPair (T1 T2 : List L) (σ : Store L) (k1 k2 : Nat) : ReadOutcome (L × L) :=
  match thresholdRead T1 (σ k1), thresholdRead T2 (σ k2) with
  | .fail .latticeConflict, _ => .fail .latticeConflict
  | _, .fail .latticeConflict => .fail .latticeConflict
  | .fail .notYetFinal, _ => .fail .notYetFinal
  | _, .fail .notYetFinal => .fail .notYetFinal
  | .fail .alreadyFrozen, _ => .fail .alreadyFrozen
  | _, .fail .alreadyFrozen => .fail .alreadyFrozen
  | .ok t1, .ok t2 => .ok (t1, t2)

theorem readPair_ok_iff {T1 T2 : List L} {σ : Store L} {k1 k2 : Nat} {t1 t2 : L} :
    readPair T1 T2 σ k1 k2 = .ok (t1, t2) ↔
      thresholdRead T1 (σ k1) = .ok t1 ∧ thresholdRead T2 (σ k2) = .ok t2 := by
  unfold readPair
  cases h1 : thresholdRead T1 (σ k1) with
  | ok a =>
    cases h2 : thresholdRead T2 (σ k2) with
    | ok b =>
      simp only [ReadOutcome.ok.injEq, Prod.mk.injEq]
    | fail f2 =>
      cases f2 <;> simp
  | fail f1 =>
    cases f1 <;> cases h2 : thresholdRead T2 (σ k2) with
    | ok _ => simp
    | fail f2 => cases f2 <;> simp

theorem readPair_non_retraction
    {T1 T2 : List L} {σ1 σ2 : Store L} {k1 k2 : Nat} {t1 t2 : L}
    (hInc1 : PairwiseIncompatible T1) (hInc2 : PairwiseIncompatible T2)
    (hle : StoreLeq σ1 σ2)
    (hnc1 : σ2 k1 ≠ BoundedJoinLattice.top) (hnc2 : σ2 k2 ≠ BoundedJoinLattice.top)
    (hok : readPair T1 T2 σ1 k1 k2 = .ok (t1, t2)) :
    readPair T1 T2 σ2 k1 k2 = .ok (t1, t2) := by
  have ⟨h1, h2⟩ := readPair_ok_iff.1 hok
  apply readPair_ok_iff.2
  exact ⟨thresholdRead_non_retraction hInc1 (hle k1) hnc1 h1,
         thresholdRead_non_retraction hInc2 (hle k2) hnc2 h2⟩

theorem readPair_quasi_deterministic
    {T1 T2 : List L} {σ : Store L} {k1 k2 : Nat} {ops1 ops2 : List (PutOp L)}
    (hInc1 : PairwiseIncompatible T1) (hInc2 : PairwiseIncompatible T2)
    (hnc1 : runPuts σ (ops1 ++ ops2) k1 ≠ BoundedJoinLattice.top)
    (hnc2 : runPuts σ (ops1 ++ ops2) k2 ≠ BoundedJoinLattice.top) :
    QuasiEq (readPair T1 T2 (runPuts σ ops1) k1 k2)
            (readPair T1 T2 (runPuts σ ops2) k1 k2) := by
  intro p1 p2 hp1 hp2
  cases p1 with
  | mk a1 b1 =>
    cases p2 with
    | mk a2 b2 =>
      have ⟨ha1, hb1⟩ := readPair_ok_iff.1 hp1
      have ⟨ha2, hb2⟩ := readPair_ok_iff.1 hp2
      have hq1 := store_thresholdRead_quasi_deterministic hInc1 hnc1 a1 a2 ha1 ha2
      have hq2 := store_thresholdRead_quasi_deterministic hInc2 hnc2 b1 b2 hb1 hb2
      rw [hq1, hq2]

end ThresholdReads

/-! ## Section 5: Concrete Bounded Lattice Instances & Executable Witnesses -/

/-! ### Instance 1: Flat Single-Assignment Lattice (`FlatVal`) -/

/-- Flat IVar lattice: `bot` < `val n` < `top`, where distinct values join to `top`. -/
inductive FlatVal where
  | bot
  | val (n : Nat)
  | top
  deriving DecidableEq, Repr

def flatJoin : FlatVal → FlatVal → FlatVal
  | .bot, x => x
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .val a, .val b => if a = b then .val a else .top

def flatLeq : FlatVal → FlatVal → Bool
  | .bot, _ => true
  | _, .top => true
  | .val a, .val b => decide (a = b)
  | .val _, .bot => false
  | .top, .bot => false
  | .top, .val _ => false

theorem flatJoin_bot_right (a : FlatVal) : flatJoin a .bot = a := by
  cases a <;> rfl

theorem flatJoin_top_right (a : FlatVal) : flatJoin a .top = .top := by
  cases a <;> rfl

theorem flatJoin_assoc (a b c : FlatVal) :
    flatJoin (flatJoin a b) c = flatJoin a (flatJoin b c) := by
  cases a with
  | bot => rfl
  | top =>
    have h1 : flatJoin .top b = .top := by cases b <;> rfl
    have h2 : flatJoin .top c = .top := by cases c <;> rfl
    have h3 : flatJoin .top (flatJoin b c) = .top := by cases flatJoin b c <;> rfl
    rw [h1, h2, h3]
  | val x =>
    cases b with
    | bot => rfl
    | top =>
      have h1 : flatJoin (.val x) .top = .top := rfl
      have h2 : flatJoin .top c = .top := by cases c <;> rfl
      rw [h1, h2, h1]
    | val y =>
      cases c with
      | bot =>
        rw [flatJoin_bot_right, flatJoin_bot_right]
      | top =>
        rw [flatJoin_top_right, flatJoin_top_right, flatJoin_top_right]
      | val z =>
        simp only [flatJoin]
        by_cases hxy : x = y
        · subst hxy
          by_cases hyz : x = z
          · subst hyz; simp
          · simp [hyz]
        · by_cases hyz : y = z
          · subst hyz; simp [hxy]
          · simp [hxy, hyz]

theorem flatJoin_comm (a b : FlatVal) : flatJoin a b = flatJoin b a := by
  cases a <;> cases b <;> simp only [flatJoin]
  rename_i x y
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := fun h => hxy h.symm
    simp [hxy, hyx]

theorem flatJoin_idem (a : FlatVal) : flatJoin a a = a := by
  cases a <;> simp [flatJoin]

theorem flatJoin_bot_left (a : FlatVal) : flatJoin .bot a = a := by
  cases a <;> rfl

theorem flatJoin_top_left (a : FlatVal) : flatJoin .top a = .top := by
  cases a <;> rfl

theorem flatLeq_iff_join_eq (a b : FlatVal) :
    flatLeq a b = true ↔ flatJoin a b = b := by
  cases a <;> cases b <;> simp [flatLeq, flatJoin]
  rename_i x y
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

instance : BoundedJoinLattice FlatVal where
  bot := .bot
  top := .top
  join := flatJoin
  leq := flatLeq
  join_assoc := flatJoin_assoc
  join_comm := flatJoin_comm
  join_idem := flatJoin_idem
  join_bot_left := flatJoin_bot_left
  join_top_left := flatJoin_top_left
  leq_iff_join_eq := flatLeq_iff_join_eq
  bot_ne_top := by intro h; cases h

/-- Any list of `FlatVal.val n` entries is automatically pairwise incompatible. -/
theorem flatVal_list_pairwiseIncompatible (ns : List Nat) :
    PairwiseIncompatible (ns.map FlatVal.val) := by
  have hmem : ∀ (l : List Nat) (x : FlatVal), x ∈ l.map FlatVal.val → ∃ n : Nat, x = .val n := by
    intro l
    induction l with
    | nil => intro _ hx; cases hx
    | cons m ms ih =>
      intro x hx
      cases hx with
      | head => exact ⟨m, rfl⟩
      | tail _ ht => exact ih x ht
  intro t1 t2 ht1 ht2 hne
  have ⟨n1, h1⟩ := hmem ns t1 ht1
  have ⟨n2, h2⟩ := hmem ns t2 ht2
  subst h1
  subst h2
  have hneN : n1 ≠ n2 := fun heq => hne (congrArg FlatVal.val heq)
  show flatJoin (.val n1) (.val n2) = .top
  simp [flatJoin, hneN]

/-! ### Instance 2: 3-Node Quorum Bitmask Lattice with Conflict Top (`QuorumLat`) -/

/-- 3-bit monotone signer/quorum lattice with an explicit conflict `top` element. -/
inductive QuorumLat where
  | mask (b0 b1 b2 : Bool)
  | top
  deriving DecidableEq, Repr

def quorumJoin : QuorumLat → QuorumLat → QuorumLat
  | .top, _ => .top
  | _, .top => .top
  | .mask a0 a1 a2, .mask b0 b1 b2 => .mask (a0 || b0) (a1 || b1) (a2 || b2)

def quorumLeq : QuorumLat → QuorumLat → Bool
  | _, .top => true
  | .top, .mask _ _ _ => false
  | .mask a0 a1 a2, .mask b0 b1 b2 =>
    ((!a0) || b0) && ((!a1) || b1) && ((!a2) || b2)

theorem quorumJoin_assoc (a b c : QuorumLat) :
    quorumJoin (quorumJoin a b) c = quorumJoin a (quorumJoin b c) := by
  cases a <;> cases b <;> cases c <;> simp [quorumJoin, Bool.or_assoc]

theorem quorumJoin_comm (a b : QuorumLat) : quorumJoin a b = quorumJoin b a := by
  cases a <;> cases b <;> simp [quorumJoin, Bool.or_comm]

theorem quorumJoin_idem (a : QuorumLat) : quorumJoin a a = a := by
  cases a <;> simp [quorumJoin]

theorem quorumJoin_bot_left (a : QuorumLat) :
    quorumJoin (.mask false false false) a = a := by
  cases a <;> simp [quorumJoin]

theorem quorumJoin_top_left (a : QuorumLat) : quorumJoin .top a = .top := by
  cases a <;> rfl

theorem quorumLeq_iff_join_eq (a b : QuorumLat) :
    quorumLeq a b = true ↔ quorumJoin a b = b := by
  cases a with
  | top =>
    cases b <;> simp [quorumLeq, quorumJoin]
  | mask a0 a1 a2 =>
    cases b with
    | top => simp [quorumLeq, quorumJoin]
    | mask b0 b1 b2 =>
      cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

instance : BoundedJoinLattice QuorumLat where
  bot := .mask false false false
  top := .top
  join := quorumJoin
  leq := quorumLeq
  join_assoc := quorumJoin_assoc
  join_comm := quorumJoin_comm
  join_idem := quorumJoin_idem
  join_bot_left := quorumJoin_bot_left
  join_top_left := quorumJoin_top_left
  leq_iff_join_eq := quorumLeq_iff_join_eq
  bot_ne_top := by intro h; cases h

/-! ### Executable Witnesses (`rfl` / `decide`) -/

/-- Witness 1: Below threshold on `FlatVal.bot`, `thresholdRead` returns `#notYetFinal`. -/
theorem witness_flat_bot_notYetFinal :
    thresholdRead ([FlatVal.val 10, FlatVal.val 20, FlatVal.val 30]) FlatVal.bot =
      .fail .notYetFinal := rfl

/-- Witness 2: Putting `val 20` transitions `#notYetFinal` to `.ok (.val 20)`. -/
theorem witness_flat_put_reaches_threshold :
    let T := [FlatVal.val 10, FlatVal.val 20, FlatVal.val 30]
    let σ1 := runPuts (emptyStore (L := FlatVal)) [{ loc := 0, delta := .val 20 }]
    thresholdRead T (σ1 0) = .ok (.val 20) := rfl

/-- Witness 3: Idempotent second `put (.val 20)` preserves `.ok (.val 20)` without retraction. -/
theorem witness_flat_idempotent_no_retract :
    let T := [FlatVal.val 10, FlatVal.val 20, FlatVal.val 30]
    let σ2 := runPuts (emptyStore (L := FlatVal))
      [{ loc := 0, delta := .val 20 }, { loc := 0, delta := .val 20 }]
    thresholdRead T (σ2 0) = .ok (.val 20) := rfl

/-- Witness 4: Conflicting `put (.val 30)` drives `FlatVal` to `top` and emits `#latticeConflict`. -/
theorem witness_flat_conflict_atom :
    let T := [FlatVal.val 10, FlatVal.val 20, FlatVal.val 30]
    let σc := runPuts (emptyStore (L := FlatVal))
      [{ loc := 0, delta := .val 20 }, { loc := 0, delta := .val 30 }]
    thresholdRead T (σc 0) = .fail .latticeConflict := rfl

/-- Witness 5: Two schedules on `QuorumLat` where schedule 1 is a prefix (`#notYetFinal`)
    and schedule 2 reaches the 2-of-3 quorum threshold (`.ok mask(true,true,false)`),
    and extending schedule 1 converges to the exact same witness. -/
theorem witness_quorum_prefix_to_convergence :
    let q01 := QuorumLat.mask true true false
    let opsPrefix : List (PutOp QuorumLat) :=
      [{ loc := 0, delta := .mask true false false }]
    let opsRest : List (PutOp QuorumLat) :=
      [{ loc := 0, delta := .mask false true false }]
    let σPrefix := runPuts (emptyStore (L := QuorumLat)) opsPrefix
    let σFull1 := runPuts (emptyStore (L := QuorumLat)) (opsPrefix ++ opsRest)
    let σFull2 := runPuts (emptyStore (L := QuorumLat)) (opsRest ++ opsPrefix)
    thresholdReadOne q01 (σPrefix 0) = .fail .notYetFinal ∧
    thresholdReadOne q01 (σFull1 0) = .ok q01 ∧
    thresholdReadOne q01 (σFull2 0) = .ok q01 := by
  decide

/-- Witness 6: Two-LVar composed read short-circuits to `#notYetFinal` when only one LVar
    is populated, then returns `.ok (.val 7, .val 9)` once both reach threshold. -/
theorem witness_readPair_short_circuit_and_converge :
    let T1 := [FlatVal.val 7, FlatVal.val 8]
    let T2 := [FlatVal.val 9, FlatVal.val 10]
    let σ1 := runPuts (emptyStore (L := FlatVal)) [{ loc := 0, delta := .val 7 }]
    let σ2 := runPuts σ1 [{ loc := 1, delta := .val 9 }]
    readPair T1 T2 σ1 0 1 = .fail .notYetFinal ∧
    readPair T1 T2 σ2 0 1 = .ok (.val 7, .val 9) := by
  decide

/-! ## Section 6: Negative Counterexample Theorems -/

/-- **Negative Counterexample 1 (Dropping `PairwiseIncompatible`)**:
    With a *compatible* threshold set `[maskA, maskB]` on `QuorumLat` (whose join is
    `mask true true false ≠ top`), two sub-schedules of `[put maskA, put maskB]`
    produce `.ok maskA` and `.ok maskB` with `maskA ≠ maskB`, refuting `QuasiEq`. -/
theorem counterexample_compatible_thresholds_break_quasi_det :
    ∃ (T : List QuorumLat) (ops1 ops2 : List (PutOp QuorumLat)),
      runPuts (emptyStore (L := QuorumLat)) (ops1 ++ ops2) 0 ≠ BoundedJoinLattice.top ∧
      ¬ QuasiEq
          (thresholdRead T (runPuts (emptyStore (L := QuorumLat)) ops1 0))
          (thresholdRead T (runPuts (emptyStore (L := QuorumLat)) ops2 0)) := by
  refine ⟨[.mask true false false, .mask false true false],
          [{ loc := 0, delta := .mask true false false }],
          [{ loc := 0, delta := .mask false true false }],
          ?_, ?_⟩
  · decide
  · intro hq
    have heq : QuorumLat.mask true false false = QuorumLat.mask false true false :=
      hq (.mask true false false) (.mask false true false) rfl rfl
    cases heq

/-- **Negative Counterexample 2 (Allowing Non-Monotone Retraction / Overwrite)**:
    If writes can overwrite instead of joining monotonically, a threshold read that
    observed `.ok (.val 1)` retracts back to `#notYetFinal` after overwriting with `bot`
    and flips to `.ok (.val 2)` after overwriting with `.val 2`, breaking both
    `OutcomeRefines` and `QuasiEq`. -/
def buggyOverwrite (_old newVal : FlatVal) : FlatVal := newVal

theorem counterexample_retraction_breaks_refinement_and_quasi_det :
    let T := [FlatVal.val 1, FlatVal.val 2]
    let s1 := buggyOverwrite .bot (.val 1)
    let s2 := buggyOverwrite s1 .bot
    let s3 := buggyOverwrite s2 (.val 2)
    thresholdRead T s1 = .ok (.val 1) ∧
    thresholdRead T s2 = .fail .notYetFinal ∧
    ¬ OutcomeRefines (thresholdRead T s1) (thresholdRead T s2) ∧
    ¬ QuasiEq (thresholdRead T s1) (thresholdRead T s3) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro href
    exact outcomeRefines_no_retract_to_notYetFinal href
  · intro hq
    have heq : FlatVal.val 1 = FlatVal.val 2 := hq (.val 1) (.val 2) rfl rfl
    cases heq

/-- **Negative Counterexample 3 (Returning Default Value Instead of `#notYetFinal`)**:
    A naive threshold reader that returns `.ok fallback` instead of `.fail .notYetFinal`
    below threshold violates `QuasiEq` between a prefix schedule and a completed schedule. -/
def buggyDefaultThresholdRead (fallback : FlatVal) (T : List FlatVal) (s : FlatVal) :
    ReadOutcome FlatVal :=
  if BoundedJoinLattice.leq BoundedJoinLattice.top s then .fail .latticeConflict
  else
    match scanThresholds s T with
    | some t => .ok t
    | none => .ok fallback

theorem counterexample_default_instead_of_notYetFinal_breaks_quasi_det :
    let T := [FlatVal.val 42]
    let σ0 := emptyStore (L := FlatVal)
    let σ1 := runPuts σ0 [{ loc := 0, delta := .val 42 }]
    ¬ QuasiEq (buggyDefaultThresholdRead (.val 0) T (σ0 0))
              (buggyDefaultThresholdRead (.val 0) T (σ1 0)) := by
  dsimp only
  intro hq
  have heq : FlatVal.val 0 = FlatVal.val 42 := hq (.val 0) (.val 42) rfl rfl
  cases heq

/-- **Negative Counterexample 4 (Omitting the `top` Conflict Guard)**:
    If `thresholdRead` omits checking `s = top`, then at `s = top`, permuted threshold
    lists `[.val 1, .val 2]` and `[.val 2, .val 1]` return different `.ok` witnesses,
    violating both order independence and `QuasiEq`. -/
def buggyNoTopGuardRead (T : List FlatVal) (s : FlatVal) : ReadOutcome FlatVal :=
  match scanThresholds s T with
  | some t => .ok t
  | none => .fail .notYetFinal

theorem counterexample_no_top_guard_breaks_order_independence :
    let T1 := [FlatVal.val 1, FlatVal.val 2]
    let T2 := [FlatVal.val 2, FlatVal.val 1]
    Perm T1 T2 ∧
    buggyNoTopGuardRead T1 .top ≠ buggyNoTopGuardRead T2 .top ∧
    ¬ QuasiEq (buggyNoTopGuardRead T1 .top) (buggyNoTopGuardRead T2 .top) := by
  refine ⟨Perm.swap (FlatVal.val 1) (FlatVal.val 2) [], ?_, ?_⟩
  · decide
  · intro hq
    have heq : FlatVal.val 1 = FlatVal.val 2 := hq (.val 1) (.val 2) rfl rfl
    cases heq

/-- **Negative Counterexample 5 (Non-Commutative Last-Writer-Wins Update)**:
    Replacing lattice `join` with non-commutative last-writer-wins breaks schedule
    confluence on permuted write lists and produces non-quasi-equal threshold reads. -/
def lwwRun (s : FlatVal) : List FlatVal → FlatVal
  | [] => s
  | d :: ds => lwwRun d ds

theorem counterexample_non_commutative_lww_breaks_confluence :
    let T := [FlatVal.val 1, FlatVal.val 2]
    let ops1 := [FlatVal.val 1, FlatVal.val 2]
    let ops2 := [FlatVal.val 2, FlatVal.val 1]
    Perm ops1 ops2 ∧
    lwwRun .bot ops1 ≠ lwwRun .bot ops2 ∧
    ¬ QuasiEq (thresholdRead T (lwwRun .bot ops1))
              (thresholdRead T (lwwRun .bot ops2)) := by
  refine ⟨Perm.swap (FlatVal.val 1) (FlatVal.val 2) [], ?_, ?_⟩
  · decide
  · intro hq
    have heq : FlatVal.val 2 = FlatVal.val 1 := hq (.val 2) (.val 1) rfl rfl
    cases heq

end ZedVerify.W91.LVarThresholdReadNotYetFinalSound
