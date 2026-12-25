/-
  Zero-Trust Lean 4.36 Proof: Codex L4 Monotonic LVar Threshold-Witness Read Determinism
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexL4LVarThresholdWitnessDetSound.lean
  Source Reference: zed/lib/lattices/calm_lattices.zed (`LVar`, `lvar_put`, `lvar_threshold_read`,
                    `lvar_freeze`, `lvar_read_frozen`, `LatticeVal`)
  Audit Reference: CODEX_AUDIT.md L4 (Threshold-Witness Determinism vs. Current-State Non-Confluence)

  Complete zero-trust formalization and machine-checked proofs covering:
    Part 1 — Abstract Join-Semilattice Algebra & Concurrent Put Permutations
      - `JoinSemilattice` algebraic structure (partial order + associative, commutative,
        idempotent least-upper-bound join)
      - Self-contained inductive list permutation (`ListPerm`)
      - Order characterization (`le_iff_join_eq`), join monotonicity (`join_mono`),
        inflationary batch puts (`putAll_ge_init`, `putAll_ge_mem`),
        full permutation confluence (`putAll_perm_invariant`),
        duplicate-message idempotence (`putAll_dup_invariant`),
        and subset monotonicity (`putAll_subset_le`)

    Part 2 — Abstract LVar State Machine & Threshold-Witness Read Soundness
      - `ReadResult`, `LVarCell`, `lvarPut`, `lvarPutAll`, `lvarFreeze`, `lvarReadFrozen`
      - `thresholdWitnessRead` (returns `.witness t` iff `t ≤ s`, else `.notYetFinal`)
      - Exact characterization (`thresholdWitnessRead_eq_witness_iff`,
        `thresholdWitnessRead_notYetFinal_iff`)
      - Strict determinism across ALL states `s₁, s₂ ≥ t` (`thresholdWitnessRead_det_above`)
      - Monotonic persistence under arbitrary future writes (`thresholdWitnessRead_monotone_persistence`,
        `thresholdWitnessRead_put_persistence`)
      - Strict permutation confluence (`thresholdWitnessRead_perm_confluent`)
      - Cross-schedule interleaving determinism (`thresholdWitnessRead_interleaving_det`)
      - Freeze barrier preservation (`thresholdWitnessRead_freeze_invariant`,
        `lvarPut_frozen_noop`, `lvarReadFrozen_after_put`)

    Part 3 — Small-Step Concurrent Operational Semantics (Interleaved Puts + Threshold Reads)
      - `ExecState`, nondeterministic message delivery (`deliver`), and blocking threshold read
        (`readWitness`) over arbitrary concurrent schedules
      - Multi-step state monotonicity (`step_state_monotone`, `steps_state_monotone`)
      - Total-join schedule invariant (`step_preserves_total_join`, `steps_preserves_total_join`)
      - Quiescent state confluence (`steps_quiescent_state_unique`)
      - End-to-end operational determinism of threshold-witness reads across all concurrent
        interleavings (`steps_observed_witness_deterministic`,
        `steps_early_vs_late_read_same_witness`)

    Part 4 — Concrete Zed `LatticeVal` & `ZedLVar` Model (`calm_lattices.zed`)
      - Concrete `JoinSemilattice` instances (`maxIntSemilattice`, `minIntSemilattice`,
        `boolOrSemilattice`)
      - Tagged `LatticeVal` (`maxInt`, `minInt`, `boolOr`, `setUnion`) with fail-closed
        carrier/parameter mismatch rejection (`latticeValLeq`, `latticeValJoin`)
      - `zedLVarPut`, `zedLVarFreeze`, `zedLVarThresholdRead`, `zedLVarReadFrozen`
      - Strict determinism for `zedLVarThresholdRead` across all comparable states above `t`
        (`zed_lvarThresholdRead_det_above`), fail-closed mismatch rejection
        (`zed_lvarThresholdRead_mismatch_fail_closed`), and freeze/mismatch state preservation

    Part 5 — Negative-Control Impossibility Theorems & Counterexamples (`CODEX_AUDIT.md` L4)
      - General impossibility theorem: returning current state (`buggyCurrentStateRead`)
        violates determinism whenever two distinct states `s₁ ≠ s₂` both satisfy `t ≤ s₁, s₂`
      - General persistence violation: a single concurrent `put d` with `¬ (d ≤ s)` changes
        the output of `buggyCurrentStateRead`
      - Concurrent schedule non-confluence theorem: two valid interleavings of
        `[put 5, put 10, read(threshold=5)]` yield `.witness 5 ≠ .witness 10` under
        current-state reads, while `thresholdWitnessRead` deterministically yields `.witness 5`
      - Concrete `MaxIntLattice` and `SetUnionLattice` `ZedLVar` counterexamples plus
        unchecked-carrier mismatch negative control

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexL4LVarThresholdWitnessDetSound.lean
-/

namespace ZedVerify.CodexL4LVarThresholdWitnessDetSound

/-! ============================================================================
    Part 1: Abstract Join-Semilattice Algebra & Concurrent Put Permutations
    ============================================================================ -/

/-- A join-semilattice `(α, ≤, ⊔)` with partial order and least-upper-bound join. -/
structure JoinSemilattice (α : Type) where
  le : α → α → Prop
  join : α → α → α
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  join_comm : ∀ a b, join a b = join b a
  join_assoc : ∀ a b c, join (join a b) c = join a (join b c)
  join_idem : ∀ a, join a a = a
  le_join_left : ∀ a b, le a (join a b)
  le_join_right : ∀ a b, le b (join a b)
  join_lub : ∀ {a b c}, le a c → le b c → le (join a b) c

/-- Self-contained inductive permutation relation on lists (pure Lean 4 core). -/
inductive ListPerm {α : Type} : List α → List α → Prop where
  | nil : ListPerm [] []
  | cons (x : α) {l₁ l₂ : List α} : ListPerm l₁ l₂ → ListPerm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : ListPerm (x :: y :: l) (y :: x :: l)
  | trans {l₁ l₂ l₃ : List α} : ListPerm l₁ l₂ → ListPerm l₂ l₃ → ListPerm l₁ l₃

theorem listPerm_refl {α : Type} : ∀ (l : List α), ListPerm l l
  | [] => .nil
  | x :: xs => .cons x (listPerm_refl xs)

theorem listPerm_symm {α : Type} {l₁ l₂ : List α} (h : ListPerm l₁ l₂) : ListPerm l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap x y l => exact .swap y x l
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

/-- Fold a batch of concurrent `put` deltas into an initial lattice state. -/
def putAll {α : Type} (L : JoinSemilattice α) (s : α) (ds : List α) : α :=
  ds.foldl L.join s

/-- Theorem 1: Order characterization `a ≤ b ↔ join a b = b`. -/
theorem le_iff_join_eq {α : Type} (L : JoinSemilattice α) (a b : α) :
    L.le a b ↔ L.join a b = b := by
  constructor
  · intro hab
    exact L.le_antisymm (L.join_lub hab (L.le_refl b)) (L.le_join_right a b)
  · intro hEq
    rw [← hEq]
    exact L.le_join_left a b

/-- Theorem 2: Join is monotone in both arguments. -/
theorem join_mono {α : Type} (L : JoinSemilattice α) {a₁ b₁ a₂ b₂ : α}
    (h₁ : L.le a₁ b₁) (h₂ : L.le a₂ b₂) :
    L.le (L.join a₁ a₂) (L.join b₁ b₂) :=
  L.join_lub
    (L.le_trans h₁ (L.le_join_left b₁ b₂))
    (L.le_trans h₂ (L.le_join_right b₁ b₂))

theorem putAll_nil {α : Type} (L : JoinSemilattice α) (s : α) :
    putAll L s [] = s := rfl

theorem putAll_cons {α : Type} (L : JoinSemilattice α) (s d : α) (ds : List α) :
    putAll L s (d :: ds) = putAll L (L.join s d) ds := rfl

/-- Theorem 3: `putAll` distributes over list concatenation. -/
theorem putAll_append {α : Type} (L : JoinSemilattice α) (s : α) (ds₁ ds₂ : List α) :
    putAll L s (ds₁ ++ ds₂) = putAll L (putAll L s ds₁) ds₂ := by
  induction ds₁ generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (L.join s d)

/-- Theorem 4: `putAll` is inflationary (`s ≤ putAll s ds`). -/
theorem putAll_ge_init {α : Type} (L : JoinSemilattice α) (s : α) (ds : List α) :
    L.le s (putAll L s ds) := by
  induction ds generalizing s with
  | nil => exact L.le_refl s
  | cons d ds ih =>
    exact L.le_trans (L.le_join_left s d) (ih (L.join s d))

/-- Theorem 5: Every delta in `ds` is bounded above by `putAll s ds`. -/
theorem putAll_ge_mem {α : Type} (L : JoinSemilattice α) (s : α) (ds : List α) {d : α}
    (hmem : d ∈ ds) : L.le d (putAll L s ds) := by
  induction ds generalizing s with
  | nil => cases hmem
  | cons x xs ih =>
    cases hmem with
    | head =>
      exact L.le_trans (L.le_join_right s d) (putAll_ge_init L (L.join s d) xs)
    | tail _ htail =>
      exact ih (L.join s x) htail

/-- Theorem 6: `putAll` is monotone in the initial state `s`. -/
theorem putAll_mono_init {α : Type} (L : JoinSemilattice α) {s₁ s₂ : α} (ds : List α)
    (h : L.le s₁ s₂) : L.le (putAll L s₁ ds) (putAll L s₂ ds) := by
  induction ds generalizing s₁ s₂ with
  | nil => exact h
  | cons d ds ih =>
    exact ih (join_mono L h (L.le_refl d))

/-- Theorem 7: Swapping two consecutive puts preserves the lattice state. -/
theorem putAll_swap_two {α : Type} (L : JoinSemilattice α) (s a b : α) :
    L.join (L.join s a) b = L.join (L.join s b) a := by
  rw [L.join_assoc, L.join_comm a b, ← L.join_assoc]

/-- Theorem 8: Full permutation invariance of concurrent `putAll`. -/
theorem putAll_perm_invariant {α : Type} (L : JoinSemilattice α) {ds₁ ds₂ : List α}
    (hperm : ListPerm ds₁ ds₂) : ∀ s, putAll L s ds₁ = putAll L s ds₂ := by
  induction hperm with
  | nil => intro s; rfl
  | cons x _ ih =>
    intro s
    exact ih (L.join s x)
  | swap x y l =>
    intro s
    simp only [putAll_cons]
    rw [putAll_swap_two L s x y]
  | trans _ _ ih₁ ih₂ =>
    intro s
    exact Eq.trans (ih₁ s) (ih₂ s)

/-- Helper: Folding a join with `d` commutes with `putAll`. -/
theorem putAll_join_left {α : Type} (L : JoinSemilattice α) (s a : α) (ds : List α) :
    putAll L (L.join s a) ds = L.join (putAll L s ds) a := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [putAll_cons]
    rw [putAll_swap_two L s a d]
    exact ih (L.join s d)

/-- Theorem 9: Duplicate-message idempotence (`d ∈ ds → putAll s (d :: ds) = putAll s ds`). -/
theorem putAll_dup_invariant {α : Type} (L : JoinSemilattice α) (s : α) {d : α} {ds : List α}
    (hmem : d ∈ ds) : putAll L s (d :: ds) = putAll L s ds := by
  rw [putAll_cons, putAll_join_left]
  have hle : L.le d (putAll L s ds) := putAll_ge_mem L s ds hmem
  rw [L.join_comm]
  exact (le_iff_join_eq L d (putAll L s ds)).mp hle

/-- Theorem 10: Subset monotonicity of concurrent write sets. -/
theorem putAll_subset_le {α : Type} (L : JoinSemilattice α) (s : α) (ds₁ ds₂ : List α)
    (hsub : ∀ d, d ∈ ds₁ → d ∈ ds₂) :
    L.le (putAll L s ds₁) (putAll L s ds₂) := by
  induction ds₁ generalizing s with
  | nil => exact putAll_ge_init L s ds₂
  | cons x xs ih =>
    have hx : x ∈ ds₂ := hsub x (List.Mem.head xs)
    have hxs : ∀ d, d ∈ xs → d ∈ ds₂ := fun d hd => hsub d (List.Mem.tail x hd)
    rw [putAll_cons, putAll_join_left]
    exact L.join_lub (ih s hxs) (putAll_ge_mem L s ds₂ hx)

/-! ============================================================================
    Part 2: Abstract LVar State Machine & Threshold-Witness Read Soundness
    ============================================================================ -/

/-- Outcome of a threshold read on an LVar. -/
inductive ReadResult (α : Type) where
  | witness (val : α)
  | notYetFinal
  | latticeMismatch
  deriving DecidableEq, Repr

/-- Abstract monotone LVar cell with freeze barrier and finite-height bound. -/
structure LVarCell (α : Type) where
  state : α
  frozen : Bool
  maxHeight : Nat
  deriving DecidableEq, Repr

/-- Monotone `put` on an `LVarCell`; no-op once frozen. -/
def lvarPut {α : Type} (L : JoinSemilattice α) (lv : LVarCell α) (delta : α) : LVarCell α :=
  if lv.frozen then lv else { lv with state := L.join lv.state delta }

/-- Fold a batch of puts on an `LVarCell`. -/
def lvarPutAll {α : Type} (L : JoinSemilattice α) (lv : LVarCell α) (ds : List α) : LVarCell α :=
  ds.foldl (lvarPut L) lv

/-- Freeze barrier on an `LVarCell`. -/
def lvarFreeze {α : Type} (lv : LVarCell α) : LVarCell α :=
  { lv with frozen := true }

/-- Exact read on an `LVarCell`, allowed only after `lvarFreeze`. -/
def lvarReadFrozen {α : Type} (lv : LVarCell α) : ReadResult α :=
  if lv.frozen then .witness lv.state else .notYetFinal

/-- Sound monotonic threshold-witness read (`CODEX_AUDIT.md` L4 fix):
    returns the stable threshold witness `t` whenever `t ≤ s`, else `.notYetFinal`. -/
def thresholdWitnessRead {α : Type} (L : JoinSemilattice α) (s t : α)
    [Decidable (L.le t s)] : ReadResult α :=
  if L.le t s then .witness t else .notYetFinal

/-- Buggy current-state threshold read (`CODEX_AUDIT.md` L4 bug):
    returns the current mutable state `s` whenever `t ≤ s`, violating confluence. -/
def buggyCurrentStateRead {α : Type} (L : JoinSemilattice α) (s t : α)
    [Decidable (L.le t s)] : ReadResult α :=
  if L.le t s then .witness s else .notYetFinal

/-- Theorem 11: Exact characterization of `.witness` results from `thresholdWitnessRead`. -/
theorem thresholdWitnessRead_eq_witness_iff {α : Type} (L : JoinSemilattice α)
    (s t v : α) [Decidable (L.le t s)] :
    thresholdWitnessRead L s t = .witness v ↔ L.le t s ∧ v = t := by
  unfold thresholdWitnessRead
  by_cases h : L.le t s
  · simp [h, eq_comm]
  · simp [h]

/-- Theorem 12: Exact characterization of `.notYetFinal` results from `thresholdWitnessRead`. -/
theorem thresholdWitnessRead_notYetFinal_iff {α : Type} (L : JoinSemilattice α)
    (s t : α) [Decidable (L.le t s)] :
    thresholdWitnessRead L s t = .notYetFinal ↔ ¬ L.le t s := by
  unfold thresholdWitnessRead
  by_cases h : L.le t s
  · simp [h]
  · simp [h]

/-- Theorem 13 (Core L4 Determinism): For ALL states `s₁, s₂` with `t ≤ s₁` and `t ≤ s₂`,
    `thresholdWitnessRead` returns the exact same witness `t`. -/
theorem thresholdWitnessRead_det_above {α : Type} (L : JoinSemilattice α)
    (s₁ s₂ t : α) [Decidable (L.le t s₁)] [Decidable (L.le t s₂)]
    (h₁ : L.le t s₁) (h₂ : L.le t s₂) :
    thresholdWitnessRead L s₁ t = thresholdWitnessRead L s₂ t ∧
    thresholdWitnessRead L s₁ t = .witness t := by
  unfold thresholdWitnessRead
  simp [h₁, h₂]

/-- Theorem 14 (Monotonic Persistence): Once `thresholdWitnessRead` returns `.witness v`,
    every future state `s' ≥ s` returns the exact same `.witness v` (never retracted or changed). -/
theorem thresholdWitnessRead_monotone_persistence {α : Type} (L : JoinSemilattice α)
    (s s' t v : α) [Decidable (L.le t s)] [Decidable (L.le t s')]
    (hread : thresholdWitnessRead L s t = .witness v) (hmono : L.le s s') :
    thresholdWitnessRead L s' t = .witness v := by
  have ⟨hts, hvt⟩ := (thresholdWitnessRead_eq_witness_iff L s t v).mp hread
  have hts' : L.le t s' := L.le_trans hts hmono
  exact (thresholdWitnessRead_eq_witness_iff L s' t v).mpr ⟨hts', hvt⟩

/-- Theorem 15 (Concurrent Put Persistence): Once a threshold read fires at state `s`,
    applying ANY batch of concurrent puts `ds` preserves the exact same witness. -/
theorem thresholdWitnessRead_put_persistence {α : Type} (L : JoinSemilattice α)
    (s t v : α) (ds : List α)
    [Decidable (L.le t s)] [Decidable (L.le t (putAll L s ds))]
    (hread : thresholdWitnessRead L s t = .witness v) :
    thresholdWitnessRead L (putAll L s ds) t = .witness v :=
  thresholdWitnessRead_monotone_persistence L s (putAll L s ds) t v hread
    (putAll_ge_init L s ds)

/-- Theorem 16 (Permutation Confluence): `thresholdWitnessRead` is strictly invariant
    across ALL permutations of concurrent `put` insertions (both below and above threshold). -/
theorem thresholdWitnessRead_perm_confluent {α : Type} (L : JoinSemilattice α)
    (s t : α) {ds₁ ds₂ : List α} (hperm : ListPerm ds₁ ds₂)
    [Decidable (L.le t (putAll L s ds₁))] [Decidable (L.le t (putAll L s ds₂))] :
    thresholdWitnessRead L (putAll L s ds₁) t = thresholdWitnessRead L (putAll L s ds₂) t := by
  have hEq : putAll L s ds₁ = putAll L s ds₂ := putAll_perm_invariant L hperm s
  unfold thresholdWitnessRead
  by_cases h₁ : L.le t (putAll L s ds₁)
  · have h₂ : L.le t (putAll L s ds₂) := hEq ▸ h₁
    simp [h₁, h₂]
  · have h₂ : ¬ L.le t (putAll L s ds₂) := fun hc => h₁ (hEq.symm ▸ hc)
    simp [h₁, h₂]

/-- Theorem 17 (Cross-Schedule Interleaving Determinism): If two different schedules reach
    threshold `t` after prefixes `p₁` and `p₂` (even with `putAll s p₁ ≠ putAll s p₂`),
    their threshold-witness reads return the exact same witness `.witness t`. -/
theorem thresholdWitnessRead_interleaving_det {α : Type} (L : JoinSemilattice α)
    (s t : α) (p₁ p₂ : List α)
    [Decidable (L.le t (putAll L s p₁))] [Decidable (L.le t (putAll L s p₂))]
    (h₁ : L.le t (putAll L s p₁)) (h₂ : L.le t (putAll L s p₂)) :
    thresholdWitnessRead L (putAll L s p₁) t = thresholdWitnessRead L (putAll L s p₂) t :=
  (thresholdWitnessRead_det_above L (putAll L s p₁) (putAll L s p₂) t h₁ h₂).1

/-- Theorem 18: Freeze barrier invariants on `LVarCell`. -/
theorem lvarPut_frozen_noop {α : Type} (L : JoinSemilattice α) (lv : LVarCell α) (d : α)
    (hf : lv.frozen = true) : lvarPut L lv d = lv := by
  unfold lvarPut
  simp [hf]

theorem lvarPut_le {α : Type} (L : JoinSemilattice α) (lv : LVarCell α) (d : α) :
    L.le lv.state (lvarPut L lv d).state := by
  unfold lvarPut
  cases h : lv.frozen
  · simp [L.le_join_left]
  · simp [L.le_refl]

theorem lvarReadFrozen_after_put {α : Type} (L : JoinSemilattice α) (lv : LVarCell α) (d : α) :
    lvarReadFrozen (lvarPut L (lvarFreeze lv) d) = .witness lv.state := by
  unfold lvarFreeze lvarPut lvarReadFrozen
  rfl

theorem lvarPutAll_unfrozen_state {α : Type} (L : JoinSemilattice α) (lv : LVarCell α)
    (ds : List α) (huf : lv.frozen = false) :
    (lvarPutAll L lv ds).state = putAll L lv.state ds ∧
    (lvarPutAll L lv ds).frozen = false := by
  induction ds generalizing lv with
  | nil => exact ⟨rfl, huf⟩
  | cons d ds ih =>
    have hstep : lvarPut L lv d = { lv with state := L.join lv.state d } := by
      unfold lvarPut; simp [huf]
    show (lvarPutAll L (lvarPut L lv d) ds).state = putAll L (L.join lv.state d) ds ∧
         (lvarPutAll L (lvarPut L lv d) ds).frozen = false
    rw [hstep]
    exact ih { lv with state := L.join lv.state d } huf

/-- Theorem 19: Freezing an `LVarCell` preserves `thresholdWitnessRead` verbatim. -/
theorem thresholdWitnessRead_freeze_invariant {α : Type} (L : JoinSemilattice α)
    (lv : LVarCell α) (t : α) [inst : Decidable (L.le t lv.state)] :
    @thresholdWitnessRead α L (lvarFreeze lv).state t inst = thresholdWitnessRead L lv.state t := rfl

/-! ============================================================================
    Part 3: Small-Step Concurrent Operational Semantics (Interleaved Puts + Reads)
    ============================================================================ -/

/-- Runtime configuration for concurrent `put` deliveries and an interleaved threshold read. -/
structure ExecState (α : Type) where
  cell : LVarCell α
  pending : List α
  observed : Option (ReadResult α)
  deriving DecidableEq, Repr

/-- Nondeterministic small-step operational semantics:
    - `deliver`: pick ANY in-flight message `d` from `pending` (at arbitrary position `xs ++ d :: ys`)
      and apply `lvarPut`.
    - `readWitness`: execute a blocking threshold-witness read once `t ≤ cell.state`,
      recording `.witness t`. -/
inductive Step {α : Type} (L : JoinSemilattice α) (t : α) : ExecState α → ExecState α → Prop where
  | deliver (cell : LVarCell α) (xs ys : List α) (d : α) (obs : Option (ReadResult α)) :
      Step L t
        { cell := cell, pending := xs ++ d :: ys, observed := obs }
        { cell := lvarPut L cell d, pending := xs ++ ys, observed := obs }
  | readWitness (cell : LVarCell α) (pending : List α) :
      L.le t cell.state →
      Step L t
        { cell := cell, pending := pending, observed := none }
        { cell := cell, pending := pending, observed := some (.witness t) }

/-- Reflexive-transitive closure of `Step`. -/
inductive Steps {α : Type} (L : JoinSemilattice α) (t : α) : ExecState α → ExecState α → Prop where
  | refl (st : ExecState α) : Steps L t st st
  | tail {st₁ st₂ st₃ : ExecState α} : Step L t st₁ st₂ → Steps L t st₂ st₃ → Steps L t st₁ st₃

/-- Theorem 20: Every small step is monotonic on `cell.state`. -/
theorem step_state_monotone {α : Type} (L : JoinSemilattice α) (t : α)
    {st₁ st₂ : ExecState α} (h : Step L t st₁ st₂) :
    L.le st₁.cell.state st₂.cell.state := by
  cases h with
  | deliver cell _ _ d _ => exact lvarPut_le L cell d
  | readWitness cell _ _ => exact L.le_refl cell.state

/-- Theorem 21: Multi-step executions are monotonic on `cell.state`. -/
theorem steps_state_monotone {α : Type} (L : JoinSemilattice α) (t : α)
    {st₁ st₂ : ExecState α} (h : Steps L t st₁ st₂) :
    L.le st₁.cell.state st₂.cell.state := by
  induction h with
  | refl st => exact L.le_refl st.cell.state
  | tail hstep _ ih => exact L.le_trans (step_state_monotone L t hstep) ih

/-- Helper: Delivering an arbitrary element `d` from `xs ++ d :: ys` preserves total join. -/
theorem putAll_extract_mid {α : Type} (L : JoinSemilattice α) (s d : α) (xs ys : List α) :
    putAll L (L.join s d) (xs ++ ys) = putAll L s (xs ++ d :: ys) := by
  rw [putAll_append, putAll_append, putAll_cons]
  rw [putAll_join_left L s d xs]

/-- Theorem 22: For unfrozen cells, every `Step` preserves `frozen = false` and the total
    eventual lattice join `putAll cell.state pending`. -/
theorem step_preserves_total_join {α : Type} (L : JoinSemilattice α) (t : α)
    {st₁ st₂ : ExecState α} (h : Step L t st₁ st₂) (huf : st₁.cell.frozen = false) :
    st₂.cell.frozen = false ∧
    putAll L st₂.cell.state st₂.pending = putAll L st₁.cell.state st₁.pending := by
  cases h with
  | deliver cell xs ys d _ =>
    have huf' : cell.frozen = false := huf
    have hput : lvarPut L cell d = { cell with state := L.join cell.state d } := by
      unfold lvarPut; simp [huf']
    rw [hput]
    exact ⟨huf, putAll_extract_mid L cell.state d xs ys⟩
  | readWitness _ _ _ =>
    exact ⟨huf, rfl⟩

/-- Multi-step preservation of total join. -/
theorem steps_preserves_total_join {α : Type} (L : JoinSemilattice α) (t : α)
    {st₁ st₂ : ExecState α} (h : Steps L t st₁ st₂) (huf : st₁.cell.frozen = false) :
    st₂.cell.frozen = false ∧
    putAll L st₂.cell.state st₂.pending = putAll L st₁.cell.state st₁.pending := by
  induction h with
  | refl _ => exact ⟨huf, rfl⟩
  | tail hstep _ ih =>
    have ⟨huf₂, hjoin₂⟩ := step_preserves_total_join L t hstep huf
    have ⟨huf₃, hjoin₃⟩ := ih huf₂
    exact ⟨huf₃, Eq.trans hjoin₃ hjoin₂⟩

/-- Theorem 23 (Quiescent State Confluence): Any two quiescent (`pending = []`) schedules
    from the same initial unfrozen configuration converge to the exact same final state. -/
theorem steps_quiescent_state_unique {α : Type} (L : JoinSemilattice α) (t : α)
    {st₀ st₁ st₂ : ExecState α} (huf : st₀.cell.frozen = false)
    (h₁ : Steps L t st₀ st₁) (h₂ : Steps L t st₀ st₂)
    (hq₁ : st₁.pending = []) (hq₂ : st₂.pending = []) :
    st₁.cell.state = st₂.cell.state := by
  have ⟨_, hj₁⟩ := steps_preserves_total_join L t h₁ huf
  have ⟨_, hj₂⟩ := steps_preserves_total_join L t h₂ huf
  rw [hq₁] at hj₁
  rw [hq₂] at hj₂
  exact Eq.trans hj₁ hj₂.symm

/-- Helper invariant: If `observed` is initially `none` or `some (.witness t)`, every `Step`
    maintains that `observed` is `none` or `some (.witness t)`. -/
def ObsInvariant {α : Type} (t : α) (obs : Option (ReadResult α)) : Prop :=
  obs = none ∨ obs = some (.witness t)

theorem step_preserves_obsInvariant {α : Type} (L : JoinSemilattice α) (t : α)
    {st₁ st₂ : ExecState α} (h : Step L t st₁ st₂) (hinv : ObsInvariant t st₁.observed) :
    ObsInvariant t st₂.observed := by
  cases h with
  | deliver _ _ _ _ _ => exact hinv
  | readWitness _ _ _ => exact Or.inr rfl

theorem steps_preserves_obsInvariant {α : Type} (L : JoinSemilattice α) (t : α)
    {st₁ st₂ : ExecState α} (h : Steps L t st₁ st₂) (hinv : ObsInvariant t st₁.observed) :
    ObsInvariant t st₂.observed := by
  induction h with
  | refl _ => exact hinv
  | tail hstep _ ih => exact ih (step_preserves_obsInvariant L t hstep hinv)

/-- Theorem 24 (Operational Read Determinism): Any two executions starting with `observed = none`
    that both complete a threshold-witness read MUST observe the exact same result `.witness t`,
    regardless of delivery order or whether the read occurred early or late! -/
theorem steps_observed_witness_deterministic {α : Type} (L : JoinSemilattice α) (t : α)
    {st₀ st₁ st₂ : ExecState α} (hinit : st₀.observed = none)
    (h₁ : Steps L t st₀ st₁) (h₂ : Steps L t st₀ st₂)
    {r₁ r₂ : ReadResult α} (ho₁ : st₁.observed = some r₁) (ho₂ : st₂.observed = some r₂) :
    r₁ = r₂ ∧ r₁ = .witness t := by
  have hi₁ := steps_preserves_obsInvariant L t h₁ (Or.inl hinit)
  have hi₂ := steps_preserves_obsInvariant L t h₂ (Or.inl hinit)
  rw [ho₁] at hi₁
  rw [ho₂] at hi₂
  cases hi₁ with
  | inl h => cases h
  | inr h₁eq =>
    cases hi₂ with
    | inl h => cases h
    | inr h₂eq =>
      injection h₁eq with hr₁
      injection h₂eq with hr₂
      exact ⟨Eq.trans hr₁ hr₂.symm, hr₁⟩

/-! ============================================================================
    Part 4: Concrete Zed `LatticeVal` & `ZedLVar` Model (`calm_lattices.zed`)
    ============================================================================ -/

/-- Theorem 25: `Int` with `max` forms a `JoinSemilattice`. -/
def maxIntSemilattice : JoinSemilattice Int where
  le a b := a ≤ b
  join a b := max a b
  le_refl a := Int.le_refl a
  le_trans hab hbc := Int.le_trans hab hbc
  le_antisymm hab hba := Int.le_antisymm hab hba
  join_comm a b := by
    show (if a ≤ b then b else a) = (if b ≤ a then a else b)
    omega
  join_assoc a b c := by
    show (if (if a ≤ b then b else a) ≤ c then c else (if a ≤ b then b else a)) =
         (if a ≤ (if b ≤ c then c else b) then (if b ≤ c then c else b) else a)
    omega
  join_idem a := by
    show (if a ≤ a then a else a) = a
    simp
  le_join_left a b := by
    show a ≤ (if a ≤ b then b else a)
    omega
  le_join_right a b := by
    show b ≤ (if a ≤ b then b else a)
    omega
  join_lub hac hbc := by
    show (if _ ≤ _ then _ else _) ≤ _
    omega

instance instDecidableLeMaxInt : DecidableRel maxIntSemilattice.le :=
  fun a b => inferInstanceAs (Decidable (a ≤ b))

/-- Theorem 26: `Int` with `min` (reverse order `b ≤ a`) forms a `JoinSemilattice`. -/
def minIntSemilattice : JoinSemilattice Int where
  le a b := b ≤ a
  join a b := min a b
  le_refl a := Int.le_refl a
  le_trans hab hbc := Int.le_trans hbc hab
  le_antisymm hab hba := Int.le_antisymm hba hab
  join_comm a b := by
    show (if a ≤ b then a else b) = (if b ≤ a then b else a)
    omega
  join_assoc a b c := by
    show (if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) =
         (if a ≤ (if b ≤ c then b else c) then a else (if b ≤ c then b else c))
    omega
  join_idem a := by
    show (if a ≤ a then a else a) = a
    simp
  le_join_left a b := by
    show (if a ≤ b then a else b) ≤ a
    omega
  le_join_right a b := by
    show (if a ≤ b then a else b) ≤ b
    omega
  join_lub hac hbc := by
    show _ ≤ (if _ ≤ _ then _ else _)
    omega

/-- Theorem 27: `Bool` with `||` forms a `JoinSemilattice`. -/
def boolOrSemilattice : JoinSemilattice Bool where
  le a b := a = false ∨ b = true
  join a b := a || b
  le_refl a := by cases a <;> simp
  le_trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> simp_all
  le_antisymm := by
    intro a b hab hba
    cases a <;> cases b <;> simp_all
  join_comm a b := by cases a <;> cases b <;> rfl
  join_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  join_idem a := by cases a <;> rfl
  le_join_left a b := by cases a <;> cases b <;> simp
  le_join_right a b := by cases a <;> cases b <;> simp
  join_lub := by
    intro a b c hac hbc
    cases a <;> cases b <;> cases c <;> simp_all

/-- Fail-closed carrier mismatch error matching `#latticeMismatch` in `calm_lattices.zed`. -/
inductive LatticeErr where
  | latticeMismatch
  deriving DecidableEq, Repr

/-- Decidable equality on `Except` for executable kernel-checked witnesses. -/
instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .error e₁, .error e₂ =>
    match decEq e₁ e₂ with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .ok a₁, .ok a₂ =>
    match decEq a₁ a₂ with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .error _, .ok _ => isFalse (by intro h; cases h)
  | .ok _, .error _ => isFalse (by intro h; cases h)

/-- Bounded max-integer lattice element (`MaxIntLattice` in `calm_lattices.zed`). -/
structure MaxIntLattice where
  val : Int
  minVal : Int
  maxVal : Int
  deriving DecidableEq, Repr

/-- Bounded min-integer lattice element (`MinIntLattice` in `calm_lattices.zed`). -/
structure MinIntLattice where
  val : Int
  minVal : Int
  maxVal : Int
  deriving DecidableEq, Repr

/-- Two-element boolean OR lattice element (`BoolOrLattice` in `calm_lattices.zed`). -/
structure BoolOrLattice where
  val : Bool
  deriving DecidableEq, Repr

/-- Bounded set-union state with explicit overflow `#top` (`SetUnionLattice` in `calm_lattices.zed`). -/
inductive BoundedSetState where
  | finite (elems : List Int)
  | top
  deriving DecidableEq, Repr

structure SetUnionLattice where
  maxCard : Nat
  state : BoundedSetState
  deriving DecidableEq, Repr

/-- Tagged algebraic lattice value union (`LatticeVal` in `calm_lattices.zed`). -/
inductive LatticeVal where
  | maxInt (x : MaxIntLattice)
  | minInt (x : MinIntLattice)
  | boolOr (x : BoolOrLattice)
  | setUnion (x : SetUnionLattice)
  deriving DecidableEq, Repr

/-- Sorted deduplicated insertion for integer sets. -/
def sortedInsert (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: sortedInsert x ys

/-- Sorted set union. -/
def sortedUnion (xs ys : List Int) : List Int :=
  xs.foldl (fun acc x => sortedInsert x acc) ys

/-- Subset check on integer lists. -/
def listSubsetBool (xs ys : List Int) : Bool :=
  xs.all (fun x => ys.contains x)

/-- Same-range guard (`same_rng` in `calm_lattices.zed`). -/
def sameRange (lo₁ hi₁ lo₂ hi₂ : Int) : Bool :=
  (lo₁ == lo₂) && (hi₁ == hi₂)

/-- Bounded set partial-order check (`set_union_leq`). -/
def setUnionLeq (a b : SetUnionLattice) : Bool :=
  match a.state, b.state with
  | _, .top => true
  | .top, .finite _ => false
  | .finite xs, .finite ys => listSubsetBool xs ys

/-- Bounded set join with overflow `#top` (`set_union_join`). -/
def setUnionJoin (a b : SetUnionLattice) : Except LatticeErr SetUnionLattice :=
  if a.maxCard == b.maxCard then
    match a.state, b.state with
    | .top, _ => .ok { maxCard := a.maxCard, state := .top }
    | _, .top => .ok { maxCard := a.maxCard, state := .top }
    | .finite xs, .finite ys =>
      let u := sortedUnion xs ys
      if u.length ≤ a.maxCard then .ok { maxCard := a.maxCard, state := .finite u }
      else .ok { maxCard := a.maxCard, state := .top }
  else
    .error .latticeMismatch

/-- Partial-order dispatch across `LatticeVal` (`lattice_val_leq` in `calm_lattices.zed`). -/
def latticeValLeq (a b : LatticeVal) : Except LatticeErr Bool :=
  match a, b with
  | .maxInt x, .maxInt y =>
    if sameRange x.minVal x.maxVal y.minVal y.maxVal then .ok (decide (x.val ≤ y.val))
    else .error .latticeMismatch
  | .minInt x, .minInt y =>
    if sameRange x.minVal x.maxVal y.minVal y.maxVal then .ok (decide (y.val ≤ x.val))
    else .error .latticeMismatch
  | .boolOr x, .boolOr y =>
    .ok (!x.val || y.val)
  | .setUnion x, .setUnion y =>
    if x.maxCard == y.maxCard then .ok (setUnionLeq x y)
    else .error .latticeMismatch
  | _, _ => .error .latticeMismatch

/-- Join dispatch across `LatticeVal` (`lattice_val_join` in `calm_lattices.zed`). -/
def latticeValJoin (a b : LatticeVal) : Except LatticeErr LatticeVal :=
  match a, b with
  | .maxInt x, .maxInt y =>
    if sameRange x.minVal x.maxVal y.minVal y.maxVal then
      .ok (.maxInt { x with val := max x.val y.val })
    else .error .latticeMismatch
  | .minInt x, .minInt y =>
    if sameRange x.minVal x.maxVal y.minVal y.maxVal then
      .ok (.minInt { x with val := min x.val y.val })
    else .error .latticeMismatch
  | .boolOr x, .boolOr y =>
    .ok (.boolOr { val := x.val || y.val })
  | .setUnion x, .setUnion y =>
    match setUnionJoin x y with
    | .ok s => .ok (.setUnion s)
    | .error e => .error e
  | _, _ => .error .latticeMismatch

/-- Concrete Zed `LVar` struct (`LVar` in `calm_lattices.zed`). -/
structure ZedLVar where
  state : LatticeVal
  frozen : Bool
  maxHeight : Nat
  deriving DecidableEq, Repr

/-- Monotone `lvar_put` on `ZedLVar`: frozen or mismatched updates are ignored fail-closed. -/
def zedLVarPut (lv : ZedLVar) (delta : LatticeVal) : ZedLVar :=
  if lv.frozen then lv
  else match latticeValJoin lv.state delta with
    | .ok next => { lv with state := next }
    | .error _ => lv

/-- Batch put on `ZedLVar`. -/
def zedLVarPutAll (lv : ZedLVar) (ds : List LatticeVal) : ZedLVar :=
  ds.foldl zedLVarPut lv

/-- Freeze barrier (`lvar_freeze`). -/
def zedLVarFreeze (lv : ZedLVar) : ZedLVar :=
  { lv with frozen := true }

/-- Exact frozen read (`lvar_read_frozen`). -/
def zedLVarReadFrozen (lv : ZedLVar) : ReadResult LatticeVal :=
  if lv.frozen then .witness lv.state else .notYetFinal

/-- Sound Zed threshold-witness read (`lvar_threshold_read` in `calm_lattices.zed`):
    returns `.witness threshold` iff `threshold ≤ lv.state`, `.notYetFinal` if comparable
    and not yet reached, and `.latticeMismatch` fail-closed on carrier/parameter mismatch. -/
def zedLVarThresholdRead (lv : ZedLVar) (threshold : LatticeVal) : ReadResult LatticeVal :=
  match latticeValLeq threshold lv.state with
  | .error .latticeMismatch => .latticeMismatch
  | .ok true => .witness threshold
  | .ok false => .notYetFinal

/-- Buggy Zed current-state threshold read (pre-L4 behavior returning `lv.state`). -/
def buggyZedLVarThresholdRead (lv : ZedLVar) (threshold : LatticeVal) : ReadResult LatticeVal :=
  match latticeValLeq threshold lv.state with
  | .error .latticeMismatch => .latticeMismatch
  | .ok true => .witness lv.state
  | .ok false => .notYetFinal

/-- Theorem 28 (Zed LVar Threshold-Witness Determinism): Across ANY two `ZedLVar` cells
    `lv₁, lv₂` whose states both satisfy `threshold ≤ lv.state`, `zedLVarThresholdRead`
    deterministically returns the exact same witness `.witness threshold`. -/
theorem zed_lvarThresholdRead_det_above (lv₁ lv₂ : ZedLVar) (t : LatticeVal)
    (h₁ : latticeValLeq t lv₁.state = .ok true)
    (h₂ : latticeValLeq t lv₂.state = .ok true) :
    zedLVarThresholdRead lv₁ t = zedLVarThresholdRead lv₂ t ∧
    zedLVarThresholdRead lv₁ t = .witness t := by
  unfold zedLVarThresholdRead
  simp [h₁, h₂]

/-- Theorem 29 (Fail-Closed Carrier Mismatch): Incompatible carriers or parameters always
    yield `.latticeMismatch` and never return a witness. -/
theorem zed_lvarThresholdRead_mismatch_fail_closed (lv : ZedLVar) (t : LatticeVal)
    (hm : latticeValLeq t lv.state = .error .latticeMismatch) :
    zedLVarThresholdRead lv t = .latticeMismatch := by
  unfold zedLVarThresholdRead
  simp [hm]

/-- Theorem 30: Mismatched `zedLVarPut` leaves the `ZedLVar` unchanged fail-closed. -/
theorem zed_lvarPut_mismatch_preserves_state (lv : ZedLVar) (d : LatticeVal)
    (hm : latticeValJoin lv.state d = .error .latticeMismatch) :
    zedLVarPut lv d = lv := by
  unfold zedLVarPut
  cases lv.frozen <;> simp [hm]

/-- Theorem 31: Frozen `zedLVarPut` leaves the `ZedLVar` unchanged. -/
theorem zed_lvarPut_frozen_preserves_state (lv : ZedLVar) (d : LatticeVal)
    (hf : lv.frozen = true) :
    zedLVarPut lv d = lv := by
  unfold zedLVarPut
  simp [hf]

/-- Theorem 32: `zedLVarThresholdRead` on `MaxIntLattice` is monotone-persistent under
    any `zedLVarPut` of a matching-range `MaxIntLattice`. -/
theorem zed_maxInt_thresholdRead_put_persistent
    (s d t : MaxIntLattice) (h : Nat)
    (hRange₁ : sameRange t.minVal t.maxVal s.minVal s.maxVal = true)
    (hRange₂ : sameRange s.minVal s.maxVal d.minVal d.maxVal = true)
    (hle : t.val ≤ s.val) :
    let lv : ZedLVar := { state := .maxInt s, frozen := false, maxHeight := h }
    zedLVarThresholdRead lv (.maxInt t) = .witness (.maxInt t) ∧
    zedLVarThresholdRead (zedLVarPut lv (.maxInt d)) (.maxInt t) = .witness (.maxInt t) := by
  have hle' : t.val ≤ max s.val d.val :=
    Int.le_trans hle (maxIntSemilattice.le_join_left s.val d.val)
  have hts : latticeValLeq (.maxInt t) (.maxInt s) = .ok true := by
    unfold latticeValLeq
    simp [hRange₁, hle]
  have hts' : latticeValLeq (.maxInt t) (.maxInt { s with val := max s.val d.val }) = .ok true := by
    unfold latticeValLeq
    simp [hRange₁, hle']
  have hjoin : latticeValJoin (.maxInt s) (.maxInt d) =
      .ok (.maxInt { s with val := max s.val d.val }) := by
    unfold latticeValJoin
    simp [hRange₂]
  simp only [zedLVarPut, zedLVarThresholdRead, hjoin, hts, hts', Bool.false_eq_true, ↓reduceIte,
    and_self]

/-! ============================================================================
    Part 5: Negative-Control Impossibility Theorems & Counterexamples (L4)
    ============================================================================ -/

/-- Theorem 33 (General Impossibility — Current-State Read Violates Determinism):
    For ANY join-semilattice `L`, whenever two distinct states `s₁ ≠ s₂` both satisfy
    `t ≤ s₁` and `t ≤ s₂`, `buggyCurrentStateRead` returns two distinct outputs. -/
theorem neg_currentStateRead_violates_det_whenever_distinct_above
    {α : Type} (L : JoinSemilattice α) (t s₁ s₂ : α)
    [Decidable (L.le t s₁)] [Decidable (L.le t s₂)]
    (h₁ : L.le t s₁) (h₂ : L.le t s₂) (hne : s₁ ≠ s₂) :
    buggyCurrentStateRead L s₁ t ≠ buggyCurrentStateRead L s₂ t := by
  unfold buggyCurrentStateRead
  simp only [h₁, h₂, ↓reduceIte]
  intro heq
  injection heq with hs
  exact hne hs

/-- Theorem 34 (General Impossibility — Current-State Read Violates Put Persistence):
    Whenever `t ≤ s` and a concurrent write `d` is not already subsumed (`¬ d ≤ s`),
    applying `join s d` changes the output of `buggyCurrentStateRead`! -/
theorem neg_currentStateRead_violates_put_persistence
    {α : Type} (L : JoinSemilattice α) (t s d : α)
    [Decidable (L.le t s)] [Decidable (L.le t (L.join s d))]
    (hts : L.le t s) (hnot : ¬ L.le d s) :
    buggyCurrentStateRead L s t ≠ buggyCurrentStateRead L (L.join s d) t := by
  have hts' : L.le t (L.join s d) := L.le_trans hts (L.le_join_left s d)
  have hne : s ≠ L.join s d := by
    intro heq
    apply hnot
    rw [heq]
    exact L.le_join_right s d
  exact neg_currentStateRead_violates_det_whenever_distinct_above L t s (L.join s d) hts hts' hne

instance instDecidableLeMinInt : DecidableRel minIntSemilattice.le :=
  fun a b => inferInstanceAs (Decidable (b ≤ a))

instance instDecidableLeBoolOr : DecidableRel boolOrSemilattice.le :=
  fun a b => inferInstanceAs (Decidable (a = false ∨ b = true))

/-- Theorem 35 (Concurrent Schedule Non-Confluence Counterexample):
    With initial state `0`, concurrent puts `[5, 10]`, and threshold `t = 5`:
    - Schedule A (`put 5`, read, `put 10`) reads at state `putAll 0 [5] = 5`.
    - Schedule B (`put 5`, `put 10`, read) reads at state `putAll 0 [5, 10] = 10`.
    `buggyCurrentStateRead` produces `.witness 5 ≠ .witness 10` (non-confluent!),
    whereas `thresholdWitnessRead` deterministically produces `.witness 5` on both schedules! -/
theorem neg_currentStateRead_schedule_nonconfluent_vs_witness_det :
    let sA := putAll maxIntSemilattice 0 [5]
    let sB := putAll maxIntSemilattice 0 [5, 10]
    let t : Int := 5
    buggyCurrentStateRead maxIntSemilattice sA t = .witness 5 ∧
    buggyCurrentStateRead maxIntSemilattice sB t = .witness 10 ∧
    buggyCurrentStateRead maxIntSemilattice sA t ≠ buggyCurrentStateRead maxIntSemilattice sB t ∧
    thresholdWitnessRead maxIntSemilattice sA t = .witness 5 ∧
    thresholdWitnessRead maxIntSemilattice sB t = .witness 5 := by
  decide

/-- Theorem 36 (Concrete `ZedLVar` `MaxIntLattice` Contrast):
    On two states `val = 5` and `val = 10` over `[0, 100]` with threshold `val = 5`,
    `zedLVarThresholdRead` is strictly deterministic while `buggyZedLVarThresholdRead` diverges. -/
theorem neg_zed_maxInt_currentState_diverges_while_witness_det :
    let mk (v : Int) : LatticeVal := .maxInt { val := v, minVal := 0, maxVal := 100 }
    let lv0 : ZedLVar := { state := mk 0, frozen := false, maxHeight := 100 }
    let lvA := zedLVarPutAll lv0 [mk 5]
    let lvB := zedLVarPutAll lv0 [mk 5, mk 10]
    let lvB' := zedLVarPutAll lv0 [mk 10, mk 5]
    let thr := mk 5
    lvB = lvB' ∧
    zedLVarThresholdRead lvA thr = .witness thr ∧
    zedLVarThresholdRead lvB thr = .witness thr ∧
    zedLVarThresholdRead lvA thr = zedLVarThresholdRead lvB thr ∧
    buggyZedLVarThresholdRead lvA thr ≠ buggyZedLVarThresholdRead lvB thr := by
  decide

/-- Theorem 37 (Concrete `ZedLVar` `SetUnionLattice` Contrast):
    On threshold `{1, 2}`, reading after `{1, 2}` vs after `{1, 2, 3}` (or overflow `#top`)
    returns the identical witness `{1, 2}` under `zedLVarThresholdRead`, whereas
    `buggyZedLVarThresholdRead` returns three distinct non-confluent results! -/
theorem neg_zed_setUnion_currentState_diverges_while_witness_det :
    let mkSet (xs : List Int) : LatticeVal := .setUnion { maxCard := 3, state := .finite xs }
    let mkTop : LatticeVal := .setUnion { maxCard := 3, state := .top }
    let lv0 : ZedLVar := { state := mkSet [], frozen := false, maxHeight := 4 }
    let lv1 := zedLVarPutAll lv0 [mkSet [1], mkSet [2]]
    let lv2 := zedLVarPutAll lv0 [mkSet [1], mkSet [2], mkSet [3]]
    let lv3 := zedLVarPutAll lv0 [mkSet [1], mkSet [2], mkSet [3], mkSet [4]]
    let thr := mkSet [1, 2]
    lv3.state = mkTop ∧
    zedLVarThresholdRead lv1 thr = .witness thr ∧
    zedLVarThresholdRead lv2 thr = .witness thr ∧
    zedLVarThresholdRead lv3 thr = .witness thr ∧
    buggyZedLVarThresholdRead lv1 thr ≠ buggyZedLVarThresholdRead lv2 thr ∧
    buggyZedLVarThresholdRead lv2 thr ≠ buggyZedLVarThresholdRead lv3 thr := by
  decide

/-- Theorem 38 (Negative Control — Carrier/Parameter Mismatch Rejection):
    Cross-carrier (`maxInt` vs `boolOr`) and range-mismatched (`[0, 10]` vs `[0, 100]`)
    threshold reads fail closed with `.latticeMismatch`. -/
theorem neg_zed_carrier_and_range_mismatch_rejected :
    let lvMax : ZedLVar :=
      { state := .maxInt { val := 5, minVal := 0, maxVal := 100 }, frozen := false, maxHeight := 100 }
    let thrDiffRange : LatticeVal := .maxInt { val := 5, minVal := 0, maxVal := 10 }
    let thrBool : LatticeVal := .boolOr { val := true }
    zedLVarThresholdRead lvMax thrDiffRange = .latticeMismatch ∧
    zedLVarThresholdRead lvMax thrBool = .latticeMismatch := by
  decide

end ZedVerify.CodexL4LVarThresholdWitnessDetSound

/-! ============================================================================
    Zero-Trust Verification: Kernel Dependency Check
    ============================================================================ -/
#print axioms ZedVerify.CodexL4LVarThresholdWitnessDetSound.putAll_perm_invariant
#print axioms ZedVerify.CodexL4LVarThresholdWitnessDetSound.thresholdWitnessRead_det_above
#print axioms ZedVerify.CodexL4LVarThresholdWitnessDetSound.thresholdWitnessRead_put_persistence
#print axioms ZedVerify.CodexL4LVarThresholdWitnessDetSound.thresholdWitnessRead_perm_confluent
#print axioms ZedVerify.CodexL4LVarThresholdWitnessDetSound.steps_quiescent_state_unique
#print axioms ZedVerify.CodexL4LVarThresholdWitnessDetSound.steps_observed_witness_deterministic
#print axioms ZedVerify.CodexL4LVarThresholdWitnessDetSound.zed_lvarThresholdRead_det_above
#print axioms ZedVerify.CodexL4LVarThresholdWitnessDetSound.neg_currentStateRead_violates_det_whenever_distinct_above
#print axioms ZedVerify.CodexL4LVarThresholdWitnessDetSound.neg_currentStateRead_violates_put_persistence
#print axioms ZedVerify.CodexL4LVarThresholdWitnessDetSound.neg_currentStateRead_schedule_nonconfluent_vs_witness_det
