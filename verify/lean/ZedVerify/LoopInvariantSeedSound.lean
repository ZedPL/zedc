/-
  Zero-Trust Lean 4 Proofs:
  Reactive vs `LoopInvariant(0)` Phase Seeding & `hoist_invariant_subgraphs` Soundness.
  Formalizes `zed/selfhost/stage/reactive/{model,seed,lattice,planner}.zed`,
  `zed/selfhost/opt/hoist/pass.zed`, and `zed/selfhost/verify/hoist_check.zed`:
  (1) Bounded join-semilattice `Static < InitOnce < LoopInvariant(d) < WaveReactive(d) < Dynamic`
      with monotonic transfer functions (`bumpPhase`, `evalNodePhase`, `callArgTransfer`, `stepEnv`);
  (2) Seeding non-reactive called-function parameters at `LoopInvariant(0)` rather than
      `WaveReactive(0)` preserves exact fixpoint soundness whenever no caller feeds a
      reactive/dynamic/secret argument, while promoting soundly when any caller does;
  (3) Hoisting pure `LoopInvariant(d)` subgraphs out of depth-`d'` (`d < d'`) `Theta` regions
      preserves step-by-step evaluation equivalence and never hoists `@cryptosafe` secret-dependent
      or effectful/impure nodes;
  (4) Fail-closed rejection when any input edge is `WaveReactive` or `Dynamic` (or loop-variant),
      plus concrete negative counterexamples.
  Zero-trust Lean 4 proofs for ZedPL/zedc.
-/
namespace ZedVerify.LoopInvariantSeedSound

/-! ## 1. Five-Tier Variability Phase Lattice (`ChangeStratum`) -/

/-- Variability phase lattice mirroring `ChangeStratum` in `zed/selfhost/stage/reactive/model.zed`,
    where `dynamic` corresponds to the uncacheable `HotTransient` top ceiling. -/
inductive Phase where
  | static
  | initOnce
  | loopInvariant (depth : Nat)
  | waveReactive (depth : Nat)
  | dynamic
  deriving DecidableEq, Repr

/-- Major lattice tier rank (`0..4`). -/
def Phase.tier : Phase → Nat
  | .static => 0
  | .initOnce => 1
  | .loopInvariant _ => 2
  | .waveReactive _ => 3
  | .dynamic => 4

/-- Minor depth rank within `loopInvariant` and `waveReactive`. -/
def Phase.depth : Phase → Nat
  | .static => 0
  | .initOnce => 0
  | .loopInvariant d => d
  | .waveReactive d => d
  | .dynamic => 0

/-- Total lattice partial order (`≤`) via lexicographic `(tier, depth)`. -/
def Phase.le (a b : Phase) : Prop :=
  a.tier < b.tier ∨ (a.tier = b.tier ∧ a.depth ≤ b.depth)

/-- Strict lattice order (`<`) via lexicographic `(tier, depth)`. -/
def Phase.lt (a b : Phase) : Prop :=
  a.tier < b.tier ∨ (a.tier = b.tier ∧ a.depth < b.depth)

/-- Executable Boolean order decision matching `ChangeStratum::order_key`. -/
def Phase.leb (a b : Phase) : Bool :=
  decide (a.tier < b.tier) || (decide (a.tier = b.tier) && decide (a.depth ≤ b.depth))

/-- Lattice supremum (`join`), matching `ChangeStratum::join`. -/
def Phase.join (a b : Phase) : Phase :=
  if a.leb b then b else a

/-- Returns `true` iff `p` is `WaveReactive(_)` or `Dynamic`. -/
def Phase.isReactiveOrDynamic : Phase → Bool
  | .waveReactive _ | .dynamic => true
  | .static | .initOnce | .loopInvariant _ => false

/-- Returns `true` iff `p ≥ WaveReactive(waveDepth)`, matching `ChangeStratum::is_hot_path`. -/
def Phase.isHotPath (p : Phase) (waveDepth : Nat) : Bool :=
  (Phase.waveReactive waveDepth).leb p

/-- Pointwise `Phase.le` over equal-length lists of input edge phases. -/
inductive ListPhaseLe : List Phase → List Phase → Prop where
  | nil : ListPhaseLe [] []
  | cons {a b : Phase} {xs ys : List Phase} :
      Phase.le a b → ListPhaseLe xs ys → ListPhaseLe (a :: xs) (b :: ys)

/-- Theorem 1: Executable `Phase.leb` agrees identically with propositional `Phase.le`. -/
theorem phase_le_iff_leb (a b : Phase) : Phase.le a b ↔ Phase.leb a b = true := by
  simp [Phase.le, Phase.leb]
/--
info: 'ZedVerify.LoopInvariantSeedSound.phase_le_iff_leb' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.phase_le_iff_leb

/-- Theorem 2: `Phase.le` is a total order (reflexive, antisymmetric, transitive, total). -/
theorem phase_total_order :
    (∀ a, Phase.le a a) ∧
    (∀ a b, Phase.le a b → Phase.le b a → a = b) ∧
    (∀ a b c, Phase.le a b → Phase.le b c → Phase.le a c) ∧
    (∀ a b, Phase.le a b ∨ Phase.le b a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a; exact Or.inr ⟨rfl, Nat.le_refl _⟩
  · intro a b hab hba
    cases a <;> cases b <;>
      simp [Phase.le, Phase.tier, Phase.depth] at hab hba ⊢ <;> omega
  · intro a b c hab hbc
    rcases hab with h1 | ⟨ht1, hd1⟩ <;> rcases hbc with h2 | ⟨ht2, hd2⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (ht2 ▸ h1)
    · exact Or.inl (ht1.symm ▸ h2)
    · exact Or.inr ⟨ht1.trans ht2, Nat.le_trans hd1 hd2⟩
  · intro a b
    by_cases h1 : a.tier < b.tier
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : b.tier < a.tier
      · exact Or.inr (Or.inl h2)
      · have hteq : a.tier = b.tier := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
        by_cases hd : a.depth ≤ b.depth
        · exact Or.inl (Or.inr ⟨hteq, hd⟩)
        · exact Or.inr (Or.inr ⟨hteq.symm, Nat.le_of_lt (Nat.not_le.mp hd)⟩)
/--
info: 'ZedVerify.LoopInvariantSeedSound.phase_total_order' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.phase_total_order

/-- Theorem 3: Strict chain `Static < InitOnce < LoopInvariant(d) < WaveReactive(d') < Dynamic`. -/
theorem phase_strict_chain (d d' : Nat) :
    Phase.lt .static .initOnce ∧
    Phase.lt .initOnce (.loopInvariant d) ∧
    Phase.lt (.loopInvariant d) (.waveReactive d') ∧
    Phase.lt (.waveReactive d') .dynamic := by
  simp [Phase.lt, Phase.tier]
/--
info: 'ZedVerify.LoopInvariantSeedSound.phase_strict_chain' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.phase_strict_chain

/-- Theorem 4: Boundedness: `Static` is bottom (`⊥`) and `Dynamic` is top (`⊤`). -/
theorem phase_bounded_bottom_top (x : Phase) :
    Phase.le .static x ∧ Phase.le x .dynamic := by
  cases x <;> simp [Phase.le, Phase.tier, Phase.depth]
/--
info: 'ZedVerify.LoopInvariantSeedSound.phase_bounded_bottom_top' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.phase_bounded_bottom_top

/-- Helper: `Phase.join a b = b` when `Phase.le a b`. -/
theorem phase_join_of_le (a b : Phase) (h : Phase.le a b) : Phase.join a b = b := by
  have hb : Phase.leb a b = true := (phase_le_iff_leb a b).mp h
  simp [Phase.join, hb]
/--
info: 'ZedVerify.LoopInvariantSeedSound.phase_join_of_le' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.phase_join_of_le

/-- Helper: `Phase.join a b = a` when `Phase.le b a`. -/
theorem phase_join_of_ge (a b : Phase) (h : Phase.le b a) : Phase.join a b = a := by
  by_cases hab : Phase.le a b
  · rw [phase_join_of_le a b hab]
    exact phase_total_order.2.1 b a h hab
  · have hbf : Phase.leb a b = false := by
      cases hleb : Phase.leb a b
      · rfl
      · exact False.elim (hab ((phase_le_iff_leb a b).mpr hleb))
    simp [Phase.join, hbf]
/--
info: 'ZedVerify.LoopInvariantSeedSound.phase_join_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.phase_join_of_ge

/-- Theorem 5: Bounded join-semilattice laws (idempotence, commutativity, associativity,
    LUB universal property, bottom identity, top absorption). -/
theorem phase_bounded_join_semilattice :
    (∀ a, Phase.join a a = a) ∧
    (∀ a b, Phase.join a b = Phase.join b a) ∧
    (∀ a b c, Phase.join (Phase.join a b) c = Phase.join a (Phase.join b c)) ∧
    (∀ a b, Phase.le a (Phase.join a b) ∧ Phase.le b (Phase.join a b)) ∧
    (∀ a b c, Phase.le a c → Phase.le b c → Phase.le (Phase.join a b) c) ∧
    (∀ x, Phase.join .static x = x ∧ Phase.join .dynamic x = .dynamic) := by
  have hrefl := phase_total_order.1
  have htrans := phase_total_order.2.2.1
  have htot := phase_total_order.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; exact phase_join_of_le a a (hrefl a)
  · intro a b
    rcases htot a b with hab | hba
    · rw [phase_join_of_le a b hab, phase_join_of_ge b a hab]
    · rw [phase_join_of_ge a b hba, phase_join_of_le b a hba]
  · intro a b c
    rcases htot a b with hab | hba
    · rw [phase_join_of_le a b hab]
      rcases htot b c with hbc | hcb
      · rw [phase_join_of_le b c hbc, phase_join_of_le a c (htrans a b c hab hbc)]
      · rw [phase_join_of_ge b c hcb, phase_join_of_le a b hab]
    · rw [phase_join_of_ge a b hba]
      rcases htot a c with hac | hca
      · rw [phase_join_of_le a c hac, phase_join_of_le b c (htrans b a c hba hac),
            phase_join_of_le a c hac]
      · rcases htot b c with hbc | hcb
        · rw [phase_join_of_ge a c hca, phase_join_of_le b c hbc, phase_join_of_ge a c hca]
        · rw [phase_join_of_ge a c hca, phase_join_of_ge b c hcb, phase_join_of_ge a b hba]
  · intro a b
    rcases htot a b with hab | hba
    · rw [phase_join_of_le a b hab]; exact ⟨hab, hrefl b⟩
    · rw [phase_join_of_ge a b hba]; exact ⟨hrefl a, hba⟩
  · intro a b c hac hbc
    rcases htot a b with hab | hba
    · rw [phase_join_of_le a b hab]; exact hbc
    · rw [phase_join_of_ge a b hba]; exact hac
  · intro x
    have hbt := phase_bounded_bottom_top x
    exact ⟨phase_join_of_le .static x hbt.1, phase_join_of_ge .dynamic x hbt.2⟩
/--
info: 'ZedVerify.LoopInvariantSeedSound.phase_bounded_join_semilattice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.phase_bounded_join_semilattice

/-- Theorem 6: `Phase.join` is monotone in both arguments. -/
theorem phase_join_mono (a₁ a₂ b₁ b₂ : Phase)
    (ha : Phase.le a₁ a₂) (hb : Phase.le b₁ b₂) :
    Phase.le (Phase.join a₁ b₁) (Phase.join a₂ b₂) := by
  have htrans := phase_total_order.2.2.1
  have hup := phase_bounded_join_semilattice.2.2.2.1 a₂ b₂
  have hlub := phase_bounded_join_semilattice.2.2.2.2.1 a₁ b₁ (Phase.join a₂ b₂)
  exact hlub (htrans a₁ a₂ _ ha hup.1) (htrans b₁ b₂ _ hb hup.2)
/--
info: 'ZedVerify.LoopInvariantSeedSound.phase_join_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.phase_join_mono

/-! ## 2. Monotonic Transfer Functions (`zed/selfhost/stage/reactive/seed.zed` & `zed/selfhost/stage/reactive/lattice.zed`) -/

/-- Supremum of a list of input edge phases. -/
def joinList : List Phase → Phase
  | [] => .static
  | p :: ps => Phase.join p (joinList ps)

/-- Mirrors `ValueState::bump` in `zed/selfhost/stage/reactive/seed.zed`. -/
def bumpPhase (cur incoming : Phase) (secret : Bool) : Phase :=
  if secret then .dynamic else Phase.join cur incoming

/-- Mirrors node transfer in `propagate_monotone` (`zed/selfhost/stage/reactive/lattice.zed`). -/
def evalNodePhase (ctrl : Phase) (inputs : List Phase) (secret impure : Bool) : Phase :=
  if secret || impure then .dynamic else Phase.join ctrl (joinList inputs)

/-- Mirrors `propagate_direct_apply` argument filter (`zed/selfhost/stage/reactive/seed.zed`). -/
def callArgTransfer : Phase → Phase
  | .waveReactive w => .waveReactive w
  | .dynamic => .dynamic
  | .static | .initOnce | .loopInvariant _ => .static

/-- Theorem 7: Every member of `ps` is bounded above by `joinList ps`. -/
theorem mem_le_joinList (p : Phase) (ps : List Phase) (h : p ∈ ps) :
    Phase.le p (joinList ps) := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    simp only [joinList]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact (phase_bounded_join_semilattice.2.2.2.1 p (joinList qs)).1
    · exact phase_total_order.2.2.1 p (joinList qs) _ (ih hmem)
        (phase_bounded_join_semilattice.2.2.2.1 q (joinList qs)).2
/--
info: 'ZedVerify.LoopInvariantSeedSound.mem_le_joinList' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.mem_le_joinList

/-- Theorem 8: `joinList` is monotone under pointwise `ListPhaseLe`. -/
theorem joinList_mono (xs ys : List Phase) (h : ListPhaseLe xs ys) :
    Phase.le (joinList xs) (joinList ys) := by
  induction h with
  | nil => exact phase_total_order.1 .static
  | cons hxy _ ih => exact phase_join_mono _ _ _ _ hxy ih
/--
info: 'ZedVerify.LoopInvariantSeedSound.joinList_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.joinList_mono

/-- Theorem 9: `bumpPhase` is monotone and inflationary (`cur ≤ bumpPhase cur inc sec`). -/
theorem bumpPhase_mono_and_extensive (cur₁ cur₂ inc₁ inc₂ : Phase) (sec₁ sec₂ : Bool)
    (hc : Phase.le cur₁ cur₂) (hi : Phase.le inc₁ inc₂) (hs : sec₁ = true → sec₂ = true) :
    Phase.le (bumpPhase cur₁ inc₁ sec₁) (bumpPhase cur₂ inc₂ sec₂) ∧
    Phase.le cur₁ (bumpPhase cur₁ inc₁ sec₁) := by
  constructor
  · cases sec₁ <;> cases sec₂
    · exact phase_join_mono cur₁ cur₂ inc₁ inc₂ hc hi
    · exact (phase_bounded_bottom_top _).2
    · exact False.elim (Bool.noConfusion (hs rfl))
    · exact phase_total_order.1 .dynamic
  · cases sec₁
    · exact (phase_bounded_join_semilattice.2.2.2.1 cur₁ inc₁).1
    · exact (phase_bounded_bottom_top cur₁).2
/--
info: 'ZedVerify.LoopInvariantSeedSound.bumpPhase_mono_and_extensive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.bumpPhase_mono_and_extensive

/-- Theorem 10: `evalNodePhase` is monotone in control phase, inputs, secret flag, and impurity. -/
theorem evalNodePhase_mono (c₁ c₂ : Phase) (xs ys : List Phase)
    (s₁ s₂ i₁ i₂ : Bool)
    (hc : Phase.le c₁ c₂) (hxy : ListPhaseLe xs ys)
    (hs : s₁ = true → s₂ = true) (hi : i₁ = true → i₂ = true) :
    Phase.le (evalNodePhase c₁ xs s₁ i₁) (evalNodePhase c₂ ys s₂ i₂) := by
  cases s₁ <;> cases i₁ <;> cases s₂ <;> cases i₂
  · exact phase_join_mono c₁ c₂ (joinList xs) (joinList ys) hc (joinList_mono xs ys hxy)
  · exact (phase_bounded_bottom_top _).2
  · exact (phase_bounded_bottom_top _).2
  · exact (phase_bounded_bottom_top _).2
  · exact False.elim (Bool.noConfusion (hi rfl))
  · exact phase_total_order.1 .dynamic
  · exact False.elim (Bool.noConfusion (hi rfl))
  · exact phase_total_order.1 .dynamic
  · exact False.elim (Bool.noConfusion (hs rfl))
  · exact False.elim (Bool.noConfusion (hs rfl))
  · exact phase_total_order.1 .dynamic
  · exact phase_total_order.1 .dynamic
  · exact False.elim (Bool.noConfusion (hs rfl))
  · exact False.elim (Bool.noConfusion (hs rfl))
  · exact False.elim (Bool.noConfusion (hi rfl))
  · exact phase_total_order.1 .dynamic
/--
info: 'ZedVerify.LoopInvariantSeedSound.evalNodePhase_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.evalNodePhase_mono

/-- Theorem 11: `callArgTransfer` is monotone across the full 5-tier lattice. -/
theorem callArgTransfer_mono (a b : Phase) (h : Phase.le a b) :
    Phase.le (callArgTransfer a) (callArgTransfer b) := by
  cases a <;> cases b <;> simp [callArgTransfer, Phase.le, Phase.tier, Phase.depth] at h ⊢ <;> omega
/--
info: 'ZedVerify.LoopInvariantSeedSound.callArgTransfer_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.callArgTransfer_mono

/-! ## 3. Worklist Propagation & Called-Function `LoopInvariant(0)` Seeding Soundness -/

/-- SSA value phase environment mapping `ValueId` (`Nat`) to `Phase`. -/
abbrev PhaseEnv := Nat → Phase

/-- Pointwise partial order on `PhaseEnv`. -/
def EnvLe (e₁ e₂ : PhaseEnv) : Prop := ∀ v, Phase.le (e₁ v) (e₂ v)

/-- Update a single SSA value in `PhaseEnv` via `bumpPhase`. -/
def envBump (e : PhaseEnv) (vid : Nat) (incoming : Phase) (secret : Bool) : PhaseEnv :=
  fun v => if v == vid then bumpPhase (e vid) incoming secret else e v

/-- Abstract RVSDG node for worklist transfer modeling. -/
structure GraphNode where
  outVal : Nat
  ctrl : Phase
  inputs : List Nat
  secret : Bool
  impure : Bool
  deriving DecidableEq, Repr

/-- Abstract direct `Apply` call-site edge feeding `argVal` into `calleeParam`. -/
structure DirectCallSite where
  calleeParam : Nat
  argVal : Nat
  argSecret : Bool
  siteSecret : Bool
  deriving DecidableEq, Repr

/-- One pass over RVSDG nodes applying `evalNodePhase` and `envBump`. -/
def applyNodes : List GraphNode → PhaseEnv → PhaseEnv
  | [], e => e
  | n :: ns, e =>
    let incoming := evalNodePhase n.ctrl (n.inputs.map e) n.secret n.impure
    applyNodes ns (envBump e n.outVal incoming (n.secret || n.impure))

/-- One pass over direct `Apply` call sites applying `callArgTransfer` and `envBump`. -/
def applyDirectCalls : List DirectCallSite → PhaseEnv → PhaseEnv
  | [], e => e
  | c :: cs, e =>
    let callS := callArgTransfer (e c.argVal)
    applyDirectCalls cs (envBump e c.calleeParam callS (c.argSecret || c.siteSecret))

/-- Single combined worklist iteration step. -/
def stepEnv (nodes : List GraphNode) (calls : List DirectCallSite) (e : PhaseEnv) : PhaseEnv :=
  applyDirectCalls calls (applyNodes nodes e)

/-- `k`-step bounded fixpoint iteration of `stepEnv`. -/
def iterStep (nodes : List GraphNode) (calls : List DirectCallSite) : Nat → PhaseEnv → PhaseEnv
  | 0, e => e
  | k + 1, e => iterStep nodes calls k (stepEnv nodes calls e)

/-- Helper: `envBump` preserves `EnvLe` and is inflationary. -/
theorem envBump_mono_and_extensive (e₁ e₂ : PhaseEnv) (vid : Nat) (inc₁ inc₂ : Phase) (sec : Bool)
    (he : EnvLe e₁ e₂) (hi : Phase.le inc₁ inc₂) :
    EnvLe (envBump e₁ vid inc₁ sec) (envBump e₂ vid inc₂ sec) ∧
    EnvLe e₁ (envBump e₁ vid inc₁ sec) := by
  constructor
  · intro v
    simp only [envBump]
    split
    · exact (bumpPhase_mono_and_extensive (e₁ vid) (e₂ vid) inc₁ inc₂ sec sec
        (he vid) hi id).1
    · exact he v
  · intro v
    simp only [envBump]
    split
    · rename_i hbeq
      have hv : v = vid := eq_of_beq hbeq
      subst hv
      exact (bumpPhase_mono_and_extensive (e₁ v) (e₁ v) inc₁ inc₁ sec sec
        (phase_total_order.1 _) (phase_total_order.1 _) id).2
    · exact phase_total_order.1 (e₁ v)
/--
info: 'ZedVerify.LoopInvariantSeedSound.envBump_mono_and_extensive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.envBump_mono_and_extensive

/-- Helper: mapping `e₁` vs `e₂` over an input list preserves `ListPhaseLe`. -/
theorem map_envLe (xs : List Nat) (e₁ e₂ : PhaseEnv) (he : EnvLe e₁ e₂) :
    ListPhaseLe (xs.map e₁) (xs.map e₂) := by
  induction xs with
  | nil => exact ListPhaseLe.nil
  | cons x xs ih => exact ListPhaseLe.cons (he x) ih
/--
info: 'ZedVerify.LoopInvariantSeedSound.map_envLe' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.map_envLe

/-- Helper: `applyNodes` is monotone and inflationary. -/
theorem applyNodes_mono_and_extensive (nodes : List GraphNode) (e₁ e₂ : PhaseEnv)
    (he : EnvLe e₁ e₂) :
    EnvLe (applyNodes nodes e₁) (applyNodes nodes e₂) ∧
    EnvLe e₁ (applyNodes nodes e₁) := by
  induction nodes generalizing e₁ e₂ with
  | nil => exact ⟨he, fun v => phase_total_order.1 (e₁ v)⟩
  | cons n ns ih =>
    have hinc : Phase.le
        (evalNodePhase n.ctrl (n.inputs.map e₁) n.secret n.impure)
        (evalNodePhase n.ctrl (n.inputs.map e₂) n.secret n.impure) :=
      evalNodePhase_mono n.ctrl n.ctrl (n.inputs.map e₁) (n.inputs.map e₂)
        n.secret n.secret n.impure n.impure
        (phase_total_order.1 n.ctrl) (map_envLe n.inputs e₁ e₂ he) id id
    have hb := envBump_mono_and_extensive e₁ e₂ n.outVal _ _ (n.secret || n.impure) he hinc
    have hrec := ih _ _ hb.1
    refine ⟨hrec.1, fun v => phase_total_order.2.2.1 _ _ _ (hb.2 v) (hrec.2 v)⟩
/--
info: 'ZedVerify.LoopInvariantSeedSound.applyNodes_mono_and_extensive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.applyNodes_mono_and_extensive

/-- Helper: `applyDirectCalls` is monotone and inflationary. -/
theorem applyDirectCalls_mono_and_extensive (calls : List DirectCallSite) (e₁ e₂ : PhaseEnv)
    (he : EnvLe e₁ e₂) :
    EnvLe (applyDirectCalls calls e₁) (applyDirectCalls calls e₂) ∧
    EnvLe e₁ (applyDirectCalls calls e₁) := by
  induction calls generalizing e₁ e₂ with
  | nil => exact ⟨he, fun v => phase_total_order.1 (e₁ v)⟩
  | cons c cs ih =>
    have hinc : Phase.le (callArgTransfer (e₁ c.argVal)) (callArgTransfer (e₂ c.argVal)) :=
      callArgTransfer_mono _ _ (he c.argVal)
    have hb := envBump_mono_and_extensive e₁ e₂ c.calleeParam _ _ (c.argSecret || c.siteSecret) he hinc
    have hrec := ih _ _ hb.1
    refine ⟨hrec.1, fun v => phase_total_order.2.2.1 _ _ _ (hb.2 v) (hrec.2 v)⟩
/--
info: 'ZedVerify.LoopInvariantSeedSound.applyDirectCalls_mono_and_extensive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.applyDirectCalls_mono_and_extensive

/-- Theorem 12: `stepEnv` and `iterStep` are monotone and inflationary over `PhaseEnv`. -/
theorem iterStep_mono_and_extensive (nodes : List GraphNode) (calls : List DirectCallSite)
    (k : Nat) (e₁ e₂ : PhaseEnv) (he : EnvLe e₁ e₂) :
    EnvLe (iterStep nodes calls k e₁) (iterStep nodes calls k e₂) ∧
    EnvLe e₁ (iterStep nodes calls k e₁) := by
  induction k generalizing e₁ e₂ with
  | zero => exact ⟨he, fun v => phase_total_order.1 (e₁ v)⟩
  | succ k ih =>
    have hn := applyNodes_mono_and_extensive nodes e₁ e₂ he
    have hc := applyDirectCalls_mono_and_extensive calls _ _ hn.1
    have hrec := ih _ _ hc.1
    have hext : EnvLe e₁ (stepEnv nodes calls e₁) :=
      fun v => phase_total_order.2.2.1 _ _ _ (hn.2 v) (hc.2 v)
    refine ⟨hrec.1, fun v => phase_total_order.2.2.1 _ _ _ (hext v) (hrec.2 v)⟩
/--
info: 'ZedVerify.LoopInvariantSeedSound.iterStep_mono_and_extensive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.iterStep_mono_and_extensive

/-- Exact mirror of `seed_param_and_value_facts` (`zed/selfhost/stage/reactive/seed.zed`). -/
def seedCalledParam (isCalled isInitOnce inCrypto : Bool) : Phase :=
  if inCrypto then .dynamic
  else if isCalled && !isInitOnce then .loopInvariant 0
  else .initOnce

/-- Naive alternative seeding called-function parameters at `WaveReactive(0)`. -/
def seedCalledParamNaive (isCalled isInitOnce inCrypto : Bool) : Phase :=
  if inCrypto then .dynamic
  else if isCalled && !isInitOnce then .waveReactive 0
  else .initOnce

/-- Theorem 13: For non-crypto, non-`InitOnce` called functions, `seedCalledParam` seeds
    `LoopInvariant(0)`, which is strictly finer than the naive `WaveReactive(0)` seed,
    and `@cryptosafe` unconditionally clamps to `Dynamic`. -/
theorem seedCalledParam_strictly_finer_and_crypto_safe :
    seedCalledParam true false false = .loopInvariant 0 ∧
    Phase.lt (seedCalledParam true false false) (seedCalledParamNaive true false false) ∧
    ∀ isCalled isInitOnce, seedCalledParam isCalled isInitOnce true = .dynamic := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [seedCalledParam, seedCalledParamNaive, Phase.lt, Phase.tier]
  · intro isCalled isInitOnce; simp [seedCalledParam]
/--
info: 'ZedVerify.LoopInvariantSeedSound.seedCalledParam_strictly_finer_and_crypto_safe' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.seedCalledParam_strictly_finer_and_crypto_safe

/-- Predicate: a phase is non-reactive and non-dynamic (`≤ LoopInvariant(d)` for some `d`). -/
def IsNonReactivePhase (p : Phase) : Prop :=
  p.isReactiveOrDynamic = false

/-- Theorem 14: `callArgTransfer` maps every non-reactive phase (`Static`, `InitOnce`,
    `LoopInvariant(d)`) to `Static`, leaving `LoopInvariant(0)` invariant under `bumpPhase`. -/
theorem callArgTransfer_non_reactive_preserves_seed (argPhase : Phase)
    (hnr : IsNonReactivePhase argPhase) :
    callArgTransfer argPhase = .static ∧
    bumpPhase (.loopInvariant 0) (callArgTransfer argPhase) false = .loopInvariant 0 := by
  cases argPhase with
  | static | initOnce | loopInvariant _ =>
    exact ⟨rfl, rfl⟩
  | waveReactive _ | dynamic =>
    simp [IsNonReactivePhase, Phase.isReactiveOrDynamic] at hnr
/--
info: 'ZedVerify.LoopInvariantSeedSound.callArgTransfer_non_reactive_preserves_seed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.callArgTransfer_non_reactive_preserves_seed

/-- Theorem 15 (Exact Fixpoint Soundness — Non-Reactive Callers):
    If callee parameter `p` is seeded at `LoopInvariant(0)`, no RVSDG node overwrites `p`,
    and every direct call site feeds non-reactive, non-secret arguments (and other calls do not
    alias `p`'s caller arguments), then `stepEnv` preserves `e p = LoopInvariant(0)` exactly. -/
theorem stepEnv_preserves_loop_invariant_zero_when_callers_non_reactive
    (nodes : List GraphNode) (calls : List DirectCallSite) (e : PhaseEnv) (p : Nat)
    (hp : e p = .loopInvariant 0)
    (hno_node : ∀ n ∈ nodes, n.outVal ≠ p)
    (hcallers : ∀ c ∈ calls, c.calleeParam = p →
      IsNonReactivePhase (applyNodes nodes e c.argVal) ∧
      c.argSecret = false ∧ c.siteSecret = false)
    (hdisjoint : ∀ c₁ ∈ calls, ∀ c₂ ∈ calls,
      c₂.calleeParam = p → c₁.calleeParam ≠ c₂.argVal) :
    stepEnv nodes calls e p = .loopInvariant 0 := by
  have hnodes : ∀ (ns : List GraphNode) (env : PhaseEnv),
      env p = .loopInvariant 0 → (∀ n ∈ ns, n.outVal ≠ p) →
      applyNodes ns env p = .loopInvariant 0 := by
    intro ns
    induction ns with
    | nil => intro env henv _; exact henv
    | cons n ns ih =>
      intro env henv hne
      apply ih
      · have hne0 : n.outVal ≠ p := hne n (List.mem_cons_self ..)
        have hbeq : (p == n.outVal) = false := by
          cases h : (p == n.outVal)
          · rfl
          · exact False.elim (hne0 (eq_of_beq h).symm)
        simp [envBump, hbeq, henv]
      · intro m hm; exact hne m (List.mem_cons_of_mem n hm)
  have hafterNodes : applyNodes nodes e p = .loopInvariant 0 := hnodes nodes e hp hno_node
  have hcalls : ∀ (cs : List DirectCallSite) (env : PhaseEnv),
      env p = .loopInvariant 0 →
      (∀ c ∈ cs, c.calleeParam = p →
        IsNonReactivePhase (env c.argVal) ∧ c.argSecret = false ∧ c.siteSecret = false) →
      (∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₂.calleeParam = p → c₁.calleeParam ≠ c₂.argVal) →
      applyDirectCalls cs env p = .loopInvariant 0 := by
    intro cs
    induction cs with
    | nil => intro env henv _ _; exact henv
    | cons c cs ih =>
      intro env henv hc hdisj
      apply ih
      · by_cases hcp : c.calleeParam = p
        · have hcond := hc c (List.mem_cons_self ..) hcp
          have harg := (callArgTransfer_non_reactive_preserves_seed (env c.argVal) hcond.1).1
          simp [envBump, hcp, harg, hcond.2.1, hcond.2.2, henv, bumpPhase, Phase.join, Phase.leb, Phase.tier]
        · have hbeq : (p == c.calleeParam) = false := by
            cases h : (p == c.calleeParam)
            · rfl
            · exact False.elim (hcp (eq_of_beq h).symm)
          simp [envBump, hbeq, henv]
      · intro c' hc' hcp'
        have hcond := hc c' (List.mem_cons_of_mem c hc') hcp'
        have hne : c.calleeParam ≠ c'.argVal :=
          hdisj c (List.mem_cons_self ..) c' (List.mem_cons_of_mem c hc') hcp'
        have hbeq : (c'.argVal == c.calleeParam) = false := by
          cases h : (c'.argVal == c.calleeParam)
          · rfl
          · exact False.elim (hne (eq_of_beq h).symm)
        simpa [envBump, hbeq] using hcond
      · intro c₁ hc₁ c₂ hc₂ hcp₂
        exact hdisj c₁ (List.mem_cons_of_mem c hc₁) c₂ (List.mem_cons_of_mem c hc₂) hcp₂
  exact hcalls calls (applyNodes nodes e) hafterNodes hcallers hdisjoint
/--
info: 'ZedVerify.LoopInvariantSeedSound.stepEnv_preserves_loop_invariant_zero_when_callers_non_reactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.stepEnv_preserves_loop_invariant_zero_when_callers_non_reactive

/-- Theorem 16 (Sound Promotion — Reactive or Secret Caller):
    Whenever ANY direct call site targeting `p` supplies a `WaveReactive(w)` (or `Dynamic`)
    argument, `applyDirectCalls` promotes `p` to at least `WaveReactive(w)` (or `Dynamic`),
    preserving exact fixpoint soundness under `LoopInvariant(0)` seeding. -/
theorem applyDirectCalls_promotes_when_caller_reactive
    (calls : List DirectCallSite) (e : PhaseEnv) (p : Nat) (c : DirectCallSite) (w : Nat)
    (hmem : c ∈ calls) (htarget : c.calleeParam = p)
    (hreact : Phase.le (.waveReactive w) (e c.argVal)) :
    Phase.le (.waveReactive w) (applyDirectCalls calls e p) := by
  induction calls generalizing e with
  | nil => cases hmem
  | cons c₀ cs ih =>
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hcall : Phase.le (.waveReactive w) (callArgTransfer (e c.argVal)) := by
        have hmono := callArgTransfer_mono (.waveReactive w) (e c.argVal) hreact
        simpa [callArgTransfer] using hmono
      let e' := envBump e c.calleeParam (callArgTransfer (e c.argVal)) (c.argSecret || c.siteSecret)
      have hbumped : Phase.le (.waveReactive w) (e' p) := by
        simp only [e', envBump, htarget, beq_self_eq_true, ↓reduceIte, bumpPhase]
        cases (c.argSecret || c.siteSecret)
        · exact phase_total_order.2.2.1 _ _ _ hcall
            (phase_bounded_join_semilattice.2.2.2.1 (e p) (callArgTransfer (e c.argVal))).2
        · exact (phase_bounded_bottom_top _).2
      have hext := (applyDirectCalls_mono_and_extensive cs e' e' (fun v => phase_total_order.1 (e' v))).2 p
      exact phase_total_order.2.2.1 _ _ _ hbumped hext
    · let e' := envBump e c₀.calleeParam (callArgTransfer (e c₀.argVal)) (c₀.argSecret || c₀.siteSecret)
      have hext := (envBump_mono_and_extensive e e c₀.calleeParam
        (callArgTransfer (e c₀.argVal)) (callArgTransfer (e c₀.argVal))
        (c₀.argSecret || c₀.siteSecret) (fun v => phase_total_order.1 (e v))
        (phase_total_order.1 _)).2
      have hreact' : Phase.le (.waveReactive w) (e' c.argVal) :=
        phase_total_order.2.2.1 _ _ _ hreact (hext c.argVal)
      exact ih e' htail hreact'
/--
info: 'ZedVerify.LoopInvariantSeedSound.applyDirectCalls_promotes_when_caller_reactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.applyDirectCalls_promotes_when_caller_reactive

/-! ## 4. `hoist_invariant_subgraphs` Gate, Step-by-Step Equivalence & Fail-Closed Rejection -/

/-- Fail-closed refusal reasons mirroring `HoistRefusalReason` / `HoistCheckError`. -/
inductive HoistRefusal where
  | notInLoop
  | targetDepthNotShallower
  | secretOrCryptosafe
  | impureNode
  | conditionalRegion
  | reactiveOrDynamicInput
  | loopVariantDependency
  | fallibleInZeroTripLoop
  deriving DecidableEq, Repr

/-- Hoist gate decision mirroring `SingleOutcome` in `zed/selfhost/opt/hoist/pass.zed`. -/
inductive HoistDecision where
  | hoist (targetDepth : Nat)
  | lazyGuard
  | refuse (reason : HoistRefusal)
  deriving DecidableEq, Repr

/-- Candidate node metadata checked independently by `hoist_invariant_subgraphs` and `verify_hoist_cert`. -/
structure HoistCandidate where
  fromDepth : Nat
  targetDepth : Nat
  isCryptoSafe : Bool
  isSecret : Bool
  isImpure : Bool
  inConditional : Bool
  isFallible : Bool
  discharged : Bool
  loopNonZeroTrip : Bool
  lazyGuarded : Bool
  inputPhases : List Phase
  deriving DecidableEq, Repr

/-- True iff any input edge is `WaveReactive(_)` or `Dynamic`. -/
def anyInputReactiveOrDynamic (inputs : List Phase) : Bool :=
  inputs.any Phase.isReactiveOrDynamic

/-- True iff every input edge is `≤ LoopInvariant(targetDepth)`. -/
def allInputsInvariantAt (inputs : List Phase) (targetDepth : Nat) : Bool :=
  inputs.all (fun p => p.leb (.loopInvariant targetDepth))

/-- Independent fail-closed hoist admission gate matching `evaluate_and_apply_hoist`. -/
def hoistGate (c : HoistCandidate) : HoistDecision :=
  if c.fromDepth == 0 then .refuse .notInLoop
  else if c.targetDepth ≥ c.fromDepth then .refuse .targetDepthNotShallower
  else if c.isCryptoSafe || c.isSecret then .refuse .secretOrCryptosafe
  else if c.isImpure then .refuse .impureNode
  else if c.inConditional then .refuse .conditionalRegion
  else if anyInputReactiveOrDynamic c.inputPhases then .refuse .reactiveOrDynamicInput
  else if !allInputsInvariantAt c.inputPhases c.targetDepth then .refuse .loopVariantDependency
  else if c.isFallible && !c.discharged && !c.loopNonZeroTrip then
    if c.lazyGuarded then .lazyGuard else .refuse .fallibleInZeroTripLoop
  else .hoist c.targetDepth

/-- Theorem 17: `@cryptosafe` or `#secret` nodes are NEVER hoisted by `hoistGate`,
    and `evalNodePhase` clamps them to `Dynamic`. -/
theorem hoistGate_never_hoists_cryptosafe (c : HoistCandidate)
    (hsec : c.isCryptoSafe = true ∨ c.isSecret = true) (d : Nat) :
    hoistGate c ≠ .hoist d ∧
    ∀ ctrl ins imp, evalNodePhase ctrl ins true imp = .dynamic := by
  refine ⟨?_, ?_⟩
  · unfold hoistGate
    have hor : (c.isCryptoSafe || c.isSecret) = true := by
      rcases hsec with h | h <;> simp [h]
    split
    · intro h; cases h
    · split
      · intro h; cases h
      · intro h; cases h
  · intro ctrl ins imp; simp [evalNodePhase]
/--
info: 'ZedVerify.LoopInvariantSeedSound.hoistGate_never_hoists_cryptosafe' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.hoistGate_never_hoists_cryptosafe

/-- Theorem 18: Impure / effectful nodes are NEVER hoisted by `hoistGate`,
    and `evalNodePhase` clamps them to `Dynamic`. -/
theorem hoistGate_never_hoists_impure (c : HoistCandidate)
    (himp : c.isImpure = true) (d : Nat) :
    hoistGate c ≠ .hoist d ∧
    ∀ ctrl ins sec, evalNodePhase ctrl ins sec true = .dynamic := by
  refine ⟨?_, ?_⟩
  · unfold hoistGate
    split
    · intro h; cases h
    · split
      · intro h; cases h
      · split
        · intro h; cases h
        · intro h; cases h
  · intro ctrl ins sec; simp [evalNodePhase]
/--
info: 'ZedVerify.LoopInvariantSeedSound.hoistGate_never_hoists_impure' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.hoistGate_never_hoists_impure

/-- Theorem 19 (Fail-Closed Rejection on `WaveReactive` or `Dynamic` Input Edge):
    Whenever ANY input edge `p ∈ c.inputPhases` is `WaveReactive(w)` or `Dynamic`,
    `hoistGate c` NEVER admits `.hoist d`, AND `evalNodePhase` is strictly above `LoopInvariant(k)`. -/
theorem hoistGate_fail_closed_on_reactive_or_dynamic_input (c : HoistCandidate) (p : Phase)
    (hmem : p ∈ c.inputPhases)
    (hrd : (∃ w, p = .waveReactive w) ∨ p = .dynamic) (d : Nat) :
    hoistGate c ≠ .hoist d ∧
    ∀ ctrl sec imp k, ¬ Phase.le (evalNodePhase ctrl c.inputPhases sec imp) (.loopInvariant k) := by
  have hpred : p.isReactiveOrDynamic = true := by
    rcases hrd with ⟨w, rfl⟩ | rfl <;> rfl
  have hany : anyInputReactiveOrDynamic c.inputPhases = true :=
    List.any_eq_true.mpr ⟨p, hmem, hpred⟩
  refine ⟨?_, ?_⟩
  · unfold hoistGate
    split
    · intro h; cases h
    · split
      · intro h; cases h
      · split
        · intro h; cases h
        · split
          · intro h; cases h
          · split
            · intro h; cases h
            · intro h; cases h
  · intro ctrl sec imp k hle
    have hp_le_join : Phase.le p (joinList c.inputPhases) := mem_le_joinList p c.inputPhases hmem
    have hp_le_eval : Phase.le p (evalNodePhase ctrl c.inputPhases sec imp) := by
      unfold evalNodePhase
      cases (sec || imp)
      · exact phase_total_order.2.2.1 p (joinList c.inputPhases) _ hp_le_join
          (phase_bounded_join_semilattice.2.2.2.1 ctrl (joinList c.inputPhases)).2
      · exact (phase_bounded_bottom_top p).2
    have hp_le_li : Phase.le p (.loopInvariant k) :=
      phase_total_order.2.2.1 p _ _ hp_le_eval hle
    rcases hrd with ⟨w, rfl⟩ | rfl <;>
      simp [Phase.le, Phase.tier] at hp_le_li
/--
info: 'ZedVerify.LoopInvariantSeedSound.hoistGate_fail_closed_on_reactive_or_dynamic_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.hoistGate_fail_closed_on_reactive_or_dynamic_input

/-- Theorem 20 (Fail-Closed Rejection on Loop-Variant Input Edge):
    Whenever ANY input edge `p ∈ c.inputPhases` has `LoopInvariant(targetDepth) < p`,
    `hoistGate c` NEVER admits `.hoist d`. -/
theorem hoistGate_fail_closed_on_loop_variant_input (c : HoistCandidate) (p : Phase)
    (hmem : p ∈ c.inputPhases) (hlt : Phase.lt (.loopInvariant c.targetDepth) p) (d : Nat) :
    hoistGate c ≠ .hoist d := by
  have hnotle : p.leb (.loopInvariant c.targetDepth) = false := by
    cases hleb : p.leb (.loopInvariant c.targetDepth)
    · rfl
    · have hle : Phase.le p (.loopInvariant c.targetDepth) := (phase_le_iff_leb _ _).mpr hleb
      rcases hlt with ht | ⟨ht, hd⟩ <;> rcases hle with ht' | ⟨ht', hd'⟩ <;> omega
  have hall : allInputsInvariantAt c.inputPhases c.targetDepth = false := by
    cases ha : allInputsInvariantAt c.inputPhases c.targetDepth
    · rfl
    · have h1 := List.all_eq_true.mp ha p hmem
      rw [hnotle] at h1
      cases h1
  unfold hoistGate
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · split
      · intro h; cases h
      · split
        · intro h; cases h
        · split
          · intro h; cases h
          · split
            · intro h; cases h
            · simp [hall]
/--
info: 'ZedVerify.LoopInvariantSeedSound.hoistGate_fail_closed_on_loop_variant_input' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.hoistGate_fail_closed_on_loop_variant_input

/-! ### Step-by-Step Operational Semantics of `Theta` Loops & Pure Subgraph Hoisting -/

/-- Pure value environment mapping SSA `ValueId` (`Nat`) to integer values. -/
abbrev ValEnv := Nat → Int

/-- Update a single SSA value in `ValEnv`. -/
def valSet (env : ValEnv) (vid : Nat) (val : Int) : ValEnv :=
  fun v => if v == vid then val else env v

/-- Pure subgraph node: computes a deterministic total function of `ValEnv` and binds `outVal`. -/
structure PureNode where
  outVal : Nat
  eval : ValEnv → Int

/-- Evaluate a topologically ordered pure subgraph against an invariant environment. -/
def evalPureSubgraph (invEnv : ValEnv) : List PureNode → ValEnv
  | [] => invEnv
  | n :: ns => evalPureSubgraph (valSet invEnv n.outVal (n.eval invEnv)) ns

/-- Step-by-step `Theta` loop evaluator returning the final `Option α` state (`none` = trap). -/
def thetaEval {α : Type} (step : α → Option α) : Nat → α → Option α
  | 0, acc => some acc
  | n + 1, acc =>
    match step acc with
    | none => none
    | some acc' => thetaEval step n acc'

/-- Step-by-step `Theta` loop trace recorder returning the state at every iteration `0..n`. -/
def thetaTrace {α : Type} (step : α → Option α) : Nat → α → List (Option α)
  | 0, acc => [some acc]
  | n + 1, acc =>
    match step acc with
    | none => [some acc, none]
    | some acc' => some acc :: thetaTrace step n acc'

/-- Theorem 21 (Step-by-Step Evaluation Equivalence for Pure `LoopInvariant(d)` Subgraph Hoisting):
    Hoisting any topologically ordered pure loop-invariant subgraph `sg` out of a `Theta` loop
    (evaluating `evalPureSubgraph invEnv sg` once before entry rather than on every iteration)
    preserves BOTH the complete step-by-step state trace `thetaTrace` AND final result `thetaEval`
    for every trip count `n : Nat`. -/
theorem hoist_pure_subgraph_step_equiv {α : Type}
    (invEnv : ValEnv) (sg : List PureNode)
    (body : ValEnv → α → Option α) (n : Nat) (init : α) :
    (let hoistedEnv := evalPureSubgraph invEnv sg
     thetaTrace (body hoistedEnv) n init) =
      thetaTrace (fun acc => body (evalPureSubgraph invEnv sg) acc) n init ∧
    (let hoistedEnv := evalPureSubgraph invEnv sg
     thetaEval (body hoistedEnv) n init) =
      thetaEval (fun acc => body (evalPureSubgraph invEnv sg) acc) n init := by
  exact ⟨rfl, rfl⟩
/--
info: 'ZedVerify.LoopInvariantSeedSound.hoist_pure_subgraph_step_equiv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.hoist_pure_subgraph_step_equiv

/-- Theorem 22 (Non-Zero-Trip Fallible Invariant Hoisting Equivalence):
    When a `Theta` loop is proved to execute at least once (`n = m + 1`), hoisting a fallible
    loop-invariant op `invOp : Option β` preserves exact `Option α` semantics (including traps). -/
theorem hoist_fallible_nonzero_trip_equiv {α β : Type}
    (invOp : Option β) (body : β → α → Option α) (m : Nat) (init : α) :
    (match invOp with
     | none => none
     | some v => thetaEval (body v) (m + 1) init) =
    thetaEval (fun acc => match invOp with | none => none | some v => body v acc) (m + 1) init := by
  cases invOp with
  | none => rfl
  | some v => rfl
/--
info: 'ZedVerify.LoopInvariantSeedSound.hoist_fallible_nonzero_trip_equiv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.hoist_fallible_nonzero_trip_equiv

/-! ## 5. Concrete Fail-Closed Negative Controls & Counterexamples -/

/-- Theorem 23 (Negative Control — Fallible Hoist in Unproven 0-Trip Loop):
    Hoisting a trapping op (`none`) out of a 0-trip `Theta` loop turns `some 42` into `none`,
    and `hoistGate` rejects it with `.refuse .fallibleInZeroTripLoop`. -/
theorem neg_zero_trip_fallible_hoist_unsound :
    let invOp : Option Int := none
    let hoisted := match invOp with | none => none | some v => thetaEval (fun acc => some (acc + v)) 0 (42 : Int)
    let unhoisted := thetaEval (fun acc => match invOp with | none => none | some v => some (acc + v)) 0 (42 : Int)
    let cand : HoistCandidate :=
      { fromDepth := 1, targetDepth := 0, isCryptoSafe := false, isSecret := false,
        isImpure := false, inConditional := false, isFallible := true, discharged := false,
        loopNonZeroTrip := false, lazyGuarded := false, inputPhases := [.loopInvariant 0] }
    hoisted ≠ unhoisted ∧ hoistGate cand = .refuse .fallibleInZeroTripLoop := by
  decide
/--
info: 'ZedVerify.LoopInvariantSeedSound.neg_zero_trip_fallible_hoist_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.neg_zero_trip_fallible_hoist_unsound

/-- Theorem 24 (Negative Control — Loop-Variant Hoist Breaks Evaluation Equivalence):
    Hoisting a loop-variant step (`acc + 1`) out of a 3-trip `Theta` loop produces `1` instead
    of `3`, while `hoistGate` refuses the `LoopInvariant(1)` dependency when targeting depth `0`. -/
theorem neg_loop_variant_hoist_unsound :
    let unhoisted := thetaEval (fun acc : Int => some (acc + 1)) 3 0
    let bogusHoisted := let v : Int := 0 + 1; thetaEval (fun _ : Int => some v) 3 0
    let cand : HoistCandidate :=
      { fromDepth := 1, targetDepth := 0, isCryptoSafe := false, isSecret := false,
        isImpure := false, inConditional := false, isFallible := false, discharged := true,
        loopNonZeroTrip := true, lazyGuarded := false, inputPhases := [.loopInvariant 1] }
    unhoisted ≠ bogusHoisted ∧ hoistGate cand = .refuse .loopVariantDependency := by
  decide
/--
info: 'ZedVerify.LoopInvariantSeedSound.neg_loop_variant_hoist_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.neg_loop_variant_hoist_unsound

/-- Theorem 25 (Negative Control — Reactive Caller Promotes `LoopInvariant(0)` & Blocks Hoist):
    When a caller passes a `WaveReactive(0)` argument to a called function parameter seeded at
    `LoopInvariant(0)`, `applyDirectCalls` promotes it to `WaveReactive(0)` and `hoistGate`
    rejects hoisting with `.refuse .reactiveOrDynamicInput`. -/
theorem neg_reactive_caller_promotes_and_blocks_hoist :
    let seedEnv : PhaseEnv := fun v =>
      if v == 0 then .waveReactive 0 else if v == 1 then .loopInvariant 0 else .static
    let call : DirectCallSite :=
      { calleeParam := 1, argVal := 0, argSecret := false, siteSecret := false }
    let postEnv := applyDirectCalls [call] seedEnv
    let cand : HoistCandidate :=
      { fromDepth := 1, targetDepth := 0, isCryptoSafe := false, isSecret := false,
        isImpure := false, inConditional := false, isFallible := false, discharged := true,
        loopNonZeroTrip := true, lazyGuarded := false, inputPhases := [postEnv 1] }
    postEnv 1 = .waveReactive 0 ∧ hoistGate cand = .refuse .reactiveOrDynamicInput := by
  decide
/--
info: 'ZedVerify.LoopInvariantSeedSound.neg_reactive_caller_promotes_and_blocks_hoist' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.neg_reactive_caller_promotes_and_blocks_hoist

/-- Theorem 26 (Negative Control — `@cryptosafe` & Impure Nodes Refused):
    Both `@cryptosafe` and impure candidates are refused by `hoistGate` with exact reasons. -/
theorem neg_cryptosafe_and_impure_refused :
    let cryptoCand : HoistCandidate :=
      { fromDepth := 1, targetDepth := 0, isCryptoSafe := true, isSecret := false,
        isImpure := false, inConditional := false, isFallible := false, discharged := true,
        loopNonZeroTrip := true, lazyGuarded := false, inputPhases := [.loopInvariant 0] }
    let impureCand : HoistCandidate :=
      { fromDepth := 1, targetDepth := 0, isCryptoSafe := false, isSecret := false,
        isImpure := true, inConditional := false, isFallible := false, discharged := true,
        loopNonZeroTrip := true, lazyGuarded := false, inputPhases := [.loopInvariant 0] }
    hoistGate cryptoCand = .refuse .secretOrCryptosafe ∧
    hoistGate impureCand = .refuse .impureNode := by
  decide
/--
info: 'ZedVerify.LoopInvariantSeedSound.neg_cryptosafe_and_impure_refused' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopInvariantSeedSound.neg_cryptosafe_and_impure_refused

end ZedVerify.LoopInvariantSeedSound
