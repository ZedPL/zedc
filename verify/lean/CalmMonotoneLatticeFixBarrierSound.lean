/-
  Wave w86 — Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w86_lean_11_calm_monotone_fix`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CalmMonotoneLatticeFixBarrierSound.lean

  CALM Theorem Barrier Elimination Inside Proved-Monotone Join-Semilattice
  Fixpoints with Finite-Height Witness:
    1. Bounded Join-Semilattice (`BoundedJoinSemilattice`) and algebraic laws
       (commutativity, associativity, idempotence, monotonicity, LUB equivalence)
       plus Finite-Height Rank Witness (`FiniteHeightWitness`).
    2. Monotone operators, inflationary steps, Kleene iteration (`iter`),
       finite-height ascending-chain stabilization (`finite_height_stabilizes`),
       and exact finite-height Kleene Least Fixpoint convergence
       (`kleene_lfp_at_maxHeight`, `lfp_unique`).
    3. Parallel / Distributed Fixpoint Loop IR (`FixpointLoopIR`), Synchronous
       Bulk-Synchronous-Parallel (BSP) barrier semantics (`syncRound`), and
       Barrier-Free Asynchronous / Chaotic Execution Semantics (`ValidAsyncStep`,
       `ValidAsyncTrace`, `IsFairTrace`) permitting arbitrary rule interleaving,
       message duplication, and stale monotonic snapshot reads.
    4. Core CALM Barrier-Elimination Soundness Theorems:
       - Synchronous BSP convergence & common pre-fixpoint optimality
       - Asynchronous safety / never-overshoot (`async_safety_le_sync_lfp`)
       - Asynchronous trace monotonicity & finite strict-step bound
       - Fair asynchronous progress (`fair_async_reaches_sync_iter`)
       - Full CALM Confluence & Eventual Convergence (`calm_barrier_elim_confluence`)
       - Strong Eventual Consistency across arbitrary fair schedules
         (`calm_strong_eventual_consistency`)
       - Quiescence stability at fixpoint (`async_quiescent_at_prefixpoint`)
    5. Compiler Barrier-Elimination Pass (`elimBarriersIR`) and Concrete
       Finite-Height Lattice Instantiations (`bitVecLattice n`, `boundedNatLattice H`).
    6. Master Soundness Theorem
       (`calm_monotone_lattice_fixpoint_barrier_elimination_sound`).
    7. Five Concrete Negative-Control Counterexample / Refutation Theorems:
       (1) Non-monotone negation breaks CALM confluence without barriers,
       (2) Infinite-height lattice lacks finite-step convergence,
       (3) Unfair starvation misses the synchronous least fixpoint,
       (4) Overwrite merge (non-join) breaks schedule invariance,
       (5) Forged finite-height witness below true chain height is impossible.
    8. Zero-Trust Kernel `#print axioms` verification.

  Zero external dependencies (pure Lean 4 `Init` only).
  Zero trust assumptions: zero `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `extern`, `partial`, `native_decide`.
  Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.CalmMonotoneLatticeFixBarrierSound

/-! ============================================================================
    SECTION 1: BOUNDED JOIN-SEMILATTICE & FINITE-HEIGHT RANK WITNESS
    ============================================================================ -/

/-- A bounded join-semilattice `(L, ≤, ⊥, ⊔)` with explicit order and least upper bound laws. -/
structure BoundedJoinSemilattice (L : Type) where
  le            : L → L → Prop
  bot           : L
  join          : L → L → L
  le_refl       : ∀ x, le x x
  le_trans      : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm   : ∀ {x y}, le x y → le y x → x = y
  bot_le        : ∀ x, le bot x
  le_join_left  : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_lub      : ∀ {x y z}, le x z → le y z → le (join x y) z

/-- A finite-height rank witness for a bounded join-semilattice:
    every strictly ascending step strictly increases `rank`, which is bounded by `maxHeight`. -/
structure FiniteHeightWitness (L : Type) (S : BoundedJoinSemilattice L) where
  maxHeight        : Nat
  rank             : L → Nat
  rank_le_max      : ∀ x, rank x ≤ maxHeight
  rank_strict_mono : ∀ {x y}, S.le x y → x ≠ y → rank x < rank y

section SemilatticeLaws

variable {L : Type} (S : BoundedJoinSemilattice L)

theorem join_comm (x y : L) : S.join x y = S.join y x :=
  S.le_antisymm
    (S.join_lub (S.le_join_right y x) (S.le_join_left y x))
    (S.join_lub (S.le_join_right x y) (S.le_join_left x y))

theorem join_assoc (x y z : L) : S.join (S.join x y) z = S.join x (S.join y z) := by
  apply S.le_antisymm
  · apply S.join_lub
    · apply S.join_lub
      · exact S.le_join_left x (S.join y z)
      · exact S.le_trans (S.le_join_left y z) (S.le_join_right x (S.join y z))
    · exact S.le_trans (S.le_join_right y z) (S.le_join_right x (S.join y z))
  · apply S.join_lub
    · exact S.le_trans (S.le_join_left x y) (S.le_join_left (S.join x y) z)
    · apply S.join_lub
      · exact S.le_trans (S.le_join_right x y) (S.le_join_left (S.join x y) z)
      · exact S.le_join_right (S.join x y) z

theorem join_idem (x : L) : S.join x x = x :=
  S.le_antisymm (S.join_lub (S.le_refl x) (S.le_refl x)) (S.le_join_left x x)

theorem join_bot_left (x : L) : S.join S.bot x = x :=
  S.le_antisymm (S.join_lub (S.bot_le x) (S.le_refl x)) (S.le_join_right S.bot x)

theorem join_bot_right (x : L) : S.join x S.bot = x :=
  S.le_antisymm (S.join_lub (S.le_refl x) (S.bot_le x)) (S.le_join_left x S.bot)

theorem join_eq_right_of_le {x y : L} (h : S.le x y) : S.join x y = y :=
  S.le_antisymm (S.join_lub h (S.le_refl y)) (S.le_join_right x y)

theorem join_eq_left_of_le {x y : L} (h : S.le y x) : S.join x y = x :=
  S.le_antisymm (S.join_lub (S.le_refl x) h) (S.le_join_left x y)

theorem join_mono {x₁ x₂ y₁ y₂ : L} (hx : S.le x₁ x₂) (hy : S.le y₁ y₂) :
    S.le (S.join x₁ y₁) (S.join x₂ y₂) :=
  S.join_lub
    (S.le_trans hx (S.le_join_left x₂ y₂))
    (S.le_trans hy (S.le_join_right x₂ y₂))

theorem join_le_iff {x y z : L} : S.le (S.join x y) z ↔ S.le x z ∧ S.le y z :=
  ⟨fun h => ⟨S.le_trans (S.le_join_left x y) h, S.le_trans (S.le_join_right x y) h⟩,
   fun ⟨hx, hy⟩ => S.join_lub hx hy⟩

/-- Finite join of a base state `base` with `f 0, ..., f (m - 1)`. -/
def foldJoin : {m : Nat} → L → (Fin m → L) → L
  | 0, base, _ => base
  | _ + 1, base, f =>
      S.join (foldJoin base (fun i => f i.castSucc)) (f (Fin.last _))

theorem le_foldJoin_base : ∀ {m : Nat} (base : L) (f : Fin m → L),
    S.le base (foldJoin S base f)
  | 0, base, _ => S.le_refl base
  | _ + 1, base, f =>
      S.le_trans (le_foldJoin_base base (fun i => f i.castSucc))
        (S.le_join_left _ _)

theorem le_foldJoin_elem : ∀ {m : Nat} (base : L) (f : Fin m → L) (i : Fin m),
    S.le (f i) (foldJoin S base f)
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, base, f, i => by
      refine Fin.lastCases ?_ ?_ i
      · exact S.le_join_right _ _
      · intro j
        exact S.le_trans (le_foldJoin_elem base (fun k => f k.castSucc) j)
          (S.le_join_left _ _)

theorem foldJoin_lub : ∀ {m : Nat} {base z : L} {f : Fin m → L},
    S.le base z → (∀ i : Fin m, S.le (f i) z) → S.le (foldJoin S base f) z
  | 0, _, _, _, hbase, _ => hbase
  | _ + 1, _, _, _, hbase, hf =>
      S.join_lub
        (foldJoin_lub hbase (fun j => hf j.castSucc))
        (hf (Fin.last _))

theorem foldJoin_mono : ∀ {m : Nat} {b₁ b₂ : L} {f₁ f₂ : Fin m → L},
    S.le b₁ b₂ → (∀ i : Fin m, S.le (f₁ i) (f₂ i)) →
    S.le (foldJoin S b₁ f₁) (foldJoin S b₂ f₂)
  | 0, _, _, _, _, hb, _ => hb
  | _ + 1, _, _, _, _, hb, hf =>
      join_mono S
        (foldJoin_mono hb (fun j => hf j.castSucc))
        (hf (Fin.last _))

end SemilatticeLaws

/-! ============================================================================
    SECTION 2: MONOTONE OPERATORS & FINITE-HEIGHT KLEENE LEAST FIXPOINT
    ============================================================================ -/

/-- Order-preserving (monotone) operator on a bounded join-semilattice. -/
def IsMonotone {L : Type} (S : BoundedJoinSemilattice L) (f : L → L) : Prop :=
  ∀ {x y}, S.le x y → S.le (f x) (f y)

/-- Inflationary (extensive) operator: `x ≤ f x`. -/
def IsInflationary {L : Type} (S : BoundedJoinSemilattice L) (f : L → L) : Prop :=
  ∀ x, S.le x (f x)

/-- Exact fixpoint predicate `f x = x`. -/
def IsFixpoint {L : Type} (f : L → L) (x : L) : Prop :=
  f x = x

/-- Pre-fixpoint predicate `f x ≤ x`. -/
def IsPreFixpoint {L : Type} (S : BoundedJoinSemilattice L) (f : L → L) (x : L) : Prop :=
  S.le (f x) x

/-- Least fixpoint predicate (and least pre-fixpoint in Tarski/Kleene sense). -/
def IsLeastFixpoint {L : Type} (S : BoundedJoinSemilattice L) (f : L → L) (x : L) : Prop :=
  IsFixpoint f x ∧ ∀ y, IsPreFixpoint S f y → S.le x y

/-- `k`-fold Kleene iteration of `f` starting from `x`. -/
def iter {L : Type} (f : L → L) : Nat → L → L
  | 0, x => x
  | k + 1, x => f (iter f k x)

section KleeneFixpoint

variable {L : Type} {S : BoundedJoinSemilattice L}

theorem iter_mono_arg {f : L → L} (hf : IsMonotone S f) {x y : L} (hxy : S.le x y) :
    ∀ k, S.le (iter f k x) (iter f k y)
  | 0 => hxy
  | k + 1 => hf (iter_mono_arg hf hxy k)

theorem iter_bot_ascending {f : L → L} (hf : IsMonotone S f) :
    ∀ k, S.le (iter f k S.bot) (iter f (k + 1) S.bot)
  | 0 => S.bot_le (f S.bot)
  | k + 1 => hf (iter_bot_ascending hf k)

theorem iter_bot_mono_step {f : L → L} (hf : IsMonotone S f) :
    ∀ {k₁ k₂}, k₁ ≤ k₂ → S.le (iter f k₁ S.bot) (iter f k₂ S.bot)
  | k₁, k₂, hle => by
      induction hle with
      | refl => exact S.le_refl _
      | step _ ih => exact S.le_trans ih (iter_bot_ascending hf _)

theorem iter_fixpoint_stable {f : L → L} {x : L} (hfix : f x = x) :
    ∀ k, iter f k x = x
  | 0 => rfl
  | k + 1 => by simp [iter, iter_fixpoint_stable hfix k, hfix]

theorem iter_add {f : L → L} (x : L) : ∀ a b, iter f (a + b) x = iter f b (iter f a x)
  | _, 0 => rfl
  | a, b + 1 => by
      show iter f ((a + b) + 1) x = f (iter f b (iter f a x))
      simp [iter, iter_add x a b]

theorem iter_bot_le_prefixpoint {f : L → L} (hf : IsMonotone S f) {y : L}
    (hy : IsPreFixpoint S f y) : ∀ k, S.le (iter f k S.bot) y
  | 0 => S.bot_le y
  | k + 1 => S.le_trans (hf (iter_bot_le_prefixpoint hf hy k)) hy

/-- If an ascending chain takes `m` consecutive strict steps starting at `0`,
    then `W.rank (c m) ≥ W.rank (c 0) + m`. -/
theorem rank_ge_of_strict_chain (W : FiniteHeightWitness L S) (c : Nat → L)
    (hasc : ∀ i, S.le (c i) (c (i + 1))) :
    ∀ m, (∀ i, i < m → c i ≠ c (i + 1)) → W.rank (c 0) + m ≤ W.rank (c m)
  | 0, _ => Nat.le_refl _
  | m + 1, hstrict => by
      have ih : W.rank (c 0) + m ≤ W.rank (c m) :=
        rank_ge_of_strict_chain W c hasc m (fun i hi => hstrict i (Nat.lt_succ_of_lt hi))
      have hlt : W.rank (c m) < W.rank (c (m + 1)) :=
        W.rank_strict_mono (hasc m) (hstrict m (Nat.lt_succ_self m))
      omega

/-- **Finite-Height Ascending Chain Stabilization**:
    Every ascending chain `c` in a lattice with finite-height witness `W`
    must hit a plateau `c k = c (k + 1)` at some index `k ≤ W.maxHeight`. -/
theorem finite_height_stabilizes (W : FiniteHeightWitness L S) (c : Nat → L)
    (hasc : ∀ i, S.le (c i) (c (i + 1))) :
    ∃ k, k ≤ W.maxHeight ∧ c k = c (k + 1) := by
  refine Classical.byContradiction fun hno => ?_
  have hstrict : ∀ i, i < W.maxHeight + 1 → c i ≠ c (i + 1) := by
    intro i hi heq
    exact hno ⟨i, Nat.lt_succ_iff.mp hi, heq⟩
  have hge := rank_ge_of_strict_chain W c hasc (W.maxHeight + 1) hstrict
  have hle := W.rank_le_max (c (W.maxHeight + 1))
  omega

/-- Once `iter f k ⊥ = iter f (k + 1) ⊥`, all subsequent iterations remain equal to `iter f k ⊥`. -/
theorem iter_stable_from_plateau {f : L → L} {k : Nat}
    (hplat : iter f k S.bot = iter f (k + 1) S.bot) :
    ∀ d, iter f (k + d) S.bot = iter f k S.bot
  | 0 => rfl
  | d + 1 => by
      have ih := iter_stable_from_plateau hplat d
      show f (iter f (k + d) S.bot) = iter f k S.bot
      rw [ih]
      exact hplat.symm

/-- **Finite-Height Kleene Least Fixpoint Theorem**:
    For any monotone operator `f` on `(S, W)`, `iter f W.maxHeight S.bot` is the
    unique least fixpoint (and least pre-fixpoint) of `f`, and all iterations
    at or beyond `W.maxHeight` equal it. -/
theorem kleene_lfp_at_maxHeight (W : FiniteHeightWitness L S) {f : L → L}
    (hf : IsMonotone S f) :
    IsLeastFixpoint S f (iter f W.maxHeight S.bot) ∧
    (∀ k, W.maxHeight ≤ k → iter f k S.bot = iter f W.maxHeight S.bot) := by
  obtain ⟨k₀, hk₀_le, hplat⟩ :=
    finite_height_stabilizes W (fun n => iter f n S.bot) (iter_bot_ascending hf)
  have hge_k₀ : ∀ k, k₀ ≤ k → iter f k S.bot = iter f k₀ S.bot := by
    intro k hk
    have hEq : k = k₀ + (k - k₀) := (Nat.add_sub_cancel' hk).symm
    rw [hEq]
    exact iter_stable_from_plateau hplat (k - k₀)
  have hH_eq : iter f W.maxHeight S.bot = iter f k₀ S.bot := hge_k₀ W.maxHeight hk₀_le
  have hfix : f (iter f W.maxHeight S.bot) = iter f W.maxHeight S.bot := by
    have hsucc : iter f (W.maxHeight + 1) S.bot = iter f k₀ S.bot :=
      hge_k₀ (W.maxHeight + 1) (Nat.le_succ_of_le hk₀_le)
    show iter f (W.maxHeight + 1) S.bot = iter f W.maxHeight S.bot
    rw [hsucc, hH_eq]
  refine ⟨⟨hfix, fun y hy => iter_bot_le_prefixpoint hf hy W.maxHeight⟩, ?_⟩
  intro k hk
  rw [hge_k₀ k (Nat.le_trans hk₀_le hk), hH_eq]

theorem lfp_unique {f : L → L} {x y : L}
    (hx : IsLeastFixpoint S f x) (hy : IsLeastFixpoint S f y) : x = y := by
  apply S.le_antisymm
  · apply hx.2 y
    unfold IsPreFixpoint
    rw [hy.1]
    exact S.le_refl y
  · apply hy.2 x
    unfold IsPreFixpoint
    rw [hx.1]
    exact S.le_refl x

end KleeneFixpoint

/-! ============================================================================
    SECTION 3: FIXPOINT LOOP IR, BSP BARRIER SEMANTICS & BARRIER-FREE ASYNC
    ============================================================================ -/

/-- Synchronization mode of a parallel/distributed fixpoint loop in Zed IR. -/
inductive SyncMode where
  | barrierPerRound : SyncMode   -- Explicit BSP global barrier after every round
  | calmBarrierFree : SyncMode   -- CALM barrier-eliminated chaotic/async execution
  deriving DecidableEq, Repr

/-- Compiler IR descriptor for an `m`-rule fixpoint loop over lattice `L`. -/
structure FixpointLoopIR (L : Type) (m : Nat) where
  rules       : Fin m → (L → L)
  mode        : SyncMode
  monoWitness : Bool             -- Static monotonicity certification flag
  heightBound : Nat              -- Static finite-height witness bound `H`

/-- CALM compiler pass: eliminates global barriers inside a fixpoint loop ONLY when
    monotonicity has been statically certified (`monoWitness = true`). -/
def elimBarriersIR {L : Type} {m : Nat} (ir : FixpointLoopIR L m) : FixpointLoopIR L m :=
  if ir.monoWitness then
    { ir with mode := .calmBarrierFree }
  else
    ir

/-- A verified monotone fixpoint program carrying its semantic lattice,
    finite-height witness, and formal monotonicity proof for every rule. -/
structure VerifiedMonotoneFixProg (L : Type) (m : Nat) where
  S     : BoundedJoinSemilattice L
  W     : FiniteHeightWitness L S
  ir    : FixpointLoopIR L m
  hflag : ir.monoWitness = true
  hH    : ir.heightBound = W.maxHeight
  hmono : ∀ i : Fin m, IsMonotone S (ir.rules i)

/-- **Synchronous BSP Round Operator**:
    All `m` rules evaluate on the exact same barrier-synchronized state `s`,
    and their results are joined together with `s` before the next barrier. -/
def syncRound {L : Type} (S : BoundedJoinSemilattice L) {m : Nat}
    (rules : Fin m → (L → L)) (s : L) : L :=
  foldJoin S s (fun i => rules i s)

/-- Synchronous BSP least fixpoint after `W.maxHeight` barrier-synchronized rounds. -/
def syncLfp {L : Type} (S : BoundedJoinSemilattice L) (W : FiniteHeightWitness L S)
    {m : Nat} (rules : Fin m → (L → L)) : L :=
  iter (syncRound S rules) W.maxHeight S.bot

/-- An asynchronous barrier-free worker event:
    worker `ruleIdx` fires using a potentially stale monotonic snapshot `staleState`. -/
structure AsyncEvent (L : Type) (m : Nat) where
  ruleIdx    : Fin m
  staleState : L

/-- Single asynchronous barrier-free transition from `s` to `s'`:
    either a stutter (`s' = s`, e.g., idle/dropped message) or a worker firing
    rule `ev.ruleIdx` on ANY monotonic stale snapshot `ev.staleState ≤ s`
    and merging its output via lattice join `s ⊔ rules i ev.staleState`. -/
def ValidAsyncStep {L : Type} (S : BoundedJoinSemilattice L) {m : Nat}
    (rules : Fin m → (L → L)) (s s' : L) : Prop :=
  s' = s ∨
  ∃ ev : AsyncEvent L m,
    S.le ev.staleState s ∧ s' = S.join s (rules ev.ruleIdx ev.staleState)

/-- A barrier-free asynchronous execution trace starting from `⊥`. -/
structure ValidAsyncTrace {L : Type} (S : BoundedJoinSemilattice L) {m : Nat}
    (rules : Fin m → (L → L)) where
  state  : Nat → L
  hinit  : state 0 = S.bot
  hstep  : ∀ t, ValidAsyncStep S rules (state t) (state (t + 1))

/-- **Weak Fairness (Eventual Delivery without Global Barriers)**:
    From any time `t` and for every worker rule `i`, there is a later time `t' ≥ t`
    at which rule `i` fires using a snapshot `s_stale` that is at least `tr.state t`
    (arbitrary finite message delay, reordering, and duplication are all allowed). -/
def IsFairTrace {L : Type} {S : BoundedJoinSemilattice L} {m : Nat}
    {rules : Fin m → (L → L)} (tr : ValidAsyncTrace S rules) : Prop :=
  ∀ (t : Nat) (i : Fin m),
    ∃ t' : Nat, ∃ s_stale : L,
      t ≤ t' ∧
      S.le (tr.state t) s_stale ∧
      S.le s_stale (tr.state t') ∧
      tr.state (t' + 1) = S.join (tr.state t') (rules i s_stale)

/-- Count of strict progress transitions `tr.state i ≠ tr.state (i + 1)` in `[0, n)`. -/
def strictSteps {L : Type} [DecidableEq L] (c : Nat → L) : Nat → Nat
  | 0 => 0
  | n + 1 => strictSteps c n + if c n ≠ c (n + 1) then 1 else 0

/-! ============================================================================
    SECTION 4: CORE CALM BARRIER-ELIMINATION SOUNDNESS THEOREMS
    ============================================================================ -/

section CalmSoundness

variable {L : Type} {S : BoundedJoinSemilattice L} {m : Nat}
variable {rules : Fin m → (L → L)}

theorem syncRound_inflationary (s : L) : S.le s (syncRound S rules s) :=
  le_foldJoin_base S s (fun i => rules i s)

theorem syncRound_monotone (hmono : ∀ i : Fin m, IsMonotone S (rules i)) :
    IsMonotone S (syncRound S rules) := by
  intro x y hxy
  exact foldJoin_mono S hxy (fun i => hmono i hxy)

/-- Every rule is bounded by `syncRound`: `rules i s ≤ syncRound S rules s`. -/
theorem rule_le_syncRound (s : L) (i : Fin m) :
    S.le (rules i s) (syncRound S rules s) :=
  le_foldJoin_elem S s (fun j => rules j s) i

/-- **Synchronous BSP Fixpoint Theorem**:
    `syncLfp S W rules` is the unique least fixpoint of `syncRound S rules`,
    is a common pre-fixpoint of every individual rule `rules i`,
    and is the least such common pre-fixpoint. -/
theorem sync_lfp_characterization (W : FiniteHeightWitness L S)
    (hmono : ∀ i : Fin m, IsMonotone S (rules i)) :
    let lfp := syncLfp S W rules
    IsLeastFixpoint S (syncRound S rules) lfp ∧
    (∀ i : Fin m, S.le (rules i lfp) lfp) ∧
    (∀ y, (∀ i : Fin m, S.le (rules i y) y) → S.le lfp y) ∧
    (∀ k, W.maxHeight ≤ k → iter (syncRound S rules) k S.bot = lfp) := by
  have hsyncMono : IsMonotone S (syncRound S rules) := syncRound_monotone hmono
  obtain ⟨hlfp, hconv⟩ := kleene_lfp_at_maxHeight W hsyncMono
  refine ⟨hlfp, ?_, ?_, hconv⟩
  · intro i
    have h1 := rule_le_syncRound (S := S) (rules := rules) (syncLfp S W rules) i
    unfold syncLfp at h1 ⊢
    rw [hlfp.1] at h1
    exact h1
  · intro y hy
    apply hlfp.2 y
    exact foldJoin_lub S (S.le_refl y) hy

/-- **Asynchronous Trace Monotonicity**:
    Every barrier-free valid async trace is monotonically non-decreasing in time. -/
theorem async_step_le {s s' : L} (h : ValidAsyncStep S rules s s') : S.le s s' := by
  rcases h with heq | ⟨ev, _, heq⟩
  · rw [heq]; exact S.le_refl s
  · rw [heq]; exact S.le_join_left s (rules ev.ruleIdx ev.staleState)

theorem async_trace_monotone (tr : ValidAsyncTrace S rules) :
    ∀ {t₁ t₂}, t₁ ≤ t₂ → S.le (tr.state t₁) (tr.state t₂) := by
  intro t₁ t₂ hle
  induction hle with
  | refl => exact S.le_refl _
  | step _ ih => exact S.le_trans ih (async_step_le (tr.hstep _))

/-- **CALM Safety / Never-Overshoot Invariant**:
    Under ANY barrier-free asynchronous trace (regardless of scheduling, reordering,
    stale snapshot reads, duplication, or even unfairness), the state NEVER exceeds
    any common pre-fixpoint `y` of `rules` — and in particular NEVER exceeds `syncLfp`. -/
theorem async_safety_le_prefixpoint (hmono : ∀ i : Fin m, IsMonotone S (rules i))
    (tr : ValidAsyncTrace S rules) {y : L} (hy : ∀ i : Fin m, S.le (rules i y) y) :
    ∀ t, S.le (tr.state t) y
  | 0 => by rw [tr.hinit]; exact S.bot_le y
  | t + 1 => by
      have ih := async_safety_le_prefixpoint hmono tr hy t
      rcases tr.hstep t with heq | ⟨ev, hstale, heq⟩
      · rw [heq]; exact ih
      · rw [heq]
        apply S.join_lub ih
        have h1 : S.le ev.staleState y := S.le_trans hstale ih
        exact S.le_trans (hmono ev.ruleIdx h1) (hy ev.ruleIdx)

theorem async_safety_le_sync_lfp (W : FiniteHeightWitness L S)
    (hmono : ∀ i : Fin m, IsMonotone S (rules i))
    (tr : ValidAsyncTrace S rules) :
    ∀ t, S.le (tr.state t) (syncLfp S W rules) := by
  have hchar := sync_lfp_characterization W hmono
  exact async_safety_le_prefixpoint hmono tr hchar.2.1

/-- Helper: given a bound `P i t` that is upward-closed in `t` for every `i : Fin m`,
    there is a single time `T` satisfying `P i T` simultaneously for all `i : Fin m`. -/
theorem exists_uniform_time :
    ∀ {n : Nat} (P : Fin n → Nat → Prop),
      (∀ i t₁ t₂, t₁ ≤ t₂ → P i t₁ → P i t₂) →
      (∀ i, ∃ t, P i t) →
      ∃ T, ∀ i, P i T
  | 0, _, _, _ => ⟨0, fun i => Fin.elim0 i⟩
  | n + 1, P, hup, hex => by
      obtain ⟨T₁, hT₁⟩ := exists_uniform_time (n := n)
        (fun j t => P j.castSucc t)
        (fun j t₁ t₂ hle hp => hup j.castSucc t₁ t₂ hle hp)
        (fun j => hex j.castSucc)
      obtain ⟨T₂, hT₂⟩ := hex (Fin.last n)
      refine ⟨max T₁ T₂, fun i => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · exact hup (Fin.last n) T₂ (max T₁ T₂) (Nat.le_max_right T₁ T₂) hT₂
      · intro j
        exact hup j.castSucc T₁ (max T₁ T₂) (Nat.le_max_left T₁ T₂) (hT₁ j)

/-- **Fair Asynchronous Progress Theorem**:
    For every synchronous BSP round `k`, any fair barrier-free asynchronous trace
    eventually overtakes `iter (syncRound S rules) k S.bot`. -/
theorem fair_async_reaches_sync_iter (hmono : ∀ i : Fin m, IsMonotone S (rules i))
    (tr : ValidAsyncTrace S rules) (hfair : IsFairTrace tr) :
    ∀ k, ∃ t, S.le (iter (syncRound S rules) k S.bot) (tr.state t)
  | 0 => ⟨0, S.bot_le (tr.state 0)⟩
  | k + 1 => by
      obtain ⟨t_k, htk⟩ := fair_async_reaches_sync_iter hmono tr hfair k
      let s_k := iter (syncRound S rules) k S.bot
      have hperRule : ∀ i : Fin m, ∃ t, t_k ≤ t ∧ S.le (rules i s_k) (tr.state t) := by
        intro i
        obtain ⟨t', s_stale, hle_t, hstale_ge, _, hstep_eq⟩ := hfair t_k i
        refine ⟨t' + 1, Nat.le_succ_of_le hle_t, ?_⟩
        rw [hstep_eq]
        have hsk_le_stale : S.le s_k s_stale := S.le_trans htk hstale_ge
        exact S.le_trans (hmono i hsk_le_stale) (S.le_join_right (tr.state t') _)
      obtain ⟨T, hT⟩ := exists_uniform_time
        (P := fun i t => t_k ≤ t ∧ S.le (rules i s_k) (tr.state t))
        (fun i t₁ t₂ hle ⟨htk₁, hrule₁⟩ =>
          ⟨Nat.le_trans htk₁ hle, S.le_trans hrule₁ (async_trace_monotone tr hle)⟩)
        hperRule
      refine ⟨max t_k T, ?_⟩
      show S.le (foldJoin S s_k (fun i => rules i s_k)) (tr.state (max t_k T))
      apply foldJoin_lub S
      · exact S.le_trans htk (async_trace_monotone tr (Nat.le_max_left t_k T))
      · intro i
        exact S.le_trans (hT i).2 (async_trace_monotone tr (Nat.le_max_right t_k T))

/-- **THE CALM BARRIER-ELIMINATION CONFLUENCE THEOREM**:
    For any proved-monotone fixpoint loop over a finite-height join-semilattice `(S, W)`,
    EVERY fair barrier-free asynchronous execution converges in finite time `T` to the
    exact same fixpoint `syncLfp S W rules` as the barrier-synchronized BSP loop,
    and remains permanently equal to `syncLfp S W rules` for all `t ≥ T`. -/
theorem calm_barrier_elim_confluence (W : FiniteHeightWitness L S)
    (hmono : ∀ i : Fin m, IsMonotone S (rules i))
    (tr : ValidAsyncTrace S rules) (hfair : IsFairTrace tr) :
    ∃ T, ∀ t, T ≤ t → tr.state t = syncLfp S W rules := by
  obtain ⟨T, hge⟩ := fair_async_reaches_sync_iter hmono tr hfair W.maxHeight
  refine ⟨T, fun t ht => ?_⟩
  apply S.le_antisymm
  · exact async_safety_le_sync_lfp W hmono tr t
  · exact S.le_trans hge (async_trace_monotone tr ht)

/-- **Strong Eventual Consistency (SEC) Across Arbitrary Fair Schedules**:
    Any two barrier-free asynchronous executions `tr₁` and `tr₂` — even with completely
    different worker interleavings, message delays, duplications, and stale reads —
    converge to the exact same final state. -/
theorem calm_strong_eventual_consistency (W : FiniteHeightWitness L S)
    (hmono : ∀ i : Fin m, IsMonotone S (rules i))
    (tr₁ tr₂ : ValidAsyncTrace S rules)
    (hfair₁ : IsFairTrace tr₁) (hfair₂ : IsFairTrace tr₂) :
    ∃ T₁ T₂, ∀ t₁ t₂, T₁ ≤ t₁ → T₂ ≤ t₂ → tr₁.state t₁ = tr₂.state t₂ := by
  obtain ⟨T₁, h₁⟩ := calm_barrier_elim_confluence W hmono tr₁ hfair₁
  obtain ⟨T₂, h₂⟩ := calm_barrier_elim_confluence W hmono tr₂ hfair₂
  refine ⟨T₁, T₂, fun t₁ t₂ ht₁ ht₂ => ?_⟩
  rw [h₁ t₁ ht₁, h₂ t₂ ht₂]

/-- **Quiescence Stability at Any Common Pre-Fixpoint**:
    Once a valid barrier-free trace reaches a common pre-fixpoint at time `T`
    (such as `syncLfp`), no future valid async step can ever alter the state. -/
theorem async_quiescent_at_prefixpoint (hmono : ∀ i : Fin m, IsMonotone S (rules i))
    (tr : ValidAsyncTrace S rules) {T : Nat}
    (hpre : ∀ i : Fin m, S.le (rules i (tr.state T)) (tr.state T)) :
    ∀ d, tr.state (T + d) = tr.state T
  | 0 => rfl
  | d + 1 => by
      have ih := async_quiescent_at_prefixpoint hmono tr hpre d
      have hstep := tr.hstep (T + d)
      show tr.state ((T + d) + 1) = tr.state T
      rcases hstep with heq | ⟨ev, hstale, heq⟩
      · rw [heq, ih]
      · rw [heq, ih]
        rw [ih] at hstale
        exact join_eq_left_of_le S (S.le_trans (hmono ev.ruleIdx hstale) (hpre ev.ruleIdx))

/-- **Strict Progress Step Bound**:
    Even without fairness, a barrier-free asynchronous trace in a finite-height lattice `W`
    can perform at most `W.maxHeight` strict state-changing updates over ANY finite horizon `N`. -/
theorem rank_ge_strictSteps [DecidableEq L] (W : FiniteHeightWitness L S) (c : Nat → L)
    (hasc : ∀ t, S.le (c t) (c (t + 1))) :
    ∀ N, W.rank (c 0) + strictSteps c N ≤ W.rank (c N)
  | 0 => Nat.le_refl _
  | N + 1 => by
      have ih := rank_ge_strictSteps W c hasc N
      unfold strictSteps
      by_cases hneq : c N ≠ c (N + 1)
      · have hlt : W.rank (c N) < W.rank (c (N + 1)) := W.rank_strict_mono (hasc N) hneq
        simp [hneq]
        omega
      · have heq : c N = c (N + 1) := Decidable.not_not.mp hneq
        simp [← heq]
        omega

theorem async_strict_steps_bounded [DecidableEq L] (W : FiniteHeightWitness L S)
    (tr : ValidAsyncTrace S rules) :
    ∀ N, strictSteps tr.state N ≤ W.maxHeight := by
  intro N
  have h1 := rank_ge_strictSteps W tr.state (fun t => async_step_le (tr.hstep t)) N
  have h2 := W.rank_le_max (tr.state N)
  omega

end CalmSoundness

/-! ============================================================================
    SECTION 5: COMPILER PASS SOUNDNESS & CONCRETE FINITE-HEIGHT LATTICES
    ============================================================================ -/

/-- Compiler pass structural correctness: for any verified monotone fixpoint program,
    `elimBarriersIR` transitions the loop to `.calmBarrierFree` while preserving
    the exact rule set, monotonicity certification, and height bound. -/
theorem elimBarriersIR_certified_rewrite {L : Type} {m : Nat}
    (P : VerifiedMonotoneFixProg L m) :
    (elimBarriersIR P.ir).mode = .calmBarrierFree ∧
    (elimBarriersIR P.ir).rules = P.ir.rules ∧
    (elimBarriersIR P.ir).heightBound = P.W.maxHeight := by
  simp [elimBarriersIR, P.hflag, P.hH]

/-- Concrete Lattice 1: `n`-bit Boolean Vector Join-Semilattice (`Fin n → Bool`),
    modeling monotone set-union / reachability / Datalog ground-atom lattices. -/
def countTrue : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, v =>
      countTrue (fun i => v i.castSucc) + if v (Fin.last _) = true then 1 else 0

theorem countTrue_le_dim : ∀ {n : Nat} (v : Fin n → Bool), countTrue v ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, v => by
      have ih := countTrue_le_dim (fun i => v i.castSucc)
      unfold countTrue
      cases v (Fin.last n) <;> simp <;> omega

theorem countTrue_mono : ∀ {n : Nat} {u v : Fin n → Bool},
    (∀ i, u i = true → v i = true) → countTrue u ≤ countTrue v
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, u, v, hle => by
      have ih := countTrue_mono (u := fun i => u i.castSucc) (v := fun i => v i.castSucc)
        (fun i => hle i.castSucc)
      have hlast := hle (Fin.last n)
      unfold countTrue
      cases hu : u (Fin.last n) <;> cases hv : v (Fin.last n)
      · simp; omega
      · simp; omega
      · exfalso; have := hlast hu; rw [hv] at this; cases this
      · simp; omega

theorem countTrue_strict_mono : ∀ {n : Nat} {u v : Fin n → Bool},
    (∀ i, u i = true → v i = true) → u ≠ v → countTrue u < countTrue v
  | 0, u, v, _, hneq => by
      exfalso; apply hneq; funext i; exact Fin.elim0 i
  | n + 1, u, v, hle, hneq => by
      have hle' : ∀ i : Fin n, u i.castSucc = true → v i.castSucc = true :=
        fun i => hle i.castSucc
      have hlast := hle (Fin.last n)
      unfold countTrue
      cases hu : u (Fin.last n) <;> cases hv : v (Fin.last n)
      · have hneq' : (fun i : Fin n => u i.castSucc) ≠ (fun i : Fin n => v i.castSucc) := by
          intro heq
          apply hneq
          funext i
          refine Fin.lastCases ?_ ?_ i
          · rw [hu, hv]
          · intro j; exact congrFun heq j
        have hlt := countTrue_strict_mono hle' hneq'
        simp; omega
      · have hle_c := countTrue_mono hle'
        simp; omega
      · exfalso; have := hlast hu; rw [hv] at this; cases this
      · have hneq' : (fun i : Fin n => u i.castSucc) ≠ (fun i : Fin n => v i.castSucc) := by
          intro heq
          apply hneq
          funext i
          refine Fin.lastCases ?_ ?_ i
          · rw [hu, hv]
          · intro j; exact congrFun heq j
        have hlt := countTrue_strict_mono hle' hneq'
        simp; omega

def bitVecLattice (n : Nat) : BoundedJoinSemilattice (Fin n → Bool) where
  le u v := ∀ i, u i = true → v i = true
  bot := fun _ => false
  join u v := fun i => u i || v i
  le_refl _ _ h := h
  le_trans h1 h2 i hu := h2 i (h1 i hu)
  le_antisymm {u v} h1 h2 := by
    funext i
    cases hu : u i <;> cases hv : v i
    · rfl
    · exfalso; have := h2 i hv; rw [hu] at this; cases this
    · exfalso; have := h1 i hu; rw [hv] at this; cases this
    · rfl
  bot_le _ _ h := by cases h
  le_join_left _ _ i hu := by simp [hu]
  le_join_right _ _ i hv := by simp [hv]
  join_lub {u v _} h1 h2 i huv := by
    cases hu : u i
    · simp [hu] at huv; exact h2 i huv
    · exact h1 i hu

def bitVecFiniteHeight (n : Nat) : FiniteHeightWitness (Fin n → Bool) (bitVecLattice n) where
  maxHeight := n
  rank := countTrue
  rank_le_max := countTrue_le_dim
  rank_strict_mono := countTrue_strict_mono

/-- Concrete Lattice 2: Bounded-Height Natural Number Max-Semilattice `Fin (H + 1)`. -/
def boundedNatLattice (H : Nat) : BoundedJoinSemilattice (Fin (H + 1)) where
  le a b := a.val ≤ b.val
  bot := ⟨0, Nat.zero_lt_succ H⟩
  join a b := ⟨max a.val b.val, Nat.max_lt.mpr ⟨a.isLt, b.isLt⟩⟩
  le_refl _ := Nat.le_refl _
  le_trans h1 h2 := Nat.le_trans h1 h2
  le_antisymm h1 h2 := Fin.ext (Nat.le_antisymm h1 h2)
  bot_le _ := Nat.zero_le _
  le_join_left _ _ := Nat.le_max_left _ _
  le_join_right _ _ := Nat.le_max_right _ _
  join_lub h1 h2 := Nat.max_le.mpr ⟨h1, h2⟩

def boundedNatFiniteHeight (H : Nat) :
    FiniteHeightWitness (Fin (H + 1)) (boundedNatLattice H) where
  maxHeight := H
  rank a := a.val
  rank_le_max a := Nat.lt_succ_iff.mp a.isLt
  rank_strict_mono {a b} hle hneq := by
    have hle' : a.val ≤ b.val := hle
    have hval : a.val ≠ b.val := fun hv => hneq (Fin.ext hv)
    omega

/-! ============================================================================
    SECTION 6: MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- **Master Soundness Theorem (`calm_monotone_lattice_fixpoint_barrier_elimination_sound`)**:
    For any verified monotone fixpoint program `P` over a bounded join-semilattice `P.S`
    equipped with a finite-height rank witness `P.W`:
      1. The compiler barrier-elimination pass `elimBarriersIR P.ir` legally rewrites
         the loop to `.calmBarrierFree` while preserving `rules` and `heightBound = P.W.maxHeight`.
      2. The synchronous BSP barrier loop converges in at most `P.W.maxHeight` rounds
         to the unique least common pre-fixpoint `lfp = syncLfp P.S P.W P.ir.rules`.
      3. Every barrier-free asynchronous trace `tr` (with arbitrary scheduling, reordering,
         duplication, and stale monotonic reads) is monotonically non-decreasing and
         NEVER overshoots `lfp`.
      4. Every fair barrier-free asynchronous trace `tr` converges in finite time `T` to
         the EXACT synchronous least fixpoint `lfp`, and remains permanently quiescent there.
      5. Any two fair barrier-free asynchronous traces `tr₁, tr₂` satisfy Strong Eventual
         Consistency (exact mutual convergence to `lfp`).
      6. Over any finite horizon `N`, any barrier-free trace performs at most `P.W.maxHeight`
         strict state-changing transitions (when `L` has `DecidableEq`). -/
theorem calm_monotone_lattice_fixpoint_barrier_elimination_sound
    {L : Type} [DecidableEq L] {m : Nat} (P : VerifiedMonotoneFixProg L m) :
    let lfp := syncLfp P.S P.W P.ir.rules
    -- (1) Compiler IR rewrite preservation
    ((elimBarriersIR P.ir).mode = .calmBarrierFree ∧
     (elimBarriersIR P.ir).rules = P.ir.rules ∧
     (elimBarriersIR P.ir).heightBound = P.W.maxHeight) ∧
    -- (2) Synchronous BSP least fixpoint & finite-height convergence bound
    (IsLeastFixpoint P.S (syncRound P.S P.ir.rules) lfp ∧
     (∀ i : Fin m, P.S.le (P.ir.rules i lfp) lfp) ∧
     (∀ k, P.W.maxHeight ≤ k → iter (syncRound P.S P.ir.rules) k P.S.bot = lfp)) ∧
    -- (3) Barrier-free async safety (never overshoot) & monotonicity & strict-step bound
    (∀ tr : ValidAsyncTrace P.S P.ir.rules,
      (∀ t, P.S.le (tr.state t) lfp) ∧
      (∀ {t₁ t₂}, t₁ ≤ t₂ → P.S.le (tr.state t₁) (tr.state t₂)) ∧
      (∀ N, strictSteps tr.state N ≤ P.W.maxHeight)) ∧
    -- (4) CALM Confluence & Eventual Convergence to exact synchronous LFP
    (∀ tr : ValidAsyncTrace P.S P.ir.rules, IsFairTrace tr →
      ∃ T, ∀ t, T ≤ t → tr.state t = lfp) ∧
    -- (5) Strong Eventual Consistency across arbitrary fair barrier-free schedules
    (∀ tr₁ tr₂ : ValidAsyncTrace P.S P.ir.rules,
      IsFairTrace tr₁ → IsFairTrace tr₂ →
      ∃ T₁ T₂, ∀ t₁ t₂, T₁ ≤ t₁ → T₂ ≤ t₂ → tr₁.state t₁ = tr₂.state t₂) := by
  have hrew := elimBarriersIR_certified_rewrite P
  have hchar := sync_lfp_characterization P.W P.hmono
  refine ⟨hrew, ⟨hchar.1, hchar.2.1, hchar.2.2.2⟩, ?_, ?_, ?_⟩
  · intro tr
    exact ⟨async_safety_le_sync_lfp P.W P.hmono tr,
           fun hle => async_trace_monotone tr hle,
           async_strict_steps_bounded P.W tr⟩
  · intro tr hfair
    exact calm_barrier_elim_confluence P.W P.hmono tr hfair
  · intro tr₁ tr₂ hfair₁ hfair₂
    exact calm_strong_eventual_consistency P.W P.hmono tr₁ tr₂ hfair₁ hfair₂

/-! ============================================================================
    SECTION 7: FIVE CONCRETE NEGATIVE-CONTROL COUNTEREXAMPLE / REFUTATION THEOREMS
    ============================================================================ -/

/-- Helper 2-bit state constructor on `Fin 2 → Bool`. -/
def bv2 (b0 b1 : Bool) : Fin 2 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1

/-- **Negative Control 1 (Non-Monotone Negation Breaks CALM Confluence Without Barriers)**:
    Consider two rules on the 2-bit lattice `Fin 2 → Bool`:
      - `r0`: sets bit 0 to `true` (monotone).
      - `r1`: sets bit 1 to `true` iff bit 0 is `false` (NON-MONOTONE stratified negation!).
    Without a global barrier between `r0` and `r1`:
      - Schedule A (`r1` reads initial `⊥ = (false, false)`, then `r0` runs) reaches `(true, true)`.
      - Schedule B (`r0` runs first to `(true, false)`, barrier, then `r1` sees bit 0 = `true`)
        stays at `(true, false)`.
    Moreover, `r1` is provably NOT monotone on `bitVecLattice 2`, and the two schedules
    diverge to distinct final states `(true, true) ≠ (true, false)`. -/
def negCtrl1_r0 (_ : Fin 2 → Bool) : Fin 2 → Bool := bv2 true false
def negCtrl1_r1 (s : Fin 2 → Bool) : Fin 2 → Bool := bv2 false (!(s ⟨0, by decide⟩))

theorem neg_ctrl_1_nonmonotone_negation_breaks_calm_confluence :
    let S := bitVecLattice 2
    -- `r1` violates monotonicity
    (¬ IsMonotone S negCtrl1_r1) ∧
    -- Schedule A (r1 before r0, barrier-free) vs Schedule B (r0 then barrier then r1) diverge
    (let sA1 := S.join S.bot (negCtrl1_r1 S.bot)
     let sA2 := S.join sA1 (negCtrl1_r0 sA1)
     let sB1 := S.join S.bot (negCtrl1_r0 S.bot)
     let sB2 := S.join sB1 (negCtrl1_r1 sB1)
     sA2 ⟨1, by decide⟩ = true ∧ sB2 ⟨1, by decide⟩ = false ∧ sA2 ≠ sB2) := by
  refine ⟨?_, ?_⟩
  · intro hmono
    have hle : (bitVecLattice 2).le (bv2 false false) (bv2 true false) := by
      intro i hi
      match i with
      | ⟨0, _⟩ => cases hi
      | ⟨1, _⟩ => cases hi
    have hres := hmono hle ⟨1, by decide⟩ rfl
    cases hres
  · refine ⟨rfl, rfl, ?_⟩
    intro heq
    have h1 := congrFun heq ⟨1, by decide⟩
    cases h1

/-- **Negative Control 2 (Infinite-Height Lattice Lacks Finite-Step Convergence)**:
    The natural numbers `(Nat, ≤, 0, max)` form a valid `BoundedJoinSemilattice`, and
    `f(n) = n + 1` is monotone and inflationary — yet `f` has NO fixpoint and
    `iter f k 0` NEVER stabilizes at any finite round `k`, proving that the
    `FiniteHeightWitness` hypothesis is strictly necessary. -/
def natMaxLattice : BoundedJoinSemilattice Nat where
  le := Nat.le
  bot := 0
  join := max
  le_refl := Nat.le_refl
  le_trans h1 h2 := Nat.le_trans h1 h2
  le_antisymm h1 h2 := Nat.le_antisymm h1 h2
  bot_le := Nat.zero_le
  le_join_left := Nat.le_max_left
  le_join_right := Nat.le_max_right
  join_lub h1 h2 := Nat.max_le.mpr ⟨h1, h2⟩

theorem iter_succ_zero : ∀ k, iter Nat.succ k 0 = k
  | 0 => rfl
  | k + 1 => by simp [iter, iter_succ_zero k]

theorem neg_ctrl_2_infinite_height_no_finite_convergence :
    IsMonotone natMaxLattice Nat.succ ∧
    IsInflationary natMaxLattice Nat.succ ∧
    (∀ x : Nat, ¬ IsFixpoint Nat.succ x) ∧
    (∀ k : Nat, iter Nat.succ k natMaxLattice.bot ≠ iter Nat.succ (k + 1) natMaxLattice.bot) ∧
    (¬ Nonempty (FiniteHeightWitness Nat natMaxLattice)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy; exact Nat.succ_le_succ hxy
  · intro x; exact Nat.le_succ x
  · intro x hfix; unfold IsFixpoint at hfix; omega
  · intro k heq
    change iter Nat.succ k 0 = iter Nat.succ (k + 1) 0 at heq
    rw [iter_succ_zero k, iter_succ_zero (k + 1)] at heq
    omega
  · rintro ⟨W⟩
    obtain ⟨k, _, hplat⟩ :=
      finite_height_stabilizes W (fun n => iter Nat.succ n 0)
        (fun n => by rw [iter_succ_zero, iter_succ_zero]; exact Nat.le_succ n)
    rw [iter_succ_zero k, iter_succ_zero (k + 1)] at hplat
    omega

/-- **Negative Control 3 (Unfair Starvation Misses the Synchronous Least Fixpoint)**:
    With two monotone constant rules on `bitVecLattice 2` (`r0` sets bit 0, `r1` sets bit 1),
    the synchronous BSP least fixpoint is `(true, true)`.
    An unfair barrier-free trace that fires only `r0` forever (starving `r1`) is a
    `ValidAsyncTrace` yet NEVER reaches `syncLfp` at any time `t`. -/
def negCtrl3Rules : Fin 2 → ((Fin 2 → Bool) → (Fin 2 → Bool))
  | ⟨0, _⟩ => fun _ => bv2 true false
  | ⟨1, _⟩ => fun _ => bv2 false true

theorem negCtrl3Rules_mono : ∀ i : Fin 2, IsMonotone (bitVecLattice 2) (negCtrl3Rules i) := by
  intro i x y _
  match i with
  | ⟨0, _⟩ => exact (bitVecLattice 2).le_refl _
  | ⟨1, _⟩ => exact (bitVecLattice 2).le_refl _

def starvedTrace : ValidAsyncTrace (bitVecLattice 2) negCtrl3Rules where
  state
    | 0 => (bitVecLattice 2).bot
    | _ + 1 => bv2 true false
  hinit := rfl
  hstep t := by
    cases t with
    | zero =>
        right
        refine ⟨⟨⟨0, by decide⟩, (bitVecLattice 2).bot⟩,
                (bitVecLattice 2).le_refl _, ?_⟩
        funext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
    | succ _ =>
        left
        rfl

theorem neg_ctrl_3_unfair_starvation_misses_lfp :
    ∀ t : Nat,
      starvedTrace.state t ≠
        syncLfp (bitVecLattice 2) (bitVecFiniteHeight 2) negCtrl3Rules := by
  intro t heq
  have hchar := sync_lfp_characterization (bitVecFiniteHeight 2) negCtrl3Rules_mono
  have hbit1_lfp :
      (syncLfp (bitVecLattice 2) (bitVecFiniteHeight 2) negCtrl3Rules) ⟨1, by decide⟩ = true :=
    hchar.2.1 ⟨1, by decide⟩ ⟨1, by decide⟩ rfl
  have hbit1_tr : starvedTrace.state t ⟨1, by decide⟩ = false := by
    cases t <;> rfl
  rw [heq, hbit1_lfp] at hbit1_tr
  cases hbit1_tr

/-- **Negative Control 4 (Overwrite / Last-Write-Wins Merge Breaks Schedule Invariance)**:
    If a barrier-free runtime merges worker outputs via non-commutative overwrite
    `overwriteMerge _ b = b` instead of lattice join `⊔`, then even for the two
    monotone rules `negCtrl3Rules`, running `r0` then `r1` yields `(false, true)`,
    whereas running `r1` then `r0` yields `(true, false)` — proving ACI join
    semantics are strictly required. -/
def overwriteMerge {L : Type} (_ : L) (b : L) : L := b

theorem neg_ctrl_4_overwrite_merge_breaks_order_invariance :
    let bot := (bitVecLattice 2).bot
    let r0 := negCtrl3Rules ⟨0, by decide⟩
    let r1 := negCtrl3Rules ⟨1, by decide⟩
    let s01 := overwriteMerge (overwriteMerge bot (r0 bot)) (r1 (overwriteMerge bot (r0 bot)))
    let s10 := overwriteMerge (overwriteMerge bot (r1 bot)) (r0 (overwriteMerge bot (r1 bot)))
    s01 ⟨0, by decide⟩ = false ∧ s10 ⟨0, by decide⟩ = true ∧ s01 ≠ s10 := by
  refine ⟨rfl, rfl, ?_⟩
  intro heq
  have h0 := congrFun heq ⟨0, by decide⟩
  cases h0

/-- **Negative Control 5 (Forged Finite-Height Witness Below True Chain Length Refuted)**:
    The 2-bit lattice `bitVecLattice 2` contains a strict 3-element chain
    `(false, false) < (true, false) < (true, true)` of length 2.
    Therefore NO valid `FiniteHeightWitness` for `bitVecLattice 2` can claim `maxHeight = 1`. -/
theorem neg_ctrl_5_forged_height_witness_refuted :
    ¬ ∃ W : FiniteHeightWitness (Fin 2 → Bool) (bitVecLattice 2), W.maxHeight = 1 := by
  rintro ⟨W, hmax⟩
  let s0 := bv2 false false
  let s1 := bv2 true false
  let s2 := bv2 true true
  have h01 : (bitVecLattice 2).le s0 s1 := by
    intro i hi; match i with | ⟨0, _⟩ => cases hi | ⟨1, _⟩ => cases hi
  have h12 : (bitVecLattice 2).le s1 s2 := by
    intro i hi; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => cases hi
  have hneq01 : s0 ≠ s1 := fun h => by have := congrFun h ⟨0, by decide⟩; cases this
  have hneq12 : s1 ≠ s2 := fun h => by have := congrFun h ⟨1, by decide⟩; cases this
  have hr01 : W.rank s0 < W.rank s1 := W.rank_strict_mono h01 hneq01
  have hr12 : W.rank s1 < W.rank s2 := W.rank_strict_mono h12 hneq12
  have hle2 : W.rank s2 ≤ W.maxHeight := W.rank_le_max s2
  omega

/-! ============================================================================
    SECTION 8: ZERO-TRUST KERNEL AXIOM AUDIT
    ============================================================================ -/

#print axioms ZedVerify.CalmMonotoneLatticeFixBarrierSound.calm_monotone_lattice_fixpoint_barrier_elimination_sound

end ZedVerify.CalmMonotoneLatticeFixBarrierSound
