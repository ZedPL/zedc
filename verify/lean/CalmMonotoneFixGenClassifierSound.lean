/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  CALM Monotone `fix` vs Time-Ordered `gen` Loop Classifier,
  Cluster Non-Monotone Barrier Placement (`count`, Negation, `else #notFound`),
  and Cross-Node `#lost` Failure-Atom Propagation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CalmMonotoneFixGenClassifierSound.lean
  Mirrors:
    - zed/selfhost/check/calm_verdict.zed (`CalmOp`, `CalmLoopSpec`, `CalmEdgeSpec`,
      `CalmLane`, `GenWitness`, `CommitSigner`, `classify_op`, `classify_loop`,
      `classify_edge`, `classify_fn_sig`, `check_monotone_fn_export`, `compose_monotone_arrows`)
    - zed/selfhost/check/fix_check.zed (`is_convergence_until_guard`, `check_stops`)
    - zed/lib/cluster/naiad_ship.zed (`CalmBarrier`, `CalmPlan`, `calm_plan_barriers`,
      `WorkerStatus`, `WorkerNode`, `ClusterState`, `EpochBatch`, `cluster_mark_worker_lost`,
      `cluster_recover_worker`, `cluster_step_epoch`, `cluster_reduce_zset_sum`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs under `lean --trust=0 -DwarningAsError=true`
  (pure total definitions and constructive/standard-kernel proofs only,
  zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Bounded Join-Semilattices, Finite-Height (ACC) Witnesses, Kleene LFP,
             Concrete Carriers (`FinSet N`, `KeyMap N`), and Chaotic Confluence
      - `JoinSemilattice`, `FiniteHeight`, `Monotone`, `Inflationary`
      - Kleene ascending chain convergence (`kleene_reaches_fixpoint`,
        `kleene_lfp_is_fixpoint`, `kleene_lfp_is_least`, `kleene_lfp_unique`)
      - Concrete verified carriers: `FinSet N` (cardinality `card`, subset, union,
        exact finite-height witness `N`), `BoolOr` (height `1`), `KeyMap N` (definedness
        extension order for `#notFound` lookup semantics)
      - Asynchronous / chaotic update schedules (`AsyncState`, `asyncStep`, `AsyncTrace`,
        `IsQuiescent`, `chaotic_confluence_barrier_free`, `chaotic_strict_steps_bounded`)

    Part 2 — Zed's CALM Operator Vocabulary, `fix` vs `gen` Loop Classifier,
             Witness Exactness, Cross-Module Arrow Evidence, & Operational Semantics
      - Exact model of `CommitKind`, `GenWitness`, `SemiReducer`, `EvidenceGrade`,
        `TargetKind`, `CommitSigner`, `CalmOp`, `CalmLane`, `CalmLoopSpec`,
        `ExportedMonotoneArrow`, `CalmFnSig`
      - `classifyOp`, `classifyOpWitness`, `classifyExprOps`, `classifyExprWitness`,
        `classifyLoop`, `classifyLoopWitness`, `classifyFnSig`,
        `checkMonotoneFnExport`, `composeMonotoneArrows`
      - Bidirectional lane/witness exactness (`classifyOp_penFix_iff_witness_none`,
        `classifyExprOps_penFix_iff_all_penFix`, `classifyLoop_penFix_iff`,
        `classifyLoop_penFix_iff_witness_none`)
      - Cross-module proof-grade evidence soundness (`checkMonotoneFnExport_sound`,
        `composeMonotoneArrows_sound`)
      - Concrete Pen-Lane set-transformer operational semantics (`evalPenOp`,
        `evalPenPipeline`) proved monotone (`evalPenOp_monotone`,
        `evalPenPipeline_monotone`), yielding `penFix_loop_chaotic_confluent` and
        time-ordered `gen` step-indexed execution (`evalGenLoop`)

    Part 3 — Cluster Non-Monotone Barrier Placement (`count`, Negation, `else #notFound`)
             & Commitment Signer Soundness
      - `ClusterOpNode`, `CalmBarrier`, `CalmPlan`, `planBarriers`, `classifyEdge`
      - Exact conservation & accounting (`planBarriers_count_conservation`,
        `planBarriers_finalStage_eq_barrierCount`, `planBarriers_barriers_length_eq_count`)
      - Zero-barrier characterization (`planBarriers_zero_barriers_iff_all_penFix`)
      - Exact placement before every non-monotone operator and zero spurious barriers
        inside monotone cones (`planBarriers_every_nonmonotone_has_barrier`,
        `planBarriers_only_nonmonotone_has_barrier`, `planBarriers_stages_strictly_increasing`)
      - Dedicated barrier-placement theorems for `count == k`, `count < k`, `!contains`,
        `all`, `else #notFound`, `setDiff`, `antiJoin`
      - Cluster signer safety (`planBarriers_cluster_never_localRuntime`)
      - Barrier-sealed bag-order determinism (`evalSealedCountEq_order_independent`,
        `evalSealedNotContains_order_independent`, `evalSealedElseNotFound_order_independent`)

    Part 4 — Cross-Node `#lost` Failure-Atom Propagation, Type Soundness,
             Preservation & Progress, and Naiad Cluster State Machine
      - `ClusterTy`, `ClusterExpr`, `inferClusterTy`, `RuntimeVal`, `ClusterEnv`,
        `evalCluster`, `ValHasTy`
      - Static & dynamic type soundness (`evalCluster_type_sound`,
        `crossNode_always_carries_lost`, `elseNotFound_preserves_lost_static`,
        `elseNotFound_does_not_swallow_lost`, `elseLost_eliminates_lost_static`,
        `elseLost_eliminates_lost_dynamic`, `lost_propagates_through_seq_and_barrier`)
      - Naiad/DBSP `ClusterState` machine (`markWorkerLost`, `recoverWorker`,
        `stepEpoch`, `reduceZSetSum`) with frontier-regression rejection,
        fail-closed `#lost` propagation on dead partitions and global reductions,
        watermark monotonicity, and recovery invariants

    Part 5 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
      - Concrete counterexamples proving strict necessity of every guard and side-condition:
        `neg_ctrl_notContains_not_monotone`, `neg_ctrl_countEq_not_monotone`,
        `neg_ctrl_countLt_not_monotone`, `neg_ctrl_elseNotFound_not_monotone`,
        `neg_ctrl_setDiff_not_monotone`, `neg_ctrl_activeStop_breaks_fixpoint`,
        `neg_ctrl_unboundedHeight_no_fixpoint`, `neg_ctrl_testGrade_rejected_for_penFix`,
        `neg_ctrl_unbarriered_countEq_races`, `neg_ctrl_unbarriered_elseNotFound_races`,
        `neg_ctrl_omitting_lost_on_crossNode_unsound`,
        `neg_ctrl_elseNotFound_does_not_catch_lost`,
        `neg_ctrl_naive_reduce_corrupts_lost_cluster`

    Part 6 — Kernel-Checked Executable Witnesses (`rfl`) & Zero-Trust Axiom Audits
-/

namespace ZedVerify.CalmMonotoneFixGenClassifierSound

/-! ============================================================================
    Part 1: Bounded Join-Semilattices, Finite-Height (ACC) Witnesses,
            Kleene LFP, Concrete Carriers, & Chaotic Confluence
    ============================================================================ -/

/-- A bounded join-semilattice `(α, le, bot, join)`. -/
class JoinSemilattice (α : Type) where
  le : α → α → Prop
  bot : α
  join : α → α → α
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  bot_le : ∀ a, le bot a
  le_join_left : ∀ a b, le a (join a b)
  le_join_right : ∀ a b, le b (join a b)
  join_lub : ∀ {a b c}, le a c → le b c → le (join a b) c

namespace JoinSemilattice

variable {α : Type} [JoinSemilattice α]

theorem join_comm (a b : α) : join a b = join b a :=
  le_antisymm
    (join_lub (le_join_right b a) (le_join_left b a))
    (join_lub (le_join_right a b) (le_join_left a b))

theorem join_assoc (a b c : α) : join (join a b) c = join a (join b c) :=
  le_antisymm
    (join_lub
      (join_lub (le_join_left a (join b c))
        (le_trans (le_join_left b c) (le_join_right a (join b c))))
      (le_trans (le_join_right b c) (le_join_right a (join b c))))
    (join_lub
      (le_trans (le_join_left a b) (le_join_left (join a b) c))
      (join_lub
        (le_trans (le_join_right a b) (le_join_left (join a b) c))
        (le_join_right (join a b) c)))

theorem join_idem (a : α) : join a a = a :=
  le_antisymm (join_lub (le_refl a) (le_refl a)) (le_join_left a a)

theorem join_bot_left (a : α) : join bot a = a :=
  le_antisymm (join_lub (bot_le a) (le_refl a)) (le_join_right bot a)

theorem join_bot_right (a : α) : join a bot = a :=
  le_antisymm (join_lub (le_refl a) (bot_le a)) (le_join_left a bot)

theorem join_mono {a₁ a₂ b₁ b₂ : α} (ha : le a₁ a₂) (hb : le b₁ b₂) :
    le (join a₁ b₁) (join a₂ b₂) :=
  join_lub
    (le_trans ha (le_join_left a₂ b₂))
    (le_trans hb (le_join_right a₂ b₂))

theorem le_iff_join_eq {a b : α} : le a b ↔ join a b = b :=
  ⟨fun h => le_antisymm (join_lub h (le_refl b)) (le_join_right a b),
   fun h => h ▸ le_join_left a b⟩

theorem join_le_iff {a b c : α} : le (join a b) c ↔ le a c ∧ le b c :=
  ⟨fun h => ⟨le_trans (le_join_left a b) h, le_trans (le_join_right a b) h⟩,
   fun ⟨h1, h2⟩ => join_lub h1 h2⟩

end JoinSemilattice

/-- Finite-height (Ascending Chain Condition / ACC) witness for a join-semilattice. -/
class FiniteHeight (α : Type) [JoinSemilattice α] where
  rank : α → Nat
  maxHeight : Nat
  rank_le_max : ∀ a : α, rank a ≤ maxHeight
  rank_strict_mono : ∀ {a b : α}, JoinSemilattice.le a b → a ≠ b → rank a < rank b

/-- Order-preserving (monotone) endomorphism on a join-semilattice. -/
def Monotone {α : Type} [JoinSemilattice α] (f : α → α) : Prop :=
  ∀ {a b : α}, JoinSemilattice.le a b → JoinSemilattice.le (f a) (f b)

/-- Inflationary endomorphism: `a ≤ f a` for all `a`. -/
def Inflationary {α : Type} [JoinSemilattice α] (f : α → α) : Prop :=
  ∀ a : α, JoinSemilattice.le a (f a)

/-- `n`-fold iteration of `f` starting from `x`. -/
def iterStep {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterStep f n x)

theorem iterStep_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    iterStep f (n + 1) x = f (iterStep f n x) := rfl

theorem iterStep_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iterStep f (m + n) x = iterStep f n (iterStep f m x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change iterStep f (m + k + 1) x = f (iterStep f k (iterStep f m x))
    rw [iterStep_succ, ih]

theorem iterStep_monotone {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : Monotone f) (n : Nat) {a b : α} (hab : JoinSemilattice.le a b) :
    JoinSemilattice.le (iterStep f n a) (iterStep f n b) := by
  induction n with
  | zero => exact hab
  | succ k ih => exact hf ih

theorem iterStep_bot_chain {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : Monotone f) (n : Nat) :
    JoinSemilattice.le (iterStep f n JoinSemilattice.bot)
                       (iterStep f (n + 1) JoinSemilattice.bot) := by
  induction n with
  | zero => exact JoinSemilattice.bot_le (f JoinSemilattice.bot)
  | succ k ih => exact hf ih

theorem iterStep_bot_le_of_le {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : Monotone f) {m n : Nat} (hmn : m ≤ n) :
    JoinSemilattice.le (iterStep f m JoinSemilattice.bot)
                       (iterStep f n JoinSemilattice.bot) := by
  induction hmn with
  | refl => exact JoinSemilattice.le_refl _
  | @step k _ ih => exact JoinSemilattice.le_trans ih (iterStep_bot_chain hf k)

theorem iterStep_fixpoint_stable {α : Type} (f : α → α) {x : α} (hfix : f x = x) :
    ∀ n : Nat, iterStep f n x = x := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [iterStep_succ, ih, hfix]

theorem iterStep_bot_le_prefixpoint {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : Monotone f) {p : α} (hp : JoinSemilattice.le (f p) p) (n : Nat) :
    JoinSemilattice.le (iterStep f n JoinSemilattice.bot) p := by
  induction n with
  | zero => exact JoinSemilattice.bot_le p
  | succ k ih => exact JoinSemilattice.le_trans (hf ih) hp

/-- If the ascending chain has not stabilized by step `n`, its rank is at least `n`. -/
theorem kleene_rank_ge_of_not_fixed {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) (n : Nat)
    (hneq : iterStep f (n + 1) JoinSemilattice.bot ≠ iterStep f n JoinSemilattice.bot) :
    n ≤ FiniteHeight.rank (iterStep f n JoinSemilattice.bot) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hprev_neq : iterStep f (k + 1) JoinSemilattice.bot ≠ iterStep f k JoinSemilattice.bot := by
      intro heq
      apply hneq
      rw [iterStep_succ, heq]
      exact heq
    have hrank_k : k ≤ FiniteHeight.rank (iterStep f k JoinSemilattice.bot) := ih hprev_neq
    have hlt : FiniteHeight.rank (iterStep f k JoinSemilattice.bot) <
               FiniteHeight.rank (iterStep f (k + 1) JoinSemilattice.bot) :=
      FiniteHeight.rank_strict_mono (iterStep_bot_chain hf k) (Ne.symm hprev_neq)
    omega

/-- Finite-height Kleene convergence: at `maxHeight`, `f` has reached its fixed point. -/
theorem kleene_reaches_fixpoint {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) :
    f (iterStep f (FiniteHeight.maxHeight (α := α)) JoinSemilattice.bot) =
      iterStep f (FiniteHeight.maxHeight (α := α)) JoinSemilattice.bot := by
  let H := FiniteHeight.maxHeight (α := α)
  by_cases h : iterStep f (H + 1) JoinSemilattice.bot = iterStep f H JoinSemilattice.bot
  · exact h
  · have hge : H ≤ FiniteHeight.rank (iterStep f H JoinSemilattice.bot) :=
      kleene_rank_ge_of_not_fixed hf H h
    have hlt : FiniteHeight.rank (iterStep f H JoinSemilattice.bot) <
               FiniteHeight.rank (iterStep f (H + 1) JoinSemilattice.bot) :=
      FiniteHeight.rank_strict_mono (iterStep_bot_chain hf H) (Ne.symm h)
    have hle : FiniteHeight.rank (iterStep f (H + 1) JoinSemilattice.bot) ≤ H :=
      FiniteHeight.rank_le_max _
    omega

/-- Canonical least fixed point computed by finite-height Kleene iteration. -/
def kleeneLfp {α : Type} [JoinSemilattice α] [FiniteHeight α] (f : α → α) : α :=
  iterStep f (FiniteHeight.maxHeight (α := α)) JoinSemilattice.bot

theorem kleene_lfp_is_fixpoint {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) :
    f (kleeneLfp f) = kleeneLfp f :=
  kleene_reaches_fixpoint hf

theorem kleene_lfp_is_least {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) {p : α} (hp : JoinSemilattice.le (f p) p) :
    JoinSemilattice.le (kleeneLfp f) p :=
  iterStep_bot_le_prefixpoint hf hp (FiniteHeight.maxHeight (α := α))

theorem kleene_lfp_unique {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) {x : α}
    (hfix : f x = x)
    (hleast : ∀ p, JoinSemilattice.le (f p) p → JoinSemilattice.le x p) :
    x = kleeneLfp f :=
  JoinSemilattice.le_antisymm
    (hleast (kleeneLfp f) (by rw [kleene_lfp_is_fixpoint hf]; exact JoinSemilattice.le_refl _))
    (kleene_lfp_is_least hf (by rw [hfix]; exact JoinSemilattice.le_refl _))

/-- Inflationary join-step wrapper `x ↦ x ⊔ f x`. -/
def syncStep {α : Type} [JoinSemilattice α] (f : α → α) (x : α) : α :=
  JoinSemilattice.join x (f x)

theorem syncStep_monotone {α : Type} [JoinSemilattice α] {f : α → α} (hf : Monotone f) :
    Monotone (syncStep f) := by
  intro a b hab
  exact JoinSemilattice.join_mono hab (hf hab)

theorem syncStep_inflationary {α : Type} [JoinSemilattice α] (f : α → α) :
    Inflationary (syncStep f) := by
  intro a
  exact JoinSemilattice.le_join_left a (f a)

/-! ### Concrete Verified Lattice Carriers: `BoolOr`, `FinSet N`, and `KeyMap N` -/

/-- Boolean disjunction join-semilattice (`false ≤ true`, height 1). -/
structure BoolOr where
  val : Bool
  deriving DecidableEq, Repr

instance : JoinSemilattice BoolOr where
  le a b := a.val = true → b.val = true
  bot := ⟨false⟩
  join a b := ⟨a.val || b.val⟩
  le_refl _ h := h
  le_trans hab hbc ha := hbc (hab ha)
  le_antisymm {a b} hab hba := by
    cases a with | mk va =>
    cases b with | mk vb =>
    cases va <;> cases vb
    · rfl
    · exact absurd (hba rfl) (by decide)
    · exact absurd (hab rfl) (by decide)
    · rfl
  bot_le _ h := by cases h
  le_join_left a b ha := by simp [ha]
  le_join_right a b hb := by simp [hb]
  join_lub {a b c} hac hbc h := by
    cases ha : a.val <;> cases hb : b.val <;> simp_all

instance : FiniteHeight BoolOr where
  rank a := if a.val then 1 else 0
  maxHeight := 1
  rank_le_max a := by cases a.val <;> decide
  rank_strict_mono {a b} hab hne := by
    cases a with | mk va =>
    cases b with | mk vb =>
    cases va <;> cases vb
    · exact absurd rfl hne
    · decide
    · exact absurd (hab rfl) (by decide)
    · exact absurd rfl hne

/-- Finite bitset over `Fin N`, modeling sets of keys/facts in Zed's Pen-Lane dataflow. -/
structure FinSet (N : Nat) where
  mem : Fin N → Bool

namespace FinSet

def empty (N : Nat) : FinSet N := ⟨fun _ => false⟩

def singleton {N : Nat} (k : Fin N) : FinSet N :=
  ⟨fun i => decide (i = k)⟩

def insert {N : Nat} (k : Fin N) (s : FinSet N) : FinSet N :=
  ⟨fun i => if i = k then true else s.mem i⟩

def union {N : Nat} (a b : FinSet N) : FinSet N :=
  ⟨fun i => a.mem i || b.mem i⟩

def inter {N : Nat} (a b : FinSet N) : FinSet N :=
  ⟨fun i => a.mem i && b.mem i⟩

def diff {N : Nat} (a b : FinSet N) : FinSet N :=
  ⟨fun i => a.mem i && !(b.mem i)⟩

def filter {N : Nat} (p : Fin N → Bool) (s : FinSet N) : FinSet N :=
  ⟨fun i => s.mem i && p i⟩

def subset {N : Nat} (a b : FinSet N) : Prop :=
  ∀ i : Fin N, a.mem i = true → b.mem i = true

theorem ext {N : Nat} {a b : FinSet N} (h : ∀ i, a.mem i = b.mem i) : a = b := by
  cases a; cases b
  congr
  funext i
  exact h i

/-- Count the number of indices `j < k` (with `k ≤ N`) where `s.mem ⟨j, _⟩ = true`. -/
def cardAux {N : Nat} (s : FinSet N) : (k : Nat) → k ≤ N → Nat
  | 0, _ => 0
  | k + 1, hk =>
    cardAux s k (Nat.le_of_succ_le hk) +
      if s.mem ⟨k, hk⟩ then 1 else 0

/-- Exact cardinality of a `FinSet N`. -/
def card {N : Nat} (s : FinSet N) : Nat :=
  cardAux s N (Nat.le_refl N)

theorem cardAux_le {N : Nat} (s : FinSet N) : ∀ (k : Nat) (hk : k ≤ N), cardAux s k hk ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    unfold cardAux
    have ih := cardAux_le s k (Nat.le_of_succ_le hk)
    cases s.mem ⟨k, hk⟩ <;> simp <;> omega

theorem card_le_N {N : Nat} (s : FinSet N) : card s ≤ N :=
  cardAux_le s N (Nat.le_refl N)

theorem cardAux_mono {N : Nat} {a b : FinSet N} (hab : subset a b) :
    ∀ (k : Nat) (hk : k ≤ N), cardAux a k hk ≤ cardAux b k hk
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    unfold cardAux
    have ih := cardAux_mono hab k (Nat.le_of_succ_le hk)
    cases ha : a.mem ⟨k, hk⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases b.mem ⟨k, hk⟩ <;> simp <;> omega
    · have hb : b.mem ⟨k, hk⟩ = true := hab ⟨k, hk⟩ ha
      simp [hb]
      omega

theorem card_mono {N : Nat} {a b : FinSet N} (hab : subset a b) :
    card a ≤ card b :=
  cardAux_mono hab N (Nat.le_refl N)

theorem cardAux_strict_mono {N : Nat} {a b : FinSet N} (hab : subset a b)
    (j : Fin N) (haj : a.mem j = false) (hbj : b.mem j = true) :
    ∀ (k : Nat) (hk : k ≤ N), j.val < k → cardAux a k hk < cardAux b k hk
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, hk, hlt => by
    unfold cardAux
    by_cases hjk : j.val = k
    · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk
      have ha' : a.mem ⟨k, hk⟩ = false := hj_eq ▸ haj
      have hb' : b.mem ⟨k, hk⟩ = true := hj_eq ▸ hbj
      have hle := cardAux_mono hab k (Nat.le_of_succ_le hk)
      simp [ha', hb']
      omega
    · have hlt' : j.val < k := by omega
      have ih := cardAux_strict_mono hab j haj hbj k (Nat.le_of_succ_le hk) hlt'
      cases ha : a.mem ⟨k, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases b.mem ⟨k, hk⟩ <;> simp <;> omega
      · have hb : b.mem ⟨k, hk⟩ = true := hab ⟨k, hk⟩ ha
        simp [hb]
        omega

theorem card_strict_mono {N : Nat} {a b : FinSet N} (hab : subset a b) (hne : a ≠ b) :
    card a < card b := by
  have hex : ∃ j : Fin N, a.mem j = false ∧ b.mem j = true := by
    apply Classical.byContradiction
    intro hall
    apply hne
    apply ext
    intro i
    cases ha : a.mem i
    · cases hb : b.mem i
      · rfl
      · exfalso; exact hall ⟨i, ha, hb⟩
    · exact (hab i ha).symm
  rcases hex with ⟨j, haj, hbj⟩
  exact cardAux_strict_mono hab j haj hbj N (Nat.le_refl N) j.isLt

theorem cardAux_empty {N : Nat} : ∀ (k : Nat) (hk : k ≤ N), cardAux (empty N) k hk = 0
  | 0, _ => rfl
  | k + 1, hk => by
    unfold cardAux
    rw [cardAux_empty k (Nat.le_of_succ_le hk)]
    rfl

theorem card_empty (N : Nat) : card (empty N) = 0 :=
  cardAux_empty N (Nat.le_refl N)

instance (N : Nat) : JoinSemilattice (FinSet N) where
  le := subset
  bot := empty N
  join := union
  le_refl _ _ h := h
  le_trans hab hbc i ha := hbc i (hab i ha)
  le_antisymm {a b} hab hba := by
    apply ext
    intro i
    cases ha : a.mem i <;> cases hb : b.mem i
    · rfl
    · have := hba i hb; rw [ha] at this; cases this
    · have := hab i ha; rw [hb] at this; cases this
    · rfl
  bot_le _ _ h := by cases h
  le_join_left a b i ha := by simp [union, ha]
  le_join_right a b i hb := by simp [union, hb]
  join_lub {a b c} hac hbc i h := by
    simp only [union, Bool.or_eq_true] at h
    cases h with
    | inl ha => exact hac i ha
    | inr hb => exact hbc i hb

instance (N : Nat) : FiniteHeight (FinSet N) where
  rank := card
  maxHeight := N
  rank_le_max := card_le_N
  rank_strict_mono := card_strict_mono

/-- Existential membership predicate (`.any`). -/
def anyAux {N : Nat} (p : Fin N → Bool) (s : FinSet N) : (k : Nat) → k ≤ N → Bool
  | 0, _ => false
  | k + 1, hk => anyAux p s k (Nat.le_of_succ_le hk) || (s.mem ⟨k, hk⟩ && p ⟨k, hk⟩)

def any {N : Nat} (p : Fin N → Bool) (s : FinSet N) : Bool :=
  anyAux p s N (Nat.le_refl N)

theorem anyAux_mono {N : Nat} (p : Fin N → Bool) {a b : FinSet N} (hab : subset a b) :
    ∀ (k : Nat) (hk : k ≤ N), anyAux p a k hk = true → anyAux p b k hk = true
  | 0, _, h => by cases h
  | k + 1, hk, h => by
    unfold anyAux at h ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    cases h with
    | inl h1 => exact Or.inl (anyAux_mono p hab k (Nat.le_of_succ_le hk) h1)
    | inr h2 => exact Or.inr ⟨hab ⟨k, hk⟩ h2.1, h2.2⟩

theorem any_mono {N : Nat} (p : Fin N → Bool) {a b : FinSet N} (hab : subset a b) :
    any p a = true → any p b = true :=
  anyAux_mono p hab N (Nat.le_refl N)

/-- Threshold cardinality predicate (`card s ≥ t`), monotone in `s`. -/
def thresholdGe {N : Nat} (t : Nat) (s : FinSet N) : Bool :=
  decide (t ≤ card s)

theorem thresholdGe_mono {N : Nat} (t : Nat) {a b : FinSet N} (hab : subset a b) :
    thresholdGe t a = true → thresholdGe t b = true := by
  intro h
  simp only [thresholdGe, decide_eq_true_eq] at h ⊢
  exact Nat.le_trans h (card_mono hab)

/-- Exact cardinality predicate (`card s == k`), NON-monotone in `s`. -/
def countEq {N : Nat} (k : Nat) (s : FinSet N) : Bool :=
  decide (card s = k)

/-- Upper cardinality predicate (`card s < k`), NON-monotone in `s`. -/
def countLt {N : Nat} (k : Nat) (s : FinSet N) : Bool :=
  decide (card s < k)

/-- Negated membership predicate (`!s.contains(k)`), NON-monotone in `s`. -/
def notContains {N : Nat} (k : Fin N) (s : FinSet N) : Bool :=
  !(s.mem k)

end FinSet

/-- Key-to-value map (`Fin N → Option Nat`) ordered by definedness extension,
    modeling Zed's `Map(K, V)` where `none` represents `#notFound`. -/
structure KeyMap (N : Nat) where
  lookup : Fin N → Option Nat

namespace KeyMap

def empty (N : Nat) : KeyMap N := ⟨fun _ => none⟩

def set {N : Nat} (k : Fin N) (v : Nat) (m : KeyMap N) : KeyMap N :=
  ⟨fun i => if i = k then some v else m.lookup i⟩

/-- Definedness extension order: every key present in `m₁` remains present with the same value in `m₂`. -/
def extendsMap {N : Nat} (m₁ m₂ : KeyMap N) : Prop :=
  ∀ k v, m₁.lookup k = some v → m₂.lookup k = some v

theorem extendsMap_refl {N : Nat} (m : KeyMap N) : extendsMap m m :=
  fun _ _ h => h

theorem extendsMap_trans {N : Nat} {m₁ m₂ m₃ : KeyMap N}
    (h12 : extendsMap m₁ m₂) (h23 : extendsMap m₂ m₃) : extendsMap m₁ m₃ :=
  fun k v h => h23 k v (h12 k v h)

theorem empty_extends {N : Nat} (m : KeyMap N) : extendsMap (empty N) m :=
  fun _ _ h => by cases h

/-- Semantics of Zed's `m[k] else #notFound -> fallback`. -/
def lookupElseNotFound {N : Nat} (m : KeyMap N) (k : Fin N) (fallback : Nat) : Nat :=
  match m.lookup k with
  | some v => v
  | none => fallback

end KeyMap

/-! ### Asynchronous / Chaotic Monotone Fixpoint Schedules & Confluence -/

/-- State of an asynchronous chaotic execution of a monotone operator `f` on `α`. -/
structure AsyncState (α : Type) where
  cur : α

/-- One asynchronous monotone step: joins `cur` with a subset of new facts `δ ≤ f cur`.
    This models arbitrary out-of-order message arrival and incremental worker updates
    without synchronization barriers. -/
def AsyncStep {α : Type} [JoinSemilattice α] (f : α → α) (s s' : AsyncState α) : Prop :=
  ∃ δ : α, JoinSemilattice.le δ (f s.cur) ∧ s'.cur = JoinSemilattice.join s.cur δ

/-- Reflexive-transitive closure of asynchronous monotone steps. -/
inductive AsyncTrace {α : Type} [JoinSemilattice α] (f : α → α) :
    AsyncState α → AsyncState α → Prop
  | refl (s : AsyncState α) : AsyncTrace f s s
  | step {s₁ s₂ s₃ : AsyncState α} :
      AsyncStep f s₁ s₂ → AsyncTrace f s₂ s₃ → AsyncTrace f s₁ s₃

/-- A state is quiescent when applying `f` discovers no new facts (`f s.cur ≤ s.cur`). -/
def IsQuiescent {α : Type} [JoinSemilattice α] (f : α → α) (s : AsyncState α) : Prop :=
  JoinSemilattice.le (f s.cur) s.cur

theorem asyncStep_inflationary {α : Type} [JoinSemilattice α] {f : α → α}
    {s s' : AsyncState α} (h : AsyncStep f s s') :
    JoinSemilattice.le s.cur s'.cur := by
  rcases h with ⟨δ, _, hcur⟩
  rw [hcur]
  exact JoinSemilattice.le_join_left s.cur δ

theorem asyncStep_preserves_le_lfp {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) {s s' : AsyncState α}
    (hle : JoinSemilattice.le s.cur (kleeneLfp f))
    (hstep : AsyncStep f s s') :
    JoinSemilattice.le s'.cur (kleeneLfp f) := by
  rcases hstep with ⟨δ, hδ, hcur⟩
  rw [hcur]
  apply JoinSemilattice.join_lub hle
  have hfl : f (kleeneLfp f) = kleeneLfp f := kleene_lfp_is_fixpoint hf
  exact JoinSemilattice.le_trans hδ (hfl ▸ hf hle)

theorem asyncTrace_preserves_le_lfp {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) {s₁ s₂ : AsyncState α}
    (htr : AsyncTrace f s₁ s₂)
    (hle : JoinSemilattice.le s₁.cur (kleeneLfp f)) :
    JoinSemilattice.le s₂.cur (kleeneLfp f) := by
  induction htr with
  | refl _ => exact hle
  | step hstep _ ih => exact ih (asyncStep_preserves_le_lfp hf hle hstep)

theorem async_quiescent_eq_lfp {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) {s : AsyncState α}
    (htr : AsyncTrace f ⟨JoinSemilattice.bot⟩ s)
    (hq : IsQuiescent f s) :
    s.cur = kleeneLfp f :=
  JoinSemilattice.le_antisymm
    (asyncTrace_preserves_le_lfp hf htr (JoinSemilattice.bot_le _))
    (kleene_lfp_is_least hf hq)

/-- Barrier-free chaotic confluence (CALM theorem for monotone `fix` loops):
    any two asynchronous schedules starting from `bot` that reach quiescence
    converge to the exact same state (`kleeneLfp f`), with zero barriers. -/
theorem chaotic_confluence_barrier_free {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) {s₁ s₂ : AsyncState α}
    (htr₁ : AsyncTrace f ⟨JoinSemilattice.bot⟩ s₁) (hq₁ : IsQuiescent f s₁)
    (htr₂ : AsyncTrace f ⟨JoinSemilattice.bot⟩ s₂) (hq₂ : IsQuiescent f s₂) :
    s₁.cur = s₂.cur := by
  rw [async_quiescent_eq_lfp hf htr₁ hq₁, async_quiescent_eq_lfp hf htr₂ hq₂]

/-- Strict asynchronous trace counting strictly increasing progress steps. -/
inductive StrictAsyncTrace {α : Type} [JoinSemilattice α] (f : α → α) :
    Nat → AsyncState α → AsyncState α → Prop
  | zero (s : AsyncState α) : StrictAsyncTrace f 0 s s
  | succ {n : Nat} {s₁ s₂ s₃ : AsyncState α} :
      AsyncStep f s₁ s₂ → s₁.cur ≠ s₂.cur →
      StrictAsyncTrace f n s₂ s₃ → StrictAsyncTrace f (n + 1) s₁ s₃

theorem strictAsyncTrace_rank_increase {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} {n : Nat} {s₁ s₂ : AsyncState α}
    (htr : StrictAsyncTrace f n s₁ s₂) :
    FiniteHeight.rank s₁.cur + n ≤ FiniteHeight.rank s₂.cur := by
  induction htr with
  | zero _ => omega
  | @succ k s₁ s₂ s₃ hstep hne _ ih =>
    have hlt : FiniteHeight.rank s₁.cur < FiniteHeight.rank s₂.cur :=
      FiniteHeight.rank_strict_mono (asyncStep_inflationary hstep) hne
    omega

/-- Progress & termination bound: no strict chaotic trace can exceed `maxHeight` steps. -/
theorem chaotic_strict_steps_bounded {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} {n : Nat} {s₁ s₂ : AsyncState α}
    (htr : StrictAsyncTrace f n s₁ s₂) :
    n ≤ FiniteHeight.maxHeight (α := α) := by
  have h1 := strictAsyncTrace_rank_increase htr
  have h2 := FiniteHeight.rank_le_max s₂.cur
  omega

/-! ============================================================================
    Part 2: Zed's CALM Operator Vocabulary, `fix` vs `gen` Loop Classifier,
            Witness Exactness, Cross-Module Evidence, & Operational Semantics
    ============================================================================ -/

/-- Non-monotone commitment barrier category forcing time-ordered `gen` execution
    (mirrors `CommitKind` in `zed/selfhost/check/calm_verdict.zed`). -/
inductive CommitKind where
  | absence
  | ordering
  | choice
  | finalAggregation
  deriving DecidableEq, Repr

/-- Exact non-monotone witness pattern forcing time-ordered `gen` execution
    (mirrors `GenWitness` in `zed/selfhost/check/calm_verdict.zed`). -/
inductive GenWitness where
  | negationGuard
  | countExact
  | setDifference
  | antiJoin
  | elseNotFound
  | nonMonotoneCall
  | unboundedHeight
  | orderingBarrier
  deriving DecidableEq, Repr

/-- Proved join-semilattice reducers eligible for coordination-free Pen-Lane (`#penFix`). -/
inductive SemiReducer where
  | max
  | min
  | boolOr
  | setUnion
  deriving DecidableEq, Repr

/-- Verification-ladder evidence grade (`#testGrade` NEVER substitutes for `#proofGrade`). -/
inductive EvidenceGrade where
  | proofGrade
  | testGrade
  | unverified
  deriving DecidableEq, Repr

/-- Deployment target governing commitment signer selection. -/
inductive TargetKind where
  | local
  | cluster
  deriving DecidableEq, Repr

/-- Structured commitment-lane signer classification on every commitment-lane edge. -/
inductive CommitSigner where
  | singleOwner
  | quorum (k : Nat)
  | witness
  | escrow (share : Nat)
  | localRuntime
  deriving DecidableEq, Repr

/-- Classified operator vocabulary for Zed expressions, loops, edges, and function bodies
    (mirrors `CalmOp` in `zed/selfhost/check/calm_verdict.zed`). -/
inductive CalmOp where
  | opWhere
  | opMap
  | opFlatMap
  | opInnerJoin
  | opSemiReduce (r : SemiReducer)
  | opAny
  | opThresholdGe (t : Nat)
  | opMonotoneCall (grade : EvidenceGrade)
  | opNotContains
  | opAll
  | opCountEq (k : Nat)
  | opCountLt (k : Nat)
  | opSetDiff
  | opAntiJoin
  | opOuterJoin
  | opElseNotFound
  | opFirst
  | opLatestPerKey
  | opTopK (k : Nat)
  | opConflictingWrite (hasAci : Bool)
  | opFinalSum
  | opFinalGroupCount
  | opUnknown
  deriving DecidableEq, Repr

/-- Execution lane verdict: `#penFix` (coordination-free) or `#commitGen(kind)`. -/
inductive CalmLane where
  | penFix
  | commitGen (kind : CommitKind)
  deriving DecidableEq, Repr

/-- Loop descriptor audited by `classifyLoop` under `design/03-04 §4.6` fail-closed rules. -/
structure CalmLoopSpec where
  ops : List CalmOp
  hasActiveStop : Bool
  hasStepClockRead : Bool
  hasAccWitness : Bool
  hasLooseFailureAtoms : Bool
  deriving DecidableEq, Repr

/-- Exportable Datafun-style `@monotone` `#evidence` arrow summary across module boundaries. -/
structure ExportedMonotoneArrow where
  domainLattice : Nat
  codomainLattice : Nat
  grade : EvidenceGrade
  isEvidenceFacet : Bool
  deriving DecidableEq, Repr

/-- Function signature and body summary checked by `classifyFnSig` and `checkMonotoneFnExport`. -/
structure CalmFnSig where
  annotatedMonotone : Bool
  declaredGrade : EvidenceGrade
  bodyOps : List CalmOp
  callees : List ExportedMonotoneArrow
  deriving DecidableEq, Repr

/-- Maps each `CommitKind` to its default `#cluster` commitment signer. -/
def defaultCommitSigner : CommitKind → CommitSigner
  | .absence => .quorum 2
  | .ordering => .singleOwner
  | .choice => .escrow 1
  | .finalAggregation => .witness

/-- Resolves the commitment signer facet for a target and optional override. -/
def resolveSigner (kind : CommitKind) (target : TargetKind)
    (override : Option CommitSigner) : CommitSigner :=
  match target with
  | .local =>
    match override with
    | none => .localRuntime
    | some ov => ov
  | .cluster =>
    match override with
    | none => defaultCommitSigner kind
    | some ov => ov

/-- Returns `true` iff `arrow` carries proved `@monotone` `#evidence` for cross-module streaming. -/
def arrowHasProofEvidence (arrow : ExportedMonotoneArrow) : Bool :=
  match arrow.grade with
  | .proofGrade => arrow.isEvidenceFacet && arrow.domainLattice != 0 && arrow.codomainLattice != 0
  | .testGrade => false
  | .unverified => false

/-- Returns the exact `GenWitness` forcing `gen` for `op`, or `none` when Pen-Lane monotone. -/
def classifyOpWitness : CalmOp → Option GenWitness
  | .opWhere => none
  | .opMap => none
  | .opFlatMap => none
  | .opInnerJoin => none
  | .opSemiReduce _ => none
  | .opAny => none
  | .opThresholdGe _ => none
  | .opMonotoneCall grade =>
    match grade with
    | .proofGrade => none
    | .testGrade => some .nonMonotoneCall
    | .unverified => some .nonMonotoneCall
  | .opConflictingWrite hasAci =>
    if hasAci then none else some .nonMonotoneCall
  | .opNotContains => some .negationGuard
  | .opAll => some .negationGuard
  | .opCountEq _ => some .countExact
  | .opCountLt _ => some .countExact
  | .opSetDiff => some .setDifference
  | .opAntiJoin => some .antiJoin
  | .opOuterJoin => some .antiJoin
  | .opElseNotFound => some .elseNotFound
  | .opFirst => some .orderingBarrier
  | .opLatestPerKey => some .orderingBarrier
  | .opTopK _ => some .orderingBarrier
  | .opFinalSum => some .countExact
  | .opFinalGroupCount => some .countExact
  | .opUnknown => some .nonMonotoneCall

/-- Classifies a single `CalmOp` fail-closed into `.penFix` or `.commitGen`. -/
def classifyOp : CalmOp → CalmLane
  | .opWhere => .penFix
  | .opMap => .penFix
  | .opFlatMap => .penFix
  | .opInnerJoin => .penFix
  | .opSemiReduce _ => .penFix
  | .opAny => .penFix
  | .opThresholdGe _ => .penFix
  | .opMonotoneCall grade =>
    match grade with
    | .proofGrade => .penFix
    | .testGrade => .commitGen .choice
    | .unverified => .commitGen .choice
  | .opNotContains => .commitGen .absence
  | .opAll => .commitGen .absence
  | .opCountEq _ => .commitGen .absence
  | .opCountLt _ => .commitGen .absence
  | .opSetDiff => .commitGen .absence
  | .opAntiJoin => .commitGen .absence
  | .opOuterJoin => .commitGen .absence
  | .opElseNotFound => .commitGen .absence
  | .opFirst => .commitGen .ordering
  | .opLatestPerKey => .commitGen .ordering
  | .opTopK _ => .commitGen .ordering
  | .opConflictingWrite hasAci =>
    if hasAci then .penFix else .commitGen .choice
  | .opFinalSum => .commitGen .finalAggregation
  | .opFinalGroupCount => .commitGen .finalAggregation
  | .opUnknown => .commitGen .choice

/-- Classifies a sequence of operators fail-closed, returning `.penFix` iff every op is `.penFix`. -/
def classifyExprOps : List CalmOp → CalmLane
  | [] => .penFix
  | op :: rest =>
    match classifyOp op with
    | .penFix => classifyExprOps rest
    | .commitGen k => .commitGen k

/-- Returns the first forcing `GenWitness` across `ops`, or `none` iff all ops are Pen-Lane monotone. -/
def classifyExprWitness : List CalmOp → Option GenWitness
  | [] => none
  | op :: rest =>
    match classifyOpWitness op with
    | none => classifyExprWitness rest
    | some w => some w

/-- Classifies a loop specification fail-closed into `.penFix` (`fix`) or `.commitGen` (`gen`). -/
def classifyLoop (spec : CalmLoopSpec) : CalmLane :=
  if spec.hasActiveStop then
    .commitGen .ordering
  else if spec.hasStepClockRead then
    .commitGen .ordering
  else if !spec.hasAccWitness then
    .commitGen .finalAggregation
  else if spec.hasLooseFailureAtoms then
    .commitGen .choice
  else
    classifyExprOps spec.ops

/-- Returns the exact `GenWitness` forcing `gen` for `spec`, or `none` iff Pen-Lane `fix`. -/
def classifyLoopWitness (spec : CalmLoopSpec) : Option GenWitness :=
  if spec.hasActiveStop || spec.hasStepClockRead then
    some .orderingBarrier
  else if !spec.hasAccWitness then
    some .unboundedHeight
  else if spec.hasLooseFailureAtoms then
    some .nonMonotoneCall
  else
    classifyExprWitness spec.ops

/-- Checks a list of cross-module callees for proved `@monotone` `#evidence`. -/
def classifyCallees : List ExportedMonotoneArrow → CalmLane
  | [] => .penFix
  | c :: rest =>
    if arrowHasProofEvidence c then classifyCallees rest else .commitGen .choice

/-- Classifies a function signature fail-closed over both its body ops and cross-module callees. -/
def classifyFnSig (sig : CalmFnSig) : CalmLane :=
  match classifyExprOps sig.bodyOps with
  | .penFix => classifyCallees sig.callees
  | .commitGen k => .commitGen k

/-- Verifies an exported `@monotone` function fail-closed and produces its `#proofGrade` summary. -/
def checkMonotoneFnExport (sig : CalmFnSig) (domLat codLat : Nat) :
    Option ExportedMonotoneArrow :=
  let gradeOk := match sig.declaredGrade with
    | .proofGrade => true
    | .testGrade => false
    | .unverified => false
  if !sig.annotatedMonotone || !gradeOk || domLat == 0 || codLat == 0 then
    none
  else
    match classifyFnSig sig with
    | .penFix =>
      some {
        domainLattice := domLat
        codomainLattice := codLat
        grade := .proofGrade
        isEvidenceFacet := true
      }
    | .commitGen _ => none

/-- Composes two exported `ExportedMonotoneArrow` summaries across module boundaries. -/
def composeMonotoneArrows (f g : ExportedMonotoneArrow) :
    Option ExportedMonotoneArrow :=
  if arrowHasProofEvidence f && arrowHasProofEvidence g &&
     f.codomainLattice == g.domainLattice then
    some {
      domainLattice := f.domainLattice
      codomainLattice := g.codomainLattice
      grade := .proofGrade
      isEvidenceFacet := true
    }
  else
    none

/-! ### Exactness & Soundness Theorems for the `fix` vs `gen` Classifier -/

theorem classifyOp_penFix_iff_witness_none (op : CalmOp) :
    classifyOp op = .penFix ↔ classifyOpWitness op = none := by
  cases op with
  | opMonotoneCall g => cases g <;> simp [classifyOp, classifyOpWitness]
  | opConflictingWrite b => cases b <;> simp [classifyOp, classifyOpWitness]
  | _ => simp [classifyOp, classifyOpWitness]

theorem classifyExprOps_penFix_iff_all_penFix (ops : List CalmOp) :
    classifyExprOps ops = .penFix ↔ ∀ op ∈ ops, classifyOp op = .penFix := by
  induction ops with
  | nil => simp [classifyExprOps]
  | cons hd tl ih =>
    constructor
    · intro h op hmem
      simp only [classifyExprOps] at h
      cases hhd : classifyOp hd with
      | penFix =>
        rw [hhd] at h
        cases hmem with
        | head => exact hhd
        | tail _ htl => exact (ih.mp h) op htl
      | commitGen k =>
        rw [hhd] at h
        cases h
    · intro hall
      have hhd : classifyOp hd = .penFix := hall hd (List.Mem.head tl)
      have htl : ∀ op ∈ tl, classifyOp op = .penFix :=
        fun op hm => hall op (List.Mem.tail hd hm)
      simp [classifyExprOps, hhd, ih.mpr htl]

theorem classifyExprOps_penFix_iff_witness_none (ops : List CalmOp) :
    classifyExprOps ops = .penFix ↔ classifyExprWitness ops = none := by
  induction ops with
  | nil => simp [classifyExprOps, classifyExprWitness]
  | cons hd tl ih =>
    simp only [classifyExprOps, classifyExprWitness]
    cases hhd : classifyOp hd with
    | penFix =>
      have hw : classifyOpWitness hd = none :=
        (classifyOp_penFix_iff_witness_none hd).mp hhd
      rw [hw]
      exact ih
    | commitGen k =>
      have hne : classifyOpWitness hd ≠ none := by
        intro hw
        have := (classifyOp_penFix_iff_witness_none hd).mpr hw
        rw [hhd] at this
        cases this
      cases hw : classifyOpWitness hd with
      | none => exact absurd hw hne
      | some w => simp

theorem classifyExprOps_append_penFix (ops₁ ops₂ : List CalmOp) :
    classifyExprOps (ops₁ ++ ops₂) = .penFix ↔
      classifyExprOps ops₁ = .penFix ∧ classifyExprOps ops₂ = .penFix := by
  rw [classifyExprOps_penFix_iff_all_penFix,
      classifyExprOps_penFix_iff_all_penFix,
      classifyExprOps_penFix_iff_all_penFix]
  constructor
  · intro h
    exact ⟨fun op hm => h op (List.mem_append_left ops₂ hm),
           fun op hm => h op (List.mem_append_right ops₁ hm)⟩
  · intro ⟨h1, h2⟩ op hm
    rcases List.mem_append.mp hm with hm1 | hm2
    · exact h1 op hm1
    · exact h2 op hm2

/-- Complete characterization of when `classifyLoop` admits coordination-free `fix`. -/
theorem classifyLoop_penFix_iff (spec : CalmLoopSpec) :
    classifyLoop spec = .penFix ↔
      spec.hasActiveStop = false ∧
      spec.hasStepClockRead = false ∧
      spec.hasAccWitness = true ∧
      spec.hasLooseFailureAtoms = false ∧
      (∀ op ∈ spec.ops, classifyOp op = .penFix) := by
  unfold classifyLoop
  cases hs : spec.hasActiveStop <;>
  cases hc : spec.hasStepClockRead <;>
  cases ha : spec.hasAccWitness <;>
  cases hl : spec.hasLooseFailureAtoms <;>
  simp [classifyExprOps_penFix_iff_all_penFix]

/-- Exact witness soundness: `classifyLoop` returns `.penFix` iff `classifyLoopWitness` is `none`. -/
theorem classifyLoop_penFix_iff_witness_none (spec : CalmLoopSpec) :
    classifyLoop spec = .penFix ↔ classifyLoopWitness spec = none := by
  unfold classifyLoop classifyLoopWitness
  cases hs : spec.hasActiveStop <;>
  cases hc : spec.hasStepClockRead <;>
  cases ha : spec.hasAccWitness <;>
  cases hl : spec.hasLooseFailureAtoms <;>
  simp [classifyExprOps_penFix_iff_witness_none]

theorem classifyCallees_penFix_iff (cs : List ExportedMonotoneArrow) :
    classifyCallees cs = .penFix ↔ ∀ c ∈ cs, arrowHasProofEvidence c = true := by
  induction cs with
  | nil => simp [classifyCallees]
  | cons hd tl ih =>
    simp only [classifyCallees]
    cases hhd : arrowHasProofEvidence hd with
    | true =>
      simp only [↓reduceIte, ih]
      constructor
      · intro h c hm
        cases hm with
        | head => exact hhd
        | tail _ htl => exact h c htl
      · intro h c hm
        exact h c (List.Mem.tail hd hm)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      intro hall
      have := hall hd (List.Mem.head tl)
      rw [hhd] at this
      cases this

theorem classifyFnSig_penFix_iff (sig : CalmFnSig) :
    classifyFnSig sig = .penFix ↔
      (∀ op ∈ sig.bodyOps, classifyOp op = .penFix) ∧
      (∀ c ∈ sig.callees, arrowHasProofEvidence c = true) := by
  unfold classifyFnSig
  cases hb : classifyExprOps sig.bodyOps with
  | penFix =>
    rw [classifyCallees_penFix_iff]
    constructor
    · intro h
      exact ⟨(classifyExprOps_penFix_iff_all_penFix sig.bodyOps).mp hb, h⟩
    · intro ⟨_, hc⟩
      exact hc
  | commitGen k =>
    constructor
    · intro h; cases h
    · intro ⟨hbody, _⟩
      have := (classifyExprOps_penFix_iff_all_penFix sig.bodyOps).mpr hbody
      rw [hb] at this
      cases this

/-- Export soundness: any exported `@monotone` arrow is strictly `#proofGrade`,
    carries `#evidence`, has non-zero domain/codomain lattices, and every body op
    and cross-module callee is proved monotone. -/
theorem checkMonotoneFnExport_sound (sig : CalmFnSig) (domLat codLat : Nat)
    (arr : ExportedMonotoneArrow)
    (h : checkMonotoneFnExport sig domLat codLat = some arr) :
    arrowHasProofEvidence arr = true ∧
    arr.grade = .proofGrade ∧
    arr.isEvidenceFacet = true ∧
    (∀ op ∈ sig.bodyOps, classifyOp op = .penFix) ∧
    (∀ c ∈ sig.callees, arrowHasProofEvidence c = true) := by
  unfold checkMonotoneFnExport at h
  cases han : sig.annotatedMonotone <;>
  cases hg : sig.declaredGrade <;>
  simp only [han, hg, Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or,
             ↓reduceIte, reduceCtorEq] at h
  by_cases hdom : domLat == 0
  · simp [hdom] at h
  · by_cases hcod : codLat == 0
    · simp [hdom, hcod] at h
    · simp only [hdom, hcod, Bool.false_or] at h
      cases hsig : classifyFnSig sig with
      | commitGen k => rw [hsig] at h; cases h
      | penFix =>
        rw [hsig] at h
        injection h with harr
        subst harr
        have hdom_ne : (domLat != 0) = true := by
          simp only [bne, Bool.not_eq_true']
          cases hbeq : (domLat == 0)
          · rfl
          · exact absurd hbeq hdom
        have hcod_ne : (codLat != 0) = true := by
          simp only [bne, Bool.not_eq_true']
          cases hbeq : (codLat == 0)
          · rfl
          · exact absurd hbeq hcod
        have ⟨hb, hc⟩ := (classifyFnSig_penFix_iff sig).mp hsig
        exact ⟨by simp [arrowHasProofEvidence, hdom_ne, hcod_ne], rfl, rfl, hb, hc⟩

/-- Cross-module arrow composition preserves `#proofGrade` evidence and lattice types. -/
theorem composeMonotoneArrows_sound (f g h : ExportedMonotoneArrow)
    (hcomp : composeMonotoneArrows f g = some h) :
    arrowHasProofEvidence f = true ∧
    arrowHasProofEvidence g = true ∧
    f.codomainLattice = g.domainLattice ∧
    h.domainLattice = f.domainLattice ∧
    h.codomainLattice = g.codomainLattice ∧
    arrowHasProofEvidence h = true := by
  unfold composeMonotoneArrows at hcomp
  by_cases hcond : (arrowHasProofEvidence f && arrowHasProofEvidence g &&
                    (f.codomainLattice == g.domainLattice)) = true
  · simp only [hcond, ↓reduceIte, Option.some.injEq] at hcomp
    subst hcomp
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hf, hg⟩, hlat⟩
    have hf_dom : (f.domainLattice != 0) = true := by
      unfold arrowHasProofEvidence at hf
      cases hfg : f.grade <;> rw [hfg] at hf <;> simp_all
    have hg_cod : (g.codomainLattice != 0) = true := by
      unfold arrowHasProofEvidence at hg
      cases hgg : g.grade <;> rw [hgg] at hg <;> simp_all
    exact ⟨hf, hg, hlat, rfl, rfl, by simp [arrowHasProofEvidence, hf_dom, hg_cod]⟩
  · simp [hcond] at hcomp

/-! ### Operational Semantics of Pen-Lane Pipelines vs Time-Ordered `gen` Loops -/

/-- Semantic interpretation environment for Pen-Lane set transformers over `FinSet N`. -/
structure PenEnv (N : Nat) where
  pred : Fin N → Bool
  mapFn : Fin N → Fin N
  flatMapFn : Fin N → FinSet N
  joinRel : FinSet N
  auxSet : FinSet N
  provedCall : FinSet N → FinSet N
  provedCall_mono : Monotone provedCall

/-- Check whether `y` is in the image of `s` under `f` (bounded over `Fin N`). -/
def imageMemAux {N : Nat} (f : Fin N → Fin N) (s : FinSet N) (y : Fin N) :
    (k : Nat) → k ≤ N → Bool
  | 0, _ => false
  | k + 1, hk =>
    imageMemAux f s y k (Nat.le_of_succ_le hk) ||
      (s.mem ⟨k, hk⟩ && decide (f ⟨k, hk⟩ = y))

def imageSet {N : Nat} (f : Fin N → Fin N) (s : FinSet N) : FinSet N :=
  ⟨fun y => imageMemAux f s y N (Nat.le_refl N)⟩

theorem imageMemAux_mono {N : Nat} (f : Fin N → Fin N) {a b : FinSet N}
    (hab : FinSet.subset a b) (y : Fin N) :
    ∀ (k : Nat) (hk : k ≤ N), imageMemAux f a y k hk = true → imageMemAux f b y k hk = true
  | 0, _, h => by cases h
  | k + 1, hk, h => by
    unfold imageMemAux at h ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    cases h with
    | inl h1 => exact Or.inl (imageMemAux_mono f hab y k (Nat.le_of_succ_le hk) h1)
    | inr h2 => exact Or.inr ⟨hab ⟨k, hk⟩ h2.1, h2.2⟩

theorem imageSet_mono {N : Nat} (f : Fin N → Fin N) : Monotone (imageSet f) := by
  intro a b hab y hy
  exact imageMemAux_mono f hab y N (Nat.le_refl N) hy

/-- Flat-map union over `FinSet N`. -/
def flatMapMemAux {N : Nat} (f : Fin N → FinSet N) (s : FinSet N) (y : Fin N) :
    (k : Nat) → k ≤ N → Bool
  | 0, _ => false
  | k + 1, hk =>
    flatMapMemAux f s y k (Nat.le_of_succ_le hk) ||
      (s.mem ⟨k, hk⟩ && (f ⟨k, hk⟩).mem y)

def flatMapSet {N : Nat} (f : Fin N → FinSet N) (s : FinSet N) : FinSet N :=
  ⟨fun y => flatMapMemAux f s y N (Nat.le_refl N)⟩

theorem flatMapMemAux_mono {N : Nat} (f : Fin N → FinSet N) {a b : FinSet N}
    (hab : FinSet.subset a b) (y : Fin N) :
    ∀ (k : Nat) (hk : k ≤ N), flatMapMemAux f a y k hk = true → flatMapMemAux f b y k hk = true
  | 0, _, h => by cases h
  | k + 1, hk, h => by
    unfold flatMapMemAux at h ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    cases h with
    | inl h1 => exact Or.inl (flatMapMemAux_mono f hab y k (Nat.le_of_succ_le hk) h1)
    | inr h2 => exact Or.inr ⟨hab ⟨k, hk⟩ h2.1, h2.2⟩

theorem flatMapSet_mono {N : Nat} (f : Fin N → FinSet N) : Monotone (flatMapSet f) := by
  intro a b hab y hy
  exact flatMapMemAux_mono f hab y N (Nat.le_refl N) hy

/-- Concrete Pen-Lane set-transformer semantics for a single classified operator.
    Non-Pen-Lane operators are modeled as identity in the Pen-Lane evaluator because
    `classifyOp op = .penFix` strictly excludes them. -/
def evalPenOp {N : Nat} (env : PenEnv N) (op : CalmOp) (s : FinSet N) : FinSet N :=
  match op with
  | .opWhere => FinSet.filter env.pred s
  | .opMap => imageSet env.mapFn s
  | .opFlatMap => flatMapSet env.flatMapFn s
  | .opInnerJoin => FinSet.inter s env.joinRel
  | .opSemiReduce _ => FinSet.union s env.auxSet
  | .opAny => if FinSet.any env.pred s then env.auxSet else FinSet.empty N
  | .opThresholdGe t => if FinSet.thresholdGe t s then env.auxSet else FinSet.empty N
  | .opMonotoneCall .proofGrade => env.provedCall s
  | .opConflictingWrite true => FinSet.union s env.auxSet
  | _ => s

/-- Every operator accepted as `.penFix` has a proved monotone set-transformer semantics. -/
theorem evalPenOp_monotone {N : Nat} (env : PenEnv N) (op : CalmOp)
    (hpen : classifyOp op = .penFix) :
    Monotone (evalPenOp env op) := by
  cases op with
  | opWhere =>
    intro a b hab i hi
    simp only [evalPenOp, FinSet.filter, Bool.and_eq_true] at hi ⊢
    exact ⟨hab i hi.1, hi.2⟩
  | opMap =>
    exact imageSet_mono env.mapFn
  | opFlatMap =>
    exact flatMapSet_mono env.flatMapFn
  | opInnerJoin =>
    intro a b hab i hi
    simp only [evalPenOp, FinSet.inter, Bool.and_eq_true] at hi ⊢
    exact ⟨hab i hi.1, hi.2⟩
  | opSemiReduce _ =>
    intro a b hab i hi
    simp only [evalPenOp, FinSet.union, Bool.or_eq_true] at hi ⊢
    cases hi with
    | inl h1 => exact Or.inl (hab i h1)
    | inr h2 => exact Or.inr h2
  | opAny =>
    intro a b hab i hi
    simp only [evalPenOp] at hi ⊢
    cases ha : FinSet.any env.pred a
    · simp [ha, FinSet.empty] at hi
    · have hb := FinSet.any_mono env.pred hab ha
      simp [ha] at hi
      simp [hb, hi]
  | opThresholdGe t =>
    intro a b hab i hi
    simp only [evalPenOp] at hi ⊢
    cases ha : FinSet.thresholdGe t a
    · simp [ha, FinSet.empty] at hi
    · have hb := FinSet.thresholdGe_mono t hab ha
      simp [ha] at hi
      simp [hb, hi]
  | opMonotoneCall g =>
    cases g with
    | proofGrade => exact env.provedCall_mono
    | testGrade => simp [classifyOp] at hpen
    | unverified => simp [classifyOp] at hpen
  | opConflictingWrite hasAci =>
    cases hasAci with
    | true =>
      intro a b hab i hi
      simp only [evalPenOp, FinSet.union, Bool.or_eq_true] at hi ⊢
      cases hi with
      | inl h1 => exact Or.inl (hab i h1)
      | inr h2 => exact Or.inr h2
    | false => simp [classifyOp] at hpen
  | _ => simp [classifyOp] at hpen

/-- Pipeline evaluation of a sequence of Pen-Lane operators. -/
def evalPenPipeline {N : Nat} (env : PenEnv N) : List CalmOp → FinSet N → FinSet N
  | [], s => s
  | op :: rest, s => evalPenPipeline env rest (evalPenOp env op s)

/-- Composition soundness: any pipeline accepted by `classifyExprOps = .penFix`
    is monotone on `FinSet N`. -/
theorem evalPenPipeline_monotone {N : Nat} (env : PenEnv N) (ops : List CalmOp)
    (hpen : classifyExprOps ops = .penFix) :
    Monotone (evalPenPipeline env ops) := by
  induction ops with
  | nil =>
    intro a b hab
    exact hab
  | cons hd tl ih =>
    have hall := (classifyExprOps_penFix_iff_all_penFix (hd :: tl)).mp hpen
    have hhd : classifyOp hd = .penFix := hall hd (List.Mem.head tl)
    have htl : classifyExprOps tl = .penFix :=
      (classifyExprOps_penFix_iff_all_penFix tl).mpr (fun op hm => hall op (List.Mem.tail hd hm))
    intro a b hab
    exact ih htl (evalPenOp_monotone env hd hhd hab)

/-- End-to-end Loop Classifier Soundness Theorem:
    If `classifyLoop spec = .penFix`, then the loop body `evalPenPipeline env spec.ops`
    is monotone on `FinSet N`, converges to a unique least fixed point `kleeneLfp`,
    and is barrier-free chaotically confluent across all asynchronous schedules. -/
theorem classifyLoop_penFix_sound_chaotic_confluent {N : Nat} (env : PenEnv N)
    (spec : CalmLoopSpec) (hfix : classifyLoop spec = .penFix)
    {s₁ s₂ : AsyncState (FinSet N)}
    (htr₁ : AsyncTrace (evalPenPipeline env spec.ops) ⟨FinSet.empty N⟩ s₁)
    (hq₁ : IsQuiescent (evalPenPipeline env spec.ops) s₁)
    (htr₂ : AsyncTrace (evalPenPipeline env spec.ops) ⟨FinSet.empty N⟩ s₂)
    (hq₂ : IsQuiescent (evalPenPipeline env spec.ops) s₂) :
    s₁.cur = s₂.cur ∧ s₁.cur = kleeneLfp (evalPenPipeline env spec.ops) := by
  have ⟨_, _, _, _, hops⟩ := (classifyLoop_penFix_iff spec).mp hfix
  have hpipe : classifyExprOps spec.ops = .penFix :=
    (classifyExprOps_penFix_iff_all_penFix spec.ops).mpr hops
  have hmono : Monotone (evalPenPipeline env spec.ops) :=
    evalPenPipeline_monotone env spec.ops hpipe
  exact ⟨chaotic_confluence_barrier_free hmono htr₁ hq₁ htr₂ hq₂,
         async_quiescent_eq_lfp hmono htr₁ hq₁⟩

/-- Time-ordered `gen` loop evaluator with explicit step-clock `t` and active stop predicate. -/
def evalGenLoop {α : Type} (step : Nat → α → α) (stop : Nat → α → Bool) :
    Nat → Nat → α → α
  | 0, _, s => s
  | fuel + 1, t, s =>
    if stop t s then s else evalGenLoop step stop fuel (t + 1) (step t s)

theorem evalGenLoop_stops_immediately {α : Type} (step : Nat → α → α)
    (stop : Nat → α → Bool) (fuel t : Nat) (s : α) (hstop : stop t s = true) :
    evalGenLoop step stop (fuel + 1) t s = s := by
  simp [evalGenLoop, hstop]

theorem evalGenLoop_preserves_inv {α : Type} (P : α → Prop)
    (step : Nat → α → α) (stop : Nat → α → Bool)
    (hstep : ∀ t s, P s → P (step t s)) :
    ∀ fuel t s, P s → P (evalGenLoop step stop fuel t s)
  | 0, _, _, hp => hp
  | fuel + 1, t, s, hp => by
    unfold evalGenLoop
    cases stop t s
    · exact evalGenLoop_preserves_inv P step stop hstep fuel (t + 1) (step t s) (hstep t s hp)
    · exact hp


/-! ============================================================================
    Part 3: Cluster Non-Monotone Barrier Placement (`count`, Negation,
            `else #notFound`) & Commitment Signer Soundness
    ============================================================================ -/

/-- A cluster dataflow operator node scheduled in a Naiad/DBSP pipeline
    (mirrors `OperatorNode` in `zed/lib/cluster/naiad_ship.zed`). -/
structure ClusterOpNode where
  opId : Nat
  op : CalmOp
  partitionKey : Nat
  deriving DecidableEq, Repr

/-- An explicit CALM synchronization barrier placed immediately before a
    non-monotone operator (mirrors `CalmBarrier` in `zed/lib/cluster/naiad_ship.zed`). -/
structure CalmBarrier where
  beforeOpId : Nat
  epoch : Nat
  stage : Nat
  kind : CommitKind
  signer : CommitSigner
  deriving DecidableEq, Repr

/-- Complete CALM barrier placement plan for a cluster pipeline
    (mirrors `CalmPlan` in `zed/lib/cluster/naiad_ship.zed`). -/
structure CalmPlan where
  orderedOps : List Nat
  barriers : List CalmBarrier
  monotoneCount : Nat
  barrierCount : Nat
  finalStage : Nat
  deriving DecidableEq, Repr

/-- Dataflow edge descriptor audited by `classifyEdge`
    (mirrors `CalmEdgeSpec` in `zed/selfhost/check/calm_verdict.zed`). -/
structure CalmEdgeSpec where
  edgeId : Nat
  fromNode : Nat
  toNode : Nat
  ops : List CalmOp
  hasAccWitness : Bool
  target : TargetKind
  signerOverride : Option CommitSigner
  deriving DecidableEq, Repr

/-- Per-edge CALM verdict carrying lane, witness, commitment signer, and barrier flag. -/
structure CalmEdgeVerdict where
  edgeId : Nat
  fromNode : Nat
  toNode : Nat
  lane : CalmLane
  witness : Option GenWitness
  signer : Option CommitSigner
  needsBarrier : Bool
  deriving DecidableEq, Repr

/-- Classifies a dataflow edge into a per-edge `CalmEdgeVerdict`. -/
def classifyEdge (edge : CalmEdgeSpec) : CalmEdgeVerdict :=
  let lane : CalmLane :=
    if !edge.hasAccWitness then .commitGen .finalAggregation
    else classifyExprOps edge.ops
  let witness : Option GenWitness :=
    if !edge.hasAccWitness then some .unboundedHeight
    else classifyExprWitness edge.ops
  let signer : Option CommitSigner :=
    match lane with
    | .penFix => none
    | .commitGen kind => some (resolveSigner kind edge.target edge.signerOverride)
  let needsBarrier : Bool :=
    match lane with
    | .penFix => false
    | .commitGen _ => true
  { edgeId := edge.edgeId
    fromNode := edge.fromNode
    toNode := edge.toNode
    lane := lane
    witness := witness
    signer := signer
    needsBarrier := needsBarrier }

theorem classifyEdge_no_barrier_iff_penFix (edge : CalmEdgeSpec) :
    (classifyEdge edge).needsBarrier = false ↔ (classifyEdge edge).lane = .penFix := by
  unfold classifyEdge
  cases h : (if !edge.hasAccWitness then CalmLane.commitGen CommitKind.finalAggregation
             else classifyExprOps edge.ops) <;> simp

theorem classifyEdge_penFix_iff (edge : CalmEdgeSpec) :
    (classifyEdge edge).lane = .penFix ↔
      edge.hasAccWitness = true ∧ ∀ op ∈ edge.ops, classifyOp op = .penFix := by
  unfold classifyEdge
  cases ha : edge.hasAccWitness <;> simp [classifyExprOps_penFix_iff_all_penFix]

theorem classifyEdge_penFix_iff_witness_none (edge : CalmEdgeSpec) :
    (classifyEdge edge).lane = .penFix ↔ (classifyEdge edge).witness = none := by
  unfold classifyEdge
  cases ha : edge.hasAccWitness <;> simp [classifyExprOps_penFix_iff_witness_none]

theorem classifyEdge_cluster_barrier_has_signer (edge : CalmEdgeSpec)
    (hneed : (classifyEdge edge).needsBarrier = true) :
    ∃ s : CommitSigner, (classifyEdge edge).signer = some s := by
  unfold classifyEdge at hneed ⊢
  dsimp only at hneed ⊢
  cases h : (if !edge.hasAccWitness then CalmLane.commitGen CommitKind.finalAggregation
             else classifyExprOps edge.ops) with
  | penFix =>
    rw [h] at hneed
    cases hneed
  | commitGen k =>
    exact ⟨resolveSigner k edge.target edge.signerOverride, rfl⟩

/-- Structural accumulator for `planBarriers` matching `calm_plan_barriers`. -/
def planBarriersAux (epoch : Nat) (target : TargetKind)
    (stage : Nat) : List ClusterOpNode → CalmPlan
  | [] =>
    { orderedOps := []
      barriers := []
      monotoneCount := 0
      barrierCount := 0
      finalStage := stage }
  | node :: rest =>
    match classifyOp node.op with
    | .penFix =>
      let sub := planBarriersAux epoch target stage rest
      { orderedOps := node.opId :: sub.orderedOps
        barriers := sub.barriers
        monotoneCount := sub.monotoneCount + 1
        barrierCount := sub.barrierCount
        finalStage := sub.finalStage }
    | .commitGen kind =>
      let nextStage := stage + 1
      let b : CalmBarrier :=
        { beforeOpId := node.opId
          epoch := epoch
          stage := nextStage
          kind := kind
          signer := resolveSigner kind target none }
      let sub := planBarriersAux epoch target nextStage rest
      { orderedOps := node.opId :: sub.orderedOps
        barriers := b :: sub.barriers
        monotoneCount := sub.monotoneCount
        barrierCount := sub.barrierCount + 1
        finalStage := sub.finalStage }

/-- Place CALM synchronization barriers before every non-monotone operator in `ops`. -/
def planBarriers (ops : List ClusterOpNode) (epoch : Nat) (target : TargetKind) : CalmPlan :=
  planBarriersAux epoch target 0 ops

theorem planBarriersAux_orderedOps_length (epoch : Nat) (target : TargetKind) :
    ∀ (stage : Nat) (ops : List ClusterOpNode),
      (planBarriersAux epoch target stage ops).orderedOps.length = ops.length
  | _, [] => rfl
  | stage, node :: rest => by
    unfold planBarriersAux
    cases classifyOp node.op with
    | penFix =>
      simp [planBarriersAux_orderedOps_length epoch target stage rest]
    | commitGen _ =>
      simp [planBarriersAux_orderedOps_length epoch target (stage + 1) rest]

theorem planBarriers_orderedOps_length (ops : List ClusterOpNode) (epoch : Nat)
    (target : TargetKind) :
    (planBarriers ops epoch target).orderedOps.length = ops.length :=
  planBarriersAux_orderedOps_length epoch target 0 ops

/-- Conservation law: every operator is counted as either monotone or barriered. -/
theorem planBarriersAux_count_conservation (epoch : Nat) (target : TargetKind) :
    ∀ (stage : Nat) (ops : List ClusterOpNode),
      (planBarriersAux epoch target stage ops).monotoneCount +
      (planBarriersAux epoch target stage ops).barrierCount = ops.length
  | _, [] => rfl
  | stage, node :: rest => by
    unfold planBarriersAux
    cases classifyOp node.op with
    | penFix =>
      have ih := planBarriersAux_count_conservation epoch target stage rest
      simp only [List.length_cons]
      omega
    | commitGen _ =>
      have ih := planBarriersAux_count_conservation epoch target (stage + 1) rest
      simp only [List.length_cons]
      omega

theorem planBarriers_count_conservation (ops : List ClusterOpNode) (epoch : Nat)
    (target : TargetKind) :
    (planBarriers ops epoch target).monotoneCount +
    (planBarriers ops epoch target).barrierCount = ops.length :=
  planBarriersAux_count_conservation epoch target 0 ops

theorem planBarriersAux_barriers_length (epoch : Nat) (target : TargetKind) :
    ∀ (stage : Nat) (ops : List ClusterOpNode),
      (planBarriersAux epoch target stage ops).barriers.length =
      (planBarriersAux epoch target stage ops).barrierCount
  | _, [] => rfl
  | stage, node :: rest => by
    unfold planBarriersAux
    cases classifyOp node.op with
    | penFix => exact planBarriersAux_barriers_length epoch target stage rest
    | commitGen _ =>
      simp [planBarriersAux_barriers_length epoch target (stage + 1) rest]

theorem planBarriers_barriers_length_eq_count (ops : List ClusterOpNode) (epoch : Nat)
    (target : TargetKind) :
    (planBarriers ops epoch target).barriers.length =
    (planBarriers ops epoch target).barrierCount :=
  planBarriersAux_barriers_length epoch target 0 ops

theorem planBarriersAux_finalStage (epoch : Nat) (target : TargetKind) :
    ∀ (stage : Nat) (ops : List ClusterOpNode),
      (planBarriersAux epoch target stage ops).finalStage =
      stage + (planBarriersAux epoch target stage ops).barrierCount
  | _, [] => by simp [planBarriersAux]
  | stage, node :: rest => by
    unfold planBarriersAux
    cases classifyOp node.op with
    | penFix => exact planBarriersAux_finalStage epoch target stage rest
    | commitGen _ =>
      have ih := planBarriersAux_finalStage epoch target (stage + 1) rest
      simp only []
      omega

theorem planBarriers_finalStage_eq_barrierCount (ops : List ClusterOpNode) (epoch : Nat)
    (target : TargetKind) :
    (planBarriers ops epoch target).finalStage =
    (planBarriers ops epoch target).barrierCount := by
  have h := planBarriersAux_finalStage epoch target 0 ops
  unfold planBarriers
  omega

/-- Zero-barrier characterization: a pipeline requires zero barriers iff every
    operator is classified as coordination-free `.penFix`. -/
theorem planBarriersAux_zero_barriers_iff (epoch : Nat) (target : TargetKind) :
    ∀ (stage : Nat) (ops : List ClusterOpNode),
      (planBarriersAux epoch target stage ops).barrierCount = 0 ↔
      (∀ n ∈ ops, classifyOp n.op = .penFix)
  | _, [] => by simp [planBarriersAux]
  | stage, node :: rest => by
    unfold planBarriersAux
    cases h : classifyOp node.op with
    | penFix =>
      have ih := planBarriersAux_zero_barriers_iff epoch target stage rest
      simp only [ih]
      constructor
      · intro hall n hm
        cases hm with
        | head => exact h
        | tail _ htl => exact hall n htl
      · intro hall n hm
        exact hall n (List.Mem.tail node hm)
    | commitGen _ =>
      constructor
      · intro hc; simp at hc
      · intro hall
        have hnode := hall node (List.Mem.head rest)
        rw [h] at hnode
        cases hnode

theorem planBarriers_zero_barriers_iff_all_penFix (ops : List ClusterOpNode) (epoch : Nat)
    (target : TargetKind) :
    (planBarriers ops epoch target).barrierCount = 0 ↔
    (∀ n ∈ ops, classifyOp n.op = .penFix) :=
  planBarriersAux_zero_barriers_iff epoch target 0 ops

/-- Completeness of barrier placement: every non-monotone operator in `ops`
    has an explicit `CalmBarrier` placed directly before its `opId`. -/
theorem planBarriersAux_every_nonmonotone_has_barrier (epoch : Nat) (target : TargetKind) :
    ∀ (stage : Nat) (ops : List ClusterOpNode) (node : ClusterOpNode) (k : CommitKind),
      node ∈ ops → classifyOp node.op = .commitGen k →
      ∃ b ∈ (planBarriersAux epoch target stage ops).barriers,
        b.beforeOpId = node.opId ∧ b.epoch = epoch ∧ b.kind = k ∧
        b.signer = resolveSigner k target none
  | _, [], _, _, hmem, _ => by cases hmem
  | stage, hd :: tl, node, k, hmem, hcls => by
    unfold planBarriersAux
    cases hmem with
    | head =>
      simp only [hcls]
      exact ⟨{ beforeOpId := hd.opId
               epoch := epoch
               stage := stage + 1
               kind := k
               signer := resolveSigner k target none },
             List.Mem.head _, rfl, rfl, rfl, rfl⟩
    | tail _ htl =>
      cases hhd : classifyOp hd.op with
      | penFix =>
        exact planBarriersAux_every_nonmonotone_has_barrier epoch target stage tl node k htl hcls
      | commitGen k' =>
        rcases planBarriersAux_every_nonmonotone_has_barrier epoch target (stage + 1) tl node k htl hcls
          with ⟨b, hb, hid, hep, hk, hs⟩
        exact ⟨b, List.Mem.tail _ hb, hid, hep, hk, hs⟩

theorem planBarriers_every_nonmonotone_has_barrier (ops : List ClusterOpNode) (epoch : Nat)
    (target : TargetKind) (node : ClusterOpNode) (k : CommitKind)
    (hmem : node ∈ ops) (hcls : classifyOp node.op = .commitGen k) :
    ∃ b ∈ (planBarriers ops epoch target).barriers,
      b.beforeOpId = node.opId ∧ b.epoch = epoch ∧ b.kind = k ∧
      b.signer = resolveSigner k target none :=
  planBarriersAux_every_nonmonotone_has_barrier epoch target 0 ops node k hmem hcls

/-- Soundness of barrier placement (zero spurious barriers inside monotone cones):
    every barrier placed by `planBarriers` corresponds to a non-monotone operator in `ops`. -/
theorem planBarriersAux_only_nonmonotone_has_barrier (epoch : Nat) (target : TargetKind) :
    ∀ (stage : Nat) (ops : List ClusterOpNode) (b : CalmBarrier),
      b ∈ (planBarriersAux epoch target stage ops).barriers →
      ∃ node ∈ ops, node.opId = b.beforeOpId ∧ classifyOp node.op = .commitGen b.kind
  | _, [], _, hb => by simp [planBarriersAux] at hb
  | stage, hd :: tl, b, hb => by
    unfold planBarriersAux at hb
    cases hhd : classifyOp hd.op with
    | penFix =>
      simp only [hhd] at hb
      rcases planBarriersAux_only_nonmonotone_has_barrier epoch target stage tl b hb
        with ⟨node, hmem, hid, hcls⟩
      exact ⟨node, List.Mem.tail hd hmem, hid, hcls⟩
    | commitGen k =>
      simp only [hhd] at hb
      cases hb with
      | head =>
        exact ⟨hd, List.Mem.head tl, rfl, hhd⟩
      | tail _ htl =>
        rcases planBarriersAux_only_nonmonotone_has_barrier epoch target (stage + 1) tl b htl
          with ⟨node, hmem, hid, hcls⟩
        exact ⟨node, List.Mem.tail hd hmem, hid, hcls⟩

theorem planBarriers_only_nonmonotone_has_barrier (ops : List ClusterOpNode) (epoch : Nat)
    (target : TargetKind) (b : CalmBarrier)
    (hb : b ∈ (planBarriers ops epoch target).barriers) :
    ∃ node ∈ ops, node.opId = b.beforeOpId ∧ classifyOp node.op = .commitGen b.kind :=
  planBarriersAux_only_nonmonotone_has_barrier epoch target 0 ops b hb

/-- Dedicated barrier placement theorems for Zed's canonical non-monotone operators:
    `count == k`, `count < k`, negation (`!contains` / `all`), `else #notFound`, `setDiff`, `antiJoin`. -/
theorem barrier_placed_for_countEq (ops : List ClusterOpNode) (epoch : Nat)
    (node : ClusterOpNode) (k : Nat) (hmem : node ∈ ops) (hop : node.op = .opCountEq k) :
    ∃ b ∈ (planBarriers ops epoch .cluster).barriers,
      b.beforeOpId = node.opId ∧ b.kind = .absence ∧ b.signer = .quorum 2 := by
  have hcls : classifyOp node.op = .commitGen .absence := by rw [hop]; rfl
  rcases planBarriers_every_nonmonotone_has_barrier ops epoch .cluster node .absence hmem hcls
    with ⟨b, hb, hid, _, hk, hs⟩
  exact ⟨b, hb, hid, hk, hs⟩

theorem barrier_placed_for_countLt (ops : List ClusterOpNode) (epoch : Nat)
    (node : ClusterOpNode) (k : Nat) (hmem : node ∈ ops) (hop : node.op = .opCountLt k) :
    ∃ b ∈ (planBarriers ops epoch .cluster).barriers,
      b.beforeOpId = node.opId ∧ b.kind = .absence ∧ b.signer = .quorum 2 := by
  have hcls : classifyOp node.op = .commitGen .absence := by rw [hop]; rfl
  rcases planBarriers_every_nonmonotone_has_barrier ops epoch .cluster node .absence hmem hcls
    with ⟨b, hb, hid, _, hk, hs⟩
  exact ⟨b, hb, hid, hk, hs⟩

theorem barrier_placed_for_notContains (ops : List ClusterOpNode) (epoch : Nat)
    (node : ClusterOpNode) (hmem : node ∈ ops) (hop : node.op = .opNotContains) :
    ∃ b ∈ (planBarriers ops epoch .cluster).barriers,
      b.beforeOpId = node.opId ∧ b.kind = .absence ∧ b.signer = .quorum 2 := by
  have hcls : classifyOp node.op = .commitGen .absence := by rw [hop]; rfl
  rcases planBarriers_every_nonmonotone_has_barrier ops epoch .cluster node .absence hmem hcls
    with ⟨b, hb, hid, _, hk, hs⟩
  exact ⟨b, hb, hid, hk, hs⟩

theorem barrier_placed_for_all (ops : List ClusterOpNode) (epoch : Nat)
    (node : ClusterOpNode) (hmem : node ∈ ops) (hop : node.op = .opAll) :
    ∃ b ∈ (planBarriers ops epoch .cluster).barriers,
      b.beforeOpId = node.opId ∧ b.kind = .absence ∧ b.signer = .quorum 2 := by
  have hcls : classifyOp node.op = .commitGen .absence := by rw [hop]; rfl
  rcases planBarriers_every_nonmonotone_has_barrier ops epoch .cluster node .absence hmem hcls
    with ⟨b, hb, hid, _, hk, hs⟩
  exact ⟨b, hb, hid, hk, hs⟩

theorem barrier_placed_for_elseNotFound (ops : List ClusterOpNode) (epoch : Nat)
    (node : ClusterOpNode) (hmem : node ∈ ops) (hop : node.op = .opElseNotFound) :
    ∃ b ∈ (planBarriers ops epoch .cluster).barriers,
      b.beforeOpId = node.opId ∧ b.kind = .absence ∧ b.signer = .quorum 2 := by
  have hcls : classifyOp node.op = .commitGen .absence := by rw [hop]; rfl
  rcases planBarriers_every_nonmonotone_has_barrier ops epoch .cluster node .absence hmem hcls
    with ⟨b, hb, hid, _, hk, hs⟩
  exact ⟨b, hb, hid, hk, hs⟩

theorem barrier_placed_for_setDiff (ops : List ClusterOpNode) (epoch : Nat)
    (node : ClusterOpNode) (hmem : node ∈ ops) (hop : node.op = .opSetDiff) :
    ∃ b ∈ (planBarriers ops epoch .cluster).barriers,
      b.beforeOpId = node.opId ∧ b.kind = .absence ∧ b.signer = .quorum 2 := by
  have hcls : classifyOp node.op = .commitGen .absence := by rw [hop]; rfl
  rcases planBarriers_every_nonmonotone_has_barrier ops epoch .cluster node .absence hmem hcls
    with ⟨b, hb, hid, _, hk, hs⟩
  exact ⟨b, hb, hid, hk, hs⟩

/-- Strict stage ordering: all barriers emitted by `planBarriersAux` have stage `> stage`. -/
theorem planBarriersAux_stages_gt (epoch : Nat) (target : TargetKind) :
    ∀ (stage : Nat) (ops : List ClusterOpNode) (b : CalmBarrier),
      b ∈ (planBarriersAux epoch target stage ops).barriers → stage < b.stage
  | _, [], _, hb => by simp [planBarriersAux] at hb
  | stage, hd :: tl, b, hb => by
    unfold planBarriersAux at hb
    cases hhd : classifyOp hd.op with
    | penFix =>
      simp only [hhd] at hb
      exact planBarriersAux_stages_gt epoch target stage tl b hb
    | commitGen _ =>
      simp only [hhd] at hb
      cases hb with
      | head => simp only []; omega
      | tail _ htl =>
        have h := planBarriersAux_stages_gt epoch target (stage + 1) tl b htl
        omega

/-- Strictly increasing stage predicate on a list of `CalmBarrier`s. -/
def StagesStrictlyIncreasing : List CalmBarrier → Prop
  | [] => True
  | [_] => True
  | b₁ :: b₂ :: rest => b₁.stage < b₂.stage ∧ StagesStrictlyIncreasing (b₂ :: rest)

theorem planBarriersAux_stages_strictly_increasing (epoch : Nat) (target : TargetKind) :
    ∀ (stage : Nat) (ops : List ClusterOpNode),
      StagesStrictlyIncreasing (planBarriersAux epoch target stage ops).barriers
  | _, [] => trivial
  | stage, hd :: tl => by
    unfold planBarriersAux
    cases hhd : classifyOp hd.op with
    | penFix => exact planBarriersAux_stages_strictly_increasing epoch target stage tl
    | commitGen _ =>
      dsimp only
      have ih := planBarriersAux_stages_strictly_increasing epoch target (stage + 1) tl
      cases hsub : (planBarriersAux epoch target (stage + 1) tl).barriers with
      | nil => trivial
      | cons b₂ rest =>
        constructor
        · have hgt := planBarriersAux_stages_gt epoch target (stage + 1) tl b₂
            (hsub ▸ List.Mem.head rest)
          exact hgt
        · rw [hsub] at ih
          exact ih

theorem planBarriers_stages_strictly_increasing (ops : List ClusterOpNode) (epoch : Nat)
    (target : TargetKind) :
    StagesStrictlyIncreasing (planBarriers ops epoch target).barriers :=
  planBarriersAux_stages_strictly_increasing epoch target 0 ops

/-- Cluster signer safety: for `#cluster` targets, `planBarriers` never assigns `#localRuntime`. -/
theorem planBarriersAux_cluster_never_localRuntime (epoch : Nat) :
    ∀ (stage : Nat) (ops : List ClusterOpNode) (b : CalmBarrier),
      b ∈ (planBarriersAux epoch .cluster stage ops).barriers →
      b.signer ≠ .localRuntime
  | _, [], _, hb => by simp [planBarriersAux] at hb
  | stage, hd :: tl, b, hb => by
    unfold planBarriersAux at hb
    cases hhd : classifyOp hd.op with
    | penFix =>
      simp only [hhd] at hb
      exact planBarriersAux_cluster_never_localRuntime epoch stage tl b hb
    | commitGen k =>
      simp only [hhd] at hb
      cases hb with
      | head =>
        cases k <;> simp [resolveSigner, defaultCommitSigner]
      | tail _ htl =>
        exact planBarriersAux_cluster_never_localRuntime epoch (stage + 1) tl b htl

theorem planBarriers_cluster_never_localRuntime (ops : List ClusterOpNode) (epoch : Nat)
    (b : CalmBarrier) (hb : b ∈ (planBarriers ops epoch .cluster).barriers) :
    b.signer ≠ .localRuntime :=
  planBarriersAux_cluster_never_localRuntime epoch 0 ops b hb

/-! ### Barrier-Sealed Epoch Determinism (Restoring Order-Independence) -/

/-- Fold an arrival stream of elements into a committed `FinSet N` at an epoch barrier. -/
def sealSetStream {N : Nat} : List (Fin N) → FinSet N
  | [] => FinSet.empty N
  | k :: rest => FinSet.insert k (sealSetStream rest)

theorem sealSetStream_mem_iff {N : Nat} (xs : List (Fin N)) (i : Fin N) :
    (sealSetStream xs).mem i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [sealSetStream, FinSet.empty]
  | cons hd tl ih =>
    simp only [sealSetStream, FinSet.insert]
    by_cases h : i = hd
    · subst h; simp
    · simp [h, ih]

/-- Two arrival streams carry the same epoch set of keys (order- and duplicate-independent). -/
def SameElements {α : Type} (xs ys : List α) : Prop :=
  ∀ x, x ∈ xs ↔ x ∈ ys

theorem sealSetStream_order_independent {N : Nat} {xs ys : List (Fin N)}
    (hsame : SameElements xs ys) :
    sealSetStream xs = sealSetStream ys := by
  apply FinSet.ext
  intro i
  cases hx : (sealSetStream xs).mem i <;> cases hy : (sealSetStream ys).mem i
  · rfl
  · have hiny : i ∈ ys := (sealSetStream_mem_iff ys i).mp hy
    have hinx : i ∈ xs := (hsame i).mpr hiny
    have := (sealSetStream_mem_iff xs i).mpr hinx
    rw [hx] at this; cases this
  · have hinx : i ∈ xs := (sealSetStream_mem_iff xs i).mp hx
    have hiny : i ∈ ys := (hsame i).mp hinx
    have := (sealSetStream_mem_iff ys i).mpr hiny
    rw [hy] at this; cases this
  · rfl

/-- Barrier-sealed `count == k` is completely invariant to arrival order. -/
theorem evalSealedCountEq_order_independent {N : Nat} (k : Nat) {xs ys : List (Fin N)}
    (hsame : SameElements xs ys) :
    FinSet.countEq k (sealSetStream xs) = FinSet.countEq k (sealSetStream ys) := by
  rw [sealSetStream_order_independent hsame]

/-- Barrier-sealed negation `!s.contains(q)` is completely invariant to arrival order. -/
theorem evalSealedNotContains_order_independent {N : Nat} (q : Fin N) {xs ys : List (Fin N)}
    (hsame : SameElements xs ys) :
    FinSet.notContains q (sealSetStream xs) = FinSet.notContains q (sealSetStream ys) := by
  rw [sealSetStream_order_independent hsame]

/-- Fold a consistent (functional) key-value arrival stream into a committed `KeyMap N`. -/
def sealMapStream {N : Nat} : List (Fin N × Nat) → KeyMap N
  | [] => KeyMap.empty N
  | (k, v) :: rest => KeyMap.set k v (sealMapStream rest)

/-- Functional consistency of a key-value stream (no conflicting values for the same key). -/
def FunctionalStream {N : Nat} (xs : List (Fin N × Nat)) : Prop :=
  ∀ k v₁ v₂, (k, v₁) ∈ xs → (k, v₂) ∈ xs → v₁ = v₂

theorem sealMapStream_lookup_some_iff {N : Nat} {xs : List (Fin N × Nat)}
    (hfunc : FunctionalStream xs) (k : Fin N) (v : Nat) :
    (sealMapStream xs).lookup k = some v ↔ (k, v) ∈ xs := by
  induction xs with
  | nil => simp [sealMapStream, KeyMap.empty]
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    have hfunc_tl : FunctionalStream tl :=
      fun k' v₁ v₂ h1 h2 => hfunc k' v₁ v₂ (List.Mem.tail _ h1) (List.Mem.tail _ h2)
    simp only [sealMapStream, KeyMap.set]
    by_cases hk : k = kh
    · subst hk
      simp only [↓reduceIte, Option.some.injEq]
      constructor
      · intro hv; subst hv; exact List.Mem.head tl
      · intro hm
        exact hfunc k vh v (List.Mem.head tl) hm
    · simp only [hk, ↓reduceIte, ih hfunc_tl]
      constructor
      · intro hm; exact List.Mem.tail _ hm
      · intro hm
        cases hm with
        | head => exact absurd rfl hk
        | tail _ htl => exact htl

theorem sealMapStream_order_independent {N : Nat} {xs ys : List (Fin N × Nat)}
    (hfx : FunctionalStream xs) (hfy : FunctionalStream ys)
    (hsame : SameElements xs ys) :
    sealMapStream xs = sealMapStream ys := by
  cases hx : sealMapStream xs with | mk fx =>
  cases hy : sealMapStream ys with | mk fy =>
  congr
  funext k
  cases hkx : fx k with
  | none =>
    cases hky : fy k with
    | none => rfl
    | some v =>
      have h1 : (sealMapStream ys).lookup k = some v := by rw [hy]; exact hky
      have hiny : (k, v) ∈ ys := (sealMapStream_lookup_some_iff hfy k v).mp h1
      have hinx : (k, v) ∈ xs := (hsame (k, v)).mpr hiny
      have h2 : (sealMapStream xs).lookup k = some v := (sealMapStream_lookup_some_iff hfx k v).mpr hinx
      rw [hx] at h2
      simp only [hkx] at h2
      cases h2
  | some v =>
    have h1 : (sealMapStream xs).lookup k = some v := by rw [hx]; exact hkx
    have hinx : (k, v) ∈ xs := (sealMapStream_lookup_some_iff hfx k v).mp h1
    have hiny : (k, v) ∈ ys := (hsame (k, v)).mp hinx
    have h2 : (sealMapStream ys).lookup k = some v := (sealMapStream_lookup_some_iff hfy k v).mpr hiny
    rw [hy] at h2
    exact h2.symm

/-- Barrier-sealed `m[k] else #notFound -> fallback` is completely invariant to arrival order. -/
theorem evalSealedElseNotFound_order_independent {N : Nat} (k : Fin N) (fallback : Nat)
    {xs ys : List (Fin N × Nat)}
    (hfx : FunctionalStream xs) (hfy : FunctionalStream ys)
    (hsame : SameElements xs ys) :
    KeyMap.lookupElseNotFound (sealMapStream xs) k fallback =
    KeyMap.lookupElseNotFound (sealMapStream ys) k fallback := by
  rw [sealMapStream_order_independent hfx hfy hsame]

/-! ============================================================================
    Part 4: Cross-Node `#lost` Failure-Atom Propagation, Type Soundness,
            Preservation & Progress, and Naiad Cluster State Machine
    ============================================================================ -/

/-- Static failure-atom type descriptor for cluster expressions (`design/05-04`):
    tracks whether `#notFound` and/or `#lost` may inhabit the runtime result. -/
structure ClusterTy where
  mayNotFound : Bool
  mayLost : Bool
  deriving DecidableEq, Repr

/-- Merge (union) of failure-atom sets across sequential or parallel composition. -/
def ClusterTy.merge (t₁ t₂ : ClusterTy) : ClusterTy :=
  { mayNotFound := t₁.mayNotFound || t₂.mayNotFound
    mayLost := t₁.mayLost || t₂.mayLost }

/-- Cluster expression language with local lookups, cross-node edges,
    explicit `#notFound` and `#lost` handlers, sequencing, and CALM barriers. -/
inductive ClusterExpr where
  | constVal (n : Nat)
  | localLookup (key : Nat)
  | remoteCall (srcNode dstNode : Nat) (body : ClusterExpr)
  | remoteShip (workerId : Nat) (body : ClusterExpr)
  | elseNotFound (scrutinee : ClusterExpr) (fallback : ClusterExpr)
  | elseLost (scrutinee : ClusterExpr) (fallback : ClusterExpr)
  | seqAdd (lhs rhs : ClusterExpr)
  | barrierStage (op : CalmOp) (body : ClusterExpr)
  deriving DecidableEq, Repr

/-- Static failure-atom type inference for `ClusterExpr`:
    - `localLookup` introduces `#notFound`
    - `remoteCall src dst` introduces `#lost` whenever `src ≠ dst` (cross-node edge!)
    - `remoteShip` always introduces `#lost`
    - `elseNotFound` eliminates `#notFound` from `scrutinee` while preserving `#lost`
    - `elseLost` eliminates `#lost` from `scrutinee` while preserving `#notFound`
    - `seqAdd` merges failure atoms from both operands
    - `barrierStage` preserves all failure atoms across synchronization barriers. -/
def inferClusterTy : ClusterExpr → ClusterTy
  | .constVal _ => { mayNotFound := false, mayLost := false }
  | .localLookup _ => { mayNotFound := true, mayLost := false }
  | .remoteCall src dst body =>
    let bt := inferClusterTy body
    { mayNotFound := bt.mayNotFound
      mayLost := bt.mayLost || (src != dst) }
  | .remoteShip _ body =>
    let bt := inferClusterTy body
    { mayNotFound := bt.mayNotFound
      mayLost := true }
  | .elseNotFound scr fb =>
    let st := inferClusterTy scr
    let ft := inferClusterTy fb
    { mayNotFound := ft.mayNotFound
      mayLost := st.mayLost || ft.mayLost }
  | .elseLost scr fb =>
    let st := inferClusterTy scr
    let ft := inferClusterTy fb
    { mayNotFound := st.mayNotFound || ft.mayNotFound
      mayLost := ft.mayLost }
  | .seqAdd lhs rhs =>
    ClusterTy.merge (inferClusterTy lhs) (inferClusterTy rhs)
  | .barrierStage _ body =>
    inferClusterTy body

/-- Runtime evaluation outcome carrying explicit Zed failure atoms (`#notFound`, `#lost`). -/
inductive RuntimeVal where
  | ok (n : Nat)
  | errNotFound
  | errLost
  deriving DecidableEq, Repr

/-- Runtime cluster environment specifying live nodes and local key-value table. -/
structure ClusterEnv where
  nodeAlive : Nat → Bool
  table : Nat → Option Nat

/-- Big-step operational semantics of `ClusterExpr` under `ClusterEnv`. -/
def evalCluster (env : ClusterEnv) : ClusterExpr → RuntimeVal
  | .constVal n => .ok n
  | .localLookup k =>
    match env.table k with
    | some v => .ok v
    | none => .errNotFound
  | .remoteCall src dst body =>
    if src == dst then
      evalCluster env body
    else if env.nodeAlive dst then
      evalCluster env body
    else
      .errLost
  | .remoteShip wid body =>
    if env.nodeAlive wid then
      evalCluster env body
    else
      .errLost
  | .elseNotFound scr fb =>
    match evalCluster env scr with
    | .ok n => .ok n
    | .errNotFound => evalCluster env fb
    | .errLost => .errLost
  | .elseLost scr fb =>
    match evalCluster env scr with
    | .ok n => .ok n
    | .errNotFound => .errNotFound
    | .errLost => evalCluster env fb
  | .seqAdd lhs rhs =>
    match evalCluster env lhs with
    | .errLost => .errLost
    | .errNotFound => .errNotFound
    | .ok a =>
      match evalCluster env rhs with
      | .ok b => .ok (a + b)
      | .errNotFound => .errNotFound
      | .errLost => .errLost
  | .barrierStage _ body =>
    evalCluster env body

/-- Static type inhabitation judgment `ValHasTy v ty`:
    every failure atom produced at runtime MUST be statically declared in `ty`. -/
def ValHasTy (v : RuntimeVal) (ty : ClusterTy) : Prop :=
  match v with
  | .ok _ => True
  | .errNotFound => ty.mayNotFound = true
  | .errLost => ty.mayLost = true

/-- Type Soundness (Preservation & Fault Explicitness):
    every `ClusterExpr` evaluates to a `RuntimeVal` inhabiting its inferred `ClusterTy`. -/
theorem evalCluster_type_sound (env : ClusterEnv) (e : ClusterExpr) :
    ValHasTy (evalCluster env e) (inferClusterTy e) := by
  induction e with
  | constVal _ => trivial
  | localLookup k =>
    unfold evalCluster inferClusterTy
    cases env.table k <;> simp [ValHasTy]
  | remoteCall src dst body ih =>
    unfold evalCluster inferClusterTy
    by_cases hsd : src == dst
    · simp only [hsd, ↓reduceIte]
      cases hval : evalCluster env body <;> rw [hval] at ih <;> simp_all [ValHasTy]
    · have hne : (src != dst) = true := by
        simp only [bne, Bool.not_eq_true']
        cases hbeq : (src == dst)
        · rfl
        · exact absurd hbeq hsd
      simp only [hsd, hne, Bool.or_true]
      cases env.nodeAlive dst
      · simp [ValHasTy]
      · cases hval : evalCluster env body <;> rw [hval] at ih <;> simp_all [ValHasTy]
  | remoteShip wid body ih =>
    unfold evalCluster inferClusterTy
    cases env.nodeAlive wid
    · simp [ValHasTy]
    · cases hval : evalCluster env body <;> rw [hval] at ih <;> simp_all [ValHasTy]
  | elseNotFound scr fb ihs ihf =>
    unfold evalCluster inferClusterTy
    cases hval : evalCluster env scr <;> rw [hval] at ihs
    · trivial
    · cases hfb : evalCluster env fb <;> rw [hfb] at ihf <;> simp_all [ValHasTy]
    · simp_all [ValHasTy]
  | elseLost scr fb ihs ihf =>
    unfold evalCluster inferClusterTy
    cases hval : evalCluster env scr <;> rw [hval] at ihs
    · trivial
    · simp_all [ValHasTy]
    · cases hfb : evalCluster env fb <;> rw [hfb] at ihf <;> simp_all [ValHasTy]
  | seqAdd lhs rhs ihl ihr =>
    unfold evalCluster inferClusterTy ClusterTy.merge
    cases hl : evalCluster env lhs <;> rw [hl] at ihl
    · cases hr : evalCluster env rhs <;> rw [hr] at ihr <;> simp_all [ValHasTy]
    · simp_all [ValHasTy]
    · simp_all [ValHasTy]
  | barrierStage _ body ih =>
    exact ih

/-- Every cross-node edge (`src ≠ dst`) statically carries `#lost` in its type. -/
theorem crossNode_always_carries_lost (src dst : Nat) (body : ClusterExpr)
    (hne : src ≠ dst) :
    (inferClusterTy (.remoteCall src dst body)).mayLost = true := by
  unfold inferClusterTy
  have hbeq : (src != dst) = true := by
    simp [bne, hne]
  simp [hbeq]

/-- Static non-swallowing: `else #notFound` NEVER strips `#lost` from the inferred type. -/
theorem elseNotFound_preserves_lost_static (scr fb : ClusterExpr)
    (hlost : (inferClusterTy scr).mayLost = true) :
    (inferClusterTy (.elseNotFound scr fb)).mayLost = true := by
  simp [inferClusterTy, hlost]

/-- Dynamic non-swallowing: `else #notFound` NEVER catches a runtime `#lost`. -/
theorem elseNotFound_does_not_swallow_lost (env : ClusterEnv) (scr fb : ClusterExpr)
    (hlost : evalCluster env scr = .errLost) :
    evalCluster env (.elseNotFound scr fb) = .errLost := by
  simp [evalCluster, hlost]

/-- Static elimination: `else #lost` with a `#lost`-free fallback yields a `#lost`-free type. -/
theorem elseLost_eliminates_lost_static (scr fb : ClusterExpr)
    (hfb : (inferClusterTy fb).mayLost = false) :
    (inferClusterTy (.elseLost scr fb)).mayLost = false := by
  simp [inferClusterTy, hfb]

/-- Dynamic elimination: any expression with `(inferClusterTy e).mayLost = false`
    can NEVER evaluate to `.errLost`. -/
theorem no_lost_type_never_evals_lost (env : ClusterEnv) (e : ClusterExpr)
    (hno : (inferClusterTy e).mayLost = false) :
    evalCluster env e ≠ .errLost := by
  intro hev
  have hsound := evalCluster_type_sound env e
  rw [hev] at hsound
  simp [ValHasTy, hno] at hsound

theorem elseLost_eliminates_lost_dynamic (env : ClusterEnv) (scr fb : ClusterExpr)
    (hfb : (inferClusterTy fb).mayLost = false) :
    evalCluster env (.elseLost scr fb) ≠ .errLost :=
  no_lost_type_never_evals_lost env (.elseLost scr fb) (elseLost_eliminates_lost_static scr fb hfb)

/-- `#lost` propagates strictly through `seqAdd` and `barrierStage`. -/
theorem lost_propagates_through_seq_left (env : ClusterEnv) (lhs rhs : ClusterExpr)
    (hlost : evalCluster env lhs = .errLost) :
    evalCluster env (.seqAdd lhs rhs) = .errLost := by
  simp [evalCluster, hlost]

theorem lost_propagates_through_seq_right (env : ClusterEnv) (lhs rhs : ClusterExpr) (n : Nat)
    (hlhs : evalCluster env lhs = .ok n)
    (hrhs : evalCluster env rhs = .errLost) :
    evalCluster env (.seqAdd lhs rhs) = .errLost := by
  simp [evalCluster, hlhs, hrhs]

theorem lost_propagates_through_barrier (env : ClusterEnv) (op : CalmOp) (body : ClusterExpr)
    (hlost : evalCluster env body = .errLost) :
    evalCluster env (.barrierStage op body) = .errLost := by
  simp [evalCluster, hlost]

/-! ### Naiad/DBSP Cluster Worker State Machine (`#alive` / `#lost`, Watermarks & Z-Set Sum) -/

/-- Explicit cluster worker liveness state (mirrors `WorkerStatus` in `naiad_ship.zed`). -/
inductive WorkerStatus where
  | alive
  | lost
  deriving DecidableEq, Repr

/-- Partitioned cluster worker state (mirrors `WorkerNode` in `naiad_ship.zed`). -/
structure WorkerNode where
  workerId : Nat
  status : WorkerStatus
  epoch : Nat
  watermark : Nat
  zsetCount : Nat
  zsetWeightSum : Int
  deriving DecidableEq, Repr

/-- Distributed cluster state (mirrors `ClusterState` in `naiad_ship.zed`). -/
structure ClusterState where
  globalEpoch : Nat
  globalWatermark : Nat
  workers : List WorkerNode
  deriving DecidableEq, Repr

/-- Epoch batch of `(partitionIndex, weight)` Z-set updates. -/
structure EpochBatch where
  epoch : Nat
  updates : List (Nat × Int)
  deriving DecidableEq, Repr

/-- Cluster step outcome carrying explicit fail-closed error atoms. -/
inductive ClusterStepOutcome where
  | ok (st : ClusterState)
  | errFrontierRegression
  | errLost
  | errInvalidPartition
  deriving DecidableEq, Repr

/-- Global reduction outcome carrying explicit `#lost`. -/
inductive ReduceOutcome where
  | ok (total : Int)
  | errLost
  deriving DecidableEq, Repr

/-- Mark worker at index `wid` as `#lost`, dropping its volatile Z-set partition state. -/
def markWorkerLost (st : ClusterState) (wid : Nat) : ClusterState :=
  { st with
    workers := st.workers.map fun w =>
      if w.workerId == wid then
        { w with status := .lost, zsetCount := 0, zsetWeightSum := 0 }
      else w }

/-- Recover worker `wid` back to `#alive` at `st.globalWatermark` with zeroed volatile state. -/
def recoverWorker (st : ClusterState) (wid : Nat) : ClusterState :=
  { st with
    workers := st.workers.map fun w =>
      if w.workerId == wid then
        { w with
          status := .alive
          epoch := st.globalWatermark
          watermark := st.globalWatermark
          zsetCount := 0
          zsetWeightSum := 0 }
      else w }

/-- Check if any worker with `workerId == wid` is `#lost`. -/
def isWorkerLost (ws : List WorkerNode) (wid : Nat) : Bool :=
  ws.any fun w => (w.workerId == wid) && (w.status == .lost)

/-- Check if any update in `updates` targets a `#lost` worker. -/
def batchHitsLostWorker (ws : List WorkerNode) (updates : List (Nat × Int)) : Bool :=
  updates.any fun (wid, _) => isWorkerLost ws wid

/-- Sum weight deltas targeting `wid` in `updates`. -/
def deltaWeightFor (wid : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (p, wt) :: rest =>
    (if p == wid then wt else 0) + deltaWeightFor wid rest

/-- Count updates targeting `wid` in `updates`. -/
def deltaCountFor (wid : Nat) : List (Nat × Int) → Nat
  | [] => 0
  | (p, _) :: rest =>
    (if p == wid then 1 else 0) + deltaCountFor wid rest

/-- Apply one deterministic DBSP Z-set `EpochBatch` across workers (mirrors `cluster_step_epoch`). -/
def stepEpoch (st : ClusterState) (batch : EpochBatch) : ClusterStepOutcome :=
  if batch.epoch < st.globalWatermark then
    .errFrontierRegression
  else if batchHitsLostWorker st.workers batch.updates then
    .errLost
  else
    let wsNext := st.workers.map fun w =>
      match w.status with
      | .lost => w
      | .alive =>
        { w with
          epoch := batch.epoch
          watermark := batch.epoch
          zsetCount := w.zsetCount + deltaCountFor w.workerId batch.updates
          zsetWeightSum := w.zsetWeightSum + deltaWeightFor w.workerId batch.updates }
    .ok { globalEpoch := batch.epoch
          globalWatermark := batch.epoch
          workers := wsNext }

/-- Compute deterministic global Z-set weighted sum (mirrors `cluster_reduce_zset_sum`):
    fails closed with `.errLost` if ANY worker is `#lost`. -/
def reduceZSetSumAux : List WorkerNode → ReduceOutcome
  | [] => .ok 0
  | w :: rest =>
    match w.status with
    | .lost => .errLost
    | .alive =>
      match reduceZSetSumAux rest with
      | .errLost => .errLost
      | .ok acc => .ok (w.zsetWeightSum + acc)

def reduceZSetSum (st : ClusterState) : ReduceOutcome :=
  reduceZSetSumAux st.workers

theorem markWorkerLost_clears_target (st : ClusterState) (wid : Nat) (w : WorkerNode)
    (hmem : w ∈ (markWorkerLost st wid).workers) (hid : w.workerId = wid) :
    w.status = .lost ∧ w.zsetCount = 0 ∧ w.zsetWeightSum = 0 := by
  unfold markWorkerLost at hmem
  rcases List.mem_map.mp hmem with ⟨w0, _, heq⟩
  by_cases h0 : (w0.workerId == wid) = true
  · simp only [h0, ↓reduceIte] at heq
    subst heq
    exact ⟨rfl, rfl, rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at heq
    subst heq
    have : (w0.workerId == wid) = true := beq_iff_eq.mpr hid
    exact absurd this h0

theorem recoverWorker_restores_alive_at_watermark (st : ClusterState) (wid : Nat)
    (w : WorkerNode) (hmem : w ∈ (recoverWorker st wid).workers) (hid : w.workerId = wid) :
    w.status = .alive ∧ w.epoch = st.globalWatermark ∧ w.watermark = st.globalWatermark := by
  unfold recoverWorker at hmem
  rcases List.mem_map.mp hmem with ⟨w0, _, heq⟩
  by_cases h0 : (w0.workerId == wid) = true
  · simp only [h0, ↓reduceIte] at heq
    subst heq
    exact ⟨rfl, rfl, rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at heq
    subst heq
    have : (w0.workerId == wid) = true := beq_iff_eq.mpr hid
    exact absurd this h0

theorem stepEpoch_rejects_frontier_regression (st : ClusterState) (batch : EpochBatch)
    (hreg : batch.epoch < st.globalWatermark) :
    stepEpoch st batch = .errFrontierRegression := by
  simp [stepEpoch, hreg]

theorem stepEpoch_propagates_lost_on_dead_target (st : ClusterState) (batch : EpochBatch)
    (hge : st.globalWatermark ≤ batch.epoch)
    (hlost : batchHitsLostWorker st.workers batch.updates = true) :
    stepEpoch st batch = .errLost := by
  have hnotlt : ¬ (batch.epoch < st.globalWatermark) := by omega
  simp [stepEpoch, hnotlt, hlost]

theorem stepEpoch_preserves_watermark_monotone (st next : ClusterState) (batch : EpochBatch)
    (hok : stepEpoch st batch = .ok next) :
    st.globalWatermark ≤ next.globalWatermark ∧ next.globalWatermark = batch.epoch := by
  unfold stepEpoch at hok
  by_cases hlt : batch.epoch < st.globalWatermark
  · simp [hlt] at hok
  · by_cases hlost : batchHitsLostWorker st.workers batch.updates = true
    · simp [hlt, hlost] at hok
    · simp only [hlt, ↓reduceIte, hlost, Bool.false_eq_true, ClusterStepOutcome.ok.injEq] at hok
      subst hok
      exact ⟨by dsimp only; omega, rfl⟩

/-- Fail-closed `#lost` propagation in global reduction:
    if ANY worker in the cluster is `#lost`, `reduceZSetSum` MUST return `.errLost`. -/
theorem reduceZSetSumAux_propagates_lost :
    ∀ (ws : List WorkerNode), (∃ w ∈ ws, w.status = .lost) → reduceZSetSumAux ws = .errLost
  | [], ⟨_, hm, _⟩ => by cases hm
  | hd :: tl, ⟨w, hm, hst⟩ => by
    unfold reduceZSetSumAux
    cases hm with
    | head => simp [hst]
    | tail _ htl =>
      have ih := reduceZSetSumAux_propagates_lost tl ⟨w, htl, hst⟩
      cases hd.status
      · simp [ih]
      · rfl

theorem reduceZSetSum_propagates_lost (st : ClusterState) (w : WorkerNode)
    (hmem : w ∈ st.workers) (hlost : w.status = .lost) :
    reduceZSetSum st = .errLost :=
  reduceZSetSumAux_propagates_lost st.workers ⟨w, hmem, hlost⟩

/-- Exact sum over alive workers when all workers are `#alive`. -/
def sumWeights : List WorkerNode → Int
  | [] => 0
  | w :: rest => w.zsetWeightSum + sumWeights rest

theorem reduceZSetSumAux_ok_when_all_alive :
    ∀ (ws : List WorkerNode), (∀ w ∈ ws, w.status = .alive) →
      reduceZSetSumAux ws = .ok (sumWeights ws)
  | [], _ => rfl
  | hd :: tl, hall => by
    have hhd : hd.status = .alive := hall hd (List.Mem.head tl)
    have htl : ∀ w ∈ tl, w.status = .alive := fun w hm => hall w (List.Mem.tail hd hm)
    simp [reduceZSetSumAux, sumWeights, hhd, reduceZSetSumAux_ok_when_all_alive tl htl]

theorem reduceZSetSum_ok_when_all_alive (st : ClusterState)
    (hall : ∀ w ∈ st.workers, w.status = .alive) :
    reduceZSetSum st = .ok (sumWeights st.workers) :=
  reduceZSetSumAux_ok_when_all_alive st.workers hall


/-! ============================================================================
    Part 5: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
            Proving Strict Necessity of Every Guard and Side-Condition
    ============================================================================ -/

/-- Negative Control 1: Negation (`!s.contains(k)`) is strictly non-monotone on `FinSet 2`:
    extending `{}` to `{0}` flips `!s.contains(0)` from `true` to `false`. -/
theorem neg_ctrl_notContains_not_monotone :
    ¬ (∀ a b : FinSet 2, FinSet.subset a b →
        FinSet.notContains ⟨0, by decide⟩ a = true →
        FinSet.notContains ⟨0, by decide⟩ b = true) := by
  intro h
  let s₁ : FinSet 2 := FinSet.empty 2
  let s₂ : FinSet 2 := FinSet.singleton ⟨0, by decide⟩
  have hsub : FinSet.subset s₁ s₂ := fun _ ha => by cases ha
  have h1 : FinSet.notContains ⟨0, by decide⟩ s₁ = true := rfl
  have h2 := h s₁ s₂ hsub h1
  have hfalse : FinSet.notContains ⟨0, by decide⟩ s₂ = false := rfl
  rw [hfalse] at h2
  cases h2

/-- Negative Control 2: Exact count (`count == 1`) is strictly non-monotone on `FinSet 2`:
    extending `{0}` to `{0, 1}` flips `card s == 1` from `true` to `false`. -/
theorem neg_ctrl_countEq_not_monotone :
    ¬ (∀ a b : FinSet 2, FinSet.subset a b →
        FinSet.countEq 1 a = true → FinSet.countEq 1 b = true) := by
  intro h
  let s₁ : FinSet 2 := FinSet.singleton ⟨0, by decide⟩
  let s₂ : FinSet 2 := FinSet.insert ⟨1, by decide⟩ s₁
  have hsub : FinSet.subset s₁ s₂ := by
    intro i hi
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have h1 : FinSet.countEq 1 s₁ = true := rfl
  have h2 := h s₁ s₂ hsub h1
  have hfalse : FinSet.countEq 1 s₂ = false := rfl
  rw [hfalse] at h2
  cases h2

/-- Negative Control 3: Upper-bounded count (`count < 2`) is strictly non-monotone on `FinSet 2`:
    extending `{0}` to `{0, 1}` flips `card s < 2` from `true` to `false`. -/
theorem neg_ctrl_countLt_not_monotone :
    ¬ (∀ a b : FinSet 2, FinSet.subset a b →
        FinSet.countLt 2 a = true → FinSet.countLt 2 b = true) := by
  intro h
  let s₁ : FinSet 2 := FinSet.singleton ⟨0, by decide⟩
  let s₂ : FinSet 2 := FinSet.insert ⟨1, by decide⟩ s₁
  have hsub : FinSet.subset s₁ s₂ := by
    intro i hi
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have h1 : FinSet.countLt 2 s₁ = true := rfl
  have h2 := h s₁ s₂ hsub h1
  have hfalse : FinSet.countLt 2 s₂ = false := rfl
  rw [hfalse] at h2
  cases h2

/-- Negative Control 4: `m[k] else #notFound -> d` is strictly non-monotone under map extension:
    extending empty map `m₁` with `0 ↦ 7` retracts fallback `99` to `7`. -/
theorem neg_ctrl_elseNotFound_not_monotone :
    ¬ (∀ m₁ m₂ : KeyMap 2, KeyMap.extendsMap m₁ m₂ →
        KeyMap.lookupElseNotFound m₁ ⟨0, by decide⟩ 99 =
        KeyMap.lookupElseNotFound m₂ ⟨0, by decide⟩ 99) := by
  intro h
  let m₁ : KeyMap 2 := KeyMap.empty 2
  let m₂ : KeyMap 2 := KeyMap.set ⟨0, by decide⟩ 7 m₁
  have hext : KeyMap.extendsMap m₁ m₂ := KeyMap.empty_extends m₂
  have heq := h m₁ m₂ hext
  have h1 : KeyMap.lookupElseNotFound m₁ ⟨0, by decide⟩ 99 = 99 := rfl
  have h2 : KeyMap.lookupElseNotFound m₂ ⟨0, by decide⟩ 99 = 7 := rfl
  rw [h1, h2] at heq
  cases heq

/-- Negative Control 5: Set difference `A \ B` is strictly non-monotone in `B`:
    extending `B` from `{}` to `{0}` retracts `0` from `{0} \ B`. -/
theorem neg_ctrl_setDiff_not_monotone :
    ¬ (∀ b₁ b₂ : FinSet 2, FinSet.subset b₁ b₂ →
        FinSet.subset (FinSet.diff (FinSet.singleton ⟨0, by decide⟩) b₁)
                      (FinSet.diff (FinSet.singleton ⟨0, by decide⟩) b₂)) := by
  intro h
  let a : FinSet 2 := FinSet.singleton ⟨0, by decide⟩
  let b₁ : FinSet 2 := FinSet.empty 2
  let b₂ : FinSet 2 := FinSet.singleton ⟨0, by decide⟩
  have hsub : FinSet.subset b₁ b₂ := fun _ ha => by cases ha
  have hdiff := h b₁ b₂ hsub ⟨0, by decide⟩ rfl
  have hfalse : (FinSet.diff a b₂).mem ⟨0, by decide⟩ = false := rfl
  rw [hfalse] at hdiff
  cases hdiff

/-- Negative Control 6: Active step-count stop guard (`while t < 1`) breaks fixpoint invariance:
    stopping at `t = 1` produces a different result from the lattice least fixed point,
    proving why `hasActiveStop = true` MUST force `.commitGen .ordering`. -/
theorem neg_ctrl_activeStop_breaks_fixpoint :
    ∃ (f : FinSet 2 → FinSet 2),
      Monotone f ∧
      evalGenLoop (fun _ s => f s) (fun t _ => decide (1 ≤ t)) 5 0 (FinSet.empty 2) ≠
      kleeneLfp f := by
  let f : FinSet 2 → FinSet 2 := fun s =>
    if s.mem 0 then
      FinSet.insert 1 s
    else
      FinSet.insert 0 s
  have hf : Monotone f := by
    intro a b hab i hi
    match i with
    | ⟨0, _⟩ =>
      change (f b).mem 0 = true
      cases hb : b.mem 0 <;> simp [f, FinSet.insert, hb]
    | ⟨1, _⟩ =>
      change (f b).mem 1 = true
      change (f a).mem 1 = true at hi
      cases ha : a.mem 0
      · cases hb : b.mem 0
        · simp only [f, ha, hb, Bool.false_eq_true, ↓reduceIte, FinSet.insert] at hi ⊢
          exact hab 1 hi
        · simp [f, FinSet.insert, hb]
      · have hb : b.mem 0 = true := hab 0 ha
        simp [f, FinSet.insert, hb]
  refine ⟨f, hf, ?_⟩
  intro heq
  have hmem := congrArg (fun s : FinSet 2 => s.mem ⟨1, by decide⟩) heq
  have hl : (evalGenLoop (fun _ s => f s) (fun t _ => decide (1 ≤ t)) 5 0 (FinSet.empty 2)).mem
              ⟨1, by decide⟩ = false := rfl
  have hr : (kleeneLfp f).mem ⟨1, by decide⟩ = true := rfl
  rw [hl, hr] at hmem
  cases hmem

/-- Negative Control 7: Without a finite-height / ACC witness, a monotone inflationary operator
    on an infinite ascending chain (`Nat` with `n ↦ n + 1`) has NO fixed point at all. -/
theorem neg_ctrl_unboundedHeight_no_fixpoint :
    (∀ a b : Nat, a ≤ b → a + 1 ≤ b + 1) ∧ ¬ (∃ n : Nat, n + 1 = n) := by
  refine ⟨fun _ _ h => Nat.succ_le_succ h, ?_⟩
  rintro ⟨n, hn⟩
  omega

/-- Negative Control 8: `#testGrade` evidence NEVER substitutes for `#proofGrade`
    in either `classifyOp`, `classifyFnSig`, or `checkMonotoneFnExport`. -/
theorem neg_ctrl_testGrade_rejected_for_penFix :
    classifyOp (.opMonotoneCall .testGrade) ≠ .penFix ∧
    arrowHasProofEvidence { domainLattice := 1, codomainLattice := 1,
                            grade := .testGrade, isEvidenceFacet := true } = false ∧
    checkMonotoneFnExport
      { annotatedMonotone := true
        declaredGrade := .testGrade
        bodyOps := [.opWhere, .opMap]
        callees := [] } 1 1 = none := by
  refine ⟨by decide, rfl, rfl⟩

/-- Negative Control 9: Unbarriered `count == 1` races under asynchronous arrival:
    observing prefix `[0]` vs complete epoch `[0, 1]` produces conflicting answers. -/
theorem neg_ctrl_unbarriered_countEq_races :
    FinSet.countEq 1 (sealSetStream (N := 2) [⟨0, by decide⟩]) ≠
    FinSet.countEq 1 (sealSetStream (N := 2) [⟨0, by decide⟩, ⟨1, by decide⟩]) := by
  decide

/-- Negative Control 10: Unbarriered `else #notFound` races under asynchronous arrival:
    reading before `(0, 7)` arrives yields `99`, while reading after yields `7`. -/
theorem neg_ctrl_unbarriered_elseNotFound_races :
    KeyMap.lookupElseNotFound (sealMapStream (N := 2) []) ⟨0, by decide⟩ 99 ≠
    KeyMap.lookupElseNotFound (sealMapStream (N := 2) [(⟨0, by decide⟩, 7)]) ⟨0, by decide⟩ 99 := by
  decide

/-- Negative Control 11: A broken type system that omits `mayLost = true` on cross-node edges
    violates type soundness (`¬ ValHasTy`). -/
theorem neg_ctrl_omitting_lost_on_crossNode_unsound :
    let env : ClusterEnv := { nodeAlive := fun n => decide (n = 0), table := fun _ => some 42 }
    let expr : ClusterExpr := .remoteCall 0 1 (.constVal 42)
    let brokenTy : ClusterTy := { mayNotFound := false, mayLost := false }
    ¬ ValHasTy (evalCluster env expr) brokenTy := by
  intro env expr brokenTy hty
  have hev : evalCluster env expr = .errLost := rfl
  rw [hev] at hty
  cases hty

/-- Negative Control 12: Handling `#notFound` via `else #notFound -> 0` does NOT catch `#lost`
    from a dead remote node — `#lost` still escapes at runtime. -/
theorem neg_ctrl_elseNotFound_does_not_catch_lost :
    let env : ClusterEnv := { nodeAlive := fun n => decide (n = 0), table := fun _ => none }
    let expr : ClusterExpr := .elseNotFound (.remoteCall 0 1 (.localLookup 7)) (.constVal 0)
    evalCluster env expr = .errLost ∧ (inferClusterTy expr).mayLost = true := by
  exact ⟨rfl, rfl⟩

/-- Negative Control 13: A naive cluster reducer that ignores `#lost` workers silently returns
    a corrupted incomplete sum (`10`), disagreeing with Zed's fail-closed `reduceZSetSum` (`.errLost`). -/
def naiveReduceIgnoreLost : List WorkerNode → Int
  | [] => 0
  | w :: rest =>
    match w.status with
    | .lost => naiveReduceIgnoreLost rest
    | .alive => w.zsetWeightSum + naiveReduceIgnoreLost rest

theorem neg_ctrl_naive_reduce_corrupts_lost_cluster :
    let st : ClusterState :=
      { globalEpoch := 3
        globalWatermark := 3
        workers := [
          { workerId := 0, status := .alive, epoch := 3, watermark := 3, zsetCount := 1, zsetWeightSum := 10 },
          { workerId := 1, status := .lost,  epoch := 2, watermark := 2, zsetCount := 0, zsetWeightSum := 0 }
        ] }
    reduceZSetSum st = .errLost ∧
    ReduceOutcome.ok (naiveReduceIgnoreLost st.workers) ≠ reduceZSetSum st := by
  refine ⟨rfl, by decide⟩

/-! ============================================================================
    Part 6: Kernel-Checked Executable Witnesses (`rfl`) & Zero-Trust Axiom Audits
    ============================================================================ -/

/-- Executable witness: pure monotone Pen-Lane loop with ACC witness classifies as `.penFix`. -/
theorem witness_penFix_loop :
    classifyLoop
      { ops := [.opWhere, .opMap, .opInnerJoin, .opSemiReduce .setUnion, .opThresholdGe 3]
        hasActiveStop := false
        hasStepClockRead := false
        hasAccWitness := true
        hasLooseFailureAtoms := false } = .penFix := rfl

/-- Executable witness: loop containing `else #notFound` classifies as `.commitGen .absence`
    with exact witness `some .elseNotFound`. -/
theorem witness_elseNotFound_loop :
    classifyLoop
      { ops := [.opWhere, .opElseNotFound]
        hasActiveStop := false
        hasStepClockRead := false
        hasAccWitness := true
        hasLooseFailureAtoms := false } = .commitGen .absence ∧
    classifyLoopWitness
      { ops := [.opWhere, .opElseNotFound]
        hasActiveStop := false
        hasStepClockRead := false
        hasAccWitness := true
        hasLooseFailureAtoms := false } = some .elseNotFound := ⟨rfl, rfl⟩

/-- Executable witness: `planBarriers` places exact barriers before `count == 5`, `!contains`,
    and `else #notFound` while leaving `where`/`map` barrier-free. -/
theorem witness_cluster_barrier_plan :
    let ops : List ClusterOpNode := [
      { opId := 1, op := .opWhere,        partitionKey := 0 },
      { opId := 2, op := .opCountEq 5,    partitionKey := 0 },
      { opId := 3, op := .opMap,          partitionKey := 1 },
      { opId := 4, op := .opNotContains,  partitionKey := 1 },
      { opId := 5, op := .opElseNotFound, partitionKey := 2 }
    ]
    let plan := planBarriers ops 7 .cluster
    plan.monotoneCount = 2 ∧
    plan.barrierCount = 3 ∧
    plan.finalStage = 3 := ⟨rfl, rfl, rfl⟩

/-- Executable witness: cross-node remote call wrapped in `else #lost -> 0` eliminates `#lost`
    both statically and dynamically. -/
theorem witness_crossNode_elseLost_handled :
    let env : ClusterEnv := { nodeAlive := fun _ => false, table := fun _ => some 5 }
    let expr : ClusterExpr := .elseLost (.remoteCall 0 1 (.constVal 5)) (.constVal 0)
    (inferClusterTy expr).mayLost = false ∧ evalCluster env expr = .ok 0 := ⟨rfl, rfl⟩

/-- info: 'ZedVerify.CalmMonotoneFixGenClassifierSound.kleene_lfp_is_fixpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms kleene_lfp_is_fixpoint

/-- info: 'ZedVerify.CalmMonotoneFixGenClassifierSound.chaotic_confluence_barrier_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms chaotic_confluence_barrier_free

/-- info: 'ZedVerify.CalmMonotoneFixGenClassifierSound.classifyLoop_penFix_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms classifyLoop_penFix_iff

/-- info: 'ZedVerify.CalmMonotoneFixGenClassifierSound.classifyLoop_penFix_sound_chaotic_confluent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms classifyLoop_penFix_sound_chaotic_confluent

/-- info: 'ZedVerify.CalmMonotoneFixGenClassifierSound.checkMonotoneFnExport_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkMonotoneFnExport_sound

/-- info: 'ZedVerify.CalmMonotoneFixGenClassifierSound.planBarriers_zero_barriers_iff_all_penFix' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms planBarriers_zero_barriers_iff_all_penFix

/-- info: 'ZedVerify.CalmMonotoneFixGenClassifierSound.planBarriers_every_nonmonotone_has_barrier' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms planBarriers_every_nonmonotone_has_barrier

/-- info: 'ZedVerify.CalmMonotoneFixGenClassifierSound.planBarriers_only_nonmonotone_has_barrier' depends on axioms: [propext] -/
#guard_msgs in
#print axioms planBarriers_only_nonmonotone_has_barrier

/-- info: 'ZedVerify.CalmMonotoneFixGenClassifierSound.evalSealedElseNotFound_order_independent' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms evalSealedElseNotFound_order_independent

/-- info: 'ZedVerify.CalmMonotoneFixGenClassifierSound.evalCluster_type_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms evalCluster_type_sound

/-- info: 'ZedVerify.CalmMonotoneFixGenClassifierSound.reduceZSetSum_propagates_lost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms reduceZSetSum_propagates_lost

/-- info: 'ZedVerify.CalmMonotoneFixGenClassifierSound.neg_ctrl_elseNotFound_not_monotone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_elseNotFound_not_monotone

/-- info: 'ZedVerify.CalmMonotoneFixGenClassifierSound.neg_ctrl_omitting_lost_on_crossNode_unsound' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_ctrl_omitting_lost_on_crossNode_unsound

end ZedVerify.CalmMonotoneFixGenClassifierSound
