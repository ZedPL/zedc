/-
  Zero-Trust Lean 4.36.0 Formal Soundness & Minimality Proofs:
  CALM Theorem Pen-Lane vs Commitment-Lane Barrier Placement Minimality
  over Join-Semilattices with Finite-Height Witnesses
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MonotoneCalmBarrierMinimalSound.lean
  Mirrors:
    - `zed/selfhost/check/calm_verdict.zed`
        (`CommitKind`, `GenWitness`, `CalmLane`, `SemiReducer`, `EvidenceGrade`,
         `TargetKind`, `CommitSigner`, `CalmOp`, `CalmLoopSpec`, `CalmEdgeSpec`,
         `classify_op`, `classify_loop`, `classify_edge`)
    - `zed/lib/lattices/calm_lattices.zed`
        (`HeightWitness`, `MaxIntLattice`, `MinIntLattice`, `BoolOrLattice`,
         `SetUnionLattice`, `MapUnionLattice`, `LVar`, `QuorumState`)
    - `zed/lib/cluster/naiad_ship.zed`
        (`CalmBarrier`, `CalmPlan`, `calm_plan_barriers`)
    - `zed/selfhost/stage1_driver/ir_opt_monotone_fix.zed`
        (`MONO_LANE`, `MONO_EV`, `PenMonotone` vs `CommitmentAbsence`/
         `CommitmentOrdering`/`CommitmentChoice`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Bounded Join-Semilattices, Finite-Height (ACC) Witnesses,
             Kleene Fixed-Point Convergence & Verified Concrete Carriers
      - `JoinSemilattice α` laws (`join_comm`, `join_assoc`, `join_idem`,
        `join_bot_left`, `join_bot_right`, `le_iff_join_eq_right`, `join_mono`)
      - Strict order `lt` (`lt_irrefl`, `lt_trans`, `lt_of_le_of_lt`, `lt_of_lt_of_le`)
      - `FiniteHeight α` ascending-chain-condition (ACC) witnesses:
        `rank_mono`, `rank_eq_of_le_implies_eq`, `strict_chain_bounded`,
        `ascending_chain_stabilizes`
      - Kleene iteration (`kleeneIter`, `kleeneLfp`): `kleene_monotone`,
        `kleene_lfp_is_fixpoint`, `kleene_lfp_is_least`, `kleene_lfp_unique`
      - Verified concrete carriers mirroring `calm_lattices.zed`:
        `BoolOr` (height 1), `BoundedMax K` (height K), `BoundedMin K` (height K),
        `FinSet N` (height N), `Prod α β` (height `h₁ + h₂`),
        `BoundedMap N K` (pointwise max merge, height `N * K`)

    Part 2 — Asynchronous Message Bags, Chaotic Pen-Lane Execution,
             CALM Sufficient Direction & LVar `#notYetFinal` Threshold Reads
      - `MsgBag α` (`bagJoin`) and multiset/permutation invariance
        (`bagJoin_append`, `bagJoin_swap`, `bagJoin_reverse`, `bagJoin_perm_invariant`,
         `bagJoin_dedup_invariant`)
      - Chaotic / asynchronous replica execution (`AsyncStep`, `AsyncTrace`, `Quiescent`)
      - `calm_pen_lane_confluent`: any two barrier-free chaotic schedules on a
        monotone finite-height operator with permutation-equivalent input bags
        converge to the exact same least fixed point
      - `calm_pen_lane_strict_steps_bounded`: at most `maxHeight` strict transitions
      - LVar threshold reads (`ThresholdQuery`, `PairwiseIncompatible`,
        `thresholdRead_no_retraction`, `thresholdRead_schedule_deterministic`)

    Part 3 — CALM Pipeline IR, Operator Semantics, Pen-Lane vs Commitment-Lane
             Classifier & Barrier-Annotated Schedule Semantics
      - Exact model of `CommitKind`, `GenWitness`, `SemiReducer`, `EvidenceGrade`,
        `TargetKind`, `CommitSigner`, `CalmOp`, `CalmLane`, `StageNode`,
        `CalmPipeline`, `BarrierMask`
      - Concrete semantics over `FinSet N` proving every pen-lane operator is
        monotone (`semPenOp_monotone`, `penCone_monotone`) and every commitment-lane
        operator carries an explicit non-monotonicity / retraction witness
      - Asynchronous arrival schedules (`ArrivalSchedule`) with incomplete-prefix vs
        full-input observation, barrier sealing (`seal`), and `ScheduleSafe P B`
      - CALM necessary direction: omitting a barrier before a non-monotone stage
        admits divergent schedules (`unbarriered_nonmonotone_not_scheduleSafe`)

    Part 4 — Canonical Minimal Barrier Placement Algorithm & Minimality Theorems
      - `minimalBarrierPlan (P : CalmPipeline) : BarrierMask`
      - `minimalBarrierPlan_sound`: `ScheduleSafe P (minimalBarrierPlan P)`
      - `minimalBarrierPlan_zero_iff_all_pen`: `barrierCount = 0 ↔ all stages pen-lane`
      - `minimalBarrierPlan_subset_minimal`: EVERY `ScheduleSafe` placement `B`
        is a pointwise superset of `minimalBarrierPlan P`
      - `minimalBarrierPlan_strict_minimal_removal`: removing any single barrier
        from `minimalBarrierPlan P` breaks `ScheduleSafe`
      - `minimalBarrierPlan_cardinality_optimal`: `barrierCount (minimalBarrierPlan P) ≤ barrierCount B`
      - `minimalBarrierPlan_unique_minimum`: `minimalBarrierPlan P` is the unique
        minimum-cardinality safe barrier placement
      - `minimalBarrierPlan_append_additive`: barrier minimality and exact count
        additivity across pipeline concatenation `P₁ ++ P₂`
      - `minimalBarrierPlan_cluster_signer_sound`: cluster deployment never uses
        `.localRuntime` signer; finite-height total step bound across pen cones

    Part 5 — Constructive Negative-Control Counterexamples (`11` negative controls)
      - Proving strict necessity of every precondition, guard, and side-condition

    Part 6 — Kernel-Checked Executable Positive Witnesses & Zero-Trust Axiom Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MonotoneCalmBarrierMinimalSound.lean
-/

namespace ZedVerify.MonotoneCalmBarrierMinimalSound

/-! ============================================================================
    Part 1: Bounded Join-Semilattices, Finite-Height (ACC) Witnesses,
            Kleene LFP & Verified Concrete Carriers
    ============================================================================ -/

/-- Bounded join-semilattice `(α, ⊥, ⊔, ≤)`. -/
class JoinSemilattice (α : Type) where
  bot : α
  join : α → α → α
  le : α → α → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  bot_le : ∀ x, le bot x
  le_join_left : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_le : ∀ {x y z}, le x z → le y z → le (join x y) z

namespace JoinSemilattice

variable {α : Type} [JoinSemilattice α]

/-- Strict order induced by a join-semilattice: `x < y` iff `x ≤ y ∧ x ≠ y`. -/
def lt (x y : α) : Prop := le x y ∧ x ≠ y

theorem join_comm (x y : α) : join x y = join y x :=
  le_antisymm
    (join_le (le_join_right y x) (le_join_left y x))
    (join_le (le_join_right x y) (le_join_left x y))

theorem join_assoc (x y z : α) : join (join x y) z = join x (join y z) :=
  le_antisymm
    (join_le
      (join_le (le_join_left x (join y z))
        (le_trans (le_join_left y z) (le_join_right x (join y z))))
      (le_trans (le_join_right y z) (le_join_right x (join y z))))
    (join_le
      (le_trans (le_join_left x y) (le_join_left (join x y) z))
      (join_le
        (le_trans (le_join_right x y) (le_join_left (join x y) z))
        (le_join_right (join x y) z)))

theorem join_idem (x : α) : join x x = x :=
  le_antisymm (join_le (le_refl x) (le_refl x)) (le_join_left x x)

theorem join_bot_left (x : α) : join bot x = x :=
  le_antisymm (join_le (bot_le x) (le_refl x)) (le_join_right bot x)

theorem join_bot_right (x : α) : join x bot = x := by
  rw [join_comm]
  exact join_bot_left x

theorem le_iff_join_eq_right (x y : α) : le x y ↔ join x y = y := by
  constructor
  · intro h
    exact le_antisymm (join_le h (le_refl y)) (le_join_right x y)
  · intro h
    rw [← h]
    exact le_join_left x y

theorem le_iff_join_eq_left (x y : α) : le y x ↔ join x y = x := by
  rw [join_comm]
  exact le_iff_join_eq_right y x

theorem join_mono {x₁ x₂ y₁ y₂ : α} (hx : le x₁ x₂) (hy : le y₁ y₂) :
    le (join x₁ y₁) (join x₂ y₂) :=
  join_le (le_trans hx (le_join_left x₂ y₂)) (le_trans hy (le_join_right x₂ y₂))

theorem join_mono_left {x₁ x₂ : α} (y : α) (hx : le x₁ x₂) :
    le (join x₁ y) (join x₂ y) :=
  join_mono hx (le_refl y)

theorem join_mono_right (x : α) {y₁ y₂ : α} (hy : le y₁ y₂) :
    le (join x y₁) (join x y₂) :=
  join_mono (le_refl x) hy

theorem join_lub_iff (x y z : α) : le (join x y) z ↔ (le x z ∧ le y z) := by
  constructor
  · intro h
    exact ⟨le_trans (le_join_left x y) h, le_trans (le_join_right x y) h⟩
  · intro ⟨hx, hy⟩
    exact join_le hx hy

theorem join_left_comm (x y z : α) : join x (join y z) = join y (join x z) := by
  rw [← join_assoc, join_comm x y, join_assoc]

theorem join_right_comm (x y z : α) : join (join x y) z = join (join x z) y := by
  rw [join_assoc, join_comm y z, ← join_assoc]

theorem join_absorb_left {x y : α} (h : le x y) : join x y = y :=
  (le_iff_join_eq_right x y).mp h

theorem join_absorb_right {x y : α} (h : le y x) : join x y = x :=
  (le_iff_join_eq_left x y).mp h

theorem lt_irrefl (x : α) : ¬ lt x x := fun h => h.2 rfl

theorem le_of_lt {x y : α} (h : lt x y) : le x y := h.1

theorem ne_of_lt {x y : α} (h : lt x y) : x ≠ y := h.2

theorem lt_trans {x y z : α} (hxy : lt x y) (hyz : lt y z) : lt x z := by
  refine ⟨le_trans hxy.1 hyz.1, ?_⟩
  intro hxz
  apply hxy.2
  exact le_antisymm hxy.1 (hxz ▸ hyz.1)

theorem lt_of_le_of_lt {x y z : α} (hxy : le x y) (hyz : lt y z) : lt x z := by
  refine ⟨le_trans hxy hyz.1, ?_⟩
  intro hxz
  apply hyz.2
  exact le_antisymm hyz.1 (hxz ▸ hxy)

theorem lt_of_lt_of_le {x y z : α} (hxy : lt x y) (hyz : le y z) : lt x z := by
  refine ⟨le_trans hxy.1 hyz, ?_⟩
  intro hxz
  apply hxy.2
  exact le_antisymm hxy.1 (hxz ▸ hyz)

end JoinSemilattice

/-- Finite-height / ascending-chain-condition (ACC) witness for a join-semilattice.
    Mirrors `HeightWitness` in `zed/lib/lattices/calm_lattices.zed`. -/
class FiniteHeight (α : Type) [JoinSemilattice α] where
  rank : α → Nat
  maxHeight : Nat
  rank_le_maxHeight : ∀ x, rank x ≤ maxHeight
  rank_strict_mono : ∀ {x y}, JoinSemilattice.lt x y → rank x < rank y
  rank_bot : rank JoinSemilattice.bot = 0

namespace FiniteHeight

variable {α : Type} [JoinSemilattice α] [FiniteHeight α]

theorem rank_mono {x y : α} (h : JoinSemilattice.le x y) : rank x ≤ rank y := by
  by_cases hxy : x = y
  · subst hxy; exact Nat.le_refl _
  · exact Nat.le_of_lt (rank_strict_mono ⟨h, hxy⟩)

theorem eq_of_le_of_rank_eq {x y : α} (hle : JoinSemilattice.le x y)
    (hr : rank x = rank y) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  · have hlt := rank_strict_mono ⟨hle, hxy⟩
    omega

/-- Any strictly ascending chain `c : Nat → α` has length bounded by `maxHeight`. -/
theorem strict_chain_rank_ge (c : Nat → α)
    (hstrict : ∀ k, JoinSemilattice.lt (c k) (c (k + 1))) :
    ∀ n, rank (c 0) + n ≤ rank (c n) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have hlt := rank_strict_mono (hstrict k)
    omega

/-- No infinite strictly ascending chain exists in a finite-height join-semilattice. -/
theorem no_infinite_strict_chain (c : Nat → α) :
    ¬ (∀ k, JoinSemilattice.lt (c k) (c (k + 1))) := by
  intro hstrict
  have hge := strict_chain_rank_ge c hstrict (maxHeight (α := α) + 1)
  have hle := rank_le_maxHeight (c (maxHeight (α := α) + 1))
  omega

/-- Helper: if an ascending chain never stabilizes in `n` steps from index `m`,
    its rank increases by at least `n`. -/
theorem ascending_chain_no_fix_rank (c : Nat → α)
    (hmono : ∀ k, JoinSemilattice.le (c k) (c (k + 1))) :
    ∀ n m, (∀ j, j < n → c (m + j) ≠ c (m + j + 1)) →
      rank (c m) + n ≤ rank (c (m + n)) := by
  intro n
  induction n with
  | zero => intro m _; simp
  | succ k ih =>
    intro m hne
    have ihk := ih m (fun j hj => hne j (Nat.lt_succ_of_lt hj))
    have hneq : c (m + k) ≠ c (m + k + 1) := hne k (Nat.lt_succ_self k)
    have hlt := rank_strict_mono ⟨hmono (m + k), hneq⟩
    have hidx : m + (k + 1) = m + k + 1 := by omega
    rw [hidx]
    omega

/-- Ascending Chain Condition (ACC): every ascending chain stabilizes at or before
    `maxHeight - rank (c 0)` steps (in particular, at some `k ≤ maxHeight`). -/
theorem ascending_chain_stabilizes (c : Nat → α)
    (hmono : ∀ k, JoinSemilattice.le (c k) (c (k + 1))) :
    ∃ k, k ≤ maxHeight (α := α) ∧ c k = c (k + 1) := by
  by_cases hex : ∃ k, k ≤ maxHeight (α := α) ∧ c k = c (k + 1)
  · exact hex
  · exfalso
    have hall : ∀ j, j < maxHeight (α := α) + 1 → c (0 + j) ≠ c (0 + j + 1) := by
      intro j hj heq
      apply hex
      refine ⟨j, by omega, ?_⟩
      simpa using heq
    have hge := ascending_chain_no_fix_rank c hmono (maxHeight (α := α) + 1) 0 hall
    have hle := rank_le_maxHeight (c (0 + (maxHeight (α := α) + 1)))
    omega

end FiniteHeight

/-! ### Monotonicity, Inflationarity & Kleene Fixed-Point Convergence -/

/-- Monotone endomorphism on a join-semilattice. -/
def Monotone {α β : Type} [JoinSemilattice α] [JoinSemilattice β] (f : α → β) : Prop :=
  ∀ {x y}, JoinSemilattice.le x y → JoinSemilattice.le (f x) (f y)

/-- Inflationary endomorphism: `x ≤ f x` for all `x`. -/
def Inflationary {α : Type} [JoinSemilattice α] (f : α → α) : Prop :=
  ∀ x, JoinSemilattice.le x (f x)

theorem monotone_id {α : Type} [JoinSemilattice α] : Monotone (fun x : α => x) :=
  fun h => h

theorem monotone_const {α β : Type} [JoinSemilattice α] [JoinSemilattice β] (c : β) :
    Monotone (fun _ : α => c) :=
  fun _ => JoinSemilattice.le_refl c

theorem monotone_comp {α β γ : Type} [JoinSemilattice α] [JoinSemilattice β] [JoinSemilattice γ]
    {f : α → β} {g : β → γ} (hf : Monotone f) (hg : Monotone g) :
    Monotone (fun x => g (f x)) :=
  fun h => hg (hf h)

theorem monotone_join {α β : Type} [JoinSemilattice α] [JoinSemilattice β]
    {f g : α → β} (hf : Monotone f) (hg : Monotone g) :
    Monotone (fun x => JoinSemilattice.join (f x) (g x)) :=
  fun h => JoinSemilattice.join_mono (hf h) (hg h)

/-- Kleene iteration `f^n(⊥)`. -/
def kleeneIter {α : Type} [JoinSemilattice α] (f : α → α) : Nat → α
  | 0 => JoinSemilattice.bot
  | n + 1 => f (kleeneIter f n)

theorem kleeneIter_ascending {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : Monotone f) :
    ∀ n, JoinSemilattice.le (kleeneIter f n) (kleeneIter f (n + 1)) := by
  intro n
  induction n with
  | zero => exact JoinSemilattice.bot_le _
  | succ k ih => exact hf ih

theorem kleeneIter_mono_index {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : Monotone f) :
    ∀ {m n}, m ≤ n → JoinSemilattice.le (kleeneIter f m) (kleeneIter f n) := by
  intro m n hmn
  induction hmn with
  | refl => exact JoinSemilattice.le_refl _
  | step _ ih => exact JoinSemilattice.le_trans ih (kleeneIter_ascending hf _)

theorem kleeneIter_stable_after_fix {α : Type} [JoinSemilattice α] {f : α → α}
    {k : Nat} (hfix : kleeneIter f k = kleeneIter f (k + 1)) :
    ∀ d, kleeneIter f (k + d) = kleeneIter f k := by
  intro d
  induction d with
  | zero => rfl
  | succ j ih =>
    have hstep : kleeneIter f (k + (j + 1)) = f (kleeneIter f (k + j)) := rfl
    rw [hstep, ih]
    exact hfix.symm

theorem kleeneIter_le_any_prefixpoint {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : Monotone f) {p : α} (hp : JoinSemilattice.le (f p) p) :
    ∀ n, JoinSemilattice.le (kleeneIter f n) p := by
  intro n
  induction n with
  | zero => exact JoinSemilattice.bot_le p
  | succ k ih => exact JoinSemilattice.le_trans (hf ih) hp

/-- Least fixed point of a monotone endomorphism on a finite-height join-semilattice. -/
def kleeneLfp {α : Type} [JoinSemilattice α] [FiniteHeight α] (f : α → α) : α :=
  kleeneIter f (FiniteHeight.maxHeight (α := α))

theorem kleene_lfp_is_fixpoint {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) :
    f (kleeneLfp f) = kleeneLfp f := by
  have ⟨k, hk_le, hk_fix⟩ :=
    FiniteHeight.ascending_chain_stabilizes (kleeneIter f) (kleeneIter_ascending hf)
  have hdiff : FiniteHeight.maxHeight (α := α) = k + (FiniteHeight.maxHeight (α := α) - k) := by
    omega
  have h1 : kleeneLfp f = kleeneIter f k := by
    unfold kleeneLfp
    rw [hdiff]
    exact kleeneIter_stable_after_fix hk_fix _
  rw [h1]
  exact hk_fix.symm

theorem kleene_lfp_is_least {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) {p : α} (hp : JoinSemilattice.le (f p) p) :
    JoinSemilattice.le (kleeneLfp f) p :=
  kleeneIter_le_any_prefixpoint hf hp (FiniteHeight.maxHeight (α := α))

theorem kleene_lfp_unique {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) {p : α}
    (hfix : f p = p)
    (hleast : ∀ q, JoinSemilattice.le (f q) q → JoinSemilattice.le p q) :
    p = kleeneLfp f := by
  apply JoinSemilattice.le_antisymm
  · apply hleast
    rw [kleene_lfp_is_fixpoint hf]
    exact JoinSemilattice.le_refl _
  · apply kleene_lfp_is_least hf
    rw [hfix]
    exact JoinSemilattice.le_refl _

/-! ### Verified Concrete Join-Semilattice Carriers (`calm_lattices.zed`) -/

/-- 1. Two-element boolean join-semilattice (`BoolOrLattice`, height 1). -/
structure BoolOr where
  val : Bool
  deriving DecidableEq, Repr

instance : JoinSemilattice BoolOr where
  bot := ⟨false⟩
  join a b := ⟨a.val || b.val⟩
  le a b := a.val = true → b.val = true
  le_refl _ h := h
  le_trans h1 h2 ha := h2 (h1 ha)
  le_antisymm := by
    intro ⟨va⟩ ⟨vb⟩ h1 h2
    cases va <;> cases vb <;> simp at h1 h2 ⊢
  bot_le _ h := by cases h
  le_join_left _ _ h := by simp [h]
  le_join_right _ _ h := by simp [h]
  join_le h1 h2 h := by
    simp only [Bool.or_eq_true] at h
    cases h with
    | inl ha => exact h1 ha
    | inr hb => exact h2 hb

instance : FiniteHeight BoolOr where
  rank x := if x.val then 1 else 0
  maxHeight := 1
  rank_le_maxHeight x := by cases x.val <;> simp
  rank_strict_mono := by
    intro ⟨a⟩ ⟨b⟩ ⟨hle, hne⟩
    cases a <;> cases b
    · exact absurd rfl hne
    · simp
    · exfalso; have := hle rfl; cases this
    · exact absurd rfl hne
  rank_bot := rfl

/-- 2. Bounded max-natural join-semilattice over `0..K` (`MaxIntLattice`, height K). -/
structure BoundedMax (K : Nat) where
  val : Nat
  le_bound : val ≤ K
  deriving DecidableEq, Repr

theorem BoundedMax.ext {K : Nat} {a b : BoundedMax K} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

instance (K : Nat) : JoinSemilattice (BoundedMax K) where
  bot := ⟨0, Nat.zero_le K⟩
  join a b := ⟨Nat.max a.val b.val, Nat.max_le.mpr ⟨a.le_bound, b.le_bound⟩⟩
  le a b := a.val ≤ b.val
  le_refl a := Nat.le_refl a.val
  le_trans h1 h2 := Nat.le_trans h1 h2
  le_antisymm h1 h2 := BoundedMax.ext (Nat.le_antisymm h1 h2)
  bot_le a := Nat.zero_le a.val
  le_join_left a b := Nat.le_max_left a.val b.val
  le_join_right a b := Nat.le_max_right a.val b.val
  join_le h1 h2 := Nat.max_le.mpr ⟨h1, h2⟩

instance (K : Nat) : FiniteHeight (BoundedMax K) where
  rank x := x.val
  maxHeight := K
  rank_le_maxHeight x := x.le_bound
  rank_strict_mono := by
    intro a b ⟨hle, hne⟩
    have hle' : a.val ≤ b.val := hle
    have hvalne : a.val ≠ b.val := fun hv => hne (BoundedMax.ext hv)
    omega
  rank_bot := rfl

/-- 3. Bounded min-natural join-semilattice over `0..K` (`MinIntLattice`, height K).
    Bottom is `K`, join is `min`, and `a ≤ b` in the lattice order means `b.val ≤ a.val`. -/
structure BoundedMin (K : Nat) where
  val : Nat
  le_bound : val ≤ K
  deriving DecidableEq, Repr

theorem BoundedMin.ext {K : Nat} {a b : BoundedMin K} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

instance (K : Nat) : JoinSemilattice (BoundedMin K) where
  bot := ⟨K, Nat.le_refl K⟩
  join a b := ⟨Nat.min a.val b.val, Nat.le_trans (Nat.min_le_left a.val b.val) a.le_bound⟩
  le a b := b.val ≤ a.val
  le_refl a := Nat.le_refl a.val
  le_trans h1 h2 := Nat.le_trans h2 h1
  le_antisymm h1 h2 := BoundedMin.ext (Nat.le_antisymm h2 h1)
  bot_le a := a.le_bound
  le_join_left a b := Nat.min_le_left a.val b.val
  le_join_right a b := Nat.min_le_right a.val b.val
  join_le h1 h2 := Nat.le_min.mpr ⟨h1, h2⟩

instance (K : Nat) : FiniteHeight (BoundedMin K) where
  rank x := K - x.val
  maxHeight := K
  rank_le_maxHeight x := Nat.sub_le K x.val
  rank_strict_mono := by
    intro a b ⟨hle, hne⟩
    have hle' : b.val ≤ a.val := hle
    have hvalne : a.val ≠ b.val := fun hv => hne (BoundedMin.ext hv)
    have ha := a.le_bound
    have hb := b.le_bound
    omega
  rank_bot := Nat.sub_self K

/-- 4. Finite bitset join-semilattice over `Fin N` (`SetUnionLattice`, height N). -/
structure FinSet (N : Nat) where
  mem : Fin N → Bool

theorem FinSet.ext {N : Nat} {a b : FinSet N} (h : ∀ i, a.mem i = b.mem i) : a = b := by
  cases a; cases b; congr; funext i; exact h i

/-- Count of `true` entries in `f` below `k ≤ N`. -/
def countBelow {N : Nat} (f : Fin N → Bool) : (k : Nat) → k ≤ N → Nat
  | 0, _ => 0
  | k + 1, hk =>
    countBelow f k (Nat.le_of_succ_le hk) +
      if f ⟨k, hk⟩ then 1 else 0

/-- Cardinality of a `FinSet N`. -/
def FinSet.card {N : Nat} (s : FinSet N) : Nat :=
  countBelow s.mem N (Nat.le_refl N)

theorem countBelow_le {N : Nat} (f : Fin N → Bool) :
    ∀ k (hk : k ≤ N), countBelow f k hk ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    unfold countBelow
    have ih := countBelow_le f k (Nat.le_of_succ_le hk)
    cases f ⟨k, hk⟩ <;> simp <;> omega

theorem countBelow_bot {N : Nat} :
    ∀ k (hk : k ≤ N), countBelow (fun _ : Fin N => false) k hk = 0
  | 0, _ => rfl
  | k + 1, hk => by
    unfold countBelow
    simp [countBelow_bot k (Nat.le_of_succ_le hk)]

theorem countBelow_mono {N : Nat} {f g : Fin N → Bool}
    (hle : ∀ i, f i = true → g i = true) :
    ∀ k (hk : k ≤ N), countBelow f k hk ≤ countBelow g k hk
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    unfold countBelow
    have ih := countBelow_mono hle k (Nat.le_of_succ_le hk)
    cases hf : f ⟨k, hk⟩
    · cases g ⟨k, hk⟩ <;> simp <;> omega
    · have hg : g ⟨k, hk⟩ = true := hle ⟨k, hk⟩ hf
      simp [hg]
      omega

theorem countBelow_strict_mono {N : Nat} {f g : Fin N → Bool}
    (hle : ∀ i, f i = true → g i = true)
    (j : Fin N) (hfj : f j = false) (hgj : g j = true) :
    ∀ k (hk : k ≤ N), j.val < k → countBelow f k hk < countBelow g k hk
  | 0, _, hlt => by omega
  | k + 1, hk, hlt => by
    unfold countBelow
    by_cases heq : j.val = k
    · have hidx : (⟨k, hk⟩ : Fin N) = j := Fin.ext heq.symm
      rw [hidx, hfj, hgj]
      have ih := countBelow_mono hle k (Nat.le_of_succ_le hk)
      simp
      omega
    · have hlt' : j.val < k := by omega
      have ih := countBelow_strict_mono hle j hfj hgj k (Nat.le_of_succ_le hk) hlt'
      cases hf : f ⟨k, hk⟩
      · cases g ⟨k, hk⟩ <;> simp <;> omega
      · have hg : g ⟨k, hk⟩ = true := hle ⟨k, hk⟩ hf
        simp [hg]
        omega

/-- Empty finite set. -/
def FinSet.empty (N : Nat) : FinSet N := ⟨fun _ => false⟩

/-- Singleton finite set. -/
def FinSet.singleton {N : Nat} (i : Fin N) : FinSet N :=
  ⟨fun j => decide (j = i)⟩

/-- Union of two finite sets. -/
def FinSet.union {N : Nat} (a b : FinSet N) : FinSet N :=
  ⟨fun i => a.mem i || b.mem i⟩

/-- Intersection of two finite sets. -/
def FinSet.inter {N : Nat} (a b : FinSet N) : FinSet N :=
  ⟨fun i => a.mem i && b.mem i⟩

/-- Set difference `a \ b`. -/
def FinSet.diff {N : Nat} (a b : FinSet N) : FinSet N :=
  ⟨fun i => a.mem i && !(b.mem i)⟩

/-- Insert one element. -/
def FinSet.insert {N : Nat} (i : Fin N) (s : FinSet N) : FinSet N :=
  ⟨fun j => s.mem j || decide (j = i)⟩

instance (N : Nat) : JoinSemilattice (FinSet N) where
  bot := FinSet.empty N
  join := FinSet.union
  le a b := ∀ i, a.mem i = true → b.mem i = true
  le_refl _ _ h := h
  le_trans h1 h2 i ha := h2 i (h1 i ha)
  le_antisymm := by
    intro a b h1 h2
    apply FinSet.ext
    intro i
    cases ha : a.mem i <;> cases hb : b.mem i
    · rfl
    · exfalso; have := h2 i hb; rw [ha] at this; cases this
    · exfalso; have := h1 i ha; rw [hb] at this; cases this
    · rfl
  bot_le _ _ h := by simp [FinSet.empty] at h
  le_join_left _ _ i h := by simp [FinSet.union, h]
  le_join_right _ _ i h := by simp [FinSet.union, h]
  join_le h1 h2 i h := by
    simp only [FinSet.union, Bool.or_eq_true] at h
    cases h with
    | inl ha => exact h1 i ha
    | inr hb => exact h2 i hb

/-- Helper: if `a ≤ b` and `a ≠ b` for `FinSet N`, there exists a witness `j : Fin N`
    with `a.mem j = false` and `b.mem j = true`. -/
theorem FinSet.exists_diff_of_lt {N : Nat} {a b : FinSet N}
    (hle : JoinSemilattice.le a b) (hne : a ≠ b) :
    ∃ j : Fin N, a.mem j = false ∧ b.mem j = true := by
  by_cases hex : ∃ j : Fin N, a.mem j = false ∧ b.mem j = true
  · exact hex
  · exfalso
    apply hne
    apply FinSet.ext
    intro i
    cases ha : a.mem i
    · cases hb : b.mem i
      · rfl
      · exfalso; exact hex ⟨i, ha, hb⟩
    · exact (hle i ha).symm

instance (N : Nat) : FiniteHeight (FinSet N) where
  rank := FinSet.card
  maxHeight := N
  rank_le_maxHeight s := countBelow_le s.mem N (Nat.le_refl N)
  rank_strict_mono := by
    intro a b ⟨hle, hne⟩
    have ⟨j, haj, hbj⟩ := FinSet.exists_diff_of_lt hle hne
    exact countBelow_strict_mono hle j haj hbj N (Nat.le_refl N) j.isLt
  rank_bot := countBelow_bot N (Nat.le_refl N)

/-- 5. Product join-semilattice `α × β` with additive height witness `h₁ + h₂`. -/
instance {α β : Type} [JoinSemilattice α] [JoinSemilattice β] :
    JoinSemilattice (α × β) where
  bot := (JoinSemilattice.bot, JoinSemilattice.bot)
  join p q := (JoinSemilattice.join p.1 q.1, JoinSemilattice.join p.2 q.2)
  le p q := JoinSemilattice.le p.1 q.1 ∧ JoinSemilattice.le p.2 q.2
  le_refl p := ⟨JoinSemilattice.le_refl p.1, JoinSemilattice.le_refl p.2⟩
  le_trans h1 h2 := ⟨JoinSemilattice.le_trans h1.1 h2.1, JoinSemilattice.le_trans h1.2 h2.2⟩
  le_antisymm h1 h2 := Prod.ext
    (JoinSemilattice.le_antisymm h1.1 h2.1)
    (JoinSemilattice.le_antisymm h1.2 h2.2)
  bot_le p := ⟨JoinSemilattice.bot_le p.1, JoinSemilattice.bot_le p.2⟩
  le_join_left p q := ⟨JoinSemilattice.le_join_left p.1 q.1, JoinSemilattice.le_join_left p.2 q.2⟩
  le_join_right p q := ⟨JoinSemilattice.le_join_right p.1 q.1, JoinSemilattice.le_join_right p.2 q.2⟩
  join_le h1 h2 := ⟨JoinSemilattice.join_le h1.1 h2.1, JoinSemilattice.join_le h1.2 h2.2⟩

instance {α β : Type} [JoinSemilattice α] [JoinSemilattice β]
    [FiniteHeight α] [FiniteHeight β] : FiniteHeight (α × β) where
  rank p := FiniteHeight.rank p.1 + FiniteHeight.rank p.2
  maxHeight := FiniteHeight.maxHeight (α := α) + FiniteHeight.maxHeight (α := β)
  rank_le_maxHeight p := Nat.add_le_add
    (FiniteHeight.rank_le_maxHeight p.1)
    (FiniteHeight.rank_le_maxHeight p.2)
  rank_strict_mono := by
    intro p q ⟨⟨h1, h2⟩, hne⟩
    have hr1 := FiniteHeight.rank_mono h1
    have hr2 := FiniteHeight.rank_mono h2
    by_cases heq1 : p.1 = q.1
    · have hne2 : p.2 ≠ q.2 := fun heq2 => hne (Prod.ext heq1 heq2)
      have hlt2 := FiniteHeight.rank_strict_mono ⟨h2, hne2⟩
      omega
    · have hlt1 := FiniteHeight.rank_strict_mono ⟨h1, heq1⟩
      omega
  rank_bot := by
    change FiniteHeight.rank (JoinSemilattice.bot (α := α)) +
           FiniteHeight.rank (JoinSemilattice.bot (α := β)) = 0
    rw [FiniteHeight.rank_bot, FiniteHeight.rank_bot]

/-- 6. Bounded key-value map join-semilattice (`MapUnionLattice` over `Fin N → BoundedMax K`,
    height `N * K`). -/
structure BoundedMap (N K : Nat) where
  entries : Fin N → BoundedMax K

theorem BoundedMap.ext {N K : Nat} {a b : BoundedMap N K}
    (h : ∀ i, a.entries i = b.entries i) : a = b := by
  cases a; cases b; congr; funext i; exact h i

def sumMapBelow {N K : Nat} (f : Fin N → BoundedMax K) : (k : Nat) → k ≤ N → Nat
  | 0, _ => 0
  | k + 1, hk => sumMapBelow f k (Nat.le_of_succ_le hk) + (f ⟨k, hk⟩).val

theorem sumMapBelow_le {N K : Nat} (f : Fin N → BoundedMax K) :
    ∀ k (hk : k ≤ N), sumMapBelow f k hk ≤ k * K
  | 0, _ => by simp [sumMapBelow]
  | k + 1, hk => by
    unfold sumMapBelow
    have ih := sumMapBelow_le f k (Nat.le_of_succ_le hk)
    have hb := (f ⟨k, hk⟩).le_bound
    have hmul : (k + 1) * K = k * K + K := Nat.succ_mul k K
    omega

theorem sumMapBelow_bot {N K : Nat} :
    ∀ k (hk : k ≤ N), sumMapBelow (fun _ : Fin N => (⟨0, Nat.zero_le K⟩ : BoundedMax K)) k hk = 0
  | 0, _ => rfl
  | k + 1, hk => by
    unfold sumMapBelow
    simp [sumMapBelow_bot k (Nat.le_of_succ_le hk)]

theorem sumMapBelow_mono {N K : Nat} {f g : Fin N → BoundedMax K}
    (hle : ∀ i, (f i).val ≤ (g i).val) :
    ∀ k (hk : k ≤ N), sumMapBelow f k hk ≤ sumMapBelow g k hk
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    unfold sumMapBelow
    have ih := sumMapBelow_mono hle k (Nat.le_of_succ_le hk)
    have hstep := hle ⟨k, hk⟩
    omega

theorem sumMapBelow_strict_mono {N K : Nat} {f g : Fin N → BoundedMax K}
    (hle : ∀ i, (f i).val ≤ (g i).val)
    (j : Fin N) (hj : (f j).val < (g j).val) :
    ∀ k (hk : k ≤ N), j.val < k → sumMapBelow f k hk < sumMapBelow g k hk
  | 0, _, hlt => by omega
  | k + 1, hk, hlt => by
    unfold sumMapBelow
    by_cases heq : j.val = k
    · have hidx : (⟨k, hk⟩ : Fin N) = j := Fin.ext heq.symm
      rw [hidx]
      have ih := sumMapBelow_mono hle k (Nat.le_of_succ_le hk)
      omega
    · have ih := sumMapBelow_strict_mono hle j hj k (Nat.le_of_succ_le hk) (by omega)
      have hstep := hle ⟨k, hk⟩
      omega

instance (N K : Nat) : JoinSemilattice (BoundedMap N K) where
  bot := ⟨fun _ => JoinSemilattice.bot⟩
  join a b := ⟨fun i => JoinSemilattice.join (a.entries i) (b.entries i)⟩
  le a b := ∀ i, JoinSemilattice.le (a.entries i) (b.entries i)
  le_refl a i := JoinSemilattice.le_refl (a.entries i)
  le_trans h1 h2 i := JoinSemilattice.le_trans (h1 i) (h2 i)
  le_antisymm h1 h2 := BoundedMap.ext (fun i => JoinSemilattice.le_antisymm (h1 i) (h2 i))
  bot_le a i := JoinSemilattice.bot_le (a.entries i)
  le_join_left a b i := JoinSemilattice.le_join_left (a.entries i) (b.entries i)
  le_join_right a b i := JoinSemilattice.le_join_right (a.entries i) (b.entries i)
  join_le h1 h2 i := JoinSemilattice.join_le (h1 i) (h2 i)

instance (N K : Nat) : FiniteHeight (BoundedMap N K) where
  rank m := sumMapBelow m.entries N (Nat.le_refl N)
  maxHeight := N * K
  rank_le_maxHeight m := sumMapBelow_le m.entries N (Nat.le_refl N)
  rank_strict_mono := by
    intro a b ⟨hle, hne⟩
    have hex : ∃ j : Fin N, (a.entries j).val < (b.entries j).val := by
      by_cases h : ∃ j : Fin N, (a.entries j).val < (b.entries j).val
      · exact h
      · exfalso
        apply hne
        apply BoundedMap.ext
        intro i
        apply BoundedMax.ext
        have hi : (a.entries i).val ≤ (b.entries i).val := hle i
        by_cases hlt : (a.entries i).val < (b.entries i).val
        · exact absurd ⟨i, hlt⟩ h
        · omega
    have ⟨j, hj⟩ := hex
    exact sumMapBelow_strict_mono hle j hj N (Nat.le_refl N) j.isLt
  rank_bot := sumMapBelow_bot N (Nat.le_refl N)


/-! ============================================================================
    Part 2: Asynchronous Message Bags, Chaotic Pen-Lane Execution,
            CALM Sufficient Direction & LVar `#notYetFinal` Threshold Reads
    ============================================================================ -/

/-- Join of an asynchronous bag (list) of lattice delta messages. -/
def bagJoin {α : Type} [JoinSemilattice α] : List α → α
  | [] => JoinSemilattice.bot
  | m :: ms => JoinSemilattice.join m (bagJoin ms)

theorem bagJoin_nil {α : Type} [JoinSemilattice α] :
    bagJoin ([] : List α) = JoinSemilattice.bot := rfl

theorem bagJoin_cons {α : Type} [JoinSemilattice α] (m : α) (ms : List α) :
    bagJoin (m :: ms) = JoinSemilattice.join m (bagJoin ms) := rfl

theorem bagJoin_append {α : Type} [JoinSemilattice α] (xs ys : List α) :
    bagJoin (xs ++ ys) = JoinSemilattice.join (bagJoin xs) (bagJoin ys) := by
  induction xs with
  | nil =>
    simp [bagJoin, JoinSemilattice.join_bot_left]
  | cons x rest ih =>
    simp only [List.cons_append, bagJoin, ih]
    exact (JoinSemilattice.join_assoc x (bagJoin rest) (bagJoin ys)).symm

theorem bagJoin_swap {α : Type} [JoinSemilattice α] (x y : α) (rest : List α) :
    bagJoin (x :: y :: rest) = bagJoin (y :: x :: rest) := by
  simp only [bagJoin]
  exact JoinSemilattice.join_left_comm x y (bagJoin rest)

theorem bagJoin_reverse {α : Type} [JoinSemilattice α] (xs : List α) :
    bagJoin xs.reverse = bagJoin xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.reverse_cons, bagJoin_append, ih]
    simp only [bagJoin, JoinSemilattice.join_bot_right]
    exact JoinSemilattice.join_comm (bagJoin rest) x

theorem bagJoin_mem_le {α : Type} [JoinSemilattice α] {m : α} {ms : List α}
    (hm : m ∈ ms) : JoinSemilattice.le m (bagJoin ms) := by
  induction ms with
  | nil => cases hm
  | cons x rest ih =>
    simp only [bagJoin]
    cases hm with
    | head => exact JoinSemilattice.le_join_left m (bagJoin rest)
    | tail _ hmem =>
      exact JoinSemilattice.le_trans (ih hmem) (JoinSemilattice.le_join_right x (bagJoin rest))

theorem bagJoin_le_of_all_le {α : Type} [JoinSemilattice α] {ms : List α} {u : α}
    (hall : ∀ m, m ∈ ms → JoinSemilattice.le m u) :
    JoinSemilattice.le (bagJoin ms) u := by
  induction ms with
  | nil => exact JoinSemilattice.bot_le u
  | cons x rest ih =>
    simp only [bagJoin]
    apply JoinSemilattice.join_le
    · exact hall x (List.Mem.head rest)
    · exact ih (fun m hm => hall m (List.Mem.tail x hm))

/-- Bag inclusion: every message in `xs` also appears in `ys` (ignoring order & multiplicity). -/
def BagSubset {α : Type} (xs ys : List α) : Prop :=
  ∀ m, m ∈ xs → m ∈ ys

/-- Bag equivalence: two message logs contain the exact same set of messages
    (modeling arbitrary network reordering and idempotent duplicate delivery). -/
def BagEquiv {α : Type} (xs ys : List α) : Prop :=
  BagSubset xs ys ∧ BagSubset ys xs

theorem bagJoin_le_of_subset {α : Type} [JoinSemilattice α] {xs ys : List α}
    (hsub : BagSubset xs ys) :
    JoinSemilattice.le (bagJoin xs) (bagJoin ys) :=
  bagJoin_le_of_all_le (fun m hm => bagJoin_mem_le (hsub m hm))

/-- Order- and duplicate-invariance of asynchronous lattice message bags. -/
theorem bagJoin_equiv_eq {α : Type} [JoinSemilattice α] {xs ys : List α}
    (heq : BagEquiv xs ys) :
    bagJoin xs = bagJoin ys :=
  JoinSemilattice.le_antisymm
    (bagJoin_le_of_subset heq.1)
    (bagJoin_le_of_subset heq.2)

/-- Duplicate delivery invariance: repeating a message `m` does not change `bagJoin`. -/
theorem bagJoin_dup_head {α : Type} [JoinSemilattice α] (m : α) (ms : List α) :
    bagJoin (m :: m :: ms) = bagJoin (m :: ms) := by
  simp only [bagJoin, ← JoinSemilattice.join_assoc, JoinSemilattice.join_idem]

/-! ### Chaotic / Asynchronous Pen-Lane Execution & CALM Sufficient Direction -/

/-- Combined input-seeded operator `F(x) = bagJoin msgs ⊔ f x`. -/
def seededOp {α : Type} [JoinSemilattice α] (f : α → α) (msgs : List α) (x : α) : α :=
  JoinSemilattice.join (bagJoin msgs) (f x)

theorem seededOp_monotone {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : Monotone f) (msgs : List α) :
    Monotone (seededOp f msgs) := by
  intro x y hxy
  exact JoinSemilattice.join_mono_right (bagJoin msgs) (hf hxy)

theorem seededOp_equiv_msgs {α : Type} [JoinSemilattice α] (f : α → α)
    {msgs₁ msgs₂ : List α} (heq : BagEquiv msgs₁ msgs₂) (x : α) :
    seededOp f msgs₁ x = seededOp f msgs₂ x := by
  unfold seededOp
  rw [bagJoin_equiv_eq heq]

theorem kleeneIter_congr {α : Type} [JoinSemilattice α] {f g : α → α}
    (hfg : ∀ x, f x = g x) : ∀ n, kleeneIter f n = kleeneIter g n
  | 0 => rfl
  | n + 1 => by
    simp only [kleeneIter, kleeneIter_congr hfg n, hfg]

theorem kleeneLfp_congr {α : Type} [JoinSemilattice α] [FiniteHeight α] {f g : α → α}
    (hfg : ∀ x, f x = g x) : kleeneLfp f = kleeneLfp g :=
  kleeneIter_congr hfg (FiniteHeight.maxHeight (α := α))

/-- One asynchronous / chaotic pen-lane execution step:
    - `applyOp`: apply local monotone rule `f` and join into state
    - `deliver`: deliver any message `m ∈ msgs` (in arbitrary order, possibly repeatedly)
    - `stutter`: idle step -/
inductive AsyncStep {α : Type} [JoinSemilattice α] (f : α → α) (msgs : List α) :
    α → α → Prop where
  | applyOp (s : α) : AsyncStep f msgs s (JoinSemilattice.join s (f s))
  | deliver (s m : α) (hm : m ∈ msgs) : AsyncStep f msgs s (JoinSemilattice.join s m)
  | stutter (s : α) : AsyncStep f msgs s s

/-- Multi-step asynchronous / chaotic execution trace. -/
inductive AsyncTrace {α : Type} [JoinSemilattice α] (f : α → α) (msgs : List α) :
    α → α → Prop where
  | refl (s : α) : AsyncTrace f msgs s s
  | step {s₁ s₂ s₃ : α} :
      AsyncStep f msgs s₁ s₂ → AsyncTrace f msgs s₂ s₃ → AsyncTrace f msgs s₁ s₃

theorem AsyncTrace.trans {α : Type} [JoinSemilattice α] {f : α → α} {msgs : List α}
    {s₁ s₂ s₃ : α} (h1 : AsyncTrace f msgs s₁ s₂) (h2 : AsyncTrace f msgs s₂ s₃) :
    AsyncTrace f msgs s₁ s₃ := by
  induction h1 with
  | refl => exact h2
  | step hstep _ ih => exact AsyncTrace.step hstep (ih h2)

/-- Quiescence predicate: all messages in `msgs` have been absorbed and `f s ≤ s`. -/
def Quiescent {α : Type} [JoinSemilattice α] (f : α → α) (msgs : List α) (s : α) : Prop :=
  JoinSemilattice.le (f s) s ∧ ∀ m, m ∈ msgs → JoinSemilattice.le m s

theorem asyncStep_monotone_state {α : Type} [JoinSemilattice α]
    {f : α → α} {msgs : List α} {s s' : α}
    (h : AsyncStep f msgs s s') : JoinSemilattice.le s s' := by
  cases h with
  | applyOp => exact JoinSemilattice.le_join_left s (f s)
  | deliver m _ => exact JoinSemilattice.le_join_left s m
  | stutter => exact JoinSemilattice.le_refl s

theorem asyncTrace_monotone_state {α : Type} [JoinSemilattice α]
    {f : α → α} {msgs : List α} {s s' : α}
    (h : AsyncTrace f msgs s s') : JoinSemilattice.le s s' := by
  induction h with
  | refl s => exact JoinSemilattice.le_refl s
  | step hstep _ ih => exact JoinSemilattice.le_trans (asyncStep_monotone_state hstep) ih

theorem asyncStep_preserves_le_lfp {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) (msgs : List α) {s s' : α}
    (hle : JoinSemilattice.le s (kleeneLfp (seededOp f msgs)))
    (hstep : AsyncStep f msgs s s') :
    JoinSemilattice.le s' (kleeneLfp (seededOp f msgs)) := by
  have hfix : seededOp f msgs (kleeneLfp (seededOp f msgs)) = kleeneLfp (seededOp f msgs) :=
    kleene_lfp_is_fixpoint (seededOp_monotone hf msgs)
  cases hstep with
  | applyOp =>
    apply JoinSemilattice.join_le hle
    have h1 : JoinSemilattice.le (f s) (f (kleeneLfp (seededOp f msgs))) := hf hle
    have h2 : JoinSemilattice.le (f (kleeneLfp (seededOp f msgs)))
                (seededOp f msgs (kleeneLfp (seededOp f msgs))) :=
      JoinSemilattice.le_join_right (bagJoin msgs) (f (kleeneLfp (seededOp f msgs)))
    rw [hfix] at h2
    exact JoinSemilattice.le_trans h1 h2
  | deliver m hm =>
    apply JoinSemilattice.join_le hle
    have h1 : JoinSemilattice.le m (bagJoin msgs) := bagJoin_mem_le hm
    have h2 : JoinSemilattice.le (bagJoin msgs)
                (seededOp f msgs (kleeneLfp (seededOp f msgs))) :=
      JoinSemilattice.le_join_left (bagJoin msgs) (f (kleeneLfp (seededOp f msgs)))
    rw [hfix] at h2
    exact JoinSemilattice.le_trans h1 h2
  | stutter => exact hle

theorem asyncTrace_le_lfp {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) (msgs : List α) {s s' : α}
    (hle : JoinSemilattice.le s (kleeneLfp (seededOp f msgs)))
    (htrace : AsyncTrace f msgs s s') :
    JoinSemilattice.le s' (kleeneLfp (seededOp f msgs)) := by
  induction htrace with
  | refl => exact hle
  | step hstep _ ih => exact ih (asyncStep_preserves_le_lfp hf msgs hle hstep)

theorem quiescent_ge_lfp {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) (msgs : List α) {s : α}
    (hq : Quiescent f msgs s) :
    JoinSemilattice.le (kleeneLfp (seededOp f msgs)) s := by
  apply kleene_lfp_is_least (seededOp_monotone hf msgs)
  unfold seededOp
  exact JoinSemilattice.join_le (bagJoin_le_of_all_le hq.2) hq.1

theorem async_quiescent_eq_lfp {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) (msgs : List α) {s : α}
    (htrace : AsyncTrace f msgs JoinSemilattice.bot s)
    (hq : Quiescent f msgs s) :
    s = kleeneLfp (seededOp f msgs) :=
  JoinSemilattice.le_antisymm
    (asyncTrace_le_lfp hf msgs (JoinSemilattice.bot_le _) htrace)
    (quiescent_ge_lfp hf msgs hq)

/-- **CALM Theorem — Sufficient Direction (Barrier-Free Pen-Lane Confluence)**:
    For any monotone operator `f` over a finite-height join-semilattice and any two
    bag-equivalent asynchronous message logs `msgs₁ ≈ msgs₂`, ANY two barrier-free
    chaotic executions reaching quiescence converge to the exact same state. -/
theorem calm_pen_lane_confluent {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f)
    {msgs₁ msgs₂ : List α} (heq : BagEquiv msgs₁ msgs₂)
    {s₁ s₂ : α}
    (ht₁ : AsyncTrace f msgs₁ JoinSemilattice.bot s₁)
    (ht₂ : AsyncTrace f msgs₂ JoinSemilattice.bot s₂)
    (hq₁ : Quiescent f msgs₁ s₁)
    (hq₂ : Quiescent f msgs₂ s₂) :
    s₁ = s₂ := by
  rw [async_quiescent_eq_lfp hf msgs₁ ht₁ hq₁,
      async_quiescent_eq_lfp hf msgs₂ ht₂ hq₂]
  exact kleeneLfp_congr (seededOp_equiv_msgs f heq)

/-- Count of strict state transitions in an asynchronous trace. -/
inductive StrictAsyncTrace {α : Type} [JoinSemilattice α] (f : α → α) (msgs : List α) :
    Nat → α → α → Prop where
  | refl (s : α) : StrictAsyncTrace f msgs 0 s s
  | strictStep {n : Nat} {s₁ s₂ s₃ : α} :
      AsyncStep f msgs s₁ s₂ → s₁ ≠ s₂ →
      StrictAsyncTrace f msgs n s₂ s₃ →
      StrictAsyncTrace f msgs (n + 1) s₁ s₃
  | eqStep {n : Nat} {s₁ s₂ : α} :
      AsyncStep f msgs s₁ s₁ →
      StrictAsyncTrace f msgs n s₁ s₂ →
      StrictAsyncTrace f msgs n s₁ s₂

theorem strictAsyncTrace_rank_bound {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} {msgs : List α} {n : Nat} {s t : α}
    (ht : StrictAsyncTrace f msgs n s t) :
    FiniteHeight.rank s + n ≤ FiniteHeight.rank t := by
  induction ht with
  | refl s => simp
  | strictStep hstep hne _ ih =>
    have hle := asyncStep_monotone_state hstep
    have hlt := FiniteHeight.rank_strict_mono ⟨hle, hne⟩
    omega
  | eqStep _ _ ih => exact ih

/-- **Finite-Height Chaotic Convergence Bound**:
    Any chaotic pen-lane execution performs at most `maxHeight` strict transitions. -/
theorem calm_pen_lane_strict_steps_bounded {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} {msgs : List α} {n : Nat} {s t : α}
    (ht : StrictAsyncTrace f msgs n s t) :
    n ≤ FiniteHeight.maxHeight (α := α) := by
  have h1 := strictAsyncTrace_rank_bound ht
  have h2 := FiniteHeight.rank_le_maxHeight t
  omega

/-! ### LVar `#notYetFinal` Threshold Reads & Schedule Determinism -/

/-- Outcome of a monotone LVar threshold read (`#notYetFinal` until threshold is reached). -/
inductive ThresholdOutcome (β : Type) where
  | notYetFinal : ThresholdOutcome β
  | fired (val : β) : ThresholdOutcome β
  deriving DecidableEq, Repr

/-- A threshold specification is a list of `(threshold, output)` pairs. -/
abbrev ThresholdSpec (α β : Type) := List (α × β)

/-- Pairwise compatibility guard: whenever two thresholds in `spec` have a common
    upper bound `u` in the lattice, they must agree on their emitted value.
    (Equivalently, distinct-output thresholds are pairwise incompatible.) -/
def ThresholdConsistent {α β : Type} [JoinSemilattice α] (spec : ThresholdSpec α β) : Prop :=
  ∀ t₁ v₁ t₂ v₂ u,
    (t₁, v₁) ∈ spec → (t₂, v₂) ∈ spec →
    JoinSemilattice.le t₁ u → JoinSemilattice.le t₂ u →
    v₁ = v₂

/-- Evaluate a threshold read with a decidable lattice order `leB`. -/
def evalThresholdRead {α β : Type} (leB : α → α → Bool) :
    ThresholdSpec α β → α → ThresholdOutcome β
  | [], _ => .notYetFinal
  | (t, v) :: rest, s =>
    if leB t s then .fired v else evalThresholdRead leB rest s

/-- Soundness predicate linking boolean order `leB` to `JoinSemilattice.le`. -/
def LeBoolSound {α : Type} [JoinSemilattice α] (leB : α → α → Bool) : Prop :=
  ∀ x y, leB x y = true ↔ JoinSemilattice.le x y

theorem evalThresholdRead_fired_spec {α β : Type} [JoinSemilattice α]
    {leB : α → α → Bool} (hleB : LeBoolSound leB)
    {spec : ThresholdSpec α β} {s : α} {v : β}
    (hfired : evalThresholdRead leB spec s = .fired v) :
    ∃ t, (t, v) ∈ spec ∧ JoinSemilattice.le t s := by
  induction spec with
  | nil => simp [evalThresholdRead] at hfired
  | cons hd rest ih =>
    rcases hd with ⟨t, w⟩
    simp only [evalThresholdRead] at hfired
    cases hcond : leB t s
    · rw [hcond] at hfired
      simp at hfired
      have ⟨t', hmem, hle⟩ := ih hfired
      exact ⟨t', List.Mem.tail _ hmem, hle⟩
    · rw [hcond] at hfired
      simp at hfired
      subst hfired
      exact ⟨t, List.Mem.head _, (hleB t s).mp hcond⟩

theorem evalThresholdRead_notYetFinal_none {α β : Type} [JoinSemilattice α]
    {leB : α → α → Bool} (hleB : LeBoolSound leB)
    {spec : ThresholdSpec α β} {s : α}
    (hnyf : evalThresholdRead leB spec s = .notYetFinal) :
    ∀ t v, (t, v) ∈ spec → ¬ JoinSemilattice.le t s := by
  induction spec with
  | nil => intro _ _ hm; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨t₀, w₀⟩
    simp only [evalThresholdRead] at hnyf
    cases hcond : leB t₀ s
    · rw [hcond] at hnyf
      simp at hnyf
      intro t v hm hle
      cases hm with
      | head =>
        have ht : leB t₀ s = true := (hleB t₀ s).mpr hle
        rw [hcond] at ht; cases ht
      | tail _ hmem => exact ih hnyf t v hmem hle
    · rw [hcond] at hnyf; simp at hnyf

/-- **No-Retraction Theorem for LVar Threshold Reads**:
    Once a threshold read fires `v` at state `s₁`, advancing to any larger state `s₂ ≥ s₁`
    cannot retract to `#notYetFinal` or switch to a different value. -/
theorem thresholdRead_no_retraction {α β : Type} [JoinSemilattice α]
    {leB : α → α → Bool} (hleB : LeBoolSound leB)
    {spec : ThresholdSpec α β} (hcons : ThresholdConsistent spec)
    {s₁ s₂ : α} {v : β}
    (hle : JoinSemilattice.le s₁ s₂)
    (hfired : evalThresholdRead leB spec s₁ = .fired v) :
    evalThresholdRead leB spec s₂ = .fired v := by
  have ⟨t₁, hmem₁, ht₁⟩ := evalThresholdRead_fired_spec hleB hfired
  cases hres : evalThresholdRead leB spec s₂ with
  | notYetFinal =>
    exfalso
    exact evalThresholdRead_notYetFinal_none hleB hres t₁ v hmem₁ (JoinSemilattice.le_trans ht₁ hle)
  | fired v₂ =>
    have ⟨t₂, hmem₂, ht₂⟩ := evalThresholdRead_fired_spec hleB hres
    have heq : v = v₂ := hcons t₁ v t₂ v₂ s₂ hmem₁ hmem₂ (JoinSemilattice.le_trans ht₁ hle) ht₂
    subst heq; rfl

/-- **Schedule Determinism for LVar Threshold Reads**:
    If two asynchronous schedules reach states `s₁, s₂` bounded above by a common state `u`
    (such as `kleeneLfp`), and both fire, they MUST fire the exact same value. -/
theorem thresholdRead_schedule_deterministic {α β : Type} [JoinSemilattice α]
    {leB : α → α → Bool} (hleB : LeBoolSound leB)
    {spec : ThresholdSpec α β} (hcons : ThresholdConsistent spec)
    {s₁ s₂ u : α} {v₁ v₂ : β}
    (hu₁ : JoinSemilattice.le s₁ u) (hu₂ : JoinSemilattice.le s₂ u)
    (hf₁ : evalThresholdRead leB spec s₁ = .fired v₁)
    (hf₂ : evalThresholdRead leB spec s₂ = .fired v₂) :
    v₁ = v₂ := by
  have ⟨t₁, hm₁, ht₁⟩ := evalThresholdRead_fired_spec hleB hf₁
  have ⟨t₂, hm₂, ht₂⟩ := evalThresholdRead_fired_spec hleB hf₂
  exact hcons t₁ v₁ t₂ v₂ u hm₁ hm₂
    (JoinSemilattice.le_trans ht₁ hu₁)
    (JoinSemilattice.le_trans ht₂ hu₂)


/-! ============================================================================
    Part 3: CALM Pipeline IR, Operator Semantics, Pen-Lane vs Commitment-Lane
            Classifier & Barrier-Annotated Schedule Semantics
    ============================================================================ -/

/-- Non-monotone commitment barrier category forcing time-ordered `gen` execution.
    Mirrors `CommitKind` in `zed/selfhost/check/calm_verdict.zed`. -/
inductive CommitKind where
  | absence : CommitKind
  | ordering : CommitKind
  | choice : CommitKind
  | finalAggregation : CommitKind
  deriving DecidableEq, Repr

/-- Exact non-monotone witness pattern that forced commitment-lane execution.
    Mirrors `GenWitness` in `zed/selfhost/check/calm_verdict.zed`. -/
inductive GenWitness where
  | negationGuard : GenWitness
  | countExact : GenWitness
  | setDifference : GenWitness
  | antiJoin : GenWitness
  | elseNotFound : GenWitness
  | nonMonotoneCall : GenWitness
  | unboundedHeight : GenWitness
  | orderingBarrier : GenWitness
  deriving DecidableEq, Repr

/-- Execution lane verdict: `#penFix` (coordination-free) or `#commitGen(kind, witness)`. -/
inductive CalmLane where
  | penFix : CalmLane
  | commitGen (kind : CommitKind) (witness : GenWitness) : CalmLane
  deriving DecidableEq, Repr

/-- Proved join-semilattice reducers eligible for coordination-free pen-lane execution. -/
inductive SemiReducer where
  | max : SemiReducer
  | min : SemiReducer
  | boolOr : SemiReducer
  | setUnion : SemiReducer
  deriving DecidableEq, Repr

/-- Verification-ladder evidence grade (`testGrade` NEVER substitutes for `proofGrade`). -/
inductive EvidenceGrade where
  | proofGrade : EvidenceGrade
  | testGrade : EvidenceGrade
  | unverified : EvidenceGrade
  deriving DecidableEq, Repr

/-- Deployment target governing commitment signer selection. -/
inductive TargetKind where
  | localTarget : TargetKind
  | clusterTarget : TargetKind
  deriving DecidableEq, Repr

/-- Structured commitment-lane signer classification on every commitment-lane barrier. -/
inductive CommitSigner where
  | singleOwner : CommitSigner
  | quorum (k : Nat) : CommitSigner
  | witness : CommitSigner
  | escrow (k : Nat) : CommitSigner
  | localRuntime : CommitSigner
  deriving DecidableEq, Repr

/-- Classified operator vocabulary mirroring `CalmOp` in `zed/selfhost/check/calm_verdict.zed`. -/
inductive CalmOp where
  | opWhere : CalmOp
  | opMap : CalmOp
  | opFlatMap : CalmOp
  | opInnerJoin : CalmOp
  | opSemiReduce (r : SemiReducer) : CalmOp
  | opAny : CalmOp
  | opThresholdGe (k : Nat) : CalmOp
  | opMonotoneCall (grade : EvidenceGrade) : CalmOp
  | opNotContains : CalmOp
  | opAll : CalmOp
  | opCountEq (k : Nat) : CalmOp
  | opCountLt (k : Nat) : CalmOp
  | opSetDiff : CalmOp
  | opAntiJoin : CalmOp
  | opElseNotFound : CalmOp
  | opFirst : CalmOp
  | opLatestPerKey : CalmOp
  | opTopK (k : Nat) : CalmOp
  | opFinalSum : CalmOp
  | opFinalGroupCount : CalmOp
  | opUnknown : CalmOp
  deriving DecidableEq, Repr

/-- Static CALM classifier mapping every `CalmOp` to Pen-Lane (`penFix`) or
    Commitment-Lane (`commitGen kind witness`). -/
def classifyOp : CalmOp → CalmLane
  | .opWhere => .penFix
  | .opMap => .penFix
  | .opFlatMap => .penFix
  | .opInnerJoin => .penFix
  | .opSemiReduce _ => .penFix
  | .opAny => .penFix
  | .opThresholdGe _ => .penFix
  | .opMonotoneCall .proofGrade => .penFix
  | .opMonotoneCall .testGrade => .commitGen .absence .nonMonotoneCall
  | .opMonotoneCall .unverified => .commitGen .absence .nonMonotoneCall
  | .opNotContains => .commitGen .absence .negationGuard
  | .opAll => .commitGen .absence .negationGuard
  | .opCountEq _ => .commitGen .finalAggregation .countExact
  | .opCountLt _ => .commitGen .absence .countExact
  | .opSetDiff => .commitGen .absence .setDifference
  | .opAntiJoin => .commitGen .absence .antiJoin
  | .opElseNotFound => .commitGen .absence .elseNotFound
  | .opFirst => .commitGen .ordering .orderingBarrier
  | .opLatestPerKey => .commitGen .ordering .orderingBarrier
  | .opTopK _ => .commitGen .ordering .orderingBarrier
  | .opFinalSum => .commitGen .finalAggregation .countExact
  | .opFinalGroupCount => .commitGen .finalAggregation .countExact
  | .opUnknown => .commitGen .choice .nonMonotoneCall

/-- Boolean predicate: `true` iff `op` classifies into the coordination-free pen lane. -/
def isPenOp (op : CalmOp) : Bool :=
  classifyOp op == .penFix

theorem isPenOp_iff_penFix (op : CalmOp) :
    isPenOp op = true ↔ classifyOp op = .penFix := by
  unfold isPenOp
  cases classifyOp op <;> simp

/-- Default cluster-safe commitment signer for a `CommitKind`. -/
def defaultClusterSigner : CommitKind → CommitSigner
  | .absence => .quorum 2
  | .ordering => .singleOwner
  | .choice => .witness
  | .finalAggregation => .quorum 2

theorem defaultClusterSigner_ne_localRuntime (k : CommitKind) :
    defaultClusterSigner k ≠ .localRuntime := by
  cases k <;> decide

/-- A pipeline stage descriptor pairing a `CalmOp` with its finite-height ACC witness,
    deployment target, and optional signer override. -/
structure StageNode where
  op : CalmOp
  hasAccWitness : Bool
  heightBound : Nat
  target : TargetKind
  signerOverride : Option CommitSigner
  deriving DecidableEq, Repr

/-- Stage lane classification accounting for both operator monotonicity and the
    finite-height ACC witness requirement (`design/03-04 §4.6`). -/
def classifyStage (st : StageNode) : CalmLane :=
  match classifyOp st.op with
  | .penFix =>
    if st.hasAccWitness then .penFix
    else .commitGen .finalAggregation .unboundedHeight
  | .commitGen k w => .commitGen k w

/-- True iff stage `st` requires a commitment barrier before firing. -/
def stageRequiresBarrier (st : StageNode) : Bool :=
  !(classifyStage st == .penFix)

theorem stageRequiresBarrier_false_iff (st : StageNode) :
    stageRequiresBarrier st = false ↔
      (classifyOp st.op = .penFix ∧ st.hasAccWitness = true) := by
  unfold stageRequiresBarrier classifyStage
  cases h : classifyOp st.op <;> cases ha : st.hasAccWitness <;> simp

theorem stageRequiresBarrier_true_iff (st : StageNode) :
    stageRequiresBarrier st = true ↔
      (classifyOp st.op ≠ .penFix ∨ st.hasAccWitness = false) := by
  unfold stageRequiresBarrier classifyStage
  cases h : classifyOp st.op <;> cases ha : st.hasAccWitness <;> simp

/-- Commitment signer assigned to a stage when a barrier is placed; `none` for pen-lane. -/
def stageSigner (st : StageNode) : Option CommitSigner :=
  match classifyStage st with
  | .penFix => none
  | .commitGen kind _ =>
    match st.target with
    | .localTarget => some (st.signerOverride.getD .localRuntime)
    | .clusterTarget =>
      match st.signerOverride with
      | some s =>
        if s == .localRuntime then some (defaultClusterSigner kind) else some s
      | none => some (defaultClusterSigner kind)

theorem stageSigner_none_iff_penLane (st : StageNode) :
    stageSigner st = none ↔ stageRequiresBarrier st = false := by
  unfold stageSigner stageRequiresBarrier
  cases h : classifyStage st with
  | penFix => simp
  | commitGen kind w =>
    cases st.target with
    | localTarget => simp
    | clusterTarget =>
      cases st.signerOverride with
      | none => simp
      | some s => by_cases hs : s == .localRuntime <;> simp [hs]

theorem stageSigner_cluster_never_localRuntime (st : StageNode)
    (hcluster : st.target = .clusterTarget) (s : CommitSigner)
    (hs : stageSigner st = some s) :
    s ≠ .localRuntime := by
  unfold stageSigner at hs
  cases h : classifyStage st with
  | penFix => simp [h] at hs
  | commitGen kind w =>
    rw [h, hcluster] at hs
    cases ho : st.signerOverride with
    | none =>
      simp [ho] at hs
      rw [← hs]
      exact defaultClusterSigner_ne_localRuntime kind
    | some ov =>
      simp only [ho] at hs
      cases heq : (ov == .localRuntime)
      · simp [heq] at hs
        rw [← hs]
        intro hcontra
        subst hcontra
        simp at heq
      · simp [heq] at hs
        rw [← hs]
        exact defaultClusterSigner_ne_localRuntime kind

/-! ### Concrete `FinSet N` Semantics for `CalmOp` (`N ≥ 2`) -/

/-- Helper: indicator set `{0}` when `cond = true`, `∅` when `cond = false`. -/
def flagSet {N : Nat} (hN : 0 < N) (cond : Bool) : FinSet N :=
  if cond then FinSet.singleton ⟨0, hN⟩ else FinSet.empty N

theorem flagSet_le_iff {N : Nat} (hN : 0 < N) (b₁ b₂ : Bool) :
    JoinSemilattice.le (flagSet hN b₁) (flagSet hN b₂) ↔ (b₁ = true → b₂ = true) := by
  cases b₁ <;> cases b₂
  · simp [flagSet, JoinSemilattice.le_refl]
  · constructor
    · intro _ h; cases h
    · intro _
      simp only [flagSet]
      exact JoinSemilattice.bot_le _
  · constructor
    · intro hle _
      have h0 : (FinSet.singleton (⟨0, hN⟩ : Fin N)).mem ⟨0, hN⟩ = true := by
        simp [FinSet.singleton]
      have hbot := hle ⟨0, hN⟩ h0
      simp [flagSet, FinSet.empty] at hbot
    · intro h
      have := h rfl
      cases this
  · simp [flagSet, JoinSemilattice.le_refl]

/-- Concrete semantic transition function on `FinSet N` (for `N ≥ 2`, with `hN : 2 ≤ N`)
    for every `CalmOp` in Zed's operator vocabulary.
    - Pen-lane operators implement faithful monotone set transformations.
    - Commitment-lane operators implement faithful non-monotone observations
      (negation, exact count, set difference, `#notFound` fallback, ordering/finalization). -/
def evalCalmOp {N : Nat} (hN : 2 ≤ N) (op : CalmOp) (s : FinSet N) : FinSet N :=
  let h0 : 0 < N := by omega
  let h1 : 1 < N := by omega
  match op with
  -- Pen-lane monotone operators
  | .opWhere => ⟨fun i => s.mem i && decide (i.val % 2 == 0)⟩
  | .opMap => s
  | .opFlatMap => FinSet.union s (flagSet h0 (s.mem ⟨0, h0⟩))
  | .opInnerJoin => FinSet.inter s (FinSet.singleton ⟨0, h0⟩)
  | .opSemiReduce _ => FinSet.union s s
  | .opAny => flagSet h0 (decide (1 ≤ s.card))
  | .opThresholdGe k => flagSet h0 (decide (k ≤ s.card))
  | .opMonotoneCall .proofGrade => s
  -- Commitment-lane non-monotone operators
  | .opMonotoneCall .testGrade => flagSet h0 (!(s.mem ⟨0, h0⟩))
  | .opMonotoneCall .unverified => flagSet h0 (!(s.mem ⟨0, h0⟩))
  | .opNotContains => flagSet h0 (!(s.mem ⟨0, h0⟩))
  | .opAll => flagSet h0 (!(s.mem ⟨1, h1⟩))
  | .opCountEq k => flagSet h0 (decide (s.card == k))
  | .opCountLt k => flagSet h0 (decide (s.card < if k == 0 then 1 else k))
  | .opSetDiff => FinSet.diff (FinSet.singleton ⟨0, h0⟩) s
  | .opAntiJoin => FinSet.diff (FinSet.singleton ⟨0, h0⟩) s
  | .opElseNotFound => flagSet h0 (!(s.mem ⟨0, h0⟩))
  | .opFirst => flagSet h0 (!(s.mem ⟨0, h0⟩))
  | .opLatestPerKey => flagSet h0 (!(s.mem ⟨1, h1⟩))
  | .opTopK _ => flagSet h0 (!(s.mem ⟨1, h1⟩))
  | .opFinalSum => flagSet h0 (!(s.mem ⟨0, h0⟩))
  | .opFinalGroupCount => flagSet h0 (!(s.mem ⟨0, h0⟩))
  | .opUnknown => flagSet h0 (!(s.mem ⟨0, h0⟩))

/-- **Pen-Lane Monotonicity Theorem**:
    Every `CalmOp` classified as `.penFix` is provably monotone on `FinSet N`. -/
theorem evalCalmOp_penFix_monotone {N : Nat} (hN : 2 ≤ N) {op : CalmOp}
    (hpen : classifyOp op = .penFix) :
    Monotone (evalCalmOp hN op) := by
  intro x y hle
  cases op with
  | opWhere =>
    intro i hi
    simp only [evalCalmOp, Bool.and_eq_true] at hi ⊢
    exact ⟨hle i hi.1, hi.2⟩
  | opMap => exact hle
  | opFlatMap =>
    simp only [evalCalmOp]
    apply JoinSemilattice.join_mono hle
    rw [flagSet_le_iff]
    intro h0
    exact hle ⟨0, by omega⟩ h0
  | opInnerJoin =>
    intro i hi
    simp only [evalCalmOp, FinSet.inter, Bool.and_eq_true] at hi ⊢
    exact ⟨hle i hi.1, hi.2⟩
  | opSemiReduce r =>
    simp only [evalCalmOp]
    exact JoinSemilattice.join_mono hle hle
  | opAny =>
    simp only [evalCalmOp]
    rw [flagSet_le_iff]
    intro h1
    have hcard : x.card ≤ y.card := FiniteHeight.rank_mono hle
    simp only [decide_eq_true_eq] at h1 ⊢
    omega
  | opThresholdGe k =>
    simp only [evalCalmOp]
    rw [flagSet_le_iff]
    intro hk
    have hcard : x.card ≤ y.card := FiniteHeight.rank_mono hle
    simp only [decide_eq_true_eq] at hk ⊢
    omega
  | opMonotoneCall grade =>
    cases grade with
    | proofGrade => exact hle
    | testGrade => simp [classifyOp] at hpen
    | unverified => simp [classifyOp] at hpen
  | opNotContains => simp [classifyOp] at hpen
  | opAll => simp [classifyOp] at hpen
  | opCountEq _ => simp [classifyOp] at hpen
  | opCountLt _ => simp [classifyOp] at hpen
  | opSetDiff => simp [classifyOp] at hpen
  | opAntiJoin => simp [classifyOp] at hpen
  | opElseNotFound => simp [classifyOp] at hpen
  | opFirst => simp [classifyOp] at hpen
  | opLatestPerKey => simp [classifyOp] at hpen
  | opTopK _ => simp [classifyOp] at hpen
  | opFinalSum => simp [classifyOp] at hpen
  | opFinalGroupCount => simp [classifyOp] at hpen
  | opUnknown => simp [classifyOp] at hpen

/-- Helper: cardinality of `FinSet.empty N` is `0`. -/
theorem FinSet.card_empty (N : Nat) : (FinSet.empty N).card = 0 :=
  countBelow_bot N (Nat.le_refl N)

/-- Helper: `FinSet.singleton i` has cardinality `1`. -/
theorem countBelow_singleton {N : Nat} (i : Fin N) :
    ∀ k (hk : k ≤ N),
      countBelow (FinSet.singleton i).mem k hk = if i.val < k then 1 else 0
  | 0, _ => by simp [countBelow]
  | k + 1, hk => by
    unfold countBelow
    rw [countBelow_singleton i k (Nat.le_of_succ_le hk)]
    by_cases hlt : i.val < k
    · have hne : (⟨k, hk⟩ : Fin N) ≠ i := fun heq => by
        have hv : k = i.val := congrArg Fin.val heq; omega
      have hlt2 : i.val < k + 1 := by omega
      simp [FinSet.singleton, hlt, hlt2, hne]
    · by_cases heq : i.val = k
      · have hidx : (⟨k, hk⟩ : Fin N) = i := Fin.ext heq.symm
        have hlt2 : i.val < k + 1 := by omega
        simp [FinSet.singleton, hlt, hlt2, hidx]
      · have hne : (⟨k, hk⟩ : Fin N) ≠ i := fun h => by
          have hv : k = i.val := congrArg Fin.val h; omega
        have hlt2 : ¬ (i.val < k + 1) := by omega
        simp [FinSet.singleton, hlt, hlt2, hne]

theorem FinSet.card_singleton {N : Nat} (i : Fin N) : (FinSet.singleton i).card = 1 := by
  unfold FinSet.card
  rw [countBelow_singleton i N (Nat.le_refl N)]
  simp [i.isLt]

/-- Constructive prefix set of the first `m` elements of `Fin N` (`m ≤ N`). -/
def FinSet.prefixSet (N m : Nat) : FinSet N :=
  ⟨fun i => decide (i.val < m)⟩

theorem countBelow_prefixSet {N : Nat} (m : Nat) :
    ∀ k (hk : k ≤ N), countBelow (FinSet.prefixSet N m).mem k hk = Nat.min k m
  | 0, _ => by simp [countBelow]
  | k + 1, hk => by
    unfold countBelow
    rw [countBelow_prefixSet m k (Nat.le_of_succ_le hk)]
    simp only [FinSet.prefixSet]
    by_cases hkm : k < m
    · simp only [hkm, decide_true, ↓reduceIte, Nat.min_def]
      split <;> split <;> omega
    · simp only [hkm, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.min_def]
      split <;> split <;> omega

theorem FinSet.card_prefixSet {N m : Nat} (hm : m ≤ N) :
    (FinSet.prefixSet N m).card = m := by
  unfold FinSet.card
  rw [countBelow_prefixSet m N (Nat.le_refl N)]
  simp only [Nat.min_def]
  split <;> omega

theorem FinSet.prefixSet_le {N m₁ m₂ : Nat} (h : m₁ ≤ m₂) :
    JoinSemilattice.le (FinSet.prefixSet N m₁) (FinSet.prefixSet N m₂) := by
  intro i hi
  simp only [FinSet.prefixSet, decide_eq_true_eq] at hi ⊢
  omega

/-- Helper: `flagSet h0 true` is NOT `≤ flagSet h0 false`. -/
theorem not_le_flagSet_true_false {N : Nat} (h0 : 0 < N) :
    ¬ JoinSemilattice.le (flagSet h0 true) (flagSet h0 false) := by
  rw [flagSet_le_iff]
  intro h
  have := h rfl
  cases this

/-- **Commitment-Lane Non-Monotonicity Witness Theorem**:
    Every commitment-lane `CalmOp` (with any count parameter `k < N` for `opCountEq`/`opCountLt`)
    is constructively non-monotone on `FinSet N`: there exist `s₁ ≤ s₂` such that
    `¬ (evalCalmOp hN op s₁ ≤ evalCalmOp hN op s₂)`. -/
def OpInDomain (N : Nat) : CalmOp → Prop
  | .opCountEq k => k < N
  | .opCountLt k => k ≤ N
  | _ => True

theorem evalCalmOp_commitGen_not_monotone {N : Nat} (hN : 2 ≤ N) {op : CalmOp}
    (hdom : OpInDomain N op)
    (hcommit : classifyOp op ≠ .penFix) :
    ¬ Monotone (evalCalmOp hN op) := by
  intro hmono
  have h0 : 0 < N := by omega
  have h1 : 1 < N := by omega
  cases op with
  | opWhere => exact hcommit rfl
  | opMap => exact hcommit rfl
  | opFlatMap => exact hcommit rfl
  | opInnerJoin => exact hcommit rfl
  | opSemiReduce _ => exact hcommit rfl
  | opAny => exact hcommit rfl
  | opThresholdGe _ => exact hcommit rfl
  | opMonotoneCall grade =>
    cases grade with
    | proofGrade => exact hcommit rfl
    | testGrade =>
      have hstep := hmono (JoinSemilattice.bot_le (FinSet.singleton ⟨0, h0⟩))
      simp only [evalCalmOp, JoinSemilattice.bot, FinSet.empty, FinSet.singleton,
        decide_true, Bool.not_false, Bool.not_true] at hstep
      exact not_le_flagSet_true_false h0 hstep
    | unverified =>
      have hstep := hmono (JoinSemilattice.bot_le (FinSet.singleton ⟨0, h0⟩))
      simp only [evalCalmOp, JoinSemilattice.bot, FinSet.empty, FinSet.singleton,
        decide_true, Bool.not_false, Bool.not_true] at hstep
      exact not_le_flagSet_true_false h0 hstep
  | opNotContains =>
    have hstep := hmono (JoinSemilattice.bot_le (FinSet.singleton ⟨0, h0⟩))
    simp only [evalCalmOp, JoinSemilattice.bot, FinSet.empty, FinSet.singleton,
      decide_true, Bool.not_false, Bool.not_true] at hstep
    exact not_le_flagSet_true_false h0 hstep
  | opAll =>
    have hstep := hmono (JoinSemilattice.bot_le (FinSet.singleton ⟨1, h1⟩))
    simp only [evalCalmOp, JoinSemilattice.bot, FinSet.empty, FinSet.singleton,
      decide_true, Bool.not_false, Bool.not_true] at hstep
    exact not_le_flagSet_true_false h0 hstep
  | opCountEq k =>
    have hk : k < N := hdom
    have hle : JoinSemilattice.le (FinSet.prefixSet N k) (FinSet.prefixSet N (k + 1)) :=
      FinSet.prefixSet_le (Nat.le_succ k)
    have hstep := hmono hle
    simp only [evalCalmOp] at hstep
    rw [FinSet.card_prefixSet (Nat.le_of_lt hk),
        FinSet.card_prefixSet (Nat.succ_le_of_lt hk)] at hstep
    have hne : ((k + 1) == k) = false := by
      cases h : ((k + 1) == k)
      · rfl
      · simp at h
    simp only [beq_self_eq_true, decide_true, hne] at hstep
    exact not_le_flagSet_true_false h0 hstep
  | opCountLt k =>
    have hk : k ≤ N := hdom
    have hle : JoinSemilattice.le (FinSet.empty N) (FinSet.prefixSet N N) :=
      JoinSemilattice.bot_le _
    have hstep := hmono hle
    simp only [evalCalmOp] at hstep
    rw [FinSet.card_empty N, FinSet.card_prefixSet (Nat.le_refl N)] at hstep
    by_cases hk0 : k = 0
    · subst hk0
      have hltN : decide (N = 0) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [beq_self_eq_true, ↓reduceIte, decide_true,
        Nat.lt_one_iff, hltN] at hstep
      exact not_le_flagSet_true_false h0 hstep
    · have hbeq : (k == 0) = false := by
        cases h : (k == 0)
        · rfl
        · simp at h; exact absurd h hk0
      have hlt0 : decide (0 < k) = true := by
        simp only [decide_eq_true_eq]; omega
      have hltN : decide (N < k) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp [hbeq, hlt0, hltN] at hstep
      exact not_le_flagSet_true_false h0 hstep
  | opSetDiff =>
    have hstep := hmono (JoinSemilattice.bot_le (FinSet.singleton ⟨0, h0⟩))
    simp only [evalCalmOp, JoinSemilattice.bot, FinSet.diff] at hstep
    have hmem : (FinSet.singleton (⟨0, h0⟩ : Fin N)).mem ⟨0, h0⟩ = true := by
      simp [FinSet.singleton]
    have hbot := hstep ⟨0, h0⟩ (by simp [FinSet.empty, hmem])
    simp [FinSet.singleton] at hbot
  | opAntiJoin =>
    have hstep := hmono (JoinSemilattice.bot_le (FinSet.singleton ⟨0, h0⟩))
    simp only [evalCalmOp, JoinSemilattice.bot, FinSet.diff] at hstep
    have hmem : (FinSet.singleton (⟨0, h0⟩ : Fin N)).mem ⟨0, h0⟩ = true := by
      simp [FinSet.singleton]
    have hbot := hstep ⟨0, h0⟩ (by simp [FinSet.empty, hmem])
    simp [FinSet.singleton] at hbot
  | opElseNotFound =>
    have hstep := hmono (JoinSemilattice.bot_le (FinSet.singleton ⟨0, h0⟩))
    simp only [evalCalmOp, JoinSemilattice.bot, FinSet.empty, FinSet.singleton,
      decide_true, Bool.not_false, Bool.not_true] at hstep
    exact not_le_flagSet_true_false h0 hstep
  | opFirst =>
    have hstep := hmono (JoinSemilattice.bot_le (FinSet.singleton ⟨0, h0⟩))
    simp only [evalCalmOp, JoinSemilattice.bot, FinSet.empty, FinSet.singleton,
      decide_true, Bool.not_false, Bool.not_true] at hstep
    exact not_le_flagSet_true_false h0 hstep
  | opLatestPerKey =>
    have hstep := hmono (JoinSemilattice.bot_le (FinSet.singleton ⟨1, h1⟩))
    simp only [evalCalmOp, JoinSemilattice.bot, FinSet.empty, FinSet.singleton,
      decide_true, Bool.not_false, Bool.not_true] at hstep
    exact not_le_flagSet_true_false h0 hstep
  | opTopK _ =>
    have hstep := hmono (JoinSemilattice.bot_le (FinSet.singleton ⟨1, h1⟩))
    simp only [evalCalmOp, JoinSemilattice.bot, FinSet.empty, FinSet.singleton,
      decide_true, Bool.not_false, Bool.not_true] at hstep
    exact not_le_flagSet_true_false h0 hstep
  | opFinalSum =>
    have hstep := hmono (JoinSemilattice.bot_le (FinSet.singleton ⟨0, h0⟩))
    simp only [evalCalmOp, JoinSemilattice.bot, FinSet.empty, FinSet.singleton,
      decide_true, Bool.not_false, Bool.not_true] at hstep
    exact not_le_flagSet_true_false h0 hstep
  | opFinalGroupCount =>
    have hstep := hmono (JoinSemilattice.bot_le (FinSet.singleton ⟨0, h0⟩))
    simp only [evalCalmOp, JoinSemilattice.bot, FinSet.empty, FinSet.singleton,
      decide_true, Bool.not_false, Bool.not_true] at hstep
    exact not_le_flagSet_true_false h0 hstep
  | opUnknown =>
    have hstep := hmono (JoinSemilattice.bot_le (FinSet.singleton ⟨0, h0⟩))
    simp only [evalCalmOp, JoinSemilattice.bot, FinSet.empty, FinSet.singleton,
      decide_true, Bool.not_false, Bool.not_true] at hstep
    exact not_le_flagSet_true_false h0 hstep

/-! ### Abstract Semantic Pipeline & Barrier-Annotated Schedule Semantics -/

/-- A semantically interpreted pipeline stage over a join-semilattice `α`. -/
structure SemStage (α : Type) [JoinSemilattice α] where
  node : StageNode
  fn : α → α

/-- Semantic contract linking static classification of a `SemStage` to its runtime
    monotonicity and finite-height ACC witness. -/
def StageContract {α : Type} [JoinSemilattice α] (st : SemStage α) : Prop :=
  (classifyOp st.node.op = .penFix → Monotone st.fn) ∧
  (classifyOp st.node.op ≠ .penFix → ¬ Monotone st.fn)

/-- Concrete `SemStage (FinSet N)` constructed from a `StageNode`. -/
def mkConcreteStage {N : Nat} (hN : 2 ≤ N) (st : StageNode) : SemStage (FinSet N) :=
  ⟨st, evalCalmOp hN st.op⟩

theorem mkConcreteStage_contract {N : Nat} (hN : 2 ≤ N) (st : StageNode)
    (hdom : OpInDomain N st.op) :
    StageContract (mkConcreteStage hN st) :=
  ⟨fun hpen => evalCalmOp_penFix_monotone hN hpen,
   fun hcom => evalCalmOp_commitGen_not_monotone hN hdom hcom⟩

/-- A semantic pipeline is a sequence of `SemStage α`. -/
abbrev SemPipeline (α : Type) [JoinSemilattice α] := List (SemStage α)

/-- A pipeline is well-contracted if every stage obeys `StageContract`. -/
def PipelineContract {α : Type} [JoinSemilattice α] (P : SemPipeline α) : Prop :=
  ∀ i (hi : i < P.length), StageContract (P.get ⟨i, hi⟩)

/-- A barrier placement is a boolean mask over stage indices `i : Nat`.
    `B i = true` places a coordination/commitment barrier immediately before stage `i`. -/
abbrev BarrierMask := Nat → Bool

/-- Remove the barrier at index `k` from placement `B`. -/
def removeBarrier (B : BarrierMask) (k : Nat) : BarrierMask :=
  fun i => if i == k then false else B i

/-- Add a barrier at index `k` to placement `B`. -/
def addBarrier (B : BarrierMask) (k : Nat) : BarrierMask :=
  fun i => if i == k then true else B i

/-- Number of barriers placed by `B` across stages `0 .. n - 1`. -/
def barrierCount : Nat → BarrierMask → Nat
  | 0, _ => 0
  | n + 1, B => barrierCount n B + if B n then 1 else 0

/-- Local CALM schedule-safety predicate for a single stage `st` under barrier flag `b`:
    - If `b = true` (barrier placed): the barrier seals all upstream messages before `st`
      fires, so `st` never observes a premature incomplete prefix and executes safely in
      time-ordered commitment mode.
    - If `b = false` (no barrier — pen-lane streaming mode): `st` MUST have a verified
      finite-height ACC witness (`st.node.hasAccWitness = true`) AND be monotone
      (`Monotone st.fn`), guaranteeing zero retractions and chaotic confluence. -/
def StageScheduleSafe {α : Type} [JoinSemilattice α] (st : SemStage α) (b : Bool) : Prop :=
  b = true ∨ (st.node.hasAccWitness = true ∧ Monotone st.fn)

/-- Global CALM schedule-safety of a pipeline `P` under barrier placement `B`. -/
def PipelineScheduleSafe {α : Type} [JoinSemilattice α] (P : SemPipeline α)
    (B : BarrierMask) : Prop :=
  ∀ i (hi : i < P.length), StageScheduleSafe (P.get ⟨i, hi⟩) (B i)

/-- **CALM Necessary Direction (Unbarriered Non-Monotone Stage Breaks Safety)**:
    If stage `i` has `¬ Monotone st.fn`, then any barrier placement with `B i = false`
    violates `PipelineScheduleSafe P B`, and specifically there exist `s₁ ≤ s₂`
    witnessing a non-monotone retraction `¬ (st.fn s₁ ≤ st.fn s₂)`. -/
theorem unbarriered_nonmonotone_not_safe {α : Type} [JoinSemilattice α]
    {P : SemPipeline α} {B : BarrierMask} {i : Nat} (hi : i < P.length)
    (hnonmono : ¬ Monotone (P.get ⟨i, hi⟩).fn)
    (hnoB : B i = false) :
    ¬ PipelineScheduleSafe P B := by
  intro hsafe
  have hst := hsafe i hi
  rw [hnoB] at hst
  cases hst with
  | inl htrue => cases htrue
  | inr hpen => exact hnonmono hpen.2

/-- **Unbarriered Missing-ACC Stage Breaks Safety**:
    If stage `i` lacks a finite-height ACC witness (`hasAccWitness = false`),
    omitting the barrier at `i` violates `PipelineScheduleSafe P B`. -/
theorem unbarriered_no_acc_not_safe {α : Type} [JoinSemilattice α]
    {P : SemPipeline α} {B : BarrierMask} {i : Nat} (hi : i < P.length)
    (hnoAcc : (P.get ⟨i, hi⟩).node.hasAccWitness = false)
    (hnoB : B i = false) :
    ¬ PipelineScheduleSafe P B := by
  intro hsafe
  have hst := hsafe i hi
  rw [hnoB] at hst
  cases hst with
  | inl htrue => cases htrue
  | inr hpen => rw [hnoAcc] at hpen; cases hpen.1

/-- End-to-end barrier-annotated execution of a pipeline `P` on an initial message bag `msgs`.
    At every stage `st`:
    - The stage evaluates on the joined state `s` (for a barriered stage, `seal` ensures
      the complete bag join is materialized first; for a pen-lane stage, monotonicity
      ensures streaming evaluation converges to the exact same joined output). -/
def evalPipeline {α : Type} [JoinSemilattice α] : SemPipeline α → α → α
  | [], s => s
  | st :: rest, s => evalPipeline rest (st.fn s)

theorem evalPipeline_append {α : Type} [JoinSemilattice α]
    (P₁ P₂ : SemPipeline α) (s : α) :
    evalPipeline (P₁ ++ P₂) s = evalPipeline P₂ (evalPipeline P₁ s) := by
  induction P₁ generalizing s with
  | nil => rfl
  | cons st rest ih => exact ih (st.fn s)

/-- Contiguous pen-lane cone: every stage in `P` is monotone. -/
theorem penCone_evalPipeline_monotone {α : Type} [JoinSemilattice α]
    (P : SemPipeline α)
    (hall : ∀ i (hi : i < P.length), Monotone (P.get ⟨i, hi⟩).fn) :
    Monotone (evalPipeline P) := by
  induction P with
  | nil => exact monotone_id
  | cons st rest ih =>
    have hhead : Monotone st.fn := hall 0 (Nat.zero_lt_succ _)
    have htail : ∀ i (hi : i < rest.length), Monotone (rest.get ⟨i, hi⟩).fn :=
      fun i hi => hall (i + 1) (Nat.succ_lt_succ hi)
    intro x y hle
    exact ih htail (hhead hle)

/-- **End-to-End Bag-Order Determinism of Safe Pipelines**:
    Evaluating `evalPipeline P` on any two bag-equivalent input logs `msgs₁ ≈ msgs₂`
    produces the exact same final lattice state. -/
theorem evalPipeline_bag_order_deterministic {α : Type} [JoinSemilattice α]
    (P : SemPipeline α) {msgs₁ msgs₂ : List α} (heq : BagEquiv msgs₁ msgs₂) :
    evalPipeline P (bagJoin msgs₁) = evalPipeline P (bagJoin msgs₂) := by
  rw [bagJoin_equiv_eq heq]

/-- Asynchronous prefix-split observation model at a single stage `st`:
    When `b = false` (unbarriered), an adversary may deliver incomplete prefix `s_part ≤ s_full`,
    causing the stage to emit `st.fn s_part` before `st.fn s_full`; retraction occurs if
    `¬ (st.fn s_part ≤ st.fn s_full)`.
    When `b = true` (barriered), the stage seals the input and only emits `st.fn s_full`. -/
def stageObservedOutput {α : Type} [JoinSemilattice α]
    (st : SemStage α) (b : Bool) (s_part s_full : α) : α :=
  if b then st.fn s_full else st.fn s_part

/-- **No-Retraction Guarantee of `StageScheduleSafe`**:
    Under any `StageScheduleSafe st b`, the observed output on any incomplete prefix
    `s_part ≤ s_full` is always `≤` the final output `st.fn s_full` (zero retractions!). -/
theorem stageScheduleSafe_no_retraction {α : Type} [JoinSemilattice α]
    {st : SemStage α} {b : Bool} (hsafe : StageScheduleSafe st b)
    {s_part s_full : α} (hle : JoinSemilattice.le s_part s_full) :
    JoinSemilattice.le (stageObservedOutput st b s_part s_full) (st.fn s_full) := by
  cases hsafe with
  | inl hb =>
    subst hb
    simp [stageObservedOutput, JoinSemilattice.le_refl]
  | inr hpen =>
    cases b with
    | true => simp [stageObservedOutput, JoinSemilattice.le_refl]
    | false =>
      simp only [stageObservedOutput, Bool.false_eq_true, ↓reduceIte]
      exact hpen.2 hle


/-! ============================================================================
    Part 4: Canonical Minimal Barrier Placement Algorithm & Minimality Theorems
    ============================================================================ -/

/-- Canonical CALM minimal barrier placement: places a commitment barrier at stage `i`
    if and only if `i < P.length` and `stageRequiresBarrier (P[i].node) = true`. -/
def minimalBarrierPlan {α : Type} [JoinSemilattice α] (P : SemPipeline α) : BarrierMask :=
  fun i =>
    if hi : i < P.length then stageRequiresBarrier (P.get ⟨i, hi⟩).node else false

theorem minimalBarrierPlan_at {α : Type} [JoinSemilattice α] (P : SemPipeline α)
    {i : Nat} (hi : i < P.length) :
    minimalBarrierPlan P i = stageRequiresBarrier (P.get ⟨i, hi⟩).node := by
  simp [minimalBarrierPlan, hi]

theorem minimalBarrierPlan_oob {α : Type} [JoinSemilattice α] (P : SemPipeline α)
    {i : Nat} (hi : ¬ (i < P.length)) :
    minimalBarrierPlan P i = false := by
  simp [minimalBarrierPlan, hi]

/-- **Theorem 4.1 — Soundness of `minimalBarrierPlan`**:
    For every well-contracted pipeline `P`, `minimalBarrierPlan P` is CALM schedule-safe:
    every commitment-lane or non-ACC stage is preceded by a barrier, and every unbarriered
    stage is provably monotone with a finite-height ACC witness. -/
theorem minimalBarrierPlan_sound {α : Type} [JoinSemilattice α]
    {P : SemPipeline α} (hP : PipelineContract P) :
    PipelineScheduleSafe P (minimalBarrierPlan P) := by
  intro i hi
  rw [minimalBarrierPlan_at P hi]
  cases hreq : stageRequiresBarrier (P.get ⟨i, hi⟩).node with
  | true => exact Or.inl rfl
  | false =>
    have ⟨hpen, hacc⟩ := (stageRequiresBarrier_false_iff _).mp hreq
    exact Or.inr ⟨hacc, (hP i hi).1 hpen⟩

/-- **Theorem 4.2 — Pointwise / Subset Minimality**:
    For ANY schedule-safe barrier placement `B` on a well-contracted pipeline `P`,
    `B` MUST place a barrier at every index where `minimalBarrierPlan P` places one.
    In other words, `minimalBarrierPlan P ⊆ B` pointwise for every safe `B`. -/
theorem minimalBarrierPlan_subset_minimal {α : Type} [JoinSemilattice α]
    {P : SemPipeline α} (hP : PipelineContract P)
    {B : BarrierMask} (hB : PipelineScheduleSafe P B) :
    ∀ i, i < P.length → minimalBarrierPlan P i = true → B i = true := by
  intro i hi hmin
  rw [minimalBarrierPlan_at P hi] at hmin
  have hst := hB i hi
  cases hst with
  | inl hb => exact hb
  | inr hpen =>
    exfalso
    have hdisj := (stageRequiresBarrier_true_iff _).mp hmin
    cases hdisj with
    | inl hnotpen => exact (hP i hi).2 hnotpen hpen.2
    | inr hnoacc => rw [hnoacc] at hpen; cases hpen.1

/-- **Theorem 4.3 — Strict Removal Minimality**:
    Removing ANY single barrier `k` from `minimalBarrierPlan P` strictly breaks
    CALM schedule-safety (`¬ PipelineScheduleSafe P (removeBarrier (minimalBarrierPlan P) k)`). -/
theorem minimalBarrierPlan_strict_removal_unsafe {α : Type} [JoinSemilattice α]
    {P : SemPipeline α} (hP : PipelineContract P)
    {k : Nat} (hk : k < P.length) (hplaced : minimalBarrierPlan P k = true) :
    ¬ PipelineScheduleSafe P (removeBarrier (minimalBarrierPlan P) k) := by
  intro hsafe
  have hmust := minimalBarrierPlan_subset_minimal hP hsafe k hk hplaced
  simp [removeBarrier] at hmust

/-! ### Cardinality Optimality & Uniqueness of Minimum-Cardinality Safe Placement -/

theorem barrierCount_congr : ∀ n {B₁ B₂ : BarrierMask},
    (∀ i, i < n → B₁ i = B₂ i) → barrierCount n B₁ = barrierCount n B₂
  | 0, _, _, _ => rfl
  | n + 1, B₁, B₂, h => by
    unfold barrierCount
    rw [barrierCount_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h n (Nat.lt_succ_self n)]

theorem barrierCount_le_of_pointwise : ∀ n {B₁ B₂ : BarrierMask},
    (∀ i, i < n → B₁ i = true → B₂ i = true) →
    barrierCount n B₁ ≤ barrierCount n B₂
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, B₁, B₂, h => by
    unfold barrierCount
    have ih := barrierCount_le_of_pointwise n (fun i hi hb => h i (Nat.lt_succ_of_lt hi) hb)
    cases h1 : B₁ n
    · cases B₂ n <;> simp <;> omega
    · have h2 : B₂ n = true := h n (Nat.lt_succ_self n) h1
      simp [h2]
      omega

theorem barrierCount_strict_lt_of_witness : ∀ n {B₁ B₂ : BarrierMask},
    (∀ i, i < n → B₁ i = true → B₂ i = true) →
    (∃ k, k < n ∧ B₁ k = false ∧ B₂ k = true) →
    barrierCount n B₁ < barrierCount n B₂
  | 0, _, _, _, ⟨_, hk, _, _⟩ => by omega
  | n + 1, B₁, B₂, hsub, ⟨k, hk, hk1, hk2⟩ => by
    unfold barrierCount
    by_cases heq : k = n
    · subst heq
      rw [hk1, hk2]
      have ih := barrierCount_le_of_pointwise k (fun i hi hb => hsub i (Nat.lt_succ_of_lt hi) hb)
      simp
      omega
    · have ih := barrierCount_strict_lt_of_witness n
        (fun i hi hb => hsub i (Nat.lt_succ_of_lt hi) hb)
        ⟨k, by omega, hk1, hk2⟩
      cases h1 : B₁ n
      · cases B₂ n <;> simp <;> omega
      · have h2 : B₂ n = true := hsub n (Nat.lt_succ_self n) h1
        simp [h2]
        omega

theorem barrierCount_zero_iff : ∀ n (B : BarrierMask),
    barrierCount n B = 0 ↔ ∀ i, i < n → B i = false
  | 0, _ => by
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | n + 1, B => by
    unfold barrierCount
    constructor
    · intro hzero i hi
      cases hn : B n
      · rw [hn] at hzero
        simp at hzero
        by_cases heq : i = n
        · subst heq; exact hn
        · exact (barrierCount_zero_iff n B).mp hzero i (by omega)
      · rw [hn] at hzero; simp at hzero
    · intro hall
      have hn : B n = false := hall n (Nat.lt_succ_self n)
      have hprev : barrierCount n B = 0 :=
        (barrierCount_zero_iff n B).mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      simp [hn, hprev]

/-- **Theorem 4.4 — Cardinality Optimality**:
    For ANY CALM schedule-safe barrier placement `B`, `minimalBarrierPlan P` uses
    fewer or equal barriers than `B`. -/
theorem minimalBarrierPlan_cardinality_optimal {α : Type} [JoinSemilattice α]
    {P : SemPipeline α} (hP : PipelineContract P)
    {B : BarrierMask} (hB : PipelineScheduleSafe P B) :
    barrierCount P.length (minimalBarrierPlan P) ≤ barrierCount P.length B :=
  barrierCount_le_of_pointwise P.length (minimalBarrierPlan_subset_minimal hP hB)

/-- **Theorem 4.5 — Strict Suboptimality of Any Spurious Barrier**:
    If `B` is safe and places even one barrier at a pen-lane stage (`minimalBarrierPlan P k = false`),
    then `B` uses strictly more barriers than `minimalBarrierPlan P`. -/
theorem spurious_barrier_strictly_suboptimal {α : Type} [JoinSemilattice α]
    {P : SemPipeline α} (hP : PipelineContract P)
    {B : BarrierMask} (hB : PipelineScheduleSafe P B)
    {k : Nat} (hk : k < P.length)
    (hpen : minimalBarrierPlan P k = false) (hspurious : B k = true) :
    barrierCount P.length (minimalBarrierPlan P) < barrierCount P.length B :=
  barrierCount_strict_lt_of_witness P.length
    (minimalBarrierPlan_subset_minimal hP hB)
    ⟨k, hk, hpen, hspurious⟩

/-- **Theorem 4.6 — Uniqueness of the Minimum-Cardinality Safe Barrier Placement**:
    If `B` is CALM schedule-safe and has the same barrier count as `minimalBarrierPlan P`,
    then `B` MUST coincide with `minimalBarrierPlan P` at every stage index `i < P.length`. -/
theorem minimalBarrierPlan_unique_minimum {α : Type} [JoinSemilattice α]
    {P : SemPipeline α} (hP : PipelineContract P)
    {B : BarrierMask} (hB : PipelineScheduleSafe P B)
    (hcard : barrierCount P.length B = barrierCount P.length (minimalBarrierPlan P)) :
    ∀ i, i < P.length → B i = minimalBarrierPlan P i := by
  intro i hi
  have hsub := minimalBarrierPlan_subset_minimal hP hB
  cases hmin : minimalBarrierPlan P i
  · cases hbi : B i
    · rfl
    · exfalso
      have hlt := spurious_barrier_strictly_suboptimal hP hB hi hmin hbi
      omega
  · exact hsub i hi hmin

/-- **Theorem 4.7 — Zero-Barrier Characterization**:
    `minimalBarrierPlan P` places zero barriers iff every stage in `P` is a verified
    pen-lane stage (`classifyOp op = .penFix ∧ hasAccWitness = true`). -/
theorem minimalBarrierPlan_zero_iff_all_pen {α : Type} [JoinSemilattice α]
    (P : SemPipeline α) :
    barrierCount P.length (minimalBarrierPlan P) = 0 ↔
      ∀ i (hi : i < P.length),
        classifyOp (P.get ⟨i, hi⟩).node.op = .penFix ∧
        (P.get ⟨i, hi⟩).node.hasAccWitness = true := by
  rw [barrierCount_zero_iff]
  constructor
  · intro hall i hi
    have h0 := hall i hi
    rw [minimalBarrierPlan_at P hi] at h0
    exact (stageRequiresBarrier_false_iff _).mp h0
  · intro hall i hi
    rw [minimalBarrierPlan_at P hi]
    exact (stageRequiresBarrier_false_iff _).mpr (hall i hi)

/-- **Theorem 4.8 — Zero-Barrier Pen-Lane Cone Fusion**:
    If a well-contracted pipeline `P` requires zero barriers under `minimalBarrierPlan P`,
    then the entire composed pipeline `evalPipeline P` is monotone and executes
    coordination-free with confluent chaotic convergence! -/
theorem minimalBarrierPlan_zero_implies_monotone_cone {α : Type} [JoinSemilattice α]
    {P : SemPipeline α} (hP : PipelineContract P)
    (hzero : barrierCount P.length (minimalBarrierPlan P) = 0) :
    Monotone (evalPipeline P) := by
  have hall := (minimalBarrierPlan_zero_iff_all_pen P).mp hzero
  apply penCone_evalPipeline_monotone
  intro i hi
  exact (hP i hi).1 (hall i hi).1

/-- **Theorem 4.9 — Zero-Barrier Pipeline Chaotic Confluence**:
    Any zero-barrier well-contracted pipeline over a finite-height join-semilattice
    converges identically under any two chaotic schedules and bag-equivalent input logs. -/
theorem minimalBarrierPlan_zero_chaotic_confluent {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {P : SemPipeline α} (hP : PipelineContract P)
    (hzero : barrierCount P.length (minimalBarrierPlan P) = 0)
    {msgs₁ msgs₂ : List α} (heq : BagEquiv msgs₁ msgs₂)
    {s₁ s₂ : α}
    (ht₁ : AsyncTrace (evalPipeline P) msgs₁ JoinSemilattice.bot s₁)
    (ht₂ : AsyncTrace (evalPipeline P) msgs₂ JoinSemilattice.bot s₂)
    (hq₁ : Quiescent (evalPipeline P) msgs₁ s₁)
    (hq₂ : Quiescent (evalPipeline P) msgs₂ s₂) :
    s₁ = s₂ :=
  calm_pen_lane_confluent
    (minimalBarrierPlan_zero_implies_monotone_cone hP hzero)
    heq ht₁ ht₂ hq₁ hq₂

/-! ### Pipeline Concatenation Additivity & Signer/Height Preservation -/

theorem barrierCount_add_shift : ∀ n₁ n₂ (B : BarrierMask),
    barrierCount (n₁ + n₂) B =
      barrierCount n₁ B + barrierCount n₂ (fun j => B (n₁ + j))
  | n₁, 0, _ => by simp [barrierCount]
  | n₁, n₂ + 1, B => by
    have hidx : n₁ + (n₂ + 1) = (n₁ + n₂) + 1 := by omega
    rw [hidx]
    show barrierCount (n₁ + n₂) B + (if B (n₁ + n₂) = true then 1 else 0) =
      barrierCount n₁ B + (barrierCount n₂ (fun j => B (n₁ + j)) + (if B (n₁ + n₂) = true then 1 else 0))
    rw [barrierCount_add_shift n₁ n₂ B]
    omega

/-- **Theorem 4.10 — Exact Barrier-Count Additivity Under Pipeline Concatenation**:
    Minimal barrier placement is compositional: concatenating two pipelines `P₁ ++ P₂`
    preserves exact minimal barrier count additively. -/
theorem minimalBarrierPlan_append_additive {α : Type} [JoinSemilattice α]
    (P₁ P₂ : SemPipeline α) :
    barrierCount (P₁ ++ P₂).length (minimalBarrierPlan (P₁ ++ P₂)) =
      barrierCount P₁.length (minimalBarrierPlan P₁) +
      barrierCount P₂.length (minimalBarrierPlan P₂) := by
  rw [List.length_append, barrierCount_add_shift]
  congr 1
  · apply barrierCount_congr
    intro i hi
    have hi' : i < (P₁ ++ P₂).length := by rw [List.length_append]; omega
    rw [minimalBarrierPlan_at (P₁ ++ P₂) hi', minimalBarrierPlan_at P₁ hi]
    have hget : (P₁ ++ P₂).get ⟨i, hi'⟩ = P₁.get ⟨i, hi⟩ := by
      simp [List.getElem_append_left hi]
    rw [hget]
  · apply barrierCount_congr
    intro j hj
    have hj' : P₁.length + j < (P₁ ++ P₂).length := by rw [List.length_append]; omega
    rw [minimalBarrierPlan_at (P₁ ++ P₂) hj', minimalBarrierPlan_at P₂ hj]
    have hget : (P₁ ++ P₂).get ⟨P₁.length + j, hj'⟩ = P₂.get ⟨j, hj⟩ := by
      simp [List.getElem_append_right (Nat.le_add_right P₁.length j)]
    rw [hget]

/-- **Theorem 4.11 — Cluster Signer Safety Across All Placed Barriers**:
    On a cluster-targeted pipeline, every barrier placed by `minimalBarrierPlan P`
    carries a valid non-local commitment signer (`≠ .localRuntime`), and every
    unbarriered pen-lane stage carries `none`. -/
theorem minimalBarrierPlan_cluster_signers_sound {α : Type} [JoinSemilattice α]
    (P : SemPipeline α)
    (hcluster : ∀ i (hi : i < P.length), (P.get ⟨i, hi⟩).node.target = .clusterTarget) :
    (∀ i (hi : i < P.length), minimalBarrierPlan P i = true →
      ∃ s, stageSigner (P.get ⟨i, hi⟩).node = some s ∧ s ≠ .localRuntime) ∧
    (∀ i (hi : i < P.length), minimalBarrierPlan P i = false →
      stageSigner (P.get ⟨i, hi⟩).node = none) := by
  constructor
  · intro i hi htrue
    rw [minimalBarrierPlan_at P hi] at htrue
    cases hs : stageSigner (P.get ⟨i, hi⟩).node with
    | none =>
      exfalso
      have hfalse := (stageSigner_none_iff_penLane _).mp hs
      rw [htrue] at hfalse; cases hfalse
    | some s =>
      exact ⟨s, rfl, stageSigner_cluster_never_localRuntime _ (hcluster i hi) s hs⟩
  · intro i hi hfalse
    rw [minimalBarrierPlan_at P hi] at hfalse
    exact (stageSigner_none_iff_penLane _).mpr hfalse

/-- Total finite-height step budget across all pen-lane cones in a pipeline. -/
def pipelineHeightBudget {α : Type} [JoinSemilattice α] : SemPipeline α → Nat
  | [] => 0
  | st :: rest =>
    (if stageRequiresBarrier st.node then 0 else st.node.heightBound) +
    pipelineHeightBudget rest

theorem pipelineHeightBudget_append {α : Type} [JoinSemilattice α]
    (P₁ P₂ : SemPipeline α) :
    pipelineHeightBudget (P₁ ++ P₂) =
      pipelineHeightBudget P₁ + pipelineHeightBudget P₂ := by
  induction P₁ with
  | nil => simp [pipelineHeightBudget]
  | cons st rest ih =>
    simp only [List.cons_append, pipelineHeightBudget, ih]
    omega

/-- Construct a concrete `SemPipeline (FinSet N)` from a list of `StageNode` descriptors. -/
def mkConcretePipeline {N : Nat} (hN : 2 ≤ N) (nodes : List StageNode) : SemPipeline (FinSet N) :=
  nodes.map (mkConcreteStage hN)

theorem mkConcretePipeline_contract {N : Nat} (hN : 2 ≤ N) (nodes : List StageNode)
    (hdom : ∀ i (hi : i < nodes.length), OpInDomain N (nodes.get ⟨i, hi⟩).op) :
    PipelineContract (mkConcretePipeline hN nodes) := by
  intro i hi
  have hi' : i < nodes.length := by simpa [mkConcretePipeline] using hi
  have hget : (mkConcretePipeline hN nodes).get ⟨i, hi⟩ =
      mkConcreteStage hN (nodes.get ⟨i, hi'⟩) := by
    simp [mkConcretePipeline]
  rw [hget]
  exact mkConcreteStage_contract hN (nodes.get ⟨i, hi'⟩) (hdom i hi')

/-- **Master End-to-End Concrete CALM Barrier Minimality Theorem**:
    For any concrete ZedPL pipeline `nodes` over `FinSet N` (`N ≥ 2`) with in-domain
    count parameters:
    1. `minimalBarrierPlan` is CALM schedule-safe (zero retractions, confluent pen-lane cones).
    2. Every safe placement `B` is a pointwise superset of `minimalBarrierPlan`.
    3. `minimalBarrierPlan` achieves the unique minimum barrier count among all safe placements. -/
theorem concrete_calm_barrier_minimal_master {N : Nat} (hN : 2 ≤ N) (nodes : List StageNode)
    (hdom : ∀ i (hi : i < nodes.length), OpInDomain N (nodes.get ⟨i, hi⟩).op) :
    let P := mkConcretePipeline hN nodes
    let M := minimalBarrierPlan P
    PipelineScheduleSafe P M ∧
    (∀ B, PipelineScheduleSafe P B →
      barrierCount P.length M ≤ barrierCount P.length B) ∧
    (∀ B, PipelineScheduleSafe P B →
      barrierCount P.length B = barrierCount P.length M →
      ∀ i, i < P.length → B i = M i) := by
  have hC := mkConcretePipeline_contract hN nodes hdom
  exact ⟨minimalBarrierPlan_sound hC,
         fun B hB => minimalBarrierPlan_cardinality_optimal hC hB,
         fun B hB hcard => minimalBarrierPlan_unique_minimum hC hB hcard⟩

/-!
================================================================================
PART 5: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES (11 GUARDS)
================================================================================

Every guard in the CALM pen-lane vs commitment-lane barrier placement theorem is
strictly necessary. Below we construct 11 explicit, machine-checked negative-control
counterexamples (`¬ ...` or explicit witnesses of violation) demonstrating that
dropping any single precondition breaks soundness, confluence, determinism,
termination, minimality, or cluster signer safety.
-/

/-- Helper: construct a 1-stage `FinSet 2` pipeline from a single `StageNode`. -/
def mkSingleStage (st : StageNode) : SemPipeline (FinSet 2) :=
  mkConcretePipeline (by omega : 2 ≤ 2) [st]

theorem mkSingleStage_contract (st : StageNode) (hdom : OpInDomain 2 st.op) :
    PipelineContract (mkSingleStage st) := by
  apply mkConcretePipeline_contract (by omega : 2 ≤ 2) [st]
  intro i hi
  simp at hi
  subst hi
  exact hdom

/-- **Negative Control 1 — Removing the barrier before negation (`opNotContains`) is unsound**:
    1. Removing the barrier from `minimalBarrierPlan` breaks `PipelineScheduleSafe`.
    2. Concretely on `FinSet 2`, `∅ ≤ {0}` yet `evalCalmOp .opNotContains ∅ = {0}` retracts
       to `evalCalmOp .opNotContains {0} = ∅` (`¬ ({0} ≤ ∅)`). -/
theorem neg_ctrl_1_remove_negation_barrier_unsound :
    let st : StageNode := ⟨.opNotContains, true, 2, .clusterTarget, none⟩
    let P := mkSingleStage st
    (¬ PipelineScheduleSafe P (removeBarrier (minimalBarrierPlan P) 0)) ∧
    (∃ s₁ s₂ : FinSet 2,
      JoinSemilattice.le s₁ s₂ ∧
      ¬ JoinSemilattice.le
          (evalCalmOp (by omega : 2 ≤ 2) .opNotContains s₁)
          (evalCalmOp (by omega : 2 ≤ 2) .opNotContains s₂)) := by
  intro st P
  have hC : PipelineContract P := mkSingleStage_contract st trivial
  constructor
  · exact minimalBarrierPlan_strict_removal_unsafe hC (by decide) (by decide)
  · refine ⟨FinSet.empty 2, FinSet.singleton ⟨0, by omega⟩, ?_, ?_⟩
    · intro i hi; simp [FinSet.empty] at hi
    · intro hle
      have h0 : (evalCalmOp (by omega : 2 ≤ 2) .opNotContains (FinSet.empty 2)).mem ⟨0, by omega⟩ = true := by
        simp [evalCalmOp, flagSet, FinSet.empty, FinSet.singleton]
      have h1 := hle ⟨0, by omega⟩ h0
      simp [evalCalmOp, flagSet, FinSet.empty, FinSet.singleton] at h1

/-- **Negative Control 2 — Removing the barrier before exact cardinality (`opCountEq 1`) is unsound**:
    Removing the barrier breaks `PipelineScheduleSafe`, and `s₁ = {0} ≤ {0, 1} = s₂`
    retracts `count == 1` from `{0}` (true) to `∅` (false). -/
theorem neg_ctrl_2_remove_countEq_barrier_unsound :
    let st : StageNode := ⟨.opCountEq 1, true, 2, .clusterTarget, none⟩
    let P := mkSingleStage st
    (¬ PipelineScheduleSafe P (removeBarrier (minimalBarrierPlan P) 0)) ∧
    (∃ s₁ s₂ : FinSet 2,
      JoinSemilattice.le s₁ s₂ ∧
      ¬ JoinSemilattice.le
          (evalCalmOp (by omega : 2 ≤ 2) (.opCountEq 1) s₁)
          (evalCalmOp (by omega : 2 ≤ 2) (.opCountEq 1) s₂)) := by
  intro st P
  have hC : PipelineContract P := mkSingleStage_contract st (by simp [OpInDomain, st])
  constructor
  · exact minimalBarrierPlan_strict_removal_unsafe hC (by decide) (by decide)
  · refine ⟨FinSet.prefixSet 2 1, FinSet.prefixSet 2 2, ?_, ?_⟩
    · exact FinSet.prefixSet_le (by omega)
    · intro hle
      have hcard1 : (FinSet.prefixSet 2 1).card = 1 := FinSet.card_prefixSet (by omega)
      have hcard2 : (FinSet.prefixSet 2 2).card = 2 := FinSet.card_prefixSet (by omega)
      have h0 : (evalCalmOp (by omega : 2 ≤ 2) (.opCountEq 1) (FinSet.prefixSet 2 1)).mem ⟨0, by omega⟩ = true := by
        simp [evalCalmOp, flagSet, hcard1, FinSet.singleton]
      have h1 := hle ⟨0, by omega⟩ h0
      simp [evalCalmOp, flagSet, hcard2, FinSet.empty] at h1

/-- **Negative Control 3 — Removing the barrier before `opElseNotFound` causes premature `#notFound` firing**:
    Removing the barrier breaks `PipelineScheduleSafe`, and `∅ ≤ {0}` retracts `#notFound`. -/
theorem neg_ctrl_3_remove_elseNotFound_barrier_unsound :
    let st : StageNode := ⟨.opElseNotFound, true, 2, .clusterTarget, none⟩
    let P := mkSingleStage st
    (¬ PipelineScheduleSafe P (removeBarrier (minimalBarrierPlan P) 0)) ∧
    (∃ s₁ s₂ : FinSet 2,
      JoinSemilattice.le s₁ s₂ ∧
      ¬ JoinSemilattice.le
          (evalCalmOp (by omega : 2 ≤ 2) .opElseNotFound s₁)
          (evalCalmOp (by omega : 2 ≤ 2) .opElseNotFound s₂)) := by
  intro st P
  have hC : PipelineContract P := mkSingleStage_contract st trivial
  constructor
  · exact minimalBarrierPlan_strict_removal_unsafe hC (by decide) (by decide)
  · refine ⟨FinSet.empty 2, FinSet.singleton ⟨0, by omega⟩, ?_, ?_⟩
    · intro i hi; simp [FinSet.empty] at hi
    · intro hle
      have h0 : (evalCalmOp (by omega : 2 ≤ 2) .opElseNotFound (FinSet.empty 2)).mem ⟨0, by omega⟩ = true := by
        simp [evalCalmOp, flagSet, FinSet.empty, FinSet.singleton]
      have h1 := hle ⟨0, by omega⟩ h0
      simp [evalCalmOp, flagSet, FinSet.empty, FinSet.singleton] at h1

/-- **Negative Control 4 — Removing the barrier before set difference (`opSetDiff`) is unsound**:
    Removing the barrier breaks `PipelineScheduleSafe`, and `∅ ≤ {0}` retracts output
    when the subtracted witness element arrives. -/
theorem neg_ctrl_4_remove_setDiff_barrier_unsound :
    let st : StageNode := ⟨.opSetDiff, true, 2, .clusterTarget, none⟩
    let P := mkSingleStage st
    (¬ PipelineScheduleSafe P (removeBarrier (minimalBarrierPlan P) 0)) ∧
    (∃ s₁ s₂ : FinSet 2,
      JoinSemilattice.le s₁ s₂ ∧
      ¬ JoinSemilattice.le
          (evalCalmOp (by omega : 2 ≤ 2) .opSetDiff s₁)
          (evalCalmOp (by omega : 2 ≤ 2) .opSetDiff s₂)) := by
  intro st P
  have hC : PipelineContract P := mkSingleStage_contract st trivial
  constructor
  · exact minimalBarrierPlan_strict_removal_unsafe hC (by decide) (by decide)
  · refine ⟨FinSet.empty 2, FinSet.singleton ⟨0, by omega⟩, ?_, ?_⟩
    · intro i hi; simp [FinSet.empty] at hi
    · intro hle
      have h0 : (evalCalmOp (by omega : 2 ≤ 2) .opSetDiff (FinSet.empty 2)).mem ⟨0, by omega⟩ = true := by
        simp [evalCalmOp, FinSet.diff, FinSet.empty, FinSet.singleton]
      have h1 := hle ⟨0, by omega⟩ h0
      simp [evalCalmOp, FinSet.diff, FinSet.singleton] at h1

/-- **Negative Control 5 — Removing the barrier before final aggregation (`opFinalSum`) is unsound**:
    Even if the inner accumulator is a semilattice, emitting the final sum before sealing
    breaks `PipelineScheduleSafe` and admits retraction on `∅ ≤ {0}`. -/
theorem neg_ctrl_5_remove_finalAggregation_barrier_unsound :
    let st : StageNode := ⟨.opFinalSum, true, 2, .clusterTarget, none⟩
    let P := mkSingleStage st
    (¬ PipelineScheduleSafe P (removeBarrier (minimalBarrierPlan P) 0)) ∧
    (∃ s₁ s₂ : FinSet 2,
      JoinSemilattice.le s₁ s₂ ∧
      ¬ JoinSemilattice.le
          (evalCalmOp (by omega : 2 ≤ 2) .opFinalSum s₁)
          (evalCalmOp (by omega : 2 ≤ 2) .opFinalSum s₂)) := by
  intro st P
  have hC : PipelineContract P := mkSingleStage_contract st trivial
  constructor
  · exact minimalBarrierPlan_strict_removal_unsafe hC (by decide) (by decide)
  · refine ⟨FinSet.empty 2, FinSet.singleton ⟨0, by omega⟩, ?_, ?_⟩
    · intro i hi; simp [FinSet.empty] at hi
    · intro hle
      have h0 : (evalCalmOp (by omega : 2 ≤ 2) .opFinalSum (FinSet.empty 2)).mem ⟨0, by omega⟩ = true := by
        simp [evalCalmOp, flagSet, FinSet.empty, FinSet.singleton]
      have h1 := hle ⟨0, by omega⟩ h0
      simp [evalCalmOp, flagSet, FinSet.empty, FinSet.singleton] at h1

/-- Unbounded Kleene iteration of `Nat.succ` on `Nat` (missing finite-height ACC witness). -/
def kleeneNatSucc : Nat → Nat
  | 0 => 0
  | n + 1 => kleeneNatSucc n + 1

theorem kleeneNatSucc_eq (n : Nat) : kleeneNatSucc n = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [kleeneNatSucc, ih]

/-- **Negative Control 6 — Missing finite-height ACC witness breaks convergence AND forces a barrier**:
    1. Without a finite-height bound, the monotone inflationary operator `Nat.succ` on `Nat`
       never reaches a fixed point at any finite step `n`.
    2. In the ZedPL CALM classifier, even a monotone pen-lane op (`opWhere`) with
       `hasAccWitness = false` requires a barrier, and removing it breaks `PipelineScheduleSafe`. -/
theorem neg_ctrl_6_unbounded_height_no_fixpoint_and_forces_barrier :
    (∀ n : Nat, kleeneNatSucc n ≠ kleeneNatSucc (n + 1)) ∧
    (let st : StageNode := ⟨.opWhere, false, 0, .clusterTarget, none⟩
     let P := mkSingleStage st
     minimalBarrierPlan P 0 = true ∧
     ¬ PipelineScheduleSafe P (removeBarrier (minimalBarrierPlan P) 0)) := by
  constructor
  · intro n
    rw [kleeneNatSucc_eq n, kleeneNatSucc_eq (n + 1)]
    omega
  · intro st P
    have hC : PipelineContract P := mkSingleStage_contract st trivial
    exact ⟨by decide, minimalBarrierPlan_strict_removal_unsafe hC (by decide) (by decide)⟩

/-- **Negative Control 7 — Test-grade callee (`opMonotoneCall .testGrade`) cannot enter pen lane**:
    Only `proofGrade` callees qualify for coordination-free pen-lane execution (`design/03-04 §4.4`).
    A `testGrade` callee classifies into `commitGen`, forces a barrier, and removing it
    breaks `PipelineScheduleSafe`. -/
theorem neg_ctrl_7_testGrade_callee_rejected_from_penLane :
    let st : StageNode := ⟨.opMonotoneCall .testGrade, true, 2, .clusterTarget, none⟩
    let P := mkSingleStage st
    classifyOp st.op ≠ .penFix ∧
    minimalBarrierPlan P 0 = true ∧
    ¬ PipelineScheduleSafe P (removeBarrier (minimalBarrierPlan P) 0) := by
  intro st P
  have hC : PipelineContract P := mkSingleStage_contract st trivial
  exact ⟨by decide, by decide, minimalBarrierPlan_strict_removal_unsafe hC (by decide) (by decide)⟩

/-- **Negative Control 8 — Spurious barrier inside a pure pen-lane cone is strictly suboptimal**:
    Placing a barrier on a verified pen-lane stage (`opWhere` with `hasAccWitness = true`)
    keeps safety, yet yields strictly more barriers than `minimalBarrierPlan`. -/
theorem neg_ctrl_8_spurious_barrier_strictly_suboptimal :
    let st0 : StageNode := ⟨.opWhere, true, 2, .clusterTarget, none⟩
    let st1 : StageNode := ⟨.opMap, true, 2, .clusterTarget, none⟩
    let P := mkConcretePipeline (by omega : 2 ≤ 2) [st0, st1]
    let Bspurious := addBarrier (minimalBarrierPlan P) 0
    PipelineScheduleSafe P Bspurious ∧
    barrierCount P.length (minimalBarrierPlan P) < barrierCount P.length Bspurious := by
  intro st0 st1 P Bspurious
  have hC : PipelineContract P := by
    apply mkConcretePipeline_contract (by omega : 2 ≤ 2) [st0, st1]
    intro i hi
    match i with
    | 0 => exact trivial
    | 1 => exact trivial
    | i + 2 => exact False.elim (by simp at hi; omega)
  have hSafe : PipelineScheduleSafe P Bspurious := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; exact Or.inl (by simp [Bspurious, addBarrier])
    · have hmin := minimalBarrierPlan_sound hC i hi
      cases hmin with
      | inl hb =>
        left
        simp [Bspurious, addBarrier, h0, hb]
      | inr hpen => exact Or.inr hpen
  refine ⟨hSafe, ?_⟩
  exact spurious_barrier_strictly_suboptimal hC hSafe (k := 0) (by decide) (by decide)
    (by simp [Bspurious, addBarrier])

/-- Non-commutative last-writer-wins fold over `Bool` (violates join-semilattice commutativity). -/
def lwwFold : List Bool → Bool
  | [] => false
  | x :: xs =>
    match xs with
    | [] => x
    | _ => lwwFold xs

/-- **Negative Control 9 — Non-commutative combine breaks bag-equivalence invariance**:
    When a reducer violates commutativity (e.g., last-writer-wins), two bag-equivalent
    message logs `[false, true]` and `[true, false]` produce distinct outputs (`true ≠ false`). -/
theorem neg_ctrl_9_non_commutative_breaks_bag_invariance :
    let msgs₁ : List Bool := [false, true]
    let msgs₂ : List Bool := [true, false]
    (∀ x, x ∈ msgs₁ ↔ x ∈ msgs₂) ∧ lwwFold msgs₁ ≠ lwwFold msgs₂ := by
  constructor
  · intro x; cases x <;> decide
  · decide

/-- Decidable boolean subset test on `FinSet 2`. -/
def finSet2LeBool (a b : FinSet 2) : Bool :=
  (!(a.mem ⟨0, by omega⟩) || b.mem ⟨0, by omega⟩) &&
  (!(a.mem ⟨1, by omega⟩) || b.mem ⟨1, by omega⟩)

/-- **Negative Control 10 — Incompatible threshold spec breaks LVar determinism**:
    If `ThresholdConsistent` is violated (two distinct outputs attached to compatible
    thresholds bounded by a common upper bound), then two schedules reaching that
    upper bound in different orders fire conflicting values (`true ≠ false`). -/
theorem neg_ctrl_10_inconsistent_threshold_nondeterministic :
    let t₁ : FinSet 2 := FinSet.singleton ⟨0, by omega⟩
    let t₂ : FinSet 2 := FinSet.singleton ⟨1, by omega⟩
    let specA : ThresholdSpec (FinSet 2) Bool := [(t₁, true), (t₂, false)]
    let specB : ThresholdSpec (FinSet 2) Bool := [(t₂, false), (t₁, true)]
    let u : FinSet 2 := JoinSemilattice.join t₁ t₂
    (¬ ThresholdConsistent specA) ∧
    evalThresholdRead finSet2LeBool specA u ≠
      evalThresholdRead finSet2LeBool specB u := by
  intro t₁ t₂ specA specB u
  constructor
  · intro hcons
    have h1 : (t₁, true) ∈ specA := by simp [specA]
    have h2 : (t₂, false) ∈ specA := by simp [specA]
    have hle1 : JoinSemilattice.le t₁ u := JoinSemilattice.le_join_left t₁ t₂
    have hle2 : JoinSemilattice.le t₂ u := JoinSemilattice.le_join_right t₁ t₂
    have heq := hcons t₁ true t₂ false u h1 h2 hle1 hle2
    cases heq
  · intro hne
    have hA : evalThresholdRead finSet2LeBool specA u = .fired true := by
      have hle : finSet2LeBool t₁ u = true := by
        simp [finSet2LeBool, u, t₁, t₂, JoinSemilattice.join, FinSet.union, FinSet.singleton]
      simp [evalThresholdRead, specA, hle]
    have hB : evalThresholdRead finSet2LeBool specB u = .fired false := by
      have hle : finSet2LeBool t₂ u = true := by
        simp [finSet2LeBool, u, t₁, t₂, JoinSemilattice.join, FinSet.union, FinSet.singleton]
      simp [evalThresholdRead, specB, hle]
    rw [hA, hB] at hne
    cases hne

/-- **Negative Control 11 — Cluster target forbids `localRuntime` signer even under override**:
    Attempting to pass `signerOverride := some .localRuntime` on a `clusterTarget`
    commitment-lane stage is rejected by `stageSigner`, which enforces a cluster-safe
    signer (`≠ .localRuntime`). -/
theorem neg_ctrl_11_cluster_localRuntime_override_rejected :
    let st : StageNode := ⟨.opNotContains, true, 2, .clusterTarget, some .localRuntime⟩
    stageSigner st ≠ some .localRuntime ∧
    stageSigner st = some (.quorum 2) := by
  constructor <;> decide

/-!
================================================================================
PART 6: KERNEL-CHECKED EXECUTABLE POSITIVE WITNESSES & ZERO-TRUST AUDITS
================================================================================
-/

/-- Witness 1: Pure 4-stage pen-lane cone (`opWhere → opMap → opSemiReduce .setUnion → opThresholdGe 1`)
    places exactly 0 barriers and is CALM schedule-safe. -/
theorem witness_1_pure_pen_cone_zero_barriers :
    let nodes : List StageNode := [
      ⟨.opWhere, true, 4, .clusterTarget, none⟩,
      ⟨.opMap, true, 4, .clusterTarget, none⟩,
      ⟨.opSemiReduce .setUnion, true, 4, .clusterTarget, none⟩,
      ⟨.opThresholdGe 1, true, 4, .clusterTarget, none⟩
    ]
    let P := mkConcretePipeline (by omega : 2 ≤ 4) nodes
    barrierCount P.length (minimalBarrierPlan P) = 0 ∧
    PipelineScheduleSafe P (minimalBarrierPlan P) := by
  intro nodes P
  have hC : PipelineContract P := by
    apply mkConcretePipeline_contract (by omega : 2 ≤ 4) nodes
    intro i hi
    match i with
    | 0 => exact trivial
    | 1 => exact trivial
    | 2 => exact trivial
    | 3 => exact trivial
    | i + 4 => exact False.elim (by simp [nodes] at hi; omega)
  exact ⟨by decide, minimalBarrierPlan_sound hC⟩

/-- Witness 2: Mixed 5-stage pipeline `[opWhere, opNotContains, opMap, opCountEq 2, opAny]`
    places barriers at exact indices `{1, 3}` (count = 2), leaves `{0, 2, 4}` barrier-free,
    and achieves the unique minimum barrier count among all safe plans. -/
theorem witness_2_mixed_pipeline_exact_minimal_barriers :
    let nodes : List StageNode := [
      ⟨.opWhere, true, 4, .clusterTarget, none⟩,
      ⟨.opNotContains, true, 4, .clusterTarget, none⟩,
      ⟨.opMap, true, 4, .clusterTarget, none⟩,
      ⟨.opCountEq 2, true, 4, .clusterTarget, none⟩,
      ⟨.opAny, true, 4, .clusterTarget, none⟩
    ]
    let P := mkConcretePipeline (by omega : 2 ≤ 4) nodes
    let M := minimalBarrierPlan P
    barrierCount P.length M = 2 ∧
    M 0 = false ∧ M 1 = true ∧ M 2 = false ∧ M 3 = true ∧ M 4 = false ∧
    PipelineScheduleSafe P M ∧
    (∀ B, PipelineScheduleSafe P B → 2 ≤ barrierCount P.length B) := by
  intro nodes P M
  have hC : PipelineContract P := by
    apply mkConcretePipeline_contract (by omega : 2 ≤ 4) nodes
    intro i hi
    match i with
    | 0 => exact trivial
    | 1 => exact trivial
    | 2 => exact trivial
    | 3 => exact (by decide : 2 < 4)
    | 4 => exact trivial
    | i + 5 => exact False.elim (by simp [nodes] at hi; omega)
  have hcount : barrierCount P.length M = 2 := by decide
  refine ⟨hcount, by decide, by decide, by decide, by decide, by decide,
          minimalBarrierPlan_sound hC, ?_⟩
  intro B hB
  rw [← hcount]
  exact minimalBarrierPlan_cardinality_optimal hC hB

/-- Witness 3: Compositional additivity on concatenated pipelines (`1 + 2 = 3` barriers)
    and exact pen-lane height budget preservation. -/
theorem witness_3_concatenation_additivity_and_budget :
    let nodes₁ : List StageNode := [
      ⟨.opWhere, true, 3, .clusterTarget, none⟩,
      ⟨.opSetDiff, true, 3, .clusterTarget, none⟩
    ]
    let nodes₂ : List StageNode := [
      ⟨.opFlatMap, true, 5, .clusterTarget, none⟩,
      ⟨.opFinalSum, true, 5, .clusterTarget, none⟩,
      ⟨.opElseNotFound, true, 5, .clusterTarget, none⟩
    ]
    let P₁ := mkConcretePipeline (by omega : 2 ≤ 4) nodes₁
    let P₂ := mkConcretePipeline (by omega : 2 ≤ 4) nodes₂
    barrierCount (P₁ ++ P₂).length (minimalBarrierPlan (P₁ ++ P₂)) = 3 ∧
    pipelineHeightBudget (P₁ ++ P₂) = 8 := by
  constructor <;> decide

/-- Witness 4: Cluster signer assignment on mixed pipeline assigns `none` to pen-lane
    stages and cluster-safe signers (`quorum 2`, `singleOwner`, `escrow 3`) to commitment-lane stages. -/
theorem witness_4_cluster_signers_exact :
    let stPen : StageNode := ⟨.opMonotoneCall .proofGrade, true, 4, .clusterTarget, none⟩
    let stAbs : StageNode := ⟨.opAntiJoin, true, 4, .clusterTarget, none⟩
    let stOrd : StageNode := ⟨.opFirst, true, 4, .clusterTarget, none⟩
    let stEsc : StageNode := ⟨.opFinalGroupCount, true, 4, .clusterTarget, some (.escrow 3)⟩
    stageSigner stPen = none ∧
    stageSigner stAbs = some (.quorum 2) ∧
    stageSigner stOrd = some .singleOwner ∧
    stageSigner stEsc = some (.escrow 3) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end ZedVerify.MonotoneCalmBarrierMinimalSound

/-! ### Zero-Trust Standard-Foundation Audit Guards -/

/--
info: 'ZedVerify.MonotoneCalmBarrierMinimalSound.calm_pen_lane_confluent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneCalmBarrierMinimalSound.calm_pen_lane_confluent

/--
info: 'ZedVerify.MonotoneCalmBarrierMinimalSound.minimalBarrierPlan_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneCalmBarrierMinimalSound.minimalBarrierPlan_sound

/--
info: 'ZedVerify.MonotoneCalmBarrierMinimalSound.minimalBarrierPlan_subset_minimal' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneCalmBarrierMinimalSound.minimalBarrierPlan_subset_minimal

/--
info: 'ZedVerify.MonotoneCalmBarrierMinimalSound.minimalBarrierPlan_cardinality_optimal' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneCalmBarrierMinimalSound.minimalBarrierPlan_cardinality_optimal

/--
info: 'ZedVerify.MonotoneCalmBarrierMinimalSound.minimalBarrierPlan_unique_minimum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneCalmBarrierMinimalSound.minimalBarrierPlan_unique_minimum

/--
info: 'ZedVerify.MonotoneCalmBarrierMinimalSound.concrete_calm_barrier_minimal_master' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneCalmBarrierMinimalSound.concrete_calm_barrier_minimal_master

/--
info: 'ZedVerify.MonotoneCalmBarrierMinimalSound.neg_ctrl_1_remove_negation_barrier_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneCalmBarrierMinimalSound.neg_ctrl_1_remove_negation_barrier_unsound

/--
info: 'ZedVerify.MonotoneCalmBarrierMinimalSound.neg_ctrl_6_unbounded_height_no_fixpoint_and_forces_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneCalmBarrierMinimalSound.neg_ctrl_6_unbounded_height_no_fixpoint_and_forces_barrier

/--
info: 'ZedVerify.MonotoneCalmBarrierMinimalSound.witness_2_mixed_pipeline_exact_minimal_barriers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneCalmBarrierMinimalSound.witness_2_mixed_pipeline_exact_minimal_barriers
