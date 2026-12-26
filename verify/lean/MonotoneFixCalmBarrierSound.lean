/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Risav Karna #2 / CALM Monotone `fix` vs Non-Monotone `gen` Classifier &
  LVar `#notYetFinal` Threshold Reads
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MonotoneFixCalmBarrierSound.lean

  Complete zero-trust, zero-import formal proofs covering four pillars plus
  explicit fail-closed negative-control counterexample theorems:

    Part 1 — Bounded Join-Semilattice States, Finite-Height Witnesses & Concrete Carriers
      - Positive:
          * `JoinSemilattice.join_comm`, `join_assoc`, `join_idem`, `join_mono`
          * `kleene_lfp_is_fixpoint`
          * `kleene_lfp_is_least`
          * `kleene_lfp_unique`
          * Concrete verified `JoinSemilattice` + `FiniteHeight` instances:
              - `BoolOr` (height 1)
              - `BoundedMaxNat K` (height K)
              - `Prod α β` (height `maxHeight α + maxHeight β`)
              - `FinBitSet N` (height N)

    Part 2 — Chaotic / Asynchronous Monotone Updates & Barrier-Free Convergence
      - Positive:
          * `syncStep_monotone`, `syncStep_inflationary`
          * `asyncStep_monotone_state`, `asyncStep_preserves_le_lfp`
          * `asyncTrace_le_lfp`
          * `async_quiescent_eq_lfp`
          * `chaotic_confluence_barrier_free`
          * `chaotic_strict_trace_bounded`
          * `message_bag_order_invariant`

    Part 3 — Risav Karna #2 / CALM `fix` vs `gen` Classifier & Commitment Barriers
      - Positive:
          * `classify_fix_implies_monotone`
          * `classify_fix_zero_barriers`
          * `classify_gen_places_barrier_before_nonmonotone`
          * `notContains_not_monotone`
          * `exactCount_not_monotone`
          * `commitment_barrier_restores_determinism`
          * `commitment_barrier_notContains_deterministic`
          * `commitment_barrier_exactCount_deterministic`

    Part 4 — LVar `#notYetFinal` Threshold Reads & Schedule Determinism
      - Positive:
          * `thresholdRead_no_retraction`
          * `thresholdRead_schedule_deterministic`
          * `thresholdRead_quasi_deterministic`
          * `thresholdSetRead_no_retraction`
          * `thresholdSetRead_quasi_deterministic`
          * `thresholdSetRead_schedule_deterministic`

    Part 5 — Fail-Closed Negative Controls
      - Negative Controls:
          * `neg_nonmonotone_update_chaotic_diverges`
          * `neg_unbarriered_notContains_races`
          * `neg_unbarriered_exactCount_races`
          * `neg_compatible_thresholds_nondeterministic`
          * `neg_state_returning_threshold_read_nondeterministic`
          * `neg_truncating_join_breaks_upper_bound_and_comm`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MonotoneFixCalmBarrierSound.lean
-/

namespace ZedVerify.MonotoneFixCalmBarrierSound

/-! ============================================================================
    Part 1: Bounded Join-Semilattice States, Finite-Height Witnesses & Carriers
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
      (join_le (le_trans (le_join_right x y) (le_join_left (join x y) z))
               (le_join_right (join x y) z)))

theorem join_idem (x : α) : join x x = x :=
  le_antisymm (join_le (le_refl x) (le_refl x)) (le_join_left x x)

theorem join_bot_left (x : α) : join bot x = x :=
  le_antisymm (join_le (bot_le x) (le_refl x)) (le_join_right bot x)

theorem join_bot_right (x : α) : join x bot = x :=
  le_antisymm (join_le (le_refl x) (bot_le x)) (le_join_left x bot)

theorem join_mono {x₁ x₂ y₁ y₂ : α} (hx : le x₁ x₂) (hy : le y₁ y₂) :
    le (join x₁ y₁) (join x₂ y₂) :=
  join_le (le_trans hx (le_join_left x₂ y₂)) (le_trans hy (le_join_right x₂ y₂))

theorem le_iff_join_eq {x y : α} : le x y ↔ join x y = y := by
  constructor
  · intro h
    exact le_antisymm (join_le h (le_refl y)) (le_join_right x y)
  · intro h
    rw [← h]
    exact le_join_left x y

theorem join_absorbs_le {x y : α} (h : le x y) : join x y = y :=
  le_iff_join_eq.mp h

end JoinSemilattice

/-- Finite-height / ascending-chain-condition (ACC) rank witness on a
    bounded join-semilattice `(α, ⊥, ⊔, ≤)`. -/
class FiniteHeight (α : Type) [JoinSemilattice α] where
  maxHeight : Nat
  rank : α → Nat
  rank_le_max : ∀ x : α, rank x ≤ maxHeight
  strict_lt_rank : ∀ {x y : α}, JoinSemilattice.le x y → x ≠ y → rank x < rank y

/-- Monotonicity of a function `f : α → β` between join-semilattices. -/
def IsMonotone {α β : Type} [JoinSemilattice α] [JoinSemilattice β] (f : α → β) : Prop :=
  ∀ {x y : α}, JoinSemilattice.le x y → JoinSemilattice.le (f x) (f y)

/-- Inflationary property of an endofunction `f : α → α`. -/
def IsInflationary {α : Type} [JoinSemilattice α] (f : α → α) : Prop :=
  ∀ x : α, JoinSemilattice.le x (f x)

/-- Synchronous Kleene iteration from `⊥`. -/
def kleeneIter {α : Type} [JoinSemilattice α] (f : α → α) : Nat → α
  | 0 => JoinSemilattice.bot
  | n + 1 => f (kleeneIter f n)

/-- Canonical least fixpoint candidate reached at `maxHeight` Kleene steps. -/
def lfp {α : Type} [JoinSemilattice α] [FiniteHeight α] (f : α → α) : α :=
  kleeneIter f (FiniteHeight.maxHeight (α := α))

private theorem kleeneIter_step_le {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : IsMonotone f) :
    ∀ n : Nat, JoinSemilattice.le (kleeneIter f n) (kleeneIter f (n + 1))
  | 0 => JoinSemilattice.bot_le (f JoinSemilattice.bot)
  | n + 1 => hf (kleeneIter_step_le hf n)

private theorem kleeneIter_mono_nat {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : IsMonotone f) :
    ∀ {m n : Nat}, m ≤ n → JoinSemilattice.le (kleeneIter f m) (kleeneIter f n) := by
  intro m n hmn
  induction hmn with
  | refl => exact JoinSemilattice.le_refl _
  | step _ ih => exact JoinSemilattice.le_trans ih (kleeneIter_step_le hf _)

private theorem kleeneIter_le_prefixpoint {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : IsMonotone f) {p : α} (hp : JoinSemilattice.le (f p) p) :
    ∀ n : Nat, JoinSemilattice.le (kleeneIter f n) p
  | 0 => JoinSemilattice.bot_le p
  | n + 1 => JoinSemilattice.le_trans (hf (kleeneIter_le_prefixpoint hf hp n)) hp

private theorem kleeneIter_stable_from {α : Type} [JoinSemilattice α] {f : α → α}
    {k : Nat} (hfix : kleeneIter f (k + 1) = kleeneIter f k) :
    ∀ d : Nat, kleeneIter f (k + d) = kleeneIter f k
  | 0 => rfl
  | d + 1 => by
      have ih := kleeneIter_stable_from hfix d
      show f (kleeneIter f (k + d)) = kleeneIter f k
      rw [ih]
      exact hfix

private theorem strict_chain_rank_ge {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : IsMonotone f) :
    ∀ k : Nat,
      (∀ i < k, kleeneIter f i ≠ kleeneIter f (i + 1)) →
      k ≤ FiniteHeight.rank (kleeneIter f k)
  | 0, _ => Nat.zero_le _
  | k + 1, hstrict => by
      have hprev : k ≤ FiniteHeight.rank (kleeneIter f k) :=
        strict_chain_rank_ge hf k (fun i hi => hstrict i (Nat.lt_succ_of_lt hi))
      have hne : kleeneIter f k ≠ kleeneIter f (k + 1) :=
        hstrict k (Nat.lt_succ_self k)
      have hlt : FiniteHeight.rank (kleeneIter f k) < FiniteHeight.rank (kleeneIter f (k + 1)) :=
        FiniteHeight.strict_lt_rank (kleeneIter_step_le hf k) hne
      omega

private theorem exists_fixpoint_step {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : IsMonotone f) :
    ∀ k : Nat,
      (∃ i < k, kleeneIter f i = kleeneIter f (i + 1)) ∨
      (∀ i < k, kleeneIter f i ≠ kleeneIter f (i + 1))
  | 0 => Or.inr (fun _ h => absurd h (Nat.not_lt_zero _))
  | k + 1 => by
      rcases exists_fixpoint_step hf k with ⟨i, hi, heq⟩ | hall
      · exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, heq⟩
      · by_cases hk : kleeneIter f k = kleeneIter f (k + 1)
        · exact Or.inl ⟨k, Nat.lt_succ_self k, hk⟩
        · refine Or.inr (fun i hi => ?_)
          by_cases hik : i < k
          · exact hall i hik
          · have : i = k := by omega
            subst this
            exact hk

/-- **Theorem 1 (`kleene_lfp_is_fixpoint`)**:
    On any finite-height bounded join-semilattice, Kleene iteration of a monotone
    endofunction `f` converges to a fixpoint `lfp f` in at most `maxHeight` steps. -/
theorem kleene_lfp_is_fixpoint {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : IsMonotone f) :
    f (lfp f) = lfp f := by
  let H := FiniteHeight.maxHeight (α := α)
  rcases exists_fixpoint_step hf (H + 1) with ⟨i, hi, heq⟩ | hall
  · have hfix : kleeneIter f (i + 1) = kleeneIter f i := heq.symm
    have hle : i ≤ H := by omega
    have hH : kleeneIter f H = kleeneIter f i := by
      have h1 := kleeneIter_stable_from hfix (H - i)
      have h2 : i + (H - i) = H := by omega
      rw [h2] at h1
      exact h1
    have hH1 : kleeneIter f (H + 1) = kleeneIter f i := by
      have h1 := kleeneIter_stable_from hfix (H + 1 - i)
      have h2 : i + (H + 1 - i) = H + 1 := by omega
      rw [h2] at h1
      exact h1
    show kleeneIter f (H + 1) = kleeneIter f H
    rw [hH1, hH]
  · have hge : H + 1 ≤ FiniteHeight.rank (kleeneIter f (H + 1)) :=
      strict_chain_rank_ge hf (H + 1) hall
    have hmax : FiniteHeight.rank (kleeneIter f (H + 1)) ≤ H :=
      FiniteHeight.rank_le_max _
    omega

/-- **Theorem 2 (`kleene_lfp_is_least`)**:
    `lfp f` is below every pre-fixpoint `p` (`f p ≤ p`). -/
theorem kleene_lfp_is_least {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : IsMonotone f) {p : α} (hp : JoinSemilattice.le (f p) p) :
    JoinSemilattice.le (lfp f) p :=
  kleeneIter_le_prefixpoint hf hp (FiniteHeight.maxHeight (α := α))

/-- **Theorem 3 (`kleene_lfp_unique`)**:
    The least fixpoint of a monotone endofunction on a finite-height
    join-semilattice is unique. -/
theorem kleene_lfp_unique {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : IsMonotone f) {x : α}
    (hfix : f x = x) (hleast : ∀ y, f y = y → JoinSemilattice.le x y) :
    x = lfp f :=
  JoinSemilattice.le_antisymm
    (hleast (lfp f) (kleene_lfp_is_fixpoint hf))
    (kleene_lfp_is_least hf (by rw [hfix]; exact JoinSemilattice.le_refl x))

/-! ### Concrete Verified Zed Lattice Carriers -/

/-- Two-element boolean join-semilattice (`BoolOrLattice` in `calm_lattices.zed`). -/
structure BoolOr where
  val : Bool
  deriving DecidableEq, Repr

instance : JoinSemilattice BoolOr where
  bot := ⟨false⟩
  join a b := ⟨a.val || b.val⟩
  le a b := a.val = true → b.val = true
  le_refl _ h := h
  le_trans h₁ h₂ ha := h₂ (h₁ ha)
  le_antisymm := by
    intro a b h₁ h₂
    cases a with | mk va =>
    cases b with | mk vb =>
    cases va <;> cases vb <;> simp_all
  bot_le _ h := Bool.noConfusion h
  le_join_left a b ha := by simp [ha]
  le_join_right a b hb := by simp [hb]
  join_le := by
    intro x y z hx hy hxy
    cases hxv : x.val with
    | true => exact hx hxv
    | false =>
      simp [hxv] at hxy
      exact hy hxy

instance : FiniteHeight BoolOr where
  maxHeight := 1
  rank a := if a.val then 1 else 0
  rank_le_max a := by cases a.val <;> decide
  strict_lt_rank := by
    intro x y hle hne
    cases x with | mk vx =>
    cases y with | mk vy =>
    cases vx <;> cases vy
    · exact absurd rfl hne
    · decide
    · have : false = true := hle rfl
      exact Bool.noConfusion this
    · exact absurd rfl hne

/-- Bounded max-natural join-semilattice `[0, K]` (`MaxIntLattice` in `calm_lattices.zed`). -/
structure BoundedMaxNat (K : Nat) where
  val : Nat
  bound : val ≤ K
  deriving DecidableEq

instance (K : Nat) : JoinSemilattice (BoundedMaxNat K) where
  bot := ⟨0, Nat.zero_le K⟩
  join a b := ⟨Nat.max a.val b.val, Nat.max_le.mpr ⟨a.bound, b.bound⟩⟩
  le a b := a.val ≤ b.val
  le_refl _ := Nat.le_refl _
  le_trans h₁ h₂ := Nat.le_trans h₁ h₂
  le_antisymm := by
    intro a b h₁ h₂
    cases a; cases b
    have : _ = _ := Nat.le_antisymm h₁ h₂
    subst this
    rfl
  bot_le a := Nat.zero_le a.val
  le_join_left a b := Nat.le_max_left a.val b.val
  le_join_right a b := Nat.le_max_right a.val b.val
  join_le h₁ h₂ := Nat.max_le.mpr ⟨h₁, h₂⟩

instance (K : Nat) : FiniteHeight (BoundedMaxNat K) where
  maxHeight := K
  rank a := a.val
  rank_le_max a := a.bound
  strict_lt_rank := by
    intro x y hle hne
    have hle' : x.val ≤ y.val := hle
    have hvalNe : x.val ≠ y.val := by
      intro heq
      apply hne
      cases x; cases y
      simp only at heq
      subst heq
      rfl
    omega

/-- Product of two bounded join-semilattices. -/
instance {α β : Type} [JoinSemilattice α] [JoinSemilattice β] : JoinSemilattice (α × β) where
  bot := (JoinSemilattice.bot, JoinSemilattice.bot)
  join a b := (JoinSemilattice.join a.1 b.1, JoinSemilattice.join a.2 b.2)
  le a b := JoinSemilattice.le a.1 b.1 ∧ JoinSemilattice.le a.2 b.2
  le_refl a := ⟨JoinSemilattice.le_refl a.1, JoinSemilattice.le_refl a.2⟩
  le_trans h₁ h₂ := ⟨JoinSemilattice.le_trans h₁.1 h₂.1, JoinSemilattice.le_trans h₁.2 h₂.2⟩
  le_antisymm := by
    intro a b h₁ h₂
    exact Prod.ext (JoinSemilattice.le_antisymm h₁.1 h₂.1) (JoinSemilattice.le_antisymm h₁.2 h₂.2)
  bot_le a := ⟨JoinSemilattice.bot_le a.1, JoinSemilattice.bot_le a.2⟩
  le_join_left a b := ⟨JoinSemilattice.le_join_left a.1 b.1, JoinSemilattice.le_join_left a.2 b.2⟩
  le_join_right a b := ⟨JoinSemilattice.le_join_right a.1 b.1, JoinSemilattice.le_join_right a.2 b.2⟩
  join_le h₁ h₂ := ⟨JoinSemilattice.join_le h₁.1 h₂.1, JoinSemilattice.join_le h₁.2 h₂.2⟩

private theorem rank_le_of_le {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {x y : α} (hle : JoinSemilattice.le x y) :
    FiniteHeight.rank x ≤ FiniteHeight.rank y := by
  by_cases h : x = y
  · rw [h]; exact Nat.le_refl _
  · exact Nat.le_of_lt (FiniteHeight.strict_lt_rank hle h)

instance {α β : Type} [JoinSemilattice α] [JoinSemilattice β]
    [FiniteHeight α] [FiniteHeight β] : FiniteHeight (α × β) where
  maxHeight := FiniteHeight.maxHeight (α := α) + FiniteHeight.maxHeight (α := β)
  rank p := FiniteHeight.rank p.1 + FiniteHeight.rank p.2
  rank_le_max p := Nat.add_le_add (FiniteHeight.rank_le_max p.1) (FiniteHeight.rank_le_max p.2)
  strict_lt_rank := by
    intro x y hle hne
    have h1 : FiniteHeight.rank x.1 ≤ FiniteHeight.rank y.1 := rank_le_of_le hle.1
    have h2 : FiniteHeight.rank x.2 ≤ FiniteHeight.rank y.2 := rank_le_of_le hle.2
    by_cases heq1 : x.1 = y.1
    · have heq2 : x.2 ≠ y.2 := by
        intro h
        apply hne
        exact Prod.ext heq1 h
      have hlt2 := FiniteHeight.strict_lt_rank hle.2 heq2
      omega
    · have hlt1 := FiniteHeight.strict_lt_rank hle.1 heq1
      omega

/-- Bounded finite bitset over domain `{0, ..., N - 1}` (`SetUnionLattice` in `calm_lattices.zed`). -/
structure FinBitSet (N : Nat) where
  mem : Nat → Bool
  bounded : ∀ k, N ≤ k → mem k = false

namespace FinBitSet

/-- Extensionality for `FinBitSet N`. -/
theorem ext {N : Nat} {a b : FinBitSet N} (h : ∀ k, k < N → a.mem k = b.mem k) : a = b := by
  cases a with | mk ma ba =>
  cases b with | mk mb bb =>
  have hfun : ma = mb := by
    funext k
    by_cases hk : k < N
    · exact h k hk
    · have hge : N ≤ k := by omega
      rw [ba k hge, bb k hge]
  subst hfun
  rfl

/-- Empty finite bitset `∅`. -/
def empty (N : Nat) : FinBitSet N :=
  ⟨fun _ => false, fun _ _ => rfl⟩

/-- Singleton `{k}` (or `∅` if `k ≥ N`). -/
def singleton (N k : Nat) : FinBitSet N :=
  ⟨fun i => decide (i = k ∧ i < N), fun i hi => by
    have : ¬ (i = k ∧ i < N) := by omega
    simp [this]⟩

/-- Set union `a ∪ b`. -/
def union {N : Nat} (a b : FinBitSet N) : FinBitSet N :=
  ⟨fun i => a.mem i || b.mem i, fun i hi => by
    rw [a.bounded i hi, b.bounded i hi]
    rfl⟩

/-- Cardinality of elements `< m` in `s`. -/
def cardBelow {N : Nat} (s : FinBitSet N) : Nat → Nat
  | 0 => 0
  | m + 1 => cardBelow s m + (if s.mem m then 1 else 0)

/-- Total cardinality `|s|` over `{0, ..., N - 1}`. -/
def card {N : Nat} (s : FinBitSet N) : Nat :=
  cardBelow s N

private theorem cardBelow_le {N : Nat} (s : FinBitSet N) : ∀ m, cardBelow s m ≤ m
  | 0 => Nat.le_refl 0
  | m + 1 => by
      have ih := cardBelow_le s m
      simp only [cardBelow]
      cases s.mem m <;> simp <;> omega

private theorem cardBelow_mono {N : Nat} {a b : FinBitSet N}
    (hle : ∀ k, a.mem k = true → b.mem k = true) :
    ∀ m, cardBelow a m ≤ cardBelow b m
  | 0 => Nat.le_refl 0
  | m + 1 => by
      have ih := cardBelow_mono hle m
      simp only [cardBelow]
      cases ha : a.mem m with
      | false => cases b.mem m <;> simp <;> omega
      | true =>
        have hb : b.mem m = true := hle m ha
        rw [hb]
        simp
        omega

private theorem cardBelow_strict_lt {N : Nat} {a b : FinBitSet N}
    (hle : ∀ k, a.mem k = true → b.mem k = true)
    {k m : Nat} (hkm : k < m) (ha : a.mem k = false) (hb : b.mem k = true) :
    cardBelow a m < cardBelow b m := by
  induction m with
  | zero => exact absurd hkm (Nat.not_lt_zero _)
  | succ m ih =>
    simp only [cardBelow]
    by_cases hkm' : k < m
    · have hlt := ih hkm'
      cases ham : a.mem m with
      | false => cases b.mem m <;> simp <;> omega
      | true =>
        have hbm : b.mem m = true := hle m ham
        rw [hbm]
        simp
        omega
    · have hk_eq : k = m := by omega
      subst hk_eq
      have hle_m := cardBelow_mono hle k
      rw [ha, hb]
      simp
      omega

private theorem exists_diff_lt {N : Nat} {a b : FinBitSet N}
    (hle : ∀ k, a.mem k = true → b.mem k = true) (hne : a ≠ b) :
    ∀ m, (∀ k < m, a.mem k = b.mem k) ∨ (∃ k < m, a.mem k = false ∧ b.mem k = true)
  | 0 => Or.inl (fun _ h => absurd h (Nat.not_lt_zero _))
  | m + 1 => by
      rcases exists_diff_lt hle hne m with hall | ⟨k, hk, ha, hb⟩
      · cases ha : a.mem m with
        | false =>
          cases hb : b.mem m with
          | false =>
            refine Or.inl (fun k hk => ?_)
            by_cases hkm : k < m
            · exact hall k hkm
            · have : k = m := by omega
              subst this; rw [ha, hb]
          | true =>
            exact Or.inr ⟨m, Nat.lt_succ_self m, ha, hb⟩
        | true =>
          have hb : b.mem m = true := hle m ha
          refine Or.inl (fun k hk => ?_)
          by_cases hkm : k < m
          · exact hall k hkm
          · have : k = m := by omega
            subst this; rw [ha, hb]
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, ha, hb⟩

instance (N : Nat) : JoinSemilattice (FinBitSet N) where
  bot := empty N
  join := union
  le a b := ∀ k, a.mem k = true → b.mem k = true
  le_refl _ _ h := h
  le_trans h₁ h₂ k ha := h₂ k (h₁ k ha)
  le_antisymm := by
    intro a b h₁ h₂
    apply ext
    intro k _
    cases ha : a.mem k with
    | false =>
      cases hb : b.mem k with
      | false => rfl
      | true =>
        have := h₂ k hb
        rw [ha] at this
        exact Bool.noConfusion this
    | true =>
      exact (h₁ k ha).symm
  bot_le _ _ h := Bool.noConfusion h
  le_join_left a b k ha := by simp [union, ha]
  le_join_right a b k hb := by simp [union, hb]
  join_le := by
    intro x y z hx hy k hxy
    simp only [union, Bool.or_eq_true] at hxy
    rcases hxy with hx' | hy'
    · exact hx k hx'
    · exact hy k hy'

instance (N : Nat) : FiniteHeight (FinBitSet N) where
  maxHeight := N
  rank := card
  rank_le_max s := cardBelow_le s N
  strict_lt_rank := by
    intro a b hle hne
    rcases exists_diff_lt hle hne N with hall | ⟨k, hk, ha, hb⟩
    · exact absurd (ext hall) hne
    · exact cardBelow_strict_lt hle hk ha hb

end FinBitSet

/-! ============================================================================
    Part 2: Chaotic / Asynchronous Monotone Updates & Barrier-Free Convergence
    ============================================================================ -/

/-- Synchronous inflationary step combining a list of update operators `ops` via `⊔`. -/
def syncStep {α : Type} [JoinSemilattice α] (ops : List (α → α)) (x : α) : α :=
  ops.foldl (fun acc g => JoinSemilattice.join acc (g x)) x

private theorem foldl_join_monotone {α : Type} [JoinSemilattice α]
    (ops : List (α → α))
    (hmono : ∀ g ∈ ops, IsMonotone g) :
    ∀ {a₁ a₂ x₁ x₂ : α},
      JoinSemilattice.le a₁ a₂ →
      JoinSemilattice.le x₁ x₂ →
      JoinSemilattice.le
        (ops.foldl (fun acc g => JoinSemilattice.join acc (g x₁)) a₁)
        (ops.foldl (fun acc g => JoinSemilattice.join acc (g x₂)) a₂) := by
  induction ops with
  | nil =>
    intro a₁ a₂ _ _ ha _
    exact ha
  | cons g gs ih =>
    intro a₁ a₂ x₁ x₂ ha hx
    have hg : IsMonotone g := hmono g (List.Mem.head gs)
    have hgs : ∀ g' ∈ gs, IsMonotone g' := fun g' hm => hmono g' (List.Mem.tail g hm)
    exact ih hgs (JoinSemilattice.join_mono ha (hg hx)) hx

/-- **Theorem 4 (`syncStep_monotone`)**:
    Combining monotone operators via `⊔` produces a monotone `syncStep`. -/
theorem syncStep_monotone {α : Type} [JoinSemilattice α]
    {ops : List (α → α)} (hmono : ∀ g ∈ ops, IsMonotone g) :
    IsMonotone (syncStep ops) := by
  intro x y hxy
  exact foldl_join_monotone ops hmono hxy hxy

private theorem foldl_join_ge_init {α : Type} [JoinSemilattice α]
    (ops : List (α → α)) (x : α) :
    ∀ a : α, JoinSemilattice.le a (ops.foldl (fun acc g => JoinSemilattice.join acc (g x)) a) := by
  induction ops with
  | nil => intro a; exact JoinSemilattice.le_refl a
  | cons g gs ih =>
    intro a
    exact JoinSemilattice.le_trans
      (JoinSemilattice.le_join_left a (g x))
      (ih (JoinSemilattice.join a (g x)))

/-- **Theorem 5 (`syncStep_inflationary`)**:
    `syncStep ops` is inflationary (`x ≤ syncStep ops x`). -/
theorem syncStep_inflationary {α : Type} [JoinSemilattice α] (ops : List (α → α)) :
    IsInflationary (syncStep ops) :=
  fun x => foldl_join_ge_init ops x x

private theorem foldl_join_ge_mem {α : Type} [JoinSemilattice α]
    (ops : List (α → α)) (x : α) :
    ∀ {g : α → α}, g ∈ ops →
      ∀ a : α, JoinSemilattice.le (g x) (ops.foldl (fun acc h => JoinSemilattice.join acc (h x)) a) := by
  induction ops with
  | nil => intro g hg; cases hg
  | cons h hs ih =>
    intro g hg a
    cases hg with
    | head =>
      exact JoinSemilattice.le_trans
        (JoinSemilattice.le_join_right a (h x))
        (foldl_join_ge_init hs x (JoinSemilattice.join a (h x)))
    | tail _ hmem =>
      exact ih hmem (JoinSemilattice.join a (h x))

private theorem foldl_join_le_of_all {α : Type} [JoinSemilattice α]
    (ops : List (α → α)) (x p : α)
    (hall : ∀ g ∈ ops, JoinSemilattice.le (g x) p) :
    ∀ a : α, JoinSemilattice.le a p →
      JoinSemilattice.le (ops.foldl (fun acc g => JoinSemilattice.join acc (g x)) a) p := by
  induction ops with
  | nil => intro a ha; exact ha
  | cons g gs ih =>
    intro a ha
    have hg : JoinSemilattice.le (g x) p := hall g (List.Mem.head gs)
    have hgs : ∀ g' ∈ gs, JoinSemilattice.le (g' x) p :=
      fun g' hm => hall g' (List.Mem.tail g hm)
    exact ih hgs (JoinSemilattice.join a (g x)) (JoinSemilattice.join_le ha hg)

/-- One asynchronous / chaotic update step over monotone operators `ops` with
    stale reads, arbitrary worker scheduling, and out-of-order message merges:
    - `fireStale`: worker evaluates some `g ∈ ops` on any stale snapshot `s₀ ≤ s`
      and merges `g s₀` into `s` via `⊔`.
    - `mergeMsg`: node merges an in-flight monotone message `m ≤ lfp (syncStep ops)`
      (allowing arbitrary message reordering, delay, and duplication). -/
inductive AsyncStep {α : Type} [JoinSemilattice α] [FiniteHeight α]
    (ops : List (α → α)) : α → α → Prop where
  | fireStale (g : α → α) (hg : g ∈ ops) (s₀ s : α)
      (hstale : JoinSemilattice.le s₀ s) :
      AsyncStep ops s (JoinSemilattice.join s (g s₀))
  | mergeMsg (s m : α) (hm : JoinSemilattice.le m (lfp (syncStep ops))) :
      AsyncStep ops s (JoinSemilattice.join s m)

/-- Multi-step chaotic / asynchronous execution trace. -/
inductive AsyncTrace {α : Type} [JoinSemilattice α] [FiniteHeight α]
    (ops : List (α → α)) : α → α → Prop where
  | refl (s : α) : AsyncTrace ops s s
  | step {s₁ s₂ s₃ : α} (h : AsyncStep ops s₁ s₂) (rest : AsyncTrace ops s₂ s₃) :
      AsyncTrace ops s₁ s₃

/-- **Theorem 6 (`asyncStep_monotone_state`)**:
    Every asynchronous/chaotic step only moves upward in the semilattice (`s ≤ s'`). -/
theorem asyncStep_monotone_state {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {ops : List (α → α)} {s s' : α} (h : AsyncStep ops s s') :
    JoinSemilattice.le s s' := by
  cases h with
  | fireStale g _ s₀ s _ => exact JoinSemilattice.le_join_left s (g s₀)
  | mergeMsg s m _ => exact JoinSemilattice.le_join_left s m

/-- **Theorem 7 (`asyncStep_preserves_le_lfp`)**:
    No asynchronous step (including stale reads, arbitrary operator interleaving,
    or reordered/duplicated messages) can ever overshoot `lfp (syncStep ops)`. -/
theorem asyncStep_preserves_le_lfp {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {ops : List (α → α)} (hmono : ∀ g ∈ ops, IsMonotone g)
    {s s' : α} (hs : JoinSemilattice.le s (lfp (syncStep ops)))
    (hstep : AsyncStep ops s s') :
    JoinSemilattice.le s' (lfp (syncStep ops)) := by
  cases hstep with
  | fireStale g hg s₀ s hstale =>
    have hmonog : IsMonotone g := hmono g hg
    have hs0_lfp : JoinSemilattice.le s₀ (lfp (syncStep ops)) :=
      JoinSemilattice.le_trans hstale hs
    have hgs0 : JoinSemilattice.le (g s₀) (g (lfp (syncStep ops))) :=
      hmonog hs0_lfp
    have hg_sync : JoinSemilattice.le (g (lfp (syncStep ops)))
        (syncStep ops (lfp (syncStep ops))) :=
      foldl_join_ge_mem ops (lfp (syncStep ops)) hg (lfp (syncStep ops))
    have hfix : syncStep ops (lfp (syncStep ops)) = lfp (syncStep ops) :=
      kleene_lfp_is_fixpoint (syncStep_monotone hmono)
    rw [hfix] at hg_sync
    exact JoinSemilattice.join_le hs (JoinSemilattice.le_trans hgs0 hg_sync)
  | mergeMsg s m hm =>
    exact JoinSemilattice.join_le hs hm

/-- **Theorem 8 (`asyncTrace_le_lfp`)**:
    Any chaotic/asynchronous execution starting from `⊥` stays bounded above by
    `lfp (syncStep ops)`. -/
theorem asyncTrace_le_lfp {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {ops : List (α → α)} (hmono : ∀ g ∈ ops, IsMonotone g)
    {s : α} (htrace : AsyncTrace ops JoinSemilattice.bot s) :
    JoinSemilattice.le s (lfp (syncStep ops)) := by
  suffices ∀ {a b : α}, AsyncTrace ops a b →
      JoinSemilattice.le a (lfp (syncStep ops)) →
      JoinSemilattice.le b (lfp (syncStep ops)) from
    this htrace (JoinSemilattice.bot_le _)
  intro a b htr
  induction htr with
  | refl _ => intro ha; exact ha
  | step h _ ih => intro ha; exact ih (asyncStep_preserves_le_lfp hmono ha h)

/-- Quiescence predicate: every operator `g ∈ ops` has been absorbed into `s`. -/
def IsQuiescent {α : Type} [JoinSemilattice α] (ops : List (α → α)) (s : α) : Prop :=
  ∀ g ∈ ops, JoinSemilattice.le (g s) s

/-- **Theorem 9 (`async_quiescent_eq_lfp`)**:
    Any quiescent state reached by a chaotic/asynchronous trace from `⊥` is
    equal to the unique least fixpoint `lfp (syncStep ops)`. -/
theorem async_quiescent_eq_lfp {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {ops : List (α → α)} (hmono : ∀ g ∈ ops, IsMonotone g)
    {s : α} (htrace : AsyncTrace ops JoinSemilattice.bot s)
    (hq : IsQuiescent ops s) :
    s = lfp (syncStep ops) := by
  have hle_lfp : JoinSemilattice.le s (lfp (syncStep ops)) :=
    asyncTrace_le_lfp hmono htrace
  have hprefix : JoinSemilattice.le (syncStep ops s) s :=
    foldl_join_le_of_all ops s s hq s (JoinSemilattice.le_refl s)
  have hlfp_le : JoinSemilattice.le (lfp (syncStep ops)) s :=
    kleene_lfp_is_least (syncStep_monotone hmono) hprefix
  exact JoinSemilattice.le_antisymm hle_lfp hlfp_le

/-- **Theorem 10 (`chaotic_confluence_barrier_free`)**:
    **CALM Barrier-Free Confluence**: Any two chaotic/asynchronous schedules
    (with arbitrary operator interleaving, stale reads, message reordering, and
    duplication) that reach quiescence converge to the exact same unique least
    fixpoint `s₁ = s₂ = lfp (syncStep ops)` with zero synchronization barriers. -/
theorem chaotic_confluence_barrier_free {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {ops : List (α → α)} (hmono : ∀ g ∈ ops, IsMonotone g)
    {s₁ s₂ : α}
    (htr₁ : AsyncTrace ops JoinSemilattice.bot s₁) (hq₁ : IsQuiescent ops s₁)
    (htr₂ : AsyncTrace ops JoinSemilattice.bot s₂) (hq₂ : IsQuiescent ops s₂) :
    s₁ = s₂ ∧ s₁ = lfp (syncStep ops) := by
  have h1 := async_quiescent_eq_lfp hmono htr₁ hq₁
  have h2 := async_quiescent_eq_lfp hmono htr₂ hq₂
  exact ⟨h1.trans h2.symm, h1⟩

/-- Strictly advancing chaotic trace of length `k` (counts productive steps). -/
inductive StrictAsyncTrace {α : Type} [JoinSemilattice α] [FiniteHeight α]
    (ops : List (α → α)) : Nat → α → α → Prop where
  | zero (s : α) : StrictAsyncTrace ops 0 s s
  | succ {k : Nat} {s₁ s₂ s₃ : α}
      (h : AsyncStep ops s₁ s₂) (hne : s₁ ≠ s₂)
      (rest : StrictAsyncTrace ops k s₂ s₃) :
      StrictAsyncTrace ops (k + 1) s₁ s₃

/-- **Theorem 11 (`chaotic_strict_trace_bounded`)**:
    Guaranteed chaotic termination: any sequence of `k` strictly advancing
    asynchronous steps has length `k ≤ maxHeight`. -/
theorem chaotic_strict_trace_bounded {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {ops : List (α → α)} {k : Nat} {s₁ s₂ : α}
    (htr : StrictAsyncTrace ops k s₁ s₂) :
    k ≤ FiniteHeight.maxHeight (α := α) := by
  have hdiff : ∀ {n : Nat} {a b : α}, StrictAsyncTrace ops n a b →
      FiniteHeight.rank a + n ≤ FiniteHeight.rank b := by
    intro n a b h
    induction h with
    | zero _ => omega
    | succ hstep hne _ ih =>
      have hlt : FiniteHeight.rank _ < FiniteHeight.rank _ :=
        FiniteHeight.strict_lt_rank (asyncStep_monotone_state hstep) hne
      omega
  have h1 := hdiff htr
  have h2 := FiniteHeight.rank_le_max s₂
  omega

/-- Fold a list of asynchronous messages into a join-semilattice state. -/
def mergeAll {α : Type} [JoinSemilattice α] (init : α) (msgs : List α) : α :=
  msgs.foldl JoinSemilattice.join init

private theorem mergeAll_le_iff {α : Type} [JoinSemilattice α] (msgs : List α) :
    ∀ (init bound : α),
      JoinSemilattice.le (mergeAll init msgs) bound ↔
      (JoinSemilattice.le init bound ∧ ∀ m ∈ msgs, JoinSemilattice.le m bound) := by
  induction msgs with
  | nil =>
    intro init bound
    simp only [mergeAll, List.foldl]
    constructor
    · intro h; exact ⟨h, fun _ hm => by cases hm⟩
    · intro ⟨h, _⟩; exact h
  | cons x xs ih =>
    intro init bound
    change JoinSemilattice.le (mergeAll (JoinSemilattice.join init x) xs) bound ↔ _
    rw [ih (JoinSemilattice.join init x) bound]
    constructor
    · intro ⟨hj, hall⟩
      refine ⟨JoinSemilattice.le_trans (JoinSemilattice.le_join_left init x) hj, ?_⟩
      intro m hm
      cases hm with
      | head => exact JoinSemilattice.le_trans (JoinSemilattice.le_join_right init x) hj
      | tail _ hmem => exact hall m hmem
    · intro ⟨hinit, hall⟩
      refine ⟨JoinSemilattice.join_le hinit (hall x (List.Mem.head xs)), ?_⟩
      intro m hm
      exact hall m (List.Mem.tail x hm)

/-- Two message schedules contain the exact same set of messages (arbitrary
    reordering and arbitrary duplication). -/
def SameMessageSet {α : Type} (ms₁ ms₂ : List α) : Prop :=
  ∀ m, m ∈ ms₁ ↔ m ∈ ms₂

/-- **Theorem 12 (`message_bag_order_invariant`)**:
    Merging asynchronous messages into a join-semilattice state is invariant under
    arbitrary message reordering and duplication (ACI: associative, commutative,
    idempotent). -/
theorem message_bag_order_invariant {α : Type} [JoinSemilattice α]
    {init : α} {ms₁ ms₂ : List α} (hsame : SameMessageSet ms₁ ms₂) :
    mergeAll init ms₁ = mergeAll init ms₂ := by
  have hle₁ : JoinSemilattice.le (mergeAll init ms₁) (mergeAll init ms₂) := by
    rw [mergeAll_le_iff]
    have hself := (mergeAll_le_iff ms₂ init (mergeAll init ms₂)).mp (JoinSemilattice.le_refl _)
    exact ⟨hself.1, fun m hm => hself.2 m ((hsame m).mp hm)⟩
  have hle₂ : JoinSemilattice.le (mergeAll init ms₂) (mergeAll init ms₁) := by
    rw [mergeAll_le_iff]
    have hself := (mergeAll_le_iff ms₁ init (mergeAll init ms₁)).mp (JoinSemilattice.le_refl _)
    exact ⟨hself.1, fun m hm => hself.2 m ((hsame m).mpr hm)⟩
  exact JoinSemilattice.le_antisymm hle₁ hle₂

/-! ============================================================================
    Part 3: Risav Karna #2 / CALM `fix` vs `gen` Classifier & Commitment Barriers
    ============================================================================ -/

/-- Execution-lane classification produced by the Risav Karna #2 / CALM static
    classifier:
    - `fixMonotone`: pure monotone `fix` lane (barrier-free chaotic execution).
    - `genBarrier`: non-monotone `gen` lane (requires an explicit commitment barrier). -/
inductive ExecClass where
  | fixMonotone
  | genBarrier
  deriving DecidableEq, Repr

/-- Core query / loop-body operations over a finite set-union semilattice
    `FinBitSet N` (modeling Zed's CALM pen-lane vs commitment-lane ops). -/
inductive QueryOp (N : Nat) where
  | insertElem (k : Nat)
  | contains (k : Nat)
  | cardAtLeast (k : Nat)
  | notContains (k : Nat)
  | exactCount (k : Nat)
  deriving DecidableEq, Repr

/-- Static CALM tonicity classifier for a single `QueryOp`. -/
def classifyOp {N : Nat} : QueryOp N → ExecClass
  | .insertElem _ => .fixMonotone
  | .contains _ => .fixMonotone
  | .cardAtLeast _ => .fixMonotone
  | .notContains _ => .genBarrier
  | .exactCount _ => .genBarrier

/-- Static CALM classifier for a pipeline / loop body:
    `fixMonotone` iff every constituent operation is monotone, otherwise `genBarrier`. -/
def classifyPipeline {N : Nat} : List (QueryOp N) → ExecClass
  | [] => .fixMonotone
  | op :: rest =>
    match classifyOp op, classifyPipeline rest with
    | .fixMonotone, .fixMonotone => .fixMonotone
    | _, _ => .genBarrier

/-- Commitment barrier placement plan for a pipeline: records the 0-based indices
    of operations that require a preceding commitment barrier. -/
def planBarriers {N : Nat} (ops : List (QueryOp N)) : List Nat :=
  go 0 ops
where
  go (idx : Nat) : List (QueryOp N) → List Nat
    | [] => []
    | op :: rest =>
      match classifyOp op with
      | .fixMonotone => go (idx + 1) rest
      | .genBarrier => idx :: go (idx + 1) rest

/-- Denotational semantics of a `QueryOp N` evaluated as a `BoolOr` observation
    on state `s : FinBitSet N` (with `insertElem` observing whether `k` is in the
    post-insertion state). -/
def evalQueryBool {N : Nat} (op : QueryOp N) (s : FinBitSet N) : BoolOr :=
  match op with
  | .insertElem k => ⟨(FinBitSet.union s (FinBitSet.singleton N k)).mem k⟩
  | .contains k => ⟨s.mem k⟩
  | .cardAtLeast k => ⟨decide (k ≤ FinBitSet.card s)⟩
  | .notContains k => ⟨!(s.mem k)⟩
  | .exactCount k => ⟨decide (FinBitSet.card s = k)⟩

/-- Denotational state-update semantics for a `QueryOp N` on `FinBitSet N`. -/
def evalStateOp {N : Nat} (op : QueryOp N) (s : FinBitSet N) : FinBitSet N :=
  match op with
  | .insertElem k => FinBitSet.union s (FinBitSet.singleton N k)
  | .contains _ => s
  | .cardAtLeast _ => s
  | .notContains _ => s
  | .exactCount _ => s

/-- **Theorem 13 (`classify_fix_implies_monotone`)**:
    Every `QueryOp` classified as `.fixMonotone` by the Risav Karna #2 / CALM
    classifier has monotone boolean observation semantics (`FinBitSet N → BoolOr`)
    AND monotone state-update semantics (`FinBitSet N → FinBitSet N`). -/
theorem classify_fix_implies_monotone {N : Nat} {op : QueryOp N}
    (hfix : classifyOp op = .fixMonotone) :
    IsMonotone (evalQueryBool op) ∧ IsMonotone (evalStateOp op) := by
  cases op with
  | insertElem k =>
    constructor
    · intro x y hle hx
      simp only [evalQueryBool, FinBitSet.union, Bool.or_eq_true] at hx ⊢
      rcases hx with hxk | hsk
      · exact Or.inl (hle k hxk)
      · exact Or.inr hsk
    · intro x y hle i hi
      simp only [evalStateOp, FinBitSet.union, Bool.or_eq_true] at hi ⊢
      rcases hi with hxi | hsi
      · exact Or.inl (hle i hxi)
      · exact Or.inr hsi
  | contains k =>
    constructor
    · intro x y hle hx
      exact hle k hx
    · intro x y hle
      exact hle
  | cardAtLeast k =>
    constructor
    · intro x y hle hx
      simp only [evalQueryBool, decide_eq_true_eq] at hx ⊢
      have hcard : FinBitSet.card x ≤ FinBitSet.card y :=
        FinBitSet.cardBelow_mono hle N
      exact Nat.le_trans hx hcard
    · intro x y hle
      exact hle
  | notContains _ => simp [classifyOp] at hfix
  | exactCount _ => simp [classifyOp] at hfix

private theorem planBarriers_go_nil_of_fix {N : Nat} :
    ∀ (idx : Nat) (ops : List (QueryOp N)),
      classifyPipeline ops = .fixMonotone →
      planBarriers.go idx ops = []
  | _, [], _ => rfl
  | idx, op :: rest, h => by
    simp only [classifyPipeline] at h
    cases hop : classifyOp op with
    | genBarrier =>
      rw [hop] at h
      cases h
    | fixMonotone =>
      rw [hop] at h
      cases hrest : classifyPipeline rest with
      | genBarrier =>
        rw [hrest] at h
        cases h
      | fixMonotone =>
        simp only [planBarriers.go, hop]
        exact planBarriers_go_nil_of_fix (idx + 1) rest hrest

/-- **Theorem 14 (`classify_fix_zero_barriers`)**:
    Any pipeline classified as `.fixMonotone` compiles with zero commitment barriers
    (`planBarriers ops = []`). -/
theorem classify_fix_zero_barriers {N : Nat} {ops : List (QueryOp N)}
    (hfix : classifyPipeline ops = .fixMonotone) :
    planBarriers ops = [] :=
  planBarriers_go_nil_of_fix 0 ops hfix

private theorem planBarriers_go_nonempty_of_gen {N : Nat} :
    ∀ (idx : Nat) (ops : List (QueryOp N)),
      classifyPipeline ops = .genBarrier →
      planBarriers.go idx ops ≠ []
  | _, [], h => by simp [classifyPipeline] at h
  | idx, op :: rest, h => by
    simp only [classifyPipeline] at h
    cases hop : classifyOp op with
    | genBarrier =>
      simp [planBarriers.go, hop]
    | fixMonotone =>
      rw [hop] at h
      cases hrest : classifyPipeline rest with
      | fixMonotone =>
        rw [hrest] at h
        cases h
      | genBarrier =>
        simp only [planBarriers.go, hop]
        exact planBarriers_go_nonempty_of_gen (idx + 1) rest hrest

/-- **Theorem 15 (`classify_gen_places_barrier_before_nonmonotone`)**:
    Any pipeline classified as `.genBarrier` has at least one commitment barrier
    placed by `planBarriers`. -/
theorem classify_gen_places_barrier_before_nonmonotone {N : Nat} {ops : List (QueryOp N)}
    (hgen : classifyPipeline ops = .genBarrier) :
    planBarriers ops ≠ [] :=
  planBarriers_go_nonempty_of_gen 0 ops hgen

/-- **Theorem 16 (`notContains_not_monotone`)**:
    The absence check `!contains k` (for any `k < N`) is NOT monotone on
    `FinBitSet N → BoolOr`. -/
theorem notContains_not_monotone {N k : Nat} (hk : k < N) :
    ¬ IsMonotone (evalQueryBool (N := N) (.notContains k)) := by
  intro hmono
  let sEmpty : FinBitSet N := FinBitSet.empty N
  let sSing : FinBitSet N := FinBitSet.singleton N k
  have hle : JoinSemilattice.le sEmpty sSing := JoinSemilattice.bot_le sSing
  have hres := hmono hle
  have htrue : (evalQueryBool (.notContains k) sEmpty).val = true := rfl
  have hfalse : (evalQueryBool (.notContains k) sSing).val = true := hres htrue
  simp [evalQueryBool, sSing, FinBitSet.singleton, hk] at hfalse

/-- **Theorem 17 (`exactCount_not_monotone`)**:
    The exact cardinality check `count == 0` (for any `N ≥ 1`) is NOT monotone on
    `FinBitSet N → BoolOr`. -/
theorem exactCount_not_monotone {N : Nat} (hN : 0 < N) :
    ¬ IsMonotone (evalQueryBool (N := N) (.exactCount 0)) := by
  intro hmono
  let sEmpty : FinBitSet N := FinBitSet.empty N
  let sSing : FinBitSet N := FinBitSet.singleton N 0
  have hle : JoinSemilattice.le sEmpty sSing := JoinSemilattice.bot_le sSing
  have hres := hmono hle
  have hcardEmpty : FinBitSet.card sEmpty = 0 := by
    have hgo : ∀ m, FinBitSet.cardBelow sEmpty m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        simp only [FinBitSet.cardBelow, ih]
        rfl
    exact hgo N
  have htrue : (evalQueryBool (.exactCount 0) sEmpty).val = true := by
    simp [evalQueryBool, hcardEmpty]
  have hfalse : (evalQueryBool (.exactCount 0) sSing).val = true := hres htrue
  have hlt : FinBitSet.card sEmpty < FinBitSet.card sSing :=
    FinBitSet.cardBelow_strict_lt hle hN rfl (by simp [sSing, FinBitSet.singleton, hN])
  simp only [evalQueryBool, decide_eq_true_eq] at hfalse
  omega

/-- Evaluating any (possibly non-monotone) query `q` after a commitment barrier
    that drains all messages in `msgs` into `⊥` via `mergeAll`. -/
def evalAfterCommitmentBarrier {α β : Type} [JoinSemilattice α]
    (q : α → β) (msgs : List α) : β :=
  q (mergeAll JoinSemilattice.bot msgs)

/-- **Theorem 18 (`commitment_barrier_restores_determinism`)**:
    Placing a commitment barrier before ANY query `q` (including non-monotone
    absence checks `!contains` and exact counts `count == k`) guarantees identical
    results across all schedules with the same message set (arbitrary reordering
    and duplication). -/
theorem commitment_barrier_restores_determinism {α β : Type} [JoinSemilattice α]
    (q : α → β) {ms₁ ms₂ : List α} (hsame : SameMessageSet ms₁ ms₂) :
    evalAfterCommitmentBarrier q ms₁ = evalAfterCommitmentBarrier q ms₂ := by
  simp only [evalAfterCommitmentBarrier]
  rw [message_bag_order_invariant hsame]

/-- **Theorem 19 (`commitment_barrier_notContains_deterministic`)**:
    Corollary: `!contains k` after a commitment barrier is deterministic across all
    message reorderings and duplicates. -/
theorem commitment_barrier_notContains_deterministic {N : Nat} (k : Nat)
    {ms₁ ms₂ : List (FinBitSet N)} (hsame : SameMessageSet ms₁ ms₂) :
    evalAfterCommitmentBarrier (evalQueryBool (.notContains k)) ms₁ =
    evalAfterCommitmentBarrier (evalQueryBool (.notContains k)) ms₂ :=
  commitment_barrier_restores_determinism _ hsame

/-- **Theorem 20 (`commitment_barrier_exactCount_deterministic`)**:
    Corollary: `count == k` after a commitment barrier is deterministic across all
    message reorderings and duplicates. -/
theorem commitment_barrier_exactCount_deterministic {N : Nat} (k : Nat)
    {ms₁ ms₂ : List (FinBitSet N)} (hsame : SameMessageSet ms₁ ms₂) :
    evalAfterCommitmentBarrier (evalQueryBool (.exactCount k)) ms₁ =
    evalAfterCommitmentBarrier (evalQueryBool (.exactCount k)) ms₂ :=
  commitment_barrier_restores_determinism _ hsame

/-! ============================================================================
    Part 4: LVar `#notYetFinal` Threshold Reads & Schedule Determinism
    ============================================================================ -/

/-- Outcome of a non-blocking LVar threshold read:
    - `notYetFinal`: Zed's unignorable `#notYetFinal` atom (state has not yet
      crossed the threshold).
    - `ready witness`: converged threshold witness. -/
inductive ThresholdResult (α : Type) where
  | notYetFinal
  | ready (witness : α)
  deriving DecidableEq, Repr

/-- Single-threshold non-blocking LVar read: returns `.ready t` once `t ≤ s`,
    otherwise `.notYetFinal` (`#notYetFinal`). -/
noncomputable def thresholdRead {α : Type} [JoinSemilattice α] (t s : α) : ThresholdResult α := by
  classical
  exact if JoinSemilattice.le t s then .ready t else .notYetFinal

/-- **Theorem 21 (`thresholdRead_no_retraction`)**:
    Once a threshold read returns `.ready t` at state `s`, any later state `s'`
    with `s ≤ s'` still returns `.ready t` — it can never retract to `#notYetFinal`. -/
theorem thresholdRead_no_retraction {α : Type} [JoinSemilattice α]
    {t s s' : α} (hle : JoinSemilattice.le s s')
    (hready : thresholdRead t s = .ready t) :
    thresholdRead t s' = .ready t := by
  classical
  simp only [thresholdRead] at hready ⊢
  split at hready
  · rename_i hts
    have hts' : JoinSemilattice.le t s' := JoinSemilattice.le_trans hts hle
    simp [hts']
  · cases hready

/-- **Theorem 22 (`thresholdRead_schedule_deterministic`)**:
    Across any two message schedules with the same message set (arbitrary
    reordering or duplication), `thresholdRead` returns the exact same outcome
    (either both `.ready t` or both `.notYetFinal`). -/
theorem thresholdRead_schedule_deterministic {α : Type} [JoinSemilattice α]
    (t : α) {ms₁ ms₂ : List α} (hsame : SameMessageSet ms₁ ms₂) :
    thresholdRead t (mergeAll JoinSemilattice.bot ms₁) =
    thresholdRead t (mergeAll JoinSemilattice.bot ms₂) := by
  rw [message_bag_order_invariant hsame]

/-- **Theorem 23 (`thresholdRead_quasi_deterministic`)**:
    Quasi-determinism of single-threshold reads across arbitrary partial schedules:
    if two schedules (even at completely different execution points!) both succeed
    (neither returns `#notYetFinal`), they MUST return the exact same value. -/
theorem thresholdRead_quasi_deterministic {α : Type} [JoinSemilattice α]
    {t s₁ s₂ v₁ v₂ : α}
    (h₁ : thresholdRead t s₁ = .ready v₁)
    (h₂ : thresholdRead t s₂ = .ready v₂) :
    v₁ = v₂ := by
  classical
  simp only [thresholdRead] at h₁ h₂
  split at h₁ <;> try cases h₁
  split at h₂ <;> try cases h₂
  rfl

/-- Pairwise incompatibility of a threshold set `ts` relative to a reachable upper
    bound `cap` (Kuper–Newton LVar threshold-set condition): no state `s ≤ cap`
    can simultaneously exceed two distinct thresholds in `ts`. -/
def PairwiseIncompatible {α : Type} [JoinSemilattice α] (cap : α) (ts : List α) : Prop :=
  ∀ t₁ ∈ ts, ∀ t₂ ∈ ts,
    JoinSemilattice.le t₁ cap → JoinSemilattice.le t₂ cap → t₁ = t₂

/-- Multi-threshold LVar read over a threshold list `ts`: returns `.ready t` for
    the threshold `t ∈ ts` with `t ≤ s`, or `.notYetFinal` if none is reached yet. -/
noncomputable def thresholdSetRead {α : Type} [JoinSemilattice α] :
    List α → α → ThresholdResult α
  | [], _ => .notYetFinal
  | t :: rest, s => by
    classical
    exact if JoinSemilattice.le t s then .ready t else thresholdSetRead rest s

private theorem thresholdSetRead_ready_spec {α : Type} [JoinSemilattice α] :
    ∀ (ts : List α) (s v : α),
      thresholdSetRead ts s = .ready v → v ∈ ts ∧ JoinSemilattice.le v s
  | [], _, _, h => by cases h
  | t :: rest, s, v, h => by
    classical
    simp only [thresholdSetRead] at h
    split at h
    · rename_i hts
      cases h
      exact ⟨List.Mem.head rest, hts⟩
    · have ⟨hmem, hle⟩ := thresholdSetRead_ready_spec rest s v h
      exact ⟨List.Mem.tail t hmem, hle⟩

private theorem thresholdSetRead_notYetFinal_spec {α : Type} [JoinSemilattice α] :
    ∀ (ts : List α) (s : α),
      thresholdSetRead ts s = .notYetFinal → ∀ t ∈ ts, ¬ JoinSemilattice.le t s
  | [], _, _, _, hm => by cases hm
  | t :: rest, s, h, x, hx => by
    classical
    simp only [thresholdSetRead] at h
    split at h
    · cases h
    · rename_i hnt
      cases hx with
      | head => exact hnt
      | tail _ hmem => exact thresholdSetRead_notYetFinal_spec rest s h x hmem

/-- **Theorem 24 (`thresholdSetRead_quasi_deterministic`)**:
    Quasi-determinism of multi-threshold LVar reads: for any pairwise-incompatible
    threshold set `ts` bounded by `cap` (such as `lfp (syncStep ops)`), if ANY two
    reachable schedule states `s₁ ≤ cap` and `s₂ ≤ cap` both return non-`#notYetFinal`
    results `.ready v₁` and `.ready v₂`, then `v₁ = v₂`! -/
theorem thresholdSetRead_quasi_deterministic {α : Type} [JoinSemilattice α]
    {cap : α} {ts : List α} (hincomp : PairwiseIncompatible cap ts)
    {s₁ s₂ v₁ v₂ : α}
    (hs₁ : JoinSemilattice.le s₁ cap) (hs₂ : JoinSemilattice.le s₂ cap)
    (h₁ : thresholdSetRead ts s₁ = .ready v₁)
    (h₂ : thresholdSetRead ts s₂ = .ready v₂) :
    v₁ = v₂ := by
  have ⟨hm₁, hv₁⟩ := thresholdSetRead_ready_spec ts s₁ v₁ h₁
  have ⟨hm₂, hv₂⟩ := thresholdSetRead_ready_spec ts s₂ v₂ h₂
  exact hincomp v₁ hm₁ v₂ hm₂
    (JoinSemilattice.le_trans hv₁ hs₁)
    (JoinSemilattice.le_trans hv₂ hs₂)

/-- **Theorem 25 (`thresholdSetRead_no_retraction`)**:
    Once a pairwise-incompatible multi-threshold LVar read returns `.ready v` at
    `s ≤ s' ≤ cap`, it continues to return the exact same `.ready v` at `s'`
    (never retracts to `#notYetFinal` and never flips to a different threshold). -/
theorem thresholdSetRead_no_retraction {α : Type} [JoinSemilattice α]
    {cap : α} {ts : List α} (hincomp : PairwiseIncompatible cap ts)
    {s s' v : α} (hle : JoinSemilattice.le s s') (hs' : JoinSemilattice.le s' cap)
    (hready : thresholdSetRead ts s = .ready v) :
    thresholdSetRead ts s' = .ready v := by
  have ⟨hmv, hvs⟩ := thresholdSetRead_ready_spec ts s v hready
  cases hres : thresholdSetRead ts s' with
  | notYetFinal =>
    have hnot := thresholdSetRead_notYetFinal_spec ts s' hres v hmv
    exact absurd (JoinSemilattice.le_trans hvs hle) hnot
  | ready v' =>
    have heq : v = v' :=
      thresholdSetRead_quasi_deterministic hincomp (JoinSemilattice.le_trans hle hs') hs' hready hres
    rw [heq]

/-- **Theorem 26 (`thresholdSetRead_schedule_deterministic`)**:
    For any threshold set `ts` and any two message schedules `ms₁, ms₂` with the
    same message set (arbitrary reordering/duplication), `thresholdSetRead` returns
    the exact same result (either identical `.ready v` or both `.notYetFinal`). -/
theorem thresholdSetRead_schedule_deterministic {α : Type} [JoinSemilattice α]
    (ts : List α) {ms₁ ms₂ : List α} (hsame : SameMessageSet ms₁ ms₂) :
    thresholdSetRead ts (mergeAll JoinSemilattice.bot ms₁) =
    thresholdSetRead ts (mergeAll JoinSemilattice.bot ms₂) := by
  rw [message_bag_order_invariant hsame]

/-! ============================================================================
    Part 5: Fail-Closed Negative Controls
    ============================================================================ -/

/-- **Negative Control 1 (`neg_nonmonotone_update_chaotic_diverges`)**:
    Without monotonicity, chaotic operator scheduling diverges: two operators
    `g₁` (sets bit 0 iff bit 1 is absent) and `g₂` (sets bit 1 iff bit 0 is absent)
    are non-monotone and converge to two different quiescent states depending on
    which operator fires first. -/
theorem neg_nonmonotone_update_chaotic_diverges :
    ∃ (g₁ g₂ : FinBitSet 2 → FinBitSet 2),
      let s₀ := FinBitSet.empty 2
      let s₁ := FinBitSet.union s₀ (g₁ s₀)
      let s₁' := FinBitSet.union s₁ (g₂ s₁)
      let s₂ := FinBitSet.union s₀ (g₂ s₀)
      let s₂' := FinBitSet.union s₂ (g₁ s₂)
      s₁' ≠ s₂' ∧
      FinBitSet.union s₁' (g₁ s₁') = s₁' ∧ FinBitSet.union s₁' (g₂ s₁') = s₁' ∧
      FinBitSet.union s₂' (g₁ s₂') = s₂' ∧ FinBitSet.union s₂' (g₂ s₂') = s₂' := by
  let g₁ : FinBitSet 2 → FinBitSet 2 := fun s =>
    if s.mem 1 then FinBitSet.empty 2 else FinBitSet.singleton 2 0
  let g₂ : FinBitSet 2 → FinBitSet 2 := fun s =>
    if s.mem 0 then FinBitSet.empty 2 else FinBitSet.singleton 2 1
  refine ⟨g₁, g₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h0 : (FinBitSet.union (FinBitSet.union (FinBitSet.empty 2) (g₁ (FinBitSet.empty 2)))
                (g₂ (FinBitSet.union (FinBitSet.empty 2) (g₁ (FinBitSet.empty 2))))).mem 0 =
              (FinBitSet.union (FinBitSet.union (FinBitSet.empty 2) (g₂ (FinBitSet.empty 2)))
                (g₁ (FinBitSet.union (FinBitSet.empty 2) (g₂ (FinBitSet.empty 2))))).mem 0 :=
      congrArg (fun x => x.mem 0) heq
    simp [g₁, g₂, FinBitSet.union, FinBitSet.empty, FinBitSet.singleton] at h0
  · apply FinBitSet.ext; intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;>
      simp [g₁, g₂, FinBitSet.union, FinBitSet.empty, FinBitSet.singleton]
  · apply FinBitSet.ext; intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;>
      simp [g₁, g₂, FinBitSet.union, FinBitSet.empty, FinBitSet.singleton]
  · apply FinBitSet.ext; intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;>
      simp [g₁, g₂, FinBitSet.union, FinBitSet.empty, FinBitSet.singleton]
  · apply FinBitSet.ext; intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;>
      simp [g₁, g₂, FinBitSet.union, FinBitSet.empty, FinBitSet.singleton]

/-- **Negative Control 2 (`neg_unbarriered_notContains_races`)**:
    Without a commitment barrier, an early `!contains 0` read on a message stream
    containing `{0}` and `{1}` returns `false` under schedule `[msg0, msg1]` after
    1 message, but `true` under reordered schedule `[msg1, msg0]` after 1 message. -/
theorem neg_unbarriered_notContains_races :
    let m0 : FinBitSet 2 := FinBitSet.singleton 2 0
    let m1 : FinBitSet 2 := FinBitSet.singleton 2 1
    let sched₁ := [m0, m1]
    let sched₂ := [m1, m0]
    SameMessageSet sched₁ sched₂ ∧
    evalQueryBool (.notContains 0) (mergeAll JoinSemilattice.bot (sched₁.take 1)) ≠
    evalQueryBool (.notContains 0) (mergeAll JoinSemilattice.bot (sched₂.take 1)) := by
  refine ⟨?_, ?_⟩
  · intro m
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.comm
  · intro heq
    have hval := congrArg BoolOr.val heq
    simp [evalQueryBool, mergeAll, FinBitSet.singleton, FinBitSet.empty,
          FinBitSet.union, JoinSemilattice.bot, JoinSemilattice.join] at hval

/-- **Negative Control 3 (`neg_unbarriered_exactCount_races`)**:
    Without a commitment barrier, an early `count == 1` check races against message
    delivery: after 1 message it returns `true`, while after 2 messages it retracts
    to `false`. -/
theorem neg_unbarriered_exactCount_races :
    let m0 : FinBitSet 2 := FinBitSet.singleton 2 0
    let m1 : FinBitSet 2 := FinBitSet.singleton 2 1
    let s₁ := mergeAll JoinSemilattice.bot [m0]
    let s₂ := mergeAll JoinSemilattice.bot [m0, m1]
    JoinSemilattice.le s₁ s₂ ∧
    evalQueryBool (.exactCount 1) s₁ = ⟨true⟩ ∧
    evalQueryBool (.exactCount 1) s₂ = ⟨false⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact JoinSemilattice.le_join_left _ _
  · simp [evalQueryBool, mergeAll, FinBitSet.card, FinBitSet.cardBelow,
          FinBitSet.singleton, FinBitSet.empty, FinBitSet.union,
          JoinSemilattice.bot, JoinSemilattice.join]
  · simp [evalQueryBool, mergeAll, FinBitSet.card, FinBitSet.cardBelow,
          FinBitSet.singleton, FinBitSet.empty, FinBitSet.union,
          JoinSemilattice.bot, JoinSemilattice.join]

/-- **Negative Control 4 (`neg_compatible_thresholds_nondeterministic`)**:
    Tightness of the `PairwiseIncompatible` side-condition: if two distinct
    thresholds `t₁ = {0}` and `t₂ = {1}` are BOTH below `cap = {0, 1}`, then two
    valid reachable prefixes `s₁ = {0}` and `s₂ = {1}` produce two DIFFERENT
    non-`#notYetFinal` results `.ready t₁ ≠ .ready t₂`. -/
theorem neg_compatible_thresholds_nondeterministic :
    let t₁ : FinBitSet 2 := FinBitSet.singleton 2 0
    let t₂ : FinBitSet 2 := FinBitSet.singleton 2 1
    let cap : FinBitSet 2 := FinBitSet.union t₁ t₂
    JoinSemilattice.le t₁ cap ∧
    JoinSemilattice.le t₂ cap ∧
    thresholdSetRead [t₁, t₂] t₁ = .ready t₁ ∧
    thresholdSetRead [t₁, t₂] t₂ = .ready t₂ ∧
    t₁ ≠ t₂ := by
  refine ⟨JoinSemilattice.le_join_left _ _, JoinSemilattice.le_join_right _ _, ?_, ?_, ?_⟩
  · classical
    simp only [thresholdSetRead]
    have h : JoinSemilattice.le (FinBitSet.singleton 2 0) (FinBitSet.singleton 2 0) :=
      JoinSemilattice.le_refl _
    simp [h]
  · classical
    simp only [thresholdSetRead]
    have hnot : ¬ JoinSemilattice.le (FinBitSet.singleton 2 0) (FinBitSet.singleton 2 1) := by
      intro hle
      have h0 : (FinBitSet.singleton 2 0).mem 0 = true := by decide
      have h1 := hle 0 h0
      simp [FinBitSet.singleton] at h1
    have h2 : JoinSemilattice.le (FinBitSet.singleton 2 1) (FinBitSet.singleton 2 1) :=
      JoinSemilattice.le_refl _
    simp [hnot, h2]
  · intro heq
    have h0 := congrArg (fun x => x.mem 0) heq
    simp [FinBitSet.singleton] at h0

/-- Buggy state-returning threshold read (CODEX_AUDIT L4): returns the raw
    fluctuating state `s` instead of the deterministic threshold witness `t`. -/
noncomputable def badStateThresholdRead {α : Type} [JoinSemilattice α]
    (t s : α) : ThresholdResult α := by
  classical
  exact if JoinSemilattice.le t s then .ready s else .notYetFinal

/-- **Negative Control 5 (`neg_state_returning_threshold_read_nondeterministic`)**:
    Returning the instantaneous state `s` instead of threshold witness `t` breaks
    quasi-determinism across partial schedules: for `BoundedMaxNat 100`, threshold
    `t = 50`, and reachable schedule states `s₁ = 65` and `s₂ = 90` (`t ≤ s₁ ≤ s₂`),
    `badStateThresholdRead` returns two DIFFERENT ready values (`65 ≠ 90`), whereas
    the sound `thresholdRead` returns the exact same witness `50` on both schedules. -/
theorem neg_state_returning_threshold_read_nondeterministic :
    let t : BoundedMaxNat 100 := ⟨50, by omega⟩
    let s₁ : BoundedMaxNat 100 := ⟨65, by omega⟩
    let s₂ : BoundedMaxNat 100 := ⟨90, by omega⟩
    JoinSemilattice.le t s₁ ∧
    JoinSemilattice.le s₁ s₂ ∧
    badStateThresholdRead t s₁ = .ready s₁ ∧
    badStateThresholdRead t s₂ = .ready s₂ ∧
    s₁ ≠ s₂ ∧
    thresholdRead t s₁ = .ready t ∧
    thresholdRead t s₂ = .ready t := by
  have hts₁ : JoinSemilattice.le (⟨50, by omega⟩ : BoundedMaxNat 100) ⟨65, by omega⟩ := by
    show (50 : Nat) ≤ 65; omega
  have hs₁s₂ : JoinSemilattice.le (⟨65, by omega⟩ : BoundedMaxNat 100) ⟨90, by omega⟩ := by
    show (65 : Nat) ≤ 90; omega
  have hts₂ : JoinSemilattice.le (⟨50, by omega⟩ : BoundedMaxNat 100) ⟨90, by omega⟩ :=
    JoinSemilattice.le_trans hts₁ hs₁s₂
  refine ⟨hts₁, hs₁s₂, ?_, ?_, ?_, ?_, ?_⟩
  · classical
    simp only [badStateThresholdRead]
    simp [hts₁]
  · classical
    simp only [badStateThresholdRead]
    simp [hts₂]
  · intro heq
    have hval := congrArg BoundedMaxNat.val heq
    simp at hval
  · classical
    simp only [thresholdRead]
    simp [hts₁]
  · classical
    simp only [thresholdRead]
    simp [hts₂]

/-- Buggy capacity-1 truncating set join (CODEX_AUDIT L1): silently drops the
    right operand when `|a ∪ b| > 1` instead of overflowing to `#top`. -/
def badTruncatingJoin (a b : FinBitSet 2) : FinBitSet 2 :=
  let u := FinBitSet.union a b
  if FinBitSet.card u ≤ 1 then u else a

/-- **Negative Control 6 (`neg_truncating_join_breaks_upper_bound_and_comm`)**:
    A truncating bounded set join that keeps the left operand on capacity overflow
    instead of transitioning to `#top` violates BOTH the right upper-bound law
    `¬ (b ≤ badTruncatingJoin a b)` AND commutativity
    `badTruncatingJoin a b ≠ badTruncatingJoin b a` on singletons `{0}` and `{1}`. -/
theorem neg_truncating_join_breaks_upper_bound_and_comm :
    let a : FinBitSet 2 := FinBitSet.singleton 2 0
    let b : FinBitSet 2 := FinBitSet.singleton 2 1
    ¬ JoinSemilattice.le b (badTruncatingJoin a b) ∧
    badTruncatingJoin a b ≠ badTruncatingJoin b a := by
  let a : FinBitSet 2 := FinBitSet.singleton 2 0
  let b : FinBitSet 2 := FinBitSet.singleton 2 1
  have hab : badTruncatingJoin a b = a := by
    simp [badTruncatingJoin, a, b, FinBitSet.card, FinBitSet.cardBelow,
          FinBitSet.union, FinBitSet.singleton]
  have hba : badTruncatingJoin b a = b := by
    simp [badTruncatingJoin, a, b, FinBitSet.card, FinBitSet.cardBelow,
          FinBitSet.union, FinBitSet.singleton]
  constructor
  · intro hle
    rw [hab] at hle
    have hb1 : b.mem 1 = true := by simp [b, FinBitSet.singleton]
    have ha1 : a.mem 1 = true := hle 1 hb1
    simp [a, FinBitSet.singleton] at ha1
  · rw [hab, hba]
    intro heq
    have h0 := congrArg (fun x => x.mem 0) heq
    simp [a, b, FinBitSet.singleton] at h0

/-! ============================================================================
    Zero-Trust Axiom Audit (`#print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.kleene_lfp_is_fixpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.kleene_lfp_is_fixpoint

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.kleene_lfp_is_least' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.kleene_lfp_is_least

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.kleene_lfp_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.kleene_lfp_unique

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.chaotic_confluence_barrier_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.chaotic_confluence_barrier_free

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.chaotic_strict_trace_bounded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.chaotic_strict_trace_bounded

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.message_bag_order_invariant' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.message_bag_order_invariant

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.classify_fix_implies_monotone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.classify_fix_implies_monotone

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.classify_fix_zero_barriers' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.classify_fix_zero_barriers

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.classify_gen_places_barrier_before_nonmonotone' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.classify_gen_places_barrier_before_nonmonotone

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.notContains_not_monotone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.notContains_not_monotone

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.exactCount_not_monotone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.exactCount_not_monotone

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.commitment_barrier_restores_determinism' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.commitment_barrier_restores_determinism

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.thresholdRead_no_retraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.thresholdRead_no_retraction

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.thresholdRead_schedule_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.thresholdRead_schedule_deterministic

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.thresholdRead_quasi_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.thresholdRead_quasi_deterministic

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.thresholdSetRead_quasi_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.thresholdSetRead_quasi_deterministic

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.thresholdSetRead_no_retraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.thresholdSetRead_no_retraction

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.thresholdSetRead_schedule_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.thresholdSetRead_schedule_deterministic

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.neg_nonmonotone_update_chaotic_diverges' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.neg_nonmonotone_update_chaotic_diverges

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.neg_unbarriered_notContains_races' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.neg_unbarriered_notContains_races

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.neg_unbarriered_exactCount_races' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.neg_unbarriered_exactCount_races

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.neg_compatible_thresholds_nondeterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.neg_compatible_thresholds_nondeterministic

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.neg_state_returning_threshold_read_nondeterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.neg_state_returning_threshold_read_nondeterministic

/--
info: 'ZedVerify.MonotoneFixCalmBarrierSound.neg_truncating_join_breaks_upper_bound_and_comm' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MonotoneFixCalmBarrierSound.neg_truncating_join_breaks_upper_bound_and_comm

end ZedVerify.MonotoneFixCalmBarrierSound
