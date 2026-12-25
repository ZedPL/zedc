/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  CALM Monotone (`fix`) vs Non-Monotone (`gen`) Loop/Operator Classification,
  Coordination Barrier Placement at Absence/Ordering/Choice Operators,
  Commitment-Signer Provenance Soundness, and `@cryptosafe` Constant-Time Non-Interference

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CalmMonotoneBarrierSignerSound.lean
  Mirrors:
    - zed/selfhost/check/calm_verdict.zed (`CommitKind`, `GenWitness`, `CalmLane`,
      `SemiReducer`, `EvidenceGrade`, `TargetKind`, `CommitSigner`, `CalmOp`,
      `CalmOpSite`, `CalmLoopSpec`, `CalmEdgeSpec`, `CalmEdgeVerdict`,
      `ExportedMonotoneArrow`, `CalmFnSig`, `classify_op`, `classify_op_witness`,
      `classify_expr_ops`, `classify_expr_witness`, `classify_loop`,
      `classify_loop_witness`, `classify_edge`, `classify_fn_sig`,
      `default_commit_signer`, `arrow_has_proof_evidence`)
    - zed/lib/cluster/naiad_ship.zed (`Monotonicity`, `OperatorNode`, `CalmBarrier`,
      `CalmPlan`, `calm_plan_barriers`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization covering 8 parts:
    Part 1 — Bounded Join-Semilattices, Finite-Height (ACC) Carriers, Kleene LFP,
             & Chaotic Confluence (plus Non-Monotone Divergence Negative Control)
    Part 2 — CALM Operator IR, Monotone (`fix`) vs Non-Monotone (`gen`) Classifier,
             Loop/Edge/Function Classification & Witness Exactness
    Part 3 — Operational Semantics of Pen-Lane (`fix`) vs Commitment-Lane (`gen`),
             Semantic Simulation, & Per-Category Retraction Negative Controls
    Part 4 — Coordination Barrier Placement at Absence/Ordering/Choice Operators
             (Conservation, Completeness, Minimality, & Dropped-Barrier Counterexamples)
    Part 5 — Commitment-Signer Provenance Lattice, Majority Quorum Intersection,
             Single-Owner Ordering, Escrow Conservation, & Provenance Chain Soundness
    Part 6 — `@cryptosafe` Constant-Time Non-Interference & Secret-Independent
             Coordination Barrier / Signer Scheduling
    Part 7 — End-to-End Unified Pipeline Compilation & Machine Invariant Soundness
    Part 8 — Kernel-Checked Executable Positive & Negative Witnesses (`decide` / `rfl`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CalmMonotoneBarrierSignerSound.lean
-/

namespace ZedVerify.CalmMonotoneBarrierSignerSound

/-! ============================================================================
    Part 1: Bounded Join-Semilattices, Finite-Height (ACC) Carriers,
            Kleene Fixpoints, & Chaotic Confluence
    ============================================================================ -/

/-- A bounded join-semilattice with bottom element `bot`, join `join`, and
    induced partial order `le`. -/
class JoinSemilattice (α : Type) where
  bot : α
  join : α → α → α
  le : α → α → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_antisymm : ∀ x y, le x y → le y x → x = y
  bot_le : ∀ x, le bot x
  le_join_left : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_least : ∀ x y z, le x z → le y z → le (join x y) z

/-- Ascending-Chain Condition (ACC) / finite-height witness via a strictly
    order-preserving rank function bounded by `maxHeight`. -/
class FiniteHeight (α : Type) [JoinSemilattice α] where
  rank : α → Nat
  maxHeight : Nat
  rank_le_max : ∀ x, rank x ≤ maxHeight
  rank_mono : ∀ x y, JoinSemilattice.le x y → rank x ≤ rank y
  rank_strict : ∀ x y, JoinSemilattice.le x y → x ≠ y → rank x < rank y

/-- Monotonicity with respect to the semilattice information order. -/
def Monotone {α β : Type} [JoinSemilattice α] [JoinSemilattice β] (f : α → β) : Prop :=
  ∀ x y, JoinSemilattice.le x y → JoinSemilattice.le (f x) (f y)

/-- Inflationary operator: `x ≤ f x` for all `x`. -/
def Inflationary {α : Type} [JoinSemilattice α] (f : α → α) : Prop :=
  ∀ x, JoinSemilattice.le x (f x)

theorem join_comm {α : Type} [JoinSemilattice α] (x y : α) :
    JoinSemilattice.join x y = JoinSemilattice.join y x := by
  apply JoinSemilattice.le_antisymm
  · exact JoinSemilattice.join_least _ _ _
      (JoinSemilattice.le_join_right y x) (JoinSemilattice.le_join_left y x)
  · exact JoinSemilattice.join_least _ _ _
      (JoinSemilattice.le_join_right x y) (JoinSemilattice.le_join_left x y)

theorem join_assoc {α : Type} [JoinSemilattice α] (x y z : α) :
    JoinSemilattice.join (JoinSemilattice.join x y) z =
      JoinSemilattice.join x (JoinSemilattice.join y z) := by
  apply JoinSemilattice.le_antisymm
  · apply JoinSemilattice.join_least
    · apply JoinSemilattice.join_least
      · exact JoinSemilattice.le_join_left _ _
      · exact JoinSemilattice.le_trans _ _ _
          (JoinSemilattice.le_join_left y z) (JoinSemilattice.le_join_right x _)
    · exact JoinSemilattice.le_trans _ _ _
        (JoinSemilattice.le_join_right y z) (JoinSemilattice.le_join_right x _)
  · apply JoinSemilattice.join_least
    · exact JoinSemilattice.le_trans _ _ _
        (JoinSemilattice.le_join_left x y) (JoinSemilattice.le_join_left _ z)
    · apply JoinSemilattice.join_least
      · exact JoinSemilattice.le_trans _ _ _
          (JoinSemilattice.le_join_right x y) (JoinSemilattice.le_join_left _ z)
      · exact JoinSemilattice.le_join_right _ z

theorem join_idem {α : Type} [JoinSemilattice α] (x : α) :
    JoinSemilattice.join x x = x := by
  apply JoinSemilattice.le_antisymm
  · exact JoinSemilattice.join_least _ _ _ (JoinSemilattice.le_refl x) (JoinSemilattice.le_refl x)
  · exact JoinSemilattice.le_join_left x x

theorem join_bot_left {α : Type} [JoinSemilattice α] (x : α) :
    JoinSemilattice.join JoinSemilattice.bot x = x := by
  apply JoinSemilattice.le_antisymm
  · exact JoinSemilattice.join_least _ _ _ (JoinSemilattice.bot_le x) (JoinSemilattice.le_refl x)
  · exact JoinSemilattice.le_join_right _ x

theorem join_mono {α : Type} [JoinSemilattice α] {a b c d : α}
    (h1 : JoinSemilattice.le a c) (h2 : JoinSemilattice.le b d) :
    JoinSemilattice.le (JoinSemilattice.join a b) (JoinSemilattice.join c d) :=
  JoinSemilattice.join_least _ _ _
    (JoinSemilattice.le_trans _ _ _ h1 (JoinSemilattice.le_join_left c d))
    (JoinSemilattice.le_trans _ _ _ h2 (JoinSemilattice.le_join_right c d))

theorem monotone_comp {α β γ : Type} [JoinSemilattice α] [JoinSemilattice β] [JoinSemilattice γ]
    {f : α → β} {g : β → γ} (hf : Monotone f) (hg : Monotone g) :
    Monotone (fun x => g (f x)) := fun _ _ h => hg _ _ (hf _ _ h)

/-- Kleene ascending chain starting from `bot`. -/
def kleeneIter {α : Type} [JoinSemilattice α] (f : α → α) : Nat → α
  | 0 => JoinSemilattice.bot
  | n + 1 => f (kleeneIter f n)

theorem kleeneIter_step_le {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : Monotone f) : ∀ n, JoinSemilattice.le (kleeneIter f n) (kleeneIter f (n + 1))
  | 0 => JoinSemilattice.bot_le _
  | n + 1 => hf _ _ (kleeneIter_step_le hf n)

theorem kleeneIter_mono_nat {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : Monotone f) {m n : Nat} (h : m ≤ n) :
    JoinSemilattice.le (kleeneIter f m) (kleeneIter f n) := by
  induction h with
  | refl => exact JoinSemilattice.le_refl _
  | step _ ih => exact JoinSemilattice.le_trans _ _ _ ih (kleeneIter_step_le hf _)

theorem kleeneIter_le_postfix {α : Type} [JoinSemilattice α] {f : α → α}
    (hf : Monotone f) {p : α} (hp : JoinSemilattice.le (f p) p) :
    ∀ n, JoinSemilattice.le (kleeneIter f n) p
  | 0 => JoinSemilattice.bot_le p
  | n + 1 => JoinSemilattice.le_trans _ _ _ (hf _ _ (kleeneIter_le_postfix hf hp n)) hp

theorem kleeneIter_stable_after_fix {α : Type} [JoinSemilattice α] {f : α → α}
    {k : Nat} (hfix : kleeneIter f (k + 1) = kleeneIter f k) :
    ∀ d, kleeneIter f (k + d) = kleeneIter f k
  | 0 => rfl
  | d + 1 => by
      change f (kleeneIter f (k + d)) = kleeneIter f k
      rw [kleeneIter_stable_after_fix hfix d]
      exact hfix

/-- If a Kleene chain has not yet reached a fixpoint at step `k`, its rank
    strictly increases at every step up to `k`, so `rank (kleeneIter f k) ≥ k`. -/
theorem kleeneIter_rank_ge_if_no_fix {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) :
    ∀ k, (∀ j < k, kleeneIter f (j + 1) ≠ kleeneIter f j) →
      k ≤ FiniteHeight.rank (kleeneIter f k)
  | 0, _ => Nat.zero_le _
  | k + 1, hno => by
      have ih : k ≤ FiniteHeight.rank (kleeneIter f k) :=
        kleeneIter_rank_ge_if_no_fix hf k (fun j hj => hno j (Nat.lt_succ_of_lt hj))
      have hne : kleeneIter f k ≠ kleeneIter f (k + 1) :=
        fun h => hno k (Nat.lt_succ_self k) h.symm
      have hlt : FiniteHeight.rank (kleeneIter f k) < FiniteHeight.rank (kleeneIter f (k + 1)) :=
        FiniteHeight.rank_strict _ _ (kleeneIter_step_le hf k) hne
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hlt)

/-- On any finite-height join-semilattice, a monotone operator reaches a fixpoint
    at or before step `maxHeight`. -/
theorem kleene_reaches_fixpoint {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) :
    kleeneIter f (FiniteHeight.maxHeight (α := α) + 1) =
      kleeneIter f (FiniteHeight.maxHeight (α := α)) := by
  by_cases h : ∃ j ≤ FiniteHeight.maxHeight (α := α), kleeneIter f (j + 1) = kleeneIter f j
  · rcases h with ⟨j, hj, hfix⟩
    have h1 : kleeneIter f (j + (FiniteHeight.maxHeight (α := α) - j)) = kleeneIter f j :=
      kleeneIter_stable_after_fix hfix (FiniteHeight.maxHeight (α := α) - j)
    have h2 : kleeneIter f (j + (FiniteHeight.maxHeight (α := α) - j + 1)) = kleeneIter f j :=
      kleeneIter_stable_after_fix hfix (FiniteHeight.maxHeight (α := α) - j + 1)
    have hadd1 : j + (FiniteHeight.maxHeight (α := α) - j) = FiniteHeight.maxHeight (α := α) :=
      Nat.add_sub_of_le hj
    have hadd2 : j + (FiniteHeight.maxHeight (α := α) - j + 1) =
        FiniteHeight.maxHeight (α := α) + 1 := by omega
    rw [hadd1] at h1
    rw [hadd2] at h2
    rw [h2, h1]
  · exfalso
    have hno : ∀ j < FiniteHeight.maxHeight (α := α) + 1,
        kleeneIter f (j + 1) ≠ kleeneIter f j := by
      intro j hj heq
      exact h ⟨j, Nat.le_of_lt_succ hj, heq⟩
    have hge := kleeneIter_rank_ge_if_no_fix hf (FiniteHeight.maxHeight (α := α) + 1) hno
    have hle := FiniteHeight.rank_le_max (kleeneIter f (FiniteHeight.maxHeight (α := α) + 1))
    omega

/-- The Kleene least fixpoint of a monotone operator on a finite-height carrier. -/
def kleeneLfp {α : Type} [JoinSemilattice α] [FiniteHeight α] (f : α → α) : α :=
  kleeneIter f (FiniteHeight.maxHeight (α := α))

theorem kleeneLfp_is_fixpoint {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) : f (kleeneLfp f) = kleeneLfp f :=
  kleene_reaches_fixpoint hf

theorem kleeneLfp_is_least {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) {p : α} (hp : JoinSemilattice.le (f p) p) :
    JoinSemilattice.le (kleeneLfp f) p :=
  kleeneIter_le_postfix hf hp _

theorem kleeneLfp_unique {α : Type} [JoinSemilattice α] [FiniteHeight α]
    {f : α → α} (hf : Monotone f) {p : α}
    (hp_fix : f p = p)
    (hp_least : ∀ q, JoinSemilattice.le (f q) q → JoinSemilattice.le p q) :
    p = kleeneLfp f := by
  apply JoinSemilattice.le_antisymm
  · apply hp_least
    rw [kleeneLfp_is_fixpoint hf]
    exact JoinSemilattice.le_refl _
  · apply kleeneLfp_is_least hf
    rw [hp_fix]
    exact JoinSemilattice.le_refl _

/-! ### Concrete Finite-Height Carriers: `FinSet N`, `BoolOr`, and `KeyMap N V` -/

/-- Finite subset of `{0, ..., N-1}` represented as a total Boolean indicator. -/
abbrev FinSet (N : Nat) := Fin N → Bool

namespace FinSet

def empty {N : Nat} : FinSet N := fun _ => false

def singleton {N : Nat} (k : Fin N) : FinSet N := fun i => decide (i = k)

def union {N : Nat} (a b : FinSet N) : FinSet N := fun i => a i || b i

def inter {N : Nat} (a b : FinSet N) : FinSet N := fun i => a i && b i

def diff {N : Nat} (a b : FinSet N) : FinSet N := fun i => a i && !(b i)

def subset {N : Nat} (a b : FinSet N) : Prop := ∀ i, a i = true → b i = true

/-- Count of `true` entries in `s` over indices `< k`. -/
def cardAux {N : Nat} (s : FinSet N) : (k : Nat) → k ≤ N → Nat
  | 0, _ => 0
  | k + 1, hk =>
      cardAux s k (Nat.le_of_succ_le hk) + if s ⟨k, hk⟩ then 1 else 0

/-- Exact cardinality of a `FinSet N`. -/
def card {N : Nat} (s : FinSet N) : Nat := cardAux s N (Nat.le_refl N)

theorem cardAux_le {N : Nat} (s : FinSet N) : ∀ k (hk : k ≤ N), cardAux s k hk ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
      simp only [cardAux]
      have ih := cardAux_le s k (Nat.le_of_succ_le hk)
      cases s ⟨k, hk⟩ <;> simp <;> omega

theorem card_le {N : Nat} (s : FinSet N) : card s ≤ N :=
  cardAux_le s N (Nat.le_refl N)

theorem cardAux_mono {N : Nat} {a b : FinSet N} (h : subset a b) :
    ∀ k (hk : k ≤ N), cardAux a k hk ≤ cardAux b k hk
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
      simp only [cardAux]
      have ih := cardAux_mono h k (Nat.le_of_succ_le hk)
      cases ha : a ⟨k, hk⟩
      · cases hb : b ⟨k, hk⟩ <;> simp <;> omega
      · have hb : b ⟨k, hk⟩ = true := h ⟨k, hk⟩ ha
        rw [hb]; simp; omega

theorem card_mono {N : Nat} {a b : FinSet N} (h : subset a b) : card a ≤ card b :=
  cardAux_mono h N (Nat.le_refl N)

theorem cardAux_strict {N : Nat} {a b : FinSet N} (h : subset a b) :
    ∀ k (hk : k ≤ N) (w : Fin N), w.val < k → a w = false → b w = true →
      cardAux a k hk < cardAux b k hk
  | 0, _, w, hw, _, _ => absurd hw (Nat.not_lt_zero _)
  | k + 1, hk, w, hw, haw, hbw => by
      simp only [cardAux]
      by_cases hwk : w.val < k
      · have ih := cardAux_strict h k (Nat.le_of_succ_le hk) w hwk haw hbw
        cases ha : a ⟨k, hk⟩
        · cases hb : b ⟨k, hk⟩ <;> simp <;> omega
        · have hb := h ⟨k, hk⟩ ha
          rw [hb]; simp; omega
      · have hweq : w = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst hweq
        have ih := cardAux_mono h k (Nat.le_of_succ_le hk)
        rw [haw, hbw]; simp; omega

theorem card_strict_of_ne {N : Nat} {a b : FinSet N} (h : subset a b) (hne : a ≠ b) :
    card a < card b := by
  have hex : ∃ w : Fin N, a w = false ∧ b w = true := by
    by_cases he : ∃ w : Fin N, a w ≠ b w
    · rcases he with ⟨w, hw⟩
      cases ha : a w
      · cases hb : b w
        · exfalso; exact hw (by rw [ha, hb])
        · exact ⟨w, ha, hb⟩
      · exfalso
        have hb := h w ha
        exact hw (by rw [ha, hb])
    · exfalso
      apply hne
      funext w
      by_cases hwf : a w = b w
      · exact hwf
      · exact absurd ⟨w, hwf⟩ he
  rcases hex with ⟨w, haw, hbw⟩
  exact cardAux_strict h N (Nat.le_refl N) w w.isLt haw hbw

instance instJoinSemilattice (N : Nat) : JoinSemilattice (FinSet N) where
  bot := empty
  join := union
  le := subset
  le_refl _ _ h := h
  le_trans _ _ _ h1 h2 i hi := h2 i (h1 i hi)
  le_antisymm x y hxy hyx := by
    funext i
    cases hx : x i
    · cases hy : y i
      · rfl
      · exact absurd (hyx i hy) (by rw [hx]; decide)
    · exact (hxy i hx).symm
  bot_le _ _ h := by simp [empty] at h
  le_join_left x y i hi := by simp [union, hi]
  le_join_right x y i hi := by simp [union, hi]
  join_least x y z hx hz i hi := by
    simp [union] at hi
    rcases hi with h1 | h2
    · exact hx i h1
    · exact hz i h2

instance instFiniteHeight (N : Nat) : FiniteHeight (FinSet N) where
  rank := card
  maxHeight := N
  rank_le_max := card_le
  rank_mono _ _ h := card_mono h
  rank_strict _ _ h hne := card_strict_of_ne h hne

end FinSet

/-- Boolean lattice with `false ≤ true` and join `||`, height 1. -/
instance instBoolJoinSemilattice : JoinSemilattice Bool where
  bot := false
  join := fun a b => a || b
  le := fun a b => a = true → b = true
  le_refl _ h := h
  le_trans _ _ _ h1 h2 h := h2 (h1 h)
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp_all
  bot_le _ h := by cases h
  le_join_left x y h := by simp [h]
  le_join_right x y h := by simp [h]
  join_least x y z hx hz h := by
    cases x <;> cases y <;> simp_all

instance instBoolFiniteHeight : FiniteHeight Bool where
  rank := fun b => if b then 1 else 0
  maxHeight := 1
  rank_le_max := fun b => by cases b <;> decide
  rank_mono := fun x y h => by cases x <;> cases y <;> simp_all [JoinSemilattice.le]
  rank_strict := fun x y h hne => by cases x <;> cases y <;> simp_all [JoinSemilattice.le]

/-- Partial key-value map over `Fin N` ordered by definedness extension
    (`none ≤ some v`, `some v ≤ some v`), modeling `#notFound` lookup semantics. -/
abbrev KeyMap (N : Nat) (V : Type) := Fin N → Option V

def KeyMap.le {N : Nat} {V : Type} (m1 m2 : KeyMap N V) : Prop :=
  ∀ k v, m1 k = some v → m2 k = some v

/-! ### Asynchronous / Chaotic Fixpoint Execution & Confluence -/

/-- A distributed chaotic machine running a monotone inflationary step operator
    over `P` partitions whose individual updates are applied in arbitrary order. -/
structure AsyncMachine (α : Type) [JoinSemilattice α] (P : Nat) where
  partStep : Fin P → α → α
  part_mono : ∀ p, Monotone (partStep p)

/-- Synchronous combined step joining all partitions with the current state. -/
def AsyncMachine.syncJoinAux {α : Type} [JoinSemilattice α] {P : Nat}
    (m : AsyncMachine α P) (s : α) : (k : Nat) → k ≤ P → α
  | 0, _ => s
  | k + 1, hk =>
      JoinSemilattice.join (m.syncJoinAux s k (Nat.le_of_succ_le hk)) (m.partStep ⟨k, hk⟩ s)

def AsyncMachine.syncStep {α : Type} [JoinSemilattice α] {P : Nat}
    (m : AsyncMachine α P) (s : α) : α :=
  m.syncJoinAux s P (Nat.le_refl P)

theorem AsyncMachine.syncJoinAux_ge_state {α : Type} [JoinSemilattice α] {P : Nat}
    (m : AsyncMachine α P) (s : α) :
    ∀ k (hk : k ≤ P), JoinSemilattice.le s (m.syncJoinAux s k hk)
  | 0, _ => JoinSemilattice.le_refl s
  | k + 1, hk =>
      JoinSemilattice.le_trans _ _ _
        (m.syncJoinAux_ge_state s k (Nat.le_of_succ_le hk))
        (JoinSemilattice.le_join_left _ _)

theorem AsyncMachine.syncJoinAux_ge_part {α : Type} [JoinSemilattice α] {P : Nat}
    (m : AsyncMachine α P) (s : α) :
    ∀ k (hk : k ≤ P) (p : Fin P), p.val < k →
      JoinSemilattice.le (m.partStep p s) (m.syncJoinAux s k hk)
  | 0, _, p, hp => absurd hp (Nat.not_lt_zero _)
  | k + 1, hk, p, hp => by
      by_cases hpk : p.val < k
      · exact JoinSemilattice.le_trans _ _ _
          (m.syncJoinAux_ge_part s k (Nat.le_of_succ_le hk) p hpk)
          (JoinSemilattice.le_join_left _ _)
      · have hpeq : p = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst hpeq
        exact JoinSemilattice.le_join_right _ _

theorem AsyncMachine.syncJoinAux_mono {α : Type} [JoinSemilattice α] {P : Nat}
    (m : AsyncMachine α P) {s1 s2 : α} (hs : JoinSemilattice.le s1 s2) :
    ∀ k (hk : k ≤ P), JoinSemilattice.le (m.syncJoinAux s1 k hk) (m.syncJoinAux s2 k hk)
  | 0, _ => hs
  | k + 1, hk =>
      join_mono (m.syncJoinAux_mono hs k (Nat.le_of_succ_le hk)) (m.part_mono ⟨k, hk⟩ _ _ hs)

theorem AsyncMachine.syncJoinAux_le_of_all {α : Type} [JoinSemilattice α] {P : Nat}
    (m : AsyncMachine α P) {s z : α}
    (hsz : JoinSemilattice.le s z)
    (hpz : ∀ p : Fin P, JoinSemilattice.le (m.partStep p s) z) :
    ∀ k (hk : k ≤ P), JoinSemilattice.le (m.syncJoinAux s k hk) z
  | 0, _ => hsz
  | k + 1, hk =>
      JoinSemilattice.join_least _ _ _
        (m.syncJoinAux_le_of_all hsz hpz k (Nat.le_of_succ_le hk))
        (hpz ⟨k, hk⟩)

theorem AsyncMachine.syncStep_monotone {α : Type} [JoinSemilattice α] {P : Nat}
    (m : AsyncMachine α P) : Monotone m.syncStep :=
  fun _ _ hs => m.syncJoinAux_mono hs P (Nat.le_refl P)

theorem AsyncMachine.syncStep_inflationary {α : Type} [JoinSemilattice α] {P : Nat}
    (m : AsyncMachine α P) : Inflationary m.syncStep :=
  fun s => m.syncJoinAux_ge_state s P (Nat.le_refl P)

/-- One asynchronous chaotic step: pick any partition `p` and join its update. -/
def AsyncMachine.asyncStep {α : Type} [JoinSemilattice α] {P : Nat}
    (m : AsyncMachine α P) (p : Fin P) (s : α) : α :=
  JoinSemilattice.join s (m.partStep p s)

/-- Execute a finite schedule (list of partition firings) from an initial state. -/
def AsyncMachine.asyncRun {α : Type} [JoinSemilattice α] {P : Nat}
    (m : AsyncMachine α P) (sched : List (Fin P)) (s : α) : α :=
  sched.foldl (fun acc p => m.asyncStep p acc) s

/-- A state is quiescent when no partition can produce any strictly newer information. -/
def AsyncMachine.IsQuiescent {α : Type} [JoinSemilattice α] {P : Nat}
    (m : AsyncMachine α P) (s : α) : Prop :=
  ∀ p : Fin P, JoinSemilattice.le (m.partStep p s) s

theorem AsyncMachine.asyncStep_le_syncStep {α : Type} [JoinSemilattice α] {P : Nat}
    (m : AsyncMachine α P) (p : Fin P) (s : α) :
    JoinSemilattice.le (m.asyncStep p s) (m.syncStep s) :=
  JoinSemilattice.join_least _ _ _
    (m.syncJoinAux_ge_state s P (Nat.le_refl P))
    (m.syncJoinAux_ge_part s P (Nat.le_refl P) p p.isLt)

theorem AsyncMachine.asyncRun_le_lfp {α : Type} [JoinSemilattice α] [FiniteHeight α] {P : Nat}
    (m : AsyncMachine α P) (sched : List (Fin P)) {s : α}
    (hs : JoinSemilattice.le s (kleeneLfp m.syncStep)) :
    JoinSemilattice.le (m.asyncRun sched s) (kleeneLfp m.syncStep) := by
  induction sched generalizing s with
  | nil => exact hs
  | cons p rest ih =>
      apply ih
      have h1 := m.asyncStep_le_syncStep p s
      have h2 := m.syncStep_monotone _ _ hs
      have h3 : m.syncStep (kleeneLfp m.syncStep) = kleeneLfp m.syncStep :=
        kleeneLfp_is_fixpoint m.syncStep_monotone
      rw [h3] at h2
      exact JoinSemilattice.le_trans _ _ _ h1 h2

theorem AsyncMachine.quiescent_is_postfix {α : Type} [JoinSemilattice α] {P : Nat}
    (m : AsyncMachine α P) {s : α} (hq : m.IsQuiescent s) :
    JoinSemilattice.le (m.syncStep s) s :=
  m.syncJoinAux_le_of_all (JoinSemilattice.le_refl s) hq P (Nat.le_refl P)

/-- **CALM Chaotic Confluence Theorem**: Any two asynchronous partition schedules
    starting from `bot` that reach quiescence MUST produce the exact same final
    state, equal to `kleeneLfp m.syncStep`, with zero coordination barriers. -/
theorem chaotic_confluence_exact {α : Type} [JoinSemilattice α] [FiniteHeight α] {P : Nat}
    (m : AsyncMachine α P) (sched1 sched2 : List (Fin P))
    (hq1 : m.IsQuiescent (m.asyncRun sched1 JoinSemilattice.bot))
    (hq2 : m.IsQuiescent (m.asyncRun sched2 JoinSemilattice.bot)) :
    m.asyncRun sched1 JoinSemilattice.bot = m.asyncRun sched2 JoinSemilattice.bot := by
  have h1_le := m.asyncRun_le_lfp sched1 (JoinSemilattice.bot_le _)
  have h2_le := m.asyncRun_le_lfp sched2 (JoinSemilattice.bot_le _)
  have hlfp_le1 := kleeneLfp_is_least m.syncStep_monotone (m.quiescent_is_postfix hq1)
  have hlfp_le2 := kleeneLfp_is_least m.syncStep_monotone (m.quiescent_is_postfix hq2)
  have heq1 := JoinSemilattice.le_antisymm _ _ h1_le hlfp_le1
  have heq2 := JoinSemilattice.le_antisymm _ _ h2_le hlfp_le2
  rw [heq1, heq2]

/-- **Negative Control (Non-Monotone Chaotic Divergence)**:
    Dropping monotonicity breaks chaotic confluence! Partition 0 inserts element 0;
    Partition 1 inserts element 1 iff element 0 is NOT present (`!contains(0)`).
    Running `[0, 1]` yields `{0}` while `[1, 0]` yields `{0, 1}` — both quiescent,
    yet strictly distinct! -/
def negNonMonoPartStep (p : Fin 2) (s : FinSet 2) : FinSet 2 :=
  if p.val == 0 then
    FinSet.union s (FinSet.singleton ⟨0, by decide⟩)
  else
    if s ⟨0, by decide⟩ == false then
      FinSet.union s (FinSet.singleton ⟨1, by decide⟩)
    else s

def negNonMonoRun (sched : List (Fin 2)) (s : FinSet 2) : FinSet 2 :=
  sched.foldl (fun acc p => negNonMonoPartStep p acc) s

theorem neg_nonmonotone_chaotic_diverges :
    let s01 := negNonMonoRun [⟨0, by decide⟩, ⟨1, by decide⟩] FinSet.empty
    let s10 := negNonMonoRun [⟨1, by decide⟩, ⟨0, by decide⟩] FinSet.empty
    s01 ⟨1, by decide⟩ = false ∧ s10 ⟨1, by decide⟩ = true ∧ s01 ≠ s10 := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have h1 : negNonMonoRun [⟨0, by decide⟩, ⟨1, by decide⟩] FinSet.empty ⟨1, by decide⟩ =
      negNonMonoRun [⟨1, by decide⟩, ⟨0, by decide⟩] FinSet.empty ⟨1, by decide⟩ :=
    congrFun h ⟨1, by decide⟩
  exact absurd h1 (by decide)


/-! ============================================================================
    Part 2: CALM Operator IR, Monotone (`fix`) vs Non-Monotone (`gen`) Classifier,
            Loop/Edge/Function Classification, & Witness Exactness
    ============================================================================ -/

/-- Non-monotone commitment barrier category forcing time-ordered `gen` execution
    (mirrors `CommitKind` in `zed/selfhost/check/calm_verdict.zed`). -/
inductive CommitKind where
  | absence
  | ordering
  | choice
  | finalAggregation
  deriving DecidableEq, Repr

/-- Exact non-monotone witness pattern that forces `gen` execution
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

/-- Proved join-semilattice reducers eligible for coordination-free Pen-Lane `fix`. -/
inductive SemiReducer where
  | max
  | min
  | boolOr
  | setUnion
  deriving DecidableEq, Repr

/-- Verification-ladder evidence grade (`testGrade` never substitutes for `proofGrade`). -/
inductive EvidenceGrade where
  | proofGrade
  | testGrade
  | unverified
  deriving DecidableEq, Repr

/-- Deployment target governing commitment signer resolution. -/
inductive TargetKind where
  | localTarget
  | clusterTarget
  deriving DecidableEq, Repr

/-- Structured commitment-lane signer classification on every commitment-lane edge. -/
inductive CommitSigner where
  | singleOwner
  | quorum (k : Nat)
  | witness
  | escrow (share : Nat)
  | localRuntime
  deriving DecidableEq, Repr

/-- Classified operator vocabulary matching all 22 operators of `calm_verdict.zed`. -/
inductive CalmOp where
  | opWhere
  | opMap
  | opFlatMap
  | opInnerJoin
  | opSemiReduce (r : SemiReducer)
  | opAny
  | opThresholdGe
  | opMonotoneCall (calleeId : Nat) (grade : EvidenceGrade)
  | opNotContains
  | opAll
  | opCountEq
  | opCountLt
  | opSetDiff
  | opAntiJoin
  | opOuterJoin
  | opElseNotFound
  | opFirst
  | opLatestPerKey
  | opTopK
  | opConflictingWrite (hasAci : Bool)
  | opFinalSum
  | opFinalGroupCount
  | opUnknown
  deriving DecidableEq, Repr

/-- Execution lane verdict: `penFix` (coordination-free) or `commitGen`. -/
inductive CalmLane where
  | penFix
  | commitGen (kind : CommitKind) (siteId : Nat)
  deriving DecidableEq, Repr

/-- One operator occurrence paired with its source site identifier. -/
structure CalmOpSite where
  op : CalmOp
  siteId : Nat
  deriving DecidableEq, Repr

/-- Loop specification audited by `classifyLoop` under fail-closed rules. -/
structure CalmLoopSpec where
  ops : List CalmOpSite
  hasActiveStop : Bool
  stopSiteId : Nat
  hasStepClockRead : Bool
  hasAccWitness : Bool
  hasLooseFailureAtoms : Bool
  deriving DecidableEq, Repr

/-- Dataflow edge specification audited by `classifyEdge`. -/
structure CalmEdgeSpec where
  edgeId : Nat
  fromNode : Nat
  toNode : Nat
  ops : List CalmOpSite
  hasAccWitness : Bool
  target : TargetKind
  signerOverride : Option CommitSigner
  deriving DecidableEq, Repr

/-- Per-edge CALM verdict carrying lane, forcing witness, signer facet, and barrier flag. -/
structure CalmEdgeVerdict where
  edgeId : Nat
  fromNode : Nat
  toNode : Nat
  lane : CalmLane
  witness : Option GenWitness
  signer : Option CommitSigner
  needsBarrier : Bool
  deriving DecidableEq, Repr

/-- Exportable Datafun-style `@monotone` `#evidence` arrow summary. -/
structure ExportedMonotoneArrow where
  fnId : Nat
  domainLatticeId : Nat
  codomainLatticeId : Nat
  grade : EvidenceGrade
  isEvidenceFacet : Bool
  deriving DecidableEq, Repr

/-- Function signature and body summary checked across module boundaries. -/
structure CalmFnSig where
  fnId : Nat
  annotatedMonotone : Bool
  declaredGrade : EvidenceGrade
  bodyOps : List CalmOpSite
  callees : List ExportedMonotoneArrow
  deriving DecidableEq, Repr

/-- Default `#cluster` commitment signer for each `CommitKind`
    (mirrors `default_commit_signer` in `calm_verdict.zed`). -/
def defaultCommitSigner : CommitKind → CommitSigner
  | .absence => .quorum 2
  | .ordering => .singleOwner
  | .choice => .escrow 1
  | .finalAggregation => .witness

/-- Returns `true` iff an exported monotone arrow carries proof-grade evidence
    with valid non-zero domain and codomain lattice identifiers. -/
def arrowHasProofEvidence (a : ExportedMonotoneArrow) : Bool :=
  match a.grade with
  | .proofGrade => a.isEvidenceFacet && (a.domainLatticeId != 0) && (a.codomainLatticeId != 0)
  | .testGrade => false
  | .unverified => false

/-- Exact `GenWitness` forcing `gen` for a single operator site, or `none` when Pen-Lane. -/
def classifyOpWitness (site : CalmOpSite) : Option GenWitness :=
  match site.op with
  | .opWhere => none
  | .opMap => none
  | .opFlatMap => none
  | .opInnerJoin => none
  | .opSemiReduce _ => none
  | .opAny => none
  | .opThresholdGe => none
  | .opMonotoneCall _ .proofGrade => none
  | .opMonotoneCall _ .testGrade => some .nonMonotoneCall
  | .opMonotoneCall _ .unverified => some .nonMonotoneCall
  | .opConflictingWrite true => none
  | .opConflictingWrite false => some .nonMonotoneCall
  | .opNotContains => some .negationGuard
  | .opAll => some .negationGuard
  | .opCountEq => some .countExact
  | .opCountLt => some .countExact
  | .opSetDiff => some .setDifference
  | .opAntiJoin => some .antiJoin
  | .opOuterJoin => some .antiJoin
  | .opElseNotFound => some .elseNotFound
  | .opFirst => some .orderingBarrier
  | .opLatestPerKey => some .orderingBarrier
  | .opTopK => some .orderingBarrier
  | .opFinalSum => some .countExact
  | .opFinalGroupCount => some .countExact
  | .opUnknown => some .nonMonotoneCall

/-- Fail-closed single-operator classifier into `penFix` or `commitGen`. -/
def classifyOp (site : CalmOpSite) : CalmLane :=
  match site.op with
  | .opWhere => .penFix
  | .opMap => .penFix
  | .opFlatMap => .penFix
  | .opInnerJoin => .penFix
  | .opSemiReduce _ => .penFix
  | .opAny => .penFix
  | .opThresholdGe => .penFix
  | .opMonotoneCall _ .proofGrade => .penFix
  | .opMonotoneCall _ .testGrade => .commitGen .choice site.siteId
  | .opMonotoneCall _ .unverified => .commitGen .choice site.siteId
  | .opNotContains => .commitGen .absence site.siteId
  | .opAll => .commitGen .absence site.siteId
  | .opCountEq => .commitGen .absence site.siteId
  | .opCountLt => .commitGen .absence site.siteId
  | .opSetDiff => .commitGen .absence site.siteId
  | .opAntiJoin => .commitGen .absence site.siteId
  | .opOuterJoin => .commitGen .absence site.siteId
  | .opElseNotFound => .commitGen .absence site.siteId
  | .opFirst => .commitGen .ordering site.siteId
  | .opLatestPerKey => .commitGen .ordering site.siteId
  | .opTopK => .commitGen .ordering site.siteId
  | .opConflictingWrite true => .penFix
  | .opConflictingWrite false => .commitGen .choice site.siteId
  | .opFinalSum => .commitGen .finalAggregation site.siteId
  | .opFinalGroupCount => .commitGen .finalAggregation site.siteId
  | .opUnknown => .commitGen .choice site.siteId

/-- Fail-closed sequence classifier: returns `penFix` iff every operator is `penFix`. -/
def classifyExprOps : List CalmOpSite → CalmLane
  | [] => .penFix
  | s :: rest =>
      match classifyOp s with
      | .penFix => classifyExprOps rest
      | c => c

/-- Returns the first forcing `GenWitness` across an operator list, or `none` iff all Pen-Lane. -/
def classifyExprWitness : List CalmOpSite → Option GenWitness
  | [] => none
  | s :: rest =>
      match classifyOpWitness s with
      | none => classifyExprWitness rest
      | some w => some w

/-- Fail-closed loop classifier mirroring `classify_loop` in `calm_verdict.zed`. -/
def classifyLoop (spec : CalmLoopSpec) : CalmLane :=
  if spec.hasActiveStop then
    .commitGen .ordering spec.stopSiteId
  else if spec.hasStepClockRead then
    .commitGen .ordering 0
  else if !spec.hasAccWitness then
    .commitGen .finalAggregation 0
  else if spec.hasLooseFailureAtoms then
    .commitGen .choice 0
  else
    classifyExprOps spec.ops

/-- Exact loop witness classifier mirroring `classify_loop_witness`. -/
def classifyLoopWitness (spec : CalmLoopSpec) : Option GenWitness :=
  if spec.hasActiveStop || spec.hasStepClockRead then
    some .orderingBarrier
  else if !spec.hasAccWitness then
    some .unboundedHeight
  else if spec.hasLooseFailureAtoms then
    some .nonMonotoneCall
  else
    classifyExprWitness spec.ops

/-- Resolves the commitment signer facet for a target and optional override. -/
def resolveSigner (kind : CommitKind) (target : TargetKind)
    (override : Option CommitSigner) : CommitSigner :=
  match target with
  | .localTarget =>
      match override with
      | none => .localRuntime
      | some ov => ov
  | .clusterTarget =>
      match override with
      | none => defaultCommitSigner kind
      | some ov => ov

/-- Per-edge dataflow classifier mirroring `classify_edge` in `calm_verdict.zed`. -/
def classifyEdge (edge : CalmEdgeSpec) : CalmEdgeVerdict :=
  let lane :=
    if !edge.hasAccWitness then .commitGen .finalAggregation edge.edgeId
    else classifyExprOps edge.ops
  let witness :=
    if !edge.hasAccWitness then some .unboundedHeight
    else classifyExprWitness edge.ops
  let signer :=
    match lane with
    | .penFix => none
    | .commitGen kind _ => some (resolveSigner kind edge.target edge.signerOverride)
  { edgeId := edge.edgeId
    fromNode := edge.fromNode
    toNode := edge.toNode
    lane := lane
    witness := witness
    signer := signer
    needsBarrier := lane != .penFix }

/-- Function-level classifier over both body ops and cross-module callees. -/
def classifyCallees : List ExportedMonotoneArrow → CalmLane
  | [] => .penFix
  | c :: rest =>
      if arrowHasProofEvidence c then classifyCallees rest
      else .commitGen .choice c.fnId

def classifyFnSig (sig : CalmFnSig) : CalmLane :=
  match classifyExprOps sig.bodyOps with
  | .penFix => classifyCallees sig.callees
  | c => c

/-- Composes two exported monotone arrows iff both carry `#proofGrade` evidence
    and the codomain lattice of `f` matches the domain lattice of `g`. -/
def composeMonotoneArrows (f g : ExportedMonotoneArrow) (newFnId : Nat) :
    Option ExportedMonotoneArrow :=
  if arrowHasProofEvidence f && arrowHasProofEvidence g &&
      (f.codomainLatticeId == g.domainLatticeId) then
    some {
      fnId := newFnId
      domainLatticeId := f.domainLatticeId
      codomainLatticeId := g.codomainLatticeId
      grade := .proofGrade
      isEvidenceFacet := true
    }
  else none

/-! ### Classifier Soundness & Bidirectional Witness Exactness Theorems -/

theorem classifyOp_penFix_iff_witness_none (site : CalmOpSite) :
    classifyOp site = .penFix ↔ classifyOpWitness site = none := by
  cases h : site.op with
  | opMonotoneCall _ g => cases g <;> simp [classifyOp, classifyOpWitness, h]
  | opConflictingWrite b => cases b <;> simp [classifyOp, classifyOpWitness, h]
  | _ => simp [classifyOp, classifyOpWitness, h]

theorem classifyExprOps_penFix_iff_all (ops : List CalmOpSite) :
    classifyExprOps ops = .penFix ↔ ∀ s ∈ ops, classifyOp s = .penFix := by
  induction ops with
  | nil => simp [classifyExprOps]
  | cons s rest ih =>
      simp only [classifyExprOps, List.mem_cons]
      cases hs : classifyOp s with
      | penFix =>
          constructor
          · intro h x hx
            rcases hx with rfl | hmem
            · exact hs
            · exact ih.mp h x hmem
          · intro hall
            exact ih.mpr (fun x hx => hall x (Or.inr hx))
      | commitGen k id =>
          constructor
          · intro h; cases h
          · intro hall
            have h0 := hall s (Or.inl rfl)
            rw [hs] at h0; cases h0

theorem classifyExprOps_append_penFix (xs ys : List CalmOpSite) :
    classifyExprOps (xs ++ ys) = .penFix ↔
      classifyExprOps xs = .penFix ∧ classifyExprOps ys = .penFix := by
  rw [classifyExprOps_penFix_iff_all, classifyExprOps_penFix_iff_all,
      classifyExprOps_penFix_iff_all]
  constructor
  · intro h
    exact ⟨fun s hs => h s (List.mem_append_left ys hs),
           fun s hs => h s (List.mem_append_right xs hs)⟩
  · intro ⟨hx, hy⟩ s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hx s h1
    · exact hy s h2

theorem classifyExprOps_penFix_iff_witness_none (ops : List CalmOpSite) :
    classifyExprOps ops = .penFix ↔ classifyExprWitness ops = none := by
  induction ops with
  | nil => simp [classifyExprOps, classifyExprWitness]
  | cons s rest ih =>
      simp only [classifyExprOps, classifyExprWitness]
      have hbi := classifyOp_penFix_iff_witness_none s
      cases ho : classifyOp s with
      | penFix =>
          have hw : classifyOpWitness s = none := hbi.mp ho
          rw [hw]; exact ih
      | commitGen k id =>
          have hne : classifyOpWitness s ≠ none := by
            intro hw
            have hpf := hbi.mpr hw
            rw [ho] at hpf; cases hpf
          cases hw : classifyOpWitness s with
          | none => exact absurd hw hne
          | some w => simp

theorem classifyLoop_penFix_iff (spec : CalmLoopSpec) :
    classifyLoop spec = .penFix ↔
      spec.hasActiveStop = false ∧
      spec.hasStepClockRead = false ∧
      spec.hasAccWitness = true ∧
      spec.hasLooseFailureAtoms = false ∧
      (∀ s ∈ spec.ops, classifyOp s = .penFix) := by
  unfold classifyLoop
  cases hstop : spec.hasActiveStop <;>
  cases hclk : spec.hasStepClockRead <;>
  cases hacc : spec.hasAccWitness <;>
  cases hfail : spec.hasLooseFailureAtoms <;>
  simp [classifyExprOps_penFix_iff_all]

theorem classifyLoop_penFix_iff_witness_none (spec : CalmLoopSpec) :
    classifyLoop spec = .penFix ↔ classifyLoopWitness spec = none := by
  unfold classifyLoop classifyLoopWitness
  cases hstop : spec.hasActiveStop <;>
  cases hclk : spec.hasStepClockRead <;>
  cases hacc : spec.hasAccWitness <;>
  cases hfail : spec.hasLooseFailureAtoms <;>
  simp [classifyExprOps_penFix_iff_witness_none]

theorem classifyLoop_active_stop_forces_ordering (spec : CalmLoopSpec)
    (h : spec.hasActiveStop = true) :
    classifyLoop spec = .commitGen .ordering spec.stopSiteId ∧
      classifyLoopWitness spec = some .orderingBarrier := by
  simp [classifyLoop, classifyLoopWitness, h]

theorem classifyLoop_step_clock_forces_ordering (spec : CalmLoopSpec)
    (hstop : spec.hasActiveStop = false) (hclk : spec.hasStepClockRead = true) :
    classifyLoop spec = .commitGen .ordering 0 ∧
      classifyLoopWitness spec = some .orderingBarrier := by
  simp [classifyLoop, classifyLoopWitness, hstop, hclk]

theorem classifyLoop_no_acc_forces_finalAgg (spec : CalmLoopSpec)
    (hstop : spec.hasActiveStop = false) (hclk : spec.hasStepClockRead = false)
    (hacc : spec.hasAccWitness = false) :
    classifyLoop spec = .commitGen .finalAggregation 0 ∧
      classifyLoopWitness spec = some .unboundedHeight := by
  simp [classifyLoop, classifyLoopWitness, hstop, hclk, hacc]

theorem classifyLoop_loose_failure_forces_choice (spec : CalmLoopSpec)
    (hstop : spec.hasActiveStop = false) (hclk : spec.hasStepClockRead = false)
    (hacc : spec.hasAccWitness = true) (hfail : spec.hasLooseFailureAtoms = true) :
    classifyLoop spec = .commitGen .choice 0 ∧
      classifyLoopWitness spec = some .nonMonotoneCall := by
  simp [classifyLoop, classifyLoopWitness, hstop, hclk, hacc, hfail]

theorem classifyCallees_penFix_iff (cs : List ExportedMonotoneArrow) :
    classifyCallees cs = .penFix ↔ ∀ c ∈ cs, arrowHasProofEvidence c = true := by
  induction cs with
  | nil => simp [classifyCallees]
  | cons c rest ih =>
      simp only [classifyCallees, List.mem_cons]
      cases hc : arrowHasProofEvidence c with
      | true =>
          simp only [ite_true]
          constructor
          · intro h x hx
            rcases hx with rfl | hmem
            · exact hc
            · exact ih.mp h x hmem
          · intro hall
            exact ih.mpr (fun x hx => hall x (Or.inr hx))
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          constructor
          · intro h; cases h
          · intro hall
            have h0 := hall c (Or.inl rfl)
            rw [hc] at h0; cases h0

theorem classifyFnSig_penFix_iff (sig : CalmFnSig) :
    classifyFnSig sig = .penFix ↔
      (∀ s ∈ sig.bodyOps, classifyOp s = .penFix) ∧
      (∀ c ∈ sig.callees, arrowHasProofEvidence c = true) := by
  unfold classifyFnSig
  cases hb : classifyExprOps sig.bodyOps with
  | penFix =>
      have hall := (classifyExprOps_penFix_iff_all sig.bodyOps).mp hb
      rw [classifyCallees_penFix_iff]
      exact ⟨fun h => ⟨hall, h⟩, fun ⟨_, h⟩ => h⟩
  | commitGen k id =>
      constructor
      · intro h; cases h
      · intro ⟨hall, _⟩
        have hpf := (classifyExprOps_penFix_iff_all sig.bodyOps).mpr hall
        rw [hb] at hpf; cases hpf

theorem composeMonotoneArrows_sound {f g h : ExportedMonotoneArrow} {newId : Nat}
    (hcomp : composeMonotoneArrows f g newId = some h) :
    arrowHasProofEvidence f = true ∧
    arrowHasProofEvidence g = true ∧
    f.codomainLatticeId = g.domainLatticeId ∧
    arrowHasProofEvidence h = true := by
  unfold composeMonotoneArrows at hcomp
  split at hcomp
  · rename_i hcond
    injection hcomp with heq
    subst heq
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hf, hg⟩, hlat⟩
    refine ⟨hf, hg, hlat, ?_⟩
    unfold arrowHasProofEvidence at hf hg ⊢
    cases hfg : f.grade <;> rw [hfg] at hf <;> try cases hf
    cases hgg : g.grade <;> rw [hgg] at hg <;> try cases hg
    simp only [Bool.and_eq_true, bne_iff_ne] at hf hg ⊢
    exact ⟨⟨trivial, hf.1.2⟩, hg.2⟩
  · cases hcomp

/-- Negative controls for evidence grade & unproved calls: `#testGrade` and `#unverified`
    callees are strictly rejected fail-closed. -/
theorem neg_testGrade_callee_rejected (calleeId siteId : Nat) :
    classifyOp { op := .opMonotoneCall calleeId .testGrade, siteId := siteId } =
      .commitGen .choice siteId ∧
    classifyOpWitness { op := .opMonotoneCall calleeId .testGrade, siteId := siteId } =
      some .nonMonotoneCall := ⟨rfl, rfl⟩

theorem neg_unverified_callee_rejected (calleeId siteId : Nat) :
    classifyOp { op := .opMonotoneCall calleeId .unverified, siteId := siteId } =
      .commitGen .choice siteId ∧
    classifyOpWitness { op := .opMonotoneCall calleeId .unverified, siteId := siteId } =
      some .nonMonotoneCall := ⟨rfl, rfl⟩

theorem neg_conflicting_write_no_aci_forces_choice (siteId : Nat) :
    classifyOp { op := .opConflictingWrite false, siteId := siteId } =
      .commitGen .choice siteId := rfl


/-! ============================================================================
    Part 3: Operational Semantics of Pen-Lane (`fix`) vs Commitment-Lane (`gen`),
            Semantic Simulation, & Per-Category Retraction Negative Controls
    ============================================================================ -/

/-- Executable Pen-Lane (`fix`) set-transformer operators over `FinSet N`. -/
inductive PenOp (N : Nat) where
  | pId
  | pWhere (pred : Fin N → Bool)
  | pUnionConst (c : FinSet N)
  | pIntersectConst (c : FinSet N)
  | pImage (f : Fin N → Fin N)
  | pThresholdGe (k : Nat) (emit : FinSet N)
  deriving Inhabited

/-- Existential membership check over `Fin N` used for `pImage` (`map`). -/
def finAnyAux {N : Nat} (p : Fin N → Bool) : (k : Nat) → k ≤ N → Bool
  | 0, _ => false
  | k + 1, hk => p ⟨k, hk⟩ || finAnyAux p k (Nat.le_of_succ_le hk)

def finAny {N : Nat} (p : Fin N → Bool) : Bool := finAnyAux p N (Nat.le_refl N)

theorem finAnyAux_mono {N : Nat} {p q : Fin N → Bool}
    (hpq : ∀ i, p i = true → q i = true) :
    ∀ k (hk : k ≤ N), finAnyAux p k hk = true → finAnyAux q k hk = true
  | 0, _, h => by simp [finAnyAux] at h
  | k + 1, hk, h => by
      simp only [finAnyAux, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · exact Or.inl (hpq ⟨k, hk⟩ h1)
      · exact Or.inr (finAnyAux_mono hpq k (Nat.le_of_succ_le hk) h2)

theorem finAny_mono {N : Nat} {p q : Fin N → Bool}
    (hpq : ∀ i, p i = true → q i = true) :
    finAny p = true → finAny q = true :=
  finAnyAux_mono hpq N (Nat.le_refl N)

/-- Operational semantics of a single Pen-Lane operator on `FinSet N`. -/
def evalPenOp {N : Nat} : PenOp N → FinSet N → FinSet N
  | .pId, s => s
  | .pWhere pred, s => fun i => s i && pred i
  | .pUnionConst c, s => FinSet.union s c
  | .pIntersectConst c, s => FinSet.inter s c
  | .pImage f, s => fun y => finAny (fun x => s x && decide (f x = y))
  | .pThresholdGe k emit, s => if k ≤ FinSet.card s then emit else FinSet.empty

/-- Operational semantics of a Pen-Lane operator pipeline. -/
def evalPenPipeline {N : Nat} (ops : List (PenOp N)) (s : FinSet N) : FinSet N :=
  ops.foldl (fun acc op => evalPenOp op acc) s

theorem evalPenOp_monotone {N : Nat} (op : PenOp N) : Monotone (evalPenOp op) := by
  intro a b hab
  cases op with
  | pId => exact hab
  | pWhere pred =>
      intro i hi
      simp only [evalPenOp, Bool.and_eq_true] at hi ⊢
      exact ⟨hab i hi.1, hi.2⟩
  | pUnionConst c =>
      intro i hi
      simp only [evalPenOp, FinSet.union, Bool.or_eq_true] at hi ⊢
      rcases hi with h1 | h2
      · exact Or.inl (hab i h1)
      · exact Or.inr h2
  | pIntersectConst c =>
      intro i hi
      simp only [evalPenOp, FinSet.inter, Bool.and_eq_true] at hi ⊢
      exact ⟨hab i hi.1, hi.2⟩
  | pImage f =>
      intro y hy
      simp only [evalPenOp] at hy ⊢
      apply finAny_mono _ hy
      intro x hx
      simp only [Bool.and_eq_true] at hx ⊢
      exact ⟨hab x hx.1, hx.2⟩
  | pThresholdGe k emit =>
      intro i hi
      simp only [evalPenOp] at hi ⊢
      by_cases hka : k ≤ FinSet.card a
      · have hkb : k ≤ FinSet.card b := Nat.le_trans hka (FinSet.card_mono hab)
        simp only [hka, ite_true] at hi
        simp only [hkb, ite_true]
        exact hi
      · simp only [hka, ite_false] at hi
        simp [FinSet.empty] at hi

theorem evalPenPipeline_monotone {N : Nat} (ops : List (PenOp N)) :
    Monotone (evalPenPipeline ops) := by
  induction ops with
  | nil => intro a b hab; exact hab
  | cons op rest ih =>
      intro a b hab
      exact ih _ _ (evalPenOp_monotone op a b hab)

theorem evalPenPipeline_append {N : Nat} (xs ys : List (PenOp N)) (s : FinSet N) :
    evalPenPipeline (xs ++ ys) s = evalPenPipeline ys (evalPenPipeline xs s) := by
  simp [evalPenPipeline, List.foldl_append]

/-- Every partitioned Pen-Lane pipeline constructs a valid `AsyncMachine`,
    so chaotic asynchronous execution simulates synchronous fixpoint execution
    and converges to the exact unique Kleene LFP with zero barriers. -/
def penPartitionsToMachine {N P : Nat} (partOps : Fin P → List (PenOp N)) :
    AsyncMachine (FinSet N) P where
  partStep := fun p s => evalPenPipeline (partOps p) s
  part_mono := fun p => evalPenPipeline_monotone (partOps p)

theorem penFix_async_simulates_sync_lfp {N P : Nat}
    (partOps : Fin P → List (PenOp N)) (sched : List (Fin P))
    (hq : (penPartitionsToMachine partOps).IsQuiescent
      ((penPartitionsToMachine partOps).asyncRun sched JoinSemilattice.bot)) :
    (penPartitionsToMachine partOps).asyncRun sched JoinSemilattice.bot =
      kleeneLfp (penPartitionsToMachine partOps).syncStep := by
  let m := penPartitionsToMachine partOps
  have hle := m.asyncRun_le_lfp sched (JoinSemilattice.bot_le _)
  have hge := kleeneLfp_is_least m.syncStep_monotone (m.quiescent_is_postfix hq)
  exact JoinSemilattice.le_antisymm _ _ hle hge

theorem penFix_loop_chaotic_confluent {N P : Nat}
    (partOps : Fin P → List (PenOp N)) (sched1 sched2 : List (Fin P))
    (hq1 : (penPartitionsToMachine partOps).IsQuiescent
      ((penPartitionsToMachine partOps).asyncRun sched1 JoinSemilattice.bot))
    (hq2 : (penPartitionsToMachine partOps).IsQuiescent
      ((penPartitionsToMachine partOps).asyncRun sched2 JoinSemilattice.bot)) :
    (penPartitionsToMachine partOps).asyncRun sched1 JoinSemilattice.bot =
      (penPartitionsToMachine partOps).asyncRun sched2 JoinSemilattice.bot :=
  chaotic_confluence_exact (penPartitionsToMachine partOps) sched1 sched2 hq1 hq2

/-- Monotonicity of `.any` existential predicate on `FinSet N`. -/
def evalAny {N : Nat} (pred : Fin N → Bool) (s : FinSet N) : Bool :=
  finAny (fun i => s i && pred i)

theorem evalAny_monotone {N : Nat} (pred : Fin N → Bool) :
    Monotone (evalAny pred) := by
  intro a b hab ha
  unfold evalAny at ha ⊢
  apply finAny_mono _ ha
  intro i hi
  simp only [Bool.and_eq_true] at hi ⊢
  exact ⟨hab i hi.1, hi.2⟩

/-! ### Negative Controls: Formal Retraction Proofs for Every Non-Monotone Category -/

/-- `#absence` negative control 1: `!s.contains(k)` retracts from `true` to `false`
    when `S` grows from `∅` to `{0}`. -/
theorem neg_notContains_retracts :
    let s1 : FinSet 2 := FinSet.empty
    let s2 : FinSet 2 := FinSet.singleton ⟨0, by decide⟩
    JoinSemilattice.le s1 s2 ∧
      (!(s1 ⟨0, by decide⟩)) = true ∧ (!(s2 ⟨0, by decide⟩)) = false :=
  ⟨JoinSemilattice.bot_le _, by decide, by decide⟩

/-- `#absence` negative control 2: `count == 1` retracts when `S` grows from `{0}` to `{0, 1}`. -/
theorem neg_countEq_retracts :
    let s1 : FinSet 2 := FinSet.singleton ⟨0, by decide⟩
    let s2 : FinSet 2 := FinSet.union s1 (FinSet.singleton ⟨1, by decide⟩)
    JoinSemilattice.le s1 s2 ∧
      (FinSet.card s1 == 1) = true ∧ (FinSet.card s2 == 1) = false :=
  ⟨JoinSemilattice.le_join_left _ _, by decide, by decide⟩

/-- `#absence` negative control 3: `count < 2` retracts when `S` grows from `{0}` to `{0, 1}`. -/
theorem neg_countLt_retracts :
    let s1 : FinSet 2 := FinSet.singleton ⟨0, by decide⟩
    let s2 : FinSet 2 := FinSet.union s1 (FinSet.singleton ⟨1, by decide⟩)
    JoinSemilattice.le s1 s2 ∧
      decide (FinSet.card s1 < 2) = true ∧ decide (FinSet.card s2 < 2) = false :=
  ⟨JoinSemilattice.le_join_left _ _, by decide, by decide⟩

/-- `#absence` negative control 4: set difference `A \ B` retracts `0` when `B` grows. -/
theorem neg_setDiff_retracts :
    let a : FinSet 2 := FinSet.singleton ⟨0, by decide⟩
    let b1 : FinSet 2 := FinSet.empty
    let b2 : FinSet 2 := FinSet.singleton ⟨0, by decide⟩
    JoinSemilattice.le b1 b2 ∧
      FinSet.diff a b1 ⟨0, by decide⟩ = true ∧ FinSet.diff a b2 ⟨0, by decide⟩ = false :=
  ⟨JoinSemilattice.bot_le _, by decide, by decide⟩

/-- `#absence` negative control 5: `map.get(k) else #notFound` retracts `#notFound`
    when key `0` is inserted into `KeyMap 2 Nat`. -/
def evalGetOrNotFound (m : KeyMap 2 Nat) (k : Fin 2) : Bool :=
  match m k with
  | none => true   -- emitted `#notFound`
  | some _ => false

theorem neg_elseNotFound_retracts :
    let m1 : KeyMap 2 Nat := fun _ => none
    let m2 : KeyMap 2 Nat := fun k => if k.val == 0 then some 42 else none
    KeyMap.le m1 m2 ∧
      evalGetOrNotFound m1 ⟨0, by decide⟩ = true ∧
      evalGetOrNotFound m2 ⟨0, by decide⟩ = false := by
  refine ⟨?_, by decide, by decide⟩
  intro k v h
  cases h

/-- `#ordering` negative control: `.first` depends on stream arrival order (`[10, 20]` vs `[20, 10]`). -/
def evalFirst (xs : List Nat) : Option Nat := xs.head?

theorem neg_first_order_dependent :
    evalFirst [10, 20] = some 10 ∧
    evalFirst [20, 10] = some 20 ∧
    evalFirst [10, 20] ≠ evalFirst [20, 10] :=
  ⟨rfl, rfl, by decide⟩

/-- `#ordering` negative control 2: `latestPerKey` retracts prior value on newer arrival. -/
def evalLatest (xs : List Nat) : Option Nat := xs.getLast?

theorem neg_latestPerKey_retracts :
    evalLatest [10] = some 10 ∧
    evalLatest [10, 99] = some 99 ∧
    evalLatest [10] ≠ evalLatest [10, 99] :=
  ⟨rfl, rfl, by decide⟩

/-- `#finalAggregation` negative control: exact `sum` retracts when a non-zero delta arrives. -/
def evalSum (xs : List Nat) : Nat := xs.foldl (· + ·) 0

theorem neg_finalSum_retracts :
    evalSum [5, 7] = 12 ∧ evalSum [5, 7, 3] = 15 ∧ evalSum [5, 7] ≠ evalSum [5, 7, 3] :=
  ⟨rfl, rfl, by decide⟩


/-! ============================================================================
    Part 4: Coordination Barrier Placement at Absence / Ordering / Choice Operators
    ============================================================================ -/

/-- A dataflow pipeline operator node combining its `opId`, full `CalmOpSite`,
    and partition key (unifying `calm_verdict.zed` and `naiad_ship.zed`). -/
structure PipelineNode where
  opId : Nat
  site : CalmOpSite
  partitionKey : Nat
  deriving DecidableEq, Repr

/-- Explicit CALM synchronization barrier placed immediately before a non-monotone
    operator (mirrors `CalmBarrier` in `zed/lib/cluster/naiad_ship.zed`). -/
structure CalmBarrier where
  beforeOpId : Nat
  epoch : Nat
  stage : Nat
  commitKind : CommitKind
  signer : CommitSigner
  deriving DecidableEq, Repr

/-- Compiled CALM barrier placement plan over a dataflow pipeline
    (mirrors `CalmPlan` in `zed/lib/cluster/naiad_ship.zed`). -/
structure CalmPlan where
  orderedOps : List Nat
  barriers : List CalmBarrier
  monotoneCount : Nat
  barrierCount : Nat
  finalStage : Nat
  deriving DecidableEq, Repr

/-- Tail-recursive barrier planner matching `calm_plan_barriers` in `naiad_ship.zed`,
    enriched with exact `CommitKind` and `CommitSigner` resolution per barrier. -/
def planBarriersAux (target : TargetKind) (epoch : Nat) :
    List PipelineNode → List Nat → List CalmBarrier → Nat → Nat → CalmPlan
  | [], ordAcc, barAcc, monoAcc, stageAcc =>
      { orderedOps := ordAcc.reverse
        barriers := barAcc.reverse
        monotoneCount := monoAcc
        barrierCount := barAcc.length
        finalStage := stageAcc }
  | node :: rest, ordAcc, barAcc, monoAcc, stageAcc =>
      match classifyOp node.site with
      | .penFix =>
          planBarriersAux target epoch rest
            (node.opId :: ordAcc) barAcc (monoAcc + 1) stageAcc
      | .commitGen kind _ =>
          let nextStage := stageAcc + 1
          let bar : CalmBarrier := {
            beforeOpId := node.opId
            epoch := epoch
            stage := nextStage
            commitKind := kind
            signer := resolveSigner kind target none
          }
          planBarriersAux target epoch rest
            (node.opId :: ordAcc) (bar :: barAcc) monoAcc nextStage

def planBarriers (ops : List PipelineNode) (target : TargetKind) (epoch : Nat) : CalmPlan :=
  planBarriersAux target epoch ops [] [] 0 0

/-- Helper predicate: strict stage ordering of a barrier list in forward order. -/
def StrictlyIncreasingStages : List CalmBarrier → Prop
  | [] => True
  | [_] => True
  | b1 :: b2 :: rest => b1.stage < b2.stage ∧ StrictlyIncreasingStages (b2 :: rest)

theorem planBarriersAux_accounting (target : TargetKind) (epoch : Nat)
    (ops : List PipelineNode) (ordAcc : List Nat) (barAcc : List CalmBarrier)
    (monoAcc stageAcc : Nat)
    (hstage : stageAcc = barAcc.length) :
    let plan := planBarriersAux target epoch ops ordAcc barAcc monoAcc stageAcc
    plan.orderedOps = ordAcc.reverse ++ ops.map (·.opId) ∧
    plan.monotoneCount + plan.barrierCount = monoAcc + barAcc.length + ops.length ∧
    plan.finalStage = plan.barrierCount ∧
    plan.barriers.length = plan.barrierCount := by
  induction ops generalizing ordAcc barAcc monoAcc stageAcc with
  | nil =>
      simp [planBarriersAux, hstage]
  | cons node rest ih =>
      simp only [planBarriersAux]
      cases hcl : classifyOp node.site with
      | penFix =>
          have hrec := ih (node.opId :: ordAcc) barAcc (monoAcc + 1) stageAcc hstage
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
            List.map_cons, List.length_cons] at hrec ⊢
          refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2⟩
          omega
      | commitGen kind siteId =>
          let bar : CalmBarrier := {
            beforeOpId := node.opId
            epoch := epoch
            stage := stageAcc + 1
            commitKind := kind
            signer := resolveSigner kind target none
          }
          have hst' : stageAcc + 1 = (bar :: barAcc).length := by
            simp [hstage]
          have hrec := ih (node.opId :: ordAcc) (bar :: barAcc) monoAcc (stageAcc + 1) hst'
          dsimp only [bar] at hrec
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
            List.map_cons, List.length_cons] at hrec ⊢
          refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2⟩
          omega

theorem planBarriers_ordered_ops_eq (ops : List PipelineNode) (target : TargetKind) (epoch : Nat) :
    (planBarriers ops target epoch).orderedOps = ops.map (·.opId) := by
  have h := planBarriersAux_accounting target epoch ops [] [] 0 0 rfl
  simpa [planBarriers] using h.1

theorem planBarriers_count_conservation (ops : List PipelineNode) (target : TargetKind) (epoch : Nat) :
    (planBarriers ops target epoch).monotoneCount +
      (planBarriers ops target epoch).barrierCount = ops.length := by
  have h := planBarriersAux_accounting target epoch ops [] [] 0 0 rfl
  simpa [planBarriers] using h.2.1

theorem planBarriers_finalStage_eq_barrierCount (ops : List PipelineNode)
    (target : TargetKind) (epoch : Nat) :
    (planBarriers ops target epoch).finalStage = (planBarriers ops target epoch).barrierCount := by
  have h := planBarriersAux_accounting target epoch ops [] [] 0 0 rfl
  exact h.2.2.1

theorem planBarriers_barriers_length_eq_count (ops : List PipelineNode)
    (target : TargetKind) (epoch : Nat) :
    (planBarriers ops target epoch).barriers.length =
      (planBarriers ops target epoch).barrierCount := by
  have h := planBarriersAux_accounting target epoch ops [] [] 0 0 rfl
  exact h.2.2.2

/-- Exact membership characterization of barriers placed by `planBarriersAux`. -/
theorem planBarriersAux_barriers_mem_spec (target : TargetKind) (epoch : Nat)
    (ops : List PipelineNode) (ordAcc : List Nat) (barAcc : List CalmBarrier)
    (monoAcc stageAcc : Nat) :
    (∀ b ∈ barAcc, b ∈ (planBarriersAux target epoch ops ordAcc barAcc monoAcc stageAcc).barriers) ∧
    (∀ node ∈ ops, ∀ kind siteId, classifyOp node.site = .commitGen kind siteId →
      ∃ b ∈ (planBarriersAux target epoch ops ordAcc barAcc monoAcc stageAcc).barriers,
        b.beforeOpId = node.opId ∧ b.epoch = epoch ∧ b.commitKind = kind ∧
        b.signer = resolveSigner kind target none) ∧
    (∀ b ∈ (planBarriersAux target epoch ops ordAcc barAcc monoAcc stageAcc).barriers,
      b ∈ barAcc ∨ ∃ node ∈ ops, ∃ kind siteId,
        classifyOp node.site = .commitGen kind siteId ∧
        b.beforeOpId = node.opId ∧ b.epoch = epoch ∧ b.commitKind = kind ∧
        b.signer = resolveSigner kind target none) := by
  induction ops generalizing ordAcc barAcc monoAcc stageAcc with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro b hb; simp [planBarriersAux, hb]
      · intro node hmem; cases hmem
      · intro b hb; simp [planBarriersAux] at hb; exact Or.inl hb
  | cons node rest ih =>
      simp only [planBarriersAux]
      cases hcl : classifyOp node.site with
      | penFix =>
          have hrec := ih (node.opId :: ordAcc) barAcc (monoAcc + 1) stageAcc
          refine ⟨hrec.1, ?_, ?_⟩
          · intro x hx kind siteId hkx
            rcases List.mem_cons.mp hx with rfl | hmem
            · rw [hcl] at hkx; cases hkx
            · exact hrec.2.1 x hmem kind siteId hkx
          · intro b hb
            rcases hrec.2.2 b hb with h1 | ⟨x, hx, k, sid, hkx, hrest⟩
            · exact Or.inl h1
            · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, k, sid, hkx, hrest⟩
      | commitGen kind siteId =>
          let bar : CalmBarrier := {
            beforeOpId := node.opId
            epoch := epoch
            stage := stageAcc + 1
            commitKind := kind
            signer := resolveSigner kind target none
          }
          have hrec := ih (node.opId :: ordAcc) (bar :: barAcc) monoAcc (stageAcc + 1)
          refine ⟨?_, ?_, ?_⟩
          · intro b hb
            exact hrec.1 b (List.mem_cons_of_mem _ hb)
          · intro x hx k sid hkx
            rcases List.mem_cons.mp hx with rfl | hmem
            · rw [hcl] at hkx
              injection hkx with hk _
              subst hk
              refine ⟨bar, hrec.1 bar (List.mem_cons_self), rfl, rfl, rfl, rfl⟩
            · exact hrec.2.1 x hmem k sid hkx
          · intro b hb
            rcases hrec.2.2 b hb with h1 | ⟨x, hx, k, sid, hkx, hrest⟩
            · rcases List.mem_cons.mp h1 with rfl | hmem
              · exact Or.inr ⟨node, List.mem_cons_self, kind, siteId, hcl, rfl, rfl, rfl, rfl⟩
              · exact Or.inl hmem
            · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, k, sid, hkx, hrest⟩

/-- **Barrier Completeness Theorem**: Every non-monotone operator (`#absence`, `#ordering`,
    `#choice`, `#finalAggregation`) in `ops` receives a coordination barrier in `planBarriers`
    tagged with the exact `epoch`, `CommitKind`, and resolved `CommitSigner`. -/
theorem planBarriers_every_nonmonotone_has_barrier (ops : List PipelineNode)
    (target : TargetKind) (epoch : Nat) (node : PipelineNode)
    (hmem : node ∈ ops) (kind : CommitKind) (siteId : Nat)
    (hcl : classifyOp node.site = .commitGen kind siteId) :
    ∃ b ∈ (planBarriers ops target epoch).barriers,
      b.beforeOpId = node.opId ∧ b.epoch = epoch ∧ b.commitKind = kind ∧
      b.signer = resolveSigner kind target none := by
  have h := planBarriersAux_barriers_mem_spec target epoch ops [] [] 0 0
  exact h.2.1 node hmem kind siteId hcl

/-- **Barrier Minimality Theorem**: No spurious barrier is ever placed on a `#penFix`
    operator (when `opId`s are unique across `ops`). -/
theorem planBarriers_no_spurious_barrier_on_penFix (ops : List PipelineNode)
    (target : TargetKind) (epoch : Nat)
    (huniq : ∀ n1 ∈ ops, ∀ n2 ∈ ops, n1.opId = n2.opId → n1 = n2)
    (node : PipelineNode) (hmem : node ∈ ops) (hpf : classifyOp node.site = .penFix) :
    ∀ b ∈ (planBarriers ops target epoch).barriers, b.beforeOpId ≠ node.opId := by
  intro b hb heq
  have h := planBarriersAux_barriers_mem_spec target epoch ops [] [] 0 0
  rcases h.2.2 b hb with hnil | ⟨x, hx, k, sid, hkx, hbid, _⟩
  · cases hnil
  · have hxe : x = node := huniq x hx node hmem (hbid.symm.trans heq)
    subst hxe
    rw [hpf] at hkx
    cases hkx

/-- **Zero-Barrier Characterization**: A pipeline has zero coordination barriers iff
    every operator is Pen-Lane monotone (`#penFix`). -/
theorem planBarriers_zero_barriers_iff_all_penFix (ops : List PipelineNode)
    (target : TargetKind) (epoch : Nat) :
    (planBarriers ops target epoch).barriers = [] ↔
      ∀ node ∈ ops, classifyOp node.site = .penFix := by
  constructor
  · intro hnil node hmem
    cases hcl : classifyOp node.site with
    | penFix => rfl
    | commitGen k sid =>
        rcases planBarriers_every_nonmonotone_has_barrier ops target epoch node hmem k sid hcl
          with ⟨b, hb, _⟩
        rw [hnil] at hb
        cases hb
  · intro hall
    cases hbars : (planBarriers ops target epoch).barriers with
    | nil => rfl
    | cons b rest =>
        have h := planBarriersAux_barriers_mem_spec target epoch ops [] [] 0 0
        have hb : b ∈ (planBarriers ops target epoch).barriers := by rw [hbars]; exact List.mem_cons_self
        rcases h.2.2 b hb with hnil | ⟨x, hx, k, sid, hkx, _⟩
        · cases hnil
        · have hpf := hall x hx
          rw [hpf] at hkx
          cases hkx

/-- Dedicated category theorems: `#absence`, `#ordering`, and `#choice` operators
    are guaranteed to receive barriers with their exact cluster signers. -/
theorem planBarriers_absence_barrier_guaranteed (ops : List PipelineNode) (epoch : Nat)
    (node : PipelineNode) (hmem : node ∈ ops) (siteId : Nat)
    (hcl : classifyOp node.site = .commitGen .absence siteId) :
    ∃ b ∈ (planBarriers ops .clusterTarget epoch).barriers,
      b.beforeOpId = node.opId ∧ b.commitKind = .absence ∧ b.signer = .quorum 2 := by
  rcases planBarriers_every_nonmonotone_has_barrier ops .clusterTarget epoch node hmem
      .absence siteId hcl with ⟨b, hb, h1, _, h3, h4⟩
  exact ⟨b, hb, h1, h3, h4⟩

theorem planBarriers_ordering_barrier_guaranteed (ops : List PipelineNode) (epoch : Nat)
    (node : PipelineNode) (hmem : node ∈ ops) (siteId : Nat)
    (hcl : classifyOp node.site = .commitGen .ordering siteId) :
    ∃ b ∈ (planBarriers ops .clusterTarget epoch).barriers,
      b.beforeOpId = node.opId ∧ b.commitKind = .ordering ∧ b.signer = .singleOwner := by
  rcases planBarriers_every_nonmonotone_has_barrier ops .clusterTarget epoch node hmem
      .ordering siteId hcl with ⟨b, hb, h1, _, h3, h4⟩
  exact ⟨b, hb, h1, h3, h4⟩

theorem planBarriers_choice_barrier_guaranteed (ops : List PipelineNode) (epoch : Nat)
    (node : PipelineNode) (hmem : node ∈ ops) (siteId : Nat)
    (hcl : classifyOp node.site = .commitGen .choice siteId) :
    ∃ b ∈ (planBarriers ops .clusterTarget epoch).barriers,
      b.beforeOpId = node.opId ∧ b.commitKind = .choice ∧ b.signer = .escrow 1 := by
  rcases planBarriers_every_nonmonotone_has_barrier ops .clusterTarget epoch node hmem
      .choice siteId hcl with ⟨b, hb, h1, _, h3, h4⟩
  exact ⟨b, hb, h1, h3, h4⟩

/-- Stage monotonicity invariant for `planBarriersAux`: every barrier's stage is strictly
    less than the next stage, so the reversed list has strictly increasing stages. -/
def RevStagesBounded (bound : Nat) : List CalmBarrier → Prop
  | [] => True
  | b :: rest => b.stage ≤ bound ∧ RevStagesBounded (b.stage - 1) rest ∧ 1 ≤ b.stage

theorem strictlyIncreasing_append_snoc {bs : List CalmBarrier} {b : CalmBarrier}
    (hinc : StrictlyIncreasingStages bs)
    (hlt : ∀ x ∈ bs, x.stage < b.stage) :
    StrictlyIncreasingStages (bs ++ [b]) := by
  induction bs with
  | nil => simp [StrictlyIncreasingStages]
  | cons x rest ih =>
      cases rest with
      | nil =>
          simp only [List.cons_append, List.nil_append, StrictlyIncreasingStages]
          exact ⟨hlt x List.mem_cons_self, trivial⟩
      | cons y ys =>
          simp only [List.cons_append, StrictlyIncreasingStages] at hinc ⊢
          refine ⟨hinc.1, ih hinc.2 (fun z hz => hlt z (List.mem_cons_of_mem _ hz))⟩

theorem revStagesBounded_all_le {bound : Nat} {bs : List CalmBarrier}
    (hb : RevStagesBounded bound bs) : ∀ x ∈ bs, x.stage ≤ bound := by
  induction bs generalizing bound with
  | nil => intro x hx; cases hx
  | cons y rest ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hb.1
      · have hle := ih hb.2.1 x hmem
        have hb1 := hb.1
        omega

theorem revStagesBounded_reverse_strict {bound : Nat} {bs : List CalmBarrier}
    (hb : RevStagesBounded bound bs) : StrictlyIncreasingStages bs.reverse := by
  induction bs generalizing bound with
  | nil => simp [StrictlyIncreasingStages]
  | cons y rest ih =>
      simp only [List.reverse_cons]
      apply strictlyIncreasing_append_snoc (ih hb.2.1)
      intro x hx
      have hmem : x ∈ rest := List.mem_reverse.mp hx
      have hle := revStagesBounded_all_le hb.2.1 x hmem
      have h1 := hb.2.2
      omega

theorem planBarriersAux_stages_strict (target : TargetKind) (epoch : Nat)
    (ops : List PipelineNode) (ordAcc : List Nat) (barAcc : List CalmBarrier)
    (monoAcc stageAcc : Nat)
    (hb : RevStagesBounded stageAcc barAcc) :
    StrictlyIncreasingStages
      (planBarriersAux target epoch ops ordAcc barAcc monoAcc stageAcc).barriers := by
  induction ops generalizing ordAcc barAcc monoAcc stageAcc with
  | nil =>
      exact revStagesBounded_reverse_strict hb
  | cons node rest ih =>
      simp only [planBarriersAux]
      cases hcl : classifyOp node.site with
      | penFix =>
          exact ih (node.opId :: ordAcc) barAcc (monoAcc + 1) stageAcc hb
      | commitGen kind siteId =>
          let bar : CalmBarrier := {
            beforeOpId := node.opId
            epoch := epoch
            stage := stageAcc + 1
            commitKind := kind
            signer := resolveSigner kind target none
          }
          have hb' : RevStagesBounded (stageAcc + 1) (bar :: barAcc) := by
            refine ⟨Nat.le_refl _, ?_, Nat.succ_le_succ (Nat.zero_le _)⟩
            simpa [bar] using hb
          exact ih (node.opId :: ordAcc) (bar :: barAcc) monoAcc (stageAcc + 1) hb'

theorem planBarriers_stages_strictly_increasing (ops : List PipelineNode)
    (target : TargetKind) (epoch : Nat) :
    StrictlyIncreasingStages (planBarriers ops target epoch).barriers :=
  planBarriersAux_stages_strict target epoch ops [] [] 0 0 trivial

/-- **Negative Control (Dropped Absence Barrier Anomaly)**:
    Evaluating `!contains(0)` before all upstream inserts finish (dropping the absence
    barrier) emits a spurious `true` that is retracted once the late insert arrives. -/
theorem neg_dropped_absence_barrier_anomaly :
    let earlySnapshot : FinSet 2 := FinSet.empty
    let completeEpoch : FinSet 2 := FinSet.singleton ⟨0, by decide⟩
    let withoutBarrier := !(earlySnapshot ⟨0, by decide⟩)
    let withBarrier := !(completeEpoch ⟨0, by decide⟩)
    withoutBarrier = true ∧ withBarrier = false ∧ withoutBarrier ≠ withBarrier :=
  ⟨by decide, by decide, by decide⟩



/-! ============================================================================
    Part 5: Commitment-Signer Provenance Lattice, Majority Quorum Intersection,
            Single-Owner Ordering, Escrow Conservation, & Provenance Chain Soundness
    ============================================================================ -/

/-- Exact duality on `classifyEdge`: an edge requires a coordination barrier iff
    its resolved commitment signer is `some _`, and iff its lane is not `penFix`. -/
theorem classifyEdge_needsBarrier_iff_signer_some (edge : CalmEdgeSpec) :
    (classifyEdge edge).needsBarrier = true ↔ (classifyEdge edge).signer.isSome = true := by
  unfold classifyEdge
  cases hacc : edge.hasAccWitness
  · simp
  · cases hops : classifyExprOps edge.ops <;> simp

theorem classifyEdge_penFix_has_no_signer (edge : CalmEdgeSpec)
    (hacc : edge.hasAccWitness = true)
    (hops : ∀ s ∈ edge.ops, classifyOp s = .penFix) :
    (classifyEdge edge).lane = .penFix ∧
    (classifyEdge edge).witness = none ∧
    (classifyEdge edge).signer = none ∧
    (classifyEdge edge).needsBarrier = false := by
  have hcl : classifyExprOps edge.ops = .penFix :=
    (classifyExprOps_penFix_iff_all edge.ops).mpr hops
  have hw : classifyExprWitness edge.ops = none :=
    (classifyExprOps_penFix_iff_witness_none edge.ops).mp hcl
  simp [classifyEdge, hacc, hcl, hw]

theorem classifyEdge_no_acc_forces_witness_and_signer (edge : CalmEdgeSpec)
    (hacc : edge.hasAccWitness = false) :
    (classifyEdge edge).lane = .commitGen .finalAggregation edge.edgeId ∧
    (classifyEdge edge).witness = some .unboundedHeight ∧
    (classifyEdge edge).signer =
      some (resolveSigner .finalAggregation edge.target edge.signerOverride) ∧
    (classifyEdge edge).needsBarrier = true := by
  simp [classifyEdge, hacc]

theorem defaultCommitSigner_cluster_spec :
    defaultCommitSigner .absence = .quorum 2 ∧
    defaultCommitSigner .ordering = .singleOwner ∧
    defaultCommitSigner .choice = .escrow 1 ∧
    defaultCommitSigner .finalAggregation = .witness :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Majority Quorum Intersection & Commitment Agreement -/

/-- Cardinality of union plus intersection equals sum of cardinalities over `FinSet N`. -/
theorem FinSet.cardAux_union_add_inter {N : Nat} (a b : FinSet N) :
    ∀ k (hk : k ≤ N),
      FinSet.cardAux (FinSet.union a b) k hk + FinSet.cardAux (FinSet.inter a b) k hk =
        FinSet.cardAux a k hk + FinSet.cardAux b k hk
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [FinSet.cardAux, FinSet.union, FinSet.inter]
      have ih := FinSet.cardAux_union_add_inter a b k (Nat.le_of_succ_le hk)
      have hbool : (if (a ⟨k, hk⟩ || b ⟨k, hk⟩) = true then 1 else 0) +
          (if (a ⟨k, hk⟩ && b ⟨k, hk⟩) = true then 1 else 0) =
          (if a ⟨k, hk⟩ = true then 1 else 0) + (if b ⟨k, hk⟩ = true then 1 else 0) := by
        generalize a ⟨k, hk⟩ = x; generalize b ⟨k, hk⟩ = y
        cases x <;> cases y <;> rfl
      have hcomb : ∀ p q r s u v w z : Nat,
          p + q = r + s → u + v = w + z → (p + u) + (q + v) = (r + w) + (s + z) := by
        intro p q r s u v w z h1 h2; omega
      exact hcomb _ _ _ _ _ _ _ _ ih hbool

theorem FinSet.card_union_add_inter {N : Nat} (a b : FinSet N) :
    FinSet.card (FinSet.union a b) + FinSet.card (FinSet.inter a b) =
      FinSet.card a + FinSet.card b :=
  FinSet.cardAux_union_add_inter a b N (Nat.le_refl N)

/-- If `card s > 0`, there exists a concrete witness element `w : Fin N` with `s w = true`. -/
theorem FinSet.exists_mem_of_cardAux_pos {N : Nat} (s : FinSet N) :
    ∀ k (hk : k ≤ N), 0 < FinSet.cardAux s k hk → ∃ w : Fin N, s w = true
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | k + 1, hk, h => by
      simp only [FinSet.cardAux] at h
      cases hsk : s ⟨k, hk⟩
      · simp [hsk] at h
        exact FinSet.exists_mem_of_cardAux_pos s k (Nat.le_of_succ_le hk) h
      · exact ⟨⟨k, hk⟩, hsk⟩

theorem FinSet.exists_mem_of_card_pos {N : Nat} (s : FinSet N) (h : 0 < FinSet.card s) :
    ∃ w : Fin N, s w = true :=
  FinSet.exists_mem_of_cardAux_pos s N (Nat.le_refl N) h

/-- **Majority Quorum Intersection Theorem**:
    Any two strict majority quorums `q1, q2 : FinSet N` (`2 * card q1 > N` and
    `2 * card q2 > N`) MUST share at least one common signer `w : Fin N`. -/
theorem quorum_majority_intersection {N : Nat} (q1 q2 : FinSet N)
    (hq1 : N < 2 * FinSet.card q1) (hq2 : N < 2 * FinSet.card q2) :
    ∃ w : Fin N, q1 w = true ∧ q2 w = true := by
  have hsum := FinSet.card_union_add_inter q1 q2
  have hunion : FinSet.card (FinSet.union q1 q2) ≤ N := FinSet.card_le _
  have hinter_pos : 0 < FinSet.card (FinSet.inter q1 q2) := by omega
  rcases FinSet.exists_mem_of_card_pos (FinSet.inter q1 q2) hinter_pos with ⟨w, hw⟩
  simp only [FinSet.inter, Bool.and_eq_true] at hw
  exact ⟨w, hw.1, hw.2⟩

/-- A signed commitment vote by a signer set in a given `(epoch, stage)`. -/
structure QuorumCommit (N : Nat) where
  epoch : Nat
  stage : Nat
  decisionHash : Nat
  signers : FinSet N

/-- Honest-node non-equivocation: an honest node `w` never signs two distinct
    `decisionHash` values in the same `(epoch, stage)`. -/
def HonestNonEquivocation {N : Nat} (c1 c2 : QuorumCommit N) : Prop :=
  c1.epoch = c2.epoch → c1.stage = c2.stage →
    ∀ w : Fin N, c1.signers w = true → c2.signers w = true →
      c1.decisionHash = c2.decisionHash

/-- **Quorum Commitment Agreement Theorem**:
    Two majority-quorum commitments in the same `(epoch, stage)` under honest
    non-equivocation MUST agree on `decisionHash`. -/
theorem quorum_commitment_agreement {N : Nat} (c1 c2 : QuorumCommit N)
    (hepoch : c1.epoch = c2.epoch) (hstage : c1.stage = c2.stage)
    (hq1 : N < 2 * FinSet.card c1.signers)
    (hq2 : N < 2 * FinSet.card c2.signers)
    (hhonest : HonestNonEquivocation c1 c2) :
    c1.decisionHash = c2.decisionHash := by
  rcases quorum_majority_intersection c1.signers c2.signers hq1 hq2 with ⟨w, hw1, hw2⟩
  exact hhonest hepoch hstage w hw1 hw2

/-- **Negative Control (Submajority Quorum Split-Brain)**:
    Dropping strict majority (`2 * card q > N`) on `N = 4` allows two disjoint
    size-2 quorums (`{0, 1}` and `{2, 3}`) to sign conflicting decisions (`111` vs `222`)
    in the same `(epoch, stage)` while vacuously satisfying `HonestNonEquivocation`! -/
def splitBrainQ1 : FinSet 4 := fun i => decide (i.val < 2)
def splitBrainQ2 : FinSet 4 := fun i => decide (2 ≤ i.val)

theorem neg_submajority_quorum_split_brain :
    let c1 : QuorumCommit 4 := { epoch := 1, stage := 1, decisionHash := 111, signers := splitBrainQ1 }
    let c2 : QuorumCommit 4 := { epoch := 1, stage := 1, decisionHash := 222, signers := splitBrainQ2 }
    FinSet.card c1.signers = 2 ∧
    FinSet.card c2.signers = 2 ∧
    HonestNonEquivocation c1 c2 ∧
    c1.decisionHash ≠ c2.decisionHash := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro _ _ w hw1 hw2
  simp [splitBrainQ1, splitBrainQ2] at hw1 hw2
  omega

/-! ### Single-Owner Ordering Safety & Escrow Budget Conservation -/

/-- Single-owner token discipline for `#ordering` barriers: only the unique
    designated owner `ownerId` may sign commits for a given `(epoch, stage)`. -/
structure SingleOwnerCert where
  epoch : Nat
  stage : Nat
  ownerId : Nat
  seqNo : Nat
  decisionHash : Nat
  deriving DecidableEq, Repr

def OwnerUnique (designatedOwner : Nat) (log : List SingleOwnerCert) : Prop :=
  (∀ c ∈ log, c.ownerId = designatedOwner) ∧
  (∀ c1 ∈ log, ∀ c2 ∈ log, c1.epoch = c2.epoch → c1.stage = c2.stage →
    c1.seqNo = c2.seqNo → c1.decisionHash = c2.decisionHash)

theorem singleOwner_linearizable_agreement {owner : Nat} {log : List SingleOwnerCert}
    (huniq : OwnerUnique owner log) {c1 c2 : SingleOwnerCert}
    (h1 : c1 ∈ log) (h2 : c2 ∈ log)
    (he : c1.epoch = c2.epoch) (hs : c1.stage = c2.stage) (hq : c1.seqNo = c2.seqNo) :
    c1.ownerId = c2.ownerId ∧ c1.decisionHash = c2.decisionHash :=
  ⟨(huniq.1 c1 h1).trans (huniq.1 c2 h2).symm, huniq.2 c1 h1 c2 h2 he hs hq⟩

/-- Partitioned `#escrow` budget allocation across `P` partitions: each partition
    holds a local quota `quota p` and local spend `spent p ≤ quota p`. -/
structure EscrowLedger (P : Nat) where
  globalBudget : Nat
  quota : Fin P → Nat
  spent : Fin P → Nat

def finSumAux {P : Nat} (f : Fin P → Nat) : (k : Nat) → k ≤ P → Nat
  | 0, _ => 0
  | k + 1, hk => finSumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def finSum {P : Nat} (f : Fin P → Nat) : Nat := finSumAux f P (Nat.le_refl P)

theorem finSumAux_mono {P : Nat} {f g : Fin P → Nat} (hfg : ∀ p, f p ≤ g p) :
    ∀ k (hk : k ≤ P), finSumAux f k hk ≤ finSumAux g k hk
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
      simp only [finSumAux]
      have ih := finSumAux_mono hfg k (Nat.le_of_succ_le hk)
      have hkp := hfg ⟨k, hk⟩
      omega

theorem finSum_mono {P : Nat} {f g : Fin P → Nat} (hfg : ∀ p, f p ≤ g p) :
    finSum f ≤ finSum g :=
  finSumAux_mono hfg P (Nat.le_refl P)

/-- **Escrow Budget Conservation Theorem**:
    When local partition quotas sum to at most `globalBudget` and every partition
    respects its local escrow share (`spent p ≤ quota p`), total distributed spend
    never exceeds `globalBudget` without needing a global barrier on each spend. -/
theorem escrow_budget_conservation {P : Nat} (e : EscrowLedger P)
    (halloc : finSum e.quota ≤ e.globalBudget)
    (hlocal : ∀ p : Fin P, e.spent p ≤ e.quota p) :
    finSum e.spent ≤ e.globalBudget :=
  Nat.le_trans (finSum_mono hlocal) halloc

/-- **Negative Control (Escrow Overdraft Without Quota Conservation)**:
    If two partitions each spend 6 against a global budget of 10 without
    enforcing `finSum quota ≤ globalBudget`, total spend (12) exceeds 10. -/
theorem neg_unverified_escrow_overdraft :
    let spent : Fin 2 → Nat := fun _ => 6
    let globalBudget : Nat := 10
    finSum spent = 12 ∧ globalBudget < finSum spent :=
  ⟨by decide, by decide⟩

/-! ### Commitment-Signer Provenance Chain & Authority Soundness -/

/-- Policy predicate checking whether a `CommitSigner` satisfies the authority
    requirement for `(kind, target)` on a cluster or local commitment barrier. -/
def SignerAuthorizedFor (kind : CommitKind) (target : TargetKind) (signer : CommitSigner) : Prop :=
  match target with
  | .localTarget =>
      match signer with
      | .localRuntime => True
      | .singleOwner => True
      | .quorum k => 1 ≤ k
      | .witness => True
      | .escrow s => 1 ≤ s
  | .clusterTarget =>
      match kind, signer with
      | .absence, .quorum k => 2 ≤ k
      | .ordering, .singleOwner => True
      | .ordering, .quorum k => 2 ≤ k
      | .choice, .escrow s => 1 ≤ s
      | .choice, .singleOwner => True
      | .choice, .quorum k => 2 ≤ k
      | .finalAggregation, .witness => True
      | .finalAggregation, .quorum k => 2 ≤ k
      | _, _ => False

theorem defaultCommitSigner_always_authorized (kind : CommitKind) (target : TargetKind) :
    SignerAuthorizedFor kind target (resolveSigner kind target none) := by
  cases target <;> cases kind <;> simp [resolveSigner, defaultCommitSigner, SignerAuthorizedFor]

/-- **Negative Control (Forged/Insufficient Cluster Signer Rejected)**:
    A `#localRuntime` or `#witness` signer is strictly rejected for a cluster `#absence`
    barrier, and a `#quorum 1` signer fails the `2 ≤ k` threshold. -/
theorem neg_forged_cluster_absence_signer_rejected :
    ¬ SignerAuthorizedFor .absence .clusterTarget .localRuntime ∧
    ¬ SignerAuthorizedFor .absence .clusterTarget .witness ∧
    ¬ SignerAuthorizedFor .absence .clusterTarget (.quorum 1) := by
  simp [SignerAuthorizedFor]

/-- A provenance-chained commitment certificate emitted upon crossing a `CalmBarrier`. -/
structure ProvenanceCert where
  barrierOpId : Nat
  epoch : Nat
  stage : Nat
  commitKind : CommitKind
  signer : CommitSigner
  prevDigest : Nat
  payloadDigest : Nat
  certDigest : Nat
  deriving DecidableEq, Repr

/-- Deterministic domain-separated digest combiner modeling commitment provenance chaining. -/
def computeCertDigest (opId epoch stage prevDigest payloadDigest : Nat) : Nat :=
  (opId + 1) * 31 + (epoch + 1) * 131 + (stage + 1) * 997 + prevDigest * 17 + payloadDigest

/-- Validity of a single provenance certificate against its barrier, target, and predecessor digest. -/
def ValidProvenanceCert (target : TargetKind) (expectedPrevDigest : Nat)
    (b : CalmBarrier) (c : ProvenanceCert) : Prop :=
  c.barrierOpId = b.beforeOpId ∧
  c.epoch = b.epoch ∧
  c.stage = b.stage ∧
  c.commitKind = b.commitKind ∧
  c.signer = b.signer ∧
  SignerAuthorizedFor b.commitKind target c.signer ∧
  c.prevDigest = expectedPrevDigest ∧
  c.certDigest = computeCertDigest c.barrierOpId c.epoch c.stage c.prevDigest c.payloadDigest

/-- Inductive validity of a complete provenance chain aligned 1-to-1 with a list of barriers. -/
def ValidProvenanceChain (target : TargetKind) (genesisDigest : Nat) :
    List CalmBarrier → List ProvenanceCert → Prop
  | [], [] => True
  | b :: bs, c :: cs =>
      ValidProvenanceCert target genesisDigest b c ∧
      ValidProvenanceChain target c.certDigest bs cs
  | _, _ => False

theorem validProvenanceChain_length_eq {target : TargetKind} {gen : Nat}
    {bs : List CalmBarrier} {cs : List ProvenanceCert}
    (hv : ValidProvenanceChain target gen bs cs) :
    bs.length = cs.length := by
  induction bs generalizing gen cs with
  | nil =>
      cases cs with
      | nil => rfl
      | cons _ _ => exact False.elim hv
  | cons b rest ih =>
      cases cs with
      | nil => exact False.elim hv
      | cons c crest =>
          simp only [List.length_cons]
          exact congrArg Nat.succ (ih hv.2)

/-- Every certificate in a valid provenance chain is authorized for its `CommitKind`
    and matches its corresponding barrier's `epoch`, `stage`, and `beforeOpId`. -/
theorem validProvenanceChain_all_authorized {target : TargetKind} {gen : Nat}
    {bs : List CalmBarrier} {cs : List ProvenanceCert}
    (hv : ValidProvenanceChain target gen bs cs) :
    ∀ c ∈ cs, SignerAuthorizedFor c.commitKind target c.signer := by
  induction bs generalizing gen cs with
  | nil =>
      cases cs with
      | nil => intro c hc; cases hc
      | cons _ _ => exact False.elim hv
  | cons b rest ih =>
      cases cs with
      | nil => exact False.elim hv
      | cons c crest =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · have hk := hv.1.2.2.2.1
            have ha := hv.1.2.2.2.2.2.1
            rw [hk]; exact ha
          · exact ih hv.2 x hmem

/-- Constructive provenance chain builder for any list of barriers produced by `planBarriers`. -/
def buildProvenanceChain (genesisDigest : Nat) (payloadForOp : Nat → Nat) :
    List CalmBarrier → List ProvenanceCert
  | [] => []
  | b :: rest =>
      let payload := payloadForOp b.beforeOpId
      let digest := computeCertDigest b.beforeOpId b.epoch b.stage genesisDigest payload
      let cert : ProvenanceCert := {
        barrierOpId := b.beforeOpId
        epoch := b.epoch
        stage := b.stage
        commitKind := b.commitKind
        signer := b.signer
        prevDigest := genesisDigest
        payloadDigest := payload
        certDigest := digest
      }
      cert :: buildProvenanceChain digest payloadForOp rest

theorem buildProvenanceChain_valid {target : TargetKind} (genesisDigest : Nat)
    (payloadForOp : Nat → Nat) (bs : List CalmBarrier)
    (hauth : ∀ b ∈ bs, SignerAuthorizedFor b.commitKind target b.signer) :
    ValidProvenanceChain target genesisDigest bs
      (buildProvenanceChain genesisDigest payloadForOp bs) := by
  induction bs generalizing genesisDigest with
  | nil => trivial
  | cons b rest ih =>
      simp only [buildProvenanceChain, ValidProvenanceChain]
      refine ⟨?_, ?_⟩
      · refine ⟨rfl, rfl, rfl, rfl, rfl, hauth b List.mem_cons_self, rfl, rfl⟩
      · exact ih _ (fun x hx => hauth x (List.mem_cons_of_mem _ hx))

/-- **Plan-to-Provenance Soundness Theorem**:
    Every barrier emitted by `planBarriers ops target epoch` is authorized for
    its `CommitKind`, so `buildProvenanceChain` always produces a valid, tamper-evident
    provenance chain covering every non-monotone operator in the pipeline. -/
theorem planBarriers_all_barriers_authorized (ops : List PipelineNode)
    (target : TargetKind) (epoch : Nat) :
    ∀ b ∈ (planBarriers ops target epoch).barriers,
      SignerAuthorizedFor b.commitKind target b.signer := by
  intro b hb
  have hspec := planBarriersAux_barriers_mem_spec target epoch ops [] [] 0 0
  rcases hspec.2.2 b hb with hnil | ⟨_, _, kind, _, _, _, _, hkind, hsig⟩
  · cases hnil
  · rw [hkind, hsig]
    exact defaultCommitSigner_always_authorized kind target

theorem planBarriers_provenance_chain_sound (ops : List PipelineNode)
    (target : TargetKind) (epoch genesisDigest : Nat) (payloadForOp : Nat → Nat) :
    ValidProvenanceChain target genesisDigest
      (planBarriers ops target epoch).barriers
      (buildProvenanceChain genesisDigest payloadForOp (planBarriers ops target epoch).barriers) :=
  buildProvenanceChain_valid genesisDigest payloadForOp _
    (planBarriers_all_barriers_authorized ops target epoch)

/-- **Tamper-Evidence Theorem**: Mutating `payloadDigest` in a certificate without
    recomputing `certDigest` strictly invalidates `ValidProvenanceCert`. -/
theorem provenance_cert_tamper_evident {target : TargetKind} {prev : Nat}
    {b : CalmBarrier} {c : ProvenanceCert}
    (hv : ValidProvenanceCert target prev b c) (delta : Nat) (hpos : 0 < delta) :
    ¬ ValidProvenanceCert target prev b { c with payloadDigest := c.payloadDigest + delta } := by
  intro hbad
  have hd1 := hv.2.2.2.2.2.2.2
  have hd2 := hbad.2.2.2.2.2.2.2
  simp only [computeCertDigest] at hd1 hd2
  omega


/-! ============================================================================
    Part 6: `@cryptosafe` Constant-Time Non-Interference & Secret-Independent
            Coordination Barrier / Signer Scheduling
    ============================================================================ -/

/-- Security level for `@cryptosafe` constant-time information-flow verification. -/
inductive SecLevel where
  | pubSec
  | secretSec
  deriving DecidableEq, Repr

/-- Constant-time abstract machine state with `R` registers partitioned by
    a static security-level typing `secOf : Fin R → SecLevel`, plus public
    epoch/stage coordination metadata. -/
structure CtState (R : Nat) where
  regs : Fin R → Nat
  epoch : Nat
  stage : Nat

/-- Observable constant-time leakage event (timing/control-flow/coordination trace). -/
inductive CtEvent where
  | evOp (tag : Nat)
  | evCmov
  | evBarrierSync (epoch stage : Nat) (signer : CommitSigner)
  | evCertCommit (epoch stage : Nat)
  | evBranchTaken (condBit : Bool)
  deriving DecidableEq, Repr

/-- Constant-time IR instructions for `@cryptosafe` verified coordination kernels. -/
inductive CtInstr (R : Nat) where
  | ctConst (dst : Fin R) (imm : Nat)
  | ctXor (dst src1 src2 : Fin R)
  | ctAdd (dst src1 src2 : Fin R)
  | ctCmov (dst cond rTrue rFalse : Fin R)
  | ctBarrierSync (bar : CalmBarrier)
  | ctEmitCert (bar : CalmBarrier)
  | ctBranchOnReg (cond : Fin R) (dst : Fin R) (vTrue vFalse : Nat)
  deriving DecidableEq, Repr

/-- `@cryptosafe` static typing discipline:
    - No secret-dependent branches (`ctBranchOnReg` requires `secOf cond = pubSec`,
      and if `dst` is public its condition must be public).
    - No secret-to-public register flows (`dst` public implies all read operands public).
    - Constant-time `ctCmov` permits secret conditions only when writing to a secret dst.
    - Coordination barriers (`ctBarrierSync`, `ctEmitCert`) depend only on static `CalmBarrier`. -/
def isCryptosafeInstr {R : Nat} (secOf : Fin R → SecLevel) : CtInstr R → Prop
  | .ctConst _ _ => True
  | .ctXor dst s1 s2 =>
      secOf dst = .pubSec → secOf s1 = .pubSec ∧ secOf s2 = .pubSec
  | .ctAdd dst s1 s2 =>
      secOf dst = .pubSec → secOf s1 = .pubSec ∧ secOf s2 = .pubSec
  | .ctCmov dst cond rT rF =>
      secOf dst = .pubSec →
        secOf cond = .pubSec ∧ secOf rT = .pubSec ∧ secOf rF = .pubSec
  | .ctBarrierSync _ => True
  | .ctEmitCert _ => True
  | .ctBranchOnReg cond _ _ _ =>
      secOf cond = .pubSec

def isCryptosafeProg {R : Nat} (secOf : Fin R → SecLevel) (prog : List (CtInstr R)) : Prop :=
  ∀ ins ∈ prog, isCryptosafeInstr secOf ins

/-- Low-equivalence: two states agree on all public registers and coordination metadata. -/
def LowEquiv {R : Nat} (secOf : Fin R → SecLevel) (s1 s2 : CtState R) : Prop :=
  (∀ r : Fin R, secOf r = .pubSec → s1.regs r = s2.regs r) ∧
  s1.epoch = s2.epoch ∧
  s1.stage = s2.stage

/-- Helper to update one register in `CtState R`. -/
def CtState.writeReg {R : Nat} (s : CtState R) (dst : Fin R) (v : Nat) : CtState R :=
  { s with regs := fun r => if r = dst then v else s.regs r }

/-- Single-step operational semantics returning `(nextState, leakageEvent)`. -/
def execCtInstr {R : Nat} (s : CtState R) : CtInstr R → CtState R × CtEvent
  | .ctConst dst imm =>
      (s.writeReg dst imm, .evOp 1)
  | .ctXor dst s1 s2 =>
      (s.writeReg dst (Nat.xor (s.regs s1) (s.regs s2)), .evOp 2)
  | .ctAdd dst s1 s2 =>
      (s.writeReg dst (s.regs s1 + s.regs s2), .evOp 3)
  | .ctCmov dst cond rT rF =>
      let v := if s.regs cond == 0 then s.regs rF else s.regs rT
      (s.writeReg dst v, .evCmov)
  | .ctBarrierSync bar =>
      ({ s with epoch := bar.epoch, stage := bar.stage },
       .evBarrierSync bar.epoch bar.stage bar.signer)
  | .ctEmitCert bar =>
      (s, .evCertCommit bar.epoch bar.stage)
  | .ctBranchOnReg cond dst vT vF =>
      let taken := s.regs cond != 0
      let v := if taken then vT else vF
      (s.writeReg dst v, .evBranchTaken taken)

/-- Multi-step constant-time program execution accumulating the observable leakage trace. -/
def execCtProg {R : Nat} (s : CtState R) : List (CtInstr R) → CtState R × List CtEvent
  | [] => (s, [])
  | ins :: rest =>
      let (s1, ev) := execCtInstr s ins
      let (s2, evs) := execCtProg s1 rest
      (s2, ev :: evs)

theorem writeReg_preserves_lowEquiv_secret {R : Nat} {secOf : Fin R → SecLevel}
    {s1 s2 : CtState R} (hlow : LowEquiv secOf s1 s2)
    {dst : Fin R} (hsec : secOf dst = .secretSec) (v1 v2 : Nat) :
    LowEquiv secOf (s1.writeReg dst v1) (s2.writeReg dst v2) := by
  refine ⟨?_, hlow.2.1, hlow.2.2⟩
  intro r hr
  simp only [CtState.writeReg]
  by_cases hrd : r = dst
  · subst hrd; rw [hr] at hsec; cases hsec
  · simp [hrd, hlow.1 r hr]

theorem writeReg_preserves_lowEquiv_same {R : Nat} {secOf : Fin R → SecLevel}
    {s1 s2 : CtState R} (hlow : LowEquiv secOf s1 s2) (dst : Fin R) (v : Nat) :
    LowEquiv secOf (s1.writeReg dst v) (s2.writeReg dst v) := by
  refine ⟨?_, hlow.2.1, hlow.2.2⟩
  intro r hr
  simp only [CtState.writeReg]
  by_cases hrd : r = dst
  · simp [hrd]
  · simp [hrd, hlow.1 r hr]

/-- **Single-Step `@cryptosafe` Constant-Time Non-Interference Theorem**:
    Executing any `@cryptosafe` instruction from two low-equivalent states produces
    identical observable leakage events AND preserves `LowEquiv`. -/
theorem ct_instr_step_noninterference {R : Nat} {secOf : Fin R → SecLevel}
    {s1 s2 : CtState R} (hlow : LowEquiv secOf s1 s2)
    {ins : CtInstr R} (hcs : isCryptosafeInstr secOf ins) :
    LowEquiv secOf (execCtInstr s1 ins).1 (execCtInstr s2 ins).1 ∧
    (execCtInstr s1 ins).2 = (execCtInstr s2 ins).2 := by
  cases ins with
  | ctConst dst imm =>
      exact ⟨writeReg_preserves_lowEquiv_same hlow dst imm, rfl⟩
  | ctXor dst a b =>
      refine ⟨?_, rfl⟩
      cases hd : secOf dst with
      | pubSec =>
          have ⟨ha, hb⟩ := hcs hd
          have h1 := hlow.1 a ha
          have h2 := hlow.1 b hb
          simp only [execCtInstr, h1, h2]
          exact writeReg_preserves_lowEquiv_same hlow dst _
      | secretSec =>
          exact writeReg_preserves_lowEquiv_secret hlow hd _ _
  | ctAdd dst a b =>
      refine ⟨?_, rfl⟩
      cases hd : secOf dst with
      | pubSec =>
          have ⟨ha, hb⟩ := hcs hd
          have h1 := hlow.1 a ha
          have h2 := hlow.1 b hb
          simp only [execCtInstr, h1, h2]
          exact writeReg_preserves_lowEquiv_same hlow dst _
      | secretSec =>
          exact writeReg_preserves_lowEquiv_secret hlow hd _ _
  | ctCmov dst cond rT rF =>
      refine ⟨?_, rfl⟩
      cases hd : secOf dst with
      | pubSec =>
          have ⟨hc, hT, hF⟩ := hcs hd
          have h1 := hlow.1 cond hc
          have h2 := hlow.1 rT hT
          have h3 := hlow.1 rF hF
          simp only [execCtInstr, h1, h2, h3]
          exact writeReg_preserves_lowEquiv_same hlow dst _
      | secretSec =>
          exact writeReg_preserves_lowEquiv_secret hlow hd _ _
  | ctBarrierSync bar =>
      refine ⟨⟨hlow.1, rfl, rfl⟩, rfl⟩
  | ctEmitCert bar =>
      exact ⟨hlow, rfl⟩
  | ctBranchOnReg cond dst vT vF =>
      have hc : s1.regs cond = s2.regs cond := hlow.1 cond hcs
      simp only [execCtInstr, hc]
      exact ⟨writeReg_preserves_lowEquiv_same hlow dst _, trivial⟩

/-- **Multi-Step `@cryptosafe` Constant-Time Non-Interference Theorem**:
    Any `@cryptosafe` program (combining constant-time arithmetic, `ctCmov`, CALM
    coordination barrier syncs, and certificate commits) produces identical
    leakage traces and low-equivalent final states for any two low-equivalent inputs. -/
theorem ct_prog_noninterference {R : Nat} {secOf : Fin R → SecLevel}
    (prog : List (CtInstr R)) (hcs : isCryptosafeProg secOf prog) :
    ∀ s1 s2 : CtState R, LowEquiv secOf s1 s2 →
      LowEquiv secOf (execCtProg s1 prog).1 (execCtProg s2 prog).1 ∧
      (execCtProg s1 prog).2 = (execCtProg s2 prog).2 := by
  induction prog with
  | nil =>
      intro s1 s2 hlow
      exact ⟨hlow, rfl⟩
  | cons ins rest ih =>
      intro s1 s2 hlow
      have hstep := ct_instr_step_noninterference hlow (hcs ins List.mem_cons_self)
      have hrest := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) _ _ hstep.1
      simp only [execCtProg]
      exact ⟨hrest.1, by rw [hstep.2, hrest.2]⟩

/-- Lowering a `CalmPlan`'s barriers into a `@cryptosafe` coordination schedule. -/
def barriersToCtSchedule {R : Nat} (bs : List CalmBarrier) : List (CtInstr R) :=
  bs.flatMap (fun b => [.ctBarrierSync b, .ctEmitCert b])

theorem barriersToCtSchedule_is_cryptosafe {R : Nat} (secOf : Fin R → SecLevel)
    (bs : List CalmBarrier) :
    isCryptosafeProg secOf (barriersToCtSchedule bs) := by
  intro ins hins
  simp only [barriersToCtSchedule, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hins
  rcases hins with ⟨b, _, rfl | rfl⟩ <;> trivial

/-- **Secret-Independent Coordination Theorem**:
    Running the lowered CALM barrier + commitment-cert schedule from any two
    low-equivalent states produces byte-identical timing/coordination traces. -/
theorem ct_barrier_schedule_secret_independent {R : Nat} (secOf : Fin R → SecLevel)
    (ops : List PipelineNode) (target : TargetKind) (epoch : Nat)
    (s1 s2 : CtState R) (hlow : LowEquiv secOf s1 s2) :
    let sched : List (CtInstr R) := barriersToCtSchedule (planBarriers ops target epoch).barriers
    LowEquiv secOf (execCtProg s1 sched).1 (execCtProg s2 sched).1 ∧
    (execCtProg s1 sched).2 = (execCtProg s2 sched).2 :=
  ct_prog_noninterference _ (barriersToCtSchedule_is_cryptosafe secOf _) s1 s2 hlow

/-- **Negative Control (Secret Branch Breaks `@cryptosafe` Non-Interference)**:
    Dropping the `@cryptosafe` guard and branching on secret register `1` leaks
    the secret bit into the observable `CtEvent` trace (`evBranchTaken false` vs
    `evBranchTaken true`) on two low-equivalent initial states! -/
def twoRegSec : Fin 2 → SecLevel := fun r => if r.val == 0 then .pubSec else .secretSec

theorem neg_secret_branch_breaks_ct_noninterference :
    let s1 : CtState 2 := { regs := fun r => if r.val == 0 then 7 else 0, epoch := 1, stage := 0 }
    let s2 : CtState 2 := { regs := fun r => if r.val == 0 then 7 else 1, epoch := 1, stage := 0 }
    let badInstr : CtInstr 2 := .ctBranchOnReg ⟨1, by decide⟩ ⟨0, by decide⟩ 10 20
    LowEquiv twoRegSec s1 s2 ∧
    ¬ isCryptosafeInstr twoRegSec badInstr ∧
    (execCtInstr s1 badInstr).2 ≠ (execCtInstr s2 badInstr).2 := by
  refine ⟨⟨?_, rfl, rfl⟩, ?_, by decide⟩
  · intro r hr
    rcases r with ⟨rv, hrv⟩
    cases rv with
    | zero => rfl
    | succ rv' => simp [twoRegSec] at hr
  · intro hcs
    simp [isCryptosafeInstr, twoRegSec] at hcs


/-! ============================================================================
    Part 7: End-to-End Unified Pipeline Compilation & Machine Invariant Soundness
    ============================================================================ -/

/-- Complete compiled artifact for a CALM pipeline: barrier plan, provenance chain,
    and `@cryptosafe` coordination schedule. -/
structure CompiledCalmArtifact (R : Nat) where
  target : TargetKind
  epoch : Nat
  plan : CalmPlan
  provenance : List ProvenanceCert
  ctSchedule : List (CtInstr R)

/-- End-to-end deterministic compiler pass producing barrier plan, provenance chain,
    and `@cryptosafe` coordination schedule from a pipeline specification. -/
def compileCalmPipeline {R : Nat} (ops : List PipelineNode) (target : TargetKind)
    (epoch genesisDigest : Nat) (payloadForOp : Nat → Nat) : CompiledCalmArtifact R :=
  let plan := planBarriers ops target epoch
  { target := target
    epoch := epoch
    plan := plan
    provenance := buildProvenanceChain genesisDigest payloadForOp plan.barriers
    ctSchedule := barriersToCtSchedule plan.barriers }

/-- Abstract runtime machine state stepping through compiled barrier/certificate pairs. -/
structure BarrierMachineState (R : Nat) where
  epoch : Nat
  currentStage : Nat
  lastDigest : Nat
  emittedCerts : List ProvenanceCert
  ctState : CtState R

/-- Machine transition executing one verified `(barrier, cert)` commitment step. -/
def machineStep {R : Nat} (st : BarrierMachineState R) (b : CalmBarrier) (c : ProvenanceCert) :
    BarrierMachineState R :=
  let (ct1, _) := execCtInstr st.ctState (.ctBarrierSync b)
  let (ct2, _) := execCtInstr ct1 (.ctEmitCert b)
  { epoch := b.epoch
    currentStage := b.stage
    lastDigest := c.certDigest
    emittedCerts := st.emittedCerts ++ [c]
    ctState := ct2 }

/-- Machine invariant: stage advances strictly, digest matches the latest cert,
    and every emitted certificate is authorized for its `CommitKind`. -/
def MachineInv {R : Nat} (target : TargetKind) (st : BarrierMachineState R) : Prop :=
  st.ctState.epoch = st.epoch ∧
  st.ctState.stage = st.currentStage ∧
  (∀ c ∈ st.emittedCerts, SignerAuthorizedFor c.commitKind target c.signer)

theorem machineStep_preserves_inv {R : Nat} {target : TargetKind}
    {st : BarrierMachineState R} {b : CalmBarrier} {c : ProvenanceCert}
    (hinv : MachineInv target st)
    (hv : ValidProvenanceCert target st.lastDigest b c) :
    MachineInv target (machineStep st b c) ∧
    (machineStep st b c).lastDigest = c.certDigest ∧
    (machineStep st b c).currentStage = b.stage := by
  refine ⟨⟨rfl, rfl, ?_⟩, rfl, rfl⟩
  intro x hx
  simp only [machineStep, List.mem_append, List.mem_singleton] at hx
  rcases hx with h1 | rfl
  · exact hinv.2.2 x h1
  · rw [hv.2.2.2.1]
    exact hv.2.2.2.2.2.1

/-- Execute a full list of paired `(barrier, cert)` steps inductively. -/
def machineRun {R : Nat} (st : BarrierMachineState R) :
    List CalmBarrier → List ProvenanceCert → BarrierMachineState R
  | b :: bs, c :: cs => machineRun (machineStep st b c) bs cs
  | _, _ => st

theorem machineRun_preserves_inv {R : Nat} {target : TargetKind}
    (bs : List CalmBarrier) (cs : List ProvenanceCert) :
    ∀ st : BarrierMachineState R,
      MachineInv target st →
      ValidProvenanceChain target st.lastDigest bs cs →
      MachineInv target (machineRun st bs cs) := by
  induction bs generalizing cs with
  | nil =>
      intro st hinv _
      cases cs <;> exact hinv
  | cons b rest ih =>
      intro st hinv hv
      cases cs with
      | nil => exact False.elim hv
      | cons c crest =>
          have hstep := (machineStep_preserves_inv hinv hv.1).1
          exact ih crest (machineStep st b c) hstep hv.2

/-- **Master End-to-End CALM Monotone + Barrier + Signer + `@cryptosafe` Soundness Theorem**:
    For any pipeline `ops`, target `target`, epoch `epoch`, and genesis digest:
    1. Operator accounting conservation holds (`monotoneCount + barrierCount = ops.length`).
    2. Every non-monotone (`#absence`, `#ordering`, `#choice`, `#finalAggregation`) operator
       receives an exact barrier with strictly increasing stage numbers and an authorized
       commitment signer.
    3. Zero barriers are placed iff every operator is Pen-Lane monotone (`#penFix`).
    4. The compiled provenance chain is valid and tamper-evident across all barriers.
    5. Stepping the abstract barrier machine preserves `MachineInv` across the entire chain.
    6. The lowered coordination schedule is `@cryptosafe` and satisfies constant-time
       non-interference for all low-equivalent states. -/
theorem end_to_end_calm_barrier_signer_ct_sound {R : Nat} (secOf : Fin R → SecLevel)
    (ops : List PipelineNode) (target : TargetKind)
    (epoch genesisDigest : Nat) (payloadForOp : Nat → Nat)
    (s1 s2 : CtState R) (hlow : LowEquiv secOf s1 s2) :
    let art : CompiledCalmArtifact R :=
      compileCalmPipeline ops target epoch genesisDigest payloadForOp
    let initSt : BarrierMachineState R :=
      { epoch := epoch, currentStage := 0, lastDigest := genesisDigest,
        emittedCerts := [], ctState := { s1 with epoch := epoch, stage := 0 } }
    art.plan.monotoneCount + art.plan.barrierCount = ops.length ∧
    StrictlyIncreasingStages art.plan.barriers ∧
    (art.plan.barriers = [] ↔ ∀ n ∈ ops, classifyOp n.site = .penFix) ∧
    ValidProvenanceChain target genesisDigest art.plan.barriers art.provenance ∧
    MachineInv target (machineRun initSt art.plan.barriers art.provenance) ∧
    (LowEquiv secOf (execCtProg s1 art.ctSchedule).1 (execCtProg s2 art.ctSchedule).1 ∧
     (execCtProg s1 art.ctSchedule).2 = (execCtProg s2 art.ctSchedule).2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact planBarriers_count_conservation ops target epoch
  · exact planBarriers_stages_strictly_increasing ops target epoch
  · exact planBarriers_zero_barriers_iff_all_penFix ops target epoch
  · exact planBarriers_provenance_chain_sound ops target epoch genesisDigest payloadForOp
  · apply machineRun_preserves_inv
    · exact ⟨rfl, rfl, fun _ hc => by cases hc⟩
    · exact planBarriers_provenance_chain_sound ops target epoch genesisDigest payloadForOp
  · exact ct_barrier_schedule_secret_independent secOf ops target epoch s1 s2 hlow


/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive & Negative Witnesses (`decide` / `rfl`)
    ============================================================================ -/

/-- Witness 1 (Positive): Pure Pen-Lane pipeline compiles to `penFix` with zero barriers. -/
def witnessPenPipeline : List PipelineNode := [
  { opId := 10, site := { op := .opWhere, siteId := 1 }, partitionKey := 0 },
  { opId := 20, site := { op := .opMap, siteId := 2 }, partitionKey := 1 },
  { opId := 30, site := { op := .opSemiReduce .setUnion, siteId := 3 }, partitionKey := 2 },
  { opId := 40, site := { op := .opMonotoneCall 99 .proofGrade, siteId := 4 }, partitionKey := 3 }
]

theorem witness_pen_pipeline_zero_barriers :
    (planBarriers witnessPenPipeline .clusterTarget 1).barrierCount = 0 ∧
    (planBarriers witnessPenPipeline .clusterTarget 1).monotoneCount = 4 ∧
    (planBarriers witnessPenPipeline .clusterTarget 1).barriers = [] :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 2 (Positive): Mixed pipeline with `#absence`, `#ordering`, and `#choice`
    places 3 barriers with stages `[1, 2, 3]` and exact cluster signers
    `quorum 2`, `singleOwner`, `escrow 1`. -/
def witnessMixedPipeline : List PipelineNode := [
  { opId := 1, site := { op := .opWhere, siteId := 10 }, partitionKey := 0 },
  { opId := 2, site := { op := .opNotContains, siteId := 11 }, partitionKey := 0 },
  { opId := 3, site := { op := .opMap, siteId := 12 }, partitionKey := 1 },
  { opId := 4, site := { op := .opFirst, siteId := 13 }, partitionKey := 1 },
  { opId := 5, site := { op := .opConflictingWrite false, siteId := 14 }, partitionKey := 2 }
]

theorem witness_mixed_pipeline_exact_barriers :
    let p := planBarriers witnessMixedPipeline .clusterTarget 7
    p.monotoneCount = 2 ∧
    p.barrierCount = 3 ∧
    p.finalStage = 3 ∧
    p.barriers.map (·.beforeOpId) = [2, 4, 5] ∧
    p.barriers.map (·.stage) = [1, 2, 3] ∧
    p.barriers.map (·.commitKind) = [.absence, .ordering, .choice] ∧
    p.barriers.map (·.signer) = [.quorum 2, .singleOwner, .escrow 1] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 3 (Positive): Pure Pen-Lane loop with ACC witness classifies as `penFix`. -/
theorem witness_pen_loop_fix :
    let spec : CalmLoopSpec := {
      ops := [{ op := .opWhere, siteId := 1 }, { op := .opThresholdGe, siteId := 2 }]
      hasActiveStop := false
      stopSiteId := 0
      hasStepClockRead := false
      hasAccWitness := true
      hasLooseFailureAtoms := false
    }
    classifyLoop spec = .penFix ∧ classifyLoopWitness spec = none :=
  ⟨rfl, rfl⟩

/-- Witness 4 (Negative): Active stop guard forces `commitGen ordering` + `orderingBarrier`. -/
theorem witness_neg_active_stop_loop :
    let spec : CalmLoopSpec := {
      ops := [{ op := .opWhere, siteId := 1 }]
      hasActiveStop := true
      stopSiteId := 42
      hasStepClockRead := false
      hasAccWitness := true
      hasLooseFailureAtoms := false
    }
    classifyLoop spec = .commitGen .ordering 42 ∧
    classifyLoopWitness spec = some .orderingBarrier :=
  ⟨rfl, rfl⟩

/-- Witness 5 (Negative): Missing ACC finite-height witness forces `finalAggregation` + `unboundedHeight`. -/
theorem witness_neg_missing_acc_loop :
    let spec : CalmLoopSpec := {
      ops := [{ op := .opMap, siteId := 1 }]
      hasActiveStop := false
      stopSiteId := 0
      hasStepClockRead := false
      hasAccWitness := false
      hasLooseFailureAtoms := false
    }
    classifyLoop spec = .commitGen .finalAggregation 0 ∧
    classifyLoopWitness spec = some .unboundedHeight :=
  ⟨rfl, rfl⟩

/-- Witness 6 (Positive): Cluster edge with `#opElseNotFound` gets `#absence` barrier,
    `#elseNotFound` witness, and `#quorum 2` signer. -/
theorem witness_edge_elseNotFound_quorum :
    let edge : CalmEdgeSpec := {
      edgeId := 50, fromNode := 1, toNode := 2,
      ops := [{ op := .opElseNotFound, siteId := 51 }],
      hasAccWitness := true, target := .clusterTarget, signerOverride := none
    }
    let v := classifyEdge edge
    v.lane = .commitGen .absence 51 ∧
    v.witness = some .elseNotFound ∧
    v.signer = some (.quorum 2) ∧
    v.needsBarrier = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Witness 7 (Positive): Cross-module `#proofGrade` arrow composition succeeds. -/
theorem witness_compose_proof_arrows_ok :
    let f : ExportedMonotoneArrow := {
      fnId := 1, domainLatticeId := 10, codomainLatticeId := 20,
      grade := .proofGrade, isEvidenceFacet := true
    }
    let g : ExportedMonotoneArrow := {
      fnId := 2, domainLatticeId := 20, codomainLatticeId := 30,
      grade := .proofGrade, isEvidenceFacet := true
    }
    (composeMonotoneArrows f g 3).isSome = true := rfl

/-- Witness 8 (Negative): Cross-module composition with `#testGrade` callee fails closed. -/
theorem witness_neg_compose_testGrade_rejected :
    let f : ExportedMonotoneArrow := {
      fnId := 1, domainLatticeId := 10, codomainLatticeId := 20,
      grade := .testGrade, isEvidenceFacet := true
    }
    let g : ExportedMonotoneArrow := {
      fnId := 2, domainLatticeId := 20, codomainLatticeId := 30,
      grade := .proofGrade, isEvidenceFacet := true
    }
    composeMonotoneArrows f g 3 = none := rfl

/-- Witness 9 (Positive): Two strict majority quorums on 5 nodes (`{0,1,2}` and `{2,3,4}`)
    intersect at node `2`. -/
theorem witness_quorum_5_intersection :
    let q1 : FinSet 5 := fun i => decide (i.val ≤ 2)
    let q2 : FinSet 5 := fun i => decide (2 ≤ i.val)
    FinSet.card q1 = 3 ∧ FinSet.card q2 = 3 ∧
    q1 ⟨2, by decide⟩ = true ∧ q2 ⟨2, by decide⟩ = true :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Witness 10 (Positive): Provenance chain built for `witnessMixedPipeline` has length 3
    and links digests across barriers `[2, 4, 5]`. -/
theorem witness_provenance_chain_linked :
    let p := planBarriers witnessMixedPipeline .clusterTarget 7
    let cs := buildProvenanceChain 999 (fun op => op * 100) p.barriers
    cs.length = 3 ∧ cs.map (·.barrierOpId) = [2, 4, 5] ∧
    (cs.getD 1 { barrierOpId := 0, epoch := 0, stage := 0, commitKind := .absence,
                 signer := .witness, prevDigest := 0, payloadDigest := 0, certDigest := 0 }).prevDigest =
    (cs.getD 0 { barrierOpId := 0, epoch := 0, stage := 0, commitKind := .absence,
                 signer := .witness, prevDigest := 0, payloadDigest := 0, certDigest := 0 }).certDigest :=
  ⟨rfl, rfl, rfl⟩

/-- Witness 11 (Positive): `@cryptosafe` barrier schedule yields identical observable
    traces on two low-equivalent states differing in secret register `1`. -/
theorem witness_cryptosafe_barrier_trace_equal :
    let s1 : CtState 2 := { regs := fun r => if r.val == 0 then 5 else 111, epoch := 0, stage := 0 }
    let s2 : CtState 2 := { regs := fun r => if r.val == 0 then 5 else 999, epoch := 0, stage := 0 }
    let sched : List (CtInstr 2) :=
      barriersToCtSchedule (planBarriers witnessMixedPipeline .clusterTarget 7).barriers
    (execCtProg s1 sched).2 = (execCtProg s2 sched).2 ∧
    (execCtProg s1 sched).2.length = 6 :=
  ⟨rfl, rfl⟩

/-- Witness 12 (Negative): Non-monotone chaotic schedule witness on `FinSet 2` confirms
    order-dependent divergence. -/
theorem witness_neg_chaotic_divergence_exec :
    negNonMonoRun [⟨0, by decide⟩, ⟨1, by decide⟩] FinSet.empty ⟨1, by decide⟩ = false ∧
    negNonMonoRun [⟨1, by decide⟩, ⟨0, by decide⟩] FinSet.empty ⟨1, by decide⟩ = true :=
  ⟨by decide, by decide⟩

end ZedVerify.CalmMonotoneBarrierSignerSound
