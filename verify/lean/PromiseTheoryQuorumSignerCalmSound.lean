/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w87_lean_10_promise_quorum_calm`):
  Promise Theory Monotone Threshold Quorum vs. Commitment-Lane Signer Coordination Soundness

  Module: verify/lean/PromiseTheoryQuorumSignerCalmSound.lean
  Mirrors:
    - design/05-compilation-and-runtime/05-runtime-and-parallelism.md (§5.4)
    - zed/lib/lattices/calm_lattices.zed (`QuorumState`, `QuorumCommitResult`, `LVar`)
    - zed/selfhost/check/calm_verdict.zed (`CommitKind`, `CommitSigner`, `CalmLane`)

  Scope:
    Formally proves the exact CALM boundary and bridge between:
      1. Promise Theory Autonomous Give/Use Scopes & Monotone Vote-Lattice Foundations
         (semilattice laws, weight monotonicity, order-independence, idempotence, confluence)
      2. Monotone Threshold Quorums on the Coordination-Free CALM Pen-Lane
         (threshold persistence / no-retraction, batch confluence, monotone composition,
          exact pigeonhole quorum intersection for both crash-fault majority `2*k > n`
          and Byzantine fault-tolerant `2*k > n + f` thresholds)
      3. Commitment-Lane Signer Coordination (`singleOwner`, `quorum`, `witness`, `escrow`)
         (fail-closed lane routing, no-split-brain agreement under honest and Byzantine
          signers, single-owner linearizability, and pen-to-commitment freeze bridge immutability)
      4. Five Concrete Negative-Control Refutation Theorems proving necessity of every guard:
         (a) non-majority quorum split-brain (`n = 4, k = 2`)
         (b) insufficient BFT threshold split-brain under 1 equivocator (`n = 3, f = 1, k = 2`)
         (c) non-monotonicity of absence/negation checks (`¬ vote i`)
         (d) uncoordinated freeze delivery-order race
         (e) fail-closed rejection of invalid quorum signers
      5. Master Soundness Theorem, Kernel-Checked Executable Witnesses (`rfl`), and `#print axioms`

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust verified with:
    lean --trust=0 -DwarningAsError=true verify/lean/PromiseTheoryQuorumSignerCalmSound.lean
-/

namespace ZedVerify.PromiseTheoryQuorumSignerCalmSound

/-! ============================================================================
    Part 1: Finite Counting & Vote-Lattice Foundations (Promise Theory Pen-Lane)
    ============================================================================ -/

/-- A finite vote set over `n` autonomous promise-theory agents, represented as a
    total Boolean indicator `Fin n → Bool`. -/
abbrev VoteSet (n : Nat) := Fin n → Bool

/-- Bottom element of `VoteSet n`: no agent has issued an endorsement promise. -/
def voteBot (n : Nat) : VoteSet n := fun _ => false

/-- Singleton endorsement issued autonomously by agent `i`. -/
def voteSingleton {n : Nat} (i : Fin n) : VoteSet n :=
  fun j => decide (j = i)

/-- Pointwise join (OR-merge) of two vote sets. -/
def voteJoin {n : Nat} (a b : VoteSet n) : VoteSet n :=
  fun i => a i || b i

/-- Induced semilattice partial order: every endorsement in `a` is present in `b`. -/
def voteLe {n : Nat} (a b : VoteSet n) : Prop :=
  ∀ i : Fin n, a i = true → b i = true

/-- Pointwise complement of a vote set. -/
def voteNot {n : Nat} (a : VoteSet n) : VoteSet n :=
  fun i => !(a i)

/-- Pointwise intersection of two vote sets. -/
def voteInter {n : Nat} (a b : VoteSet n) : VoteSet n :=
  fun i => a i && b i

theorem voteLe_refl {n : Nat} (a : VoteSet n) : voteLe a a :=
  fun _ h => h

theorem voteLe_trans {n : Nat} {a b c : VoteSet n}
    (hab : voteLe a b) (hbc : voteLe b c) : voteLe a c :=
  fun i ha => hbc i (hab i ha)

theorem voteLe_antisymm {n : Nat} {a b : VoteSet n}
    (hab : voteLe a b) (hba : voteLe b a) : a = b := by
  funext i
  cases ha : a i <;> cases hb : b i
  · rfl
  · exact absurd (hba i hb) (by rw [ha]; decide)
  · exact absurd (hab i ha) (by rw [hb]; decide)
  · rfl

theorem voteBot_le {n : Nat} (a : VoteSet n) : voteLe (voteBot n) a := by
  intro i h
  simp [voteBot] at h

theorem voteJoin_comm {n : Nat} (a b : VoteSet n) : voteJoin a b = voteJoin b a := by
  funext i
  simp [voteJoin, Bool.or_comm]

theorem voteJoin_assoc {n : Nat} (a b c : VoteSet n) :
    voteJoin (voteJoin a b) c = voteJoin a (voteJoin b c) := by
  funext i
  simp [voteJoin, Bool.or_assoc]

theorem voteJoin_idem {n : Nat} (a : VoteSet n) : voteJoin a a = a := by
  funext i
  simp [voteJoin]

theorem voteJoin_bot_left {n : Nat} (a : VoteSet n) : voteJoin (voteBot n) a = a := by
  funext i
  simp [voteJoin, voteBot]

theorem voteLe_join_left {n : Nat} (a b : VoteSet n) : voteLe a (voteJoin a b) := by
  intro i ha
  simp [voteJoin, ha]

theorem voteLe_join_right {n : Nat} (a b : VoteSet n) : voteLe b (voteJoin a b) := by
  intro i hb
  simp [voteJoin, hb]

theorem voteJoin_lub {n : Nat} {a b c : VoteSet n}
    (hac : voteLe a c) (hbc : voteLe b c) : voteLe (voteJoin a b) c := by
  intro i h
  simp only [voteJoin, Bool.or_eq_true] at h
  cases h with
  | inl ha => exact hac i ha
  | inr hb => exact hbc i hb

theorem voteJoin_monotone {n : Nat} {a₁ a₂ b₁ b₂ : VoteSet n}
    (ha : voteLe a₁ a₂) (hb : voteLe b₁ b₂) :
    voteLe (voteJoin a₁ b₁) (voteJoin a₂ b₂) :=
  voteJoin_lub
    (voteLe_trans ha (voteLe_join_left a₂ b₂))
    (voteLe_trans hb (voteLe_join_right a₂ b₂))

/-- Apply a batch of autonomous vote deltas via left fold of `voteJoin`. -/
def applyVoteBatch {n : Nat} (s : VoteSet n) (ds : List (VoteSet n)) : VoteSet n :=
  ds.foldl voteJoin s

theorem applyVoteBatch_inflationary {n : Nat} (s : VoteSet n) (ds : List (VoteSet n)) :
    voteLe s (applyVoteBatch s ds) := by
  induction ds generalizing s with
  | nil => exact voteLe_refl s
  | cons d ds ih =>
      simp only [applyVoteBatch, List.foldl_cons]
      exact voteLe_trans (voteLe_join_left s d) (ih (voteJoin s d))

theorem applyVoteBatch_assoc_left {n : Nat} (a b : VoteSet n) (ds : List (VoteSet n)) :
    applyVoteBatch (voteJoin a b) ds = voteJoin a (applyVoteBatch b ds) := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih =>
      simp only [applyVoteBatch, List.foldl_cons]
      rw [voteJoin_assoc a b d]
      exact ih (voteJoin b d)

theorem applyVoteBatch_swap {n : Nat} (s d₁ d₂ : VoteSet n) (ds : List (VoteSet n)) :
    applyVoteBatch s (d₁ :: d₂ :: ds) = applyVoteBatch s (d₂ :: d₁ :: ds) := by
  simp only [applyVoteBatch, List.foldl_cons]
  rw [voteJoin_assoc s d₁ d₂, voteJoin_comm d₁ d₂, ← voteJoin_assoc s d₂ d₁]

theorem applyVoteBatch_dup {n : Nat} (s d : VoteSet n) (ds : List (VoteSet n)) :
    applyVoteBatch s (d :: d :: ds) = applyVoteBatch s (d :: ds) := by
  simp only [applyVoteBatch, List.foldl_cons]
  rw [voteJoin_assoc s d d, voteJoin_idem d]

theorem applyVoteBatch_append {n : Nat} (s : VoteSet n) (ds₁ ds₂ : List (VoteSet n)) :
    applyVoteBatch s (ds₁ ++ ds₂) = applyVoteBatch (applyVoteBatch s ds₁) ds₂ := by
  simp [applyVoteBatch, List.foldl_append]

theorem applyVoteBatch_comm_batches {n : Nat} (s : VoteSet n) (ds₁ ds₂ : List (VoteSet n)) :
    applyVoteBatch s (ds₁ ++ ds₂) = applyVoteBatch s (ds₂ ++ ds₁) := by
  have hfold : ∀ (x : VoteSet n) (xs : List (VoteSet n)),
      applyVoteBatch x xs = voteJoin x (applyVoteBatch (voteBot n) xs) := by
    intro x xs
    have := applyVoteBatch_assoc_left x (voteBot n) xs
    rw [voteJoin_comm x (voteBot n), voteJoin_bot_left] at this
    exact this
  rw [applyVoteBatch_append, hfold (applyVoteBatch s ds₁) ds₂, hfold s ds₁]
  rw [applyVoteBatch_append, hfold (applyVoteBatch s ds₂) ds₁, hfold s ds₂]
  rw [voteJoin_assoc, voteJoin_assoc, voteJoin_comm (applyVoteBatch (voteBot n) ds₁)]

/-! ### Exact Cardinality (`countFin`) and Pigeonhole Intersection Lemmas -/

/-- Exact count of `true` entries in `f : Fin n → Bool`. -/
def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => (if f ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
      countFin n (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)

theorem countFin_le_n : ∀ (n : Nat) (f : Fin n → Bool), countFin n f ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, f => by
      simp only [countFin]
      have ih := countFin_le_n n (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)
      cases f ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega

theorem countFin_mono : ∀ (n : Nat) {a b : Fin n → Bool},
    voteLe a b → countFin n a ≤ countFin n b
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, a, b, hle => by
      simp only [countFin]
      have hsub : voteLe
          (fun i : Fin n => a ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)
          (fun i : Fin n => b ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩) :=
        fun i hi => hle ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩ hi
      have ih := countFin_mono n hsub
      have hlast : (if a ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) ≤
          (if b ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) := by
        cases ha : a ⟨n, Nat.lt_succ_self n⟩
        · simp
        · have hb := hle ⟨n, Nat.lt_succ_self n⟩ ha
          simp [hb]
      omega

/-- Exact inclusion-exclusion identity for finite Boolean predicates:
    `countFin n a + countFin n b = countFin n (voteJoin a b) + countFin n (voteInter a b)`. -/
theorem countFin_inclusion_exclusion : ∀ (n : Nat) (a b : Fin n → Bool),
    countFin n a + countFin n b =
      countFin n (voteJoin a b) + countFin n (voteInter a b)
  | 0, _, _ => rfl
  | n + 1, a, b => by
      have ih := countFin_inclusion_exclusion n
        (fun i => a ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)
        (fun i => b ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)
      have hstep :
          (if a ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
            (if b ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) =
          (if (a ⟨n, Nat.lt_succ_self n⟩ || b ⟨n, Nat.lt_succ_self n⟩) then 1 else 0) +
            (if (a ⟨n, Nat.lt_succ_self n⟩ && b ⟨n, Nat.lt_succ_self n⟩) then 1 else 0) := by
        cases a ⟨n, Nat.lt_succ_self n⟩ <;> cases b ⟨n, Nat.lt_succ_self n⟩ <;> rfl
      unfold voteJoin voteInter at ih ⊢
      dsimp only at ih
      simp only [countFin]
      omega

/-- Positive count implies an explicit witness index `i : Fin n` with `f i = true`. -/
theorem exists_of_countFin_pos : ∀ (n : Nat) (f : Fin n → Bool),
    0 < countFin n f → ∃ i : Fin n, f i = true
  | 0, _, h => by simp [countFin] at h
  | n + 1, f, h => by
      simp only [countFin] at h
      cases hlast : f ⟨n, Nat.lt_succ_self n⟩
      · simp [hlast] at h
        have ⟨i, hi⟩ := exists_of_countFin_pos n
          (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩) h
        exact ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩, hi⟩
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩

/-- Subadditivity of `countFin` under `voteInter` and `voteNot`:
    `countFin n a ≤ countFin n (voteInter a b) + countFin n (voteInter a (voteNot b))`. -/
theorem countFin_split_by_pred : ∀ (n : Nat) (a b : Fin n → Bool),
    countFin n a =
      countFin n (voteInter a b) + countFin n (voteInter a (voteNot b))
  | 0, _, _ => rfl
  | n + 1, a, b => by
      have ih := countFin_split_by_pred n
        (fun i => a ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)
        (fun i => b ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)
      have hstep :
          (if a ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) =
          (if (a ⟨n, Nat.lt_succ_self n⟩ && b ⟨n, Nat.lt_succ_self n⟩) then 1 else 0) +
            (if (a ⟨n, Nat.lt_succ_self n⟩ && !(b ⟨n, Nat.lt_succ_self n⟩)) then 1 else 0) := by
        cases a ⟨n, Nat.lt_succ_self n⟩ <;> cases b ⟨n, Nat.lt_succ_self n⟩ <;> rfl
      unfold voteInter voteNot at ih ⊢
      dsimp only at ih
      simp only [countFin]
      omega

/-- Strict majority quorum intersection: if `countFin n Q₁ + countFin n Q₂ > n`,
    there exists a common agent `i : Fin n` in both quorums. -/
theorem quorum_intersection_majority {n : Nat} {Q₁ Q₂ : VoteSet n}
    (hsum : countFin n Q₁ + countFin n Q₂ > n) :
    ∃ i : Fin n, Q₁ i = true ∧ Q₂ i = true := by
  have hie := countFin_inclusion_exclusion n Q₁ Q₂
  have hle := countFin_le_n n (voteJoin Q₁ Q₂)
  have hpos : 0 < countFin n (voteInter Q₁ Q₂) := by omega
  have ⟨i, hi⟩ := exists_of_countFin_pos n (voteInter Q₁ Q₂) hpos
  simp only [voteInter, Bool.and_eq_true] at hi
  exact ⟨i, hi⟩

/-- Byzantine fault-tolerant quorum intersection: if `countFin n Q₁ + countFin n Q₂ > n + f`
    and at most `f` agents are faulty (`countFin n faulty ≤ f`), then there exists an
    **honest** agent `i : Fin n` (`faulty i = false`) belonging to both `Q₁` and `Q₂`. -/
theorem quorum_intersection_bft {n f : Nat} {Q₁ Q₂ faulty : VoteSet n}
    (hsum : countFin n Q₁ + countFin n Q₂ > n + f)
    (hfaulty : countFin n faulty ≤ f) :
    ∃ i : Fin n, Q₁ i = true ∧ Q₂ i = true ∧ faulty i = false := by
  have hie := countFin_inclusion_exclusion n Q₁ Q₂
  have hle := countFin_le_n n (voteJoin Q₁ Q₂)
  have hinter_gt : countFin n (voteInter Q₁ Q₂) > f := by omega
  have hsplit := countFin_split_by_pred n (voteInter Q₁ Q₂) faulty
  have hfaulty_bound : countFin n (voteInter (voteInter Q₁ Q₂) faulty) ≤ countFin n faulty := by
    apply countFin_mono
    intro i hi
    simp only [voteInter, Bool.and_eq_true] at hi
    exact hi.2
  have hhonest_pos : 0 < countFin n (voteInter (voteInter Q₁ Q₂) (voteNot faulty)) := by omega
  have ⟨i, hi⟩ := exists_of_countFin_pos n
    (voteInter (voteInter Q₁ Q₂) (voteNot faulty)) hhonest_pos
  simp only [voteInter, voteNot, Bool.and_eq_true, Bool.not_eq_true'] at hi
  exact ⟨i, hi.1.1, hi.1.2, hi.2⟩

/-! ============================================================================
    Part 2: Promise Theory Autonomous Scopes & Monotone Threshold Quorums (CALM)
    ============================================================================ -/

/-- Polarity of a Promise Theory promise: `+` (`give`) offers a behavior from the
    promisor's own autonomous scope; `-` (`use`) consumes an offered promise. -/
inductive PromisePolarity where
  | give
  | use
  deriving DecidableEq, Repr

/-- An autonomous Promise Theory endorsement edge from `promisor` to `promisee`. -/
structure EndorsementPromise (n : Nat) where
  promisor : Fin n
  promisee : Fin n
  polarity : PromisePolarity
  deriving DecidableEq, Repr

/-- A promise respects the Promise Theory autonomy principle iff a `give` promise
    only mutates the promisor's own endorsement bit (never another agent's bit). -/
def AutonomousGive {n : Nat} (p : EndorsementPromise n) : Prop :=
  p.polarity = .give

/-- Applying an autonomous `give` promise updates ONLY the promisor's own slot
    in the vote lattice (`voteSingleton p.promisor`). -/
def applyGivePromise {n : Nat} (s : VoteSet n) (p : EndorsementPromise n) : VoteSet n :=
  match p.polarity with
  | .give => voteJoin s (voteSingleton p.promisor)
  | .use  => s

/-- Autonomous Scope Isolation: applying a promise from `p.promisor` never alters
    any other agent `other ≠ p.promisor`'s endorsement bit (zero unilateral coercion). -/
theorem autonomous_promise_no_coercion {n : Nat} (s : VoteSet n)
    (p : EndorsementPromise n) (other : Fin n) (hne : other ≠ p.promisor) :
    applyGivePromise s p other = s other := by
  cases hp : p.polarity with
  | give =>
      simp only [applyGivePromise, hp, voteJoin, voteSingleton]
      have hdec : decide (other = p.promisor) = false := by
        simp [hne]
      rw [hdec, Bool.or_false]
  | use =>
      simp [applyGivePromise, hp]

/-- Applying two autonomous promises always commutes, regardless of delivery order. -/
theorem autonomous_promises_commute {n : Nat} (s : VoteSet n)
    (p₁ p₂ : EndorsementPromise n) :
    applyGivePromise (applyGivePromise s p₁) p₂ =
      applyGivePromise (applyGivePromise s p₂) p₁ := by
  cases h1 : p₁.polarity <;> cases h2 : p₂.polarity <;>
    simp only [applyGivePromise, h1, h2]
  · rw [voteJoin_assoc, voteJoin_comm (voteSingleton p₁.promisor), ← voteJoin_assoc]

/-- Applying an autonomous promise is inflationary in the vote lattice. -/
theorem applyGivePromise_inflationary {n : Nat} (s : VoteSet n) (p : EndorsementPromise n) :
    voteLe s (applyGivePromise s p) := by
  cases hp : p.polarity with
  | give =>
      simp only [applyGivePromise, hp]
      exact voteLe_join_left s (voteSingleton p.promisor)
  | use =>
      simp only [applyGivePromise, hp]
      exact voteLe_refl s

/-- Three-valued LVar-style monotone threshold observation (`#notYetFinal` vs `#reached`). -/
inductive ThresholdObs where
  | notYetFinal
  | reached
  deriving DecidableEq, Repr

/-- Monotone threshold quorum predicate: at least `k` autonomous agents have endorsed. -/
def quorumReached {n : Nat} (k : Nat) (s : VoteSet n) : Prop :=
  countFin n s ≥ k

/-- Executable monotone threshold read returning `notYetFinal` below `k` and `reached` at `≥ k`. -/
def readThresholdQuorum {n : Nat} (k : Nat) (s : VoteSet n) : ThresholdObs :=
  if countFin n s ≥ k then .reached else .notYetFinal

theorem readThresholdQuorum_eq_reached_iff {n : Nat} (k : Nat) (s : VoteSet n) :
    readThresholdQuorum k s = .reached ↔ quorumReached k s := by
  unfold readThresholdQuorum quorumReached
  by_cases h : countFin n s ≥ k <;> simp [h]

/-- Monotonicity of threshold quorum: once `s₁ ≤ s₂`, `quorumReached k s₁ → quorumReached k s₂`. -/
theorem quorumReached_monotone {n : Nat} (k : Nat) {s₁ s₂ : VoteSet n}
    (hle : voteLe s₁ s₂) (hq : quorumReached k s₁) : quorumReached k s₂ :=
  Nat.le_trans hq (countFin_mono n hle)

/-- Threshold Non-Retraction (Persistence): once a monotone threshold quorum is reached,
    no subsequent batch of autonomous `give`-promises can ever retract it. -/
theorem threshold_quorum_persistent {n : Nat} (k : Nat) (s : VoteSet n) (ds : List (VoteSet n))
    (hq : quorumReached k s) :
    quorumReached k (applyVoteBatch s ds) ∧
      readThresholdQuorum k (applyVoteBatch s ds) = .reached := by
  have hq' := quorumReached_monotone k (applyVoteBatch_inflationary s ds) hq
  exact ⟨hq', (readThresholdQuorum_eq_reached_iff k _).mpr hq'⟩

/-- CALM Coordination-Freedom of Monotone Threshold Quorums:
    two replicas receiving the same autonomous endorsement batches in opposite orders
    converge to the exact same `VoteSet` and `ThresholdObs` without any barrier. -/
theorem threshold_quorum_calm_order_independent {n : Nat} (k : Nat) (s : VoteSet n)
    (ds₁ ds₂ : List (VoteSet n)) :
    applyVoteBatch s (ds₁ ++ ds₂) = applyVoteBatch s (ds₂ ++ ds₁) ∧
      readThresholdQuorum k (applyVoteBatch s (ds₁ ++ ds₂)) =
        readThresholdQuorum k (applyVoteBatch s (ds₂ ++ ds₁)) := by
  have heq := applyVoteBatch_comm_batches s ds₁ ds₂
  exact ⟨heq, by rw [heq]⟩

/-- Monotone composition: conjunctive dual-threshold quorum (`k₁` on `s₁` AND `k₂` on `s₂`)
    remains monotone and persistent under arbitrary future arrivals. -/
theorem dual_threshold_quorum_monotone {n₁ n₂ : Nat} (k₁ k₂ : Nat)
    {a₁ b₁ : VoteSet n₁} {a₂ b₂ : VoteSet n₂}
    (h1 : voteLe a₁ b₁) (h2 : voteLe a₂ b₂)
    (hq : quorumReached k₁ a₁ ∧ quorumReached k₂ a₂) :
    quorumReached k₁ b₁ ∧ quorumReached k₂ b₂ :=
  ⟨quorumReached_monotone k₁ h1 hq.1, quorumReached_monotone k₂ h2 hq.2⟩

/-! ============================================================================
    Part 3: Commitment-Lane Signer Coordination & CALM Routing Soundness
    ============================================================================ -/

/-- CALM execution lane assigned by Zed's compiler verifier. -/
inductive CalmLane where
  | penMonotone
  | commitmentCoordinated
  deriving DecidableEq, Repr

/-- Operations classified across the Promise Theory monotone vs. commitment boundary. -/
inductive CoordOp where
  | giveEndorsement
  | thresholdQuorumRead
  | freezeCommit
  | negateAbsence
  | exclusiveSpend
  | epochAdvance
  deriving DecidableEq, Repr

/-- True iff `op` is provably monotone under the CALM theorem. -/
def isMonotoneOp : CoordOp → Bool
  | .giveEndorsement     => true
  | .thresholdQuorumRead => true
  | .freezeCommit        => false
  | .negateAbsence       => false
  | .exclusiveSpend      => false
  | .epochAdvance        => false

/-- Commitment-lane signer authority required to linearize non-monotone operations. -/
inductive CommitSigner where
  | singleOwner (ownerId : Nat)
  | quorum (threshold total faultBound : Nat)
  | witness (witnessId : Nat)
  | escrow (escrowId releaseThreshold total : Nat)
  deriving DecidableEq, Repr

/-- Fail-closed signer policy validator:
    - `singleOwner` and `witness` are structurally valid single authorities;
    - `quorum k n f` requires `0 < n`, `k ≤ n`, and Byzantine intersection `2 * k > n + f`;
    - `escrow _ k n` requires `0 < n`, `k ≤ n`, and strict majority `2 * k > n`. -/
def isValidSignerPolicy : CommitSigner → Bool
  | .singleOwner _ => true
  | .witness _     => true
  | .quorum k n f  => decide (0 < n ∧ k ≤ n ∧ 2 * k > n + f)
  | .escrow _ k n  => decide (0 < n ∧ k ≤ n ∧ 2 * k > n)

/-- Verified execution plan emitted by the CALM lane router. -/
structure RoutedPlan where
  lane : CalmLane
  needsBarrier : Bool
  signer : Option CommitSigner
  deriving DecidableEq, Repr

/-- CALM Lane Router:
    - Monotone Promise Theory ops (`giveEndorsement`, `thresholdQuorumRead`) route
      directly to `penMonotone` with `needsBarrier = false` and no signer required.
    - Non-monotone commitment ops MUST supply a validated `CommitSigner`; otherwise
      routing fails closed (`none`). -/
def routeOperation (op : CoordOp) (reqSigner : Option CommitSigner) : Option RoutedPlan :=
  if isMonotoneOp op then
    some { lane := .penMonotone, needsBarrier := false, signer := none }
  else
    match reqSigner with
    | none => none
    | some s =>
        if isValidSignerPolicy s then
          some { lane := .commitmentCoordinated, needsBarrier := true, signer := some s }
        else
          none

/-- Theorem: Every monotone Promise Theory operation routes to the coordination-free
    pen-lane with `needsBarrier = false`. -/
theorem monotone_op_routes_coordination_free (op : CoordOp) (reqSigner : Option CommitSigner)
    (hmono : isMonotoneOp op = true) :
    routeOperation op reqSigner =
      some { lane := .penMonotone, needsBarrier := false, signer := none } := by
  simp [routeOperation, hmono]

/-- Theorem: Every accepted non-monotone operation MUST execute on `commitmentCoordinated`
    with `needsBarrier = true` and a validated `CommitSigner`. -/
theorem nonmonotone_op_requires_barrier_and_valid_signer
    (op : CoordOp) (reqSigner : Option CommitSigner) (plan : RoutedPlan)
    (hnonmono : isMonotoneOp op = false)
    (hroute : routeOperation op reqSigner = some plan) :
    plan.lane = .commitmentCoordinated ∧
      plan.needsBarrier = true ∧
      ∃ s, plan.signer = some s ∧ isValidSignerPolicy s = true := by
  simp only [routeOperation, hnonmono] at hroute
  cases reqSigner with
  | none => simp at hroute
  | some s =>
      by_cases hv : isValidSignerPolicy s = true
      · simp [hv] at hroute
        subst hroute
        exact ⟨rfl, rfl, s, rfl, hv⟩
      · have hvf : isValidSignerPolicy s = false := Bool.eq_false_iff.mpr hv
        simp [hvf] at hroute

/-! ### Commitment-Lane Signer Agreement (Crash-Fault & Byzantine-Fault) -/

/-- A signer log records `(signer, epoch, value)` commitments issued by each agent. -/
abbrev SignerLog (n : Nat) (Epoch Val : Type) := Fin n → Epoch → Val → Prop

/-- An agent `i` is honest in `log` iff it never equivocates (signs at most one value
    per epoch). -/
def AgentHonest {n : Nat} {Epoch Val : Type} (log : SignerLog n Epoch Val) (i : Fin n) : Prop :=
  ∀ ep v₁ v₂, log i ep v₁ → log i ep v₂ → v₁ = v₂

/-- A quorum `Q : VoteSet n` certifies `(ep, v)` iff every member of `Q` signed `(ep, v)`. -/
def QuorumCertifies {n : Nat} {Epoch Val : Type}
    (log : SignerLog n Epoch Val) (Q : VoteSet n) (ep : Epoch) (v : Val) : Prop :=
  ∀ i : Fin n, Q i = true → log i ep v

/-- Majority Quorum Signer Safety (No Split-Brain):
    if all agents are honest and `2 * k > n`, any two quorums of size `≥ k` certifying
    values `v₁, v₂` in the same epoch MUST agree (`v₁ = v₂`). -/
theorem majority_quorum_signer_no_split_brain {n k : Nat} {Epoch Val : Type}
    {log : SignerLog n Epoch Val}
    (hhonest : ∀ i : Fin n, AgentHonest log i)
    {Q₁ Q₂ : VoteSet n} {ep : Epoch} {v₁ v₂ : Val}
    (hmaj : 2 * k > n)
    (hq1 : quorumReached k Q₁) (hq2 : quorumReached k Q₂)
    (hc1 : QuorumCertifies log Q₁ ep v₁) (hc2 : QuorumCertifies log Q₂ ep v₂) :
    v₁ = v₂ := by
  have hsum : countFin n Q₁ + countFin n Q₂ > n := by
    unfold quorumReached at hq1 hq2
    omega
  have ⟨i, hi1, hi2⟩ := quorum_intersection_majority hsum
  exact hhonest i ep v₁ v₂ (hc1 i hi1) (hc2 i hi2)

/-- Byzantine Quorum Signer Safety (No Split-Brain under up to `f` Equivocators):
    if at most `f` agents are faulty (`countFin n faulty ≤ f`), all non-faulty agents
    are honest, and `2 * k > n + f`, then any two quorums of size `≥ k` certifying
    `v₁, v₂` in the same epoch MUST agree (`v₁ = v₂`). -/
theorem bft_quorum_signer_no_split_brain {n k f : Nat} {Epoch Val : Type}
    {log : SignerLog n Epoch Val} {faulty : VoteSet n}
    (hfaulty : countFin n faulty ≤ f)
    (hhonest : ∀ i : Fin n, faulty i = false → AgentHonest log i)
    {Q₁ Q₂ : VoteSet n} {ep : Epoch} {v₁ v₂ : Val}
    (hbft : 2 * k > n + f)
    (hq1 : quorumReached k Q₁) (hq2 : quorumReached k Q₂)
    (hc1 : QuorumCertifies log Q₁ ep v₁) (hc2 : QuorumCertifies log Q₂ ep v₂) :
    v₁ = v₂ := by
  have hsum : countFin n Q₁ + countFin n Q₂ > n + f := by
    unfold quorumReached at hq1 hq2
    omega
  have ⟨i, hi1, hi2, hnotf⟩ := quorum_intersection_bft hsum hfaulty
  exact hhonest i hnotf ep v₁ v₂ (hc1 i hi1) (hc2 i hi2)

/-- Single-Owner Linearizability: if a commitment lane is governed by a single honest
    owner, any two commitments in the same epoch are identical. -/
theorem single_owner_linearizable {n : Nat} {Epoch Val : Type}
    {log : SignerLog n Epoch Val} (owner : Fin n)
    (hhonest : AgentHonest log owner) {ep : Epoch} {v₁ v₂ : Val}
    (h1 : log owner ep v₁) (h2 : log owner ep v₂) :
    v₁ = v₂ :=
  hhonest ep v₁ v₂ h1 h2

/-! ### Pen-Lane to Commitment-Lane Freeze Bridge -/

/-- Hybrid Promise-Quorum + Commitment-Lane state:
    `votes` evolves monotonically on the coordination-free pen-lane;
    `frozenVal` is sealed once via a commitment-lane barrier when `quorumReached k votes`. -/
structure HybridQuorumState (n : Nat) (Val : Type) where
  votes : VoteSet n
  frozenVal : Option Val

/-- Pen-lane step: merge an autonomous `give`-promise delta without touching `frozenVal`. -/
def hybridPenMerge {n : Nat} {Val : Type} (st : HybridQuorumState n Val)
    (delta : VoteSet n) : HybridQuorumState n Val :=
  { st with votes := voteJoin st.votes delta }

/-- Commitment-lane barrier step: seal `v` iff unfrozen and monotone threshold `k` is met. -/
def hybridCommitFreeze {n : Nat} {Val : Type} (k : Nat) (st : HybridQuorumState n Val)
    (v : Val) : HybridQuorumState n Val :=
  match st.frozenVal with
  | some _ => st
  | none   => if countFin n st.votes ≥ k then { st with frozenVal := some v } else st

/-- Bridge Immutability & Persistence Theorem:
    once `hybridCommitFreeze` seals `v` at threshold `k`, any subsequent batch of
    pen-lane `give`-promises AND any subsequent `hybridCommitFreeze` attempt with a
    competing value `v₂` preserves BOTH `quorumReached k` AND `frozenVal = some v`. -/
theorem hybrid_bridge_freeze_immutable {n : Nat} {Val : Type} (k : Nat)
    (st : HybridQuorumState n Val) (v v₂ : Val) (lateDeltas : List (VoteSet n))
    (hunfrozen : st.frozenVal = none) (hq : quorumReached k st.votes) :
    let st₁ := hybridCommitFreeze k st v
    let st₂ := lateDeltas.foldl hybridPenMerge st₁
    let st₃ := hybridCommitFreeze k st₂ v₂
    st₁.frozenVal = some v ∧
      quorumReached k st₂.votes ∧
      st₂.frozenVal = some v ∧
      st₃.frozenVal = some v := by
  have hfold : ∀ (s : HybridQuorumState n Val) (ds : List (VoteSet n)),
      (ds.foldl hybridPenMerge s).frozenVal = s.frozenVal ∧
      voteLe s.votes (ds.foldl hybridPenMerge s).votes := by
    intro s ds
    induction ds generalizing s with
    | nil => exact ⟨rfl, voteLe_refl s.votes⟩
    | cons d ds ih =>
        simp only [List.foldl_cons]
        have ⟨hf, hle⟩ := ih (hybridPenMerge s d)
        exact ⟨hf, voteLe_trans (voteLe_join_left s.votes d) hle⟩
  have hst1 : hybridCommitFreeze k st v = { st with frozenVal := some v } := by
    unfold hybridCommitFreeze quorumReached at *
    simp [hunfrozen, hq]
  dsimp only
  rw [hst1]
  have ⟨hf2, hle2⟩ := hfold { st with frozenVal := some v } lateDeltas
  have hq2 : quorumReached k (lateDeltas.foldl hybridPenMerge { st with frozenVal := some v }).votes :=
    quorumReached_monotone k hle2 hq
  have hf3 : (hybridCommitFreeze k
      (lateDeltas.foldl hybridPenMerge { st with frozenVal := some v }) v₂).frozenVal = some v := by
    unfold hybridCommitFreeze
    rw [hf2]
    exact hf2
  exact ⟨rfl, hq2, hf2, hf3⟩

/-! ============================================================================
    Part 4: Concrete Negative-Control Refutation Theorems
    ============================================================================ -/

/-- Negative Control 1 (Non-Majority Quorum Split-Brain):
    When `2 * k ≤ n` (concrete witness: `n = 4, k = 2`), two disjoint quorums of size `k`
    certify conflicting values `0 ≠ 1` in the same epoch even though EVERY signer is honest. -/
theorem neg_ctrl_non_majority_quorum_split_brain :
    ∃ (log : SignerLog 4 Nat Nat) (Q₁ Q₂ : VoteSet 4),
      (∀ i : Fin 4, AgentHonest log i) ∧
      quorumReached 2 Q₁ ∧
      quorumReached 2 Q₂ ∧
      QuorumCertifies log Q₁ 0 0 ∧
      QuorumCertifies log Q₂ 0 1 ∧
      (0 : Nat) ≠ 1 := by
  let Q₁ : VoteSet 4 := fun i => decide (i.val < 2)
  let Q₂ : VoteSet 4 := fun i => decide (i.val ≥ 2)
  let log : SignerLog 4 Nat Nat := fun i _ v =>
    if i.val < 2 then v = 0 else v = 1
  refine ⟨log, Q₁, Q₂, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro i _ v₁ v₂ h1 h2
    dsimp only [log] at h1 h2
    by_cases hlt : i.val < 2 <;> simp [hlt] at h1 h2 <;> omega
  · unfold quorumReached; decide
  · unfold quorumReached; decide
  · intro i hi
    dsimp only [Q₁, log] at hi ⊢
    have hlt : i.val < 2 := of_decide_eq_true hi
    simp [hlt]
  · intro i hi
    dsimp only [Q₂, log] at hi ⊢
    have hge : i.val ≥ 2 := of_decide_eq_true hi
    have hnot : ¬ (i.val < 2) := by omega
    simp [hnot]

/-- Negative Control 2 (Insufficient BFT Threshold Split-Brain under 1 Equivocator):
    When `n = 3, f = 1, k = 2`, strict majority `2 * k > n` holds (`4 > 3`),
    yet `2 * k > n + f` fails (`4 ≤ 4`). A single faulty signer (`i = 1`) suffices
    for two size-2 quorums to certify conflicting values `0 ≠ 1` in epoch `0`. -/
theorem neg_ctrl_byzantine_threshold_too_low_split_brain :
    ∃ (log : SignerLog 3 Nat Nat) (faulty Q₁ Q₂ : VoteSet 3),
      countFin 3 faulty ≤ 1 ∧
      (∀ i : Fin 3, faulty i = false → AgentHonest log i) ∧
      quorumReached 2 Q₁ ∧
      quorumReached 2 Q₂ ∧
      QuorumCertifies log Q₁ 0 0 ∧
      QuorumCertifies log Q₂ 0 1 ∧
      (0 : Nat) ≠ 1 := by
  let faulty : VoteSet 3 := fun i => decide (i.val = 1)
  let Q₁ : VoteSet 3 := fun i => decide (i.val = 0 ∨ i.val = 1)
  let Q₂ : VoteSet 3 := fun i => decide (i.val = 1 ∨ i.val = 2)
  let log : SignerLog 3 Nat Nat := fun i _ v =>
    if i.val = 0 then v = 0
    else if i.val = 1 then True
    else v = 1
  refine ⟨log, faulty, Q₁, Q₂, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · decide
  · intro i hnf _ v₁ v₂ h1 h2
    dsimp only [faulty] at hnf
    have hne1 : i.val ≠ 1 := of_decide_eq_false hnf
    dsimp only [log] at h1 h2
    by_cases h0 : i.val = 0
    · simp [h0] at h1 h2; omega
    · simp [h0, hne1] at h1 h2; omega
  · unfold quorumReached; decide
  · unfold quorumReached; decide
  · intro i hi
    dsimp only [Q₁, log] at hi ⊢
    have hor : i.val = 0 ∨ i.val = 1 := of_decide_eq_true hi
    cases hor with
    | inl h0 => simp [h0]
    | inr h1 => simp [h1]
  · intro i hi
    dsimp only [Q₂, log] at hi ⊢
    have hor : i.val = 1 ∨ i.val = 2 := of_decide_eq_true hi
    cases hor with
    | inl h1 => simp [h1]
    | inr h2 => simp [h2]

/-- Negative Control 3 (Absence/Negation Check Is Non-Monotone):
    Testing whether agent `0` has NOT endorsed (`voteNot s ⟨0, _⟩`) flips from `true` to
    `false` along a monotone lattice step `s₁ ≤ s₂`, refuting coordination-free execution. -/
theorem neg_ctrl_absence_check_non_monotone :
    ∃ (s₁ s₂ : VoteSet 2),
      voteLe s₁ s₂ ∧
      voteNot s₁ ⟨0, by decide⟩ = true ∧
      voteNot s₂ ⟨0, by decide⟩ = false := by
  refine ⟨voteBot 2, voteSingleton ⟨0, by decide⟩, voteBot_le _, rfl, rfl⟩

/-- Negative Control 4 (Uncoordinated Freeze Delivery-Order Race):
    Freezing the current vote count without a barrier yields different committed tallies
    depending on whether endorsement `d` arrives before or after the freeze (`0 ≠ 1`). -/
theorem neg_ctrl_uncoordinated_freeze_race :
    let s₀ : VoteSet 2 := voteBot 2
    let d : VoteSet 2 := voteSingleton ⟨0, by decide⟩
    let freezeBefore := countFin 2 s₀
    let freezeAfter := countFin 2 (voteJoin s₀ d)
    freezeBefore ≠ freezeAfter := by
  decide

/-- Negative Control 5 (Fail-Closed Rejection of Invalid Signers):
    Attempting to route a non-monotone commitment operation (`freezeCommit`) with either
    no signer or an invalid non-majority quorum signer (`quorum 2 4 0`, where `2*2 ≤ 4`)
    or an under-provisioned BFT signer (`quorum 2 3 1`, where `2*2 ≤ 3+1`) is rejected (`none`). -/
theorem neg_ctrl_invalid_signer_rejected_fail_closed :
    routeOperation .freezeCommit none = none ∧
      routeOperation .freezeCommit (some (.quorum 2 4 0)) = none ∧
      routeOperation .freezeCommit (some (.quorum 2 3 1)) = none := by
  decide

/-! ============================================================================
    Part 5: Master Soundness Theorem & Kernel-Checked Executable Witnesses
    ============================================================================ -/

/-- Master Soundness Theorem (`promise_theory_quorum_signer_calm_master_sound`):
    Unifies:
      (1) Promise Theory autonomous scope isolation and order-independent vote confluence,
      (2) Monotone threshold quorum persistence (no retraction under late arrivals),
      (3) CALM fail-closed lane routing (monotone → pen-lane, non-monotone → barrier + signer),
      (4) Byzantine-resilient commitment-lane signer agreement (`2*k > n + f` ⇒ `v₁ = v₂`),
      (5) Hybrid pen-to-commitment freeze bridge immutability. -/
theorem promise_theory_quorum_signer_calm_master_sound
    -- (1) Autonomous Promise Scope & Confluence
    {n : Nat} (s : VoteSet n) (p : EndorsementPromise n) (other : Fin n)
    (hne : other ≠ p.promisor) (ds₁ ds₂ : List (VoteSet n))
    -- (2) Monotone Threshold Quorum Persistence
    (k : Nat) (hq : quorumReached k s)
    -- (3) CALM Lane Routing
    (monoOp nonMonoOp : CoordOp) (reqSigner : Option CommitSigner) (plan : RoutedPlan)
    (hmono : isMonotoneOp monoOp = true)
    (hnonmono : isMonotoneOp nonMonoOp = false)
    (hroute : routeOperation nonMonoOp reqSigner = some plan)
    -- (4) BFT Commitment-Lane Signer Agreement
    {f : Nat} {Epoch Val : Type} {log : SignerLog n Epoch Val} {faulty Q₁ Q₂ : VoteSet n}
    {ep : Epoch} {v₁ v₂ : Val}
    (hfaulty : countFin n faulty ≤ f)
    (hhonest : ∀ i : Fin n, faulty i = false → AgentHonest log i)
    (hbft : 2 * k > n + f)
    (hq1 : quorumReached k Q₁) (hq2 : quorumReached k Q₂)
    (hc1 : QuorumCertifies log Q₁ ep v₁) (hc2 : QuorumCertifies log Q₂ ep v₂)
    -- (5) Hybrid Pen-to-Commitment Freeze Bridge
    (st : HybridQuorumState n Val) (vSeal vLate : Val)
    (hunfrozen : st.frozenVal = none) (hqst : quorumReached k st.votes) :
    -- Conclusions:
    (applyGivePromise s p other = s other ∧
      applyVoteBatch s (ds₁ ++ ds₂) = applyVoteBatch s (ds₂ ++ ds₁)) ∧
    (quorumReached k (applyVoteBatch s ds₁) ∧
      readThresholdQuorum k (applyVoteBatch s ds₁) = .reached) ∧
    (routeOperation monoOp reqSigner =
        some { lane := .penMonotone, needsBarrier := false, signer := none } ∧
      plan.lane = .commitmentCoordinated ∧
      plan.needsBarrier = true ∧
      ∃ sg, plan.signer = some sg ∧ isValidSignerPolicy sg = true) ∧
    (v₁ = v₂) ∧
    ((hybridCommitFreeze k st vSeal).frozenVal = some vSeal ∧
      quorumReached k (ds₁.foldl hybridPenMerge (hybridCommitFreeze k st vSeal)).votes ∧
      (hybridCommitFreeze k (ds₁.foldl hybridPenMerge (hybridCommitFreeze k st vSeal)) vLate).frozenVal =
        some vSeal) := by
  have h1a := autonomous_promise_no_coercion s p other hne
  have h1b := applyVoteBatch_comm_batches s ds₁ ds₂
  have h2 := threshold_quorum_persistent k s ds₁ hq
  have h3a := monotone_op_routes_coordination_free monoOp reqSigner hmono
  have h3b := nonmonotone_op_requires_barrier_and_valid_signer nonMonoOp reqSigner plan hnonmono hroute
  have h4 := bft_quorum_signer_no_split_brain hfaulty hhonest hbft hq1 hq2 hc1 hc2
  have h5 := hybrid_bridge_freeze_immutable k st vSeal vLate ds₁ hunfrozen hqst
  exact ⟨⟨h1a, h1b⟩, h2, ⟨h3a, h3b.1, h3b.2.1, h3b.2.2⟩, h4, ⟨h5.1, h5.2.1, h5.2.2.2⟩⟩

/-! ### Kernel-Checked Executable Sanity Witnesses (`rfl`) -/

example : routeOperation .thresholdQuorumRead none =
    some { lane := .penMonotone, needsBarrier := false, signer := none } := rfl

example : routeOperation .freezeCommit (some (.quorum 3 4 1)) =
    some { lane := .commitmentCoordinated, needsBarrier := true, signer := some (.quorum 3 4 1) } := rfl

example : routeOperation .exclusiveSpend (some (.escrow 7 2 3)) =
    some { lane := .commitmentCoordinated, needsBarrier := true, signer := some (.escrow 7 2 3) } := rfl

example : routeOperation .freezeCommit (some (.quorum 2 4 0)) = none := rfl

end ZedVerify.PromiseTheoryQuorumSignerCalmSound

#print axioms ZedVerify.PromiseTheoryQuorumSignerCalmSound.promise_theory_quorum_signer_calm_master_sound
