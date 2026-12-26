/-
  Wave 73 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/CalmDistributedCommitmentSignerLatticeSound.lean

  Hellerstein Complete CALM Pen-Lane vs. Commitment-Lane Classification,
  Explicit Commitment Signers, and `#lost` Partition Atom Propagation:
  Formalizes and machine-proves the complete distributed CALM execution model
  for Zed's cluster runtime:

    1. Bounded join-semilattice (`JoinLattice`) and fault-lifted lattice
       (`FaultVal α` with absorbing `#lost` partition atom) preserving
       associativity, commutativity, idempotence, bottom identity, and
       order-independent fold convergence (`foldFaultJoin`).
    2. Hellerstein Complete CALM lane classification (`CalmLane`: `penLane` vs.
       `commitmentLane`) and explicit 4-variant commitment signers
       (`CommitmentSigner`: `singleOwner`, `quorum`, `escrow`, `witness`)
       with fail-closed static pipeline verification (`verifyPipeline`).
    3. Signer safety invariants:
       - Strict-majority quorum intersection (pigeonhole no-split-brain proof
         over finite voter sets `0..total-1`),
       - Escrow local-spend global budget conservation,
       - Single-owner unique authority,
       - Witness epoch monotonicity.
    4. Distributed cluster graph (`ClusterNode`, `ClusterEdge`, `EdgeStatus`),
       `#lost` partition atom injection across partitioned edges or lost nodes,
       multi-hop path propagation (`lost_propagates_along_path`), and healthy
       path preservation (`healthy_path_preserves_val`).
    5. Fail-closed commitment-lane execution (`commitStep`) proving that
       `#lost`-tainted inputs always propagate `.lost` and never silently
       commit, and invalid/forged signer attestations are rejected.
    6. Concrete decidable positive witnesses (`rfl`/`decide`) and 4 negative-control
       counterexample theorems (unguarded non-monotone pen-lane retraction,
       non-majority quorum split-brain, partitioned-edge `#lost` taint blocking
       commit, and forged owner / over-budget escrow / stale witness rejection).
    7. Zero-trust kernel axiom audits via `#guard_msgs in #print axioms`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/CalmDistributedCommitmentSignerLatticeSound.lean
-/

namespace ZedVerify.CalmDistributedCommitmentSignerLatticeSound

/-! ## Section 1: Join-Semilattice & Fault-Lifted `#lost` Partition Atom Lattice -/

/-- Decidable bounded join-semilattice over a carrier `α`. -/
structure JoinLattice (α : Type) where
  bot  : α
  join : α → α → α
  leq  : α → α → Bool
  join_assoc : ∀ a b c, join (join a b) c = join a (join b c)
  join_comm  : ∀ a b, join a b = join b a
  join_idem  : ∀ a, join a a = a
  join_bot_l : ∀ a, join bot a = a
  leq_iff    : ∀ a b, leq a b = true ↔ join a b = b

/-- Canonical `Nat` max join-semilattice (`bot = 0`, `join = max`). -/
def natMaxLattice : JoinLattice Nat where
  bot := 0
  join := Nat.max
  leq := fun a b => decide (a ≤ b)
  join_assoc := by
    intro a b c
    by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c <;>
      simp [Nat.max_def, hab, hbc, hac] <;> omega
  join_comm := by
    intro a b
    simp only [Nat.max_def]
    split <;> split <;> omega
  join_idem := by
    intro a
    simp only [Nat.max_def]
    split <;> omega
  join_bot_l := by
    intro a
    simp only [Nat.max_def]
    split <;> omega
  leq_iff := by
    intro a b
    simp only [decide_eq_true_eq, Nat.max_def]
    split <;> omega

/-- Fault-lifted lattice carrier adding Zed's explicit `#lost` partition atom
    as an absorbing top element (`⊤_lost`). -/
inductive FaultVal (α : Type) where
  | val (v : α)
  | lost
  deriving DecidableEq, Repr

/-- Join on `FaultVal α`: `#lost` is absorbing on both sides; healthy values
    join via the underlying join-semilattice `L`. -/
def faultJoin {α : Type} (L : JoinLattice α) : FaultVal α → FaultVal α → FaultVal α
  | .lost, _     => .lost
  | _,     .lost => .lost
  | .val a, .val b => .val (L.join a b)

/-- Partial order on `FaultVal α`: every value is `≤ #lost`, `#lost` is only
    `≤ #lost`, and healthy values compare via `L.leq`. -/
def faultLeq {α : Type} (L : JoinLattice α) : FaultVal α → FaultVal α → Bool
  | _,     .lost  => true
  | .lost, .val _ => false
  | .val a, .val b => L.leq a b

theorem faultJoin_lost_left {α : Type} (L : JoinLattice α) (x : FaultVal α) :
    faultJoin L .lost x = .lost := by
  cases x <;> rfl

theorem faultJoin_lost_right {α : Type} (L : JoinLattice α) (x : FaultVal α) :
    faultJoin L x .lost = .lost := by
  cases x <;> rfl

theorem faultJoin_assoc {α : Type} (L : JoinLattice α) (a b c : FaultVal α) :
    faultJoin L (faultJoin L a b) c = faultJoin L a (faultJoin L b c) := by
  cases a <;> cases b <;> cases c <;> simp [faultJoin, L.join_assoc]

theorem faultJoin_comm {α : Type} (L : JoinLattice α) (a b : FaultVal α) :
    faultJoin L a b = faultJoin L b a := by
  cases a <;> cases b <;> simp [faultJoin, L.join_comm]

theorem faultJoin_idem {α : Type} (L : JoinLattice α) (a : FaultVal α) :
    faultJoin L a a = a := by
  cases a <;> simp [faultJoin, L.join_idem]

theorem faultJoin_bot_left {α : Type} (L : JoinLattice α) (a : FaultVal α) :
    faultJoin L (.val L.bot) a = a := by
  cases a <;> simp [faultJoin, L.join_bot_l]

theorem faultLeq_iff_join {α : Type} (L : JoinLattice α) (a b : FaultVal α) :
    faultLeq L a b = true ↔ faultJoin L a b = b := by
  cases a with
  | lost =>
    cases b with
    | lost => simp [faultLeq, faultJoin]
    | val vb => simp [faultLeq, faultJoin]
  | val va =>
    cases b with
    | lost => simp [faultLeq, faultJoin]
    | val vb =>
      simp only [faultLeq, faultJoin, FaultVal.val.injEq]
      exact L.leq_iff va vb

/-- `FaultVal α` is itself a lawful `JoinLattice` with bottom `.val L.bot`
    and absorbing top `.lost`. -/
def faultLattice {α : Type} (L : JoinLattice α) : JoinLattice (FaultVal α) where
  bot := .val L.bot
  join := faultJoin L
  leq := faultLeq L
  join_assoc := faultJoin_assoc L
  join_comm := faultJoin_comm L
  join_idem := faultJoin_idem L
  join_bot_l := faultJoin_bot_left L
  leq_iff := faultLeq_iff_join L

/-- Fold a list of lattice messages into an accumulator using `faultJoin`. -/
def foldFaultJoin {α : Type} (L : JoinLattice α) (init : FaultVal α) :
    List (FaultVal α) → FaultVal α
  | []      => init
  | x :: xs => foldFaultJoin L (faultJoin L init x) xs

theorem foldFaultJoin_shift {α : Type} (L : JoinLattice α)
    (init a : FaultVal α) (xs : List (FaultVal α)) :
    foldFaultJoin L (faultJoin L init a) xs = faultJoin L a (foldFaultJoin L init xs) := by
  induction xs generalizing init with
  | nil =>
    exact faultJoin_comm L init a
  | cons y ys ih =>
    simp only [foldFaultJoin]
    have hre : faultJoin L (faultJoin L init a) y = faultJoin L (faultJoin L init y) a := by
      rw [faultJoin_assoc, faultJoin_comm L a y, ← faultJoin_assoc]
    rw [hre]
    exact ih (faultJoin L init y)

/-- Order-independence (swap invariance) of `foldFaultJoin`: swapping any two
    adjacent incoming messages yields the exact same lattice state. -/
theorem foldFaultJoin_swap {α : Type} (L : JoinLattice α)
    (init x y : FaultVal α) (xs : List (FaultVal α)) :
    foldFaultJoin L init (x :: y :: xs) = foldFaultJoin L init (y :: x :: xs) := by
  simp only [foldFaultJoin]
  have h : faultJoin L (faultJoin L init x) y = faultJoin L (faultJoin L init y) x := by
    rw [faultJoin_assoc, faultJoin_comm L x y, ← faultJoin_assoc]
  rw [h]

/-- Duplicate-invariance (idempotence) of `foldFaultJoin`: receiving the same
    message twice produces the exact same lattice state as receiving it once. -/
theorem foldFaultJoin_dup {α : Type} (L : JoinLattice α)
    (init x : FaultVal α) (xs : List (FaultVal α)) :
    foldFaultJoin L init (x :: x :: xs) = foldFaultJoin L init (x :: xs) := by
  simp only [foldFaultJoin]
  rw [faultJoin_assoc, faultJoin_idem]

/-- Absorption of `#lost` in `foldFaultJoin`: once `#lost` enters the accumulator,
    no subsequent messages can erase it. -/
theorem foldFaultJoin_lost_init {α : Type} (L : JoinLattice α) (xs : List (FaultVal α)) :
    foldFaultJoin L .lost xs = .lost := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [foldFaultJoin, faultJoin_lost_left]
    exact ih

/-- If `#lost` appears anywhere in the message stream, `foldFaultJoin` outputs `#lost`. -/
theorem foldFaultJoin_mem_lost {α : Type} (L : JoinLattice α)
    (init : FaultVal α) (xs : List (FaultVal α)) (hlost : FaultVal.lost ∈ xs) :
    foldFaultJoin L init xs = .lost := by
  induction xs generalizing init with
  | nil => cases hlost
  | cons y ys ih =>
    simp only [foldFaultJoin]
    cases hlost with
    | head =>
      rw [faultJoin_lost_right]
      exact foldFaultJoin_lost_init L ys
    | tail _ hmem =>
      exact ih (faultJoin L init y) hmem

/-- Concatenation law for `foldFaultJoin`. -/
theorem foldFaultJoin_append {α : Type} (L : JoinLattice α)
    (init : FaultVal α) (xs ys : List (FaultVal α)) :
    foldFaultJoin L init (xs ++ ys) = foldFaultJoin L (foldFaultJoin L init xs) ys := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, foldFaultJoin]
    exact ih (faultJoin L init x)

/-- Reversing a message stream yields the exact same `foldFaultJoin` result
    (strong eventual consistency under arbitrary delivery order). -/
theorem foldFaultJoin_reverse {α : Type} (L : JoinLattice α)
    (init : FaultVal α) (xs : List (FaultVal α)) :
    foldFaultJoin L init xs.reverse = foldFaultJoin L init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, foldFaultJoin_append, foldFaultJoin]
    rw [ih init, faultJoin_comm, ← foldFaultJoin_shift L init x xs]

/-! ## Section 2: Hellerstein Complete CALM Lane Classification & Commitment Signers -/

/-- Operator monotonicity classification under the CALM theorem. -/
inductive OpMonotonicity where
  | monotone
  | nonMonotone
  deriving DecidableEq, Repr

/-- Execution lane in Hellerstein's Complete CALM architecture:
    - `penLane`: coordination-free monotone execution (zero barriers, zero signers).
    - `commitmentLane`: non-monotone execution gated by an explicit commitment signer. -/
inductive CalmLane where
  | penLane
  | commitmentLane
  deriving DecidableEq, Repr

/-- Explicit commitment signer kinds for commitment-lane barriers. -/
inductive CommitmentSigner where
  /-- Unique single-owner authority identified by `ownerId`. -/
  | singleOwner (ownerId : Nat)
  /-- Strict-majority quorum requiring `required` distinct voters out of `total`. -/
  | quorum (required : Nat) (total : Nat)
  /-- Partitioned escrow share: replica `replicaId` holds `budget` out of `totalBudget`. -/
  | escrow (replicaId : Nat) (budget : Nat) (totalBudget : Nat)
  /-- External witness authority `witnessId` sealing epoch `minEpoch`. -/
  | witness (witnessId : Nat) (minEpoch : Nat)
  deriving DecidableEq, Repr

/-- Canonical CALM lane assignment from operator monotonicity. -/
def classifyLane : OpMonotonicity → CalmLane
  | .monotone    => .penLane
  | .nonMonotone => .commitmentLane

/-- Decidable static validity predicate for each commitment signer variant. -/
def signerValid : CommitmentSigner → Bool
  | .singleOwner _ => true
  | .quorum req tot =>
    decide (tot > 0) && decide (req > 0) && decide (req ≤ tot) && decide (2 * req > tot)
  | .escrow _ budget totalBudget =>
    decide (totalBudget > 0) && decide (budget ≤ totalBudget)
  | .witness _ minEpoch =>
    decide (minEpoch > 0)

/-- An operator node annotated with its monotonicity, assigned lane, and optional signer. -/
structure SignedOp where
  opId         : Nat
  mono         : OpMonotonicity
  assignedLane : CalmLane
  signer       : Option CommitmentSigner
  deriving DecidableEq, Repr

/-- Fail-closed static CALM verifier for a single operator:
    - `.monotone` ops must run in `.penLane` with `signer = none` (zero coordination).
    - `.nonMonotone` ops must run in `.commitmentLane` with a valid `CommitmentSigner`. -/
def verifySignedOp (op : SignedOp) : Bool :=
  match op.mono with
  | .monotone =>
    (op.assignedLane == .penLane) && op.signer.isNone
  | .nonMonotone =>
    (op.assignedLane == .commitmentLane) &&
    match op.signer with
    | some s => signerValid s
    | none   => false

/-- Fail-closed static CALM verifier for an entire distributed pipeline. -/
def verifyPipeline (ops : List SignedOp) : Bool :=
  ops.all verifySignedOp

/-- **CALM Dichotomy Theorem**: Any verified operator satisfies exact lane
    classification (`assignedLane = classifyLane mono`), with zero signers on
    pen-lane monotone ops and a statically valid signer on commitment-lane
    non-monotone ops. -/
theorem verifySignedOp_dichotomy (op : SignedOp) (h : verifySignedOp op = true) :
    op.assignedLane = classifyLane op.mono ∧
    (op.mono = .monotone → op.signer = none) ∧
    (op.mono = .nonMonotone → ∃ s, op.signer = some s ∧ signerValid s = true) := by
  cases hm : op.mono with
  | monotone =>
    simp only [verifySignedOp, hm, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hlane, hnone⟩
    refine ⟨by simp [classifyLane, hlane], ?_, ?_⟩
    · intro _
      cases hs : op.signer with
      | none => rfl
      | some _ => simp [hs] at hnone
    · intro hc; cases hc
  | nonMonotone =>
    simp only [verifySignedOp, hm, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hlane, hsig⟩
    refine ⟨by simp [classifyLane, hlane], ?_, ?_⟩
    · intro hc; cases hc
    · intro _
      cases hs : op.signer with
      | none => simp [hs] at hsig
      | some s =>
        simp only [hs] at hsig
        exact ⟨s, rfl, hsig⟩

theorem verifyPipeline_forall (ops : List SignedOp) (h : verifyPipeline ops = true) :
    ∀ op ∈ ops, verifySignedOp op = true := by
  intro op hmem
  exact List.all_eq_true.mp h op hmem

/-! ## Section 3: Commitment Signer Safety Invariants (Quorum, Escrow, Owner, Witness) -/

/-- Check that every element of `xs` is strictly less than `bound`. -/
def allLt (bound : Nat) (xs : List Nat) : Bool :=
  xs.all (fun x => decide (x < bound))

/-- Check that `xs` has no duplicate elements (decidable). -/
def noDupBool : List Nat → Bool
  | []      => true
  | x :: xs => !(xs.contains x) && noDupBool xs

/-- Check whether two lists share at least one common element. -/
def listsIntersect (xs ys : List Nat) : Bool :=
  xs.any (fun x => ys.contains x)

theorem contains_eq_true_iff_mem (xs : List Nat) (x : Nat) :
    xs.contains x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

/-- Disjoint predicates over `univ` have filter lengths summing to at most `univ.length`. -/
private theorem filter_sub_length_add (univ : List Nat) (p q : Nat → Bool)
    (hdisj : ∀ u ∈ univ, !(p u && q u) = true) :
    (univ.filter p).length + (univ.filter q).length ≤ univ.length := by
  induction univ with
  | nil => simp
  | cons u us ih =>
    have hdisj_u := hdisj u (List.mem_cons_self ..)
    have hdisj_us : ∀ v ∈ us, !(p v && q v) = true :=
      fun v hv => hdisj v (List.mem_cons_of_mem u hv)
    have hih := ih hdisj_us
    cases hp : p u <;> cases hq : q u
    · simp [List.filter, hp, hq]; omega
    · simp [List.filter, hp, hq]; omega
    · simp [List.filter, hp, hq]; omega
    · simp [hp, hq] at hdisj_u

/-- Monotonicity of `List.filter` length under pointwise predicate implication. -/
private theorem filter_length_mono (l : List Nat) (p q : Nat → Bool)
    (himp : ∀ a, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons u us ih =>
    cases hp : p u with
    | false =>
      cases hq : q u <;> simp [List.filter, hp, hq] <;> omega
    | true =>
      have hq : q u = true := himp u hp
      simp [List.filter, hp, hq]
      omega

/-- Strict `+1` increase in `List.filter` length when `q` holds on an element `x ∈ l`
    where `p` is false and `p → q` pointwise. -/
private theorem filter_length_strict_add_one (l : List Nat) (p q : Nat → Bool) (x : Nat)
    (hx : x ∈ l) (hpx : p x = false) (hqx : q x = true)
    (himp : ∀ a, p a = true → q a = true) :
    (l.filter p).length + 1 ≤ (l.filter q).length := by
  induction l with
  | nil => cases hx
  | cons u us ih =>
    cases hx with
    | head =>
      simp only [List.filter, hpx, hqx, List.length_cons]
      have hle := filter_length_mono us p q himp
      omega
    | tail _ hmem =>
      have hih := ih hmem
      cases hp : p u with
      | false =>
        cases hq : q u <;> simp [List.filter, hp, hq] <;> omega
      | true =>
        have hq : q u = true := himp u hp
        simp [List.filter, hp, hq]
        omega

/-- Every element of a duplicate-free list `xs` whose elements all belong to `univ`
    is counted at least once in `univ.filter (xs.contains ·)`. -/
private theorem length_le_filter_of_nodup_subset (xs univ : List Nat)
    (hnodup : noDupBool xs = true)
    (hsub : ∀ x ∈ xs, x ∈ univ) :
    xs.length ≤ (univ.filter (fun u => xs.contains u)).length := by
  induction xs generalizing univ with
  | nil => simp
  | cons x xs ih =>
    simp only [noDupBool, Bool.and_eq_true, Bool.not_eq_true'] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup_xs⟩
    have hx_in : x ∈ univ := hsub x (List.mem_cons_self ..)
    have hxs_sub : ∀ y ∈ xs, y ∈ univ := fun y hy => hsub y (List.mem_cons_of_mem x hy)
    have hih := ih univ hnodup_xs hxs_sub
    have hqx : (x :: xs).contains x = true := by
      simp
    have himp : ∀ a, xs.contains a = true → (x :: xs).contains a = true := by
      intro a ha
      rw [contains_eq_true_iff_mem] at ha ⊢
      exact List.mem_cons_of_mem x ha
    have hstep := filter_length_strict_add_one univ
      (fun u => xs.contains u) (fun u => (x :: xs).contains u) x hx_in hnotmem hqx himp
    simp only [List.length_cons]
    omega

/-- **Quorum No-Split-Brain Theorem (Pigeonhole Intersection)**:
    For any valid strict-majority quorum signer `.quorum req tot`, any two
    duplicate-free voter sets `q1, q2` of size `≥ req` drawn from `{0, ..., tot-1}`
    MUST intersect (`∃ v, v ∈ q1 ∧ v ∈ q2`). -/
theorem quorum_strict_majority_intersection
    (req tot : Nat) (hvalid : signerValid (.quorum req tot) = true)
    (q1 q2 : List Nat)
    (hnd1 : noDupBool q1 = true) (hnd2 : noDupBool q2 = true)
    (hlt1 : allLt tot q1 = true) (hlt2 : allLt tot q2 = true)
    (hlen1 : q1.length ≥ req) (hlen2 : q2.length ≥ req) :
    ∃ v, v ∈ q1 ∧ v ∈ q2 := by
  simp only [signerValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨⟨⟨_, _⟩, _⟩, hmaj⟩
  let univ := List.range tot
  have hsub1 : ∀ x ∈ q1, x ∈ univ := by
    intro x hx
    rw [List.mem_range]
    have := List.all_eq_true.mp hlt1 x hx
    exact of_decide_eq_true this
  have hsub2 : ∀ x ∈ q2, x ∈ univ := by
    intro x hx
    rw [List.mem_range]
    have := List.all_eq_true.mp hlt2 x hx
    exact of_decide_eq_true this
  have hc1 : q1.length ≤ (univ.filter (fun u => q1.contains u)).length :=
    length_le_filter_of_nodup_subset q1 univ hnd1 hsub1
  have hc2 : q2.length ≤ (univ.filter (fun u => q2.contains u)).length :=
    length_le_filter_of_nodup_subset q2 univ hnd2 hsub2
  by_cases hinter : listsIntersect q1 q2 = true
  · simp only [listsIntersect, List.any_eq_true] at hinter
    rcases hinter with ⟨v, hv1, hv2⟩
    exact ⟨v, hv1, (contains_eq_true_iff_mem q2 v).mp hv2⟩
  · exfalso
    have hdisj : ∀ u ∈ univ, !(q1.contains u && q2.contains u) = true := by
      intro u _
      cases h1 : q1.contains u with
      | false => simp
      | true =>
        cases h2 : q2.contains u with
        | false => simp
        | true =>
          exfalso
          have hu1 : u ∈ q1 := (contains_eq_true_iff_mem q1 u).mp h1
          have htrue : listsIntersect q1 q2 = true := by
            simp only [listsIntersect, List.any_eq_true]
            exact ⟨u, hu1, h2⟩
          exact hinter htrue
    have hsum := filter_sub_length_add univ (fun u => q1.contains u) (fun u => q2.contains u) hdisj
    have hlen_univ : univ.length = tot := List.length_range
    omega

/-- Sum of a list of natural numbers (total escrow allocation or spend). -/
def natSum : List Nat → Nat
  | []      => 0
  | x :: xs => x + natSum xs

/-- Check that every local spend `s_i` is within its replica's escrow budget `b_i`. -/
def spendsWithinEscrow : List Nat → List Nat → Bool
  | [],      []      => true
  | s :: ss, b :: bs => decide (s ≤ b) && spendsWithinEscrow ss bs
  | _,       _       => false

/-- **Escrow Global Budget Conservation Theorem**:
    If per-replica escrow budgets sum to at most `totalBudget` and each replica
    spends locally within its own escrow share (zero cross-replica coordination),
    then total global spend across all replicas never exceeds `totalBudget`. -/
private theorem natSum_le_of_spendsWithinEscrow :
    ∀ (spends budgets : List Nat),
      spendsWithinEscrow spends budgets = true →
      natSum spends ≤ natSum budgets
  | [], [] => fun _ => Nat.le_refl 0
  | [], _ :: _ => fun h => by simp [spendsWithinEscrow] at h
  | _ :: _, [] => fun h => by simp [spendsWithinEscrow] at h
  | s :: ss, b :: bs => fun h => by
    simp only [spendsWithinEscrow, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.add_le_add h.1 (natSum_le_of_spendsWithinEscrow ss bs h.2)

theorem escrow_global_budget_conservation
    (spends budgets : List Nat) (totalBudget : Nat)
    (hlocal : spendsWithinEscrow spends budgets = true)
    (halloc : natSum budgets ≤ totalBudget) :
    natSum spends ≤ totalBudget :=
  Nat.le_trans (natSum_le_of_spendsWithinEscrow spends budgets hlocal) halloc

/-- Runtime commitment attestation presented to satisfy a `CommitmentSigner`. -/
inductive SignerAttestation where
  | ownerSig (signerId : Nat)
  | quorumSigs (voters : List Nat)
  | escrowSpend (replicaId : Nat) (amount : Nat)
  | witnessSeal (witnessId : Nat) (epoch : Nat)
  deriving DecidableEq, Repr

/-- Decidable runtime verification of a `SignerAttestation` against a `CommitmentSigner`. -/
def verifyAttestation (s : CommitmentSigner) (att : SignerAttestation) : Bool :=
  signerValid s &&
  match s, att with
  | .singleOwner ownerId, .ownerSig sid =>
    sid == ownerId
  | .quorum req tot, .quorumSigs voters =>
    noDupBool voters && allLt tot voters && decide (voters.length ≥ req)
  | .escrow repId budget _, .escrowSpend sid amt =>
    (sid == repId) && decide (amt ≤ budget)
  | .witness wid minEpoch, .witnessSeal sid epoch =>
    (sid == wid) && decide (epoch ≥ minEpoch)
  | _, _ => false

/-- **Single-Owner Authority Theorem**: Only the designated `ownerId` can satisfy
    a `singleOwner` commitment signer. -/
theorem singleOwner_unique_authority (ownerId sid : Nat)
    (h : verifyAttestation (.singleOwner ownerId) (.ownerSig sid) = true) :
    sid = ownerId := by
  simp only [verifyAttestation, signerValid, Bool.true_and, beq_iff_eq] at h
  exact h

/-- **Witness Epoch Monotonicity Theorem**: A witness seal is accepted only if
    its `witnessId` matches and its `epoch ≥ minEpoch > 0`. -/
theorem witness_epoch_monotone (wid minEpoch sid epoch : Nat)
    (h : verifyAttestation (.witness wid minEpoch) (.witnessSeal sid epoch) = true) :
    sid = wid ∧ epoch ≥ minEpoch ∧ minEpoch > 0 := by
  simp only [verifyAttestation, signerValid, Bool.and_eq_true, beq_iff_eq,
             decide_eq_true_eq] at h
  exact ⟨h.2.1, h.2.2, h.1⟩

/-! ## Section 4: Distributed Cluster Edges & `#lost` Partition Atom Propagation -/

/-- Explicit liveness state of a cluster node. -/
inductive NodeStatus where
  | alive
  | lost
  deriving DecidableEq, Repr

/-- Connectivity status of a directed cluster communication edge. -/
inductive EdgeStatus where
  | connected
  | partitioned
  deriving DecidableEq, Repr

/-- Directed communication edge between cluster nodes `src` and `dst`. -/
structure ClusterEdge where
  src    : Nat
  dst    : Nat
  status : EdgeStatus
  deriving DecidableEq, Repr

/-- State of a single distributed cluster node carrying a `FaultVal Nat` lattice cell. -/
structure ClusterNode where
  nodeId : Nat
  status : NodeStatus
  cell   : FaultVal Nat
  deriving DecidableEq, Repr

/-- Payload transmitted from `srcNode` across directed edge `e`:
    - If `srcNode` is `.lost` OR edge `e` is `.partitioned`, the edge injects
      the `#lost` partition atom (`FaultVal.lost`).
    - Otherwise (`srcNode.status = .alive` and `e.status = .connected`), it
      delivers `srcNode.cell` unchanged. -/
def edgeTransfer (e : ClusterEdge) (srcNode : ClusterNode) : FaultVal Nat :=
  match srcNode.status, e.status with
  | .alive, .connected => srcNode.cell
  | _,      _          => .lost

/-- Apply a single edge delivery from `srcNode` into `dstNode`, merging via
    `faultJoin natMaxLattice` and marking `dstNode` as `.lost` if the resulting
    cell is `.lost`. -/
def propagateEdge (e : ClusterEdge) (srcNode dstNode : ClusterNode) : ClusterNode :=
  let payload := edgeTransfer e srcNode
  let nextCell := faultJoin natMaxLattice dstNode.cell payload
  let nextStatus := match nextCell with
    | .lost  => NodeStatus.lost
    | .val _ => dstNode.status
  { dstNode with status := nextStatus, cell := nextCell }

/-- **Partitioned Edge Injects `#lost`**: Any `.partitioned` cluster edge
    unconditionally transfers `FaultVal.lost` and taints the destination node
    with `cell = .lost` and `status = .lost`. -/
theorem partitioned_edge_propagates_lost (e : ClusterEdge) (src dst : ClusterNode)
    (hpart : e.status = .partitioned) :
    edgeTransfer e src = .lost ∧
    (propagateEdge e src dst).cell = .lost ∧
    (propagateEdge e src dst).status = .lost := by
  have ht : edgeTransfer e src = .lost := by
    cases hs : src.status <;> simp [edgeTransfer, hs, hpart]
  refine ⟨ht, ?_, ?_⟩
  · simp [propagateEdge, ht, faultJoin_lost_right]
  · simp [propagateEdge, ht, faultJoin_lost_right]

/-- **Lost Source Propagates `#lost`**: Any `.lost` source node (or source node
    whose cell is `.lost`) propagates `FaultVal.lost` across any edge. -/
theorem lost_source_propagates_lost (e : ClusterEdge) (src dst : ClusterNode)
    (hlost : src.status = .lost ∨ src.cell = .lost) :
    edgeTransfer e src = .lost ∧
    (propagateEdge e src dst).cell = .lost ∧
    (propagateEdge e src dst).status = .lost := by
  have ht : edgeTransfer e src = .lost := by
    rcases hlost with hst | hc
    · simp [edgeTransfer, hst]
    · cases hst : src.status <;> cases he : e.status <;> simp [edgeTransfer, hst, he, hc]
  refine ⟨ht, ?_, ?_⟩
  · simp [propagateEdge, ht, faultJoin_lost_right]
  · simp [propagateEdge, ht, faultJoin_lost_right]

/-- Multi-hop propagation along a sequence of `(edge, nextNode)` hops starting
    from `curr`. -/
def propagatePath (curr : ClusterNode) : List (ClusterEdge × ClusterNode) → ClusterNode
  | []               => curr
  | (e, dst) :: rest => propagatePath (propagateEdge e curr dst) rest

/-- **Multi-Hop `#lost` Propagation Theorem**: Once `curr` is `.lost` (in status
    or cell), every downstream node reached by `propagatePath` ends in `.lost`. -/
theorem lost_propagates_along_path (curr : ClusterNode)
    (hops : List (ClusterEdge × ClusterNode))
    (hlost : curr.status = .lost ∨ curr.cell = .lost) :
    (propagatePath curr hops).status = .lost ∨ (propagatePath curr hops).cell = .lost := by
  induction hops generalizing curr with
  | nil => exact hlost
  | cons hop rest ih =>
    rcases hop with ⟨e, dst⟩
    simp only [propagatePath]
    have hprop := lost_source_propagates_lost e curr dst hlost
    exact ih (propagateEdge e curr dst) (Or.inr hprop.2.1)

/-- If ANY edge along a multi-hop path is `.partitioned`, the final node at the
    end of the path is guaranteed to carry `cell = .lost` and `status = .lost`. -/
theorem any_partitioned_edge_taints_path (curr : ClusterNode)
    (hops : List (ClusterEdge × ClusterNode))
    (hpart : ∃ p ∈ hops, p.1.status = .partitioned) :
    (propagatePath curr hops).cell = .lost ∧ (propagatePath curr hops).status = .lost := by
  induction hops generalizing curr with
  | nil =>
    rcases hpart with ⟨_, hmem, _⟩
    cases hmem
  | cons hop rest ih =>
    rcases hop with ⟨e, dst⟩
    simp only [propagatePath]
    rcases hpart with ⟨p, hp_mem, hp_part⟩
    cases hp_mem with
    | head =>
      have h1 := partitioned_edge_propagates_lost e curr dst hp_part
      have hrest : ∀ (n : ClusterNode) (rs : List (ClusterEdge × ClusterNode)),
          n.cell = .lost → n.status = .lost →
          (propagatePath n rs).cell = .lost ∧ (propagatePath n rs).status = .lost := by
        intro n rs
        induction rs generalizing n with
        | nil => intro hc hs; exact ⟨hc, hs⟩
        | cons r rs' ihr =>
          intro hc _
          rcases r with ⟨er, dr⟩
          simp only [propagatePath]
          have hp := lost_source_propagates_lost er n dr (Or.inr hc)
          exact ihr (propagateEdge er n dr) hp.2.1 hp.2.2
      exact hrest (propagateEdge e curr dst) rest h1.2.1 h1.2.2
    | tail _ hmem_rest =>
      exact ih (propagateEdge e curr dst) ⟨p, hmem_rest, hp_part⟩

/-- **Healthy Path Preservation Theorem**: If `curr` is `.alive` with `.val v`
    and every hop along the path has a `.connected` edge and an `.alive` node
    with `.val _`, then `propagatePath` preserves `.alive` status and yields a
    healthy `.val _` (no spurious `#lost` injection). -/
theorem healthy_path_preserves_val (curr : ClusterNode)
    (hops : List (ClusterEdge × ClusterNode))
    (hcurr_alive : curr.status = .alive)
    (hcurr_val : ∃ v, curr.cell = .val v)
    (hhops : ∀ p ∈ hops, p.1.status = .connected ∧ p.2.status = .alive ∧ ∃ u, p.2.cell = .val u) :
    (propagatePath curr hops).status = .alive ∧ ∃ w, (propagatePath curr hops).cell = .val w := by
  induction hops generalizing curr with
  | nil => exact ⟨hcurr_alive, hcurr_val⟩
  | cons hop rest ih =>
    rcases hop with ⟨e, dst⟩
    simp only [propagatePath]
    have hhead := hhops (e, dst) (List.mem_cons_self ..)
    rcases hhead with ⟨he_conn, hdst_alive, ⟨vd, hdst_val⟩⟩
    dsimp only at he_conn hdst_alive hdst_val
    rcases hcurr_val with ⟨vc, hcurr_c⟩
    have hnext_cell : (propagateEdge e curr dst).cell = .val (Nat.max vd vc) := by
      simp [propagateEdge, edgeTransfer, hcurr_alive, he_conn, hcurr_c, hdst_val,
            faultJoin, natMaxLattice]
    have hnext_status : (propagateEdge e curr dst).status = .alive := by
      simp [propagateEdge, edgeTransfer, hcurr_alive, he_conn, hcurr_c, hdst_val,
            faultJoin, natMaxLattice, hdst_alive]
    have hrest : ∀ p ∈ rest,
        p.1.status = .connected ∧ p.2.status = .alive ∧ ∃ u, p.2.cell = .val u :=
      fun p hp => hhops p (List.mem_cons_of_mem (e, dst) hp)
    exact ih (propagateEdge e curr dst) hnext_status ⟨Nat.max vd vc, hnext_cell⟩ hrest

/-! ## Section 5: Fail-Closed Commitment-Lane Execution & Master Soundness Theorem -/

/-- Result of executing a commitment-lane operator at a barrier. -/
inductive CommitResult where
  | committed (value : Nat) (signer : CommitmentSigner)
  | lost
  | rejected
  deriving DecidableEq, Repr

/-- Fail-closed commitment-lane step:
    1. Must be a verified `.nonMonotone` / `.commitmentLane` operator with signer `s`.
    2. If the input lattice cell is `#lost` (e.g. from a partitioned edge), MUST
       fail closed with `CommitResult.lost` — never silently committing.
    3. If `verifyAttestation s att = true`, commits the value with `s`; otherwise
       rejects fail-closed with `CommitResult.rejected`. -/
def commitStep (op : SignedOp) (input : FaultVal Nat) (att : SignerAttestation) : CommitResult :=
  if verifySignedOp op then
    match op.mono, op.signer with
    | .nonMonotone, some s =>
      match input with
      | .lost  => .lost
      | .val v =>
        if verifyAttestation s att then
          .committed v s
        else
          .rejected
    | _, _ => .rejected
  else
    .rejected

/-- **Commitment-Lane Fail-Closed on `#lost` Theorem**:
    If `input = .lost` (for example, after `#lost` propagation across a partitioned
    cluster edge), `commitStep` can NEVER return `.committed _ _`. -/
theorem commitStep_never_commits_on_lost (op : SignedOp) (att : SignerAttestation) :
    ∀ v s, commitStep op .lost att ≠ .committed v s := by
  intro v s
  simp only [commitStep]
  cases hv : verifySignedOp op <;> simp
  cases hm : op.mono <;> cases hs : op.signer <;> simp

/-- **Verified Commitment Soundness Theorem**:
    Whenever `commitStep op input att = .committed v s`, then:
    1. `op` passed static CALM verification (`verifySignedOp op = true`),
    2. `op` is a `.nonMonotone` operator on `.commitmentLane` with signer `s`,
    3. `input = .val v` (strictly `#lost`-free), and
    4. `att` passed runtime `verifyAttestation s att = true` with `signerValid s = true`. -/
theorem commitStep_committed_sound (op : SignedOp) (input : FaultVal Nat)
    (att : SignerAttestation) (v : Nat) (s : CommitmentSigner)
    (h : commitStep op input att = .committed v s) :
    verifySignedOp op = true ∧
    op.mono = .nonMonotone ∧
    op.assignedLane = .commitmentLane ∧
    op.signer = some s ∧
    input = .val v ∧
    signerValid s = true ∧
    verifyAttestation s att = true := by
  simp only [commitStep] at h
  cases hv : verifySignedOp op with
  | false => simp [hv] at h
  | true =>
    simp only [hv, ↓reduceIte] at h
    cases hm : op.mono with
    | monotone => simp [hm] at h
    | nonMonotone =>
      cases hs : op.signer with
      | none => simp [hm, hs] at h
      | some s' =>
        simp only [hm, hs] at h
        cases hi : input with
        | lost => simp [hi] at h
        | val v' =>
          simp only [hi] at h
          cases ha : verifyAttestation s' att with
          | false => simp [ha] at h
          | true =>
            simp only [ha, ↓reduceIte, CommitResult.committed.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hd := verifySignedOp_dichotomy op hv
            have hlane : op.assignedLane = .commitmentLane := by
              rw [hd.1, hm]; rfl
            have hsval : signerValid s' = true := by
              simp only [verifyAttestation, Bool.and_eq_true] at ha
              exact ha.1
            exact ⟨rfl, rfl, hlane, rfl, rfl, hsval, ha⟩

/-- **Master End-to-End Soundness Theorem (`master_calm_distributed_signer_lattice_sound`)**:
    Unites all four pillars of Hellerstein Complete CALM distributed execution:
    1. Static pipeline verification enforces exact pen-lane vs commitment-lane
       dichotomy with valid signers on every non-monotone operator;
    2. Pen-lane lattice merges (`foldFaultJoin`) are order- and duplicate-invariant;
    3. Partitioned cluster edges propagate `#lost` monotonically along any path;
    4. Commitment-lane execution never commits on `#lost` inputs and certifies
       valid signer attestations on every `.committed` result. -/
theorem master_calm_distributed_signer_lattice_sound
    (ops : List SignedOp) (hpipe : verifyPipeline ops = true) :
    (∀ op ∈ ops,
      op.assignedLane = classifyLane op.mono ∧
      (op.mono = .monotone → op.signer = none) ∧
      (op.mono = .nonMonotone → ∃ s, op.signer = some s ∧ signerValid s = true)) ∧
    (∀ init msgs,
      foldFaultJoin natMaxLattice init msgs.reverse = foldFaultJoin natMaxLattice init msgs) ∧
    (∀ curr hops, (∃ p ∈ hops, p.1.status = .partitioned) →
      (propagatePath curr hops).cell = .lost ∧ (propagatePath curr hops).status = .lost) ∧
    (∀ op att v s, commitStep op .lost att ≠ .committed v s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro op hmem
    exact verifySignedOp_dichotomy op (verifyPipeline_forall ops hpipe op hmem)
  · intro init msgs
    exact foldFaultJoin_reverse natMaxLattice init msgs
  · intro curr hops hpart
    exact any_partitioned_edge_taints_path curr hops hpart
  · intro op att v s
    exact commitStep_never_commits_on_lost op att v s

/-! ## Section 6: Concrete Decidable Witnesses & Negative-Control Counterexamples -/

/-- Sample verified mixed pipeline covering pen-lane + all 4 commitment signers. -/
def sampleVerifiedPipeline : List SignedOp :=
  [ { opId := 1, mono := .monotone,    assignedLane := .penLane,        signer := none }
  , { opId := 2, mono := .nonMonotone, assignedLane := .commitmentLane, signer := some (.singleOwner 42) }
  , { opId := 3, mono := .nonMonotone, assignedLane := .commitmentLane, signer := some (.quorum 2 3) }
  , { opId := 4, mono := .nonMonotone, assignedLane := .commitmentLane, signer := some (.escrow 0 40 100) }
  , { opId := 5, mono := .nonMonotone, assignedLane := .commitmentLane, signer := some (.witness 7 5) }
  ]

/-- Positive Witness 1: Mixed pen-lane + 4-signer pipeline passes static verification. -/
theorem witness_pos1_mixed_pipeline_verified :
    verifyPipeline sampleVerifiedPipeline = true := by
  rfl

/-- Positive Witness 2: All 4 commitment signer variants accept valid attestations on healthy inputs. -/
theorem witness_pos2_all_four_signers_commit_healthy :
    commitStep { opId := 2, mono := .nonMonotone, assignedLane := .commitmentLane,
                 signer := some (.singleOwner 42) } (.val 10) (.ownerSig 42)
      = .committed 10 (.singleOwner 42) ∧
    commitStep { opId := 3, mono := .nonMonotone, assignedLane := .commitmentLane,
                 signer := some (.quorum 2 3) } (.val 10) (.quorumSigs [0, 2])
      = .committed 10 (.quorum 2 3) ∧
    commitStep { opId := 4, mono := .nonMonotone, assignedLane := .commitmentLane,
                 signer := some (.escrow 0 40 100) } (.val 10) (.escrowSpend 0 25)
      = .committed 10 (.escrow 0 40 100) ∧
    commitStep { opId := 5, mono := .nonMonotone, assignedLane := .commitmentLane,
                 signer := some (.witness 7 5) } (.val 10) (.witnessSeal 7 8)
      = .committed 10 (.witness 7 5) := by
  decide

/-- Positive Witness 3: Reordered and duplicated healthy deliveries converge identically. -/
theorem witness_pos3_pen_lane_reordered_dup_converges :
    foldFaultJoin natMaxLattice (.val 0) [.val 3, .val 9, .val 5] = .val 9 ∧
    foldFaultJoin natMaxLattice (.val 0) [.val 5, .val 9, .val 3, .val 9] = .val 9 := by
  decide

/-- **Negative Control 1 (`neg1_nonmonotone_in_pen_lane_rejected_and_retracts`)**:
    Placing a non-monotone operator (`isEmpty := (v == 0)`) in `.penLane` without a
    commitment signer is rejected by `verifySignedOp`, and running it without a
    barrier concretely retracts its answer (`true` on partial state `0` → `false`
    after monotone arrival `1`). -/
def nonMonotoneIsEmpty : FaultVal Nat → Bool
  | .val 0 => true
  | _      => false

def badPenNonMonoOp : SignedOp :=
  { opId := 99, mono := .nonMonotone, assignedLane := .penLane, signer := none }

theorem control_neg1_nonmonotone_in_pen_lane_rejected_and_retracts :
    verifySignedOp badPenNonMonoOp = false ∧
    nonMonotoneIsEmpty (.val 0) = true ∧
    nonMonotoneIsEmpty (faultJoin natMaxLattice (.val 0) (.val 1)) = false := by
  decide

/-- **Negative Control 2 (`neg2_minority_quorum_rejected_and_split_brains`)**:
    A non-strict-majority quorum `quorum 2 4` (`2 * 2 = 4 ≯ 4`) is rejected by
    `signerValid`, and concretely admits two disjoint quorums `[0, 1]` and `[2, 3]`
    of size 2 within `{0, 1, 2, 3}` (split-brain!). -/
theorem control_neg2_minority_quorum_rejected_and_split_brains :
    signerValid (.quorum 2 4) = false ∧
    noDupBool [0, 1] = true ∧ noDupBool [2, 3] = true ∧
    allLt 4 [0, 1] = true ∧ allLt 4 [2, 3] = true ∧
    [0, 1].length = 2 ∧ [2, 3].length = 2 ∧
    listsIntersect [0, 1] [2, 3] = false := by
  decide

/-- **Negative Control 3 (`neg3_partitioned_edge_taints_commit_with_lost`)**:
    A partitioned cluster edge from node 0 to node 1 propagates `#lost` to node 1
    and downstream node 2, causing `commitStep` to fail closed with `.lost` even
    when given a valid `singleOwner` attestation (preventing silent stale commits). -/
def node0Healthy : ClusterNode := { nodeId := 0, status := .alive, cell := .val 7 }
def node1Healthy : ClusterNode := { nodeId := 1, status := .alive, cell := .val 3 }
def node2Healthy : ClusterNode := { nodeId := 2, status := .alive, cell := .val 5 }
def edge01Partitioned : ClusterEdge := { src := 0, dst := 1, status := .partitioned }
def edge12Connected   : ClusterEdge := { src := 1, dst := 2, status := .connected }

def validOwnerOp : SignedOp :=
  { opId := 2, mono := .nonMonotone, assignedLane := .commitmentLane,
    signer := some (.singleOwner 42) }

theorem control_neg3_partitioned_edge_taints_commit_with_lost :
    let finalNode := propagatePath node0Healthy
      [(edge01Partitioned, node1Healthy), (edge12Connected, node2Healthy)]
    finalNode.cell = .lost ∧
    finalNode.status = .lost ∧
    commitStep validOwnerOp finalNode.cell (.ownerSig 42) = .lost := by
  decide

/-- **Negative Control 4 (`neg4_forged_owner_and_overbudget_escrow_rejected`)**:
    A forged single-owner signature (`ownerSig 99` vs `singleOwner 42`), an
    over-budget escrow spend (`41 > 40`), and a stale witness epoch (`4 < 5`)
    are all rejected fail-closed by `commitStep`. -/
theorem control_neg4_forged_owner_overbudget_escrow_stale_witness_rejected :
    commitStep validOwnerOp (.val 10) (.ownerSig 99) = .rejected ∧
    commitStep { opId := 4, mono := .nonMonotone, assignedLane := .commitmentLane,
                 signer := some (.escrow 0 40 100) } (.val 10) (.escrowSpend 0 41) = .rejected ∧
    commitStep { opId := 5, mono := .nonMonotone, assignedLane := .commitmentLane,
                 signer := some (.witness 7 5) } (.val 10) (.witnessSeal 7 4) = .rejected := by
  decide

end ZedVerify.CalmDistributedCommitmentSignerLatticeSound

/-! ## Section 7: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.CalmDistributedCommitmentSignerLatticeSound.faultJoin_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CalmDistributedCommitmentSignerLatticeSound.faultJoin_assoc

/-- info: 'ZedVerify.CalmDistributedCommitmentSignerLatticeSound.foldFaultJoin_reverse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CalmDistributedCommitmentSignerLatticeSound.foldFaultJoin_reverse

/-- info: 'ZedVerify.CalmDistributedCommitmentSignerLatticeSound.verifySignedOp_dichotomy' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CalmDistributedCommitmentSignerLatticeSound.verifySignedOp_dichotomy

/-- info: 'ZedVerify.CalmDistributedCommitmentSignerLatticeSound.quorum_strict_majority_intersection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CalmDistributedCommitmentSignerLatticeSound.quorum_strict_majority_intersection

/-- info: 'ZedVerify.CalmDistributedCommitmentSignerLatticeSound.escrow_global_budget_conservation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CalmDistributedCommitmentSignerLatticeSound.escrow_global_budget_conservation

/-- info: 'ZedVerify.CalmDistributedCommitmentSignerLatticeSound.any_partitioned_edge_taints_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CalmDistributedCommitmentSignerLatticeSound.any_partitioned_edge_taints_path

/-- info: 'ZedVerify.CalmDistributedCommitmentSignerLatticeSound.healthy_path_preserves_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CalmDistributedCommitmentSignerLatticeSound.healthy_path_preserves_val

/-- info: 'ZedVerify.CalmDistributedCommitmentSignerLatticeSound.commitStep_committed_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CalmDistributedCommitmentSignerLatticeSound.commitStep_committed_sound

/-- info: 'ZedVerify.CalmDistributedCommitmentSignerLatticeSound.master_calm_distributed_signer_lattice_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CalmDistributedCommitmentSignerLatticeSound.master_calm_distributed_signer_lattice_sound

/-- info: 'ZedVerify.CalmDistributedCommitmentSignerLatticeSound.control_neg1_nonmonotone_in_pen_lane_rejected_and_retracts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CalmDistributedCommitmentSignerLatticeSound.control_neg1_nonmonotone_in_pen_lane_rejected_and_retracts

/-- info: 'ZedVerify.CalmDistributedCommitmentSignerLatticeSound.control_neg2_minority_quorum_rejected_and_split_brains' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.CalmDistributedCommitmentSignerLatticeSound.control_neg2_minority_quorum_rejected_and_split_brains

/-- info: 'ZedVerify.CalmDistributedCommitmentSignerLatticeSound.control_neg3_partitioned_edge_taints_commit_with_lost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CalmDistributedCommitmentSignerLatticeSound.control_neg3_partitioned_edge_taints_commit_with_lost

/-- info: 'ZedVerify.CalmDistributedCommitmentSignerLatticeSound.control_neg4_forged_owner_overbudget_escrow_stale_witness_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CalmDistributedCommitmentSignerLatticeSound.control_neg4_forged_owner_overbudget_escrow_stale_witness_rejected
