/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Commitment-Lane Signers (Owner, Quorum, Witness, Escrow) and LVar-Style
  Threshold/Freeze Reads Returning `#notYetFinal` over Bounded Join-Semilattices:
  Quasi-Determinism, Monotonic Convergence, and Linearizable Barrier Safety
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler & stdlib)
  Module: verify/lean/CommitmentSignerQuorumLatticeSound.lean
  Mirrors:
    - design/05-compilation-and-runtime/05-runtime-and-parallelism.md (§5.4)
    - zed/lib/lattices/calm_lattices.zed (`MaxIntLattice`, `MinIntLattice`, `BoolOrLattice`,
      `SetUnionLattice`, `MapUnionLattice`, `LVar`, `QuorumState`, `QuorumCommitResult`)
    - zed/selfhost/check/calm_verdict.zed (`CommitKind`, `CommitSigner`, `CalmLane`,
      `default_commit_signer`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs under `lean --trust=0 -DwarningAsError=true`
  (pure total definitions and constructive/standard-kernel proofs only,
  zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Bounded Join-Semilattices, Finite-Height (ACC) Convergence, Kleene Fixed Points,
             and Order-Independent `foldJoin` over Permutations
    Part 2 — Concrete Zed Lattice Carriers (`BoolOr`, `MaxNatBound`, `MinNatBound`,
             `FinSetLattice`, `ProductLattice`, `FinMapMaxLattice`) with Inclusion-Exclusion
    Part 3 — Commitment-Lane Signers (`#singleOwner`, `#quorum(k, n)`, `#witness`, `#escrow`)
             and Linearizable No-Split-Brain Agreement & Budget Preservation
    Part 4 — LVar Operational Semantics, `#notYetFinal` Threshold & Freeze Reads,
             Preservation, Progress, Diamond Confluence, and Quasi-Determinism
    Part 5 — End-to-End CALM Quorum-Approval Commitment-Lane System (`QuorumState`)
             Bridging Pen-Lane Monotone Reads and Commitment-Lane Frozen Decisions
    Part 6 — Unified Multi-Signer Wave-Lane Operational Semantics: Global Invariant
             Preservation, Progress, and End-to-End Quasi-Determinism
    Part 7 — Concrete Negative-Control Counterexample Theorems (`¬ ...`)
             Proving Necessity of Every Guard and Side-Condition
    Part 8 — Kernel-Checked Executable Witnesses (`rfl`) & Zero-Trust Kernel Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CommitmentSignerQuorumLatticeSound.lean
-/

namespace ZedVerify.CommitmentSignerQuorumLatticeSound

/-! ============================================================================
    Part 1: Bounded Join-Semilattices, Finite-Height (ACC) Convergence,
            Kleene Fixed Points, and Permutational Order-Independence
    ============================================================================ -/

/-- A bounded join-semilattice with bottom `bot` and associative, commutative,
    idempotent binary join `join`. -/
class BoundedJoinSemilattice (L : Type) where
  bot : L
  join : L → L → L
  join_assoc : ∀ a b c : L, join (join a b) c = join a (join b c)
  join_comm : ∀ a b : L, join a b = join b a
  join_idem : ∀ a : L, join a a = a
  bot_join : ∀ a : L, join bot a = a

namespace BoundedJoinSemilattice

variable {L : Type} [BoundedJoinSemilattice L]

/-- Induced semilattice partial order: `a ≤ b` iff `join a b = b`. -/
def le (a b : L) : Prop := join a b = b

/-- Strict semilattice order: `a < b` iff `a ≤ b` and `a ≠ b`. -/
def lt (a b : L) : Prop := le a b ∧ a ≠ b

theorem join_bot (a : L) : join a bot = a := by
  rw [join_comm, bot_join]

theorem le_refl (a : L) : le a a :=
  join_idem a

theorem le_antisymm {a b : L} (hab : le a b) (hba : le b a) : a = b := by
  unfold le at hab hba
  rw [← hba, join_comm, hab]

theorem le_trans {a b c : L} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at hab hbc ⊢
  rw [← hbc, ← join_assoc, hab]

theorem bot_le (a : L) : le bot a :=
  bot_join a

theorem le_join_left (a b : L) : le a (join a b) := by
  unfold le
  rw [← join_assoc, join_idem]

theorem le_join_right (a b : L) : le b (join a b) := by
  rw [join_comm]
  exact le_join_left b a

theorem join_le {a b c : L} (hac : le a c) (hbc : le b c) : le (join a b) c := by
  unfold le at hac hbc ⊢
  rw [join_assoc, hbc, hac]

theorem join_mono {a₁ a₂ b₁ b₂ : L} (ha : le a₁ a₂) (hb : le b₁ b₂) :
    le (join a₁ b₁) (join a₂ b₂) :=
  join_le (le_trans ha (le_join_left a₂ b₂)) (le_trans hb (le_join_right a₂ b₂))

theorem join_eq_right_of_le {a b : L} (h : le a b) : join a b = b := h

theorem join_eq_left_of_le {a b : L} (h : le b a) : join a b = a := by
  rw [join_comm]
  exact h

theorem le_of_lt {a b : L} (h : lt a b) : le a b := h.1

theorem lt_irrefl (a : L) : ¬ lt a a := fun h => h.2 rfl

theorem lt_trans {a b c : L} (hab : lt a b) (hbc : lt b c) : lt a c := by
  refine ⟨le_trans hab.1 hbc.1, ?_⟩
  intro heq
  subst heq
  exact hab.2 (le_antisymm hab.1 hbc.1)

/-- Fold-join of a list of lattice updates starting from an accumulator. -/
def foldJoinFrom (acc : L) : List L → L
  | [] => acc
  | x :: xs => foldJoinFrom (join acc x) xs

/-- Fold-join of a list of lattice updates starting from `bot`. -/
def foldJoin (xs : List L) : L := foldJoinFrom bot xs

theorem foldJoinFrom_eq_join (acc : L) (xs : List L) :
    foldJoinFrom acc xs = join acc (foldJoin xs) := by
  induction xs generalizing acc with
  | nil =>
    simp [foldJoin, foldJoinFrom, join_bot]
  | cons x xs ih =>
    simp only [foldJoin, foldJoinFrom]
    rw [ih (join acc x), ih (join bot x), bot_join, join_assoc]

theorem foldJoin_nil : foldJoin ([] : List L) = bot := rfl

theorem foldJoin_cons (x : L) (xs : List L) :
    foldJoin (x :: xs) = join x (foldJoin xs) := by
  simp only [foldJoin, foldJoinFrom, bot_join]
  exact foldJoinFrom_eq_join x xs

theorem foldJoin_append (xs ys : List L) :
    foldJoin (xs ++ ys) = join (foldJoin xs) (foldJoin ys) := by
  induction xs with
  | nil => simp [foldJoin_nil, bot_join]
  | cons x xs ih =>
    simp only [List.cons_append, foldJoin_cons, ih, join_assoc]

theorem foldJoin_swap_head (x y : L) (xs : List L) :
    foldJoin (x :: y :: xs) = foldJoin (y :: x :: xs) := by
  simp only [foldJoin_cons, ← join_assoc]
  rw [join_comm x y]

theorem foldJoin_dup_head (x : L) (xs : List L) :
    foldJoin (x :: x :: xs) = foldJoin (x :: xs) := by
  simp only [foldJoin_cons, ← join_assoc, join_idem]

theorem mem_le_foldJoin {x : L} {xs : List L} (h : x ∈ xs) : le x (foldJoin xs) := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [foldJoin_cons]
    cases h with
    | head => exact le_join_left _ _
    | tail _ hmem => exact le_trans (ih hmem) (le_join_right _ _)

theorem foldJoin_le_of_all_le {xs : List L} {u : L} (h : ∀ x ∈ xs, le x u) :
    le (foldJoin xs) u := by
  induction xs with
  | nil => exact bot_le u
  | cons x xs ih =>
    rw [foldJoin_cons]
    exact join_le (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem foldJoin_subset_le {xs ys : List L} (hsub : ∀ x ∈ xs, x ∈ ys) :
    le (foldJoin xs) (foldJoin ys) :=
  foldJoin_le_of_all_le (fun x hx => mem_le_foldJoin (hsub x hx))

/-- Set-equivalence of two update lists implies identical `foldJoin` results
    (captures both arbitrary permutations AND duplicate/retried deliveries!). -/
theorem foldJoin_eq_of_mem_iff {xs ys : List L} (h : ∀ x, x ∈ xs ↔ x ∈ ys) :
    foldJoin xs = foldJoin ys :=
  le_antisymm
    (foldJoin_subset_le (fun x hx => (h x).mp hx))
    (foldJoin_subset_le (fun x hx => (h x).mpr hx))

/-- Self-contained inductive list permutation relation. -/
inductive ListPerm {α : Type} : List α → List α → Prop where
  | nil : ListPerm [] []
  | cons (x : α) {l₁ l₂ : List α} : ListPerm l₁ l₂ → ListPerm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : ListPerm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : ListPerm l₁ l₂ → ListPerm l₂ l₃ → ListPerm l₁ l₃

theorem ListPerm.refl {α : Type} : ∀ l : List α, ListPerm l l
  | [] => .nil
  | x :: xs => .cons x (ListPerm.refl xs)

theorem ListPerm.symm {α : Type} {l₁ l₂ : List α} (h : ListPerm l₁ l₂) : ListPerm l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap x y l => exact .swap y x l
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

theorem ListPerm.mem_iff {α : Type} {l₁ l₂ : List α} (h : ListPerm l₁ l₂) (a : α) :
    a ∈ l₁ ↔ a ∈ l₂ := by
  induction h with
  | nil => exact Iff.rfl
  | cons x _ ih =>
    simp only [List.mem_cons, ih]
  | swap x y l =>
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | rfl | h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    · rintro (rfl | rfl | h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Order-independence: joining any permutation of lattice updates yields the exact same state. -/
theorem foldJoin_perm {xs ys : List L} (h : ListPerm xs ys) :
    foldJoin xs = foldJoin ys :=
  foldJoin_eq_of_mem_iff (ListPerm.mem_iff h)

theorem foldJoinFrom_perm (acc : L) {xs ys : List L} (h : ListPerm xs ys) :
    foldJoinFrom acc xs = foldJoinFrom acc ys := by
  rw [foldJoinFrom_eq_join, foldJoinFrom_eq_join, foldJoin_perm h]

end BoundedJoinSemilattice

/-- Finite-height / Ascending-Chain-Condition (ACC) witness for a bounded join-semilattice. -/
class HeightBounded (L : Type) [BoundedJoinSemilattice L] where
  height : L → Nat
  maxHeight : Nat
  height_le_max : ∀ a : L, height a ≤ maxHeight
  height_mono : ∀ {a b : L}, BoundedJoinSemilattice.le a b → height a ≤ height b
  height_strict_of_lt : ∀ {a b : L}, BoundedJoinSemilattice.lt a b → height a < height b

namespace HeightBounded

variable {L : Type} [BoundedJoinSemilattice L] [HeightBounded L]

/-- Along any strictly ascending prefix of length `k`, height increases by at least `k`. -/
theorem strict_chain_height_growth (f : Nat → L) :
    ∀ k : Nat, (∀ i, i < k → BoundedJoinSemilattice.lt (f i) (f (i + 1))) →
      height (f 0) + k ≤ height (f k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Nat.le_refl _
  | succ k ih =>
    intro hstrict
    have hprev := ih (fun i hi => hstrict i (Nat.lt_succ_of_lt hi))
    have hstep : height (f k) < height (f (k + 1)) :=
      height_strict_of_lt (hstrict k (Nat.lt_succ_self k))
    omega

/-- No strictly ascending chain in a `HeightBounded` semilattice can exceed `maxHeight` steps. -/
theorem strict_chain_bounded (f : Nat → L)
    (hstrict : ∀ i, i < maxHeight (L := L) + 1 → BoundedJoinSemilattice.lt (f i) (f (i + 1))) :
    False := by
  have hgrow := strict_chain_height_growth f (maxHeight (L := L) + 1) hstrict
  have hmax := height_le_max (f (maxHeight (L := L) + 1))
  omega

/-- Auxiliary: if a monotone chain has not stabilized by step `k`, then `height (f 0) + k ≤ height (f k)`. -/
theorem no_stab_height_growth (f : Nat → L)
    (hmono : ∀ i, BoundedJoinSemilattice.le (f i) (f (i + 1)))
    (k : Nat)
    (hneq : ∀ i, i < k → f i ≠ f (i + 1)) :
    height (f 0) + k ≤ height (f k) :=
  strict_chain_height_growth f k (fun i hi => ⟨hmono i, hneq i hi⟩)

/-- Constructive search for the first stabilization point of a monotone chain
    within `k` remaining height headroom. -/
theorem ascending_chain_stabilizes_aux (f : Nat → L)
    (hmono : ∀ i, BoundedJoinSemilattice.le (f i) (f (i + 1))) :
    ∀ rem n : Nat, maxHeight (L := L) - height (f n) ≤ rem →
      ∃ k, n ≤ k ∧ k ≤ n + rem ∧ f k = f (k + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro n hrem
    have hmax := height_le_max (f n)
    have hEqH : height (f n) = maxHeight (L := L) := by omega
    refine ⟨n, Nat.le_refl n, Nat.le_refl n, ?_⟩
    by_cases h : f n = f (n + 1)
    · exact h
    · exfalso
      have hlt : height (f n) < height (f (n + 1)) := height_strict_of_lt ⟨hmono n, h⟩
      have hmax' := height_le_max (f (n + 1))
      omega
  | succ rem ih =>
    intro n hrem
    by_cases h : f n = f (n + 1)
    · exact ⟨n, Nat.le_refl n, Nat.le_add_right n (rem + 1), h⟩
    · have hlt : height (f n) < height (f (n + 1)) := height_strict_of_lt ⟨hmono n, h⟩
      have hrem' : maxHeight (L := L) - height (f (n + 1)) ≤ rem := by omega
      obtain ⟨k, hnk, hkb, hstab⟩ := ih (n + 1) hrem'
      exact ⟨k, Nat.le_trans (Nat.le_succ n) hnk, by omega, hstab⟩

/-- Monotonic Convergence Theorem: every monotone ascending chain in a `HeightBounded`
    join-semilattice reaches a plateau `f k = f (k + 1)` within at most `maxHeight` steps. -/
theorem ascending_chain_stabilizes (f : Nat → L)
    (hmono : ∀ i, BoundedJoinSemilattice.le (f i) (f (i + 1))) :
    ∃ k, k ≤ maxHeight (L := L) ∧ f k = f (k + 1) := by
  obtain ⟨k, _, hkb, hstab⟩ :=
    ascending_chain_stabilizes_aux f hmono (maxHeight (L := L)) 0 (Nat.sub_le _ _)
  exact ⟨k, by omega, hstab⟩

/-- Iterating an operator `T : L → L` `n` times starting from `x`. -/
def iter (T : L → L) : Nat → L → L
  | 0, x => x
  | n + 1, x => T (iter T n x)

omit [BoundedJoinSemilattice L] [HeightBounded L] in
theorem iter_succ (T : L → L) (n : Nat) (x : L) :
    iter T (n + 1) x = T (iter T n x) := rfl

omit [HeightBounded L] in
theorem iter_mono_chain (T : L → L)
    (hmono : ∀ a b, BoundedJoinSemilattice.le a b → BoundedJoinSemilattice.le (T a) (T b)) :
    ∀ n, BoundedJoinSemilattice.le (iter T n BoundedJoinSemilattice.bot)
      (iter T (n + 1) BoundedJoinSemilattice.bot) := by
  intro n
  induction n with
  | zero => exact BoundedJoinSemilattice.bot_le _
  | succ n ih => exact hmono _ _ ih

omit [BoundedJoinSemilattice L] [HeightBounded L] in
theorem iter_fixed_persists (T : L → L) (x : L) (k : Nat)
    (hfix : T (iter T k x) = iter T k x) :
    ∀ d, iter T (k + d) x = iter T k x := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    change T (iter T (k + d) x) = iter T k x
    rw [ih, hfix]

/-- Kleene Finite-Height Fixed-Point Theorem: iterating any monotone operator `T`
    from `bot` for `maxHeight` steps converges to a fixed point of `T`. -/
theorem kleene_fixpoint_reached (T : L → L)
    (hmono : ∀ a b, BoundedJoinSemilattice.le a b → BoundedJoinSemilattice.le (T a) (T b)) :
    T (iter T (maxHeight (L := L)) BoundedJoinSemilattice.bot) =
      iter T (maxHeight (L := L)) BoundedJoinSemilattice.bot := by
  obtain ⟨k, hkle, hstab⟩ :=
    ascending_chain_stabilizes (fun n => iter T n BoundedJoinSemilattice.bot)
      (iter_mono_chain T hmono)
  have hfix : T (iter T k BoundedJoinSemilattice.bot) = iter T k BoundedJoinSemilattice.bot :=
    hstab.symm
  have hdiff : k + (maxHeight (L := L) - k) = maxHeight (L := L) := by omega
  have heq : iter T (maxHeight (L := L)) BoundedJoinSemilattice.bot =
      iter T k BoundedJoinSemilattice.bot := by
    rw [← hdiff]
    exact iter_fixed_persists T BoundedJoinSemilattice.bot k hfix (maxHeight (L := L) - k)
  rw [heq, hfix]

omit [HeightBounded L] in
/-- Leastness of the Kleene fixed point: `iter T n bot ≤ p` for every pre-fixed point `T p ≤ p`. -/
theorem kleene_fixpoint_least (T : L → L)
    (hmono : ∀ a b, BoundedJoinSemilattice.le a b → BoundedJoinSemilattice.le (T a) (T b))
    (p : L) (hpre : BoundedJoinSemilattice.le (T p) p) :
    ∀ n, BoundedJoinSemilattice.le (iter T n BoundedJoinSemilattice.bot) p := by
  intro n
  induction n with
  | zero => exact BoundedJoinSemilattice.bot_le p
  | succ n ih => exact BoundedJoinSemilattice.le_trans (hmono _ _ ih) hpre

end HeightBounded

/-! ============================================================================
    Part 2: Concrete Zed Lattice Carriers (Mirroring `calm_lattices.zed`)
    ============================================================================ -/

/-! ### 2.1 `BoolOr` Lattice (`BoolOrLattice`, height 1) -/

structure BoolOr where
  val : Bool
  deriving DecidableEq, Repr

instance : BoundedJoinSemilattice BoolOr where
  bot := ⟨false⟩
  join a b := ⟨a.val || b.val⟩
  join_assoc a b c := by cases a; cases b; cases c; simp [Bool.or_assoc]
  join_comm a b := by cases a; cases b; simp [Bool.or_comm]
  join_idem a := by cases a; simp
  bot_join a := by cases a; simp

instance : HeightBounded BoolOr where
  height a := if a.val then 1 else 0
  maxHeight := 1
  height_le_max a := by cases a with | mk v => cases v <;> decide
  height_mono {a b} h := by
    cases a with | mk va =>
    cases b with | mk vb =>
    cases va <;> cases vb <;> simp_all [BoundedJoinSemilattice.le, BoundedJoinSemilattice.join]
  height_strict_of_lt {a b} h := by
    cases a with | mk va =>
    cases b with | mk vb =>
    cases va <;> cases vb <;> simp_all [BoundedJoinSemilattice.lt, BoundedJoinSemilattice.le,
      BoundedJoinSemilattice.join]

/-! ### 2.2 `MaxNatBound hi` Lattice (`MaxIntLattice` over `[0, hi]`, height `hi`) -/

structure MaxNatBound (hi : Nat) where
  val : Nat
  le_hi : val ≤ hi
  deriving DecidableEq, Repr

theorem MaxNatBound.ext {hi : Nat} {a b : MaxNatBound hi} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

def MaxNatBound.joinOp {hi : Nat} (a b : MaxNatBound hi) : MaxNatBound hi :=
  ⟨Nat.max a.val b.val, Nat.max_le.mpr ⟨a.le_hi, b.le_hi⟩⟩

instance (hi : Nat) : BoundedJoinSemilattice (MaxNatBound hi) where
  bot := ⟨0, Nat.zero_le hi⟩
  join := MaxNatBound.joinOp
  join_assoc a b c := MaxNatBound.ext (by simp [MaxNatBound.joinOp, Nat.max_assoc])
  join_comm a b := MaxNatBound.ext (by simp [MaxNatBound.joinOp, Nat.max_comm])
  join_idem a := MaxNatBound.ext (by simp [MaxNatBound.joinOp])
  bot_join a := MaxNatBound.ext (by simp [MaxNatBound.joinOp])

theorem MaxNatBound.le_iff {hi : Nat} {a b : MaxNatBound hi} :
    BoundedJoinSemilattice.le a b ↔ a.val ≤ b.val := by
  constructor
  · intro h
    have hv : Nat.max a.val b.val = b.val := congrArg MaxNatBound.val h
    have hle : a.val ≤ Nat.max a.val b.val := Nat.le_max_left a.val b.val
    omega
  · intro h
    apply MaxNatBound.ext
    show Nat.max a.val b.val = b.val
    exact Nat.max_eq_right h

instance (hi : Nat) : HeightBounded (MaxNatBound hi) where
  height a := a.val
  maxHeight := hi
  height_le_max a := a.le_hi
  height_mono {a b} h := (MaxNatBound.le_iff).mp h
  height_strict_of_lt {a b} h := by
    have hle : a.val ≤ b.val := (MaxNatBound.le_iff).mp h.1
    have hne : a.val ≠ b.val := fun hv => h.2 (MaxNatBound.ext hv)
    omega

/-! ### 2.3 `MinNatBound hi` Lattice (`MinIntLattice` over `[0, hi]`, height `hi`) -/

structure MinNatBound (hi : Nat) where
  val : Nat
  le_hi : val ≤ hi
  deriving DecidableEq, Repr

theorem MinNatBound.ext {hi : Nat} {a b : MinNatBound hi} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

def MinNatBound.joinOp {hi : Nat} (a b : MinNatBound hi) : MinNatBound hi :=
  ⟨Nat.min a.val b.val, Nat.le_trans (Nat.min_le_left a.val b.val) a.le_hi⟩

instance (hi : Nat) : BoundedJoinSemilattice (MinNatBound hi) where
  bot := ⟨hi, Nat.le_refl hi⟩
  join := MinNatBound.joinOp
  join_assoc a b c := MinNatBound.ext (by simp [MinNatBound.joinOp, Nat.min_assoc])
  join_comm a b := MinNatBound.ext (by simp [MinNatBound.joinOp, Nat.min_comm])
  join_idem a := MinNatBound.ext (by simp [MinNatBound.joinOp])
  bot_join a := MinNatBound.ext (by
    show Nat.min hi a.val = a.val
    exact Nat.min_eq_right a.le_hi)

theorem MinNatBound.le_iff {hi : Nat} {a b : MinNatBound hi} :
    BoundedJoinSemilattice.le a b ↔ b.val ≤ a.val := by
  constructor
  · intro h
    have hv : Nat.min a.val b.val = b.val := congrArg MinNatBound.val h
    have hle : Nat.min a.val b.val ≤ a.val := Nat.min_le_left a.val b.val
    omega
  · intro h
    apply MinNatBound.ext
    show Nat.min a.val b.val = b.val
    exact Nat.min_eq_right h

instance (hi : Nat) : HeightBounded (MinNatBound hi) where
  height a := hi - a.val
  maxHeight := hi
  height_le_max a := Nat.sub_le hi a.val
  height_mono {a b} h := by
    have hle : b.val ≤ a.val := (MinNatBound.le_iff).mp h
    have ha := a.le_hi
    omega
  height_strict_of_lt {a b} h := by
    have hle : b.val ≤ a.val := (MinNatBound.le_iff).mp h.1
    have hne : a.val ≠ b.val := fun hv => h.2 (MinNatBound.ext hv)
    have ha := a.le_hi
    omega

/-! ### 2.4 `FinSetLattice n` (`SetUnionLattice` over `Fin n`, height `n`) with Inclusion-Exclusion -/

/-- Bounded finite subset of `{0, ..., n - 1}` represented by its characteristic predicate. -/
structure FinSetLattice (n : Nat) where
  mem : Fin n → Bool

namespace FinSetLattice

theorem ext {n : Nat} {a b : FinSetLattice n} (h : ∀ i : Fin n, a.mem i = b.mem i) : a = b := by
  cases a; cases b
  congr
  funext i
  exact h i

/-- Decidable equality on `FinSetLattice n` via prefix check. -/
def eqPrefix {n : Nat} (a b : FinSetLattice n) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk =>
      (a.mem ⟨k, hk⟩ == b.mem ⟨k, hk⟩) && eqPrefix a b k (Nat.le_of_succ_le hk)

theorem eqPrefix_true_iff {n : Nat} (a b : FinSetLattice n) :
    ∀ (k : Nat) (hk : k ≤ n),
      eqPrefix a b k hk = true ↔ ∀ i : Fin n, i.val < k → a.mem i = b.mem i := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [eqPrefix]
  | succ k ih =>
    intro hk
    simp only [eqPrefix, Bool.and_eq_true, beq_iff_eq, ih (Nat.le_of_succ_le hk)]
    constructor
    · rintro ⟨hlast, hprev⟩ i hi
      by_cases hEq : i.val = k
      · have hfin : i = ⟨k, hk⟩ := Fin.ext hEq
        rw [hfin]
        exact hlast
      · exact hprev i (by omega)
    · intro hall
      exact ⟨hall ⟨k, hk⟩ (Nat.lt_succ_self k), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

instance (n : Nat) : DecidableEq (FinSetLattice n) := fun a b =>
  if h : eqPrefix a b n (Nat.le_refl n) = true then
    isTrue (ext (fun i => (eqPrefix_true_iff a b n (Nat.le_refl n)).mp h i i.isLt))
  else
    isFalse (fun heq => by
      subst heq
      have htrue : eqPrefix a a n (Nat.le_refl n) = true :=
        (eqPrefix_true_iff a a n (Nat.le_refl n)).mpr (fun _ _ => rfl)
      exact h htrue)

/-- Empty set (`bot`). -/
def empty (n : Nat) : FinSetLattice n := ⟨fun _ => false⟩

/-- Full universe set (`top`). -/
def full (n : Nat) : FinSetLattice n := ⟨fun _ => true⟩

/-- Singleton set `{i}`. -/
def singleton {n : Nat} (i : Fin n) : FinSetLattice n := ⟨fun j => j == i⟩

/-- Insert element `i`. -/
def insert {n : Nat} (s : FinSetLattice n) (i : Fin n) : FinSetLattice n :=
  ⟨fun j => s.mem j || (j == i)⟩

/-- Set union (`join`). -/
def union {n : Nat} (a b : FinSetLattice n) : FinSetLattice n :=
  ⟨fun i => a.mem i || b.mem i⟩

/-- Set intersection (`meet`). -/
def inter {n : Nat} (a b : FinSetLattice n) : FinSetLattice n :=
  ⟨fun i => a.mem i && b.mem i⟩

/-- Set complement inside `Fin n`. -/
def compl {n : Nat} (a : FinSetLattice n) : FinSetLattice n :=
  ⟨fun i => !a.mem i⟩

/-- Prefix cardinality: counts elements `j < k` with `s.mem j = true`. -/
def cardPrefix {n : Nat} (s : FinSetLattice n) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
      (if s.mem ⟨k, hk⟩ then 1 else 0) + cardPrefix s k (Nat.le_of_succ_le hk)

/-- Cardinality of a `FinSetLattice n`. -/
def card {n : Nat} (s : FinSetLattice n) : Nat := cardPrefix s n (Nat.le_refl n)

theorem cardPrefix_empty (n : Nat) : ∀ (k : Nat) (hk : k ≤ n), cardPrefix (empty n) k hk = 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold cardPrefix
    rw [ih (Nat.le_of_succ_le hk)]
    rfl

theorem card_empty (n : Nat) : card (empty n) = 0 :=
  cardPrefix_empty n n (Nat.le_refl n)

theorem cardPrefix_full (n : Nat) : ∀ (k : Nat) (hk : k ≤ n), cardPrefix (full n) k hk = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold cardPrefix
    rw [ih (Nat.le_of_succ_le hk)]
    show (if true = true then 1 else 0) + k = k + 1
    simp [Nat.add_comm]

theorem card_full (n : Nat) : card (full n) = n :=
  cardPrefix_full n n (Nat.le_refl n)

theorem cardPrefix_le {n : Nat} (s : FinSetLattice n) :
    ∀ (k : Nat) (hk : k ≤ n), cardPrefix s k hk ≤ k := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_refl 0
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    unfold cardPrefix
    cases s.mem ⟨k, hk⟩ <;> simp <;> omega

theorem card_le_n {n : Nat} (s : FinSetLattice n) : card s ≤ n :=
  cardPrefix_le s n (Nat.le_refl n)

theorem cardPrefix_mono {n : Nat} {a b : FinSetLattice n}
    (hsub : ∀ i : Fin n, a.mem i = true → b.mem i = true) :
    ∀ (k : Nat) (hk : k ≤ n), cardPrefix a k hk ≤ cardPrefix b k hk := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_refl 0
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    unfold cardPrefix
    cases ha : a.mem ⟨k, hk⟩
    · cases b.mem ⟨k, hk⟩ <;> simp <;> omega
    · have hb := hsub ⟨k, hk⟩ ha
      rw [hb]
      simp
      omega

theorem card_mono {n : Nat} {a b : FinSetLattice n}
    (hsub : ∀ i : Fin n, a.mem i = true → b.mem i = true) :
    card a ≤ card b :=
  cardPrefix_mono hsub n (Nat.le_refl n)

theorem cardPrefix_strict_of_witness {n : Nat} {a b : FinSetLattice n}
    (hsub : ∀ i : Fin n, a.mem i = true → b.mem i = true)
    (w : Fin n) (hwa : a.mem w = false) (hwb : b.mem w = true) :
    ∀ (k : Nat) (hk : k ≤ n), w.val < k → cardPrefix a k hk < cardPrefix b k hk := by
  intro k
  induction k with
  | zero => intro _ hw; omega
  | succ k ih =>
    intro hk hw
    unfold cardPrefix
    by_cases hEq : w.val = k
    · have hfin : w = ⟨k, hk⟩ := Fin.ext hEq
      rw [← hfin, hwa, hwb]
      have hprev := cardPrefix_mono hsub k (Nat.le_of_succ_le hk)
      simp
      omega
    · have hprev := ih (Nat.le_of_succ_le hk) (by omega)
      cases ha : a.mem ⟨k, hk⟩
      · cases b.mem ⟨k, hk⟩ <;> simp <;> omega
      · have hb := hsub ⟨k, hk⟩ ha
        rw [hb]
        simp
        omega

private theorem bool_or_and_bit (x y : Bool) :
    (if (x || y) = true then 1 else 0) + (if (x && y) = true then 1 else 0) =
      (if x = true then 1 else 0) + (if y = true then 1 else 0) := by
  cases x <;> cases y <;> rfl

private theorem bool_compl_bit (x : Bool) :
    (if x = true then 1 else 0) + (if (!x) = true then 1 else 0) = 1 := by
  cases x <;> rfl

/-- Inclusion-Exclusion on `FinSetLattice n`: `card (a ∪ b) + card (a ∩ b) = card a + card b`. -/
theorem cardPrefix_union_add_inter {n : Nat} (a b : FinSetLattice n) :
    ∀ (k : Nat) (hk : k ≤ n),
      cardPrefix (union a b) k hk + cardPrefix (inter a b) k hk =
        cardPrefix a k hk + cardPrefix b k hk := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    unfold cardPrefix
    have hbit :
        (if (union a b).mem ⟨k, hk⟩ = true then 1 else 0) +
          (if (inter a b).mem ⟨k, hk⟩ = true then 1 else 0) =
        (if a.mem ⟨k, hk⟩ = true then 1 else 0) + (if b.mem ⟨k, hk⟩ = true then 1 else 0) :=
      bool_or_and_bit (a.mem ⟨k, hk⟩) (b.mem ⟨k, hk⟩)
    omega

theorem card_union_add_inter {n : Nat} (a b : FinSetLattice n) :
    card (union a b) + card (inter a b) = card a + card b :=
  cardPrefix_union_add_inter a b n (Nat.le_refl n)

/-- Complement cardinality: `card a + card (compl a) = n`. -/
theorem cardPrefix_add_compl {n : Nat} (a : FinSetLattice n) :
    ∀ (k : Nat) (hk : k ≤ n),
      cardPrefix a k hk + cardPrefix (compl a) k hk = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    unfold cardPrefix
    have hbit :
        (if a.mem ⟨k, hk⟩ = true then 1 else 0) +
          (if (compl a).mem ⟨k, hk⟩ = true then 1 else 0) = 1 :=
      bool_compl_bit (a.mem ⟨k, hk⟩)
    omega

theorem card_add_compl {n : Nat} (a : FinSetLattice n) :
    card a + card (compl a) = n :=
  cardPrefix_add_compl a n (Nat.le_refl n)

/-- Positive cardinality guarantees an explicit element witness `w : Fin n`. -/
theorem exists_mem_of_cardPrefix_pos {n : Nat} (s : FinSetLattice n) :
    ∀ (k : Nat) (hk : k ≤ n), 0 < cardPrefix s k hk → ∃ w : Fin n, s.mem w = true := by
  intro k
  induction k with
  | zero => intro _ h; simp [cardPrefix] at h
  | succ k ih =>
    intro hk hpos
    simp only [cardPrefix] at hpos
    cases hm : s.mem ⟨k, hk⟩
    · simp only [hm, Bool.false_eq_true, ite_false, Nat.zero_add] at hpos
      exact ih (Nat.le_of_succ_le hk) hpos
    · exact ⟨⟨k, hk⟩, hm⟩

theorem exists_mem_of_card_pos {n : Nat} (s : FinSetLattice n) (h : 0 < card s) :
    ∃ w : Fin n, s.mem w = true :=
  exists_mem_of_cardPrefix_pos s n (Nat.le_refl n) h

theorem exists_diff_of_ne {n : Nat} {a b : FinSetLattice n} (hne : a ≠ b) :
    ∃ i : Fin n, a.mem i ≠ b.mem i := by
  by_cases h : eqPrefix a b n (Nat.le_refl n) = true
  · exfalso
    exact hne (ext (fun i => (eqPrefix_true_iff a b n (Nat.le_refl n)).mp h i i.isLt))
  · have aux : ∀ (k : Nat) (hk : k ≤ n), eqPrefix a b k hk = false →
        ∃ i : Fin n, a.mem i ≠ b.mem i := by
      intro k
      induction k with
      | zero => intro _ hf; simp [eqPrefix] at hf
      | succ k ih =>
        intro hk hf
        simp only [eqPrefix, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hf
        cases hf with
        | inl hneq => exact ⟨⟨k, hk⟩, hneq⟩
        | inr hprev => exact ih (Nat.le_of_succ_le hk) hprev
    have hfalse : eqPrefix a b n (Nat.le_refl n) = false := by
      cases hval : eqPrefix a b n (Nat.le_refl n)
      · rfl
      · exact absurd hval h
    exact aux n (Nat.le_refl n) hfalse

instance (n : Nat) : BoundedJoinSemilattice (FinSetLattice n) where
  bot := empty n
  join := union
  join_assoc a b c := ext (fun i => by simp [union, Bool.or_assoc])
  join_comm a b := ext (fun i => by simp [union, Bool.or_comm])
  join_idem a := ext (fun i => by simp [union])
  bot_join a := ext (fun i => by simp [empty, union])

theorem le_iff {n : Nat} {a b : FinSetLattice n} :
    BoundedJoinSemilattice.le a b ↔ ∀ i : Fin n, a.mem i = true → b.mem i = true := by
  constructor
  · intro h i ha
    have hi : (a.mem i || b.mem i) = b.mem i := congrArg (fun s => s.mem i) h
    rw [ha, Bool.true_or] at hi
    exact hi.symm
  · intro h
    apply ext
    intro i
    show (a.mem i || b.mem i) = b.mem i
    cases ha : a.mem i
    · simp
    · simp [h i ha]

instance (n : Nat) : HeightBounded (FinSetLattice n) where
  height := card
  maxHeight := n
  height_le_max := card_le_n
  height_mono {a b} h := card_mono ((le_iff).mp h)
  height_strict_of_lt {a b} h := by
    have hsub := (le_iff).mp h.1
    obtain ⟨w, hne⟩ := exists_diff_of_ne h.2
    cases hwa : a.mem w
    · cases hwb : b.mem w
      · rw [hwa, hwb] at hne; exact absurd rfl hne
      · exact cardPrefix_strict_of_witness hsub w hwa hwb n (Nat.le_refl n) w.isLt
    · have hwb := hsub w hwa
      rw [hwa, hwb] at hne
      exact absurd rfl hne

theorem insert_eq_union_singleton {n : Nat} (s : FinSetLattice n) (i : Fin n) :
    insert s i = union s (singleton i) := rfl

theorem le_insert {n : Nat} (s : FinSetLattice n) (i : Fin n) :
    BoundedJoinSemilattice.le s (insert s i) :=
  BoundedJoinSemilattice.le_join_left s (singleton i)

theorem mem_insert_self {n : Nat} (s : FinSetLattice n) (i : Fin n) :
    (insert s i).mem i = true := by
  simp [insert]

theorem insert_comm {n : Nat} (s : FinSetLattice n) (i j : Fin n) :
    insert (insert s i) j = insert (insert s j) i := by
  apply ext
  intro k
  simp only [insert]
  cases s.mem k <;> cases (k == i) <;> cases (k == j) <;> rfl

theorem insert_idem {n : Nat} (s : FinSetLattice n) (i : Fin n) :
    insert (insert s i) i = insert s i := by
  apply ext
  intro k
  simp only [insert]
  cases s.mem k <;> cases (k == i) <;> rfl

end FinSetLattice

/-! ### 2.5 Product Lattice (`L₁ × L₂`) -/

instance {L₁ L₂ : Type} [BoundedJoinSemilattice L₁] [BoundedJoinSemilattice L₂] :
    BoundedJoinSemilattice (L₁ × L₂) where
  bot := (BoundedJoinSemilattice.bot, BoundedJoinSemilattice.bot)
  join a b := (BoundedJoinSemilattice.join a.1 b.1, BoundedJoinSemilattice.join a.2 b.2)
  join_assoc a b c := by
    apply Prod.ext
    · exact BoundedJoinSemilattice.join_assoc a.1 b.1 c.1
    · exact BoundedJoinSemilattice.join_assoc a.2 b.2 c.2
  join_comm a b := by
    apply Prod.ext
    · exact BoundedJoinSemilattice.join_comm a.1 b.1
    · exact BoundedJoinSemilattice.join_comm a.2 b.2
  join_idem a := by
    apply Prod.ext
    · exact BoundedJoinSemilattice.join_idem a.1
    · exact BoundedJoinSemilattice.join_idem a.2
  bot_join a := by
    apply Prod.ext
    · exact BoundedJoinSemilattice.bot_join a.1
    · exact BoundedJoinSemilattice.bot_join a.2

theorem prod_le_iff {L₁ L₂ : Type} [BoundedJoinSemilattice L₁] [BoundedJoinSemilattice L₂]
    {a b : L₁ × L₂} :
    BoundedJoinSemilattice.le a b ↔
      BoundedJoinSemilattice.le a.1 b.1 ∧ BoundedJoinSemilattice.le a.2 b.2 := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · intro ⟨h1, h2⟩
    exact Prod.ext h1 h2

instance {L₁ L₂ : Type} [BoundedJoinSemilattice L₁] [BoundedJoinSemilattice L₂]
    [HeightBounded L₁] [HeightBounded L₂] :
    HeightBounded (L₁ × L₂) where
  height p := HeightBounded.height p.1 + HeightBounded.height p.2
  maxHeight := HeightBounded.maxHeight (L := L₁) + HeightBounded.maxHeight (L := L₂)
  height_le_max p := Nat.add_le_add (HeightBounded.height_le_max p.1) (HeightBounded.height_le_max p.2)
  height_mono {a b} h := by
    have ⟨h1, h2⟩ := prod_le_iff.mp h
    exact Nat.add_le_add (HeightBounded.height_mono h1) (HeightBounded.height_mono h2)
  height_strict_of_lt {a b} h := by
    have ⟨h1, h2⟩ := prod_le_iff.mp h.1
    by_cases hfst : a.1 = b.1
    · have hsnd : a.2 ≠ b.2 := fun hs => h.2 (Prod.ext hfst hs)
      have hlt2 := HeightBounded.height_strict_of_lt ⟨h2, hsnd⟩
      have hle1 := HeightBounded.height_mono h1
      omega
    · have hlt1 := HeightBounded.height_strict_of_lt ⟨h1, hfst⟩
      have hle2 := HeightBounded.height_mono h2
      omega

/-! ### 2.6 `FinMapMaxLattice k hi` (`MapUnionLattice` over `Fin k` → `MaxNatBound hi`, height `k * hi`) -/

/-- Bounded key-value map lattice (`Fin k → MaxNatBound hi`) with pointwise `max` join. -/
structure FinMapMaxLattice (k hi : Nat) where
  lookup : Fin k → MaxNatBound hi

namespace FinMapMaxLattice

theorem ext {k hi : Nat} {a b : FinMapMaxLattice k hi}
    (h : ∀ i : Fin k, a.lookup i = b.lookup i) : a = b := by
  cases a; cases b
  congr
  funext i
  exact h i

def sumPrefix {k hi : Nat} (m : FinMapMaxLattice k hi) : (j : Nat) → j ≤ k → Nat
  | 0, _ => 0
  | j + 1, hj => (m.lookup ⟨j, hj⟩).val + sumPrefix m j (Nat.le_of_succ_le hj)

def totalHeight {k hi : Nat} (m : FinMapMaxLattice k hi) : Nat :=
  sumPrefix m k (Nat.le_refl k)

theorem sumPrefix_le {k hi : Nat} (m : FinMapMaxLattice k hi) :
    ∀ (j : Nat) (hj : j ≤ k), sumPrefix m j hj ≤ j * hi := by
  intro j
  induction j with
  | zero => intro _; simp [sumPrefix]
  | succ j ih =>
    intro hj
    have hprev := ih (Nat.le_of_succ_le hj)
    have hcur := (m.lookup ⟨j, hj⟩).le_hi
    simp only [sumPrefix, Nat.succ_mul]
    omega

theorem sumPrefix_mono {k hi : Nat} {a b : FinMapMaxLattice k hi}
    (hle : ∀ i : Fin k, (a.lookup i).val ≤ (b.lookup i).val) :
    ∀ (j : Nat) (hj : j ≤ k), sumPrefix a j hj ≤ sumPrefix b j hj := by
  intro j
  induction j with
  | zero => intro _; exact Nat.le_refl 0
  | succ j ih =>
    intro hj
    have hprev := ih (Nat.le_of_succ_le hj)
    have hcur := hle ⟨j, hj⟩
    simp only [sumPrefix]
    omega

theorem sumPrefix_strict_of_witness {k hi : Nat} {a b : FinMapMaxLattice k hi}
    (hle : ∀ i : Fin k, (a.lookup i).val ≤ (b.lookup i).val)
    (w : Fin k) (hlt : (a.lookup w).val < (b.lookup w).val) :
    ∀ (j : Nat) (hj : j ≤ k), w.val < j → sumPrefix a j hj < sumPrefix b j hj := by
  intro j
  induction j with
  | zero => intro _ hw; omega
  | succ j ih =>
    intro hj hw
    simp only [sumPrefix]
    by_cases hEq : w.val = j
    · have hfin : w = ⟨j, hj⟩ := Fin.ext hEq
      rw [← hfin]
      have hprev := sumPrefix_mono hle j (Nat.le_of_succ_le hj)
      omega
    · have hprev := ih (Nat.le_of_succ_le hj) (by omega)
      have hcur := hle ⟨j, hj⟩
      omega

def eqPrefix {k hi : Nat} (a b : FinMapMaxLattice k hi) : (j : Nat) → j ≤ k → Bool
  | 0, _ => true
  | j + 1, hj => (a.lookup ⟨j, hj⟩ == b.lookup ⟨j, hj⟩) && eqPrefix a b j (Nat.le_of_succ_le hj)

theorem eqPrefix_true_iff {k hi : Nat} (a b : FinMapMaxLattice k hi) :
    ∀ (j : Nat) (hj : j ≤ k),
      eqPrefix a b j hj = true ↔ ∀ i : Fin k, i.val < j → a.lookup i = b.lookup i := by
  intro j
  induction j with
  | zero => intro _; simp [eqPrefix]
  | succ j ih =>
    intro hj
    simp only [eqPrefix, Bool.and_eq_true, beq_iff_eq, ih (Nat.le_of_succ_le hj)]
    constructor
    · rintro ⟨hlast, hprev⟩ i hi
      by_cases hEq : i.val = j
      · have hfin : i = ⟨j, hj⟩ := Fin.ext hEq
        rw [hfin]; exact hlast
      · exact hprev i (by omega)
    · intro hall
      exact ⟨hall ⟨j, hj⟩ (Nat.lt_succ_self j), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

theorem exists_diff_of_ne {k hi : Nat} {a b : FinMapMaxLattice k hi} (hne : a ≠ b) :
    ∃ i : Fin k, a.lookup i ≠ b.lookup i := by
  by_cases h : eqPrefix a b k (Nat.le_refl k) = true
  · exfalso
    exact hne (ext (fun i => (eqPrefix_true_iff a b k (Nat.le_refl k)).mp h i i.isLt))
  · have aux : ∀ (j : Nat) (hj : j ≤ k), eqPrefix a b j hj = false →
        ∃ i : Fin k, a.lookup i ≠ b.lookup i := by
      intro j
      induction j with
      | zero => intro _ hf; simp [eqPrefix] at hf
      | succ j ih =>
        intro hj hf
        simp only [eqPrefix, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hf
        cases hf with
        | inl hneq => exact ⟨⟨j, hj⟩, hneq⟩
        | inr hprev => exact ih (Nat.le_of_succ_le hj) hprev
    have hfalse : eqPrefix a b k (Nat.le_refl k) = false := by
      cases hval : eqPrefix a b k (Nat.le_refl k)
      · rfl
      · exact absurd hval h
    exact aux k (Nat.le_refl k) hfalse

instance (k hi : Nat) : BoundedJoinSemilattice (FinMapMaxLattice k hi) where
  bot := ⟨fun _ => BoundedJoinSemilattice.bot⟩
  join a b := ⟨fun i => BoundedJoinSemilattice.join (a.lookup i) (b.lookup i)⟩
  join_assoc a b c := ext (fun i => BoundedJoinSemilattice.join_assoc (a.lookup i) (b.lookup i) (c.lookup i))
  join_comm a b := ext (fun i => BoundedJoinSemilattice.join_comm (a.lookup i) (b.lookup i))
  join_idem a := ext (fun i => BoundedJoinSemilattice.join_idem (a.lookup i))
  bot_join a := ext (fun i => BoundedJoinSemilattice.bot_join (a.lookup i))

theorem le_iff {k hi : Nat} {a b : FinMapMaxLattice k hi} :
    BoundedJoinSemilattice.le a b ↔ ∀ i : Fin k, (a.lookup i).val ≤ (b.lookup i).val := by
  constructor
  · intro h i
    have hi : BoundedJoinSemilattice.join (a.lookup i) (b.lookup i) = b.lookup i :=
      congrArg (fun m => m.lookup i) h
    exact (MaxNatBound.le_iff).mp hi
  · intro h
    apply ext
    intro i
    exact (MaxNatBound.le_iff).mpr (h i)

instance (k hi : Nat) : HeightBounded (FinMapMaxLattice k hi) where
  height := totalHeight
  maxHeight := k * hi
  height_le_max m := sumPrefix_le m k (Nat.le_refl k)
  height_mono {a b} h := sumPrefix_mono ((le_iff).mp h) k (Nat.le_refl k)
  height_strict_of_lt {a b} h := by
    have hle := (le_iff).mp h.1
    obtain ⟨w, hne⟩ := exists_diff_of_ne h.2
    have hlt : (a.lookup w).val < (b.lookup w).val := by
      have hwle := hle w
      have hwne : (a.lookup w).val ≠ (b.lookup w).val := fun hv => hne (MaxNatBound.ext hv)
      omega
    exact sumPrefix_strict_of_witness hle w hlt k (Nat.le_refl k) w.isLt

end FinMapMaxLattice



/-! ============================================================================
    Part 3: Commitment-Lane Signers (`#singleOwner`, `#quorum(k, n)`, `#witness`,
            `#escrow`) & Linearizable No-Split-Brain Agreement
    ============================================================================ -/

/-- Non-monotone commitment barrier category (mirrors `calm_verdict.zed :: CommitKind`). -/
inductive CommitKind where
  | absence
  | ordering
  | choice
  | finalAggregation
  deriving DecidableEq, Repr

/-- Commitment-lane signer policy (mirrors `calm_verdict.zed :: CommitSigner`
    and `design/05-compilation-and-runtime/05-runtime-and-parallelism.md §5.4`). -/
inductive CommitSigner where
  | singleOwner (ownerId : Nat)
  | quorum (k n : Nat)
  | witness
  | escrow (share : Nat)
  | localRuntime
  deriving DecidableEq, Repr

/-- Default `#cluster` commitment signer for each `CommitKind`
    (with majority quorum `n / 2 + 1` of `n` replicas for `#absence`). -/
def defaultCommitSigner (kind : CommitKind) (n : Nat) : CommitSigner :=
  match kind with
  | .absence => .quorum (n / 2 + 1) n
  | .ordering => .singleOwner 0
  | .choice => .escrow 1
  | .finalAggregation => .witness

/-- Canonical result of an LVar or commitment-lane read: either a converged value
    `.ready v` or Zed's unignorable failure atom `.notYetFinal` (`#notYetFinal`). -/
inductive ReadResult (α : Type) where
  | ready (v : α)
  | notYetFinal
  deriving DecidableEq, Repr

/-- Wave-scoped commitment payload sealed by a commitment-lane signer. -/
structure CommitPayload where
  wave : Nat
  frontierHash : Nat
  val : Nat
  deriving DecidableEq, Repr

/-! ### 3.1 `#singleOwner` Signer: Designated Authority, Uniqueness, & Partition Fail-Closed -/

/-- A signed frontier certificate carrying the signing replica ID and payload. -/
structure OwnerCert where
  signerId : Nat
  payload : CommitPayload
  deriving DecidableEq, Repr

/-- Designated owner authority predicate for `#singleOwner(ownerId)`. -/
def validOwnerCert (ownerId : Nat) (cert : OwnerCert) : Prop :=
  cert.signerId = ownerId

/-- Append-only honest owner log mapping each wave to at most one signed payload
    (non-equivocation invariant). -/
structure OwnerLog where
  ownerId : Nat
  signed : Nat → Option CommitPayload

/-- Record a payload for `p.wave` only if not yet signed (append-only, non-equivocating). -/
def ownerLogSign (log : OwnerLog) (p : CommitPayload) : OwnerLog :=
  { log with
    signed := fun w =>
      if w = p.wave then
        match log.signed w with
        | some existing => some existing
        | none => some p
      else
        log.signed w }

/-- Monotone extension ordering on `OwnerLog`: signed entries are never retracted or altered. -/
def OwnerLogLe (l₁ l₂ : OwnerLog) : Prop :=
  l₁.ownerId = l₂.ownerId ∧ ∀ w p, l₁.signed w = some p → l₂.signed w = some p

/-- A certificate is validly backed by an honest `OwnerLog`. -/
def OwnerCertBacked (log : OwnerLog) (cert : OwnerCert) : Prop :=
  validOwnerCert log.ownerId cert ∧ log.signed cert.payload.wave = some cert.payload

/-- Owner-lane read: returns `.ready p` iff the owner has signed wave `w`, else `.notYetFinal`. -/
def ownerRead (log : OwnerLog) (w : Nat) : ReadResult CommitPayload :=
  match log.signed w with
  | some p => .ready p
  | none => .notYetFinal

theorem ownerLogSign_monotone (log : OwnerLog) (p : CommitPayload) :
    OwnerLogLe log (ownerLogSign log p) := by
  refine ⟨rfl, ?_⟩
  intro w q hq
  simp only [ownerLogSign]
  by_cases hw : w = p.wave
  · subst hw; simp [hq]
  · simp [hw, hq]

theorem ownerLogSign_preserves_existing (log : OwnerLog) (p q : CommitPayload)
    (hex : log.signed q.wave = some q) :
    (ownerLogSign log p).signed q.wave = some q :=
  (ownerLogSign_monotone log p).2 q.wave q hex

theorem owner_cert_unique_per_wave (log : OwnerLog) (c₁ c₂ : OwnerCert)
    (h₁ : OwnerCertBacked log c₁) (h₂ : OwnerCertBacked log c₂)
    (hwave : c₁.payload.wave = c₂.payload.wave) :
    c₁.payload = c₂.payload := by
  have heq₁ := h₁.2
  have heq₂ := h₂.2
  rw [← hwave] at heq₂
  rw [heq₁] at heq₂
  exact Option.some.inj heq₂

theorem owner_read_no_retraction {l₁ l₂ : OwnerLog} (hle : OwnerLogLe l₁ l₂)
    (w : Nat) (p : CommitPayload) (hr : ownerRead l₁ w = .ready p) :
    ownerRead l₂ w = .ready p := by
  unfold ownerRead at hr ⊢
  cases h : l₁.signed w with
  | none => simp [h] at hr
  | some q =>
    simp [h] at hr
    subst hr
    rw [hle.2 w q h]

theorem owner_read_notYetFinal_when_unsigned (log : OwnerLog) (w : Nat)
    (hnone : log.signed w = none) :
    ownerRead log w = .notYetFinal := by
  simp [ownerRead, hnone]

/-- Partition fail-closed property: if the designated `ownerId` is outside the
    reachable replica set `reachable`, no reachable replica can forge a valid `OwnerCert`. -/
theorem owner_partition_fails_closed (ownerId : Nat) (reachable : List Nat)
    (hpart : ownerId ∉ reachable) (r : Nat) (hr : r ∈ reachable) (p : CommitPayload) :
    ¬ validOwnerCert ownerId ⟨r, p⟩ := by
  intro hvalid
  unfold validOwnerCert at hvalid
  simp only at hvalid
  subst hvalid
  exact hpart hr

/-! ### 3.2 `#quorum(k, n)` Signer: Pigeonhole Intersection, No-Split-Brain, & Fault Tolerance -/

/-- Valid majority-intersection quorum parameters: `k ≤ n` and `2 * k > n`. -/
def QuorumParamsValid (k n : Nat) : Prop :=
  k ≤ n ∧ 2 * k > n

/-- Default majority quorum `k = n / 2 + 1` satisfies `QuorumParamsValid` for every `n ≥ 1`. -/
theorem majority_quorum_params_valid (n : Nat) (hn : 0 < n) :
    QuorumParamsValid (n / 2 + 1) n := by
  constructor <;> omega

/-- Constructive Quorum Intersection Theorem (Pigeonhole Principle via Inclusion-Exclusion):
    Any two subsets `Q₁ Q₂ : FinSetLattice n` of size `≥ k` with `2 * k > n` share at least
    one common replica `r : Fin n`. -/
theorem quorum_intersection_exists {n k : Nat} (hMaj : 2 * k > n)
    (Q₁ Q₂ : FinSetLattice n)
    (h₁ : k ≤ FinSetLattice.card Q₁) (h₂ : k ≤ FinSetLattice.card Q₂) :
    ∃ r : Fin n, Q₁.mem r = true ∧ Q₂.mem r = true := by
  have hie := FinSetLattice.card_union_add_inter Q₁ Q₂
  have hunion := FinSetLattice.card_le_n (FinSetLattice.union Q₁ Q₂)
  have hinterPos : 0 < FinSetLattice.card (FinSetLattice.inter Q₁ Q₂) := by omega
  obtain ⟨r, hr⟩ := FinSetLattice.exists_mem_of_card_pos (FinSetLattice.inter Q₁ Q₂) hinterPos
  simp only [FinSetLattice.inter, Bool.and_eq_true] at hr
  exact ⟨r, hr.1, hr.2⟩

/-- Quorum certificate backed by a subset of `Fin n` replicas. -/
structure QuorumCert (n : Nat) where
  voters : FinSetLattice n
  payload : CommitPayload

/-- A quorum certificate is valid for threshold `k` iff at least `k` distinct replicas signed it. -/
def validQuorumCert {n : Nat} (k : Nat) (cert : QuorumCert n) : Prop :=
  k ≤ FinSetLattice.card cert.voters

/-- Honest replica vote table: each replica `r : Fin n` votes for at most one payload per wave. -/
def HonestVoteTable (n : Nat) : Type := Fin n → Nat → Option CommitPayload

/-- Certificate backing invariant: every voter in `cert.voters` cast its wave vote for `cert.payload`. -/
def CertBackedByVotes {n : Nat} (votes : HonestVoteTable n) (cert : QuorumCert n) : Prop :=
  ∀ r : Fin n, cert.voters.mem r = true → votes r cert.payload.wave = some cert.payload

/-- Linearizable No-Split-Brain Agreement Theorem for `#quorum(k, n)`:
    If `2 * k > n` and two valid `k`-quorum certificates for the same wave are backed by an
    honest single-vote-per-wave replica table, they MUST commit the exact same payload. -/
theorem quorum_no_split_brain {n k : Nat} (hMaj : 2 * k > n)
    (votes : HonestVoteTable n) (c₁ c₂ : QuorumCert n)
    (hv₁ : validQuorumCert k c₁) (hv₂ : validQuorumCert k c₂)
    (hb₁ : CertBackedByVotes votes c₁) (hb₂ : CertBackedByVotes votes c₂)
    (hwave : c₁.payload.wave = c₂.payload.wave) :
    c₁.payload = c₂.payload := by
  obtain ⟨r, hr₁, hr₂⟩ := quorum_intersection_exists hMaj c₁.voters c₂.voters hv₁ hv₂
  have hvote₁ := hb₁ r hr₁
  have hvote₂ := hb₂ r hr₂
  rw [← hwave] at hvote₂
  rw [hvote₁] at hvote₂
  exact Option.some.inj hvote₂

/-- Monotonicity of quorum validity: adding more replica signatures never invalidates a quorum. -/
theorem quorum_cert_monotone {n k : Nat} {Q₁ Q₂ : FinSetLattice n} (p : CommitPayload)
    (hle : BoundedJoinSemilattice.le Q₁ Q₂) (hv : validQuorumCert k ⟨Q₁, p⟩) :
    validQuorumCert k ⟨Q₂, p⟩ := by
  simp only [validQuorumCert] at hv ⊢
  have hmono : FinSetLattice.card Q₁ ≤ FinSetLattice.card Q₂ :=
    FinSetLattice.card_mono (FinSetLattice.le_iff.mp hle)
  omega

/-- Fault-Tolerance / Liveness Theorem for `#quorum(k, n)`:
    If at most `n - k` replicas are failed/partitioned (`k ≤ n`), the remaining healthy replicas
    (`FinSetLattice.compl failed`) have cardinality `≥ k` and can still form a valid quorum. -/
theorem quorum_tolerates_n_minus_k_faults {n k : Nat} (hkn : k ≤ n)
    (failed : FinSetLattice n) (hfaults : FinSetLattice.card failed ≤ n - k) :
    k ≤ FinSetLattice.card (FinSetLattice.compl failed) := by
  have hcompl := FinSetLattice.card_add_compl failed
  omega

/-! ### 3.3 `#witness` Signer: Coordinator Seal, Append-Only Persistence, & Offline Replay Verification -/

/-- Coordinator witness log mapping each wave to at most one sealed `frontierHash`. -/
structure WitnessLog where
  sealed : Nat → Option Nat

/-- Empty initial witness log. -/
def witnessLogEmpty : WitnessLog := ⟨fun _ => none⟩

/-- Append-only witness seal operation: seals `(w, hash)` iff `w` is not yet sealed. -/
def witnessSeal (log : WitnessLog) (w frontierHash : Nat) : WitnessLog :=
  ⟨fun w' =>
    if w' = w then
      match log.sealed w' with
      | some existing => some existing
      | none => some frontierHash
    else
      log.sealed w'⟩

/-- Monotone extension ordering on `WitnessLog`. -/
def WitnessLogLe (l₁ l₂ : WitnessLog) : Prop :=
  ∀ w h, l₁.sealed w = some h → l₂.sealed w = some h

/-- Witness-gated read of a wave's sealed frontier hash; returns `#notYetFinal` before seal. -/
def witnessRead (log : WitnessLog) (w : Nat) : ReadResult Nat :=
  match log.sealed w with
  | some h => .ready h
  | none => .notYetFinal

/-- Offline replay-log verification predicate for a claimed `(w, frontierHash)` seal. -/
def witnessVerifyReplay (log : WitnessLog) (w frontierHash : Nat) : Bool :=
  log.sealed w == some frontierHash

theorem witnessLogLe_refl (l : WitnessLog) : WitnessLogLe l l := fun _ _ h => h

theorem witnessLogLe_trans {l₁ l₂ l₃ : WitnessLog}
    (h₁₂ : WitnessLogLe l₁ l₂) (h₂₃ : WitnessLogLe l₂ l₃) : WitnessLogLe l₁ l₃ :=
  fun w h hs => h₂₃ w h (h₁₂ w h hs)

theorem witnessSeal_monotone (log : WitnessLog) (w h : Nat) :
    WitnessLogLe log (witnessSeal log w h) := by
  intro w' h' hs
  simp only [witnessSeal]
  by_cases heq : w' = w
  · subst heq; simp [hs]
  · simp [heq, hs]

theorem witnessSeal_fresh (log : WitnessLog) (w h : Nat) (hnone : log.sealed w = none) :
    (witnessSeal log w h).sealed w = some h := by
  simp [witnessSeal, hnone]

theorem witnessSeal_persistent (log : WitnessLog) (w h₁ h₂ : Nat)
    (hs : log.sealed w = some h₁) :
    (witnessSeal log w h₂).sealed w = some h₁ :=
  witnessSeal_monotone log w h₂ w h₁ hs

theorem witnessRead_blocks_unsealed (log : WitnessLog) (w : Nat) (hnone : log.sealed w = none) :
    witnessRead log w = .notYetFinal := by
  simp [witnessRead, hnone]

theorem witnessRead_no_retraction {l₁ l₂ : WitnessLog} (hle : WitnessLogLe l₁ l₂)
    (w h : Nat) (hr : witnessRead l₁ w = .ready h) :
    witnessRead l₂ w = .ready h := by
  unfold witnessRead at hr ⊢
  cases hs : l₁.sealed w with
  | none => simp [hs] at hr
  | some h' =>
    simp [hs] at hr
    subst hr
    rw [hle w h' hs]

theorem witness_replay_verifiable_persistent {l₁ l₂ : WitnessLog} (hle : WitnessLogLe l₁ l₂)
    (w h : Nat) (hv : witnessVerifyReplay l₁ w h = true) :
    witnessVerifyReplay l₂ w h = true := by
  simp only [witnessVerifyReplay, beq_iff_eq] at hv ⊢
  exact hle w h hv

theorem witness_replay_unique (log : WitnessLog) (w h₁ h₂ : Nat)
    (hv₁ : witnessVerifyReplay log w h₁ = true) (hv₂ : witnessVerifyReplay log w h₂ = true) :
    h₁ = h₂ := by
  simp only [witnessVerifyReplay, beq_iff_eq] at hv₁ hv₂
  rw [hv₁] at hv₂
  exact Option.some.inj hv₂

/-! ### 3.4 `#escrow(share)` Signer: Local Zero-RTT Headroom Commits & Quorum Reallocation -/

/-- Prefix sum of a `Fin m → Nat` table over indices `0 .. k - 1`. -/
def sumFinPrefix {m : Nat} (f : Fin m → Nat) : (k : Nat) → k ≤ m → Nat
  | 0, _ => 0
  | k + 1, hk => f ⟨k, hk⟩ + sumFinPrefix f k (Nat.le_of_succ_le hk)

/-- Total sum of a `Fin m → Nat` table. -/
def sumFin {m : Nat} (f : Fin m → Nat) : Nat := sumFinPrefix f m (Nat.le_refl m)

theorem sumFinPrefix_mono {m : Nat} {f g : Fin m → Nat} (hle : ∀ i : Fin m, f i ≤ g i) :
    ∀ (k : Nat) (hk : k ≤ m), sumFinPrefix f k hk ≤ sumFinPrefix g k hk := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_refl 0
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    have hcur := hle ⟨k, hk⟩
    unfold sumFinPrefix
    omega

theorem sumFin_mono {m : Nat} {f g : Fin m → Nat} (hle : ∀ i : Fin m, f i ≤ g i) :
    sumFin f ≤ sumFin g :=
  sumFinPrefix_mono hle m (Nat.le_refl m)

/-- Update a `Fin m → Nat` function at a single index `target`. -/
def updateFin {m : Nat} (f : Fin m → Nat) (target : Fin m) (v : Nat) : Fin m → Nat :=
  fun i => if i = target then v else f i

theorem sumFinPrefix_update_lt {m : Nat} (f : Fin m → Nat) (target : Fin m) (v : Nat) :
    ∀ (k : Nat) (hk : k ≤ m), k ≤ target.val →
      sumFinPrefix (updateFin f target v) k hk = sumFinPrefix f k hk := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk hlt
    unfold sumFinPrefix
    have hne : (⟨k, hk⟩ : Fin m) ≠ target := by
      intro heq
      have hv := congrArg Fin.val heq
      simp at hv
      omega
    have hprev := ih (Nat.le_of_succ_le hk) (by omega)
    simp [updateFin, hne, hprev]

theorem sumFinPrefix_update_ge {m : Nat} (f : Fin m → Nat) (target : Fin m) (v : Nat) :
    ∀ (k : Nat) (hk : k ≤ m), target.val < k →
      sumFinPrefix (updateFin f target v) k hk + f target = sumFinPrefix f k hk + v := by
  intro k
  induction k with
  | zero => intro _ hlt; omega
  | succ k ih =>
    intro hk hlt
    unfold sumFinPrefix
    by_cases hEq : k = target.val
    · have hfin : (⟨k, hk⟩ : Fin m) = target := Fin.ext hEq
      have hprev := sumFinPrefix_update_lt f target v k (Nat.le_of_succ_le hk) (by omega)
      simp only [updateFin, hfin, ite_true, hprev]
      omega
    · have hne : (⟨k, hk⟩ : Fin m) ≠ target := by
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
        exact hEq hv
      have hprev := ih (Nat.le_of_succ_le hk) (by omega)
      simp only [updateFin, hne, ite_false]
      omega

theorem sumFin_update {m : Nat} (f : Fin m → Nat) (target : Fin m) (v : Nat) :
    sumFin (updateFin f target v) + f target = sumFin f + v :=
  sumFinPrefix_update_ge f target v m (Nat.le_refl m) target.isLt

/-- Partitioned escrow state across `m` replicas with global quota `budget`. -/
structure EscrowState (m : Nat) where
  budget : Nat
  alloc : Fin m → Nat
  used : Fin m → Nat

/-- Global escrow safety invariant: allocations sum to `≤ budget`, and every replica's
    monotone usage stays within its local escrow share (`used i ≤ alloc i`). -/
def EscrowInvariant {m : Nat} (e : EscrowState m) : Prop :=
  sumFin e.alloc ≤ e.budget ∧ ∀ i : Fin m, e.used i ≤ e.alloc i

/-- Global Budget Safety Theorem: `EscrowInvariant` implies total consumption across all
    replicas never exceeds `e.budget`. -/
theorem escrow_global_budget_safe {m : Nat} (e : EscrowState m) (hinv : EscrowInvariant e) :
    sumFin e.used ≤ e.budget :=
  Nat.le_trans (sumFin_mono hinv.2) hinv.1

/-- Outcome of a local zero-RTT escrow commit attempt. -/
inductive EscrowCommitResult (m : Nat) where
  | committed (next : EscrowState m)
  | escalateQuorum

/-- Zero-RTT local escrow commit: succeeds locally iff `used i + delta ≤ alloc i`,
    otherwise fails closed with `.escalateQuorum` (escalating to `#quorum(k, n)`). -/
def escrowLocalCommit {m : Nat} (e : EscrowState m) (i : Fin m) (delta : Nat) :
    EscrowCommitResult m :=
  if e.used i + delta ≤ e.alloc i then
    .committed { e with used := updateFin e.used i (e.used i + delta) }
  else
    .escalateQuorum

/-- Zero-RTT Local Commit Soundness: every local escrow commit preserves `EscrowInvariant`,
    monotonically advances `used`, and maintains global budget safety with zero coordination. -/
theorem escrowLocalCommit_preserves_invariant {m : Nat} (e e' : EscrowState m)
    (i : Fin m) (delta : Nat)
    (hinv : EscrowInvariant e)
    (hres : escrowLocalCommit e i delta = .committed e') :
    EscrowInvariant e' ∧ (∀ j : Fin m, e.used j ≤ e'.used j) ∧ sumFin e'.used ≤ e.budget := by
  unfold escrowLocalCommit at hres
  by_cases hhead : e.used i + delta ≤ e.alloc i
  · simp only [hhead, ite_true] at hres
    cases hres
    have hinv' : EscrowInvariant { e with used := updateFin e.used i (e.used i + delta) } := by
      refine ⟨hinv.1, ?_⟩
      intro j
      simp only [updateFin]
      by_cases hj : j = i
      · subst hj; simp [hhead]
      · simp [hj, hinv.2 j]
    refine ⟨hinv', ?_, escrow_global_budget_safe _ hinv'⟩
    intro j
    simp only [updateFin]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · simp [hhead] at hres

/-- Quorum-coordinated escrow headroom transfer: moves `amt` units from `donor` to `recv`
    provided `donor ≠ recv` and `donor` retains enough headroom (`used donor + amt ≤ alloc donor`). -/
def escrowTransfer {m : Nat} (e : EscrowState m) (donor recv : Fin m) (amt : Nat) :
    Option (EscrowState m) :=
  if donor ≠ recv ∧ e.used donor + amt ≤ e.alloc donor then
    let alloc₁ := updateFin e.alloc donor (e.alloc donor - amt)
    let alloc₂ := updateFin alloc₁ recv (alloc₁ recv + amt)
    some { e with alloc := alloc₂ }
  else
    none

/-- Quorum Reallocation Soundness: transferring escrow headroom preserves total `sumFin alloc`,
    preserves `EscrowInvariant`, and never alters `used`. -/
theorem escrowTransfer_preserves_invariant {m : Nat} (e e' : EscrowState m)
    (donor recv : Fin m) (amt : Nat)
    (hinv : EscrowInvariant e)
    (hres : escrowTransfer e donor recv amt = some e') :
    sumFin e'.alloc = sumFin e.alloc ∧ EscrowInvariant e' ∧ e'.used = e.used := by
  unfold escrowTransfer at hres
  split at hres
  · rename_i hcond
    cases hres
    obtain ⟨hne, hdonor⟩ := hcond
    have hne' : recv ≠ donor := fun h => hne h.symm
    let alloc₁ := updateFin e.alloc donor (e.alloc donor - amt)
    let alloc₂ := updateFin alloc₁ recv (alloc₁ recv + amt)
    have hsum₁ : sumFin alloc₁ + e.alloc donor = sumFin e.alloc + (e.alloc donor - amt) :=
      sumFin_update e.alloc donor (e.alloc donor - amt)
    have hsum₂ : sumFin alloc₂ + alloc₁ recv = sumFin alloc₁ + (alloc₁ recv + amt) :=
      sumFin_update alloc₁ recv (alloc₁ recv + amt)
    have hle_donor : amt ≤ e.alloc donor := by omega
    have hsumEq : sumFin alloc₂ = sumFin e.alloc := by omega
    have hinv' : EscrowInvariant { e with alloc := alloc₂ } := by
      refine ⟨by rw [hsumEq]; exact hinv.1, ?_⟩
      intro j
      show e.used j ≤ alloc₂ j
      simp only [alloc₂, alloc₁, updateFin]
      by_cases hjr : j = recv
      · subst hjr
        simp only [ite_true, hne', ite_false]
        have h := hinv.2 j
        omega
      · simp only [hjr, ite_false]
        by_cases hjd : j = donor
        · subst hjd
          simp only [ite_true]
          omega
        · simp only [hjd, ite_false]
          exact hinv.2 j
    exact ⟨hsumEq, hinv', rfl⟩
  · cases hres

/-! ============================================================================
    Part 4: LVar Operational Semantics, `#notYetFinal` Threshold & Freeze Reads,
            Preservation, Progress, Diamond Confluence, & Quasi-Determinism
    ============================================================================ -/

/-- Monotone lattice variable (`LVar`) state (mirrors `calm_lattices.zed :: LVar`). -/
structure LVarState (L : Type) where
  val : L
  frozen : Bool
  deriving DecidableEq, Repr

/-- Initialize a fresh unfrozen `LVar` at lattice bottom `bot`. -/
def lvarNew {L : Type} [BoundedJoinSemilattice L] : LVarState L :=
  ⟨BoundedJoinSemilattice.bot, false⟩

/-- Monotone `put` (`join`) into an `LVar`; once frozen, updates are ignored fail-closed
    (mirrors `calm_lattices.zed :: lvar_put`). -/
def lvarPut {L : Type} [BoundedJoinSemilattice L] (lv : LVarState L) (delta : L) : LVarState L :=
  if lv.frozen then lv else ⟨BoundedJoinSemilattice.join lv.val delta, false⟩

/-- Freeze an `LVar` at a commitment-lane barrier (mirrors `calm_lattices.zed :: lvar_freeze`). -/
def lvarFreeze {L : Type} (lv : LVarState L) : LVarState L :=
  ⟨lv.val, true⟩

/-- Exact frozen read: returns `.ready lv.val` only after `lvarFreeze`, else `#notYetFinal`
    (mirrors `calm_lattices.zed :: lvar_read_frozen`). -/
def lvarReadFrozen {L : Type} (lv : LVarState L) : ReadResult L :=
  if lv.frozen then .ready lv.val else .notYetFinal

/-- Upward-closed boolean threshold predicate over a join-semilattice `L`. -/
structure ThresholdPred (L : Type) [BoundedJoinSemilattice L] where
  check : L → Bool
  upward_closed : ∀ {a b : L}, BoundedJoinSemilattice.le a b → check a = true → check b = true

/-- Monotone boolean threshold read: returns `.ready true` once `P.check lv.val` holds,
    else `#notYetFinal` (never returning a retractable `false`). -/
def lvarThresholdRead {L : Type} [BoundedJoinSemilattice L]
    (P : ThresholdPred L) (lv : LVarState L) : ReadResult Bool :=
  if P.check lv.val then .ready true else .notYetFinal

/-- Witnessed single-threshold read: given a decidable partial-order checker `decLe`
    sound and complete for `BoundedJoinSemilattice.le`, returns `.ready t` iff `t ≤ lv.val`,
    else `#notYetFinal`. -/
def lvarThresholdReadExact {L : Type} (decLe : L → L → Bool) (t : L) (lv : LVarState L) :
    ReadResult L :=
  if decLe t lv.val then .ready t else .notYetFinal

/-- Multi-threshold query (Kuper-Newton LVar threshold set): scans `ts` and returns the
    first threshold `t ∈ ts` with `t ≤ lv.val`, or `#notYetFinal` if none is reached yet. -/
def lvarThresholdReadFamily {L : Type} (decLe : L → L → Bool) :
    List L → LVarState L → ReadResult L
  | [], _ => .notYetFinal
  | t :: ts, lv =>
      if decLe t lv.val then .ready t else lvarThresholdReadFamily decLe ts lv

/-- Soundness/completeness contract for a decidable semilattice order checker `decLe`. -/
def DecLeSound {L : Type} [BoundedJoinSemilattice L] (decLe : L → L → Bool) : Prop :=
  ∀ a b : L, decLe a b = true ↔ BoundedJoinSemilattice.le a b

/-- Pairwise incompatibility of a threshold family `ts` under an upper bound `u`:
    no two distinct thresholds in `ts` can both lie below `u`. -/
def PairwiseIncompatible {L : Type} [BoundedJoinSemilattice L] (ts : List L) (u : L) : Prop :=
  ∀ t₁ ∈ ts, ∀ t₂ ∈ ts, t₁ ≠ t₂ →
    ¬ (BoundedJoinSemilattice.le t₁ u ∧ BoundedJoinSemilattice.le t₂ u)

/-- Small-step operational semantics of a single `LVar`. -/
inductive LVarStep {L : Type} [BoundedJoinSemilattice L] :
    LVarState L → LVarState L → Prop where
  | put (lv : LVarState L) (delta : L) : LVarStep lv (lvarPut lv delta)
  | freeze (lv : LVarState L) : LVarStep lv (lvarFreeze lv)

/-- Reflexive-transitive closure of `LVarStep`. -/
inductive LVarSteps {L : Type} [BoundedJoinSemilattice L] :
    LVarState L → LVarState L → Prop where
  | refl (lv : LVarState L) : LVarSteps lv lv
  | tail {s₁ s₂ s₃ : LVarState L} : LVarSteps s₁ s₂ → LVarStep s₂ s₃ → LVarSteps s₁ s₃

/-- Executable trace operations on an `LVar`. -/
inductive LVarOp (L : Type) where
  | put (delta : L)
  | freeze
  deriving DecidableEq, Repr

/-- Execute a single `LVarOp`. -/
def execLVarOp {L : Type} [BoundedJoinSemilattice L] (lv : LVarState L) : LVarOp L → LVarState L
  | .put delta => lvarPut lv delta
  | .freeze => lvarFreeze lv

/-- Execute a list of `LVarOp`s sequentially. -/
def execLVarOps {L : Type} [BoundedJoinSemilattice L] (lv : LVarState L) :
    List (LVarOp L) → LVarState L
  | [] => lv
  | op :: ops => execLVarOps (execLVarOp lv op) ops

namespace LVarSoundness

variable {L : Type} [BoundedJoinSemilattice L]

theorem LVarSteps.single {s₁ s₂ : LVarState L} (h : LVarStep s₁ s₂) : LVarSteps s₁ s₂ :=
  .tail (.refl s₁) h

theorem LVarSteps.trans {s₁ s₂ s₃ : LVarState L}
    (h₁₂ : LVarSteps s₁ s₂) (h₂₃ : LVarSteps s₂ s₃) : LVarSteps s₁ s₃ := by
  induction h₂₃ with
  | refl => exact h₁₂
  | tail _ hstep ih => exact .tail ih hstep

theorem execLVarOp_step (lv : LVarState L) (op : LVarOp L) :
    LVarStep lv (execLVarOp lv op) := by
  cases op with
  | put d => exact .put lv d
  | freeze => exact .freeze lv

theorem execLVarOps_steps (lv : LVarState L) (ops : List (LVarOp L)) :
    LVarSteps lv (execLVarOps lv ops) := by
  induction ops generalizing lv with
  | nil => exact .refl lv
  | cons op ops ih =>
    exact LVarSteps.trans (LVarSteps.single (execLVarOp_step lv op)) (ih (execLVarOp lv op))

theorem execLVarOps_append (lv : LVarState L) (ops₁ ops₂ : List (LVarOp L)) :
    execLVarOps lv (ops₁ ++ ops₂) = execLVarOps (execLVarOps lv ops₁) ops₂ := by
  induction ops₁ generalizing lv with
  | nil => rfl
  | cons op ops₁ ih => exact ih (execLVarOp lv op)

/-- Preservation of Lattice Monotonicity (Single Step):
    Every `LVarStep` advances `val` monotonically (`s.val ≤ s'.val`) and never unfreezes. -/
theorem lvarStep_monotone {s s' : LVarState L} (h : LVarStep s s') :
    BoundedJoinSemilattice.le s.val s'.val ∧ (s.frozen = true → s'.frozen = true) := by
  cases h with
  | put delta =>
    unfold lvarPut
    cases hf : s.frozen
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨BoundedJoinSemilattice.le_join_left s.val delta, fun h => by cases h⟩
    · simp only [ite_true]
      exact ⟨BoundedJoinSemilattice.le_refl s.val, fun _ => hf⟩
  | freeze =>
    exact ⟨BoundedJoinSemilattice.le_refl s.val, fun _ => rfl⟩

/-- Preservation of Lattice Monotonicity (Multi-Step):
    Across any finite sequence of `LVarStep`s, `val` only grows and `frozen` is sticky. -/
theorem lvarSteps_monotone {s s' : LVarState L} (h : LVarSteps s s') :
    BoundedJoinSemilattice.le s.val s'.val ∧ (s.frozen = true → s'.frozen = true) := by
  induction h with
  | refl => exact ⟨BoundedJoinSemilattice.le_refl s.val, fun hf => hf⟩
  | tail _ hstep ih =>
    have hst := lvarStep_monotone hstep
    exact ⟨BoundedJoinSemilattice.le_trans ih.1 hst.1, fun hf => hst.2 (ih.2 hf)⟩

/-- Post-Freeze Immutability (Single Step): once frozen, no `LVarStep` can modify `lv`. -/
theorem lvarStep_frozen_inv {s s' : LVarState L} (hf : s.frozen = true) (h : LVarStep s s') :
    s' = s := by
  cases h with
  | put delta =>
    simp [lvarPut, hf]
  | freeze =>
    cases s with
    | mk v f =>
      simp only at hf
      subst hf
      rfl

/-- Post-Freeze Immutability (Multi-Step): once frozen, `lv` is immutable forever. -/
theorem lvarSteps_frozen_inv {s s' : LVarState L} (hf : s.frozen = true) (h : LVarSteps s s') :
    s' = s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rw [ih] at hstep
    exact lvarStep_frozen_inv hf hstep

/-- Threshold Read No-Retraction Theorem: once `lvarThresholdRead P s` returns `.ready true`,
    it NEVER retracts back to `#notYetFinal` under any future `LVarSteps`. -/
theorem lvarThresholdRead_no_retraction (P : ThresholdPred L) {s s' : LVarState L}
    (hsteps : LVarSteps s s') (hready : lvarThresholdRead P s = .ready true) :
    lvarThresholdRead P s' = .ready true := by
  unfold lvarThresholdRead at hready ⊢
  cases hc : P.check s.val
  · simp [hc] at hready
  · have hmono := (lvarSteps_monotone hsteps).1
    have hc' := P.upward_closed hmono hc
    simp [hc']

/-- Exact Threshold Read No-Retraction Theorem: once `lvarThresholdReadExact decLe t s = .ready t`,
    it stays `.ready t` across all future `LVarSteps`. -/
theorem lvarThresholdReadExact_no_retraction {decLe : L → L → Bool}
    (hsound : DecLeSound decLe) (t : L) {s s' : LVarState L}
    (hsteps : LVarSteps s s')
    (hready : lvarThresholdReadExact decLe t s = .ready t) :
    lvarThresholdReadExact decLe t s' = .ready t := by
  unfold lvarThresholdReadExact at hready ⊢
  cases hc : decLe t s.val
  · simp [hc] at hready
  · have hle : BoundedJoinSemilattice.le t s.val := (hsound t s.val).mp hc
    have hle' : BoundedJoinSemilattice.le t s'.val :=
      BoundedJoinSemilattice.le_trans hle (lvarSteps_monotone hsteps).1
    have hc' : decLe t s'.val = true := (hsound t s'.val).mpr hle'
    simp [hc']

omit [BoundedJoinSemilattice L] in
/-- Freeze Read Fail-Closed Before Barrier: an unfrozen `LVar` ALWAYS returns `#notYetFinal`. -/
theorem lvarReadFrozen_notYetFinal_before_freeze (lv : LVarState L) (hunf : lv.frozen = false) :
    lvarReadFrozen lv = .notYetFinal := by
  simp [lvarReadFrozen, hunf]

/-- Freeze Read Permanence: once `lvarReadFrozen s = .ready v`, every future state `s'`
    continues returning `.ready v`. -/
theorem lvarReadFrozen_no_retraction {s s' : LVarState L} (v : L)
    (hsteps : LVarSteps s s') (hready : lvarReadFrozen s = .ready v) :
    lvarReadFrozen s' = .ready v := by
  unfold lvarReadFrozen at hready
  cases hf : s.frozen
  · simp [hf] at hready
  · simp only [hf, ite_true, ReadResult.ready.injEq] at hready
    have heq := lvarSteps_frozen_inv hf hsteps
    subst heq
    simp [lvarReadFrozen, hf, hready]

/-- Diamond Commutativity of `lvarPut`: two `put`s commute on EVERY `LVarState`
    (both unfrozen and frozen!). -/
theorem lvarPut_comm (lv : LVarState L) (d₁ d₂ : L) :
    lvarPut (lvarPut lv d₁) d₂ = lvarPut (lvarPut lv d₂) d₁ := by
  cases lv with
  | mk v f =>
    cases f
    · simp only [lvarPut, Bool.false_eq_true, ite_false]
      congr 1
      rw [BoundedJoinSemilattice.join_assoc, BoundedJoinSemilattice.join_comm d₁ d₂,
          ← BoundedJoinSemilattice.join_assoc]
    · simp [lvarPut]

/-- Idempotence of `lvarPut`: delivering the same `delta` twice has zero additional effect. -/
theorem lvarPut_idem (lv : LVarState L) (d : L) :
    lvarPut (lvarPut lv d) d = lvarPut lv d := by
  cases lv with
  | mk v f =>
    cases f
    · simp only [lvarPut, Bool.false_eq_true, ite_false]
      congr 1
      rw [BoundedJoinSemilattice.join_assoc, BoundedJoinSemilattice.join_idem]
    · simp [lvarPut]

/-- Executing a list of `put` operations on an unfrozen `LVar` equals `foldJoinFrom`. -/
theorem exec_puts_unfrozen (v : L) (deltas : List L) :
    execLVarOps ⟨v, false⟩ (deltas.map LVarOp.put) =
      ⟨BoundedJoinSemilattice.foldJoinFrom v deltas, false⟩ := by
  induction deltas generalizing v with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, execLVarOps, execLVarOp, lvarPut, Bool.false_eq_true, ite_false]
    exact ih (BoundedJoinSemilattice.join v d)

/-- Permutational Confluence for Unfrozen `put`s: any two schedules delivering a permutation
    of the same `put` updates converge to the EXACT same `LVarState`. -/
theorem lvar_puts_perm_confluent (v : L) {ds₁ ds₂ : List L}
    (hperm : BoundedJoinSemilattice.ListPerm ds₁ ds₂) :
    execLVarOps ⟨v, false⟩ (ds₁.map LVarOp.put) =
      execLVarOps ⟨v, false⟩ (ds₂.map LVarOp.put) := by
  rw [exec_puts_unfrozen, exec_puts_unfrozen, BoundedJoinSemilattice.foldJoinFrom_perm v hperm]

/-- Barrier-Synchronized Freeze Determinism: any two schedules applying permutations of a wave's
    `put`s followed by `lvarFreeze` produce the exact same `lvarReadFrozen` value! -/
theorem lvar_barrier_freeze_deterministic (v : L) {ds₁ ds₂ : List L}
    (hperm : BoundedJoinSemilattice.ListPerm ds₁ ds₂) :
    lvarReadFrozen (execLVarOps ⟨v, false⟩ (ds₁.map LVarOp.put ++ [.freeze])) =
      lvarReadFrozen (execLVarOps ⟨v, false⟩ (ds₂.map LVarOp.put ++ [.freeze])) := by
  rw [execLVarOps_append, execLVarOps_append, lvar_puts_perm_confluent v hperm]

/-- Soundness of `lvarThresholdReadFamily`: if it returns `.ready v`, then `v ∈ ts` and `v ≤ lv.val`. -/
theorem lvarThresholdReadFamily_sound {decLe : L → L → Bool} (hsound : DecLeSound decLe)
    (ts : List L) (lv : LVarState L) (v : L)
    (hr : lvarThresholdReadFamily decLe ts lv = .ready v) :
    v ∈ ts ∧ BoundedJoinSemilattice.le v lv.val := by
  induction ts with
  | nil => simp [lvarThresholdReadFamily] at hr
  | cons t ts ih =>
    unfold lvarThresholdReadFamily at hr
    cases hc : decLe t lv.val
    · simp only [hc, Bool.false_eq_true, ite_false] at hr
      obtain ⟨hmem, hle⟩ := ih hr
      exact ⟨List.mem_cons_of_mem t hmem, hle⟩
    · simp only [hc, ite_true, ReadResult.ready.injEq] at hr
      subst hr
      exact ⟨List.mem_cons_self .., (hsound t lv.val).mp hc⟩

/-- Quasi-Determinism of Threshold Family Reads:
    Given any two reachable states `s₁, s₂` bounded above by a common future `u`
    (e.g., `u = join s₁.val s₂.val`) and a pairwise-incompatible threshold family `ts` under `u`,
    if both reads return `.ready` (neither returns `#notYetFinal`), they MUST agree (`v₁ = v₂`). -/
theorem lvar_threshold_family_quasi_deterministic {decLe : L → L → Bool}
    (hsound : DecLeSound decLe) (ts : List L) (u : L)
    (hincompat : PairwiseIncompatible ts u)
    (s₁ s₂ : LVarState L)
    (hb₁ : BoundedJoinSemilattice.le s₁.val u)
    (hb₂ : BoundedJoinSemilattice.le s₂.val u)
    (v₁ v₂ : L)
    (hr₁ : lvarThresholdReadFamily decLe ts s₁ = .ready v₁)
    (hr₂ : lvarThresholdReadFamily decLe ts s₂ = .ready v₂) :
    v₁ = v₂ := by
  obtain ⟨hm₁, hle₁⟩ := lvarThresholdReadFamily_sound hsound ts s₁ v₁ hr₁
  obtain ⟨hm₂, hle₂⟩ := lvarThresholdReadFamily_sound hsound ts s₂ v₂ hr₂
  by_cases heq : v₁ = v₂
  · exact heq
  · exfalso
    exact hincompat v₁ hm₁ v₂ hm₂ heq
      ⟨BoundedJoinSemilattice.le_trans hle₁ hb₁, BoundedJoinSemilattice.le_trans hle₂ hb₂⟩

/-- Progress for Single-Threshold Reads: joining `t` into an unfrozen `LVar` guarantees
    that `lvarThresholdReadExact decLe t` immediately transitions to `.ready t`. -/
theorem lvar_threshold_progress {decLe : L → L → Bool} (hsound : DecLeSound decLe)
    (lv : LVarState L) (hunf : lv.frozen = false) (t : L) :
    lvarThresholdReadExact decLe t (lvarPut lv t) = .ready t := by
  unfold lvarThresholdReadExact lvarPut
  simp only [hunf, Bool.false_eq_true, ite_false]
  have hle : BoundedJoinSemilattice.le t (BoundedJoinSemilattice.join lv.val t) :=
    BoundedJoinSemilattice.le_join_right lv.val t
  rw [(hsound t _).mpr hle]
  rfl

/-- Height-Bounded Monotonic Convergence for `LVar` Traces:
    Any infinite sequence of `LVarStep`s over a `HeightBounded` join-semilattice
    reaches a plateau `tr k = tr (k + 1)` within at most `maxHeight + 1` steps
    (at most `maxHeight` strict value ascents plus at most `1` freeze transition). -/
def lvarHeight [HeightBounded L] (lv : LVarState L) : Nat :=
  HeightBounded.height lv.val + (if lv.frozen then 1 else 0)

theorem lvarHeight_le_max [HeightBounded L] (lv : LVarState L) :
    lvarHeight lv ≤ HeightBounded.maxHeight (L := L) + 1 := by
  unfold lvarHeight
  have h := HeightBounded.height_le_max lv.val
  cases lv.frozen <;> simp <;> omega

theorem lvarStep_height_strict [HeightBounded L] {s s' : LVarState L}
    (hstep : LVarStep s s') (hne : s ≠ s') :
    lvarHeight s < lvarHeight s' := by
  have ⟨hval, hfrz⟩ := lvarStep_monotone hstep
  unfold lvarHeight
  by_cases hvEq : s.val = s'.val
  · have hfNe : s.frozen ≠ s'.frozen := by
      intro hfEq
      apply hne
      cases s; cases s'
      simp_all
    cases hsf : s.frozen
    · cases hsf' : s'.frozen
      · rw [hsf, hsf'] at hfNe; exact absurd rfl hfNe
      · rw [hvEq]; simp
    · have hsf' := hfrz hsf
      rw [hsf, hsf'] at hfNe
      exact absurd rfl hfNe
  · have hlt : HeightBounded.height s.val < HeightBounded.height s'.val :=
      HeightBounded.height_strict_of_lt ⟨hval, hvEq⟩
    cases hsf : s.frozen
    · cases s'.frozen <;> simp <;> omega
    · have hsf' := hfrz hsf
      rw [hsf']
      simp
      omega

theorem lvar_trace_stabilizes_aux [HeightBounded L] (tr : Nat → LVarState L)
    (hsteps : ∀ i, LVarStep (tr i) (tr (i + 1))) :
    ∀ rem n : Nat, (HeightBounded.maxHeight (L := L) + 1) - lvarHeight (tr n) ≤ rem →
      ∃ k, n ≤ k ∧ k ≤ n + rem ∧ tr k = tr (k + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro n hrem
    have hmax := lvarHeight_le_max (tr n)
    refine ⟨n, Nat.le_refl n, Nat.le_refl n, ?_⟩
    by_cases h : tr n = tr (n + 1)
    · exact h
    · exfalso
      have hlt := lvarStep_height_strict (hsteps n) h
      have hmax' := lvarHeight_le_max (tr (n + 1))
      omega
  | succ rem ih =>
    intro n hrem
    by_cases h : tr n = tr (n + 1)
    · exact ⟨n, Nat.le_refl n, Nat.le_add_right n (rem + 1), h⟩
    · have hlt := lvarStep_height_strict (hsteps n) h
      have hrem' : (HeightBounded.maxHeight (L := L) + 1) - lvarHeight (tr (n + 1)) ≤ rem := by
        omega
      obtain ⟨k, hnk, hkb, hstab⟩ := ih (n + 1) hrem'
      exact ⟨k, Nat.le_trans (Nat.le_succ n) hnk, by omega, hstab⟩

/-- Main LVar Monotonic Convergence Theorem: every infinite `LVarStep` trace in a
    `HeightBounded` semilattice stabilizes within at most `maxHeight + 1` steps. -/
theorem lvar_trace_converges [HeightBounded L] (tr : Nat → LVarState L)
    (hsteps : ∀ i, LVarStep (tr i) (tr (i + 1))) :
    ∃ k, k ≤ HeightBounded.maxHeight (L := L) + 1 ∧ tr k = tr (k + 1) := by
  obtain ⟨k, _, hkb, hstab⟩ :=
    lvar_trace_stabilizes_aux tr hsteps (HeightBounded.maxHeight (L := L) + 1) 0 (Nat.sub_le _ _)
  exact ⟨k, by omega, hstab⟩

end LVarSoundness



/-! ============================================================================
    Part 5: End-to-End CALM Quorum-Approval Commitment-Lane System
            (Mirroring `calm_lattices.zed :: QuorumState` & `QuorumCommitResult`)
    ============================================================================ -/

/-- Quorum-approval lattice state tracking monotone approval and rejection sets
    over `n` bounded voters (mirrors `calm_lattices.zed :: QuorumState`). -/
structure QuorumState (n : Nat) where
  approvals : FinSetLattice n
  rejections : FinSetLattice n
  threshold : Nat
  frozen : Bool
  deriving DecidableEq

/-- Commitment-lane quorum check outcome (mirrors `calm_lattices.zed :: QuorumCommitResult`). -/
inductive QuorumCommitResult where
  | approved (k : Nat)
  | rejected (k : Nat)
  | notYetFinal
  deriving DecidableEq, Repr

/-- Initialize an unfrozen `QuorumState` with threshold `k` (clamped to `≥ 1`). -/
def quorumNew (n threshold : Nat) : QuorumState n :=
  { approvals := FinSetLattice.empty n
    rejections := FinSetLattice.empty n
    threshold := Nat.max 1 threshold
    frozen := false }

/-- Monotonically record an approval vote (no-op once frozen). -/
def quorumAddApproval {n : Nat} (q : QuorumState n) (voter : Fin n) : QuorumState n :=
  if q.frozen then q else { q with approvals := FinSetLattice.insert q.approvals voter }

/-- Monotonically record a rejection vote (no-op once frozen). -/
def quorumAddRejection {n : Nat} (q : QuorumState n) (voter : Fin n) : QuorumState n :=
  if q.frozen then q else { q with rejections := FinSetLattice.insert q.rejections voter }

/-- Freeze `q` at the `#quorum(k)` commitment barrier. -/
def quorumFreeze {n : Nat} (q : QuorumState n) : QuorumState n :=
  { q with frozen := true }

/-- Pen-Lane monotone quorum check (`approvals.card ≥ threshold`): returns `.ready true`
    early with zero coordination barrier once threshold is met, else `#notYetFinal`. -/
def quorumPenApproved {n : Nat} (q : QuorumState n) : ReadResult Bool :=
  if q.threshold ≤ FinSetLattice.card q.approvals then .ready true else .notYetFinal

/-- Commitment-Lane exact non-monotone quorum check (`approvals.card == k ∧ rejections.card == 0`):
    requires `#quorum(k)` barrier (`q.frozen = true`), returning `#notYetFinal` before freeze
    so no retractable decision is ever emitted. -/
def quorumCommitApproved {n : Nat} (q : QuorumState n) : QuorumCommitResult :=
  if !q.frozen then
    .notYetFinal
  else if FinSetLattice.card q.approvals == q.threshold &&
          FinSetLattice.card q.rejections == 0 then
    .approved q.threshold
  else
    .rejected q.threshold

/-- Vote operations on a `QuorumState n`. -/
inductive QuorumVoteOp (n : Nat) where
  | approve (voter : Fin n)
  | reject (voter : Fin n)
  deriving DecidableEq, Repr

/-- Execute a single vote operation on `QuorumState n`. -/
def execQuorumVoteOp {n : Nat} (q : QuorumState n) : QuorumVoteOp n → QuorumState n
  | .approve v => quorumAddApproval q v
  | .reject v => quorumAddRejection q v

/-- Execute a sequence of vote operations on `QuorumState n`. -/
def execQuorumVoteOps {n : Nat} (q : QuorumState n) : List (QuorumVoteOp n) → QuorumState n
  | [] => q
  | op :: ops => execQuorumVoteOps (execQuorumVoteOp q op) ops

/-- Small-step operational semantics of `QuorumState n`. -/
inductive QuorumStep {n : Nat} : QuorumState n → QuorumState n → Prop where
  | approve (q : QuorumState n) (v : Fin n) : QuorumStep q (quorumAddApproval q v)
  | reject (q : QuorumState n) (v : Fin n) : QuorumStep q (quorumAddRejection q v)
  | freeze (q : QuorumState n) : QuorumStep q (quorumFreeze q)

/-- Multi-step closure of `QuorumStep`. -/
inductive QuorumSteps {n : Nat} : QuorumState n → QuorumState n → Prop where
  | refl (q : QuorumState n) : QuorumSteps q q
  | tail {q₁ q₂ q₃ : QuorumState n} : QuorumSteps q₁ q₂ → QuorumStep q₂ q₃ → QuorumSteps q₁ q₃

namespace QuorumSoundness

theorem QuorumSteps.trans {n : Nat} {q₁ q₂ q₃ : QuorumState n}
    (h₁₂ : QuorumSteps q₁ q₂) (h₂₃ : QuorumSteps q₂ q₃) : QuorumSteps q₁ q₃ := by
  induction h₂₃ with
  | refl => exact h₁₂
  | tail _ hstep ih => exact .tail ih hstep

/-- Monotonicity preservation for a single `QuorumStep`. -/
theorem quorumStep_monotone {n : Nat} {q q' : QuorumState n} (h : QuorumStep q q') :
    BoundedJoinSemilattice.le q.approvals q'.approvals ∧
    BoundedJoinSemilattice.le q.rejections q'.rejections ∧
    q'.threshold = q.threshold ∧
    (q.frozen = true → q'.frozen = true) := by
  cases h with
  | approve v =>
    unfold quorumAddApproval
    cases hf : q.frozen
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨FinSetLattice.le_insert q.approvals v,
             BoundedJoinSemilattice.le_refl q.rejections,
             trivial, fun h => by cases h⟩
    · simp only [ite_true]
      exact ⟨BoundedJoinSemilattice.le_refl _, BoundedJoinSemilattice.le_refl _, trivial, fun _ => hf⟩
  | reject v =>
    unfold quorumAddRejection
    cases hf : q.frozen
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨BoundedJoinSemilattice.le_refl q.approvals,
             FinSetLattice.le_insert q.rejections v,
             trivial, fun h => by cases h⟩
    · simp only [ite_true]
      exact ⟨BoundedJoinSemilattice.le_refl _, BoundedJoinSemilattice.le_refl _, trivial, fun _ => hf⟩
  | freeze =>
    exact ⟨BoundedJoinSemilattice.le_refl _, BoundedJoinSemilattice.le_refl _, rfl, fun _ => rfl⟩

/-- Monotonicity preservation across multi-step `QuorumSteps`. -/
theorem quorumSteps_monotone {n : Nat} {q q' : QuorumState n} (h : QuorumSteps q q') :
    BoundedJoinSemilattice.le q.approvals q'.approvals ∧
    BoundedJoinSemilattice.le q.rejections q'.rejections ∧
    q'.threshold = q.threshold ∧
    (q.frozen = true → q'.frozen = true) := by
  induction h with
  | refl =>
    exact ⟨BoundedJoinSemilattice.le_refl _, BoundedJoinSemilattice.le_refl _, rfl, fun hf => hf⟩
  | tail _ hstep ih =>
    have hst := quorumStep_monotone hstep
    exact ⟨BoundedJoinSemilattice.le_trans ih.1 hst.1,
           BoundedJoinSemilattice.le_trans ih.2.1 hst.2.1,
           hst.2.2.1.trans ih.2.2.1,
           fun hf => hst.2.2.2 (ih.2.2.2 hf)⟩

/-- Post-freeze immutability (single step). -/
theorem quorumStep_frozen_inv {n : Nat} {q q' : QuorumState n}
    (hf : q.frozen = true) (h : QuorumStep q q') : q' = q := by
  cases h with
  | approve v => simp [quorumAddApproval, hf]
  | reject v => simp [quorumAddRejection, hf]
  | freeze =>
    cases q with
    | mk a r t f =>
      simp only at hf
      subst hf
      rfl

/-- Post-freeze immutability (multi-step). -/
theorem quorumSteps_frozen_inv {n : Nat} {q q' : QuorumState n}
    (hf : q.frozen = true) (h : QuorumSteps q q') : q' = q := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rw [ih] at hstep
    exact quorumStep_frozen_inv hf hstep

/-- Pen-Lane No-Retraction Theorem: once `quorumPenApproved q = .ready true`, it remains
    `.ready true` forever across all future `QuorumSteps`, even without freezing! -/
theorem quorumPenApproved_no_retraction {n : Nat} {q q' : QuorumState n}
    (hsteps : QuorumSteps q q')
    (hready : quorumPenApproved q = .ready true) :
    quorumPenApproved q' = .ready true := by
  unfold quorumPenApproved at hready ⊢
  split at hready
  · rename_i hge
    have hmono := quorumSteps_monotone hsteps
    have hcard : FinSetLattice.card q.approvals ≤ FinSetLattice.card q'.approvals :=
      FinSetLattice.card_mono (FinSetLattice.le_iff.mp hmono.1)
    have hge' : q'.threshold ≤ FinSetLattice.card q'.approvals := by
      rw [hmono.2.2.1]
      omega
    simp [hge']
  · cases hready

/-- Commitment-Lane Fail-Closed Before Barrier: an unfrozen `QuorumState` ALWAYS returns
    `#notYetFinal` from `quorumCommitApproved` (never emitting a retractable decision). -/
theorem quorumCommitApproved_notYetFinal_before_freeze {n : Nat} (q : QuorumState n)
    (hunf : q.frozen = false) :
    quorumCommitApproved q = .notYetFinal := by
  simp [quorumCommitApproved, hunf]

/-- Commitment-Lane Permanence After Barrier: once frozen, `quorumCommitApproved` is
    completely invariant across all future `QuorumSteps`. -/
theorem quorumCommitApproved_permanent_after_freeze {n : Nat} {q q' : QuorumState n}
    (hf : q.frozen = true) (hsteps : QuorumSteps q q') :
    quorumCommitApproved q' = quorumCommitApproved q := by
  rw [quorumSteps_frozen_inv hf hsteps]

/-- Pairwise commutativity of `execQuorumVoteOp` (approval/rejection votes commute in any order). -/
theorem execQuorumVoteOp_comm {n : Nat} (q : QuorumState n) (op₁ op₂ : QuorumVoteOp n) :
    execQuorumVoteOp (execQuorumVoteOp q op₁) op₂ =
      execQuorumVoteOp (execQuorumVoteOp q op₂) op₁ := by
  cases q with
  | mk app rej thr frz =>
    cases frz
    · cases op₁ <;> cases op₂ <;>
        simp only [execQuorumVoteOp, quorumAddApproval, quorumAddRejection,
                   Bool.false_eq_true, ite_false]
      · rw [FinSetLattice.insert_comm]
      · rw [FinSetLattice.insert_comm]
    · cases op₁ <;> cases op₂ <;>
        simp [execQuorumVoteOp, quorumAddApproval, quorumAddRejection]

/-- Permutational Confluence for Quorum Votes: any permutation of vote operations yields
    the EXACT same `QuorumState` and exact same post-freeze `quorumCommitApproved` verdict! -/
theorem quorum_votes_perm_confluent {n : Nat} {ops₁ ops₂ : List (QuorumVoteOp n)}
    (hperm : BoundedJoinSemilattice.ListPerm ops₁ ops₂) :
    ∀ q : QuorumState n, execQuorumVoteOps q ops₁ = execQuorumVoteOps q ops₂ := by
  induction hperm with
  | nil => intro _; rfl
  | cons op _ ih =>
    intro q
    simp only [execQuorumVoteOps]
    exact ih (execQuorumVoteOp q op)
  | swap op₁ op₂ rest =>
    intro q
    simp only [execQuorumVoteOps]
    rw [execQuorumVoteOp_comm]
  | trans _ _ ih₁ ih₂ =>
    intro q
    exact (ih₁ q).trans (ih₂ q)

theorem quorum_barrier_commit_deterministic {n : Nat} (q : QuorumState n)
    {ops₁ ops₂ : List (QuorumVoteOp n)}
    (hperm : BoundedJoinSemilattice.ListPerm ops₁ ops₂) :
    quorumCommitApproved (quorumFreeze (execQuorumVoteOps q ops₁)) =
      quorumCommitApproved (quorumFreeze (execQuorumVoteOps q ops₂)) := by
  rw [quorum_votes_perm_confluent hperm q]

/-- Mutual Exclusion of Disjoint Majority Approvals vs Rejections:
    When `2 * k > n` and honest voters never cast both an approval and a rejection,
    approvals and rejections CANNOT both reach size `≥ k`. -/
theorem quorum_disjoint_majority_mutual_exclusion {n k : Nat} (hMaj : 2 * k > n)
    (q : QuorumState n)
    (hdisj : ∀ r : Fin n, ¬ (q.approvals.mem r = true ∧ q.rejections.mem r = true))
    (happ : k ≤ FinSetLattice.card q.approvals)
    (hrej : k ≤ FinSetLattice.card q.rejections) :
    False := by
  obtain ⟨r, ha, hr⟩ := quorum_intersection_exists hMaj q.approvals q.rejections happ hrej
  exact hdisj r ⟨ha, hr⟩

/-- Height metric for `QuorumState n` bounded by `2 * n + 1`. -/
def quorumHeight {n : Nat} (q : QuorumState n) : Nat :=
  FinSetLattice.card q.approvals + FinSetLattice.card q.rejections + (if q.frozen then 1 else 0)

theorem quorumHeight_le_max {n : Nat} (q : QuorumState n) :
    quorumHeight q ≤ 2 * n + 1 := by
  unfold quorumHeight
  have ha := FinSetLattice.card_le_n q.approvals
  have hr := FinSetLattice.card_le_n q.rejections
  cases q.frozen <;> simp <;> omega

theorem quorumStep_height_strict {n : Nat} {q q' : QuorumState n}
    (hstep : QuorumStep q q') (hne : q ≠ q') :
    quorumHeight q < quorumHeight q' := by
  have ⟨ha, hr, hthr, hfrz⟩ := quorumStep_monotone hstep
  have hca := FinSetLattice.card_mono (FinSetLattice.le_iff.mp ha)
  have hcr := FinSetLattice.card_mono (FinSetLattice.le_iff.mp hr)
  unfold quorumHeight
  by_cases haEq : q.approvals = q'.approvals
  · by_cases hrEq : q.rejections = q'.rejections
    · have hfNe : q.frozen ≠ q'.frozen := by
        intro hfEq
        apply hne
        cases q; cases q'
        simp_all
      cases hqf : q.frozen
      · cases hqf' : q'.frozen
        · rw [hqf, hqf'] at hfNe; exact absurd rfl hfNe
        · rw [haEq, hrEq]; simp
      · have hqf' := hfrz hqf
        rw [hqf, hqf'] at hfNe
        exact absurd rfl hfNe
    · have hlt : FinSetLattice.card q.rejections < FinSetLattice.card q'.rejections :=
        HeightBounded.height_strict_of_lt (L := FinSetLattice n) ⟨hr, hrEq⟩
      cases hqf : q.frozen
      · cases q'.frozen <;> simp <;> omega
      · have hqf' := hfrz hqf
        rw [hqf']
        simp
        omega
  · have hlt : FinSetLattice.card q.approvals < FinSetLattice.card q'.approvals :=
      HeightBounded.height_strict_of_lt (L := FinSetLattice n) ⟨ha, haEq⟩
    cases hqf : q.frozen
    · cases q'.frozen <;> simp <;> omega
    · have hqf' := hfrz hqf
      rw [hqf']
      simp
      omega

theorem quorum_trace_stabilizes_aux {n : Nat} (tr : Nat → QuorumState n)
    (hsteps : ∀ i, QuorumStep (tr i) (tr (i + 1))) :
    ∀ rem idx : Nat, (2 * n + 1) - quorumHeight (tr idx) ≤ rem →
      ∃ k, idx ≤ k ∧ k ≤ idx + rem ∧ tr k = tr (k + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hrem
    have hmax := quorumHeight_le_max (tr idx)
    refine ⟨idx, Nat.le_refl idx, Nat.le_refl idx, ?_⟩
    by_cases h : tr idx = tr (idx + 1)
    · exact h
    · exfalso
      have hlt := quorumStep_height_strict (hsteps idx) h
      have hmax' := quorumHeight_le_max (tr (idx + 1))
      omega
  | succ rem ih =>
    intro idx hrem
    by_cases h : tr idx = tr (idx + 1)
    · exact ⟨idx, Nat.le_refl idx, Nat.le_add_right idx (rem + 1), h⟩
    · have hlt := quorumStep_height_strict (hsteps idx) h
      have hrem' : (2 * n + 1) - quorumHeight (tr (idx + 1)) ≤ rem := by omega
      obtain ⟨k, hik, hkb, hstab⟩ := ih (idx + 1) hrem'
      exact ⟨k, Nat.le_trans (Nat.le_succ idx) hik, by omega, hstab⟩

/-- Main Quorum Monotonic Convergence Theorem: every infinite `QuorumStep` trace
    stabilizes within at most `2 * n + 1` steps. -/
theorem quorum_trace_converges {n : Nat} (tr : Nat → QuorumState n)
    (hsteps : ∀ i, QuorumStep (tr i) (tr (i + 1))) :
    ∃ k, k ≤ 2 * n + 1 ∧ tr k = tr (k + 1) := by
  obtain ⟨k, _, hkb, hstab⟩ :=
    quorum_trace_stabilizes_aux tr hsteps (2 * n + 1) 0 (Nat.sub_le _ _)
  exact ⟨k, by omega, hstab⟩

end QuorumSoundness

/-! ============================================================================
    Part 6: Unified Multi-Signer Wave-Lane Operational Semantics:
            Global Invariant Preservation, Progress, & End-to-End Soundness
    ============================================================================ -/

/-- Unified runtime configuration combining all four commitment-lane signers
    (`#singleOwner`, `#quorum(k, n)`, `#witness`, `#escrow`) with a monotone `LVar`
    and a CALM `QuorumState`. -/
structure WaveLaneConfig (L : Type) (n m : Nat) where
  wave : Nat
  quorumK : Nat
  ownerLog : OwnerLog
  quorumVotes : HonestVoteTable n
  witnessLog : WitnessLog
  escrow : EscrowState m
  lvar : LVarState L
  quorumState : QuorumState n

/-- Global well-formedness invariant of a `WaveLaneConfig`:
    1. Majority-intersection quorum parameters `k ≤ n ∧ 2 * k > n`;
    2. Escrow quota conservation (`sumFin alloc ≤ budget ∧ ∀ i, used i ≤ alloc i`);
    3. Honest non-contradictory votes in `quorumState`. -/
def WellFormedWaveLane {L : Type} {n m : Nat} (cfg : WaveLaneConfig L n m) : Prop :=
  QuorumParamsValid cfg.quorumK n ∧
  EscrowInvariant cfg.escrow ∧
  (∀ r : Fin n, ¬ (cfg.quorumState.approvals.mem r = true ∧ cfg.quorumState.rejections.mem r = true))

/-- Small-step operational semantics of the unified multi-signer commitment-lane runtime. -/
inductive WaveLaneStep {L : Type} [BoundedJoinSemilattice L] {n m : Nat} :
    WaveLaneConfig L n m → WaveLaneConfig L n m → Prop where
  | putLVar (cfg : WaveLaneConfig L n m) (delta : L) :
      WaveLaneStep cfg { cfg with lvar := lvarPut cfg.lvar delta }
  | signOwner (cfg : WaveLaneConfig L n m) (p : CommitPayload) :
      WaveLaneStep cfg { cfg with ownerLog := ownerLogSign cfg.ownerLog p }
  | sealWitness (cfg : WaveLaneConfig L n m) (w h : Nat) :
      WaveLaneStep cfg { cfg with witnessLog := witnessSeal cfg.witnessLog w h }
  | freezeLVarByOwner (cfg : WaveLaneConfig L n m) (cert : OwnerCert)
      (hbacked : OwnerCertBacked cfg.ownerLog cert) (hw : cert.payload.wave = cfg.wave) :
      WaveLaneStep cfg { cfg with lvar := lvarFreeze cfg.lvar }
  | freezeLVarByQuorum (cfg : WaveLaneConfig L n m) (cert : QuorumCert n)
      (hv : validQuorumCert cfg.quorumK cert)
      (hb : CertBackedByVotes cfg.quorumVotes cert)
      (hw : cert.payload.wave = cfg.wave) :
      WaveLaneStep cfg { cfg with lvar := lvarFreeze cfg.lvar }
  | freezeLVarByWitness (cfg : WaveLaneConfig L n m) (h : Nat)
      (hseal : cfg.witnessLog.sealed cfg.wave = some h) :
      WaveLaneStep cfg { cfg with lvar := lvarFreeze cfg.lvar }
  | commitEscrow (cfg : WaveLaneConfig L n m) (i : Fin m) (delta : Nat)
      (nextEsc : EscrowState m)
      (hcommit : escrowLocalCommit cfg.escrow i delta = .committed nextEsc) :
      WaveLaneStep cfg { cfg with escrow := nextEsc }
  | transferEscrow (cfg : WaveLaneConfig L n m) (donor recv : Fin m) (amt : Nat)
      (nextEsc : EscrowState m)
      (htransfer : escrowTransfer cfg.escrow donor recv amt = some nextEsc) :
      WaveLaneStep cfg { cfg with escrow := nextEsc }
  | voteApprove (cfg : WaveLaneConfig L n m) (r : Fin n)
      (hnotRej : cfg.quorumState.rejections.mem r = false) :
      WaveLaneStep cfg { cfg with quorumState := quorumAddApproval cfg.quorumState r }
  | voteReject (cfg : WaveLaneConfig L n m) (r : Fin n)
      (hnotApp : cfg.quorumState.approvals.mem r = false) :
      WaveLaneStep cfg { cfg with quorumState := quorumAddRejection cfg.quorumState r }
  | freezeQuorum (cfg : WaveLaneConfig L n m) :
      WaveLaneStep cfg { cfg with quorumState := quorumFreeze cfg.quorumState }

/-- Multi-step closure of `WaveLaneStep`. -/
inductive WaveLaneSteps {L : Type} [BoundedJoinSemilattice L] {n m : Nat} :
    WaveLaneConfig L n m → WaveLaneConfig L n m → Prop where
  | refl (cfg : WaveLaneConfig L n m) : WaveLaneSteps cfg cfg
  | tail {c₁ c₂ c₃ : WaveLaneConfig L n m} :
      WaveLaneSteps c₁ c₂ → WaveLaneStep c₂ c₃ → WaveLaneSteps c₁ c₃

namespace WaveLaneSoundness

variable {L : Type} [BoundedJoinSemilattice L]

/-- Monotone relation between two `WaveLaneConfig` states. -/
def WaveLaneLe {n m : Nat} (c₁ c₂ : WaveLaneConfig L n m) : Prop :=
  c₁.wave = c₂.wave ∧
  c₁.quorumK = c₂.quorumK ∧
  OwnerLogLe c₁.ownerLog c₂.ownerLog ∧
  WitnessLogLe c₁.witnessLog c₂.witnessLog ∧
  (∀ i : Fin m, c₁.escrow.used i ≤ c₂.escrow.used i) ∧
  LVarSteps c₁.lvar c₂.lvar ∧
  QuorumSteps c₁.quorumState c₂.quorumState

theorem waveLaneLe_refl {n m : Nat} (c : WaveLaneConfig L n m) : WaveLaneLe c c :=
  ⟨rfl, rfl, ⟨rfl, fun _ _ h => h⟩, witnessLogLe_refl _, fun _ => Nat.le_refl _,
   .refl _, .refl _⟩

theorem waveLaneLe_trans {n m : Nat} {c₁ c₂ c₃ : WaveLaneConfig L n m}
    (h₁₂ : WaveLaneLe c₁ c₂) (h₂₃ : WaveLaneLe c₂ c₃) : WaveLaneLe c₁ c₃ :=
  ⟨h₁₂.1.trans h₂₃.1,
   h₁₂.2.1.trans h₂₃.2.1,
   ⟨h₁₂.2.2.1.1.trans h₂₃.2.2.1.1, fun w p h => h₂₃.2.2.1.2 w p (h₁₂.2.2.1.2 w p h)⟩,
   witnessLogLe_trans h₁₂.2.2.2.1 h₂₃.2.2.2.1,
   fun i => Nat.le_trans (h₁₂.2.2.2.2.1 i) (h₂₃.2.2.2.2.1 i),
   LVarSoundness.LVarSteps.trans h₁₂.2.2.2.2.2.1 h₂₃.2.2.2.2.2.1,
   QuorumSoundness.QuorumSteps.trans h₁₂.2.2.2.2.2.2 h₂₃.2.2.2.2.2.2⟩

/-- Global Invariant Preservation (Single Step):
    Every `WaveLaneStep` preserves `WellFormedWaveLane` (quorum validity, escrow budget
    conservation, and honest vote disjointness). -/
theorem waveLaneStep_preserves_wf {n m : Nat} {c c' : WaveLaneConfig L n m}
    (hwf : WellFormedWaveLane c) (hstep : WaveLaneStep c c') :
    WellFormedWaveLane c' := by
  obtain ⟨hQ, hEsc, hDisj⟩ := hwf
  cases hstep with
  | putLVar _ => exact ⟨hQ, hEsc, hDisj⟩
  | signOwner _ => exact ⟨hQ, hEsc, hDisj⟩
  | sealWitness _ _ => exact ⟨hQ, hEsc, hDisj⟩
  | freezeLVarByOwner _ _ _ => exact ⟨hQ, hEsc, hDisj⟩
  | freezeLVarByQuorum _ _ _ _ => exact ⟨hQ, hEsc, hDisj⟩
  | freezeLVarByWitness _ _ => exact ⟨hQ, hEsc, hDisj⟩
  | commitEscrow i delta nextEsc hcommit =>
    have ⟨hEsc', _, _⟩ := escrowLocalCommit_preserves_invariant c.escrow nextEsc i delta hEsc hcommit
    exact ⟨hQ, hEsc', hDisj⟩
  | transferEscrow donor recv amt nextEsc htransfer =>
    have ⟨_, hEsc', _⟩ := escrowTransfer_preserves_invariant c.escrow nextEsc donor recv amt hEsc htransfer
    exact ⟨hQ, hEsc', hDisj⟩
  | voteApprove r hnotRej =>
    refine ⟨hQ, hEsc, ?_⟩
    intro v ⟨happ, hrej⟩
    unfold quorumAddApproval at happ hrej
    cases hf : c.quorumState.frozen
    · simp only [hf, Bool.false_eq_true, ite_false] at happ hrej
      simp only [FinSetLattice.insert, Bool.or_eq_true, beq_iff_eq] at happ
      cases happ with
      | inl hold => exact hDisj v ⟨hold, hrej⟩
      | inr heq =>
        subst heq
        rw [hnotRej] at hrej
        cases hrej
    · simp only [hf, ite_true] at happ hrej
      exact hDisj v ⟨happ, hrej⟩
  | voteReject r hnotApp =>
    refine ⟨hQ, hEsc, ?_⟩
    intro v ⟨happ, hrej⟩
    unfold quorumAddRejection at happ hrej
    cases hf : c.quorumState.frozen
    · simp only [hf, Bool.false_eq_true, ite_false] at happ hrej
      simp only [FinSetLattice.insert, Bool.or_eq_true, beq_iff_eq] at hrej
      cases hrej with
      | inl hold => exact hDisj v ⟨happ, hold⟩
      | inr heq =>
        subst heq
        rw [hnotApp] at happ
        cases happ
    · simp only [hf, ite_true] at happ hrej
      exact hDisj v ⟨happ, hrej⟩
  | freezeQuorum =>
    exact ⟨hQ, hEsc, hDisj⟩

/-- Global Invariant Preservation (Multi-Step). -/
theorem waveLaneSteps_preserves_wf {n m : Nat} {c c' : WaveLaneConfig L n m}
    (hwf : WellFormedWaveLane c) (hsteps : WaveLaneSteps c c') :
    WellFormedWaveLane c' := by
  induction hsteps with
  | refl => exact hwf
  | tail _ hstep ih => exact waveLaneStep_preserves_wf ih hstep

/-- Global Monotonicity Preservation (Single Step). -/
theorem waveLaneStep_monotone {n m : Nat} {c c' : WaveLaneConfig L n m}
    (hwf : WellFormedWaveLane c) (hstep : WaveLaneStep c c') :
    WaveLaneLe c c' := by
  cases hstep with
  | putLVar delta =>
    exact ⟨rfl, rfl, ⟨rfl, fun _ _ h => h⟩, witnessLogLe_refl _, fun _ => Nat.le_refl _,
           LVarSoundness.LVarSteps.single (.put _ delta), .refl _⟩
  | signOwner p =>
    exact ⟨rfl, rfl, ownerLogSign_monotone _ p, witnessLogLe_refl _, fun _ => Nat.le_refl _,
           .refl _, .refl _⟩
  | sealWitness w h =>
    exact ⟨rfl, rfl, ⟨rfl, fun _ _ h' => h'⟩, witnessSeal_monotone _ w h, fun _ => Nat.le_refl _,
           .refl _, .refl _⟩
  | freezeLVarByOwner _ _ _ =>
    exact ⟨rfl, rfl, ⟨rfl, fun _ _ h => h⟩, witnessLogLe_refl _, fun _ => Nat.le_refl _,
           LVarSoundness.LVarSteps.single (.freeze _), .refl _⟩
  | freezeLVarByQuorum _ _ _ _ =>
    exact ⟨rfl, rfl, ⟨rfl, fun _ _ h => h⟩, witnessLogLe_refl _, fun _ => Nat.le_refl _,
           LVarSoundness.LVarSteps.single (.freeze _), .refl _⟩
  | freezeLVarByWitness _ _ =>
    exact ⟨rfl, rfl, ⟨rfl, fun _ _ h => h⟩, witnessLogLe_refl _, fun _ => Nat.le_refl _,
           LVarSoundness.LVarSteps.single (.freeze _), .refl _⟩
  | commitEscrow i delta nextEsc hcommit =>
    have ⟨_, hused, _⟩ := escrowLocalCommit_preserves_invariant c.escrow nextEsc i delta hwf.2.1 hcommit
    exact ⟨rfl, rfl, ⟨rfl, fun _ _ h => h⟩, witnessLogLe_refl _, hused, .refl _, .refl _⟩
  | transferEscrow donor recv amt nextEsc htransfer =>
    have ⟨_, _, husedEq⟩ := escrowTransfer_preserves_invariant c.escrow nextEsc donor recv amt hwf.2.1 htransfer
    exact ⟨rfl, rfl, ⟨rfl, fun _ _ h => h⟩, witnessLogLe_refl _,
           fun j => by rw [husedEq]; exact Nat.le_refl _, .refl _, .refl _⟩
  | voteApprove r _ =>
    exact ⟨rfl, rfl, ⟨rfl, fun _ _ h => h⟩, witnessLogLe_refl _, fun _ => Nat.le_refl _,
           .refl _, .tail (.refl _) (.approve _ r)⟩
  | voteReject r _ =>
    exact ⟨rfl, rfl, ⟨rfl, fun _ _ h => h⟩, witnessLogLe_refl _, fun _ => Nat.le_refl _,
           .refl _, .tail (.refl _) (.reject _ r)⟩
  | freezeQuorum =>
    exact ⟨rfl, rfl, ⟨rfl, fun _ _ h => h⟩, witnessLogLe_refl _, fun _ => Nat.le_refl _,
           .refl _, .tail (.refl _) (.freeze _)⟩

/-- Global Monotonicity Preservation (Multi-Step). -/
theorem waveLaneSteps_monotone {n m : Nat} {c c' : WaveLaneConfig L n m}
    (hwf : WellFormedWaveLane c) (hsteps : WaveLaneSteps c c') :
    WaveLaneLe c c' := by
  induction hsteps with
  | refl => exact waveLaneLe_refl c
  | tail hprev hstep ih =>
    have hwfMid := waveLaneSteps_preserves_wf hwf hprev
    exact waveLaneLe_trans ih (waveLaneStep_monotone hwfMid hstep)

/-- End-to-End Unified No-Retraction Theorem:
    Across ANY multi-step execution `WaveLaneSteps c c'` starting from a well-formed config,
    ALL six commitment-lane / LVar read views are permanent (never retract to `#notYetFinal`
    or flip to a different value):
    1. `lvarThresholdRead P`
    2. `lvarReadFrozen`
    3. `ownerRead`
    4. `witnessRead`
    5. `quorumPenApproved`
    6. frozen `quorumCommitApproved`. -/
theorem waveLane_all_reads_no_retraction {n m : Nat} {c c' : WaveLaneConfig L n m}
    (hwf : WellFormedWaveLane c) (hsteps : WaveLaneSteps c c') :
    (∀ P : ThresholdPred L, lvarThresholdRead P c.lvar = .ready true →
        lvarThresholdRead P c'.lvar = .ready true) ∧
    (∀ v : L, lvarReadFrozen c.lvar = .ready v → lvarReadFrozen c'.lvar = .ready v) ∧
    (∀ w p, ownerRead c.ownerLog w = .ready p → ownerRead c'.ownerLog w = .ready p) ∧
    (∀ w h, witnessRead c.witnessLog w = .ready h → witnessRead c'.witnessLog w = .ready h) ∧
    (quorumPenApproved c.quorumState = .ready true →
        quorumPenApproved c'.quorumState = .ready true) ∧
    (c.quorumState.frozen = true →
        quorumCommitApproved c'.quorumState = quorumCommitApproved c.quorumState) := by
  have hle := waveLaneSteps_monotone hwf hsteps
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hr
    exact LVarSoundness.lvarThresholdRead_no_retraction P hle.2.2.2.2.2.1 hr
  · intro v hr
    exact LVarSoundness.lvarReadFrozen_no_retraction v hle.2.2.2.2.2.1 hr
  · intro w p hr
    exact owner_read_no_retraction hle.2.2.1 w p hr
  · intro w h hr
    exact witnessRead_no_retraction hle.2.2.2.1 w h hr
  · intro hr
    exact QuorumSoundness.quorumPenApproved_no_retraction hle.2.2.2.2.2.2 hr
  · intro hf
    exact QuorumSoundness.quorumCommitApproved_permanent_after_freeze hf hle.2.2.2.2.2.2

/-- Progress Theorem 1 (Escrow Local-Commit-or-Escalate Dichotomy):
    For every replica `i` and requested quota `delta`, either `escrowLocalCommit` succeeds
    with a valid `WaveLaneStep` preserving `WellFormedWaveLane`, or headroom is exhausted
    and `escrowLocalCommit` deterministically returns `.escalateQuorum`. -/
theorem waveLane_progress_escrow_or_escalate {n m : Nat} (c : WaveLaneConfig L n m)
    (hwf : WellFormedWaveLane c) (i : Fin m) (delta : Nat) :
    (∃ c', WaveLaneStep c c' ∧ WellFormedWaveLane c' ∧ sumFin c'.escrow.used ≤ c.escrow.budget) ∨
    escrowLocalCommit c.escrow i delta = .escalateQuorum := by
  cases hres : escrowLocalCommit c.escrow i delta with
  | committed nextEsc =>
    left
    have hstep : WaveLaneStep c { c with escrow := nextEsc } :=
      .commitEscrow c i delta nextEsc hres
    have hwf' := waveLaneStep_preserves_wf hwf hstep
    have hbud := (escrowLocalCommit_preserves_invariant c.escrow nextEsc i delta hwf.2.1 hres).2.2
    exact ⟨{ c with escrow := nextEsc }, hstep, hwf', hbud⟩
  | escalateQuorum =>
    right
    rfl

/-- Progress Theorem 2 (Witness Seal Enables Freeze Barrier):
    If `c.witnessLog.sealed c.wave = none`, sealing `(c.wave, h)` transitions `witnessRead`
    from `#notYetFinal` to `.ready h` and enables `freezeLVarByWitness` in 2 steps. -/
theorem waveLane_progress_witness_seal_enables_freeze {n m : Nat} (c : WaveLaneConfig L n m)
    (h : Nat) (hnone : c.witnessLog.sealed c.wave = none) :
    ∃ c₁ c₂,
      WaveLaneStep c c₁ ∧
      WaveLaneStep c₁ c₂ ∧
      witnessRead c₁.witnessLog c.wave = .ready h ∧
      lvarReadFrozen c₂.lvar = .ready c.lvar.val := by
  let c₁ : WaveLaneConfig L n m := { c with witnessLog := witnessSeal c.witnessLog c.wave h }
  let c₂ : WaveLaneConfig L n m := { c₁ with lvar := lvarFreeze c₁.lvar }
  have hseal : c₁.witnessLog.sealed c.wave = some h := witnessSeal_fresh c.witnessLog c.wave h hnone
  refine ⟨c₁, c₂, .sealWitness c c.wave h, .freezeLVarByWitness c₁ h hseal, ?_, ?_⟩
  · simp [witnessRead, hseal]
  · simp [c₂, c₁, lvarFreeze, lvarReadFrozen]

end WaveLaneSoundness



/-! ============================================================================
    Part 7: Concrete Negative-Control Counterexample Theorems (`¬ ...`)
            Proving Necessity of Every Guard and Side-Condition
    ============================================================================ -/

namespace NegativeControls

/-- Negative Control 1: Omitting `2 * k > n` (e.g., `n = 4, k = 2`) breaks quorum
    intersection and allows split-brain commitments backed by an honest vote table! -/
theorem neg_ctrl_quorum_half_allows_split_brain :
    ∃ (votes : HonestVoteTable 4) (c₁ c₂ : QuorumCert 4),
      validQuorumCert 2 c₁ ∧
      validQuorumCert 2 c₂ ∧
      CertBackedByVotes votes c₁ ∧
      CertBackedByVotes votes c₂ ∧
      c₁.payload.wave = c₂.payload.wave ∧
      c₁.payload ≠ c₂.payload := by
  let p₁ : CommitPayload := ⟨0, 100, 1⟩
  let p₂ : CommitPayload := ⟨0, 200, 2⟩
  let q₁ : FinSetLattice 4 := ⟨fun i => i.val < 2⟩
  let q₂ : FinSetLattice 4 := ⟨fun i => 2 ≤ i.val⟩
  let votes : HonestVoteTable 4 := fun i w =>
    if w = 0 then (if i.val < 2 then some p₁ else some p₂) else none
  refine ⟨votes, ⟨q₁, p₁⟩, ⟨q₂, p₂⟩, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · unfold validQuorumCert; decide
  · unfold validQuorumCert; decide
  · intro r hr
    simp only [q₁, decide_eq_true_eq] at hr
    simp [votes, p₁, hr]
  · intro r hr
    simp only [q₂, decide_eq_true_eq] at hr
    have hnot : ¬ (r.val < 2) := by omega
    simp [votes, p₂, hnot]
  · decide

/-- Unguarded commitment-lane quorum read omitting the `!q.frozen` barrier check. -/
def unsafeQuorumCommitNoFreeze {n : Nat} (q : QuorumState n) : QuorumCommitResult :=
  if FinSetLattice.card q.approvals == q.threshold &&
     FinSetLattice.card q.rejections == 0 then
    .approved q.threshold
  else
    .rejected q.threshold

/-- Negative Control 2: Omitting the `!q.frozen` barrier guard on `quorumCommitApproved`
    allows a premature `.approved 2` decision to retract to `.rejected 2` after one
    monotone vote step! -/
theorem neg_ctrl_unfrozen_commit_read_retracts :
    ∃ (q₁ q₂ : QuorumState 3),
      QuorumStep q₁ q₂ ∧
      unsafeQuorumCommitNoFreeze q₁ = .approved 2 ∧
      unsafeQuorumCommitNoFreeze q₂ = .rejected 2 := by
  let q₀ := quorumNew 3 2
  let q₁ := quorumAddApproval (quorumAddApproval q₀ ⟨0, by decide⟩) ⟨1, by decide⟩
  let q₂ := quorumAddApproval q₁ ⟨2, by decide⟩
  refine ⟨q₁, q₂, .approve q₁ ⟨2, by decide⟩, ?_, ?_⟩
  · decide
  · decide

/-- Unguarded `LVar` put omitting the `if lv.frozen then lv` immutability guard. -/
def unsafeLVarPutNoFreezeGuard {L : Type} [BoundedJoinSemilattice L]
    (lv : LVarState L) (delta : L) : LVarState L :=
  ⟨BoundedJoinSemilattice.join lv.val delta, lv.frozen⟩

/-- Negative Control 3: Omitting the `lv.frozen` guard in `lvarPut` allows a late `put`
    after `lvarFreeze` to mutate the frozen value and violate `lvarReadFrozen` permanence! -/
theorem neg_ctrl_put_after_freeze_breaks_immutability :
    ∃ (lv : LVarState (MaxNatBound 10)) (delta : MaxNatBound 10),
      lv.frozen = true ∧
      lvarReadFrozen lv ≠ lvarReadFrozen (unsafeLVarPutNoFreezeGuard lv delta) := by
  let lv : LVarState (MaxNatBound 10) := lvarFreeze (lvarPut lvarNew ⟨1, by decide⟩)
  let delta : MaxNatBound 10 := ⟨5, by decide⟩
  refine ⟨lv, delta, rfl, ?_⟩
  decide

/-- Negative Control 4: Omitting upward-closure on a threshold predicate allows a threshold
    read to return `.ready true` and later retract to `#notYetFinal` after a monotone `put`! -/
theorem neg_ctrl_non_monotone_threshold_retracts :
    let badPred : MaxNatBound 10 → Bool := fun x => x.val == 1
    let badRead : LVarState (MaxNatBound 10) → ReadResult Bool :=
      fun lv => if badPred lv.val then .ready true else .notYetFinal
    ∃ (s₁ s₂ : LVarState (MaxNatBound 10)),
      LVarStep s₁ s₂ ∧
      badRead s₁ = .ready true ∧
      badRead s₂ = .notYetFinal := by
  let s₁ : LVarState (MaxNatBound 10) := lvarPut lvarNew ⟨1, by decide⟩
  let s₂ : LVarState (MaxNatBound 10) := lvarPut s₁ ⟨2, by decide⟩
  refine ⟨s₁, s₂, .put s₁ ⟨2, by decide⟩, rfl, rfl⟩

/-- Decidable subset check on `FinSetLattice n`. -/
def finSetDecLe {n : Nat} (a b : FinSetLattice n) : Bool :=
  FinSetLattice.eqPrefix (FinSetLattice.union a b) b n (Nat.le_refl n)

theorem finSetDecLe_sound (n : Nat) : DecLeSound (finSetDecLe (n := n)) := by
  intro a b
  unfold finSetDecLe BoundedJoinSemilattice.le
  rw [FinSetLattice.eqPrefix_true_iff]
  constructor
  · intro h
    exact FinSetLattice.ext (fun i => h i i.isLt)
  · intro heq i _
    exact congrArg (fun s => s.mem i) heq

/-- Negative Control 5: Omitting `PairwiseIncompatible` on a multi-threshold family `ts`
    breaks quasi-determinism: two states bounded by the same future `u` return distinct
    `.ready` thresholds! -/
theorem neg_ctrl_compatible_thresholds_break_quasi_determinism :
    let t₁ : FinSetLattice 2 := FinSetLattice.singleton ⟨0, by decide⟩
    let t₂ : FinSetLattice 2 := FinSetLattice.singleton ⟨1, by decide⟩
    let u : FinSetLattice 2 := FinSetLattice.full 2
    let ts : List (FinSetLattice 2) := [t₁, t₂]
    let s₁ : LVarState (FinSetLattice 2) := ⟨t₁, false⟩
    let s₂ : LVarState (FinSetLattice 2) := ⟨t₂, false⟩
    BoundedJoinSemilattice.le s₁.val u ∧
    BoundedJoinSemilattice.le s₂.val u ∧
    lvarThresholdReadFamily finSetDecLe ts s₁ = .ready t₁ ∧
    lvarThresholdReadFamily finSetDecLe ts s₂ = .ready t₂ ∧
    t₁ ≠ t₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply FinSetLattice.ext; intro i; simp [BoundedJoinSemilattice.join, FinSetLattice.union, FinSetLattice.full]
  · apply FinSetLattice.ext; intro i; simp [BoundedJoinSemilattice.join, FinSetLattice.union, FinSetLattice.full]
  · rfl
  · rfl
  · intro heq
    have h0 := congrArg (fun s => s.mem ⟨0, by decide⟩) heq
    cases h0

/-- Negative Control 6: Omitting the `signerId = ownerId` authority check in `#singleOwner`
    allows a non-owner replica to forge a conflicting commitment for the same wave! -/
theorem neg_ctrl_non_owner_forges_commit :
    ∃ (ownerId : Nat) (cOwner cForged : OwnerCert),
      validOwnerCert ownerId cOwner ∧
      ¬ validOwnerCert ownerId cForged ∧
      cOwner.payload.wave = cForged.payload.wave ∧
      cOwner.payload ≠ cForged.payload := by
  refine ⟨0, ⟨0, ⟨7, 111, 1⟩⟩, ⟨1, ⟨7, 222, 2⟩⟩, rfl, ?_, rfl, ?_⟩
  · unfold validOwnerCert; decide
  · decide

/-- Unguarded escrow local commit omitting the `used i + delta ≤ alloc i` headroom check. -/
def unsafeEscrowCommitNoGuard {m : Nat} (e : EscrowState m) (i : Fin m) (delta : Nat) :
    EscrowState m :=
  { e with used := updateFin e.used i (e.used i + delta) }

/-- Negative Control 7: Omitting the `used i + delta ≤ alloc i` headroom check in `#escrow`
    allows a local commit to breach the global quota budget `sumFin used ≤ budget`! -/
theorem neg_ctrl_escrow_without_headroom_check_exceeds_budget :
    ∃ (e : EscrowState 2) (i : Fin 2) (delta : Nat),
      EscrowInvariant e ∧
      e.budget < sumFin (unsafeEscrowCommitNoGuard e i delta).used := by
  let e : EscrowState 2 :=
    { budget := 10
      alloc := fun _ => 5
      used := fun _ => 4 }
  refine ⟨e, ⟨0, by decide⟩, 4, ?_, ?_⟩
  · constructor
    · decide
    · intro _; exact Nat.le_succ 4
  · decide

/-- Negative Control 8: Without waiting for a `#witness` seal on wave `w`, two replicas
    can observe divergent local frontier hashes while `witnessRead` still returns `#notYetFinal`! -/
theorem neg_ctrl_unsealed_witness_read_diverges :
    ∃ (log : WitnessLog) (w h₁ h₂ : Nat),
      witnessRead log w = .notYetFinal ∧
      witnessVerifyReplay log w h₁ = false ∧
      witnessVerifyReplay log w h₂ = false ∧
      h₁ ≠ h₂ := by
  refine ⟨witnessLogEmpty, 3, 1001, 2002, rfl, rfl, rfl, by decide⟩

/-- Non-commutative binary combine operator (`last-write-wins`). -/
def lastWriteWins (_a b : Nat) : Nat := b

def foldLww (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => foldLww (lastWriteWins acc x) xs

/-- Negative Control 9: Without commutativity of `join`, permuting two updates changes the
    final state (breaking order-independent convergence and quasi-determinism)! -/
theorem neg_ctrl_non_commutative_join_breaks_order_independence :
    BoundedJoinSemilattice.ListPerm [1, 2] [2, 1] ∧
    foldLww 0 [1, 2] ≠ foldLww 0 [2, 1] := by
  refine ⟨.swap 2 1 [], ?_⟩
  decide

end NegativeControls

/-! ============================================================================
    Part 8: Kernel-Checked Executable Witnesses (`rfl`) & Zero-Trust Kernel Audits
    ============================================================================ -/

namespace ExecutableWitnesses

/-- Witness 1: `FinSetLattice 4` inclusion-exclusion on concrete overlapping sets. -/
def wSetA : FinSetLattice 4 :=
  FinSetLattice.insert (FinSetLattice.insert (FinSetLattice.empty 4) ⟨0, by decide⟩) ⟨1, by decide⟩

def wSetB : FinSetLattice 4 :=
  FinSetLattice.insert (FinSetLattice.insert (FinSetLattice.empty 4) ⟨1, by decide⟩) ⟨2, by decide⟩

example : FinSetLattice.card wSetA = 2 := rfl
example : FinSetLattice.card wSetB = 2 := rfl
example : FinSetLattice.card (FinSetLattice.union wSetA wSetB) = 3 := rfl
example : FinSetLattice.card (FinSetLattice.inter wSetA wSetB) = 1 := rfl
example : FinSetLattice.card (FinSetLattice.union wSetA wSetB) +
          FinSetLattice.card (FinSetLattice.inter wSetA wSetB) =
          FinSetLattice.card wSetA + FinSetLattice.card wSetB := rfl

/-- Witness 2: `LVar` lifecycle — `#notYetFinal` before threshold/freeze, `.ready` after,
    and post-freeze `put` ignored fail-closed. -/
def wPredGe5 : ThresholdPred (MaxNatBound 10) where
  check x := 5 ≤ x.val
  upward_closed {a b} hle ha := by
    simp only [decide_eq_true_eq] at ha ⊢
    have hval := (MaxNatBound.le_iff).mp hle
    omega

def wLv0 : LVarState (MaxNatBound 10) := lvarNew
def wLv1 : LVarState (MaxNatBound 10) := lvarPut wLv0 ⟨3, by decide⟩
def wLv2 : LVarState (MaxNatBound 10) := lvarPut wLv1 ⟨7, by decide⟩
def wLvFrozen : LVarState (MaxNatBound 10) := lvarFreeze wLv2
def wLvLatePut : LVarState (MaxNatBound 10) := lvarPut wLvFrozen ⟨10, by decide⟩

example : lvarThresholdRead wPredGe5 wLv0 = .notYetFinal := rfl
example : lvarThresholdRead wPredGe5 wLv1 = .notYetFinal := rfl
example : lvarThresholdRead wPredGe5 wLv2 = .ready true := rfl
example : lvarReadFrozen wLv2 = .notYetFinal := rfl
example : lvarReadFrozen wLvFrozen = .ready ⟨7, by decide⟩ := rfl
example : lvarReadFrozen wLvLatePut = .ready ⟨7, by decide⟩ := rfl

/-- Witness 3: Pen-Lane vs Commitment-Lane `QuorumState 3` (`k = 2`) lifecycle
    (mirroring `calm_lattices_tests.zed :: test_quorum_pen_vs_commitment_lane_example`). -/
def wQ0 : QuorumState 3 := quorumNew 3 2
def wQ1 : QuorumState 3 := quorumAddApproval wQ0 ⟨0, by decide⟩
def wQ2 : QuorumState 3 := quorumAddApproval wQ1 ⟨1, by decide⟩
def wQ2Frozen : QuorumState 3 := quorumFreeze wQ2
def wQ2LateReject : QuorumState 3 := quorumAddRejection wQ2Frozen ⟨2, by decide⟩

example : quorumPenApproved wQ1 = .notYetFinal := rfl
example : quorumPenApproved wQ2 = .ready true := rfl
example : quorumCommitApproved wQ1 = .notYetFinal := rfl
example : quorumCommitApproved wQ2 = .notYetFinal := rfl
example : quorumCommitApproved wQ2Frozen = .approved 2 := rfl
example : quorumCommitApproved wQ2LateReject = .approved 2 := rfl

/-- Witness 4: `#escrow` zero-RTT local commit, exhaustion escalation, and quorum transfer. -/
def wEsc0 : EscrowState 2 := { budget := 10, alloc := fun _ => 5, used := fun _ => 0 }

example : match escrowLocalCommit wEsc0 ⟨0, by decide⟩ 4 with
          | .committed e1 => sumFin e1.used == 4
          | .escalateQuorum => false := rfl

example : match escrowLocalCommit wEsc0 ⟨0, by decide⟩ 6 with
          | .committed _ => false
          | .escalateQuorum => true := rfl

example : match escrowTransfer wEsc0 ⟨1, by decide⟩ ⟨0, by decide⟩ 3 with
          | some e1 =>
            match escrowLocalCommit e1 ⟨0, by decide⟩ 6 with
            | .committed e2 => sumFin e2.alloc == 10 && sumFin e2.used == 6
            | .escalateQuorum => false
          | none => false := rfl

/-- Witness 5: `#witness` seal persistence and offline replay verification. -/
def wLog1 : WitnessLog := witnessSeal witnessLogEmpty 1 999
def wLog2 : WitnessLog := witnessSeal wLog1 1 555

example : witnessRead witnessLogEmpty 1 = .notYetFinal := rfl
example : witnessRead wLog1 1 = .ready 999 := rfl
example : witnessRead wLog2 1 = .ready 999 := rfl
example : witnessVerifyReplay wLog2 1 999 = true := rfl
example : witnessVerifyReplay wLog2 1 555 = false := rfl

end ExecutableWitnesses

/-! ### Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.BoundedJoinSemilattice.foldJoin_perm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BoundedJoinSemilattice.foldJoin_perm

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.HeightBounded.ascending_chain_stabilizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms HeightBounded.ascending_chain_stabilizes

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.HeightBounded.kleene_fixpoint_reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms HeightBounded.kleene_fixpoint_reached

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.quorum_intersection_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms quorum_intersection_exists

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.quorum_no_split_brain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms quorum_no_split_brain

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.quorum_tolerates_n_minus_k_faults' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms quorum_tolerates_n_minus_k_faults

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.owner_cert_unique_per_wave' does not depend on any axioms -/
#guard_msgs in
#print axioms owner_cert_unique_per_wave

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.witness_replay_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms witness_replay_unique

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.escrowLocalCommit_preserves_invariant' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms escrowLocalCommit_preserves_invariant

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.escrowTransfer_preserves_invariant' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms escrowTransfer_preserves_invariant

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.LVarSoundness.lvar_puts_perm_confluent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LVarSoundness.lvar_puts_perm_confluent

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.LVarSoundness.lvar_threshold_family_quasi_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LVarSoundness.lvar_threshold_family_quasi_deterministic

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.LVarSoundness.lvar_barrier_freeze_deterministic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LVarSoundness.lvar_barrier_freeze_deterministic

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.LVarSoundness.lvar_trace_converges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LVarSoundness.lvar_trace_converges

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.QuorumSoundness.quorum_barrier_commit_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms QuorumSoundness.quorum_barrier_commit_deterministic

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.QuorumSoundness.quorum_trace_converges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms QuorumSoundness.quorum_trace_converges

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.WaveLaneSoundness.waveLaneSteps_preserves_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms WaveLaneSoundness.waveLaneSteps_preserves_wf

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.WaveLaneSoundness.waveLane_all_reads_no_retraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms WaveLaneSoundness.waveLane_all_reads_no_retraction

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.NegativeControls.neg_ctrl_quorum_half_allows_split_brain' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms NegativeControls.neg_ctrl_quorum_half_allows_split_brain

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.NegativeControls.neg_ctrl_unfrozen_commit_read_retracts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NegativeControls.neg_ctrl_unfrozen_commit_read_retracts

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.NegativeControls.neg_ctrl_put_after_freeze_breaks_immutability' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms NegativeControls.neg_ctrl_put_after_freeze_breaks_immutability

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.NegativeControls.neg_ctrl_compatible_thresholds_break_quasi_determinism' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NegativeControls.neg_ctrl_compatible_thresholds_break_quasi_determinism

/-- info: 'ZedVerify.CommitmentSignerQuorumLatticeSound.NegativeControls.neg_ctrl_escrow_without_headroom_check_exceeds_budget' does not depend on any axioms -/
#guard_msgs in
#print axioms NegativeControls.neg_ctrl_escrow_without_headroom_check_exceeds_budget

end ZedVerify.CommitmentSignerQuorumLatticeSound
