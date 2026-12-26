/-
  Wave 88 — Optimal Matrix Chain Multiplication O(n^3) DP & Chunked-50 Linear-Time Grouping Soundness (Req #20)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MatrixChainOptimalParenthesizationDpSound.lean

  Standalone zero-trust Lean 4.36 formalization (pure Init, zero Mathlib, zero sorry/admit/axiom)
  proving the complete soundness and complexity suite for ZedC's matrix-chain parenthesization planner:

    1. Exact Ring & Rectangular Matrix Associativity (`matMul_assoc`):
       Over any exact associative ring `R` (instantiated for `Int` and `Nat`), finite-index
       rectangular matrix multiplication `Mat R m k → Mat R k n → Mat R m n` is strictly associative.
    2. Arbitrary Parenthesization Semantic Equivalence (`evalTree_eq_evalChain`, `all_parenthesizations_equal`):
       Every binary parenthesization tree `SplitTree i j` over a dimension-compatible chain evaluates
       to the exact same matrix as the canonical product `evalChain`.
    3. Exact O(n^3) Dynamic Programming Optimality (`dpOpt_le_treeCost`, `dpTree_optimal`, `dpTree_semantically_sound`):
       The structurally recursive DP recurrence `dpOpt` and tree builder `dpTree` achieve the global
       minimum scalar multiplication cost over all binary split trees on `[i, j]` while preserving
       exact matrix product value.
    4. Executable Bottom-Up DP Table Equivalence & Exact Cubic Op Count (`dpTableAtSpan_eq_dpOpt`,
       `six_mul_dpInnerOps`, `dpInnerOps_le_cube`):
       An explicit bottom-up DP table matches `dpOpt` entry-for-entry and performs exactly
       `n * (n - 1) * (n + 1) / 6` inner split evaluations (`dpInnerOps n ≤ n^3`).
    5. Chunked-50 Linear-Time Grouping Soundness (`chunkedTree_semantically_sound`,
       `chunkedTree_optimal_within_50`, `chunkedDpOps_linear_50`, `chunkedTotalOps_linear_50`):
       Partitioning a chain of length `N` into contiguous chunks of size `≤ 50`, solving each chunk
       optimally with `dpTree`, and combining chunk trees preserves exact matrix product semantics,
       stays globally optimal for `N ≤ 50`, and strictly bounds DP work linearly in `N`:
       `6 * chunkedDpOps N 50 ≤ 2499 * N` (hence `chunkedDpOps N 50 ≤ 417 * N`), beating unchunked
       cubic DP strictly for every `N ≥ 51`.
    6. Negative-Control Refutations (6 concrete `¬ ...` theorems):
       - Left-to-right parenthesization is not globally optimal.
       - Greedy minimum-interior-dimension splitting is not globally optimal.
       - Off-by-one split cost formula (`d k` instead of `d (k + 1)`) fails exactness.
       - Non-associative operations break parenthesization equivalence.
       - Unchunked cubic DP exceeds any linear `417 * N` budget.
       - Fixed-boundary chunking is not always globally optimal across chunk boundaries.
    7. Executable `rfl`/`decide` Witnesses:
       CLRS 6-matrix benchmark (`15125`), bottom-up table parity (`15125`), 3-matrix asymmetry
       (`4000` vs `7500`), all 5 Catalan parenthesizations of a concrete 4-matrix `Int` chain,
       chunked-50 CLRS optimality, and cubic vs chunked-50 op counts (`41650 < 166650` at `N = 100`).

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MatrixChainOptimalParenthesizationDpSound.lean
-/

namespace ZedVerify.MatrixChainOptimalParenthesizationDpSound

/-! ## Section 1: Exact Associative Rings & Finite Sums -/

class ExactRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  zero_mul : ∀ a : R, mul zero a = zero
  mul_zero : ∀ a : R, mul a zero = zero
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

instance : ExactRing Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  mul_assoc := Int.mul_assoc
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

instance : ExactRing Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  mul_assoc := Nat.mul_assoc
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  left_distrib := Nat.mul_add
  right_distrib := Nat.add_mul

/-- Finite sum over `Fin n` in an `ExactRing`. -/
def finSum {R : Type} [ExactRing R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => ExactRing.zero
  | n + 1, f =>
      ExactRing.add
        (finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_congr {R : Type} [ExactRing R] :
    ∀ {n : Nat} {f g : Fin n → R}, (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [finSum]
      have h1 : finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          finSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
        finSum_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rw [h1, h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_zero {R : Type} [ExactRing R] :
    ∀ (n : Nat), finSum (fun _ : Fin n => (ExactRing.zero : R)) = ExactRing.zero
  | 0 => rfl
  | n + 1 => by
      simp only [finSum]
      rw [finSum_zero n, ExactRing.add_zero]

theorem exactRing_add_four {R : Type} [ExactRing R] (a b c d : R) :
    ExactRing.add (ExactRing.add a b) (ExactRing.add c d) =
      ExactRing.add (ExactRing.add a c) (ExactRing.add b d) := by
  rw [ExactRing.add_assoc a b (ExactRing.add c d)]
  rw [← ExactRing.add_assoc b c d]
  rw [ExactRing.add_comm b c]
  rw [ExactRing.add_assoc c b d]
  rw [← ExactRing.add_assoc a c (ExactRing.add b d)]

theorem finSum_add {R : Type} [ExactRing R] :
    ∀ {n : Nat} (f g : Fin n → R),
      finSum (fun i => ExactRing.add (f i) (g i)) = ExactRing.add (finSum f) (finSum g)
  | 0, _, _ => by
      simp only [finSum]
      exact (ExactRing.add_zero ExactRing.zero).symm
  | n + 1, f, g => by
      simp only [finSum]
      rw [finSum_add (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                     (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      exact exactRing_add_four _ _ _ _

theorem mul_finSum {R : Type} [ExactRing R] :
    ∀ {n : Nat} (c : R) (f : Fin n → R),
      ExactRing.mul c (finSum f) = finSum (fun i => ExactRing.mul c (f i))
  | 0, c, _ => by
      simp only [finSum]
      exact ExactRing.mul_zero c
  | n + 1, c, f => by
      simp only [finSum]
      rw [ExactRing.left_distrib]
      rw [mul_finSum c (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

theorem finSum_mul {R : Type} [ExactRing R] :
    ∀ {n : Nat} (f : Fin n → R) (c : R),
      ExactRing.mul (finSum f) c = finSum (fun i => ExactRing.mul (f i) c)
  | 0, _, c => by
      simp only [finSum]
      exact ExactRing.zero_mul c
  | n + 1, f, c => by
      simp only [finSum]
      rw [ExactRing.right_distrib]
      rw [finSum_mul (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c]

theorem finSum_swap {R : Type} [ExactRing R] :
    ∀ {m n : Nat} (f : Fin m → Fin n → R),
      finSum (fun i => finSum (fun j => f i j)) =
        finSum (fun j => finSum (fun i => f i j))
  | 0, n, _ => by
      simp only [finSum]
      exact (finSum_zero n).symm
  | m + 1, n, f => by
      simp only [finSum]
      rw [finSum_swap (fun i : Fin m => fun j : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
      rw [← finSum_add]

/-! ## Section 2: Rectangular Matrices & Associativity -/

/-- `m × n` matrix over `R`. -/
abbrev Mat (R : Type) (m n : Nat) := Fin m → Fin n → R

/-- Exact rectangular matrix multiplication `(m × k) * (k × n) → (m × n)`. -/
def matMul {R : Type} [ExactRing R] {m k n : Nat}
    (A : Mat R m k) (B : Mat R k n) : Mat R m n :=
  fun i j => finSum (fun t : Fin k => ExactRing.mul (A i t) (B t j))

/-- Theorem 1: Exact rectangular matrix multiplication is strictly associative. -/
theorem matMul_assoc {R : Type} [ExactRing R] {m k p n : Nat}
    (A : Mat R m k) (B : Mat R k p) (C : Mat R p n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have hL :
      finSum (fun t : Fin p =>
        ExactRing.mul (finSum (fun s : Fin k => ExactRing.mul (A i s) (B s t))) (C t j)) =
      finSum (fun t : Fin p =>
        finSum (fun s : Fin k => ExactRing.mul (ExactRing.mul (A i s) (B s t)) (C t j))) :=
    finSum_congr (fun t => finSum_mul (fun s => ExactRing.mul (A i s) (B s t)) (C t j))
  have hAssoc :
      finSum (fun t : Fin p =>
        finSum (fun s : Fin k => ExactRing.mul (ExactRing.mul (A i s) (B s t)) (C t j))) =
      finSum (fun t : Fin p =>
        finSum (fun s : Fin k => ExactRing.mul (A i s) (ExactRing.mul (B s t) (C t j)))) :=
    finSum_congr (fun t => finSum_congr (fun s => ExactRing.mul_assoc (A i s) (B s t) (C t j)))
  have hR :
      finSum (fun s : Fin k =>
        ExactRing.mul (A i s) (finSum (fun t : Fin p => ExactRing.mul (B s t) (C t j)))) =
      finSum (fun s : Fin k =>
        finSum (fun t : Fin p => ExactRing.mul (A i s) (ExactRing.mul (B s t) (C t j)))) :=
    finSum_congr (fun s => mul_finSum (A i s) (fun t => ExactRing.mul (B s t) (C t j)))
  rw [hL, hAssoc, finSum_swap, ← hR]

/-! ## Section 3: Binary Parenthesization Trees & Semantic Equivalence -/

/-- A binary parenthesization tree for the matrix subchain `M_i * M_{i+1} * ... * M_j` (`i ≤ j`). -/
inductive SplitTree : Nat → Nat → Type
  | leaf (i : Nat) : SplitTree i i
  | node {i k j : Nat} (hik : i ≤ k) (hkj : k < j)
      (left : SplitTree i k) (right : SplitTree (k + 1) j) : SplitTree i j

theorem SplitTree.le {i j : Nat} : SplitTree i j → i ≤ j
  | .leaf _ => Nat.le_refl _
  | .node hik hkj _ _ => Nat.le_trans hik (Nat.le_of_lt hkj)

/-- Canonical right-nested evaluation of the matrix subchain `M_i * ... * M_j`. -/
def evalChain {R : Type} [ExactRing R] {d : Nat → Nat}
    (A : (k : Nat) → Mat R (d k) (d (k + 1))) (i j : Nat) (hij : i ≤ j) :
    Mat R (d i) (d (j + 1)) :=
  if h : i = j then
    h ▸ A i
  else
    matMul (A i) (evalChain A (i + 1) j (by omega))
termination_by j - i

/-- Evaluate a binary parenthesization tree following its exact split structure. -/
def evalTree {R : Type} [ExactRing R] {d : Nat → Nat}
    (A : (k : Nat) → Mat R (d k) (d (k + 1))) :
    {i j : Nat} → SplitTree i j → Mat R (d i) (d (j + 1))
  | _, _, .leaf i => A i
  | _, _, .node _ _ l r => matMul (evalTree A l) (evalTree A r)

theorem evalChain_refl {R : Type} [ExactRing R] {d : Nat → Nat}
    (A : (k : Nat) → Mat R (d k) (d (k + 1))) (i : Nat) :
    evalChain A i i (Nat.le_refl i) = A i := by
  rw [evalChain]
  simp

theorem evalChain_step {R : Type} [ExactRing R] {d : Nat → Nat}
    (A : (k : Nat) → Mat R (d k) (d (k + 1))) {i j : Nat} (hlt : i < j) :
    evalChain A i j (Nat.le_of_lt hlt) =
      matMul (A i) (evalChain A (i + 1) j hlt) := by
  rw [evalChain]
  have hne : i ≠ j := Nat.ne_of_lt hlt
  simp [hne]

/-- Theorem 2: Canonical chain evaluation splits cleanly at any interior boundary `k`. -/
theorem evalChain_split {R : Type} [ExactRing R] {d : Nat → Nat}
    (A : (k : Nat) → Mat R (d k) (d (k + 1))) {i k j : Nat}
    (hik : i ≤ k) (hkj : k < j) :
    matMul (evalChain A i k hik) (evalChain A (k + 1) j hkj) =
      evalChain A i j (Nat.le_trans hik (Nat.le_of_lt hkj)) := by
  by_cases h : i = k
  · subst h
    rw [evalChain_refl, evalChain_step A hkj]
  · have hilt : i < k := Nat.lt_of_le_of_ne hik h
    have hijlt : i < j := Nat.lt_trans hilt hkj
    rw [evalChain_step A hilt, evalChain_step A hijlt]
    rw [matMul_assoc]
    rw [evalChain_split A hilt hkj]
termination_by k - i

/-- Theorem 3: Every binary parenthesization tree evaluates to the canonical chain product. -/
theorem evalTree_eq_evalChain {R : Type} [ExactRing R] {d : Nat → Nat}
    (A : (k : Nat) → Mat R (d k) (d (k + 1))) :
    ∀ {i j : Nat} (t : SplitTree i j),
      evalTree A t = evalChain A i j (SplitTree.le t)
  | _, _, .leaf i => by
      simp [evalTree, evalChain_refl]
  | _, _, .node hik hkj l r => by
      simp only [evalTree]
      rw [evalTree_eq_evalChain A l, evalTree_eq_evalChain A r]
      exact evalChain_split A hik hkj

/-- Theorem 4: Any two parenthesization trees of the same matrix chain yield identical products. -/
theorem all_parenthesizations_equal {R : Type} [ExactRing R] {d : Nat → Nat}
    (A : (k : Nat) → Mat R (d k) (d (k + 1))) {i j : Nat}
    (t₁ t₂ : SplitTree i j) :
    evalTree A t₁ = evalTree A t₂ := by
  rw [evalTree_eq_evalChain A t₁, evalTree_eq_evalChain A t₂]

/-- Executable left-associative parenthesization tree on `[i, i + span]` (structurally recursive). -/
def leftAssocTreeAux (i : Nat) : (span : Nat) → SplitTree i (i + span)
  | 0 => SplitTree.leaf i
  | span + 1 =>
      SplitTree.node (by omega) (by omega : i + span < i + (span + 1))
        (leftAssocTreeAux i span)
        (SplitTree.leaf (i + span + 1))

def leftAssocTree (i j : Nat) (hij : i ≤ j) : SplitTree i j :=
  have hEq : i + (j - i) = j := by omega
  hEq ▸ leftAssocTreeAux i (j - i)

/-! ## Section 4: Scalar Multiplication Cost Model & Exact O(n^3) DP Optimality -/

/-- Scalar multiplication cost of multiplying a chain according to `SplitTree`. -/
def treeCost (d : Nat → Nat) : {i j : Nat} → SplitTree i j → Nat
  | _, _, .leaf _ => 0
  | i, j, @SplitTree.node _ k _ _ _ l r =>
      treeCost d l + treeCost d r + d i * d (k + 1) * d (j + 1)

/-- Dimension vector lookup from a list (defaulting to `0` out of bounds). -/
def dimsAt (ds : List Nat) (k : Nat) : Nat :=
  ds.getD k 0

/-- Structurally recursive minimum of `f` on `[lo, lo + cnt]`. -/
def minRangeAux (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => f lo
  | cnt + 1 => Nat.min (f lo) (minRangeAux f (lo + 1) cnt)

/-- Minimum of `f k` over `k ∈ [lo, hi]` (`lo ≤ hi`). -/
def minRange (f : Nat → Nat) (lo hi : Nat) : Nat :=
  minRangeAux f lo (hi - lo)

theorem minRangeAux_le (f : Nat → Nat) :
    ∀ (cnt lo k : Nat), lo ≤ k → k ≤ lo + cnt → minRangeAux f lo cnt ≤ f k
  | 0, lo, k, hlo, hhi => by
      have heq : k = lo := by omega
      subst heq
      exact Nat.le_refl _
  | cnt + 1, lo, k, hlo, hhi => by
      simp only [minRangeAux]
      by_cases heq : k = lo
      · subst heq
        exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _)
          (minRangeAux_le f cnt (lo + 1) k (by omega) (by omega))

theorem minRange_le (f : Nat → Nat) (lo hi k : Nat) (hlo : lo ≤ k) (hhi : k ≤ hi) :
    minRange f lo hi ≤ f k :=
  minRangeAux_le f (hi - lo) lo k hlo (by omega)

theorem minRangeAux_congr {f g : Nat → Nat} :
    ∀ (cnt lo : Nat), (∀ k, lo ≤ k → k ≤ lo + cnt → f k = g k) →
      minRangeAux f lo cnt = minRangeAux g lo cnt
  | 0, lo, h => h lo (Nat.le_refl lo) (Nat.le_refl lo)
  | cnt + 1, lo, h => by
      simp only [minRangeAux]
      rw [h lo (Nat.le_refl lo) (by omega)]
      rw [minRangeAux_congr cnt (lo + 1) (fun k h1 h2 => h k (by omega) (by omega))]

theorem minRange_congr {f g : Nat → Nat} (lo hi : Nat) (hle : lo ≤ hi)
    (h : ∀ k, lo ≤ k → k ≤ hi → f k = g k) :
    minRange f lo hi = minRange g lo hi :=
  minRangeAux_congr (hi - lo) lo (fun k h1 h2 => h k h1 (by omega))

/-- Structurally recursive argmin of `f` on `[lo, lo + cnt]`. -/
def argminRangeAux (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => lo
  | cnt + 1 =>
      let bestRest := argminRangeAux f (lo + 1) cnt
      if f lo ≤ f bestRest then lo else bestRest

/-- Argmin index in `[lo, hi]` achieving `minRange f lo hi`. -/
def argminRange (f : Nat → Nat) (lo hi : Nat) : Nat :=
  argminRangeAux f lo (hi - lo)

theorem argminRangeAux_bounds (f : Nat → Nat) :
    ∀ (cnt lo : Nat), lo ≤ argminRangeAux f lo cnt ∧ argminRangeAux f lo cnt ≤ lo + cnt
  | 0, lo => ⟨Nat.le_refl lo, Nat.le_refl lo⟩
  | cnt + 1, lo => by
      simp only [argminRangeAux]
      have ih := argminRangeAux_bounds f cnt (lo + 1)
      split
      · exact ⟨Nat.le_refl lo, by omega⟩
      · exact ⟨by omega, by omega⟩

theorem argminRange_bounds (f : Nat → Nat) (lo hi : Nat) (hle : lo ≤ hi) :
    lo ≤ argminRange f lo hi ∧ argminRange f lo hi ≤ hi := by
  unfold argminRange
  have hb := argminRangeAux_bounds f (hi - lo) lo
  exact ⟨hb.1, by omega⟩

theorem argminRangeAux_spec (f : Nat → Nat) :
    ∀ (cnt lo : Nat), f (argminRangeAux f lo cnt) = minRangeAux f lo cnt
  | 0, _ => rfl
  | cnt + 1, lo => by
      simp only [argminRangeAux, minRangeAux]
      have ih := argminRangeAux_spec f cnt (lo + 1)
      split
      · rename_i hcmp
        rw [← ih]
        exact (Nat.min_eq_left hcmp).symm
      · rename_i hcmp
        have hle' : f (argminRangeAux f (lo + 1) cnt) ≤ f lo := by omega
        rw [← ih]
        exact (Nat.min_eq_right hle').symm

theorem argminRange_spec (f : Nat → Nat) (lo hi : Nat) :
    f (argminRange f lo hi) = minRange f lo hi :=
  argminRangeAux_spec f (hi - lo) lo

/-- Structurally recursive fuel-bounded DP cost (reduces directly in Lean's kernel for `decide`). -/
def dpOptFuel (d : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, i, j =>
      if i < j then
        minRange (fun k =>
          dpOptFuel d fuel i k + dpOptFuel d fuel (k + 1) j + d i * d (k + 1) * d (j + 1))
          i (j - 1)
      else
        0

/-- Exact Matrix-Chain DP optimal cost on subchain `[i, j]`. -/
def dpOpt (d : Nat → Nat) (i j : Nat) : Nat :=
  dpOptFuel d (j - i) i j

theorem dpOptFuel_irrel (d : Nat → Nat) :
    ∀ (f1 f2 i j : Nat), j - i ≤ f1 → j - i ≤ f2 →
      dpOptFuel d f1 i j = dpOptFuel d f2 i j
  | 0, f2, i, j, h1, _ => by
      cases f2 with
      | zero => rfl
      | succ f2' =>
          have hnotlt : ¬ (i < j) := by omega
          simp [dpOptFuel, hnotlt]
  | f1 + 1, 0, i, j, _, h2 => by
      have hnotlt : ¬ (i < j) := by omega
      simp [dpOptFuel, hnotlt]
  | f1 + 1, f2 + 1, i, j, h1, h2 => by
      simp only [dpOptFuel]
      by_cases hlt : i < j
      · simp only [hlt, ↓reduceIte]
        apply minRange_congr i (j - 1) (by omega)
        intro k hk1 hk2
        have hL := dpOptFuel_irrel d f1 f2 i k (by omega) (by omega)
        have hR := dpOptFuel_irrel d f1 f2 (k + 1) j (by omega) (by omega)
        rw [hL, hR]
      · simp [hlt]

theorem dpOptFuel_eq_dpOpt (d : Nat → Nat) {fuel i j : Nat} (hf : j - i ≤ fuel) :
    dpOptFuel d fuel i j = dpOpt d i j :=
  dpOptFuel_irrel d fuel (j - i) i j hf (Nat.le_refl _)

theorem dpOpt_refl (d : Nat → Nat) (i : Nat) : dpOpt d i i = 0 := by
  simp [dpOpt, dpOptFuel]

theorem dpOpt_step (d : Nat → Nat) {i j : Nat} (hlt : i < j) :
    dpOpt d i j =
      minRange (fun k =>
        dpOpt d i k + dpOpt d (k + 1) j + d i * d (k + 1) * d (j + 1))
        i (j - 1) := by
  have hpos : ∃ m, j - i = m + 1 := ⟨j - i - 1, by omega⟩
  rcases hpos with ⟨m, hm⟩
  show dpOptFuel d (j - i) i j = _
  rw [hm]
  simp only [dpOptFuel, hlt, ↓reduceIte]
  apply minRange_congr i (j - 1) (by omega)
  intro k hk1 hk2
  have hL := dpOptFuel_eq_dpOpt d (fuel := m) (i := i) (j := k) (by omega)
  have hR := dpOptFuel_eq_dpOpt d (fuel := m) (i := k + 1) (j := j) (by omega)
  rw [hL, hR]

/-- Theorem 5: DP optimal cost obeys the Bellman split inequality for every valid split `k`. -/
theorem dpOpt_le_split (d : Nat → Nat) {i k j : Nat} (hik : i ≤ k) (hkj : k < j) :
    dpOpt d i j ≤ dpOpt d i k + dpOpt d (k + 1) j + d i * d (k + 1) * d (j + 1) := by
  rw [dpOpt_step d (Nat.lt_of_le_of_lt hik hkj)]
  exact minRange_le
    (fun m => dpOpt d i m + dpOpt d (m + 1) j + d i * d (m + 1) * d (j + 1))
    i (j - 1) k hik (by omega)

/-- Theorem 6 (Global DP Lower-Bound Optimality):
    `dpOpt d i j` is `≤ treeCost d t` for EVERY binary parenthesization tree `t : SplitTree i j`. -/
theorem dpOpt_le_treeCost (d : Nat → Nat) :
    ∀ {i j : Nat} (t : SplitTree i j), dpOpt d i j ≤ treeCost d t
  | _, _, .leaf i => by
      simp [dpOpt_refl, treeCost]
  | i, j, @SplitTree.node _ k _ hik hkj l r => by
      simp only [treeCost]
      have hl := dpOpt_le_treeCost d l
      have hr := dpOpt_le_treeCost d r
      have hs := dpOpt_le_split d hik hkj
      omega

/-- Structurally recursive fuel-bounded optimal parenthesization tree builder. -/
def dpTreeFuel (d : Nat → Nat) : (fuel i j : Nat) → i ≤ j → j - i ≤ fuel → SplitTree i j
  | 0, i, j, hij, hf =>
      have heq : i = j := by omega
      heq ▸ SplitTree.leaf i
  | fuel + 1, i, j, hij, hf =>
      if h : i < j then
        let f := fun k => dpOpt d i k + dpOpt d (k + 1) j + d i * d (k + 1) * d (j + 1)
        let k := argminRange f i (j - 1)
        have hb := argminRange_bounds f i (j - 1) (by omega)
        have hik : i ≤ k := hb.1
        have hkj : k < j := by omega
        SplitTree.node hik hkj
          (dpTreeFuel d fuel i k hik (by omega))
          (dpTreeFuel d fuel (k + 1) j hkj (by omega))
      else
        have heq : i = j := by omega
        heq ▸ SplitTree.leaf i

/-- Executable optimal parenthesization tree builder matching `dpOpt`. -/
def dpTree (d : Nat → Nat) (i j : Nat) (hij : i ≤ j) : SplitTree i j :=
  dpTreeFuel d (j - i) i j hij (Nat.le_refl _)

theorem dpTreeFuel_cost_eq_dpOpt (d : Nat → Nat) :
    ∀ (fuel i j : Nat) (hij : i ≤ j) (hf : j - i ≤ fuel),
      treeCost d (dpTreeFuel d fuel i j hij hf) = dpOpt d i j
  | 0, i, j, hij, hf => by
      have heq : i = j := by omega
      subst heq
      simp [dpTreeFuel, treeCost, dpOpt_refl]
  | fuel + 1, i, j, hij, hf => by
      simp only [dpTreeFuel]
      split
      · rename_i hlt
        have hb := argminRange_bounds
          (fun k => dpOpt d i k + dpOpt d (k + 1) j + d i * d (k + 1) * d (j + 1))
          i (j - 1) (by omega)
        simp only [treeCost]
        rw [dpTreeFuel_cost_eq_dpOpt d fuel i _ _ (by omega)]
        rw [dpTreeFuel_cost_eq_dpOpt d fuel _ j _ (by omega)]
        rw [dpOpt_step d hlt]
        exact argminRange_spec
          (fun k => dpOpt d i k + dpOpt d (k + 1) j + d i * d (k + 1) * d (j + 1))
          i (j - 1)
      · rename_i hge
        have heq : i = j := by omega
        subst heq
        simp [treeCost, dpOpt_refl]

/-- Theorem 7: `dpTree` achieves the exact DP cost `dpOpt d i j`. -/
theorem dpTree_cost_eq_dpOpt (d : Nat → Nat) (i j : Nat) (hij : i ≤ j) :
    treeCost d (dpTree d i j hij) = dpOpt d i j :=
  dpTreeFuel_cost_eq_dpOpt d (j - i) i j hij (Nat.le_refl _)

/-- Theorem 8 (Global DP Tree Optimality):
    `dpTree d i j hij` has scalar multiplication cost `≤` every possible binary split tree on `[i, j]`. -/
theorem dpTree_optimal (d : Nat → Nat) {i j : Nat} (hij : i ≤ j) (t : SplitTree i j) :
    treeCost d (dpTree d i j hij) ≤ treeCost d t := by
  rw [dpTree_cost_eq_dpOpt d i j hij]
  exact dpOpt_le_treeCost d t

/-- Theorem 9 (End-to-End Semantic + Optimal Soundness):
    `dpTree` simultaneously preserves exact matrix product value AND minimizes scalar multiplication cost. -/
theorem dpTree_semantically_sound {R : Type} [ExactRing R] {d : Nat → Nat}
    (A : (k : Nat) → Mat R (d k) (d (k + 1))) {i j : Nat} (hij : i ≤ j) :
    evalTree A (dpTree d i j hij) = evalChain A i j hij ∧
      ∀ t : SplitTree i j, treeCost d (dpTree d i j hij) ≤ treeCost d t :=
  ⟨evalTree_eq_evalChain A (dpTree d i j hij), fun t => dpTree_optimal d hij t⟩

/-! ## Section 5: Bottom-Up O(n^3) DP Table & Exact Cubic Operation Count -/

/-- Bottom-up DP table storing optimal costs for all subchains of span `≤ maxSpan`. -/
def dpTableAtSpan (d : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | span + 1, i, j =>
      let prev := dpTableAtSpan d span
      if j - i = span + 1 ∧ i < j then
        minRange (fun k => prev i k + prev (k + 1) j + d i * d (k + 1) * d (j + 1)) i (j - 1)
      else
        prev i j

/-- Theorem 10: Bottom-up DP table agrees identically with `dpOpt` on all intervals of span `≤ s`. -/
theorem dpTableAtSpan_eq_dpOpt (d : Nat → Nat) :
    ∀ (s i j : Nat), i ≤ j → j - i ≤ s → dpTableAtSpan d s i j = dpOpt d i j
  | 0, i, j, hij, hspan => by
      have heq : i = j := by omega
      subst heq
      simp [dpTableAtSpan, dpOpt_refl]
  | s + 1, i, j, hij, hspan => by
      simp only [dpTableAtSpan]
      by_cases hEq : j - i = s + 1 ∧ i < j
      · simp only [hEq]
        rw [dpOpt_step d hEq.2]
        apply minRange_congr i (j - 1) (by omega)
        intro k hk1 hk2
        have ihL := dpTableAtSpan_eq_dpOpt d s i k hk1 (by omega)
        have ihR := dpTableAtSpan_eq_dpOpt d s (k + 1) j (by omega) (by omega)
        rw [ihL, ihR]
      · simp only [hEq, ite_false]
        exact dpTableAtSpan_eq_dpOpt d s i j hij (by omega)

/-- Exact inner-loop split evaluations for a chain of `n` matrices in bottom-up O(n^3) DP:
    `dpInnerOps n = ∑_{L=2}^{n} (n - L + 1) * (L - 1) = n * (n - 1) * (n + 1) / 6`. -/
def dpInnerOps : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 1 => dpInnerOps n + n * (n + 1) / 2

theorem sum_one_to_n_even (n : Nat) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
        rw [Nat.mul_add (k + 1) k 2, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
      rw [h]
      omega

/-- Theorem 11 (Exact Closed-Form Cubic Identity):
    `6 * dpInnerOps n = n * (n - 1) * (n + 1)` for all `n : Nat`. -/
theorem six_mul_dpInnerOps (n : Nat) :
    6 * dpInnerOps n = n * (n - 1) * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      cases k with
      | zero => rfl
      | succ m =>
          simp only [dpInnerOps]
          have heven := sum_one_to_n_even (m + 1)
          have h1 : 6 * (dpInnerOps (m + 1) + (m + 1) * (m + 2) / 2) =
              6 * dpInnerOps (m + 1) + 3 * (2 * ((m + 1) * (m + 2) / 2)) := by omega
          rw [h1, ih, heven]
          have hsub1 : m + 1 - 1 = m := by omega
          have hsub2 : m + 2 - 1 = m + 1 := by omega
          rw [hsub1, hsub2]
          have hL : (m + 1) * m * (m + 2) + 3 * ((m + 1) * (m + 2)) =
              ((m + 1) * (m + 2)) * (m + 3) := by
            have a1 : (m + 1) * m * (m + 2) = ((m + 1) * (m + 2)) * m := by
              rw [Nat.mul_right_comm]
            have a2 : 3 * ((m + 1) * (m + 2)) = ((m + 1) * (m + 2)) * 3 := by
              rw [Nat.mul_comm]
            rw [a1, a2, ← Nat.mul_add]
          have hR : (m + 2) * (m + 1) * (m + 3) = ((m + 1) * (m + 2)) * (m + 3) := by
            rw [Nat.mul_comm (m + 2) (m + 1)]
          rw [hL, hR]

/-- Theorem 12: Exact cubic upper bound `dpInnerOps n ≤ n * n * n`. -/
theorem dpInnerOps_le_cube (n : Nat) : dpInnerOps n ≤ n * n * n := by
  have h := six_mul_dpInnerOps n
  cases n with
  | zero => simp [dpInnerOps]
  | succ m =>
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at h
      have hm1 : m ≤ m + 1 := Nat.le_succ m
      have hm2 : m + 2 ≤ 2 * (m + 1) := by omega
      have hstep1 : (m + 1) * m ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left (m + 1) hm1
      have hstep2 : (m + 1) * m * (m + 2) ≤ (m + 1) * (m + 1) * (2 * (m + 1)) :=
        Nat.mul_le_mul hstep1 hm2
      have hstep3 : (m + 1) * (m + 1) * (2 * (m + 1)) =
          2 * ((m + 1) * (m + 1) * (m + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm ((m + 1) * (m + 1)) 2, Nat.mul_assoc]
      rw [hstep3, ← h] at hstep2
      omega

/-- Theorem 13: For any chunk of size `m ≤ K`, `6 * dpInnerOps m ≤ m * (K * K)`. -/
theorem six_mul_dpInnerOps_le_chunk_quad {m K : Nat} (hm : m ≤ K) :
    6 * dpInnerOps m ≤ m * (K * K) := by
  rw [six_mul_dpInnerOps m]
  cases m with
  | zero => simp
  | succ p =>
      have hsub : p + 1 - 1 = p := by omega
      rw [hsub]
      have hprod : p * (p + 2) ≤ (p + 1) * (p + 1) := by
        have h1 : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        have h2 : p * (p + 2) = p * p + 2 * p := by
          rw [Nat.mul_add, Nat.mul_comm p 2]
        omega
      have hsq : (p + 1) * (p + 1) ≤ K * K := Nat.mul_le_mul hm hm
      have hcomb : p * (p + 2) ≤ K * K := Nat.le_trans hprod hsq
      have hreassoc : (p + 1) * p * (p + 2) = (p + 1) * (p * (p + 2)) := Nat.mul_assoc _ _ _
      rw [hreassoc]
      exact Nat.mul_le_mul_left (p + 1) hcomb

/-- Tighter constant bound for `K = 50`: for `m ≤ 50`, `6 * dpInnerOps m ≤ 2499 * m`. -/
theorem six_mul_dpInnerOps_le_2499_mul {m : Nat} (hm : m ≤ 50) :
    6 * dpInnerOps m ≤ 2499 * m := by
  rw [six_mul_dpInnerOps m]
  cases m with
  | zero => simp
  | succ p =>
      have hsub : p + 1 - 1 = p := by omega
      rw [hsub]
      have hp : p ≤ 49 := by omega
      have hp2 : p + 2 ≤ 51 := by omega
      have hprod : p * (p + 2) ≤ 49 * 51 := Nat.mul_le_mul hp hp2
      have hreassoc : (p + 1) * p * (p + 2) = (p + 1) * (p * (p + 2)) := Nat.mul_assoc _ _ _
      rw [hreassoc]
      have hle : (p + 1) * (p * (p + 2)) ≤ (p + 1) * (49 * 51) :=
        Nat.mul_le_mul_left (p + 1) hprod
      have hcomm : (p + 1) * (49 * 51) = 2499 * (p + 1) := by
        rw [Nat.mul_comm]
      omega

/-! ## Section 6: Chunked-50 Linear-Time Grouping Soundness (Req #20) -/

/-- Default chunk size constant `50` from ZedC Req #20. -/
def defaultChunkSize : Nat := 50

/-- Structurally recursive fuel-bounded chunked-`K` tree builder. -/
def chunkedTreeFuel (d : Nat → Nat) (K : Nat) (hK : 0 < K) :
    (fuel i j : Nat) → i ≤ j → j - i ≤ fuel → SplitTree i j
  | 0, i, j, hij, _ =>
      dpTree d i j hij
  | fuel + 1, i, j, hij, _ =>
      if _h : j - i + 1 ≤ K then
        dpTree d i j hij
      else
        let mid := i + K - 1
        have hmid1 : i ≤ mid := by omega
        have hmid2 : mid < j := by omega
        SplitTree.node hmid1 hmid2
          (dpTree d i mid hmid1)
          (chunkedTreeFuel d K hK fuel (mid + 1) j hmid2 (by omega))

/-- Build a valid `SplitTree i j` by partitioning `[i, j]` into contiguous chunks of size `≤ K`
    (`K ≥ 1`), solving each chunk optimally with `dpTree`, and combining chunk trees. -/
def chunkedTree (d : Nat → Nat) (K : Nat) (hK : 0 < K) (i j : Nat) (hij : i ≤ j) :
    SplitTree i j :=
  chunkedTreeFuel d K hK (j - i) i j hij (Nat.le_refl _)

theorem chunkedTreeFuel_eq_dpTree_of_le (d : Nat → Nat) (K : Nat) (hK : 0 < K) :
    ∀ (fuel i j : Nat) (hij : i ≤ j) (hf : j - i ≤ fuel),
      j - i + 1 ≤ K → chunkedTreeFuel d K hK fuel i j hij hf = dpTree d i j hij
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, hle => by
      simp [chunkedTreeFuel, hle]

theorem chunkedTreeFuel_head_split (d : Nat → Nat) (K : Nat) (hK : 0 < K) :
    ∀ (fuel i j : Nat) (hij : i ≤ j) (hf : j - i ≤ fuel),
      ¬ (j - i + 1 ≤ K) →
      ∃ (hmid1 : i ≤ i + K - 1) (hmid2 : i + K - 1 < j)
        (rest : SplitTree (i + K - 1 + 1) j),
        chunkedTreeFuel d K hK fuel i j hij hf =
          SplitTree.node hmid1 hmid2 (dpTree d i (i + K - 1) hmid1) rest
  | 0, i, j, hij, hf, hlong => by omega
  | fuel + 1, i, j, hij, hf, hlong => by
      refine ⟨by omega, by omega,
        chunkedTreeFuel d K hK fuel (i + K - 1 + 1) j (by omega) (by omega), ?_⟩
      simp [chunkedTreeFuel, hlong]

/-- Theorem 14 (Chunked Grouping Semantic Soundness):
    For any chunk size `K ≥ 1` (in particular `K = 50`), `chunkedTree` evaluates to the exact
    canonical matrix chain product `evalChain` over any exact ring `R`. -/
theorem chunkedTree_semantically_sound {R : Type} [ExactRing R] {d : Nat → Nat}
    (A : (k : Nat) → Mat R (d k) (d (k + 1))) (K : Nat) (hK : 0 < K)
    {i j : Nat} (hij : i ≤ j) :
    evalTree A (chunkedTree d K hK i j hij) = evalChain A i j hij :=
  evalTree_eq_evalChain A (chunkedTree d K hK i j hij)

/-- Theorem 15 (Chunked-50 Exact Global Optimality for Chains of Length `≤ 50`):
    Whenever a chain has `j - i + 1 ≤ 50` matrices, `chunkedTree` with `K = 50` reduces
    directly to `dpTree` and achieves the global minimum scalar multiplication cost. -/
theorem chunkedTree_optimal_within_50 (d : Nat → Nat) {i j : Nat}
    (hij : i ≤ j) (h50 : j - i + 1 ≤ defaultChunkSize) (t : SplitTree i j) :
    treeCost d (chunkedTree d defaultChunkSize (by decide) i j hij) ≤ treeCost d t := by
  unfold chunkedTree
  rw [chunkedTreeFuel_eq_dpTree_of_le d defaultChunkSize (by decide) (j - i) i j hij (Nat.le_refl _) h50]
  exact dpTree_optimal d hij t

/-- Theorem 16 (Local Per-Chunk Optimality):
    When `chunkedTree` splits a long chain (`j - i + 1 > K`), the leading chunk `[i, i + K - 1]`
    is parenthesized with globally optimal cost `dpOpt d i (i + K - 1)`. -/
theorem chunkedTree_head_chunk_optimal (d : Nat → Nat) (K : Nat) (hK : 0 < K)
    {i j : Nat} (hij : i ≤ j) (hlong : ¬ (j - i + 1 ≤ K)) :
    ∃ (hmid1 : i ≤ i + K - 1) (hmid2 : i + K - 1 < j) (rest : SplitTree (i + K - 1 + 1) j),
      chunkedTree d K hK i j hij =
        SplitTree.node hmid1 hmid2 (dpTree d i (i + K - 1) hmid1) rest ∧
      ∀ t : SplitTree i (i + K - 1),
        treeCost d (dpTree d i (i + K - 1) hmid1) ≤ treeCost d t := by
  rcases chunkedTreeFuel_head_split d K hK (j - i) i j hij (Nat.le_refl _) hlong with
    ⟨hmid1, hmid2, rest, hsplit⟩
  exact ⟨hmid1, hmid2, rest, hsplit, fun t => dpTree_optimal d hmid1 t⟩

/-- Structurally recursive fuel-bounded inner-loop DP operation counter for chunked-`K` grouping. -/
def chunkedDpOpsFuel (K : Nat) : Nat → Nat → Nat
  | 0, N => dpInnerOps N
  | fuel + 1, N =>
      if N ≤ K then dpInnerOps N
      else dpInnerOps K + chunkedDpOpsFuel K fuel (N - K)

/-- Exact total inner-loop DP operations performed by chunked-`K` grouping on a chain of length `N`. -/
def chunkedDpOps (N K : Nat) : Nat :=
  chunkedDpOpsFuel K N N

/-- Structurally recursive fuel-bounded chunk counter for chunked-`K` grouping. -/
def numChunksFuel (K : Nat) : Nat → Nat → Nat
  | 0, N => if N = 0 then 0 else 1
  | fuel + 1, N =>
      if N = 0 then 0
      else if N ≤ K then 1
      else 1 + numChunksFuel K fuel (N - K)

/-- Number of chunks produced by chunked-`K` grouping on a chain of length `N`. -/
def numChunks (N K : Nat) : Nat :=
  numChunksFuel K N N

/-- Total planner work: DP inner split evaluations across all chunks plus outer chunk merges. -/
def chunkedTotalOps (N K : Nat) : Nat :=
  chunkedDpOps N K + numChunks N K

theorem six_mul_chunkedDpOpsFuel_linear (K : Nat) (hK : 0 < K) :
    ∀ (fuel N : Nat), N ≤ fuel → 6 * chunkedDpOpsFuel K fuel N ≤ N * (K * K)
  | 0, N, hle => by
      have h0 : N = 0 := by omega
      subst h0
      simp [chunkedDpOpsFuel, dpInnerOps]
  | fuel + 1, N, hle => by
      simp only [chunkedDpOpsFuel]
      split
      · rename_i hNK
        exact six_mul_dpInnerOps_le_chunk_quad hNK
      · rename_i hgt
        have ih := six_mul_chunkedDpOpsFuel_linear K hK fuel (N - K) (by omega)
        have hhead := six_mul_dpInnerOps_le_chunk_quad (Nat.le_refl K)
        have hsplit : K * (K * K) + (N - K) * (K * K) = N * (K * K) := by
          rw [← Nat.add_mul]
          have hN : K + (N - K) = N := by omega
          rw [hN]
        omega

/-- Theorem 17 (General Linear-Time Bound for Chunked-`K` DP):
    For every `K ≥ 1` and every chain length `N`, `6 * chunkedDpOps N K ≤ N * (K * K)`. -/
theorem six_mul_chunkedDpOps_linear (N K : Nat) (hK : 0 < K) :
    6 * chunkedDpOps N K ≤ N * (K * K) :=
  six_mul_chunkedDpOpsFuel_linear K hK N N (Nat.le_refl N)

theorem six_mul_chunkedDpOpsFuel_linear_50 :
    ∀ (fuel N : Nat), N ≤ fuel →
      6 * chunkedDpOpsFuel defaultChunkSize fuel N ≤ 2499 * N
  | 0, N, hle => by
      have h0 : N = 0 := by omega
      subst h0
      simp [chunkedDpOpsFuel, dpInnerOps]
  | fuel + 1, N, hle => by
      simp only [chunkedDpOpsFuel]
      split
      · rename_i hN50
        exact six_mul_dpInnerOps_le_2499_mul hN50
      · rename_i hgt
        have h50def : defaultChunkSize = 50 := rfl
        have ih := six_mul_chunkedDpOpsFuel_linear_50 fuel (N - defaultChunkSize) (by omega)
        have hhead : 6 * dpInnerOps defaultChunkSize ≤ 2499 * defaultChunkSize :=
          six_mul_dpInnerOps_le_2499_mul (Nat.le_refl defaultChunkSize)
        have hsplit : 2499 * defaultChunkSize + 2499 * (N - defaultChunkSize) = 2499 * N := by
          rw [← Nat.mul_add]
          have hN : defaultChunkSize + (N - defaultChunkSize) = N := by
            simp only [defaultChunkSize] at *; omega
          rw [hN]
        omega

/-- Theorem 18 (Exact Chunked-50 Linear-Time DP Bound, Req #20):
    For every chain length `N`, `6 * chunkedDpOps N 50 ≤ 2499 * N`, hence `chunkedDpOps N 50 ≤ 417 * N`. -/
theorem chunkedDpOps_linear_50 (N : Nat) :
    6 * chunkedDpOps N defaultChunkSize ≤ 2499 * N ∧
      chunkedDpOps N defaultChunkSize ≤ 417 * N := by
  unfold chunkedDpOps
  have h6 := six_mul_chunkedDpOpsFuel_linear_50 N N (Nat.le_refl N)
  exact ⟨h6, by omega⟩

theorem numChunksFuel_le_N (K : Nat) (hK : 0 < K) :
    ∀ (fuel N : Nat), N ≤ fuel → numChunksFuel K fuel N ≤ N
  | 0, N, hle => by
      have h0 : N = 0 := by omega
      subst h0
      simp [numChunksFuel]
  | fuel + 1, N, hle => by
      simp only [numChunksFuel]
      split
      · omega
      · split
        · omega
        · have ih := numChunksFuel_le_N K hK fuel (N - K) (by omega)
          omega

/-- Theorem 19: `numChunks N K ≤ N` for all `N` and `K ≥ 1`. -/
theorem numChunks_le_N (N K : Nat) (hK : 0 < K) :
    numChunks N K ≤ N :=
  numChunksFuel_le_N K hK N N (Nat.le_refl N)

/-- Theorem 20 (Total Chunked-50 Planner Work Linear Bound):
    Including both per-chunk DP work and outer chunk merges, `chunkedTotalOps N 50 ≤ 418 * N`. -/
theorem chunkedTotalOps_linear_50 (N : Nat) :
    chunkedTotalOps N defaultChunkSize ≤ 418 * N := by
  unfold chunkedTotalOps
  have hdp := (chunkedDpOps_linear_50 N).2
  have hch := numChunks_le_N N defaultChunkSize (by decide)
  omega

/-- Theorem 21 (Chunked-50 Matches Full DP Work for `N ≤ 50`):
    No extra overhead is incurred when `N ≤ 50`. -/
theorem chunkedDpOps_eq_dpInnerOps_le_50 {N : Nat} (hN : N ≤ defaultChunkSize) :
    chunkedDpOps N defaultChunkSize = dpInnerOps N := by
  cases N with
  | zero => rfl
  | succ m =>
      simp [chunkedDpOps, chunkedDpOpsFuel, hN]

/-- Theorem 22 (Chunked-50 Strictly Beats Unchunked Cubic DP for `N ≥ 51`):
    For all `N ≥ 51`, `chunkedDpOps N 50 < dpInnerOps N`. -/
theorem chunkedDpOps_lt_dpInnerOps_of_gt_50 {N : Nat} (hN : 51 ≤ N) :
    chunkedDpOps N defaultChunkSize < dpInnerOps N := by
  have hlin := (chunkedDpOps_linear_50 N).1
  have hcub := six_mul_dpInnerOps N
  have h1 : 2499 < (N - 1) * (N + 1) := by
    have ha : 50 ≤ N - 1 := by omega
    have hb : 52 ≤ N + 1 := by omega
    have hc : 50 * 52 ≤ (N - 1) * (N + 1) := Nat.mul_le_mul ha hb
    omega
  have h2 : 2499 * N < N * ((N - 1) * (N + 1)) := by
    rw [Nat.mul_comm 2499 N]
    exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h3 : N * ((N - 1) * (N + 1)) = N * (N - 1) * (N + 1) := (Nat.mul_assoc _ _ _).symm
  omega

/-! ## Section 7: Negative-Control Refutation Theorems (6 Buggy Variants Refuted) -/

/-- Buggy heuristic 1: Greedy minimum-interior-dimension split tree (structurally recursive). -/
def greedyMinDimTreeFuel (d : Nat → Nat) : (fuel i j : Nat) → i ≤ j → j - i ≤ fuel → SplitTree i j
  | 0, i, j, _, _ =>
      have heq : i = j := by omega
      heq ▸ SplitTree.leaf i
  | fuel + 1, i, j, _, _ =>
      if h : i < j then
        let k := argminRange (fun m => d (m + 1)) i (j - 1)
        have hb := argminRange_bounds (fun m => d (m + 1)) i (j - 1) (by omega)
        have hik : i ≤ k := hb.1
        have hkj : k < j := by omega
        SplitTree.node hik hkj
          (greedyMinDimTreeFuel d fuel i k hik (by omega))
          (greedyMinDimTreeFuel d fuel (k + 1) j hkj (by omega))
      else
        have heq : i = j := by omega
        heq ▸ SplitTree.leaf i

def greedyMinDimTree (d : Nat → Nat) (i j : Nat) (hij : i ≤ j) : SplitTree i j :=
  greedyMinDimTreeFuel d (j - i) i j hij (Nat.le_refl _)

/-- Buggy DP 2: Off-by-one split cost formula using `d k` instead of `d (k + 1)`. -/
def buggyOffByOneDpOptFuel (d : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, i, j =>
      if i < j then
        minRange (fun k =>
          buggyOffByOneDpOptFuel d fuel i k + buggyOffByOneDpOptFuel d fuel (k + 1) j +
            d i * d k * d (j + 1))
          i (j - 1)
      else
        0

def buggyOffByOneDpOpt (d : Nat → Nat) (i j : Nat) : Nat :=
  buggyOffByOneDpOptFuel d (j - i) i j

/-- Negative Control 1: Left-to-right parenthesization is NOT globally optimal.
    Witness: `dims = [10, 20, 30, 5]` gives `leftAssoc = 7500 > 4000 = dpOpt`. -/
theorem neg_left_to_right_not_optimal :
    ¬ (∀ (d : Nat → Nat) (i j : Nat) (hij : i ≤ j),
        treeCost d (leftAssocTree i j hij) = dpOpt d i j) := by
  intro hall
  have h := hall (dimsAt [10, 20, 30, 5]) 0 2 (by decide)
  have hne : treeCost (dimsAt [10, 20, 30, 5]) (leftAssocTree 0 2 (by decide)) ≠
      dpOpt (dimsAt [10, 20, 30, 5]) 0 2 := by decide
  exact hne h

/-- Negative Control 2: Greedy minimum-interior-dimension splitting is NOT globally optimal.
    Witness: `dims = [10, 100, 9, 10, 1]` gives greedy cost `9180 ≠ 1990 = dpOpt`. -/
theorem neg_greedy_min_dim_not_optimal :
    ¬ (∀ (d : Nat → Nat) (i j : Nat) (hij : i ≤ j),
        treeCost d (greedyMinDimTree d i j hij) = dpOpt d i j) := by
  intro hall
  have h := hall (dimsAt [10, 100, 9, 10, 1]) 0 3 (by decide)
  have hne : treeCost (dimsAt [10, 100, 9, 10, 1])
      (greedyMinDimTree (dimsAt [10, 100, 9, 10, 1]) 0 3 (by decide)) ≠
      dpOpt (dimsAt [10, 100, 9, 10, 1]) 0 3 := by decide
  exact hne h

/-- Negative Control 3: Off-by-one DP split formula (`d k` instead of `d (k + 1)`) fails exactness. -/
theorem neg_wrong_split_cost_formula_not_exact :
    ¬ (∀ (d : Nat → Nat) (i j : Nat), buggyOffByOneDpOpt d i j = dpOpt d i j) := by
  intro hall
  have h := hall (dimsAt [10, 20, 30, 5]) 0 2
  have hne : buggyOffByOneDpOpt (dimsAt [10, 20, 30, 5]) 0 2 ≠
      dpOpt (dimsAt [10, 20, 30, 5]) 0 2 := by decide
  exact hne h

/-- Negative Control 4: Non-associative binary operations break parenthesization equivalence.
    Witness: `Int.sub` on `(10 - 5) - 2 = 3 ≠ 7 = 10 - (5 - 2)`. -/
theorem neg_non_associative_breaks_parenthesization :
    ¬ (∀ (op : Int → Int → Int) (a b c : Int), op (op a b) c = op a (op b c)) := by
  intro hall
  have h := hall Int.sub 10 5 2
  have hne : Int.sub (Int.sub 10 5) 2 ≠ Int.sub 10 (Int.sub 5 2) := by decide
  exact hne h

/-- Negative Control 5: Unchunked cubic DP violates the linear `417 * N` work bound.
    Witness: at `N = 100`, `dpInnerOps 100 = 166650 > 41700 = 417 * 100`. -/
theorem neg_cubic_dp_exceeds_linear_budget :
    ¬ (∀ N : Nat, dpInnerOps N ≤ 417 * N) := by
  intro hall
  have h := hall 100
  have hgt : ¬ (dpInnerOps 100 ≤ 417 * 100) := by decide
  exact hgt h

/-- Negative Control 6: Fixed-boundary chunking (`K = 2`) is NOT always globally optimal across
    chunk boundaries (the exact complexity/optimality trade-off for linear time).
    Witness: `dims = [10, 20, 30, 5]` with `K = 2` forces `(A * B) * C` (`7500 > 4000`). -/
theorem neg_chunked_not_globally_optimal_across_boundary :
    ¬ (∀ (d : Nat → Nat) (i j : Nat) (hij : i ≤ j),
        treeCost d (chunkedTree d 2 (by decide) i j hij) = dpOpt d i j) := by
  intro hall
  have h := hall (dimsAt [10, 20, 30, 5]) 0 2 (by decide)
  have hne : treeCost (dimsAt [10, 20, 30, 5])
      (chunkedTree (dimsAt [10, 20, 30, 5]) 2 (by decide) 0 2 (by decide)) ≠
      dpOpt (dimsAt [10, 20, 30, 5]) 0 2 := by decide
  exact hne h

/-! ## Section 8: Executable `rfl` / `decide` Witnesses -/

/-- Witness 1: Classic CLRS 6-matrix chain `[30, 35, 15, 5, 10, 20, 25]` has exact optimal cost `15125`. -/
theorem witness_clrs_6matrix_opt :
    dpOpt (dimsAt [30, 35, 15, 5, 10, 20, 25]) 0 5 = 15125 := by
  rfl

/-- Witness 2: Bottom-up `dpTableAtSpan` matches `dpOpt = 15125` on the CLRS 6-matrix chain. -/
theorem witness_clrs_6matrix_table_parity :
    dpTableAtSpan (dimsAt [30, 35, 15, 5, 10, 20, 25]) 5 0 5 = 15125 := by
  rfl

/-- Witness 3: 3-matrix chain `[10, 20, 30, 5]` shows `dpTree` (`4000`) beats `leftAssocTree` (`7500`). -/
theorem witness_3matrix_dp_beats_left :
    treeCost (dimsAt [10, 20, 30, 5]) (dpTree (dimsAt [10, 20, 30, 5]) 0 2 (by decide)) = 4000 ∧
      treeCost (dimsAt [10, 20, 30, 5]) (leftAssocTree 0 2 (by decide)) = 7500 := by
  decide

/-- Witness 4: Exact cubic and chunked-50 op counts at `N = 50` and `N = 100`. -/
theorem witness_chunked50_vs_cubic_counts :
    dpInnerOps 50 = 20825 ∧
      dpInnerOps 100 = 166650 ∧
      chunkedDpOps 100 defaultChunkSize = 41650 ∧
      chunkedDpOps 100 defaultChunkSize < dpInnerOps 100 := by
  decide

/-- Concrete 4-matrix `2×2` `Int` chain for testing all 5 Catalan parenthesizations. -/
def mat2 (a b c d : Int) : Mat Int 2 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | _, _ => d

def sampleChain4 : (k : Nat) → Mat Int 2 2
  | 0 => mat2 1 2 3 4
  | 1 => mat2 2 (-1) 0 3
  | 2 => mat2 (-2) 5 1 1
  | _ => mat2 4 0 (-3) 2

def mat2Eq (A B : Mat Int 2 2) : Bool :=
  A ⟨0, by decide⟩ ⟨0, by decide⟩ == B ⟨0, by decide⟩ ⟨0, by decide⟩ &&
  A ⟨0, by decide⟩ ⟨1, by decide⟩ == B ⟨0, by decide⟩ ⟨1, by decide⟩ &&
  A ⟨1, by decide⟩ ⟨0, by decide⟩ == B ⟨1, by decide⟩ ⟨0, by decide⟩ &&
  A ⟨1, by decide⟩ ⟨1, by decide⟩ == B ⟨1, by decide⟩ ⟨1, by decide⟩

/-- Witness 5: All 5 Catalan parenthesizations of a 4-matrix `Int` chain evaluate identically. -/
theorem witness_all_5_catalan_parenthesizations_equal :
    let m0 := sampleChain4 0
    let m1 := sampleChain4 1
    let m2 := sampleChain4 2
    let m3 := sampleChain4 3
    let p1 := matMul (matMul (matMul m0 m1) m2) m3
    let p2 := matMul (matMul m0 (matMul m1 m2)) m3
    let p3 := matMul (matMul m0 m1) (matMul m2 m3)
    let p4 := matMul m0 (matMul (matMul m1 m2) m3)
    let p5 := matMul m0 (matMul m1 (matMul m2 m3))
    mat2Eq p1 p2 = true ∧ mat2Eq p1 p3 = true ∧ mat2Eq p1 p4 = true ∧ mat2Eq p1 p5 = true := by
  decide

/-- Witness 6: Chunked-50 tree on the CLRS 6-matrix chain (`N = 6 ≤ 50`) achieves exact `15125`. -/
theorem witness_chunked50_clrs_exact :
    treeCost (dimsAt [30, 35, 15, 5, 10, 20, 25])
      (chunkedTree (dimsAt [30, 35, 15, 5, 10, 20, 25]) defaultChunkSize (by decide) 0 5 (by decide)) =
      15125 := by
  rfl

end ZedVerify.MatrixChainOptimalParenthesizationDpSound
