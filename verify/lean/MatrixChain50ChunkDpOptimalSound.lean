/-
  Matrix-Chain O(n^3) DP Optimality & Chunk-50 Linearization Soundness (Req #20)
  Zero-trust Lean 4.36 formal proof for ZedPL/zedc (w82_lean_05_matrix_chain_dp50).

  Proves:
    (1) Associative parenthesization of matrix multiplication over ANY ring R
        produces identical matrix products across all valid binary parenthesization trees.
    (2) The exact DP recurrence
          dp[i][j] = min_{i <= k < j} (dp[i][k] + dp[k+1][j] + d_i * d_{k+1} * d_{j+1})
        achieves the global minimum scalar multiplication cost across ALL valid
        binary parenthesization trees, witnessed by a constructive optimal tree `optTree`.
    (3) Chunking chains of length N > 50 into contiguous runs of <= 50 yields strictly
        O(N) planning work (`<= 50^3 * ceil(N / 50)` and `<= 2500 * N + 122500`),
        matches global DP optimality for N <= 50, and preserves exact matrix product
        semantics over any ring R.

  Verification command:
    lean --trust=0 -DwarningAsError=true verify/lean/MatrixChain50ChunkDpOptimalSound.lean
-/

namespace ZedVerify.MatrixChain50ChunkDpOptimalSound

/-! ## 1. Abstract Ring & Finite Sums -/

/-- An abstract unital associative ring (not necessarily commutative). -/
class Ring (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_comm : ∀ a b : R, add a b = add b a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

section RingLemmas

variable {R : Type u} [Ring R]

theorem add_right_neg (a : R) : Ring.add a (Ring.neg a) = Ring.zero := by
  rw [Ring.add_comm, Ring.add_left_neg]

theorem add_left_cancel {a b c : R} (h : Ring.add a b = Ring.add a c) : b = c := by
  have h1 := congrArg (Ring.add (Ring.neg a)) h
  rw [← Ring.add_assoc, ← Ring.add_assoc, Ring.add_left_neg, Ring.zero_add, Ring.zero_add] at h1
  exact h1

theorem zero_mul (a : R) : Ring.mul Ring.zero a = Ring.zero := by
  have h : Ring.add (Ring.mul Ring.zero a) (Ring.mul Ring.zero a) =
           Ring.add (Ring.mul Ring.zero a) Ring.zero := by
    rw [← Ring.right_distrib, Ring.zero_add, Ring.add_zero]
  exact add_left_cancel h

theorem mul_zero (a : R) : Ring.mul a Ring.zero = Ring.zero := by
  have h : Ring.add (Ring.mul a Ring.zero) (Ring.mul a Ring.zero) =
           Ring.add (Ring.mul a Ring.zero) Ring.zero := by
    rw [← Ring.left_distrib, Ring.zero_add, Ring.add_zero]
  exact add_left_cancel h

/-- Finite sum over `Fin n` in an arbitrary ring `R`. -/
def finSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => Ring.zero
  | n + 1, f => Ring.add (finSum (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (Ring.zero : R)) = Ring.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih, Ring.add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => Ring.add (f i) (g i)) = Ring.add (finSum f) (finSum g) := by
  induction n with
  | zero =>
    simp only [finSum, Ring.add_zero]
  | succ n ih =>
    simp only [finSum, ih]
    rw [Ring.add_assoc, ← Ring.add_assoc (finSum (fun i : Fin n => g i.castSucc)),
        Ring.add_comm (finSum (fun i : Fin n => g i.castSucc)) (f (Fin.last n)),
        Ring.add_assoc, ← Ring.add_assoc]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    Ring.mul c (finSum f) = finSum (fun i => Ring.mul c (f i)) := by
  induction n with
  | zero =>
    simp only [finSum, mul_zero]
  | succ n ih =>
    simp only [finSum, Ring.left_distrib, ih]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    Ring.mul (finSum f) c = finSum (fun i => Ring.mul (f i) c) := by
  induction n with
  | zero =>
    simp only [finSum, zero_mul]
  | succ n ih =>
    simp only [finSum, Ring.right_distrib, ih]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i : Fin m => finSum (fun j : Fin n => f i j)) =
    finSum (fun j : Fin n => finSum (fun i : Fin m => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

end RingLemmas

/-- Concrete `Ring Int` instance demonstrating `Ring` is inhabited. -/
instance : Ring Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-! ## 2. Dense Matrices over Any Ring & Associativity -/

/-- Dense `m × n` matrix over an arbitrary ring `R`. -/
abbrev Mat (R : Type u) (m n : Nat) := Fin m → Fin n → R

/-- Standard matrix multiplication `(A * B)_{i, j} = ∑_{t : Fin k} A_{i, t} * B_{t, j}`. -/
def matMul {R : Type u} [Ring R] {m k n : Nat} (A : Mat R m k) (B : Mat R k n) : Mat R m n :=
  fun i j => finSum (fun t : Fin k => Ring.mul (A i t) (B t j))

/-- Theorem 1a: Matrix multiplication over ANY ring `R` is strictly associative. -/
theorem matMul_assoc {R : Type u} [Ring R] {m k p n : Nat}
    (A : Mat R m k) (B : Mat R k p) (C : Mat R p n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc
    finSum (fun s : Fin p => Ring.mul (finSum (fun t : Fin k => Ring.mul (A i t) (B t s))) (C s j))
      = finSum (fun s : Fin p => finSum (fun t : Fin k => Ring.mul (Ring.mul (A i t) (B t s)) (C s j))) := by
        apply finSum_congr
        intro s
        exact finSum_mul_right (fun t => Ring.mul (A i t) (B t s)) (C s j)
    _ = finSum (fun t : Fin k => finSum (fun s : Fin p => Ring.mul (Ring.mul (A i t) (B t s)) (C s j))) := by
        exact finSum_comm (fun s t => Ring.mul (Ring.mul (A i t) (B t s)) (C s j))
    _ = finSum (fun t : Fin k => finSum (fun s : Fin p => Ring.mul (A i t) (Ring.mul (B t s) (C s j)))) := by
        apply finSum_congr
        intro t
        apply finSum_congr
        intro s
        exact Ring.mul_assoc (A i t) (B t s) (C s j)
    _ = finSum (fun t : Fin k => Ring.mul (A i t) (finSum (fun s : Fin p => Ring.mul (B t s) (C s j)))) := by
        apply finSum_congr
        intro t
        exact (finSum_mul_left (A i t) (fun s => Ring.mul (B t s) (C s j))).symm

/-! ## 3. Binary Parenthesization Trees & Associative Product Invariance -/

/-- Valid binary parenthesization tree over the matrix slice `[i .. j]` (inclusive). -/
inductive ParenTree : Nat → Nat → Type where
  | leaf (i : Nat) : ParenTree i i
  | node {i k j : Nat} (left : ParenTree i k) (right : ParenTree (k + 1) j) : ParenTree i j

/-- Every valid parenthesization tree over `[i .. j]` satisfies `i ≤ j`. -/
theorem ParenTree.le : {i j : Nat} → ParenTree i j → i ≤ j
  | _, _, .leaf i => Nat.le_refl i
  | _, _, .node l r => Nat.le_trans l.le (Nat.le_trans (Nat.le_succ _) r.le)

/-- Evaluate a parenthesization tree over a matrix chain `M` with dimensions `d`. -/
def evalTree {R : Type u} [Ring R] {d : Nat → Nat}
    (M : (idx : Nat) → Mat R (d idx) (d (idx + 1))) :
    {i j : Nat} → ParenTree i j → Mat R (d i) (d (j + 1))
  | _, _, .leaf i => M i
  | _, _, .node l r => matMul (evalTree M l) (evalTree M r)

/-- Canonical left-associated product of matrices `M i * M (i+1) * ... * M j`. -/
def evalLeft {R : Type u} [Ring R] {d : Nat → Nat}
    (M : (idx : Nat) → Mat R (d idx) (d (idx + 1))) (i : Nat) :
    (j : Nat) → i ≤ j → Mat R (d i) (d (j + 1))
  | 0, h =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    hi ▸ M 0
  | j + 1, h =>
    if hEq : i = j + 1 then
      hEq ▸ M (j + 1)
    else
      have hle : i ≤ j := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hEq)
      matMul (evalLeft M i j hle) (M (j + 1))

theorem evalLeft_self {R : Type u} [Ring R] {d : Nat → Nat}
    (M : (idx : Nat) → Mat R (d idx) (d (idx + 1))) (i : Nat) (h : i ≤ i) :
    evalLeft M i i h = M i := by
  cases i with
  | zero => rfl
  | succ i => simp [evalLeft]

theorem evalLeft_step {R : Type u} [Ring R] {d : Nat → Nat}
    (M : (idx : Nat) → Mat R (d idx) (d (idx + 1))) {i j : Nat} (h : i ≤ j) :
    evalLeft M i (j + 1) (Nat.le_succ_of_le h) = matMul (evalLeft M i j h) (M (j + 1)) := by
  have hne : i ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [evalLeft, hne]

theorem evalLeft_split {R : Type u} [Ring R] {d : Nat → Nat}
    (M : (idx : Nat) → Mat R (d idx) (d (idx + 1))) {i k j : Nat}
    (hik : i ≤ k) (hkj : k + 1 ≤ j) :
    matMul (evalLeft M i k hik) (evalLeft M (k + 1) j hkj) =
    evalLeft M i j (Nat.le_trans hik (Nat.le_trans (Nat.le_succ k) hkj)) := by
  induction j with
  | zero => exact absurd hkj (Nat.not_succ_le_zero k)
  | succ j ih =>
    by_cases hEq : k + 1 = j + 1
    · have hkj_eq : k = j := Nat.succ.inj hEq
      subst hkj_eq
      rw [evalLeft_self M (k + 1) hkj]
      exact (evalLeft_step M hik).symm
    · have hle : k + 1 ≤ j := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hkj hEq)
      have hij : i ≤ j := Nat.le_trans hik (Nat.le_trans (Nat.le_succ k) hle)
      rw [evalLeft_step M hle, ← matMul_assoc, ih hle, ← evalLeft_step M hij]

/-- Theorem 1b: Every valid binary parenthesization tree evaluates to the canonical left-associated product. -/
theorem evalTree_eq_evalLeft {R : Type u} [Ring R] {d : Nat → Nat}
    (M : (idx : Nat) → Mat R (d idx) (d (idx + 1))) {i j : Nat} (t : ParenTree i j) :
    evalTree M t = evalLeft M i j t.le := by
  induction t with
  | leaf i =>
    exact (evalLeft_self M i (Nat.le_refl i)).symm
  | node l r ihl ihr =>
    simp only [evalTree, ihl, ihr]
    exact evalLeft_split M l.le r.le

/-- Theorem 1 (Master Pillar 1): Any two valid binary parenthesizations of `[i .. j]` produce identical matrices over ANY ring `R`. -/
theorem paren_assoc_invariance {R : Type u} [Ring R] {d : Nat → Nat}
    (M : (idx : Nat) → Mat R (d idx) (d (idx + 1))) {i j : Nat}
    (t₁ t₂ : ParenTree i j) :
    evalTree M t₁ = evalTree M t₂ := by
  rw [evalTree_eq_evalLeft M t₁, evalTree_eq_evalLeft M t₂]

/-! ## 4. Scalar Multiplication Cost & Exact O(n^3) DP Recurrence Optimality -/

/-- Exact scalar multiplication cost of a binary parenthesization tree for dimension sequence `d`. -/
def treeCost (d : Nat → Nat) : {i j : Nat} → ParenTree i j → Nat
  | _, _, .leaf _ => 0
  | i, j, .node (k := k) l r =>
    treeCost d l + treeCost d r + d i * d (k + 1) * d (j + 1)

/-- Minimum of `f k` over the nonempty integer interval `k ∈ [lo, lo + n]`. -/
def minRange (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => f lo
  | n + 1 => Nat.min (minRange f lo n) (f (lo + n + 1))

/-- Argmin index `k* ∈ [lo, lo + n]` achieving `minRange f lo n`. -/
def argMinRange (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => lo
  | n + 1 =>
    let prev := argMinRange f lo n
    if f (lo + n + 1) < f prev then lo + n + 1 else prev

theorem minRange_le (f : Nat → Nat) (lo n k : Nat) (h1 : lo ≤ k) (h2 : k ≤ lo + n) :
    minRange f lo n ≤ f k := by
  induction n with
  | zero =>
    have hk : k = lo := Nat.le_antisymm h2 h1
    subst hk
    exact Nat.le_refl _
  | succ n ih =>
    simp only [minRange]
    by_cases hEq : k = lo + n + 1
    · subst hEq
      exact Nat.min_le_right _ _
    · have hk' : k ≤ lo + n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 hEq)
      exact Nat.le_trans (Nat.min_le_left _ _) (ih hk')

theorem le_minRange (f : Nat → Nat) (lo n x : Nat)
    (h : ∀ k, lo ≤ k → k ≤ lo + n → x ≤ f k) :
    x ≤ minRange f lo n := by
  induction n with
  | zero =>
    exact h lo (Nat.le_refl lo) (Nat.le_refl lo)
  | succ n ih =>
    simp only [minRange]
    exact Nat.le_min.mpr ⟨ih (fun k h1 h2 => h k h1 (Nat.le_succ_of_le h2)),
      h (lo + n + 1) (Nat.le_add_right lo (n + 1)) (Nat.le_refl _)⟩

theorem minRange_congr {f g : Nat → Nat} (lo n : Nat)
    (h : ∀ k, lo ≤ k → k ≤ lo + n → f k = g k) :
    minRange f lo n = minRange g lo n := by
  induction n with
  | zero =>
    exact h lo (Nat.le_refl lo) (Nat.le_refl lo)
  | succ n ih =>
    simp only [minRange]
    rw [ih (fun k h1 h2 => h k h1 (Nat.le_succ_of_le h2)),
        h (lo + n + 1) (Nat.le_add_right lo (n + 1)) (Nat.le_refl _)]

theorem argMinRange_bounds (f : Nat → Nat) (lo n : Nat) :
    lo ≤ argMinRange f lo n ∧ argMinRange f lo n ≤ lo + n := by
  induction n with
  | zero =>
    exact ⟨Nat.le_refl lo, Nat.le_refl lo⟩
  | succ n ih =>
    simp only [argMinRange]
    split
    · exact ⟨Nat.le_add_right lo (n + 1), Nat.le_refl _⟩
    · exact ⟨ih.1, Nat.le_succ_of_le ih.2⟩

theorem apply_argMinRange_eq_minRange (f : Nat → Nat) (lo n : Nat) :
    f (argMinRange f lo n) = minRange f lo n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [argMinRange, minRange]
    split
    · rename_i hlt
      rw [ih] at hlt
      exact (Nat.min_eq_right (Nat.le_of_lt hlt)).symm
    · rename_i hnot
      rw [ih] at hnot ⊢
      have hle : minRange f lo n ≤ f (lo + n + 1) := Nat.le_of_not_lt hnot
      exact (Nat.min_eq_left hle).symm

/-- Inner loop evaluating the DP split recurrence for span `span + 1` over offsets `0 .. m`. -/
def dpSplitLoop (d : Nat → Nat) (i span : Nat)
    (dpPrev : (idx : Nat) → (s : Nat) → s ≤ span → Nat) : (m : Nat) → m ≤ span → Nat
  | 0, _ =>
    dpPrev i 0 (Nat.zero_le _) + dpPrev (i + 1) span (Nat.le_refl _) +
    d i * d (i + 1) * d (i + span + 2)
  | m + 1, hm =>
    let prev := dpSplitLoop d i span dpPrev m (Nat.le_of_succ_le hm)
    let cur :=
      dpPrev i (m + 1) hm + dpPrev (i + m + 2) (span - (m + 1)) (Nat.sub_le _ _) +
      d i * d (i + m + 2) * d (i + span + 2)
    Nat.min prev cur

/-- DP table indexed by start index `i` and span `s = j - i`. -/
def dpSpan (d : Nat → Nat) (i : Nat) : (span : Nat) → Nat
  | 0 => 0
  | span + 1 =>
    dpSplitLoop d i span (fun idx s _ => dpSpan d idx s) span (Nat.le_refl span)

/-- Canonical DP table `dp d i j` for matrix slice `[i .. j]`. -/
def dp (d : Nat → Nat) (i j : Nat) : Nat :=
  if i ≤ j then dpSpan d i (j - i) else 0

theorem dp_self (d : Nat → Nat) (i : Nat) : dp d i i = 0 := by
  simp [dp, dpSpan]

theorem dp_of_le (d : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    dp d i j = dpSpan d i (j - i) := by
  simp [dp, h]

private theorem dpSplitLoop_eq_minRange (d : Nat → Nat) (i span : Nat) (m : Nat) (hm : m ≤ span) :
    dpSplitLoop d i span (fun idx s _ => dpSpan d idx s) m hm =
    minRange (fun k => dp d i k + dp d (k + 1) (i + span + 1) + d i * d (k + 1) * d (i + span + 2)) i m := by
  induction m with
  | zero =>
    simp only [dpSplitLoop, minRange]
    have h1 : dp d i i = dpSpan d i 0 := by simp [dp]
    have h2 : dp d (i + 1) (i + span + 1) = dpSpan d (i + 1) span := by
      have hle : i + 1 ≤ i + span + 1 := by omega
      rw [dp_of_le d hle]
      have hsub : i + span + 1 - (i + 1) = span := by omega
      rw [hsub]
    rw [h1, h2]
  | succ m ih =>
    simp only [dpSplitLoop, minRange]
    rw [ih (Nat.le_of_succ_le hm)]
    have h1 : dp d i (i + m + 1) = dpSpan d i (m + 1) := by
      have hle : i ≤ i + m + 1 := by omega
      rw [dp_of_le d hle]
      have hsub : i + m + 1 - i = m + 1 := by omega
      rw [hsub]
    have h2 : dp d (i + m + 2) (i + span + 1) = dpSpan d (i + m + 2) (span - (m + 1)) := by
      have hle : i + m + 2 ≤ i + span + 1 := by omega
      rw [dp_of_le d hle]
      have hsub : i + span + 1 - (i + m + 2) = span - (m + 1) := by omega
      rw [hsub]
    have hidx : i + m + 1 + 1 = i + m + 2 := by omega
    rw [h1, hidx, h2]

/-- Theorem 2a: Exact DP recurrence equation `dp[i][j] = min_{i <= k < j} (dp[i][k] + dp[k+1][j] + d_i * d_{k+1} * d_{j+1})`. -/
theorem dp_recurrence (d : Nat → Nat) {i j : Nat} (hlt : i < j) :
    dp d i j =
    minRange (fun k => dp d i k + dp d (k + 1) j + d i * d (k + 1) * d (j + 1)) i (j - i - 1) := by
  have hle : i ≤ j := Nat.le_of_lt hlt
  rw [dp_of_le d hle]
  have hspan : j - i = (j - i - 1) + 1 := by omega
  rw [hspan]
  simp only [dpSpan]
  rw [dpSplitLoop_eq_minRange d i (j - i - 1) (j - i - 1) (Nat.le_refl _)]
  have hj1 : i + (j - i - 1) + 1 = j := by omega
  have hj2 : i + (j - i - 1) + 2 = j + 1 := by omega
  rw [hj1, hj2, Nat.add_sub_cancel]

/-- Theorem 2b: Every valid split `i ≤ k < j` upper-bounds `dp d i j`. -/
theorem dp_le_split (d : Nat → Nat) {i k j : Nat} (hik : i ≤ k) (hkj : k < j) :
    dp d i j ≤ dp d i k + dp d (k + 1) j + d i * d (k + 1) * d (j + 1) := by
  have hlt : i < j := Nat.lt_of_le_of_lt hik hkj
  rw [dp_recurrence d hlt]
  have hk_hi : k ≤ i + (j - i - 1) := by omega
  exact minRange_le (fun m => dp d i m + dp d (m + 1) j + d i * d (m + 1) * d (j + 1))
    i (j - i - 1) k hik hk_hi

/-- Theorem 2c (Global Lower Bound): `dp d i j` is `≤ treeCost d t` for EVERY valid binary parenthesization tree `t`. -/
theorem dp_le_treeCost (d : Nat → Nat) {i j : Nat} (t : ParenTree i j) :
    dp d i j ≤ treeCost d t := by
  induction t with
  | leaf i =>
    simp [dp_self, treeCost]
  | @node i k j l r ihl ihr =>
    simp only [treeCost]
    have hsplit := dp_le_split d l.le r.le
    omega

/-- Constructive optimal parenthesization tree built from the DP argmin splits. -/
def optTree (d : Nat → Nat) (i j : Nat) (h : i ≤ j) : ParenTree i j :=
  if hlt : i < j then
    let splitFn := fun k => dp d i k + dp d (k + 1) j + d i * d (k + 1) * d (j + 1)
    let k := argMinRange splitFn i (j - i - 1)
    have hbounds := argMinRange_bounds splitFn i (j - i - 1)
    have hik : i ≤ k := hbounds.1
    have hkj : k + 1 ≤ j := by omega
    have _ : k - i < j - i := by omega
    have _ : j - (k + 1) < j - i := by omega
    ParenTree.node (optTree d i k hik) (optTree d (k + 1) j hkj)
  else
    have hEq : i = j := Nat.le_antisymm h (Nat.le_of_not_lt hlt)
    hEq ▸ ParenTree.leaf i
termination_by j - i

/-- Theorem 2d (Achievability): The constructed `optTree` attains cost exactly `dp d i j`. -/
theorem treeCost_optTree (d : Nat → Nat) (i j : Nat) (h : i ≤ j) :
    treeCost d (optTree d i j h) = dp d i j := by
  unfold optTree
  split
  · rename_i hlt
    let splitFn := fun k => dp d i k + dp d (k + 1) j + d i * d (k + 1) * d (j + 1)
    let k := argMinRange splitFn i (j - i - 1)
    have hbounds := argMinRange_bounds splitFn i (j - i - 1)
    have hik : i ≤ k := hbounds.1
    have hkj : k + 1 ≤ j := by omega
    have _ : k - i < j - i := by omega
    have _ : j - (k + 1) < j - i := by omega
    simp only [treeCost]
    rw [treeCost_optTree d i k hik, treeCost_optTree d (k + 1) j hkj]
    rw [dp_recurrence d hlt]
    exact apply_argMinRange_eq_minRange splitFn i (j - i - 1)
  · rename_i hnot
    have hEq : i = j := Nat.le_antisymm h (Nat.le_of_not_lt hnot)
    subst hEq
    simp [treeCost, dp_self]
termination_by j - i

/-- Theorem 2 (Master Pillar 2): `optTree` achieves the exact DP recurrence value and global minimum cost over ALL valid binary parenthesization trees. -/
theorem dp_global_optimal (d : Nat → Nat) (i j : Nat) (h : i ≤ j) :
    treeCost d (optTree d i j h) = dp d i j ∧
    ∀ t : ParenTree i j, dp d i j ≤ treeCost d t ∧ treeCost d (optTree d i j h) ≤ treeCost d t := by
  have hcost := treeCost_optTree d i j h
  refine ⟨hcost, fun t => ?_⟩
  have hle := dp_le_treeCost d t
  exact ⟨hle, hcost.symm ▸ hle⟩

/-! ## 5. Chunk-50 Linearization Soundness & Strictly O(N) Planning Work -/

/-- Maximum run length planned by full `O(L^3)` DP before linear chunking kicks in. -/
def CHUNK_CAP : Nat := 50

/-- Exact integer ceiling `ceil(N / 50)` for `N : Nat`. -/
def ceilDiv50 (N : Nat) : Nat := (N + 49) / 50

theorem ceilDiv50_zero : ceilDiv50 0 = 0 := by
  decide

theorem ceilDiv50_of_pos_le_50 {N : Nat} (hpos : 0 < N) (hle : N ≤ 50) :
    ceilDiv50 N = 1 := by
  simp only [ceilDiv50]
  omega

theorem ceilDiv50_sub_50 {N : Nat} (hgt : 50 < N) :
    ceilDiv50 N = 1 + ceilDiv50 (N - 50) := by
  simp only [ceilDiv50]
  omega

theorem mul_50_ceilDiv50_le (N : Nat) : 50 * ceilDiv50 N ≤ N + 49 := by
  simp only [ceilDiv50]
  omega

/-- Exact number of inner-loop DP split evaluations for a chain of `L` matrices:
    `∑_{s=1}^{L-1} (L - s) * s = L * (L - 1) * (L + 1) / 6`. -/
def dpExactOps : Nat → Nat
  | 0 => 0
  | L + 1 => dpExactOps L + L * (L + 1) / 2

private theorem two_mul_tri_div_two (L : Nat) : 2 * (L * (L + 1) / 2) = L * (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hstep : (L + 1) * (L + 1 + 1) = L * (L + 1) + 2 * (L + 1) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    rw [hstep]
    omega

/-- Exact cubic closed form: `6 * dpExactOps (L + 1) = L * (L + 1) * (L + 2)`. -/
theorem dpExactOps_closed_form (L : Nat) :
    6 * dpExactOps (L + 1) = L * (L + 1) * (L + 2) := by
  induction L with
  | zero => simp [dpExactOps]
  | succ L ih =>
    rw [dpExactOps]
    have htri := two_mul_tri_div_two (L + 1)
    have hmul : 6 * ((L + 1) * (L + 1 + 1) / 2) = 3 * ((L + 1) * (L + 2)) := by
      have : 6 * ((L + 1) * (L + 1 + 1) / 2) = 3 * (2 * ((L + 1) * (L + 1 + 1) / 2)) := by omega
      rw [this, htri]
    rw [Nat.mul_add, ih, hmul]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    omega

theorem dpExactOps_le_cube (L : Nat) : dpExactOps L ≤ L ^ 3 := by
  induction L with
  | zero => simp [dpExactOps]
  | succ L ih =>
    simp only [dpExactOps]
    have htri : L * (L + 1) / 2 ≤ L * (L + 1) := Nat.div_le_self _ 2
    have h1 : (L + 1) ^ 3 = L ^ 3 + 3 * (L * L) + 3 * L + 1 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.mul_add, Nat.add_mul]
      omega
    have h2 : L * (L + 1) = L * L + L := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Worst-case cubic DP planning work for chunk-50 linearization on a chain of `N` matrices. -/
def chunkedPlanWork (N : Nat) : Nat :=
  if h : N ≤ CHUNK_CAP then
    N ^ 3
  else
    have _ : N - CHUNK_CAP < N := by simp [CHUNK_CAP] at h ⊢; omega
    CHUNK_CAP ^ 3 + chunkedPlanWork (N - CHUNK_CAP)
termination_by N

/-- Exact DP split-evaluation count for chunk-50 linearization on a chain of `N` matrices. -/
def chunkedPlanExactOps (N : Nat) : Nat :=
  if h : N ≤ CHUNK_CAP then
    dpExactOps N
  else
    have _ : N - CHUNK_CAP < N := by simp [CHUNK_CAP] at h ⊢; omega
    dpExactOps CHUNK_CAP + chunkedPlanExactOps (N - CHUNK_CAP)
termination_by N

/-- Theorem 3a: Exact split evaluations are always bounded by `chunkedPlanWork N`. -/
theorem chunkedPlanExactOps_le_work (N : Nat) :
    chunkedPlanExactOps N ≤ chunkedPlanWork N := by
  unfold chunkedPlanExactOps chunkedPlanWork
  split
  · exact dpExactOps_le_cube N
  · rename_i hnot
    have hgt : 50 < N := Nat.lt_of_not_le hnot
    have _ : N - CHUNK_CAP < N := by simp [CHUNK_CAP]; omega
    have h1 := dpExactOps_le_cube CHUNK_CAP
    have h2 := chunkedPlanExactOps_le_work (N - CHUNK_CAP)
    exact Nat.add_le_add h1 h2
termination_by N

/-- Theorem 3b (Exact Ceiling Bound): Chunk-50 planning work is `<= 50^3 * ceil(N / 50)` for ALL `N`. -/
theorem chunkedPlanWork_le_50_cube_mul_ceil (N : Nat) :
    chunkedPlanWork N ≤ 50 ^ 3 * ceilDiv50 N := by
  unfold chunkedPlanWork
  split
  · rename_i hle
    cases N with
    | zero =>
      simp [ceilDiv50_zero]
    | succ m =>
      have hpos : 0 < m + 1 := Nat.succ_pos m
      have hle50 : m + 1 ≤ 50 := hle
      rw [ceilDiv50_of_pos_le_50 hpos hle50, Nat.mul_one]
      exact Nat.pow_le_pow_left hle50 3
  · rename_i hnot
    have hgt : 50 < N := Nat.lt_of_not_le hnot
    have _ : N - CHUNK_CAP < N := by simp [CHUNK_CAP]; omega
    have ih := chunkedPlanWork_le_50_cube_mul_ceil (N - CHUNK_CAP)
    have hceil := ceilDiv50_sub_50 hgt
    simp only [CHUNK_CAP] at ih ⊢
    rw [hceil, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left ih (50 ^ 3)
termination_by N

/-- Theorem 3c (Strict Linear `O(N)` Bound): `chunkedPlanWork N ≤ 2500 * N + 122500` for ALL `N`. -/
theorem chunkedPlanWork_linear_O_N (N : Nat) :
    chunkedPlanWork N ≤ 2500 * N + 122500 := by
  have h1 := chunkedPlanWork_le_50_cube_mul_ceil N
  have h2 := mul_50_ceilDiv50_le N
  have h3 : 50 ^ 3 * ceilDiv50 N = 2500 * (50 * ceilDiv50 N) := by
    have : 50 ^ 3 = 2500 * 50 := by decide
    rw [this, Nat.mul_assoc]
  rw [h3] at h1
  have h4 : 2500 * (50 * ceilDiv50 N) ≤ 2500 * (N + 49) := Nat.mul_le_mul_left 2500 h2
  have h5 : 2500 * (N + 49) = 2500 * N + 122500 := by omega
  omega

/-- Chunk-50 planner: uses global optimal DP on runs of length `≤ 50` and chains
    contiguous 50-matrix runs for `N > 50`. -/
def chunkedPlan (d : Nat → Nat) (i j : Nat) (h : i ≤ j) : ParenTree i j :=
  if hsmall : j - i < CHUNK_CAP then
    optTree d i j h
  else
    have hge : CHUNK_CAP ≤ j - i := Nat.le_of_not_lt hsmall
    have hchunk : i ≤ i + (CHUNK_CAP - 1) := Nat.le_add_right _ _
    have hrest : i + CHUNK_CAP ≤ j := by simp [CHUNK_CAP] at hge ⊢; omega
    have _ : j - (i + CHUNK_CAP) < j - i := by simp [CHUNK_CAP] at hge ⊢; omega
    have hjoin : i + (CHUNK_CAP - 1) + 1 = i + CHUNK_CAP := by simp [CHUNK_CAP]
    ParenTree.node (optTree d i (i + (CHUNK_CAP - 1)) hchunk)
      (hjoin ▸ chunkedPlan d (i + CHUNK_CAP) j hrest)
termination_by j - i

/-- Theorem 3d (Exact Product Semantics Preservation): `chunkedPlan` evaluates to the exact same
    matrix product over ANY ring `R` as canonical left-associated multiplication. -/
theorem chunkedPlan_eval_sound {R : Type u} [Ring R] {d : Nat → Nat}
    (M : (idx : Nat) → Mat R (d idx) (d (idx + 1))) (i j : Nat) (h : i ≤ j) :
    evalTree M (chunkedPlan d i j h) = evalLeft M i j h := by
  exact evalTree_eq_evalLeft M (chunkedPlan d i j h)

/-- Theorem 3e: `chunkedPlan` agrees identically with EVERY valid parenthesization over ANY ring `R`. -/
theorem chunkedPlan_eval_eq_any_tree {R : Type u} [Ring R] {d : Nat → Nat}
    (M : (idx : Nat) → Mat R (d idx) (d (idx + 1))) {i j : Nat} (h : i ≤ j)
    (t : ParenTree i j) :
    evalTree M (chunkedPlan d i j h) = evalTree M t := by
  exact paren_assoc_invariance M (chunkedPlan d i j h) t

/-- Theorem 3f: For chains of length `N = j - i + 1 ≤ 50`, `chunkedPlan` is globally optimal. -/
theorem chunkedPlan_optimal_le_50 (d : Nat → Nat) {i j : Nat} (h : i ≤ j)
    (h50 : j - i + 1 ≤ CHUNK_CAP) (t : ParenTree i j) :
    treeCost d (chunkedPlan d i j h) ≤ treeCost d t := by
  have hsmall : j - i < CHUNK_CAP := by omega
  unfold chunkedPlan
  simp only [hsmall, ↓reduceDIte]
  exact (dp_global_optimal d i j h).2 t |>.2

/-! ## 6. Negative Controls (Anti-Vacuity Witnesses) -/

/-- Helper dimension sequence `[50, 5, 100, 10]` for 3 matrices:
    `A₀ : 50×5`, `A₁ : 5×100`, `A₂ : 100×10`. -/
def exDims : Nat → Nat
  | 0 => 50
  | 1 => 5
  | 2 => 100
  | _ => 10

/-- Negative Control 1: Naive left-association `((A₀ * A₁) * A₂)` costs `75000`,
    strictly worse than optimal DP cost `7500`. -/
theorem neg_ctrl_left_assoc_suboptimal :
    let leftTree : ParenTree 0 2 :=
      ParenTree.node (ParenTree.node (ParenTree.leaf 0) (ParenTree.leaf 1)) (ParenTree.leaf 2)
    dp exDims 0 2 = 7500 ∧ treeCost exDims leftTree = 75000 ∧
    dp exDims 0 2 < treeCost exDims leftTree := by
  have hdp : dp exDims 0 2 = 7500 := by
    simp [dp, dpSpan, dpSplitLoop, exDims]
  have hlt : treeCost exDims
      (ParenTree.node (ParenTree.node (ParenTree.leaf 0) (ParenTree.leaf 1)) (ParenTree.leaf 2)) = 75000 := by
    simp [treeCost, exDims]
  exact ⟨hdp, hlt, by omega⟩

/-- Negative Control 2: Unchunked cubic DP on `N = 200` (`200^3 = 8,000,000` and exact ops `1,333,300`)
    strictly exceeds the chunk-50 linear budget `50^3 * ceil(200 / 50) = 500,000`. -/
theorem neg_ctrl_unchunked_exceeds_chunk50_budget :
    chunkedPlanWork 200 = 500000 ∧
    50 ^ 3 * ceilDiv50 200 = 500000 ∧
    50 ^ 3 * ceilDiv50 200 < dpExactOps 200 ∧
    50 ^ 3 * ceilDiv50 200 < 200 ^ 3 := by
  have hwork : chunkedPlanWork 200 = 500000 := by
    unfold chunkedPlanWork; simp [CHUNK_CAP]
    unfold chunkedPlanWork; simp [CHUNK_CAP]
    unfold chunkedPlanWork; simp [CHUNK_CAP]
    unfold chunkedPlanWork; simp [CHUNK_CAP]
  have hceil : 50 ^ 3 * ceilDiv50 200 = 500000 := by decide
  have hops : 50 ^ 3 * ceilDiv50 200 < dpExactOps 200 := by
    have hcf := dpExactOps_closed_form 199
    have h200 : (199 : Nat) + 1 = 200 := rfl
    have hrhs : 199 * (199 + 1) * (199 + 2) = 7999800 := rfl
    rw [hrhs, h200] at hcf
    rw [hceil]
    omega
  have hcube : 50 ^ 3 * ceilDiv50 200 < 200 ^ 3 := by decide
  exact ⟨hwork, hceil, hops, hcube⟩

/-! ## 7. Master Zero-Trust Soundness Theorem -/

/-- Master Theorem (`matrix_chain_dp50_master_sound`):
    Jointly certifies all three requirements of Req #20:
    1. Associative parenthesization invariance over ANY ring `R`.
    2. Global optimality of the exact `O(n^3)` DP recurrence and constructive `optTree`
       across ALL valid binary parenthesization trees.
    3. Chunk-50 linearization strictly achieves `O(N)` planning work
       (`chunkedPlanExactOps N ≤ chunkedPlanWork N ≤ 50^3 * ceil(N/50) ≤ 2500*N + 122500`),
       retains exact global optimality for `N ≤ 50`, and preserves exact matrix products
       over ANY ring `R` for all `N`. -/
theorem matrix_chain_dp50_master_sound
    {R : Type u} [Ring R] {d : Nat → Nat}
    (M : (idx : Nat) → Mat R (d idx) (d (idx + 1)))
    (i j : Nat) (h : i ≤ j) (N : Nat) :
    (∀ t₁ t₂ : ParenTree i j, evalTree M t₁ = evalTree M t₂) ∧
    (treeCost d (optTree d i j h) = dp d i j ∧
     ∀ t : ParenTree i j, dp d i j ≤ treeCost d t ∧ treeCost d (optTree d i j h) ≤ treeCost d t) ∧
    (chunkedPlanExactOps N ≤ chunkedPlanWork N ∧
     chunkedPlanWork N ≤ 50 ^ 3 * ceilDiv50 N ∧
     chunkedPlanWork N ≤ 2500 * N + 122500) ∧
    (evalTree M (chunkedPlan d i j h) = evalLeft M i j h) ∧
    (j - i + 1 ≤ CHUNK_CAP → ∀ t : ParenTree i j, treeCost d (chunkedPlan d i j h) ≤ treeCost d t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun t₁ t₂ => paren_assoc_invariance M t₁ t₂
  · exact dp_global_optimal d i j h
  · exact ⟨chunkedPlanExactOps_le_work N, chunkedPlanWork_le_50_cube_mul_ceil N,
           chunkedPlanWork_linear_O_N N⟩
  · exact chunkedPlan_eval_sound M i j h
  · exact fun h50 t => chunkedPlan_optimal_le_50 d h h50 t

end ZedVerify.MatrixChain50ChunkDpOptimalSound

#print axioms ZedVerify.MatrixChain50ChunkDpOptimalSound.matrix_chain_dp50_master_sound
