/-
  Wave 71 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptMatrixChainDpChunk50LinearSound.lean

  Formalizes and machine-proves the soundness of O(n^3) matrix-chain
  parenthesization dynamic programming and K = 50 hierarchical chunking
  (mirroring `zed/lib/linalg/matrix_chain_dp.zed` and
  `zed/lib/linalg/matrix_chain_dp_plan.zed`):
    1. Concrete matrix multiplication over any semiring is associative
       (`matMul_assoc`) via finite-sum linearity and Fubini swap.
    2. Every valid parenthesization tree over a conformable matrix chain
       executes exactly `n - 1` matrix multiplications (`treeMulNodes_eq_span`)
       and evaluates identically to left-to-right multiplication
       (`evalTree_eq_evalLeftToRight`, `evalTree_assoc_equiv`).
    3. The exact O(n^3) DP parenthesization (`dpTree`) achieves minimum scalar
       multiplication cost over all valid parenthesizations
       (`dpTree_cost_optimal`), with exact cubic inner-split count
       `6 * dpWork n = n * (n - 1) * (n + 1)` (`dpWork_cubic_identity`).
    4. Hierarchical chunking at `CHUNK_LIMIT = 50` (`hierChunkedDpTree`,
       `hierChunkedDpWork`) preserves exact associative product equivalence
       for arbitrary chain lengths (`hierChunkedDpTree_semantic_equiv`),
       achieves exact global cost optimality whenever `n <= 50`
       (`hierChunkedDpTree_optimal_when_le_chunk_limit`), guarantees every
       chunk has width in `1..=K` and every pass strictly shrinks `m > 1`
       (`numChunks_lt_of_ge_two`), and satisfies the exact telescoping O(n)
       planning-work bound `6 * hierChunkedDpWork K hK n <= K * (K + 1) * (n - 1)`
       (`hierChunkedDpWork_linear_general`), specializing at `K = 50` to
       `hierChunkedDpWork CHUNK_LIMIT _ n <= 425 * (n - 1)`
       (`hierChunkedDpWork_chunk50_linear`).
    5. Concrete positive witnesses (CLRS 6-matrix benchmark and n = 500
       chunked vs. unchunked work speedup) and 5 fail-closed negative-control
       theorems proving each precondition (scalar associativity,
       distributivity, `K >= 2` progress, chunking for O(n) work, and the
       `n <= 50` global optimality boundary) is necessary.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptMatrixChainDpChunk50LinearSound.lean
-/

namespace ZedVerify.OptMatrixChainDpChunk50LinearSound

/-! ## Section 1: Concrete Semiring & Matrix Multiplication Associativity -/

/-- Minimal algebraic structure required for exact associative matrix multiplication. -/
structure Semiring (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Standard integer semiring witness (matching Zed `int` matrix execution). -/
def intSemiring : Semiring Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  mul_assoc := Int.mul_assoc
  mul_zero := Int.mul_zero
  zero_mul := Int.zero_mul
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- Standard natural-number semiring witness. -/
def natSemiring : Semiring Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  mul_assoc := Nat.mul_assoc
  mul_zero := Nat.mul_zero
  zero_mul := Nat.zero_mul
  left_distrib := Nat.mul_add
  right_distrib := Nat.add_mul

/-- Concrete `r × c` matrix over `R`. -/
abbrev Matrix (R : Type) (r c : Nat) := Fin r → Fin c → R

/-- Finite sum `∑_{i < n} f i` over a semiring `S`. -/
def finSum {R : Type} (S : Semiring R) : (n : Nat) → (Fin n → R) → R
  | 0, _ => S.zero
  | n + 1, f => S.add (finSum S n (fun i => f i.castSucc)) (f (Fin.last n))

theorem finSum_congr {R : Type} (S : Semiring R) (n : Nat) (f g : Fin n → R)
    (h : ∀ i, f i = g i) : finSum S n f = finSum S n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

theorem finSum_zero {R : Type} (S : Semiring R) (n : Nat) :
    finSum S n (fun _ => S.zero) = S.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih, S.add_zero]

theorem finSum_add {R : Type} (S : Semiring R) (n : Nat) (f g : Fin n → R) :
    finSum S n (fun i => S.add (f i) (g i)) = S.add (finSum S n f) (finSum S n g) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (S.add_zero S.zero).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have h1 := S.add_assoc (finSum S n (fun i => f i.castSucc))
                           (finSum S n (fun i => g i.castSucc))
                           (S.add (f (Fin.last n)) (g (Fin.last n)))
    have h2 := S.add_assoc (finSum S n (fun i => g i.castSucc))
                           (f (Fin.last n)) (g (Fin.last n))
    have h3 := S.add_comm (finSum S n (fun i => g i.castSucc)) (f (Fin.last n))
    have h4 := S.add_assoc (f (Fin.last n))
                           (finSum S n (fun i => g i.castSucc)) (g (Fin.last n))
    have h5 := S.add_assoc (finSum S n (fun i => f i.castSucc))
                           (f (Fin.last n))
                           (S.add (finSum S n (fun i => g i.castSucc)) (g (Fin.last n)))
    rw [h1, ← h2, h3, h4, ← h5]

theorem finSum_mul_left {R : Type} (S : Semiring R) (n : Nat) (a : R) (f : Fin n → R) :
    S.mul a (finSum S n f) = finSum S n (fun i => S.mul a (f i)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact S.mul_zero a
  | succ n ih =>
    simp only [finSum]
    rw [S.left_distrib, ih]

theorem finSum_mul_right {R : Type} (S : Semiring R) (n : Nat) (f : Fin n → R) (b : R) :
    S.mul (finSum S n f) b = finSum S n (fun i => S.mul (f i) b) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact S.zero_mul b
  | succ n ih =>
    simp only [finSum]
    rw [S.right_distrib, ih]

theorem finSum_swap {R : Type} (S : Semiring R) (m n : Nat) (f : Fin m → Fin n → R) :
    finSum S m (fun i => finSum S n (fun j => f i j)) =
      finSum S n (fun j => finSum S m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero S n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    exact (finSum_add S n (fun j => finSum S m (fun i => f i.castSucc j))
                          (fun j => f (Fin.last m) j)).symm

/-- Concrete matrix multiplication `(A * B)_{i,k} = ∑_{j < q} A_{i,j} * B_{j,k}`. -/
def matMul {R : Type} (S : Semiring R) {p q r : Nat}
    (A : Matrix R p q) (B : Matrix R q r) : Matrix R p r :=
  fun i k => finSum S q (fun j => S.mul (A i j) (B j k))

/-- **Theorem 1 (Matrix Multiplication Associativity):**
    Over any semiring `S`, concrete matrix multiplication is strictly associative. -/
theorem matMul_assoc {R : Type} (S : Semiring R) {p q r s : Nat}
    (A : Matrix R p q) (B : Matrix R q r) (C : Matrix R r s) :
    matMul S (matMul S A B) C = matMul S A (matMul S B C) := by
  funext i l
  simp only [matMul]
  calc
    finSum S r (fun k => S.mul (finSum S q (fun j => S.mul (A i j) (B j k))) (C k l))
      = finSum S r (fun k => finSum S q (fun j => S.mul (S.mul (A i j) (B j k)) (C k l))) := by
        apply finSum_congr
        intro k
        exact finSum_mul_right S q (fun j => S.mul (A i j) (B j k)) (C k l)
    _ = finSum S q (fun j => finSum S r (fun k => S.mul (S.mul (A i j) (B j k)) (C k l))) := by
        exact finSum_swap S r q (fun k j => S.mul (S.mul (A i j) (B j k)) (C k l))
    _ = finSum S q (fun j => finSum S r (fun k => S.mul (A i j) (S.mul (B j k) (C k l)))) := by
        apply finSum_congr
        intro j
        apply finSum_congr
        intro k
        exact S.mul_assoc (A i j) (B j k) (C k l)
    _ = finSum S q (fun j => S.mul (A i j) (finSum S r (fun k => S.mul (B j k) (C k l)))) := by
        apply finSum_congr
        intro j
        exact (finSum_mul_left S r (A i j) (fun k => S.mul (B j k) (C k l))).symm

/-! ## Section 2: Matrix-Chain Parenthesization Trees & Associative Equivalence -/

/-- A binary parenthesization tree covering the half-open matrix range `[lo, hi)`.
    Leaf `i` denotes matrix `A_i` of shape `dims i × dims (i + 1)`.
    Node `lo mid hi` multiplies the subproduct `[lo, mid)` by `[mid, hi)`. -/
inductive ChainTree : Nat → Nat → Type where
  | leaf (i : Nat) : ChainTree i (i + 1)
  | node (lo mid hi : Nat) (h1 : lo < mid) (h2 : mid < hi)
      (l : ChainTree lo mid) (r : ChainTree mid hi) : ChainTree lo hi

/-- Every valid `ChainTree lo hi` covers a non-empty span `lo < hi`. -/
theorem ChainTree.lo_lt_hi {lo hi : Nat} (t : ChainTree lo hi) : lo < hi := by
  cases t with
  | leaf => exact Nat.lt_succ_self lo
  | node _ _ _ h1 h2 _ _ => exact Nat.lt_trans h1 h2

/-- Number of internal matrix-multiplication nodes in a parenthesization tree. -/
def treeMulNodes {lo hi : Nat} : ChainTree lo hi → Nat
  | .leaf _ => 0
  | .node _ _ _ _ _ l r => treeMulNodes l + treeMulNodes r + 1

/-- **Theorem 2 (Invariant Multiplication Count):**
    Every parenthesization of `hi - lo` matrices performs exactly `hi - lo - 1`
    matrix multiplications. -/
theorem treeMulNodes_eq_span {lo hi : Nat} (t : ChainTree lo hi) :
    treeMulNodes t + 1 = hi - lo := by
  induction t with
  | leaf idx => simp [treeMulNodes]
  | node lo mid hi h1 h2 l r ihl ihr =>
    simp only [treeMulNodes]
    omega

/-- Exact scalar multiplication cost of evaluating a parenthesization tree `t`
    given dimension function `dims` (where matrix `i` has shape `dims i × dims (i + 1)`). -/
def treeCost (dims : Nat → Nat) {lo hi : Nat} : ChainTree lo hi → Nat
  | .leaf _ => 0
  | .node lo mid hi _ _ l r =>
      treeCost dims l + treeCost dims r + dims lo * dims mid * dims hi

/-- GEMM FLOPs (`2 * mul_ops`, matching `MC_GEMM_FLOPS_PER_MAC = 2` in Zed). -/
def treeFlops (dims : Nat → Nat) {lo hi : Nat} (t : ChainTree lo hi) : Nat :=
  2 * treeCost dims t

/-- A conformable chain of matrices over `R` indexed by `dims`. -/
abbrev MatChain (R : Type) (dims : Nat → Nat) :=
  ∀ i : Nat, Matrix R (dims i) (dims (i + 1))

/-- Operational evaluation of a parenthesization tree `t` over a semiring `S`. -/
def evalTree {R : Type} (S : Semiring R) (dims : Nat → Nat) (chain : MatChain R dims)
    {lo hi : Nat} : ChainTree lo hi → Matrix R (dims lo) (dims hi)
  | .leaf idx => chain idx
  | .node _ _ _ _ _ l r => matMul S (evalTree S dims chain l) (evalTree S dims chain r)

/-- Canonical left-to-right multiplication of matrices `[lo, hi)` (where `lo < hi`). -/
def evalLeftToRight {R : Type} (S : Semiring R) (dims : Nat → Nat) (chain : MatChain R dims)
    (lo : Nat) : (hi : Nat) → (h : lo < hi) → Matrix R (dims lo) (dims hi)
  | 0, h => absurd h (Nat.not_lt_zero lo)
  | hi + 1, h =>
    if hlt : lo < hi then
      matMul S (evalLeftToRight S dims chain lo hi hlt) (chain hi)
    else
      have heq : lo = hi := by omega
      heq ▸ chain hi

/-- Left-to-right evaluation splits cleanly at any interior boundary `mid`. -/
theorem evalLeftToRight_split {R : Type} (S : Semiring R) (dims : Nat → Nat)
    (chain : MatChain R dims) (lo mid hi : Nat) (h1 : lo < mid) (h2 : mid < hi) :
    evalLeftToRight S dims chain lo hi (Nat.lt_trans h1 h2) =
      matMul S (evalLeftToRight S dims chain lo mid h1)
               (evalLeftToRight S dims chain mid hi h2) := by
  induction hi with
  | zero => exact absurd h2 (Nat.not_lt_zero mid)
  | succ k ih =>
    have hlt_lo : lo < k := by omega
    by_cases hmid : mid < k
    · simp only [evalLeftToRight, hlt_lo, hmid, ↓reduceDIte]
      rw [ih hmid, matMul_assoc]
    · have hmeq : mid = k := by omega
      subst hmeq
      simp only [evalLeftToRight, h1, Nat.lt_irrefl, ↓reduceDIte]

/-- **Theorem 3 (Universal Associative Equivalence):**
    Every valid parenthesization tree over a conformable chain evaluates to the
    exact same matrix product as canonical left-to-right multiplication. -/
theorem evalTree_eq_evalLeftToRight {R : Type} (S : Semiring R) (dims : Nat → Nat)
    (chain : MatChain R dims) {lo hi : Nat} (t : ChainTree lo hi) :
    evalTree S dims chain t = evalLeftToRight S dims chain lo hi t.lo_lt_hi := by
  induction t with
  | leaf idx =>
    simp only [evalTree, evalLeftToRight, Nat.lt_irrefl, ↓reduceDIte]
  | node lo mid hi h1 h2 l r ihl ihr =>
    simp only [evalTree]
    rw [ihl, ihr, ← evalLeftToRight_split S dims chain lo mid hi h1 h2]

/-- Any two valid parenthesizations of the same matrix chain evaluate identically. -/
theorem evalTree_assoc_equiv {R : Type} (S : Semiring R) (dims : Nat → Nat)
    (chain : MatChain R dims) {lo hi : Nat} (t1 t2 : ChainTree lo hi) :
    evalTree S dims chain t1 = evalTree S dims chain t2 := by
  rw [evalTree_eq_evalLeftToRight S dims chain t1, evalTree_eq_evalLeftToRight S dims chain t2]

/-! ## Section 3: Exact `O(n^3)` Dynamic Programming & Global Cost Optimality -/

/-- Structural split-point selector over `steps + 1` interior split candidates
    `mid, mid + 1, ..., mid + steps` for interval `[lo, hi)`, parameterized by a
    recursive subproblem builder `build`. -/
def dpPick (dims : Nat → Nat) (lo hi : Nat)
    (build : (a b : Nat) → a < b → b - a < hi - lo → ChainTree a b) :
    (steps mid : Nat) → (lo < mid) → (mid + steps < hi) → ChainTree lo hi
  | 0, mid, hm1, hm2 =>
      .node lo mid hi hm1 hm2
        (build lo mid hm1 (by omega))
        (build mid hi hm2 (by omega))
  | steps + 1, mid, hm1, hm2 =>
      let cand : ChainTree lo hi :=
        .node lo mid hi hm1 (by omega)
          (build lo mid hm1 (by omega))
          (build mid hi (by omega) (by omega))
      let rest := dpPick dims lo hi build steps (mid + 1) (by omega) (by omega)
      if treeCost dims cand ≤ treeCost dims rest then cand else rest

/-- Helper: `dpPick` achieves cost at most that of any candidate split `k ∈ [mid, mid + steps]`. -/
private theorem dpPick_le_split (dims : Nat → Nat) (lo hi : Nat)
    (build : (a b : Nat) → a < b → b - a < hi - lo → ChainTree a b)
    (steps mid : Nat) (hm1 : lo < mid) (hm2 : mid + steps < hi)
    (k : Nat) (hk1 : mid ≤ k) (hk2 : k ≤ mid + steps) :
    treeCost dims (dpPick dims lo hi build steps mid hm1 hm2) ≤
      treeCost dims (build lo k (by omega) (by omega)) +
      treeCost dims (build k hi (by omega) (by omega)) +
      dims lo * dims k * dims hi := by
  induction steps generalizing mid with
  | zero =>
    have hkm : k = mid := by omega
    subst hkm
    simp [dpPick, treeCost]
  | succ s ih =>
    simp only [dpPick]
    split
    · rename_i hle
      by_cases hkm : k = mid
      · subst hkm
        simp [treeCost]
      · have ih_step := ih (mid + 1) (by omega) (by omega) (by omega) (by omega)
        exact Nat.le_trans hle ih_step
    · rename_i hgt
      by_cases hkm : k = mid
      · subst hkm
        simp only [treeCost] at hgt ⊢
        omega
      · exact ih (mid + 1) (by omega) (by omega) (by omega) (by omega)

/-- Constructive `O(n^3)` DP split-tree builder choosing an argmin split at every
    subproblem `[lo, hi)` by strong recursion on `hi - lo`. -/
def dpTree (dims : Nat → Nat) (lo hi : Nat) (h : lo < hi) : ChainTree lo hi :=
  if h2 : lo + 1 < hi then
    dpPick dims lo hi
      (fun a b hab _ => dpTree dims a b hab)
      (hi - lo - 2) (lo + 1) (by omega) (by omega)
  else
    have heq : hi = lo + 1 := by omega
    heq ▸ ChainTree.leaf lo
termination_by hi - lo

/-- Unfolding lemma for singleton interval `[i, i + 1)`. -/
theorem dpTree_singleton (dims : Nat → Nat) (i : Nat) :
    dpTree dims i (i + 1) (Nat.lt_succ_self i) = .leaf i := by
  rw [dpTree]
  have hnot : ¬ (i + 1 < i + 1) := Nat.lt_irrefl _
  simp [hnot]

/-- Unfolding lemma for a 2-matrix interval `[lo, lo + 2)`. -/
theorem dpTree_two (dims : Nat → Nat) (lo : Nat) :
    dpTree dims lo (lo + 2) (by omega) =
      .node lo (lo + 1) (lo + 2) (by omega) (by omega) (.leaf lo) (.leaf (lo + 1)) := by
  rw [dpTree]
  have hspan : lo + 1 < lo + 2 := by omega
  simp only [hspan, ↓reduceDIte]
  have hzero : lo + 2 - lo - 2 = 0 := by omega
  simp only [hzero, dpPick]
  rw [dpTree_singleton, dpTree_singleton]

/-- **Theorem 4 (`O(n^3)` DP Global Cost Optimality):**
    For any dimension vector `dims` and any range `lo < hi`, the parenthesization
    tree `dpTree dims lo hi h` achieves minimum scalar multiplication cost over
    all possible parenthesization trees `t : ChainTree lo hi`. -/
theorem dpTree_cost_optimal (dims : Nat → Nat) {lo hi : Nat} (t : ChainTree lo hi) :
    treeCost dims (dpTree dims lo hi t.lo_lt_hi) ≤ treeCost dims t := by
  induction t with
  | leaf idx =>
    rw [dpTree_singleton]
    simp [treeCost]
  | node lo mid hi h1 h2 l r ihl ihr =>
    rw [dpTree]
    have hspan : lo + 1 < hi := by omega
    simp only [hspan, ↓reduceDIte]
    have hpick := dpPick_le_split dims lo hi
      (fun a b hab _ => dpTree dims a b hab)
      (hi - lo - 2) (lo + 1) (by omega) (by omega)
      mid (by omega) (by omega)
    simp only [treeCost]
    omega

/-- Exact FLOPs optimality corollary (`2 * cost`). -/
theorem dpTree_flops_optimal (dims : Nat → Nat) {lo hi : Nat} (t : ChainTree lo hi) :
    treeFlops dims (dpTree dims lo hi t.lo_lt_hi) ≤ treeFlops dims t := by
  simp only [treeFlops]
  have h := dpTree_cost_optimal dims t
  omega

/-- Exact count of inner split-point evaluations performed by the bottom-up
    `O(n^3)` matrix-chain DP table for a chain of `n` matrices:
    `∑_{L=2}^{n} (n - L + 1) * (L - 1)`. -/
def dpWork : Nat → Nat
  | 0 => 0
  | n + 1 => dpWork n + n * (n + 1) / 2

/-- Helper: `2 * (n * (n + 1) / 2) = n * (n + 1)` since `n * (n + 1)` is always even. -/
theorem two_mul_tri_div2 (n : Nat) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      simp only [Nat.mul_add, Nat.add_mul]
      omega
    rw [h]
    omega

/-- **Theorem 5 (Exact Cubic DP Work Identity):**
    The exact number of inner split evaluations in `O(n^3)` matrix-chain DP
    satisfies `6 * dpWork n = n * (n - 1) * (n + 1)` for all `n : Nat`. -/
theorem dpWork_cubic_identity (n : Nat) :
    6 * dpWork n = n * (n - 1) * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [dpWork]
    have htri := two_mul_tri_div2 k
    have h6 : 6 * (k * (k + 1) / 2) = 3 * (k * (k + 1)) := by omega
    have hstep : 6 * (dpWork k + k * (k + 1) / 2) = 6 * dpWork k + 3 * (k * (k + 1)) := by
      omega
    rw [hstep, ih]
    cases k with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have h1 : (m + 1) * m * (m + 2) + 3 * ((m + 1) * (m + 2)) =
          (m + 1) * (m + 2) * (m + 3) := by
        calc
          (m + 1) * m * (m + 2) + 3 * ((m + 1) * (m + 2))
            = m * ((m + 1) * (m + 2)) + 3 * ((m + 1) * (m + 2)) := by
              rw [Nat.mul_comm (m + 1) m, Nat.mul_assoc]
          _ = (m + 3) * ((m + 1) * (m + 2)) := by rw [← Nat.add_mul]
          _ = (m + 1) * (m + 2) * (m + 3) := by rw [Nat.mul_comm]
      have h2 : (m + 1 + 1) * (m + 1) * (m + 1 + 1 + 1) = (m + 1) * (m + 2) * (m + 3) := by
        rw [Nat.mul_comm (m + 1 + 1) (m + 1)]
      rw [h1, h2]

/-- Single-chunk cubic upper bound in terms of `(c - 1)`:
    for any chunk of length `c <= K`, `6 * dpWork c <= K * (K + 1) * (c - 1)`. -/
theorem dpWork_le_chunk_linear (K c : Nat) (hc : c ≤ K) :
    6 * dpWork c ≤ K * (K + 1) * (c - 1) := by
  rw [dpWork_cubic_identity c]
  have hmul : c * (c + 1) ≤ K * (K + 1) :=
    Nat.mul_le_mul hc (Nat.add_le_add_right hc 1)
  calc
    c * (c - 1) * (c + 1) = c * (c + 1) * (c - 1) := by
      rw [Nat.mul_right_comm]
    _ ≤ K * (K + 1) * (c - 1) := Nat.mul_le_mul_right (c - 1) hmul

/-! ## Section 4: Hierarchical Chunking at `K = 50` — `O(n)` Planning & Equivalence -/

/-- Exact DP chunk limit `K = 50` (matching `MC_EXACT_LIMIT = 50` in `zed/lib/linalg/matrix_chain_dp.zed`). -/
def CHUNK_LIMIT : Nat := 50

/-- Number of chunks produced by partitioning `m` items into chunks of width `<= K`. -/
def numChunks (K m : Nat) : Nat :=
  (m + K - 1) / K

theorem numChunks_pos (K m : Nat) (hK : 2 ≤ K) (hm : 1 ≤ m) :
    1 ≤ numChunks K m := by
  simp only [numChunks]
  have h : K ≤ m + K - 1 := by omega
  exact Nat.div_pos h (by omega)

theorem numChunks_lt_of_ge_two (K m : Nat) (hK : 2 ≤ K) (hm : 2 ≤ m) :
    numChunks K m < m := by
  simp only [numChunks]
  have h1 : m + K - 1 < m * K := by
    have hmul : 2 * K ≤ m * K := Nat.mul_le_mul_right K hm
    have hmul2 : m * 2 ≤ m * K := Nat.mul_le_mul_left m hK
    omega
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr h1

theorem numChunks_eq_one_of_le (K m : Nat) (hK : 2 ≤ K) (hm1 : 1 ≤ m) (hm2 : m ≤ K) :
    numChunks K m = 1 := by
  simp only [numChunks]
  have h1 : K ≤ m + K - 1 := by omega
  have h2 : m + K - 1 < 2 * K := by omega
  have hge : 1 ≤ (m + K - 1) / K := Nat.div_pos h1 (by omega)
  have hlt : (m + K - 1) / K < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr h2
  omega

theorem numChunks_sub_K (K m : Nat) (hK : 2 ≤ K) (hm : K < m) :
    numChunks K m = 1 + numChunks K (m - K) := by
  simp only [numChunks]
  have heq : m + K - 1 = (m - K + K - 1) + K := by omega
  rw [heq, Nat.add_div_right _ (by omega : 0 < K)]
  omega

/-- Strictly increasing chunk-boundary index map for one hierarchical pass over `m` items
    with chunk width `K`: for `c < numChunks K m`, `nextIdx K m c = c * K`;
    at `c = numChunks K m`, `nextIdx K m c = m`. -/
def nextIdx (K m c : Nat) : Nat :=
  if c < numChunks K m then c * K else m + (c - numChunks K m)

theorem nextIdx_zero (K m : Nat) (hK : 2 ≤ K) (hm : 1 ≤ m) :
    nextIdx K m 0 = 0 := by
  have hpos := numChunks_pos K m hK hm
  have hlt : 0 < numChunks K m := by omega
  simp [nextIdx, hlt]

theorem nextIdx_numChunks (K m : Nat) :
    nextIdx K m (numChunks K m) = m := by
  simp [nextIdx]

theorem nextIdx_step_lt (K m c : Nat) (hK : 2 ≤ K) :
    nextIdx K m c < nextIdx K m (c + 1) := by
  simp only [nextIdx]
  by_cases h1 : c + 1 < numChunks K m
  · have h0 : c < numChunks K m := by omega
    simp only [h0, h1, ↓reduceIte]
    have hmul : (c + 1) * K = c * K + K := by rw [Nat.add_mul, Nat.one_mul]
    omega
  · by_cases h0 : c < numChunks K m
    · simp only [h0, h1, ↓reduceIte]
      have heq : c + 1 = numChunks K m := by omega
      have hdiv : (c + 1) * K ≤ m + K - 1 := by
        rw [heq]
        exact Nat.div_mul_le_self (m + K - 1) K
      have hmul : (c + 1) * K = c * K + K := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · simp only [h0, h1, ↓reduceIte]
      omega

theorem nextIdx_strictMono (K m : Nat) (hK : 2 ≤ K) {a b : Nat} (hab : a < b) :
    nextIdx K m a < nextIdx K m b := by
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero a)
  | succ k ih =>
    by_cases hak : a < k
    · exact Nat.lt_trans (ih hak) (nextIdx_step_lt K m k hK)
    · have ha : a = k := by omega
      subst ha
      exact nextIdx_step_lt K m a hK

/-- Every chunk in a pass has width at most `K`. -/
theorem nextIdx_chunk_width_le (K m c : Nat) (hK : 2 ≤ K) (hc : c < numChunks K m) :
    nextIdx K m (c + 1) - nextIdx K m c ≤ K := by
  simp only [nextIdx, hc, ↓reduceIte]
  by_cases h1 : c + 1 < numChunks K m
  · simp only [h1, ↓reduceIte]
    have hmul : (c + 1) * K = c * K + K := by rw [Nat.add_mul, Nat.one_mul]
    omega
  · simp only [h1, ↓reduceIte]
    have heq : c + 1 = numChunks K m := by omega
    have hlt : m + K - 1 < (c + 1 + 1) * K := by
      rw [heq]
      have h := Nat.lt_mul_div_succ (m + K - 1) (by omega : 0 < K)
      rw [Nat.mul_comm] at h
      exact h
    have hmul : (c + 1 + 1) * K = c * K + 2 * K := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    omega

/-- Leaf-substitution combinator: replaces each leaf `j` of an upper-level
    `ChainTree a b` with the already-built subtree `leaves j : ChainTree (bd j) (bd (j + 1))`. -/
def substLeaves {a b : Nat} (top : ChainTree a b)
    (bd : Nat → Nat) (hbd : ∀ i j, i < j → bd i < bd j)
    (leaves : ∀ j, ChainTree (bd j) (bd (j + 1))) :
    ChainTree (bd a) (bd b) :=
  match top with
  | .leaf idx => leaves idx
  | .node lo mid hi h1 h2 l r =>
      .node (bd lo) (bd mid) (bd hi) (hbd lo mid h1) (hbd mid hi h2)
        (substLeaves l bd hbd leaves)
        (substLeaves r bd hbd leaves)

/-- Identity substitution leaves any `ChainTree` unchanged. -/
theorem substLeaves_id {a b : Nat} (t : ChainTree a b) :
    substLeaves t id (fun _ _ h => h) (fun j => .leaf j) = t := by
  induction t with
  | leaf idx => rfl
  | node lo mid hi h1 h2 l r ihl ihr =>
    simp only [substLeaves, id_eq]
    rw [ihl, ihr]

/-- Concrete hierarchical chunked DP builder mirroring `mc_build_tree_chunked_core`:
    repeatedly partitions `m` subtrees into chunks of width `<= K`, runs exact `dpTree`
    on each chunk, and collapses chunks via `substLeaves` until `m = 1`. -/
def hierChunkedLoop (K : Nat) (hK : 2 ≤ K) (dims : Nat → Nat)
    (m : Nat) (hm : 1 ≤ m)
    (bd : Nat → Nat) (hbd : ∀ i j, i < j → bd i < bd j)
    (leaves : ∀ j, ChainTree (bd j) (bd (j + 1))) :
    ChainTree (bd 0) (bd m) :=
  if hm1 : m = 1 then
    hm1 ▸ leaves 0
  else
    let m' := numChunks K m
    have hm2 : 2 ≤ m := by omega
    have hm'_pos : 1 ≤ m' := numChunks_pos K m hK hm
    have hm'_lt : m' < m := numChunks_lt_of_ge_two K m hK hm2
    let bd' : Nat → Nat := fun c => bd (nextIdx K m c)
    have hbd' : ∀ i j, i < j → bd' i < bd' j :=
      fun i j hij => hbd _ _ (nextIdx_strictMono K m hK hij)
    let leaves' : ∀ c, ChainTree (bd' c) (bd' (c + 1)) := fun c =>
      let top := dpTree (fun j => dims (bd j)) (nextIdx K m c) (nextIdx K m (c + 1))
                        (nextIdx_step_lt K m c hK)
      substLeaves top bd hbd leaves
    have h0 : bd' 0 = bd 0 := by simp [bd', nextIdx_zero K m hK hm]
    have hend : bd' m' = bd m := by simp [bd', m', nextIdx_numChunks K m]
    h0 ▸ hend ▸ hierChunkedLoop K hK dims m' hm'_pos bd' hbd' leaves'
termination_by m

/-- Base case: `hierChunkedLoop` on `m = 1` returns `leaves 0`. -/
theorem hierChunkedLoop_one (K : Nat) (hK : 2 ≤ K) (dims : Nat → Nat)
    (bd : Nat → Nat) (hbd : ∀ i j, i < j → bd i < bd j)
    (leaves : ∀ j, ChainTree (bd j) (bd (j + 1))) :
    hierChunkedLoop K hK dims 1 (Nat.le_refl 1) bd hbd leaves = leaves 0 := by
  rw [hierChunkedLoop]
  simp

/-- Helper: `treeCost` is invariant under index-equality casts (`Eq.rec`). -/
theorem treeCost_cast_right (dims : Nat → Nat) {a b b' : Nat} (hb : b = b')
    (t : ChainTree a b) :
    treeCost dims (hb ▸ t) = treeCost dims t := by
  subst hb; rfl

theorem treeCost_cast_left (dims : Nat → Nat) {a a' b : Nat} (ha : a = a')
    (t : ChainTree a b) :
    treeCost dims (ha ▸ t) = treeCost dims t := by
  subst ha; rfl

/-- General one-pass cost unfolding for `hierChunkedLoop` when `m >= 2`. -/
theorem hierChunkedLoop_step_cost (K : Nat) (hK : 2 ≤ K) (dims : Nat → Nat)
    (m : Nat) (hm : 2 ≤ m)
    (bd : Nat → Nat) (hbd : ∀ i j, i < j → bd i < bd j)
    (leaves : ∀ j, ChainTree (bd j) (bd (j + 1))) :
    treeCost dims (hierChunkedLoop K hK dims m (by omega) bd hbd leaves) =
      treeCost dims (hierChunkedLoop K hK dims (numChunks K m) (numChunks_pos K m hK (by omega))
        (fun c => bd (nextIdx K m c))
        (fun i j hij => hbd _ _ (nextIdx_strictMono K m hK hij))
        (fun c => substLeaves
          (dpTree (fun j => dims (bd j)) (nextIdx K m c) (nextIdx K m (c + 1))
            (nextIdx_step_lt K m c hK))
          bd hbd leaves)) := by
  rw [hierChunkedLoop]
  have hne : m ≠ 1 := by omega
  simp only [hne, ↓reduceDIte]
  rw [treeCost_cast_left, treeCost_cast_right]

/-- Single-pass cost identity when `m > 1` collapses directly to `m' = 1` (i.e. `m <= K`). -/
theorem hierChunkedLoop_single_pass_cost (K : Nat) (hK : 2 ≤ K) (dims : Nat → Nat)
    (m : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ K)
    (bd : Nat → Nat) (hbd : ∀ i j, i < j → bd i < bd j)
    (leaves : ∀ j, ChainTree (bd j) (bd (j + 1))) :
    treeCost dims (hierChunkedLoop K hK dims m hm1 bd hbd leaves) =
      treeCost dims (substLeaves (dpTree (fun j => dims (bd j)) 0 m (by omega)) bd hbd leaves) := by
  by_cases h1 : m = 1
  · subst h1
    rw [hierChunkedLoop_one, dpTree_singleton]
    rfl
  · rw [hierChunkedLoop]
    simp only [h1, ↓reduceDIte]
    rw [treeCost_cast_left, treeCost_cast_right]
    have hmc : numChunks K m = 1 := numChunks_eq_one_of_le K m hK hm1 hm2
    have hstep :
        ∀ (m' : Nat) (hm'_pos : 1 ≤ m') (heq : m' = 1)
          (bd' : Nat → Nat) (hbd' : ∀ i j, i < j → bd' i < bd' j)
          (leaves' : ∀ c, ChainTree (bd' c) (bd' (c + 1))),
          treeCost dims (hierChunkedLoop K hK dims m' hm'_pos bd' hbd' leaves') =
            treeCost dims (leaves' 0) := by
      intro m' hm'_pos heq bd' hbd' leaves'
      subst heq
      rw [hierChunkedLoop_one]
    rw [hstep (numChunks K m) (numChunks_pos K m hK hm1) hmc]
    have h0 : nextIdx K m 0 = 0 := nextIdx_zero K m hK hm1
    have h1idx : nextIdx K m 1 = m := by
      rw [← hmc]
      exact nextIdx_numChunks K m
    have hdp_eq :
        ∀ (a b : Nat) (ha : a = 0) (hb : b = m) (hab : a < b),
          treeCost dims (substLeaves (dpTree (fun j => dims (bd j)) a b hab) bd hbd leaves) =
            treeCost dims (substLeaves (dpTree (fun j => dims (bd j)) 0 m (by omega)) bd hbd leaves) := by
      intro a b ha hb hab
      subst ha; subst hb; rfl
    exact hdp_eq (nextIdx K m 0) (nextIdx K m 1) h0 h1idx (nextIdx_step_lt K m 0 hK)

/-- Top-level hierarchical chunked DP entry point for a chain of `n >= 1` matrices. -/
def hierChunkedDpTree (K : Nat) (hK : 2 ≤ K) (dims : Nat → Nat)
    (n : Nat) (hn : 1 ≤ n) : ChainTree 0 n :=
  hierChunkedLoop K hK dims n hn id (fun _ _ h => h) (fun j => .leaf j)

/-- **Theorem 6 (Hierarchical Chunked DP Associative Semantic Equivalence):**
    For ANY chunk size `K >= 2`, ANY chain length `n >= 1`, ANY semiring `S`, and
    ANY conformable matrix chain, evaluating `hierChunkedDpTree` produces the exact
    same matrix product as canonical left-to-right multiplication. -/
theorem hierChunkedDpTree_semantic_equiv {R : Type} (S : Semiring R)
    (K : Nat) (hK : 2 ≤ K) (dims : Nat → Nat) (chain : MatChain R dims)
    (n : Nat) (hn : 1 ≤ n) :
    evalTree S dims chain (hierChunkedDpTree K hK dims n hn) =
      evalLeftToRight S dims chain 0 n (by omega) :=
  evalTree_eq_evalLeftToRight S dims chain (hierChunkedDpTree K hK dims n hn)

/-- **Theorem 7 (Exact Global Optimality Within Chunk Limit `n <= 50`):**
    Whenever `1 <= n <= CHUNK_LIMIT` (`n <= 50`), `hierChunkedDpTree` achieves
    the exact same minimum scalar multiplication cost as `dpTree`, and is globally
    optimal over all valid parenthesizations `t : ChainTree 0 n`. -/
theorem hierChunkedDpTree_cost_eq_dpTree_of_le (K : Nat) (hK : 2 ≤ K) (dims : Nat → Nat)
    (n : Nat) (hn1 : 1 ≤ n) (hn2 : n ≤ K) :
    treeCost dims (hierChunkedDpTree K hK dims n hn1) =
      treeCost dims (dpTree dims 0 n (by omega)) := by
  unfold hierChunkedDpTree
  rw [hierChunkedLoop_single_pass_cost K hK dims n hn1 hn2 id (fun _ _ h => h) (fun j => .leaf j)]
  rw [substLeaves_id]
  rfl

theorem hierChunkedDpTree_optimal_when_le_chunk_limit
    (dims : Nat → Nat) (n : Nat) (hn1 : 1 ≤ n) (hn2 : n ≤ CHUNK_LIMIT)
    (t : ChainTree 0 n) :
    treeCost dims (hierChunkedDpTree CHUNK_LIMIT (by decide) dims n hn1) ≤ treeCost dims t := by
  rw [hierChunkedDpTree_cost_eq_dpTree_of_le CHUNK_LIMIT (by decide) dims n hn1 hn2]
  exact dpTree_cost_optimal dims t

/-- Exact DP work performed during one pass of chunking `rem` items into chunks of width `<= K`. -/
def passWork (K : Nat) (hK : 2 ≤ K) (rem : Nat) : Nat :=
  if rem = 0 then
    0
  else
    let c := Nat.min K rem
    dpWork c + passWork K hK (rem - c)
termination_by rem
decreasing_by
  have h1 : 1 ≤ Nat.min K rem := by
    simp only [Nat.min_def]
    split <;> omega
  omega

/-- Exact telescoping bound for a single chunking pass:
    `6 * passWork K hK m <= K * (K + 1) * (m - numChunks K m)`. -/
theorem passWork_linear_step (K : Nat) (hK : 2 ≤ K) (m : Nat) :
    6 * passWork K hK m ≤ K * (K + 1) * (m - numChunks K m) := by
  rw [passWork]
  split
  · rename_i hm0
    subst hm0
    simp
  · rename_i hne
    dsimp only
    by_cases hle : m ≤ K
    · have hmin : Nat.min K m = m := Nat.min_eq_right hle
      rw [hmin, Nat.sub_self]
      have hnc : numChunks K m = 1 := numChunks_eq_one_of_le K m hK (by omega) hle
      have hzero : passWork K hK 0 = 0 := by rw [passWork]; simp
      rw [hzero, hnc, Nat.add_zero]
      exact dpWork_le_chunk_linear K m hle
    · have hgt : K < m := by omega
      have hmin : Nat.min K m = K := Nat.min_eq_left (by omega)
      rw [hmin]
      have ih := passWork_linear_step K hK (m - K)
      have hchunk := dpWork_le_chunk_linear K K (Nat.le_refl K)
      have hnc := numChunks_sub_K K m hK hgt
      have hnc_le : numChunks K (m - K) ≤ m - K := by
        by_cases h1 : m - K = 1
        · rw [h1, numChunks_eq_one_of_le K 1 hK (by omega) (by omega)]
          exact Nat.le_refl 1
        · exact Nat.le_of_lt (numChunks_lt_of_ge_two K (m - K) hK (by omega))
      have hdiff : m - numChunks K m = (K - 1) + ((m - K) - numChunks K (m - K)) := by
        rw [hnc]
        omega
      rw [hdiff, Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add hchunk ih
termination_by m
decreasing_by
  omega

/-- Total planning work across ALL hierarchical passes of chunked DP with width `K`. -/
def hierChunkedDpWork (K : Nat) (hK : 2 ≤ K) (m : Nat) : Nat :=
  if m ≤ 1 then
    0
  else
    passWork K hK m + hierChunkedDpWork K hK (numChunks K m)
termination_by m
decreasing_by
  exact numChunks_lt_of_ge_two K m hK (by omega)

/-- **Theorem 8 (General Telescoping `O(n)` Hierarchical Planning Bound):**
    For ANY chunk size `K >= 2` and ANY chain length `n >= 1`, total DP split work
    across all hierarchical levels satisfies
    `6 * hierChunkedDpWork K hK n <= K * (K + 1) * (n - 1)`. -/
theorem hierChunkedDpWork_linear_general (K : Nat) (hK : 2 ≤ K) (n : Nat) (hn : 1 ≤ n) :
    6 * hierChunkedDpWork K hK n ≤ K * (K + 1) * (n - 1) := by
  rw [hierChunkedDpWork]
  split
  · rename_i hle
    have : n = 1 := by omega
    subst this
    simp
  · rename_i hgt
    have hm2 : 2 ≤ n := by omega
    have hpass := passWork_linear_step K hK n
    have hnc_pos := numChunks_pos K n hK hn
    have hnc_lt := numChunks_lt_of_ge_two K n hK hm2
    have ih := hierChunkedDpWork_linear_general K hK (numChunks K n) hnc_pos
    have htelescope : (n - numChunks K n) + (numChunks K n - 1) = n - 1 := by omega
    calc
      6 * (passWork K hK n + hierChunkedDpWork K hK (numChunks K n))
        = 6 * passWork K hK n + 6 * hierChunkedDpWork K hK (numChunks K n) := Nat.mul_add 6 _ _
      _ ≤ K * (K + 1) * (n - numChunks K n) + K * (K + 1) * (numChunks K n - 1) :=
          Nat.add_le_add hpass ih
      _ = K * (K + 1) * ((n - numChunks K n) + (numChunks K n - 1)) :=
          (Nat.mul_add (K * (K + 1)) _ _).symm
      _ = K * (K + 1) * (n - 1) := by rw [htelescope]
termination_by n
decreasing_by
  exact numChunks_lt_of_ge_two K n hK (by omega)

/-- **Theorem 9 (`K = 50` Concrete Linear Planning Bound):**
    Chunking matrix chains at `CHUNK_LIMIT = 50` guarantees total hierarchical
    planning work is strictly linear in `n`, bounded by `425 * (n - 1)` for all `n >= 1`
    (tight at `n = 50`, where `dpWork 50 = 20825 = 425 * 49`). -/
theorem hierChunkedDpWork_chunk50_linear (n : Nat) (hn : 1 ≤ n) :
    hierChunkedDpWork CHUNK_LIMIT (by decide) n ≤ 425 * (n - 1) := by
  have h := hierChunkedDpWork_linear_general CHUNK_LIMIT (by decide) n hn
  have hconst : CHUNK_LIMIT * (CHUNK_LIMIT + 1) = 6 * 425 := by decide
  rw [hconst, Nat.mul_assoc] at h
  omega

/-- Number of hierarchical levels/passes executed by chunked DP. -/
def hierChunkedPasses (K : Nat) (hK : 2 ≤ K) (m : Nat) : Nat :=
  if m ≤ 1 then
    0
  else
    1 + hierChunkedPasses K hK (numChunks K m)
termination_by m
decreasing_by
  exact numChunks_lt_of_ge_two K m hK (by omega)

/-- **Theorem 10 (Single-Pass Exactness Below Chunk Limit):**
    For `2 <= n <= 50`, hierarchical chunking terminates in exactly 1 pass. -/
theorem hierChunkedPasses_eq_one_of_le_50 (n : Nat) (hn1 : 2 ≤ n) (hn2 : n ≤ CHUNK_LIMIT) :
    hierChunkedPasses CHUNK_LIMIT (by decide) n = 1 := by
  rw [hierChunkedPasses]
  have hnot : ¬ (n ≤ 1) := by omega
  simp only [hnot, ↓reduceIte]
  rw [numChunks_eq_one_of_le CHUNK_LIMIT n (by decide) (by omega) hn2]
  rw [hierChunkedPasses]
  simp

/-! ## Section 5: Concrete Positive Witnesses (CLRS 6-Matrix & `n = 500` Speedup) -/

/-- Classic CLRS 6-matrix dimension vector `[30, 35, 15, 5, 10, 20, 25]`. -/
def clrsDims : Nat → Nat
  | 0 => 30
  | 1 => 35
  | 2 => 15
  | 3 => 5
  | 4 => 10
  | 5 => 20
  | 6 => 25
  | _ => 1

/-- Canonical left-to-right parenthesization tree for `[lo, hi)`. -/
def leftAssocTree (lo : Nat) : (hi : Nat) → (h : lo < hi) → ChainTree lo hi
  | 0, h => absurd h (Nat.not_lt_zero lo)
  | hi + 1, h =>
    if hlt : lo < hi then
      .node lo hi (hi + 1) hlt (Nat.lt_succ_self hi) (leftAssocTree lo hi hlt) (.leaf hi)
    else
      have heq : lo = hi := by omega
      heq ▸ .leaf hi

/-- Structural helper for right-to-left parenthesization over `[lo, lo + len + 1)`. -/
def rightAssocAux (lo : Nat) : (len : Nat) → ChainTree lo (lo + len + 1)
  | 0 => .leaf lo
  | len + 1 =>
      have heq : lo + 1 + len + 1 = lo + (len + 1) + 1 := by omega
      .node lo (lo + 1) (lo + (len + 1) + 1) (Nat.lt_succ_self lo) (by omega)
        (.leaf lo) (heq ▸ rightAssocAux (lo + 1) len)

/-- Canonical right-to-left parenthesization tree for `[lo, hi)`. -/
def rightAssocTree (lo hi : Nat) (h : lo < hi) : ChainTree lo hi :=
  have heq : lo + (hi - lo - 1) + 1 = hi := by omega
  heq ▸ rightAssocAux lo (hi - lo - 1)

/-- Explicit optimal CLRS 6-matrix parenthesization `((A_0 * (A_1 * A_2)) * ((A_3 * A_4) * A_5))`. -/
def clrsOptTree : ChainTree 0 6 :=
  .node 0 3 6 (by decide) (by decide)
    (.node 0 1 3 (by decide) (by decide)
      (.leaf 0)
      (.node 1 2 3 (by decide) (by decide) (.leaf 1) (.leaf 2)))
    (.node 3 5 6 (by decide) (by decide)
      (.node 3 4 5 (by decide) (by decide) (.leaf 3) (.leaf 4))
      (.leaf 5))

/-- Positive witness 1: On the classic CLRS 6-matrix chain, `clrsOptTree` achieves
    cost `15125` (`30250` FLOPs), `dpTree` achieves cost `<= 15125` (by global optimality),
    strictly beating both left-to-right (`40500`) and right-to-left (`47500`). -/
theorem witness_clrs_6matrix_optimal :
    treeCost clrsDims clrsOptTree = 15125 ∧
    treeFlops clrsDims clrsOptTree = 30250 ∧
    treeCost clrsDims (dpTree clrsDims 0 6 (by decide)) ≤ 15125 ∧
    treeCost clrsDims (leftAssocTree 0 6 (by decide)) = 40500 ∧
    treeCost clrsDims (rightAssocTree 0 6 (by decide)) = 47500 ∧
    treeCost clrsDims (dpTree clrsDims 0 6 (by decide)) <
      treeCost clrsDims (leftAssocTree 0 6 (by decide)) := by
  have hopt : treeCost clrsDims clrsOptTree = 15125 := by decide
  have hflops : treeFlops clrsDims clrsOptTree = 30250 := by decide
  have hdp : treeCost clrsDims (dpTree clrsDims 0 6 (by decide)) ≤ 15125 := by
    rw [← hopt]
    exact dpTree_cost_optimal clrsDims clrsOptTree
  have hL : treeCost clrsDims (leftAssocTree 0 6 (by decide)) = 40500 := by decide
  have hR : treeCost clrsDims (rightAssocTree 0 6 (by decide)) = 47500 := by decide
  omega

/-- Helper: `passWork` for exact multiple `q * K` equals `q * dpWork K`. -/
theorem passWork_mul (K : Nat) (hK : 2 ≤ K) (q : Nat) :
    passWork K hK (q * K) = q * dpWork K := by
  induction q with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, passWork]
    simp
  | succ k ih =>
    have hpos : (k + 1) * K ≠ 0 := by
      have : (k + 1) * K = k * K + K := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hge : K ≤ (k + 1) * K := by
      have : (k + 1) * K = k * K + K := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [passWork]
    simp only [hpos, ↓reduceIte, Nat.min_eq_left hge]
    have hsub : (k + 1) * K - K = k * K := by
      have : (k + 1) * K = k * K + K := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hsub, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Positive witness 2: At `n = 500`, chunking at `K = 50` executes `208415` DP splits
    in 2 passes (within `425 * 499 = 212075`), achieving nearly a `100x` planning speedup
    over unchunked `O(n^3)` DP (`20833250` splits). -/
theorem witness_n500_chunk50_speedup :
    dpWork 500 = 20833250 ∧
    hierChunkedDpWork CHUNK_LIMIT (by decide) 500 = 208415 ∧
    hierChunkedPasses CHUNK_LIMIT (by decide) 500 = 2 ∧
    99 * hierChunkedDpWork CHUNK_LIMIT (by decide) 500 < dpWork 500 := by
  have h500 : dpWork 500 = 20833250 := by
    have h := dpWork_cubic_identity 500
    omega
  have h50 : dpWork 50 = 20825 := by
    have h := dpWork_cubic_identity 50
    omega
  have h10 : dpWork 10 = 165 := by
    have h := dpWork_cubic_identity 10
    omega
  have hpass500 : passWork CHUNK_LIMIT (by decide) 500 = 208250 := by
    have h := passWork_mul CHUNK_LIMIT (by decide) 10
    change passWork CHUNK_LIMIT (by decide) 500 = 10 * dpWork 50 at h
    rw [h, h50]
  have hpass10 : passWork CHUNK_LIMIT (by decide) 10 = 165 := by
    rw [passWork]
    have hne : ¬ (10 = 0) := by decide
    have hmin : Nat.min CHUNK_LIMIT 10 = 10 := by decide
    simp only [hne, ↓reduceIte, hmin, Nat.sub_self]
    have hz : passWork CHUNK_LIMIT (by decide) 0 = 0 := by rw [passWork]; simp
    rw [hz, Nat.add_zero, h10]
  have hwork : hierChunkedDpWork CHUNK_LIMIT (by decide) 500 = 208415 := by
    rw [hierChunkedDpWork]
    simp only [show ¬ (500 ≤ 1) by decide, ↓reduceIte,
      show numChunks CHUNK_LIMIT 500 = 10 by decide, hpass500]
    rw [hierChunkedDpWork]
    simp only [show ¬ (10 ≤ 1) by decide, ↓reduceIte,
      show numChunks CHUNK_LIMIT 10 = 1 by decide, hpass10]
    rw [hierChunkedDpWork]
    simp
  have hpasses : hierChunkedPasses CHUNK_LIMIT (by decide) 500 = 2 := by
    rw [hierChunkedPasses]
    simp only [show ¬ (500 ≤ 1) by decide, ↓reduceIte,
      show numChunks CHUNK_LIMIT 500 = 10 by decide]
    rw [hierChunkedPasses_eq_one_of_le_50 10 (by decide) (by decide)]
  omega

/-! ## Section 6: Fail-Closed Negative-Control Theorems -/

/-- Truncated fixed-point multiplication `roundMul a b = (a * b) / 10` (non-associative,
    modeling floating-point or saturating rounding). -/
def roundMul (a b : Nat) : Nat := (a * b) / 10

/-- **Negative Control 1 (Non-Associative Scalar Multiplication Breaks Equivalence):**
    Without exact scalar associativity, left-associated vs. right-associated evaluation
    of a 3-element `1 × 1` chain diverges (`roundMul (roundMul 3 4) 25 = 2 ≠ 3 = roundMul 3 (roundMul 4 25)`). -/
theorem negControl1_non_assoc_mul_diverges :
    roundMul (roundMul 3 4) 25 = 2 ∧
    roundMul 3 (roundMul 4 25) = 3 ∧
    roundMul (roundMul 3 4) 25 ≠ roundMul 3 (roundMul 4 25) := by
  decide

/-- Non-distributive scalar operation (`a ⊕ b = a + b + 1`, associative & commutative,
    with ordinary multiplication `*`, also associative, but `a * (b ⊕ c) ≠ (a * b) ⊕ (a * c)`). -/
def shiftedAdd (a b : Nat) : Nat := a + b + 1

def badMatMul2 (A B : Matrix Nat 2 2) : Matrix Nat 2 2 :=
  fun i k => shiftedAdd (A i ⟨0, by decide⟩ * B ⟨0, by decide⟩ k)
                        (A i ⟨1, by decide⟩ * B ⟨1, by decide⟩ k)

def matA2 : Matrix Nat 2 2
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 0

def matB2 : Matrix Nat 2 2
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 0

def matC2 : Matrix Nat 2 2
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- **Negative Control 2 (Failure of Distributivity Breaks Matrix Associativity):**
    Even when scalar addition (`shiftedAdd`) and multiplication (`Nat.mul`) are each
    individually associative, dropping distributivity causes `2 × 2` matrix multiplication
    to violate associativity at entry `(0, 0)` (`4 ≠ 5`). -/
theorem negControl2_non_distributive_breaks_matMul_assoc :
    (∀ a b c, shiftedAdd (shiftedAdd a b) c = shiftedAdd a (shiftedAdd b c)) ∧
    badMatMul2 (badMatMul2 matA2 matB2) matC2 ⟨0, by decide⟩ ⟨0, by decide⟩ = 4 ∧
    badMatMul2 matA2 (badMatMul2 matB2 matC2) ⟨0, by decide⟩ ⟨0, by decide⟩ = 5 ∧
    badMatMul2 (badMatMul2 matA2 matB2) matC2 ≠ badMatMul2 matA2 (badMatMul2 matB2 matC2) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro a b c; simp [shiftedAdd]; omega
  · intro h
    have h00 : badMatMul2 (badMatMul2 matA2 matB2) matC2 ⟨0, by decide⟩ ⟨0, by decide⟩ =
        badMatMul2 matA2 (badMatMul2 matB2 matC2) ⟨0, by decide⟩ ⟨0, by decide⟩ := by
      rw [h]
    have h4 : badMatMul2 (badMatMul2 matA2 matB2) matC2 ⟨0, by decide⟩ ⟨0, by decide⟩ = 4 := by
      decide
    have h5 : badMatMul2 matA2 (badMatMul2 matB2 matC2) ⟨0, by decide⟩ ⟨0, by decide⟩ = 5 := by
      decide
    omega

/-- **Negative Control 3 (`K = 1` Violates Progress / Termination Precondition):**
    When `K = 1` (violating `K >= 2`), `numChunks 1 m = m` for every `m >= 2`,
    so a hierarchical pass makes zero progress and cannot terminate. -/
theorem negControl3_chunk_size_1_no_progress (m : Nat) (_hm : 2 ≤ m) :
    numChunks 1 m = m ∧ ¬ (numChunks 1 m < m) := by
  simp [numChunks]

/-- **Negative Control 4 (Unchunked DP Violates the `K = 50` Linear Bound at `n = 51`):**
    Without chunking at `K = 50`, `dpWork 51 = 22100 > 21250 = 425 * 50`, showing
    chunking is strictly necessary to achieve the `425 * (n - 1)` linear work ceiling. -/
theorem negControl4_unchunked_exceeds_linear_bound_at_n51 :
    dpWork 51 = 22100 ∧
    425 * (51 - 1) = 21250 ∧
    425 * (51 - 1) < dpWork 51 := by
  have h51 : dpWork 51 = 22100 := by
    have h := dpWork_cubic_identity 51
    omega
  omega

/-- Tail-1 dimension vector for `n = 51`: 50 square `100 × 100` matrices followed by
    one `100 × 1` column vector. -/
def dimsTail1 (i : Nat) : Nat :=
  if i ≤ 50 then 100 else 1

/-- Helper: Any parenthesization of uniform `100 × 100` matrices (within `[0, 50]`)
    has exact cost `1000000 * (hi - lo - 1)`. -/
private theorem treeCost_uniform_100 {lo hi : Nat} (t : ChainTree lo hi) (hhi : hi ≤ 50) :
    treeCost dimsTail1 t = 1000000 * (hi - lo - 1) := by
  induction t with
  | leaf idx =>
    simp [treeCost]
  | node lo mid hi h1 h2 l r ihl ihr =>
    have hlo : lo ≤ 50 := by omega
    have hmid : mid ≤ 50 := by omega
    have hl := ihl (by omega)
    have hr := ihr hhi
    simp only [treeCost, hl, hr, dimsTail1, hlo, hmid, hhi, ↓reduceIte]
    have hspan : (mid - lo - 1) + (hi - mid - 1) + 1 = hi - lo - 1 := by omega
    calc
      1000000 * (mid - lo - 1) + 1000000 * (hi - mid - 1) + 100 * 100 * 100
        = 1000000 * ((mid - lo - 1) + (hi - mid - 1) + 1) := by omega
      _ = 1000000 * (hi - lo - 1) := by rw [hspan]

/-- Helper: Right-to-left evaluation on `dimsTail1` over `[lo, lo + len + 1)` with `lo + len = 50`
    costs `10000 * len`. -/
private theorem treeCost_rightAssocAux_dimsTail1 (len : Nat) :
    ∀ lo, lo + len = 50 →
      treeCost dimsTail1 (rightAssocAux lo len) = 10000 * len := by
  induction len with
  | zero =>
    intro lo _
    simp [rightAssocAux, treeCost]
  | succ k ih =>
    intro lo hsum
    simp only [rightAssocAux, treeCost]
    rw [treeCost_cast_right]
    rw [ih (lo + 1) (by omega)]
    have hd1 : dimsTail1 lo = 100 := by
      have : lo ≤ 50 := by omega
      simp [dimsTail1, this]
    have hd2 : dimsTail1 (lo + 1) = 100 := by
      have : lo + 1 ≤ 50 := by omega
      simp [dimsTail1, this]
    have hd3 : dimsTail1 (lo + (k + 1) + 1) = 1 := by
      have : ¬ (lo + (k + 1) + 1 ≤ 50) := by omega
      simp [dimsTail1, this]
    rw [hd1, hd2, hd3]
    omega

private theorem treeCost_rightAssoc_dimsTail1 :
    treeCost dimsTail1 (rightAssocTree 0 51 (by decide)) = 500000 := by
  have hgen : ∀ (lo hi : Nat) (h : lo < hi) (hhi : hi = 51) (hlo : lo ≤ 50),
      treeCost dimsTail1 (rightAssocTree lo hi h) = 10000 * (50 - lo) := by
    intro lo hi h hhi hlo
    unfold rightAssocTree
    dsimp only
    rw [treeCost_cast_right]
    rw [treeCost_rightAssocAux_dimsTail1 (hi - lo - 1) lo (by omega)]
    omega
  exact hgen 0 51 (by decide) rfl (by decide)

/-- General 2-chunk cost formula: when pass 1 produces exactly 2 chunks (`numChunks K n = 2`),
    the total cost is the sum of the two chunk costs plus the final root join. -/
theorem hierChunkedDpTree_two_chunk_cost (K : Nat) (hK : 2 ≤ K) (dims : Nat → Nat)
    (n : Nat) (hn : 2 ≤ n) (hnc : numChunks K n = 2) :
    treeCost dims (hierChunkedDpTree K hK dims n (by omega)) =
      treeCost dims (dpTree dims (nextIdx K n 0) (nextIdx K n 1) (nextIdx_step_lt K n 0 hK)) +
      treeCost dims (dpTree dims (nextIdx K n 1) (nextIdx K n 2) (nextIdx_step_lt K n 1 hK)) +
      dims (nextIdx K n 0) * dims (nextIdx K n 1) * dims (nextIdx K n 2) := by
  unfold hierChunkedDpTree
  rw [hierChunkedLoop_step_cost K hK dims n hn]
  have hnc_le : numChunks K n ≤ K := by omega
  rw [hierChunkedLoop_single_pass_cost K hK dims (numChunks K n)
        (numChunks_pos K n hK (by omega)) hnc_le]
  have htwo :
      ∀ (m' : Nat) (hm' : m' = 2) (hpos : 0 < m')
        (bd : Nat → Nat) (hbd : ∀ i j, i < j → bd i < bd j)
        (leaves : ∀ j, ChainTree (bd j) (bd (j + 1))),
        treeCost dims (substLeaves (dpTree (fun j => dims (bd j)) 0 m' hpos) bd hbd leaves) =
          treeCost dims (leaves 0) + treeCost dims (leaves 1) +
          dims (bd 0) * dims (bd 1) * dims (bd 2) := by
    intro m' hm' hpos bd hbd leaves
    subst hm'
    rw [dpTree_two]
    simp [substLeaves, treeCost]
  rw [htwo (numChunks K n) hnc]
  simp only [substLeaves_id, id_eq]

/-- **Negative Control 5 (Global Optimality Boundary at `n = 51 > 50`):**
    On the `n = 51` chain `dimsTail1`, right-to-left parenthesization costs `500,000`,
    whereas chunking at `K = 50` forces the first 50 `100 × 100` matrices to be multiplied
    first at cost `49,000,000 + 10,000 = 49,010,000`. Thus `n <= 50` is tight for global
    cost optimality (while associative product equivalence still holds unconditionally). -/
theorem negControl5_chunk50_suboptimal_at_n51 :
    treeCost dimsTail1 (rightAssocTree 0 51 (by decide)) = 500000 ∧
    treeCost dimsTail1 (hierChunkedDpTree CHUNK_LIMIT (by decide) dimsTail1 51 (by decide)) =
      49010000 ∧
    treeCost dimsTail1 (rightAssocTree 0 51 (by decide)) <
      treeCost dimsTail1 (hierChunkedDpTree CHUNK_LIMIT (by decide) dimsTail1 51 (by decide)) := by
  have hR : treeCost dimsTail1 (rightAssocTree 0 51 (by decide)) = 500000 :=
    treeCost_rightAssoc_dimsTail1
  have hC :
      treeCost dimsTail1 (hierChunkedDpTree CHUNK_LIMIT (by decide) dimsTail1 51 (by decide)) =
        49010000 := by
    rw [hierChunkedDpTree_two_chunk_cost CHUNK_LIMIT (by decide) dimsTail1 51 (by decide) (by decide)]
    have hidx0 : nextIdx CHUNK_LIMIT 51 0 = 0 := by decide
    have hidx1 : nextIdx CHUNK_LIMIT 51 1 = 50 := by decide
    have hidx2 : nextIdx CHUNK_LIMIT 51 2 = 51 := by decide
    have hfirst : ∀ (t : ChainTree (nextIdx CHUNK_LIMIT 51 0) (nextIdx CHUNK_LIMIT 51 1)),
        treeCost dimsTail1 t = 49000000 := by
      intro t
      rw [treeCost_uniform_100 t (by omega)]
      rw [hidx0, hidx1]
    have hsecond : ∀ (t : ChainTree (nextIdx CHUNK_LIMIT 51 1) (nextIdx CHUNK_LIMIT 51 2)),
        treeCost dimsTail1 t = 0 := by
      intro t
      cases t with
      | leaf => rfl
      | node lo mid hi h1 h2 _ _ => omega
    rw [hfirst, hsecond, hidx0, hidx1, hidx2]
    have hd : dimsTail1 0 * dimsTail1 50 * dimsTail1 51 = 10000 := by decide
    rw [hd]
  omega

/-! ## Section 7: Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.matMul_assoc' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms matMul_assoc
/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.treeMulNodes_eq_span' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms treeMulNodes_eq_span
/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.evalTree_eq_evalLeftToRight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms evalTree_eq_evalLeftToRight
/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.dpTree_cost_optimal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dpTree_cost_optimal
/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.dpWork_cubic_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dpWork_cubic_identity
/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.hierChunkedDpTree_semantic_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hierChunkedDpTree_semantic_equiv
/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.hierChunkedDpTree_optimal_when_le_chunk_limit' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms hierChunkedDpTree_optimal_when_le_chunk_limit
/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.hierChunkedDpWork_linear_general' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hierChunkedDpWork_linear_general
/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.hierChunkedDpWork_chunk50_linear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hierChunkedDpWork_chunk50_linear
/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.negControl1_non_assoc_mul_diverges' does not depend on any axioms -/
#guard_msgs in #print axioms negControl1_non_assoc_mul_diverges
/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.negControl2_non_distributive_breaks_matMul_assoc' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms negControl2_non_distributive_breaks_matMul_assoc
/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.negControl3_chunk_size_1_no_progress' depends on axioms: [propext] -/
#guard_msgs in #print axioms negControl3_chunk_size_1_no_progress
/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.negControl4_unchunked_exceeds_linear_bound_at_n51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms negControl4_unchunked_exceeds_linear_bound_at_n51
/-- info: 'ZedVerify.OptMatrixChainDpChunk50LinearSound.negControl5_chunk50_suboptimal_at_n51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms negControl5_chunk50_suboptimal_at_n51

end ZedVerify.OptMatrixChainDpChunk50LinearSound
