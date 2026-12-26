/-!
# Matrix-Chain DP (Chunk-50 Linearization) Soundness, Optimality, Complexity, and Float Non-Associativity

Standalone, zero-import Lean 4 formalization (`w91_lean_03_matmul_chain_dp50`) proving:
1. **Exact-Ring Matrix Algebra & Associativity**:
   Constructive finite-sum algebra (`finSum`) and rectangular matrix multiplication (`matMul`)
   over any exact ring `ExactRing`, proving entrywise and structural associativity
   `(A * B) * C = A * (B * C)`.
2. **Parenthesization Trees & Algebraic Equivalence**:
   Typed binary parenthesization trees `ParenTree i j` over matrix chain intervals `[i, j]`,
   exact scalar-multiplication cost `parenCost`, and proof that every parenthesization tree
   evaluates to the exact same matrix as canonical left-to-right evaluation over any `ExactRing`.
3. **O(n³) Matrix-Chain Dynamic Programming Optimality & Table Machine**:
   Structurally recursive DP recurrence `dpCost` and optimal tree builder `dpTree`, global
   optimality (`dpCost dims i j ≤ parenCost dims t` for every `t : ParenTree i j`),
   achievability (`parenCost dims (dpTree dims i j h) = dpCost dims i j`), and an explicit
   bottom-up memoized DP table state machine (`DpTableState`, `dpCellStep`, `runBottomUpDp`)
   with step-preservation invariants and exact work counting.
4. **Chunk-50 Linearization & O(N) Total Work Bound**:
   Exact closed-form work identity `6 * dpWork n = n * (n - 1) * (n + 1)`, exact 50-matrix
   chunk bound `dpWork 50 = 20825`, linear total work bounds `chunkedDpWork N ≤ 417 * N` and
   `totalChunk50Work N ≤ 418 * N` for all `N : Nat`, plus semantic preservation of chunked
   DP evaluation over any `ExactRing`.
5. **IEEE-754 Binary64 Non-Associativity Counterexamples & Negative Controls**:
   Constructive 53-bit significand round-to-nearest-ties-to-even floating-point model (`F64`),
   proving scalar addition non-associativity `(2^53 + 1) + 1 ≠ 2^53 + (1 + 1)`, matrix
   multiplication non-associativity `(A * B) * C ≠ A * (B * C)`, and concrete unsoundness of
   DP re-parenthesization on IEEE-754 binary64 chains where DP strictly lowers multiply count
   (`10 < 18`) yet alters the computed matrix entries.

Zero-trust compliance: zero external imports (core `Init` only), zero `sorry`, zero `admit`,
zero `axiom`, zero `unsafe`, zero `partial`, zero `native_decide`.
-/

namespace MatrixChainDp50LinearChunkSound

-- ============================================================================
-- SECTION 1: Exact Ring Algebra, Finite Sums, and Matrix Associativity
-- ============================================================================

/-- A minimal exact ring with associative, distributive addition and multiplication. -/
structure ExactRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- The exact ring of mathematical integers `Int`. -/
def intRing : ExactRing where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  mul_assoc := Int.mul_assoc
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  add_left_neg := Int.add_left_neg

/-- Constructive finite sum over `Fin n` in an `ExactRing`. -/
def finSum (R : ExactRing) : (n : Nat) → (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (finSum R n (fun i => f i.castSucc)) (f (Fin.last n))

theorem finSum_congr (R : ExactRing) :
    ∀ (n : Nat) (f g : Fin n → R.Carrier),
      (∀ i, f i = g i) → finSum R n f = finSum R n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [finSum_congr R n (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)]
    rw [h (Fin.last n)]

theorem finSum_zero (R : ExactRing) :
    ∀ (n : Nat), finSum R n (fun _ => R.zero) = R.zero
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero R n, R.add_zero]

theorem finSum_add (R : ExactRing) :
    ∀ (n : Nat) (f g : Fin n → R.Carrier),
      finSum R n (fun i => R.add (f i) (g i)) = R.add (finSum R n f) (finSum R n g)
  | 0, _, _ => (R.add_zero R.zero).symm
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add R n (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [← R.add_assoc, R.add_comm (finSum R n (fun i => g i.castSucc)) (f (Fin.last n)), R.add_assoc]

theorem finSum_mul_left (R : ExactRing) (a : R.Carrier) :
    ∀ (n : Nat) (f : Fin n → R.Carrier),
      R.mul a (finSum R n f) = finSum R n (fun i => R.mul a (f i))
  | 0, _ => R.mul_zero a
  | n + 1, f => by
    simp only [finSum]
    rw [R.left_distrib, finSum_mul_left R a n (fun i => f i.castSucc)]

theorem finSum_mul_right (R : ExactRing) (b : R.Carrier) :
    ∀ (n : Nat) (f : Fin n → R.Carrier),
      R.mul (finSum R n f) b = finSum R n (fun i => R.mul (f i) b)
  | 0, _ => R.zero_mul b
  | n + 1, f => by
    simp only [finSum]
    rw [R.right_distrib, finSum_mul_right R b n (fun i => f i.castSucc)]

theorem finSum_comm (R : ExactRing) :
    ∀ (m n : Nat) (f : Fin m → Fin n → R.Carrier),
      finSum R m (fun i => finSum R n (fun j => f i j)) =
      finSum R n (fun j => finSum R m (fun i => f i j))
  | 0, n, _ => (finSum_zero R n).symm
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_comm R m n (fun i j => f i.castSucc j)]
    rw [← finSum_add R n (fun j => finSum R m (fun i => f i.castSucc j)) (fun j => f (Fin.last m) j)]

/-- Rectangular `m × n` matrix over an `ExactRing`. -/
structure Mat (R : ExactRing) (m n : Nat) where
  entry : Fin m → Fin n → R.Carrier

/-- Exact matrix multiplication over an `ExactRing`. -/
def matMul (R : ExactRing) {m k n : Nat} (A : Mat R m k) (B : Mat R k n) : Mat R m n where
  entry i j := finSum R k (fun t => R.mul (A.entry i t) (B.entry t j))

/-- Entrywise associativity of matrix multiplication over any `ExactRing`. -/
theorem matMul_assoc_entry (R : ExactRing) {m k l n : Nat}
    (A : Mat R m k) (B : Mat R k l) (C : Mat R l n) (i : Fin m) (j : Fin n) :
    (matMul R (matMul R A B) C).entry i j = (matMul R A (matMul R B C)).entry i j := by
  simp only [matMul]
  calc
    finSum R l (fun u => R.mul (finSum R k (fun t => R.mul (A.entry i t) (B.entry t u))) (C.entry u j))
        = finSum R l (fun u => finSum R k (fun t => R.mul (R.mul (A.entry i t) (B.entry t u)) (C.entry u j))) := by
          apply finSum_congr
          intro u
          exact finSum_mul_right R (C.entry u j) k (fun t => R.mul (A.entry i t) (B.entry t u))
    _ = finSum R k (fun t => finSum R l (fun u => R.mul (R.mul (A.entry i t) (B.entry t u)) (C.entry u j))) := by
          exact finSum_comm R l k (fun u t => R.mul (R.mul (A.entry i t) (B.entry t u)) (C.entry u j))
    _ = finSum R k (fun t => finSum R l (fun u => R.mul (A.entry i t) (R.mul (B.entry t u) (C.entry u j)))) := by
          apply finSum_congr
          intro t
          apply finSum_congr
          intro u
          exact R.mul_assoc (A.entry i t) (B.entry t u) (C.entry u j)
    _ = finSum R k (fun t => R.mul (A.entry i t) (finSum R l (fun u => R.mul (B.entry t u) (C.entry u j)))) := by
          apply finSum_congr
          intro t
          exact (finSum_mul_left R (A.entry i t) l (fun u => R.mul (B.entry t u) (C.entry u j))).symm

/-- Structural associativity of matrix multiplication over any `ExactRing`. -/
theorem matMul_assoc (R : ExactRing) {m k l n : Nat}
    (A : Mat R m k) (B : Mat R k l) (C : Mat R l n) :
    matMul R (matMul R A B) C = matMul R A (matMul R B C) := by
  cases h : matMul R (matMul R A B) C with
  | mk e1 =>
    cases h2 : matMul R A (matMul R B C) with
    | mk e2 =>
      congr
      funext i j
      have heq := matMul_assoc_entry R A B C i j
      rw [h, h2] at heq
      exact heq

-- ============================================================================
-- SECTION 2: Parenthesization Trees, Cost Model, and Algebraic Equivalence
-- ============================================================================

/-- Binary parenthesization tree for the matrix chain `A_i * A_{i+1} * ... * A_j`. -/
inductive ParenTree : Nat → Nat → Type where
  | leaf (i : Nat) : ParenTree i i
  | node {i k j : Nat} (hik : i ≤ k) (hkj : k < j)
      (left : ParenTree i k) (right : ParenTree (k + 1) j) : ParenTree i j

/-- Every valid parenthesization tree over `[i, j]` satisfies `i ≤ j`. -/
theorem ParenTree.le {i j : Nat} : ParenTree i j → i ≤ j
  | .leaf _ => Nat.le_refl _
  | .node hik hkj _ _ => Nat.le_trans hik (Nat.le_of_lt hkj)

/-- Number of leaf matrices in a parenthesization tree. -/
def ParenTree.leafCount : {i j : Nat} → ParenTree i j → Nat
  | _, _, .leaf _ => 1
  | _, _, .node _ _ l r => l.leafCount + r.leafCount

theorem ParenTree.leafCount_eq {i j : Nat} (t : ParenTree i j) :
    t.leafCount = j - i + 1 := by
  induction t with
  | leaf _ =>
    simp only [ParenTree.leafCount]
    omega
  | node hik hkj _ _ ihl ihr =>
    simp only [ParenTree.leafCount]
    omega

/-- Number of binary matrix multiplications performed by a parenthesization tree. -/
def ParenTree.mulCount : {i j : Nat} → ParenTree i j → Nat
  | _, _, .leaf _ => 0
  | _, _, .node _ _ l r => l.mulCount + r.mulCount + 1

theorem ParenTree.mulCount_eq {i j : Nat} (t : ParenTree i j) :
    t.mulCount = j - i := by
  induction t with
  | leaf _ =>
    simp only [ParenTree.mulCount]
    omega
  | node hik hkj _ _ ihl ihr =>
    simp only [ParenTree.mulCount]
    omega

/-- Exact scalar-multiplication cost of evaluating a parenthesization tree,
    where matrix `idx` has dimensions `dims idx × dims (idx + 1)`. -/
def parenCost (dims : Nat → Nat) : {i j : Nat} → ParenTree i j → Nat
  | _, _, .leaf _ => 0
  | _, _, .node (i := i) (k := k) (j := j) _ _ l r =>
      parenCost dims l + parenCost dims r + dims i * dims (k + 1) * dims (j + 1)

/-- Structurally recursive left-associated parenthesization over `[i, i + d]`. -/
def leftAssocAux (i : Nat) : (d : Nat) → ParenTree i (i + d)
  | 0 => ParenTree.leaf i
  | d + 1 =>
    ParenTree.node (Nat.le_add_right i d) (Nat.lt_succ_self (i + d))
      (leftAssocAux i d) (ParenTree.leaf (i + d + 1))

/-- Canonical left-associated parenthesization `(((A_i * A_{i+1}) * ...) * A_j)`. -/
def leftAssocTree (i j : Nat) (h : i ≤ j) : ParenTree i j :=
  have heq : i + (j - i) = j := by omega
  heq ▸ leftAssocAux i (j - i)

/-- Structurally recursive right-associated parenthesization over `[i, i + d]`. -/
def rightAssocAux : (i d : Nat) → ParenTree i (i + d)
  | i, 0 => ParenTree.leaf i
  | i, d + 1 =>
    have heq : (i + 1) + d = i + (d + 1) := by omega
    ParenTree.node (Nat.le_refl i) (by omega)
      (ParenTree.leaf i) (heq ▸ rightAssocAux (i + 1) d)

/-- Canonical right-associated parenthesization `(A_i * (A_{i+1} * ... * A_j))`. -/
def rightAssocTree (i j : Nat) (h : i ≤ j) : ParenTree i j :=
  have heq : i + (j - i) = j := by omega
  heq ▸ rightAssocAux i (j - i)

/-- Evaluate a parenthesization tree over an `ExactRing`. -/
def evalParen (R : ExactRing) (dims : Nat → Nat)
    (M : ∀ idx, Mat R (dims idx) (dims (idx + 1))) :
    {i j : Nat} → ParenTree i j → Mat R (dims i) (dims (j + 1))
  | _, _, .leaf i => M i
  | _, _, .node _ _ l r => matMul R (evalParen R dims M l) (evalParen R dims M r)

/-- Canonical left-associated evaluation of `A_i * ... * A_j`. -/
def evalLeft (R : ExactRing) (dims : Nat → Nat)
    (M : ∀ idx, Mat R (dims idx) (dims (idx + 1)))
    (i j : Nat) (h : i ≤ j) : Mat R (dims i) (dims (j + 1)) :=
  evalParen R dims M (leftAssocTree i j h)

/-- Helper: transporting a `ParenTree` along `j1 = j2` matches transporting `evalParen`. -/
theorem evalParen_eq_rec (R : ExactRing) (dims : Nat → Nat)
    (M : ∀ idx, Mat R (dims idx) (dims (idx + 1))) {i j1 j2 : Nat}
    (heq : j1 = j2) (t : ParenTree i j1) :
    evalParen R dims M (heq ▸ t) = heq ▸ evalParen R dims M t := by
  subst heq
  rfl

theorem evalLeft_diag (R : ExactRing) (dims : Nat → Nat)
    (M : ∀ idx, Mat R (dims idx) (dims (idx + 1))) (i : Nat) :
    evalLeft R dims M i i (Nat.le_refl i) = M i := by
  simp only [evalLeft, leftAssocTree]
  have h_aux : ∀ (d : Nat) (hd : d = 0) (hp : i + d = i),
      evalParen R dims M (Eq.ndrec (motive := fun x => ParenTree i x) (leftAssocAux i d) hp) = M i := by
    intro d hd hp
    subst hd
    rfl
  exact h_aux (i - i) (Nat.sub_self i) (by omega)

theorem evalLeft_step (R : ExactRing) (dims : Nat → Nat)
    (M : ∀ idx, Mat R (dims idx) (dims (idx + 1))) (i j : Nat) (h : i ≤ j) :
    evalLeft R dims M i (j + 1) (Nat.le_succ_of_le h) =
    matMul R (evalLeft R dims M i j h) (M (j + 1)) := by
  have hd : j = i + (j - i) := by omega
  generalize hsub : j - i = d at hd
  subst hd
  simp only [evalLeft, leftAssocTree]
  have h1 : i + d + 1 - i = d + 1 := by omega
  have h2 : i + d - i = d := by omega
  have h_aux : ∀ (d' : Nat) (heq : d' = d + 1) (hp : i + d' = i + d + 1),
      evalParen R dims M (hp ▸ leftAssocAux i d') =
      matMul R (evalParen R dims M (leftAssocAux i d)) (M (i + d + 1)) := by
    intro d' heq hp
    subst heq
    rfl
  have h_lhs := h_aux (i + d + 1 - i) h1 (by omega)
  have h_rhs : ∀ (d' : Nat) (heq : d' = d) (hp : i + d' = i + d),
      evalParen R dims M (hp ▸ leftAssocAux i d') = evalParen R dims M (leftAssocAux i d) := by
    intro d' heq hp
    subst heq
    rfl
  rw [h_lhs, h_rhs (i + d - i) h2 (by omega)]

/-- Splitting lemma: multiplying two adjacent left-associated chain products equals the
    left-associated product of the combined interval. -/
theorem evalLeft_split (R : ExactRing) (dims : Nat → Nat)
    (M : ∀ idx, Mat R (dims idx) (dims (idx + 1)))
    (i k j : Nat) (hik : i ≤ k) (hkj : k < j) :
    matMul R (evalLeft R dims M i k hik) (evalLeft R dims M (k + 1) j (by omega)) =
    evalLeft R dims M i j (Nat.le_trans hik (Nat.le_of_lt hkj)) := by
  induction j with
  | zero => omega
  | succ j' ih =>
    by_cases heq : k + 1 = j' + 1
    · have hkj' : k = j' := by omega
      subst hkj'
      rw [evalLeft_diag, evalLeft_step R dims M i k hik]
    · have hlt : k < j' := by omega
      have hle : k + 1 ≤ j' := by omega
      rw [evalLeft_step R dims M (k + 1) j' hle]
      rw [← matMul_assoc R]
      rw [ih hlt]
      rw [evalLeft_step R dims M i j' (Nat.le_trans hik (Nat.le_of_lt hlt))]

/-- **Algebraic Equivalence Theorem**: Over any `ExactRing`, EVERY parenthesization tree `t`
    evaluates to the exact same matrix as canonical left-to-right multiplication. -/
theorem evalParen_eq_evalLeft (R : ExactRing) (dims : Nat → Nat)
    (M : ∀ idx, Mat R (dims idx) (dims (idx + 1))) {i j : Nat} (t : ParenTree i j) :
    evalParen R dims M t = evalLeft R dims M i j t.le := by
  induction t with
  | leaf idx =>
    simp only [evalParen, evalLeft_diag]
  | node hik hkj l r ihl ihr =>
    simp only [evalParen]
    rw [ihl, ihr]
    exact evalLeft_split R dims M _ _ _ hik hkj

/-- Any two parenthesizations of the same matrix chain over an `ExactRing` are algebraically equal. -/
theorem evalParen_equiv (R : ExactRing) (dims : Nat → Nat)
    (M : ∀ idx, Mat R (dims idx) (dims (idx + 1))) {i j : Nat}
    (t1 t2 : ParenTree i j) :
    evalParen R dims M t1 = evalParen R dims M t2 := by
  rw [evalParen_eq_evalLeft R dims M t1, evalParen_eq_evalLeft R dims M t2]

-- ============================================================================
-- SECTION 3: O(n³) Matrix-Chain DP, Optimality, and Table State Machine
-- ============================================================================

/-- Minimum split cost over `k ∈ [i, i + d]` for interval `[i, j]` given a cost oracle `f`. -/
def minSplitOver (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => f i
  | d + 1 => min (minSplitOver f i d) (f (i + d + 1))

theorem minSplitOver_congr (f g : Nat → Nat) (i : Nat) :
    ∀ d, (∀ k, i ≤ k → k ≤ i + d → f k = g k) → minSplitOver f i d = minSplitOver g i d
  | 0, h => h i (Nat.le_refl i) (Nat.le_refl i)
  | d + 1, h => by
    simp only [minSplitOver]
    rw [minSplitOver_congr f g i d (fun k h1 h2 => h k h1 (by omega))]
    rw [h (i + d + 1) (by omega) (Nat.le_refl _)]

theorem minSplitOver_le (f : Nat → Nat) (i : Nat) :
    ∀ (d k : Nat), i ≤ k → k ≤ i + d → minSplitOver f i d ≤ f k
  | 0, k, h1, h2 => by
    have hk : k = i := by omega
    subst hk
    exact Nat.le_refl _
  | d + 1, k, h1, h2 => by
    simp only [minSplitOver]
    by_cases hk : k = i + d + 1
    · subst hk
      exact Nat.min_le_right _ _
    · exact Nat.le_trans (Nat.min_le_left _ _) (minSplitOver_le f i d k h1 (by omega))

theorem minSplitOver_exists (f : Nat → Nat) (i : Nat) :
    ∀ (d : Nat), ∃ k, i ≤ k ∧ k ≤ i + d ∧ minSplitOver f i d = f k
  | 0 => ⟨i, Nat.le_refl i, Nat.le_refl i, rfl⟩
  | d + 1 => by
    simp only [minSplitOver]
    by_cases hle : minSplitOver f i d ≤ f (i + d + 1)
    · rw [Nat.min_eq_left hle]
      rcases minSplitOver_exists f i d with ⟨k, h1, h2, h3⟩
      exact ⟨k, h1, by omega, h3⟩
    · have hgt : f (i + d + 1) ≤ minSplitOver f i d := by omega
      rw [Nat.min_eq_right hgt]
      exact ⟨i + d + 1, by omega, by omega, rfl⟩

/-- Argmin split index achieving `minSplitOver f i d`. -/
def argMinSplitOver (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => i
  | d + 1 =>
    let best := argMinSplitOver f i d
    if f best ≤ f (i + d + 1) then best else i + d + 1

theorem argMinSplitOver_bounds (f : Nat → Nat) (i : Nat) :
    ∀ (d : Nat), i ≤ argMinSplitOver f i d ∧ argMinSplitOver f i d ≤ i + d
  | 0 => ⟨Nat.le_refl i, Nat.le_refl i⟩
  | d + 1 => by
    simp only [argMinSplitOver]
    split
    · have ih := argMinSplitOver_bounds f i d
      omega
    · omega

theorem argMinSplitOver_eq_min (f : Nat → Nat) (i : Nat) :
    ∀ (d : Nat), f (argMinSplitOver f i d) = minSplitOver f i d
  | 0 => rfl
  | d + 1 => by
    simp only [argMinSplitOver, minSplitOver]
    have ih := argMinSplitOver_eq_min f i d
    split
    · rename_i h
      rw [ih] at h ⊢
      exact (Nat.min_eq_left h).symm
    · rename_i h
      rw [ih] at h
      have hgt : f (i + d + 1) ≤ minSplitOver f i d := by omega
      exact (Nat.min_eq_right hgt).symm

/-- Structurally recursive fuel-bounded matrix-chain DP cost recurrence. -/
def dpCostFuel (dims : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, i, j =>
    if i < j then
      minSplitOver
        (fun k => dpCostFuel dims fuel i k + dpCostFuel dims fuel (k + 1) j +
                  dims i * dims (k + 1) * dims (j + 1))
        i (j - i - 1)
    else
      0

/-- Exact matrix-chain DP cost recurrence `dpCost dims i j` (structurally recursive, kernel-reducible). -/
def dpCost (dims : Nat → Nat) (i j : Nat) : Nat :=
  dpCostFuel dims (j - i) i j

/-- Fuel irrelevance: any `fuel ≥ j - i` computes the exact same DP cost. -/
theorem dpCostFuel_eq_of_le (dims : Nat → Nat) :
    ∀ fuel i j, j - i ≤ fuel → dpCostFuel dims fuel i j = dpCost dims i j
  | 0, i, j, hle => by
    have hsub : j - i = 0 := by omega
    unfold dpCost
    rw [hsub]
  | fuel + 1, i, j, hle => by
    by_cases hlt : i < j
    · unfold dpCost
      have hsub : j - i = (j - i - 1) + 1 := by omega
      rw [hsub]
      simp only [dpCostFuel, hlt, ↓reduceIte]
      apply minSplitOver_congr
      intro k hk1 hk2
      rw [dpCostFuel_eq_of_le dims fuel i k (by omega)]
      rw [dpCostFuel_eq_of_le dims fuel (k + 1) j (by omega)]
      rw [dpCostFuel_eq_of_le dims (j - i - 1) i k (by omega)]
      rw [dpCostFuel_eq_of_le dims (j - i - 1) (k + 1) j (by omega)]
    · have hsub : j - i = 0 := by omega
      unfold dpCost
      rw [hsub]
      simp only [dpCostFuel, hlt, ↓reduceIte]

/-- Unfolding equation for `dpCost` on non-trivial intervals `i < j`. -/
theorem dpCost_unfold_lt (dims : Nat → Nat) (i j : Nat) (hij : i < j) :
    dpCost dims i j =
    minSplitOver (fun k => dpCost dims i k + dpCost dims (k + 1) j + dims i * dims (k + 1) * dims (j + 1))
      i (j - i - 1) := by
  unfold dpCost
  have hsub : j - i = (j - i - 1) + 1 := by omega
  rw [hsub]
  simp only [dpCostFuel, hij, ↓reduceIte]
  apply minSplitOver_congr
  intro k hk1 hk2
  rw [dpCostFuel_eq_of_le dims (j - i - 1) i k (by omega)]
  rw [dpCostFuel_eq_of_le dims (j - i - 1) (k + 1) j (by omega)]
  rfl

theorem dpCost_diag (dims : Nat → Nat) (i : Nat) : dpCost dims i i = 0 := by
  simp only [dpCost, Nat.sub_self, dpCostFuel]

theorem dpCost_pair (dims : Nat → Nat) (i : Nat) :
    dpCost dims i (i + 1) = dims i * dims (i + 1) * dims (i + 2) := by
  rw [dpCost_unfold_lt dims i (i + 1) (by omega)]
  have hsub : i + 1 - i - 1 = 0 := by omega
  rw [hsub]
  simp only [minSplitOver, dpCost_diag, Nat.zero_add]

/-- Bellman inequality: `dpCost dims i j` is at most the cost of any valid split `k ∈ [i, j - 1]`. -/
theorem dpCost_le_split (dims : Nat → Nat) (i k j : Nat) (hik : i ≤ k) (hkj : k < j) :
    dpCost dims i j ≤
    dpCost dims i k + dpCost dims (k + 1) j + dims i * dims (k + 1) * dims (j + 1) := by
  rw [dpCost_unfold_lt dims i j (Nat.lt_of_le_of_lt hik hkj)]
  exact minSplitOver_le _ i (j - i - 1) k hik (by omega)

/-- **Global DP Lower-Bound Optimality Theorem**:
    For EVERY parenthesization tree `t : ParenTree i j`, `dpCost dims i j ≤ parenCost dims t`. -/
theorem dpCost_le_parenCost (dims : Nat → Nat) {i j : Nat} (t : ParenTree i j) :
    dpCost dims i j ≤ parenCost dims t := by
  induction t with
  | leaf idx =>
    rw [dpCost_diag]
    exact Nat.le_refl 0
  | node hik hkj l r ihl ihr =>
    simp only [parenCost]
    have hsplit := dpCost_le_split dims _ _ _ hik hkj
    omega

/-- Structurally recursive optimal parenthesization tree builder. -/
def dpTreeFuel (dims : Nat → Nat) : (fuel i j : Nat) → i ≤ j → j - i ≤ fuel → ParenTree i j
  | 0, i, j, h, hf =>
    have heq : i = j := by omega
    heq ▸ ParenTree.leaf i
  | fuel + 1, i, j, h, hf =>
    if hlt : i < j then
      let f := fun k => dpCost dims i k + dpCost dims (k + 1) j + dims i * dims (k + 1) * dims (j + 1)
      let k := argMinSplitOver f i (j - i - 1)
      have hbounds := argMinSplitOver_bounds f i (j - i - 1)
      have hik : i ≤ k := hbounds.1
      have hkj : k < j := by omega
      ParenTree.node hik hkj
        (dpTreeFuel dims fuel i k hik (by omega))
        (dpTreeFuel dims fuel (k + 1) j (by omega) (by omega))
    else
      have heq : i = j := by omega
      heq ▸ ParenTree.leaf i

/-- Optimal parenthesization tree reconstructing a tree achieving `dpCost dims i j`. -/
def dpTree (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) : ParenTree i j :=
  dpTreeFuel dims (j - i) i j h (Nat.le_refl _)

theorem parenCost_dpTreeFuel_eq_dpCost (dims : Nat → Nat) :
    ∀ (fuel i j : Nat) (h : i ≤ j) (hf : j - i ≤ fuel),
      parenCost dims (dpTreeFuel dims fuel i j h hf) = dpCost dims i j
  | 0, i, j, h, hf => by
    have heq : i = j := by omega
    subst heq
    simp only [dpTreeFuel, parenCost, dpCost_diag]
  | fuel + 1, i, j, h, hf => by
    by_cases hlt : i < j
    · simp only [dpTreeFuel, hlt, ↓reduceDIte, parenCost]
      let f := fun k => dpCost dims i k + dpCost dims (k + 1) j + dims i * dims (k + 1) * dims (j + 1)
      let k := argMinSplitOver f i (j - i - 1)
      have hbounds := argMinSplitOver_bounds f i (j - i - 1)
      have hik : i ≤ k := hbounds.1
      have hkj : k < j := by omega
      rw [parenCost_dpTreeFuel_eq_dpCost dims fuel i k hik (by omega)]
      rw [parenCost_dpTreeFuel_eq_dpCost dims fuel (k + 1) j (by omega) (by omega)]
      rw [dpCost_unfold_lt dims i j hlt]
      exact argMinSplitOver_eq_min f i (j - i - 1)
    · have heq : i = j := by omega
      subst heq
      simp only [dpTreeFuel, Nat.lt_irrefl, ↓reduceDIte, parenCost, dpCost_diag]

/-- **DP Achievability Theorem**: The tree returned by `dpTree` achieves the exact `dpCost`. -/
theorem parenCost_dpTree_eq_dpCost (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) :
    parenCost dims (dpTree dims i j h) = dpCost dims i j :=
  parenCost_dpTreeFuel_eq_dpCost dims (j - i) i j h (Nat.le_refl _)

/-- **Full DP Optimality Theorem**: For every `i ≤ j` and every alternative parenthesization
    `t : ParenTree i j`, `parenCost dims (dpTree dims i j h) ≤ parenCost dims t`. -/
theorem dpTree_optimal (dims : Nat → Nat) {i j : Nat} (h : i ≤ j) (t : ParenTree i j) :
    parenCost dims (dpTree dims i j h) ≤ parenCost dims t := by
  rw [parenCost_dpTree_eq_dpCost dims i j h]
  exact dpCost_le_parenCost dims t

/-- **Combined Soundness & Optimality**: Over any `ExactRing`, `dpTree` simultaneously
    preserves exact matrix semantics and minimizes scalar multiplication cost. -/
theorem dpTree_sound_and_optimal (R : ExactRing) (dims : Nat → Nat)
    (M : ∀ idx, Mat R (dims idx) (dims (idx + 1))) {i j : Nat} (h : i ≤ j) (t : ParenTree i j) :
    evalParen R dims M (dpTree dims i j h) = evalLeft R dims M i j h ∧
    parenCost dims (dpTree dims i j h) ≤ parenCost dims t :=
  ⟨evalParen_eq_evalLeft R dims M (dpTree dims i j h), dpTree_optimal dims h t⟩

-- ----------------------------------------------------------------------------
-- Explicit Bottom-Up O(n³) DP Table State Machine & Preservation Invariant
-- ----------------------------------------------------------------------------

/-- State of the bottom-up O(n³) DP table for an `n`-matrix chain `[0, n - 1]`. -/
structure DpTableState where
  n : Nat
  table : Nat → Nat → Nat
  workDone : Nat

/-- Initial DP table with all entries `0` (already exact on the main diagonal `i = j`). -/
def initDpTable (n : Nat) : DpTableState where
  n := n
  table := fun _ _ => 0
  workDone := 0

/-- Table invariant up to diagonal gap `g`: every interval `[a, b]` with `b < n` and
    `b - a < g` holds the exact optimal cost `dpCost dims a b`. -/
def DpTableInv (dims : Nat → Nat) (st : DpTableState) (g : Nat) : Prop :=
  ∀ a b, a ≤ b → b < st.n → b - a < g → st.table a b = dpCost dims a b

/-- Partial-diagonal invariant: all gaps `< g` are exact, and on gap `g` all starting
    indices `a < i` are exact. -/
def DpRowInv (dims : Nat → Nat) (st : DpTableState) (g i : Nat) : Prop :=
  DpTableInv dims st g ∧
  ∀ a, a < i → a + g < st.n → st.table a (a + g) = dpCost dims a (a + g)

/-- Single bottom-up DP cell update for interval `[i, i + g]` (`g ≥ 1`), reading only
    strictly smaller sub-intervals from `st.table` and accounting for `g` split evaluations. -/
def dpCellStep (dims : Nat → Nat) (st : DpTableState) (i g : Nat) : DpTableState :=
  let j := i + g
  let best := minSplitOver
    (fun k => st.table i k + st.table (k + 1) j + dims i * dims (k + 1) * dims (j + 1))
    i (g - 1)
  { n := st.n
    table := fun a b => if a = i ∧ b = j then best else st.table a b
    workDone := st.workDone + g }

/-- State-transition preservation theorem for a single DP cell update. -/
theorem dpCellStep_preserves (dims : Nat → Nat) (st : DpTableState) (g i : Nat)
    (hg : 1 ≤ g) (hb : i + g < st.n) (hinv : DpRowInv dims st g i) :
    DpRowInv dims (dpCellStep dims st i g) g (i + 1) := by
  have htab := hinv.1
  have hrow := hinv.2
  have hbest :
      minSplitOver
        (fun k => st.table i k + st.table (k + 1) (i + g) + dims i * dims (k + 1) * dims (i + g + 1))
        i (g - 1) =
      dpCost dims i (i + g) := by
    rw [dpCost_unfold_lt dims i (i + g) (by omega)]
    have hsub : i + g - i - 1 = g - 1 := by omega
    rw [hsub]
    apply minSplitOver_congr
    intro k hk1 hk2
    rw [htab i k hk1 (by omega) (by omega)]
    rw [htab (k + 1) (i + g) (by omega) hb (by omega)]
  constructor
  · intro a b hab hbn hlt
    simp only [dpCellStep]
    have hne : ¬ (a = i ∧ b = i + g) := by omega
    simp only [hne, ↓reduceIte]
    exact htab a b hab hbn hlt
  · intro a ha han
    simp only [dpCellStep]
    by_cases hcur : a = i
    · subst hcur
      simp only [and_self, ↓reduceIte]
      exact hbest
    · have hne : ¬ (a = i ∧ a + g = i + g) := fun h => hcur h.1
      simp only [hne, ↓reduceIte]
      exact hrow a (by omega) han

/-- Fill an entire diagonal of gap `g` from `i = 0` up to `count - 1`. -/
def dpFillDiag (dims : Nat → Nat) (st : DpTableState) (g : Nat) : Nat → DpTableState
  | 0 => st
  | count + 1 => dpCellStep dims (dpFillDiag dims st g count) count g

theorem dpFillDiag_n (dims : Nat → Nat) (st : DpTableState) (g : Nat) :
    ∀ count, (dpFillDiag dims st g count).n = st.n
  | 0 => rfl
  | count + 1 => by simp only [dpFillDiag, dpCellStep, dpFillDiag_n dims st g count]

theorem dpFillDiag_work (dims : Nat → Nat) (st : DpTableState) (g : Nat) :
    ∀ count, (dpFillDiag dims st g count).workDone = st.workDone + count * g
  | 0 => by simp [dpFillDiag]
  | count + 1 => by
    simp only [dpFillDiag, dpCellStep]
    rw [dpFillDiag_work dims st g count, Nat.succ_mul, Nat.add_assoc]

theorem dpFillDiag_preserves (dims : Nat → Nat) (st : DpTableState) (g : Nat)
    (hg : 1 ≤ g) (hinv : DpTableInv dims st g) :
    ∀ count, count + g ≤ st.n → DpRowInv dims (dpFillDiag dims st g count) g count
  | 0, _ => ⟨hinv, fun _ h _ => by omega⟩
  | count + 1, hbound => by
    simp only [dpFillDiag]
    have ih := dpFillDiag_preserves dims st g hg hinv count (by omega)
    have hne : count + g < (dpFillDiag dims st g count).n := by
      rw [dpFillDiag_n]; omega
    exact dpCellStep_preserves dims (dpFillDiag dims st g count) g count hg hne ih

/-- Run the bottom-up DP table for gaps `1, 2, ..., maxGap`. -/
def dpRunGaps (dims : Nat → Nat) (n : Nat) : Nat → DpTableState
  | 0 => initDpTable n
  | g + 1 => dpFillDiag dims (dpRunGaps dims n g) (g + 1) (n - (g + 1))

theorem dpRunGaps_n (dims : Nat → Nat) (n : Nat) :
    ∀ g, (dpRunGaps dims n g).n = n
  | 0 => rfl
  | g + 1 => by simp only [dpRunGaps, dpFillDiag_n, dpRunGaps_n dims n g]

theorem dpRunGaps_inv (dims : Nat → Nat) (n : Nat) :
    ∀ g, g < n → DpTableInv dims (dpRunGaps dims n g) (g + 1)
  | 0, _ => by
    intro a b hab _ hlt
    have heq : a = b := by omega
    subst heq
    simp only [dpRunGaps, initDpTable, dpCost_diag]
  | g + 1, hg => by
    have ih := dpRunGaps_inv dims n g (by omega)
    have hrow := dpFillDiag_preserves dims (dpRunGaps dims n g) (g + 1) (by omega) ih
      (n - (g + 1)) (by rw [dpRunGaps_n]; omega)
    intro a b hab hbn hlt
    by_cases hgap : b - a < g + 1
    · exact hrow.1 a b hab hbn hgap
    · have hbeq : b = a + (g + 1) := by omega
      subst hbeq
      have hna : a < n - (g + 1) := by
        rw [dpRunGaps_n] at hbn; omega
      exact hrow.2 a hna hbn

/-- Full bottom-up DP execution for an `n`-matrix chain (`n ≥ 1`). -/
def runBottomUpDp (dims : Nat → Nat) (n : Nat) : DpTableState :=
  dpRunGaps dims n (n - 1)

/-- **Bottom-Up Table Soundness Theorem**: After running the O(n³) bottom-up DP table on
    `n ≥ 1` matrices, cell `(0, n - 1)` holds the exact optimal cost `dpCost dims 0 (n - 1)`. -/
theorem runBottomUpDp_sound (dims : Nat → Nat) (n : Nat) (hn : 1 ≤ n) :
    (runBottomUpDp dims n).table 0 (n - 1) = dpCost dims 0 (n - 1) := by
  have hinv := dpRunGaps_inv dims n (n - 1) (by omega)
  have hn_eq : (dpRunGaps dims n (n - 1)).n = n := dpRunGaps_n dims n (n - 1)
  exact hinv 0 (n - 1) (by omega) (by rw [hn_eq]; omega) (by omega)

-- ============================================================================
-- SECTION 4: Chunk-50 Linearization & O(N) Total Work Bound
-- ============================================================================

/-- Fixed chunk size `50` bounding each local O(n³) DP subproblem. -/
def CHUNK_SIZE : Nat := 50

/-- Exact number of inner-loop split evaluations performed by `dpRunGaps dims n g`. -/
def dpWorkUpTo (n : Nat) : Nat → Nat
  | 0 => 0
  | g + 1 => dpWorkUpTo n g + (n - (g + 1)) * (g + 1)

/-- Exact total split evaluations performed by O(n³) DP on an `n`-matrix chain. -/
def dpWork (n : Nat) : Nat := dpWorkUpTo n (n - 1)

/-- The bottom-up DP table machine executes **exactly** `dpWorkUpTo n g` split evaluations. -/
theorem dpRunGaps_work_eq (dims : Nat → Nat) (n : Nat) :
    ∀ g, (dpRunGaps dims n g).workDone = dpWorkUpTo n g
  | 0 => rfl
  | g + 1 => by
    simp only [dpRunGaps, dpWorkUpTo]
    rw [dpFillDiag_work, dpRunGaps_work_eq dims n g]

theorem runBottomUpDp_work_eq (dims : Nat → Nat) (n : Nat) :
    (runBottomUpDp dims n).workDone = dpWork n :=
  dpRunGaps_work_eq dims n (n - 1)

/-- Helper identity relating `dpWorkUpTo (n + 1) g` to `dpWorkUpTo n g`. -/
theorem dpWorkUpTo_succ (n : Nat) :
    ∀ g, g ≤ n → dpWorkUpTo (n + 1) g = dpWorkUpTo n g + g * (g + 1) / 2
  | 0, _ => rfl
  | g + 1, hle => by
    simp only [dpWorkUpTo]
    rw [dpWorkUpTo_succ n g (by omega)]
    have hsub : n + 1 - (g + 1) = (n - (g + 1)) + 1 := by omega
    rw [hsub, Nat.add_mul, Nat.one_mul]
    have htri : (g + 1) * (g + 2) / 2 = g * (g + 1) / 2 + (g + 1) := by
      have h2 : (g + 1) * (g + 2) = g * (g + 1) + 2 * (g + 1) := by
        calc
          (g + 1) * (g + 2) = (g + 1) * g + (g + 1) * 2 := Nat.mul_add (g + 1) g 2
          _ = g * (g + 1) + 2 * (g + 1) := by rw [Nat.mul_comm (g + 1) g, Nat.mul_comm (g + 1) 2]
      rw [h2, Nat.mul_comm 2 (g + 1), Nat.add_mul_div_right _ _ (by omega)]
    rw [htri]
    omega

/-- Exact closed-form recurrence step for `dpWork`. -/
theorem dpWork_succ (n : Nat) :
    dpWork (n + 1) = dpWork n + n * (n + 1) / 2 := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold dpWork
    have h1 : m + 1 + 1 - 1 = m + 1 := by omega
    have h2 : m + 1 - 1 = m := by omega
    rw [h1, h2]
    simp only [dpWorkUpTo]
    have hzero : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [hzero, Nat.one_mul]
    rw [dpWorkUpTo_succ (m + 1) m (by omega)]
    have htri : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have h3 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
        calc
          (m + 1) * (m + 2) = (m + 1) * m + (m + 1) * 2 := Nat.mul_add (m + 1) m 2
          _ = m * (m + 1) + 2 * (m + 1) := by rw [Nat.mul_comm (m + 1) m, Nat.mul_comm (m + 1) 2]
      rw [h3, Nat.mul_comm 2 (m + 1), Nat.add_mul_div_right _ _ (by omega)]
    rw [htri]
    omega

/-- Elementary divisibility lemma: `2 ∣ k * (k + 1)`. -/
theorem two_dvd_mul_succ (k : Nat) : 2 ∣ k * (k + 1) := by
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · refine ⟨(k / 2) * (k + 1), ?_⟩
    have hk : k = 2 * (k / 2) := by omega
    calc
      k * (k + 1) = (2 * (k / 2)) * (k + 1) := by rw [← hk]
      _ = 2 * ((k / 2) * (k + 1)) := Nat.mul_assoc 2 (k / 2) (k + 1)
  · refine ⟨k * ((k + 1) / 2), ?_⟩
    have hkp1 : k + 1 = 2 * ((k + 1) / 2) := by omega
    calc
      k * (k + 1) = k * (2 * ((k + 1) / 2)) := by rw [← hkp1]
      _ = 2 * (k * ((k + 1) / 2)) := Nat.mul_left_comm k 2 ((k + 1) / 2)

/-- Exact closed-form cubic identity: `6 * dpWork n = n * (n - 1) * (n + 1)` for all `n : Nat`. -/
theorem six_mul_dpWork (n : Nat) :
    6 * dpWork n = n * (n - 1) * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [dpWork_succ, Nat.mul_add, ih]
    rcases two_dvd_mul_succ k with ⟨q, hq⟩
    have hdiv : k * (k + 1) / 2 = q := by
      rw [hq, Nat.mul_div_right q (by omega)]
    rw [hdiv]
    have h6q : 6 * q = 3 * (k * (k + 1)) := by omega
    rw [h6q]
    cases k with
    | zero => rfl
    | succ m =>
      have hs1 : m + 1 - 1 = m := by omega
      have hs2 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hs1, hs2]
      calc
        (m + 1) * m * (m + 2) + 3 * ((m + 1) * (m + 2))
            = m * ((m + 1) * (m + 2)) + 3 * ((m + 1) * (m + 2)) := by
              rw [Nat.mul_comm (m + 1) m, Nat.mul_assoc]
        _ = (m + 3) * ((m + 1) * (m + 2)) := (Nat.add_mul m 3 _).symm
        _ = ((m + 1) * (m + 2)) * (m + 3) := Nat.mul_comm _ _
        _ = (m + 2) * (m + 1) * (m + 3) := by rw [Nat.mul_comm (m + 1) (m + 2)]

/-- Exact O(n³) upper bound on single-chunk DP work. -/
theorem dpWork_le_cube (n : Nat) : 6 * dpWork n ≤ n * n * n := by
  rw [six_mul_dpWork]
  cases n with
  | zero => exact Nat.le_refl 0
  | succ k =>
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have h1 : k * (k + 2) ≤ (k + 1) * (k + 1) := by
      calc
        k * (k + 2) = k * k + 2 * k := by rw [Nat.mul_add, Nat.mul_comm k 2]
        _ ≤ k * k + 2 * k + 1 := Nat.le_succ _
        _ = (k + 1) * (k + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
    calc
      (k + 1) * k * (k + 2) = (k + 1) * (k * (k + 2)) := Nat.mul_assoc _ _ _
      _ ≤ (k + 1) * ((k + 1) * (k + 1)) := Nat.mul_le_mul_left (k + 1) h1
      _ = (k + 1) * (k + 1) * (k + 1) := (Nat.mul_assoc _ _ _).symm

/-- Monotonicity of `dpWork`. -/
theorem dpWork_mono {m n : Nat} (h : m ≤ n) : dpWork m ≤ dpWork n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [dpWork_succ]
    omega

/-- Exact work for a full 50-matrix chunk: `dpWork 50 = 20825`. -/
theorem dpWork_50 : dpWork CHUNK_SIZE = 20825 := rfl

/-- Any chunk of size `n ≤ 50` executes at most `20825` split evaluations. -/
theorem dpWork_chunk50_cap {n : Nat} (hn : n ≤ CHUNK_SIZE) : dpWork n ≤ 20825 :=
  Nat.le_trans (dpWork_mono hn) (by rw [dpWork_50]; exact Nat.le_refl _)

/-- Linear per-matrix bound within any chunk of size `n ≤ 50`: `dpWork n ≤ 417 * n`. -/
theorem dpWork_le_417_mul {n : Nat} (hn : n ≤ CHUNK_SIZE) : dpWork n ≤ 417 * n := by
  have h6 := six_mul_dpWork n
  have hbound : (n - 1) * (n + 1) ≤ 2502 := by
    have h1 : n - 1 ≤ 49 := by unfold CHUNK_SIZE at hn; omega
    have h2 : n + 1 ≤ 51 := by unfold CHUNK_SIZE at hn; omega
    have h3 : (n - 1) * (n + 1) ≤ 49 * 51 := Nat.mul_le_mul h1 h2
    omega
  have hmul : n * ((n - 1) * (n + 1)) ≤ n * 2502 := Nat.mul_le_mul_left n hbound
  have hassoc : n * (n - 1) * (n + 1) = n * ((n - 1) * (n + 1)) := Nat.mul_assoc n (n - 1) (n + 1)
  omega

/-- Number of chunks of size `≤ 50` needed to cover `N` matrices. -/
def numChunks (N : Nat) : Nat := (N + CHUNK_SIZE - 1) / CHUNK_SIZE

/-- Total DP split evaluations across all chunks of size `≤ 50` for an `N`-matrix chain. -/
def chunkedDpWork (N : Nat) : Nat :=
  (N / CHUNK_SIZE) * dpWork CHUNK_SIZE + dpWork (N % CHUNK_SIZE)

/-- Total work combining per-chunk DP split evaluations and linear chunk-level reductions. -/
def totalChunk50Work (N : Nat) : Nat :=
  chunkedDpWork N + numChunks N

/-- **O(N) Linear DP Work Theorem**: For EVERY `N : Nat`, chunk-50 matrix-chain DP performs
    at most `417 * N` split evaluations (strictly linear in `N`). -/
theorem chunkedDpWork_le_linear (N : Nat) : chunkedDpWork N ≤ 417 * N := by
  unfold chunkedDpWork
  have hrem_lt : N % CHUNK_SIZE ≤ CHUNK_SIZE := Nat.le_of_lt (Nat.mod_lt N (by decide))
  have hrem := dpWork_le_417_mul hrem_lt
  have h50 : dpWork CHUNK_SIZE ≤ 417 * CHUNK_SIZE := by rw [dpWork_50]; decide
  have hfull : (N / CHUNK_SIZE) * dpWork CHUNK_SIZE ≤ (N / CHUNK_SIZE) * (417 * CHUNK_SIZE) :=
    Nat.mul_le_mul_left (N / CHUNK_SIZE) h50
  have hdiv : CHUNK_SIZE * (N / CHUNK_SIZE) + N % CHUNK_SIZE = N := Nat.div_add_mod N CHUNK_SIZE
  have hcomm : (N / CHUNK_SIZE) * (417 * CHUNK_SIZE) = 417 * (CHUNK_SIZE * (N / CHUNK_SIZE)) := by
    calc
      (N / CHUNK_SIZE) * (417 * CHUNK_SIZE)
          = (N / CHUNK_SIZE) * (CHUNK_SIZE * 417) := by rw [Nat.mul_comm 417 CHUNK_SIZE]
      _ = ((N / CHUNK_SIZE) * CHUNK_SIZE) * 417 := (Nat.mul_assoc _ _ _).symm
      _ = (CHUNK_SIZE * (N / CHUNK_SIZE)) * 417 := by rw [Nat.mul_comm (N / CHUNK_SIZE) CHUNK_SIZE]
      _ = 417 * (CHUNK_SIZE * (N / CHUNK_SIZE)) := Nat.mul_comm _ _
  calc
    (N / CHUNK_SIZE) * dpWork CHUNK_SIZE + dpWork (N % CHUNK_SIZE)
        ≤ (N / CHUNK_SIZE) * (417 * CHUNK_SIZE) + 417 * (N % CHUNK_SIZE) := Nat.add_le_add hfull hrem
    _ = 417 * (CHUNK_SIZE * (N / CHUNK_SIZE)) + 417 * (N % CHUNK_SIZE) := by rw [hcomm]
    _ = 417 * (CHUNK_SIZE * (N / CHUNK_SIZE) + N % CHUNK_SIZE) := (Nat.mul_add 417 _ _).symm
    _ = 417 * N := by rw [hdiv]

/-- `numChunks N ≤ N` for all `N : Nat`. -/
theorem numChunks_le (N : Nat) : numChunks N ≤ N := by
  unfold numChunks CHUNK_SIZE
  omega

/-- **O(N) Total Work Bound**: Including chunk-level reduction steps, total work is
    bounded by `418 * N` for all `N : Nat`. -/
theorem totalChunk50Work_le_linear (N : Nat) : totalChunk50Work N ≤ 418 * N := by
  unfold totalChunk50Work
  have h1 := chunkedDpWork_le_linear N
  have h2 := numChunks_le N
  omega

/-- Structurally recursive chunk-50 linearized parenthesization tree builder. -/
def chunk50TreeFuel (dims : Nat → Nat) : (fuel i j : Nat) → i ≤ j → j - i ≤ fuel → ParenTree i j
  | 0, i, j, h, hf =>
    have heq : i = j := by omega
    heq ▸ ParenTree.leaf i
  | fuel + 1, i, j, h, hf =>
    if hsmall : j - i < CHUNK_SIZE then
      dpTree dims i j h
    else
      have hsplit : i + CHUNK_SIZE - 1 < j := by unfold CHUNK_SIZE at *; omega
      have hle1 : i ≤ i + CHUNK_SIZE - 1 := by unfold CHUNK_SIZE; omega
      have hle2 : (i + CHUNK_SIZE - 1) + 1 ≤ j := by omega
      ParenTree.node hle1 hsplit
        (dpTree dims i (i + CHUNK_SIZE - 1) hle1)
        (chunk50TreeFuel dims fuel ((i + CHUNK_SIZE - 1) + 1) j hle2 (by unfold CHUNK_SIZE at *; omega))

/-- Build a chunk-50 linearized parenthesization tree over `[i, j]`:
    if `j - i + 1 ≤ 50`, apply optimal `dpTree`; otherwise split off a leading 50-matrix
    optimal DP chunk `[i, i + 49]` and recurse on `[i + 50, j]`. -/
def chunk50Tree (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) : ParenTree i j :=
  chunk50TreeFuel dims (j - i) i j h (Nat.le_refl _)

/-- **Chunk-50 End-to-End Semantic Equivalence**: Over any `ExactRing`, evaluating a matrix
    chain with `chunk50Tree` produces the exact same matrix as canonical left-to-right
    multiplication (and as global optimal `dpTree`). -/
theorem evalParen_chunk50Tree_eq_evalLeft (R : ExactRing) (dims : Nat → Nat)
    (M : ∀ idx, Mat R (dims idx) (dims (idx + 1))) (i j : Nat) (h : i ≤ j) :
    evalParen R dims M (chunk50Tree dims i j h) = evalLeft R dims M i j h :=
  evalParen_eq_evalLeft R dims M (chunk50Tree dims i j h)

theorem evalParen_chunk50Tree_eq_dpTree (R : ExactRing) (dims : Nat → Nat)
    (M : ∀ idx, Mat R (dims idx) (dims (idx + 1))) (i j : Nat) (h : i ≤ j) :
    evalParen R dims M (chunk50Tree dims i j h) = evalParen R dims M (dpTree dims i j h) :=
  evalParen_equiv R dims M (chunk50Tree dims i j h) (dpTree dims i j h)

-- ============================================================================
-- SECTION 5: IEEE-754 Binary64 Non-Associativity Counterexample
-- ============================================================================

/-- Constructive finite IEEE-754 binary64 (53-bit significand) floating-point model
    representing `(-1)^neg * sig * 2^exp` with `sig < 2^53`. -/
structure F64 where
  neg : Bool
  sig : Nat
  exp : Int
  deriving DecidableEq

/-- Structurally recursive bit-length helper (handles all `n < 2^fuel`). -/
def bitLenFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else 1 + bitLenFuel fuel (n / 2)

/-- Bit-length of a natural number (exact for all `n < 2^256`). -/
def bitLen (n : Nat) : Nat := bitLenFuel 256 n

/-- Round a non-negative dyadic `m * 2^e` to 53-bit significand precision using
    IEEE-754 round-to-nearest-ties-to-even (RN-even). -/
def roundTo53 (neg : Bool) (m : Nat) (e : Int) : F64 :=
  if m = 0 then
    { neg := false, sig := 0, exp := 0 }
  else
    let bl := bitLen m
    if bl ≤ 53 then
      { neg := neg, sig := m, exp := e }
    else
      let shift := bl - 53
      let denom := 2 ^ shift
      let half := 2 ^ (shift - 1)
      let q := m / denom
      let rem := m % denom
      let qRounded :=
        if rem > half then q + 1
        else if rem < half then q
        else if q % 2 = 1 then q + 1
        else q
      let e' : Int := e + Int.ofNat shift
      if qRounded = 2 ^ 53 then
        { neg := neg, sig := 2 ^ 52, exp := e' + 1 }
      else
        { neg := neg, sig := qRounded, exp := e' }

/-- Exact dyadic value comparison for two `F64` numbers (canonicalized by shifting the
    larger exponent down to `min x.exp y.exp`). -/
def f64ValEq (x y : F64) : Bool :=
  if x.sig = 0 ∧ y.sig = 0 then
    true
  else if x.sig = 0 ∨ y.sig = 0 then
    false
  else if x.neg ≠ y.neg then
    false
  else if x.exp ≥ y.exp then
    x.sig * 2 ^ (x.exp - y.exp).toNat == y.sig
  else
    y.sig * 2 ^ (y.exp - x.exp).toNat == x.sig

/-- IEEE-754 binary64 RN-even addition. -/
def f64Add (x y : F64) : F64 :=
  if x.sig = 0 then y
  else if y.sig = 0 then x
  else
    let eMin := if x.exp ≤ y.exp then x.exp else y.exp
    let mx : Nat := x.sig * 2 ^ (x.exp - eMin).toNat
    let my : Nat := y.sig * 2 ^ (y.exp - eMin).toNat
    if x.neg == y.neg then
      roundTo53 x.neg (mx + my) eMin
    else if mx ≥ my then
      roundTo53 x.neg (mx - my) eMin
    else
      roundTo53 y.neg (my - mx) eMin

/-- IEEE-754 binary64 RN-even multiplication. -/
def f64Mul (x y : F64) : F64 :=
  if x.sig = 0 ∨ y.sig = 0 then
    { neg := false, sig := 0, exp := 0 }
  else
    roundTo53 (x.neg != y.neg) (x.sig * y.sig) (x.exp + y.exp)

def f64Zero : F64 := { neg := false, sig := 0, exp := 0 }
def f64One : F64 := { neg := false, sig := 1, exp := 0 }
def f64Pow2 (k : Nat) : F64 := { neg := false, sig := 1, exp := Int.ofNat k }

/-- Finite sum over `Fin n` in `F64` (left-to-right accumulation). -/
def f64FinSum : (n : Nat) → (Fin n → F64) → F64
  | 0, _ => f64Zero
  | n + 1, f => f64Add (f64FinSum n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Rectangular matrix over `F64`. -/
structure F64Mat (m n : Nat) where
  entry : Fin m → Fin n → F64

/-- Standard triple-loop matrix multiplication over `F64`. -/
def f64MatMul {m k n : Nat} (A : F64Mat m k) (B : F64Mat k n) : F64Mat m n where
  entry i j := f64FinSum k (fun t => f64Mul (A.entry i t) (B.entry t j))

/-- Evaluate a parenthesization tree over `F64`. -/
def evalParenF64 (dims : Nat → Nat)
    (M : ∀ idx, F64Mat (dims idx) (dims (idx + 1))) :
    {i j : Nat} → ParenTree i j → F64Mat (dims i) (dims (j + 1))
  | _, _, .leaf i => M i
  | _, _, .node _ _ l r => f64MatMul (evalParenF64 dims M l) (evalParenF64 dims M r)

/-- Canonical left-associated evaluation over `F64`. -/
def evalLeftF64 (dims : Nat → Nat)
    (M : ∀ idx, F64Mat (dims idx) (dims (idx + 1)))
    (i j : Nat) (h : i ≤ j) : F64Mat (dims i) (dims (j + 1)) :=
  evalParenF64 dims M (leftAssocTree i j h)

-- Concrete 3-matrix counterexample chain:
--   A : 3×2 (each row is [1, 1])
--   B : 2×2 ([[2^53, 0], [1, 1]])
--   C : 2×1 ([[1], [1]])
-- Dimensions: dims = [3, 2, 2, 1]
--   Left-assoc  (A * B) * C costs 3*2*2 + 3*2*1 = 18 scalar multiplies -> entry = 2^53
--   Right-assoc A * (B * C) costs 2*2*1 + 3*2*1 = 10 scalar multiplies -> entry = 2^53 + 2
-- DP strictly chooses A * (B * C) (cost 10 < 18), changing the IEEE-754 binary64 result!

def cexDims : Nat → Nat
  | 0 => 3
  | 1 => 2
  | 2 => 2
  | 3 => 1
  | _ => 1

def cexMatA : F64Mat 3 2 where
  entry _ _ := f64One

def cexMatB : F64Mat 2 2 where
  entry i j :=
    match i.val, j.val with
    | 0, 0 => f64Pow2 53
    | 0, 1 => f64Zero
    | 1, 0 => f64One
    | _, _ => f64One

def cexMatC : F64Mat 2 1 where
  entry _ _ := f64One

def cexChainF64 : ∀ idx, F64Mat (cexDims idx) (cexDims (idx + 1))
  | 0 => cexMatA
  | 1 => cexMatB
  | 2 => cexMatC
  | _ => ⟨fun _ _ => f64One⟩

/-- **Negative Control 1**: IEEE-754 binary64 addition is NOT associative:
    `(2^53 + 1) + 1 ≠ 2^53 + (1 + 1)`. -/
theorem f64Add_not_assoc :
    f64ValEq (f64Add (f64Add (f64Pow2 53) f64One) f64One)
             (f64Add (f64Pow2 53) (f64Add f64One f64One)) = false := by
  decide

/-- **Negative Control 2**: IEEE-754 binary64 matrix multiplication is NOT associative:
    `((A * B) * C)[0,0] = 2^53 ≠ 2^53 + 2 = (A * (B * C))[0,0]`. -/
theorem f64MatMul_not_assoc :
    f64ValEq
      ((f64MatMul (f64MatMul cexMatA cexMatB) cexMatC).entry ⟨0, by decide⟩ ⟨0, by decide⟩)
      ((f64MatMul cexMatA (f64MatMul cexMatB cexMatC)).entry ⟨0, by decide⟩ ⟨0, by decide⟩) =
    false := by
  decide

/-- **Negative Control 3**: Matrix-chain DP strictly reduces multiply cost (`10 < 18`) on
    `cexDims`, yet `dpTree` produces a DIFFERENT IEEE-754 binary64 matrix than `evalLeftF64`! -/
theorem dpTree_unsound_on_f64 :
    dpCost cexDims 0 2 = 10 ∧
    parenCost cexDims (leftAssocTree 0 2 (by decide)) = 18 ∧
    f64ValEq
      ((evalParenF64 cexDims cexChainF64 (dpTree cexDims 0 2 (by decide))).entry
        ⟨0, by decide⟩ ⟨0, by decide⟩)
      ((evalLeftF64 cexDims cexChainF64 0 2 (by decide)).entry
        ⟨0, by decide⟩ ⟨0, by decide⟩) = false := by
  decide

-- ============================================================================
-- SECTION 6: Additional Negative-Control Refutations & Executable Witnesses
-- ============================================================================

/-- Classic CLRS 6-matrix benchmark dimensions `[30, 35, 15, 5, 10, 20, 25]`. -/
def clrsDims : Nat → Nat
  | 0 => 30
  | 1 => 35
  | 2 => 15
  | 3 => 5
  | 4 => 10
  | 5 => 20
  | 6 => 25
  | _ => 1

/-- 4-matrix benchmark `[40, 20, 30, 10, 30]`. -/
def bench4Dims : Nat → Nat
  | 0 => 40
  | 1 => 20
  | 2 => 30
  | 3 => 10
  | 4 => 30
  | _ => 1

/-- 3-matrix benchmark `[10, 30, 5, 60]`. -/
def bench3Dims : Nat → Nat
  | 0 => 10
  | 1 => 30
  | 2 => 5
  | 3 => 60
  | _ => 1

/-- **Negative Control 4**: Left-to-right parenthesization is NOT optimal on the CLRS
    6-matrix chain (`dpCost = 15125 < 42000 = parenCost leftAssocTree`). -/
theorem leftAssoc_not_optimal_clrs :
    dpCost clrsDims 0 5 < parenCost clrsDims (leftAssocTree 0 5 (by decide)) := by
  decide

/-- **Negative Control 5**: Unchunked O(n³) DP violates the `417 * N` linear work bound
    already at `N = 60` (`dpWork 60 = 35990 > 25020 = 417 * 60`). -/
theorem unchunked_dpWork_not_linear_at_60 :
    ¬ (dpWork 60 ≤ 417 * 60) := by
  decide

/-- **Negative Control 6**: Right-associated parenthesization is strictly suboptimal on
    `[10, 30, 5, 60]` (`dpCost = 4500 < 27000 = parenCost rightAssocTree`). -/
theorem rightAssoc_not_optimal_bench3 :
    dpCost bench3Dims 0 2 < parenCost bench3Dims (rightAssocTree 0 2 (by decide)) := by
  decide

-- Concrete Executable Witnesses (`rfl` / `decide`)

/-- Witness 1: CLRS 6-matrix optimal cost is `15125`. -/
theorem witness_clrs_dpCost : dpCost clrsDims 0 5 = 15125 := rfl

/-- Witness 2: Bottom-up DP table machine reproduces exact CLRS optimal cost `15125`
    in `dpWork 6 = 35` split evaluations. -/
theorem witness_clrs_bottomup_table :
    (runBottomUpDp clrsDims 6).table 0 5 = 15125 ∧
    (runBottomUpDp clrsDims 6).workDone = 35 := by
  decide

/-- Witness 3: 4-matrix benchmark optimal cost is `26000`. -/
theorem witness_bench4_dpCost : dpCost bench4Dims 0 3 = 26000 := rfl

/-- Witness 4: 3-matrix benchmark optimal cost is `4500`. -/
theorem witness_bench3_dpCost : dpCost bench3Dims 0 2 = 4500 := rfl

/-- Witness 5: Chunk-50 speedup at `N = 100` (`41650` vs `166650`, 4× reduction). -/
theorem witness_chunk50_speedup_100 :
    chunkedDpWork 100 = 41650 ∧ dpWork 100 = 166650 ∧ chunkedDpWork 100 < dpWork 100 := by
  decide

/-- Witness 6: Chunk-50 speedup at `N = 1000` (`416500` vs `166666500`, 400× reduction). -/
theorem witness_chunk50_speedup_1000 :
    chunkedDpWork 1000 = 416500 ∧ dpWork 1000 = 166666500 ∧ totalChunk50Work 1000 = 416520 := by
  have h6 := six_mul_dpWork 1000
  have hc : chunkedDpWork 1000 = 416500 := rfl
  have ht : totalChunk50Work 1000 = 416520 := rfl
  omega

/-- Concrete integer matrix chain matching `cexDims` (`[3, 2, 2, 1]`) with `2^53` entry,
    demonstrating exact equality over `intRing` where `F64` fails. -/
def cexChainInt : ∀ idx, Mat intRing (cexDims idx) (cexDims (idx + 1))
  | 0 => ⟨fun _ _ => (1 : Int)⟩
  | 1 => ⟨fun i j =>
      match i.val, j.val with
      | 0, 0 => (2 : Int) ^ 53
      | 0, 1 => (0 : Int)
      | 1, 0 => (1 : Int)
      | _, _ => (1 : Int)⟩
  | 2 => ⟨fun _ _ => (1 : Int)⟩
  | _ => ⟨fun _ _ => (1 : Int)⟩

/-- Witness 7: Over `intRing`, `dpTree` and `evalLeft` agree identically on the exact same
    `2^53` matrix chain (`9007199254740994 = 2^53 + 2`). -/
theorem witness_int_exact_equiv_on_cex :
    (evalParen intRing cexDims cexChainInt (dpTree cexDims 0 2 (by decide))).entry
      ⟨0, by decide⟩ ⟨0, by decide⟩ = (9007199254740994 : Int) ∧
    (evalLeft intRing cexDims cexChainInt 0 2 (by decide)).entry
      ⟨0, by decide⟩ ⟨0, by decide⟩ = (9007199254740994 : Int) :=
  ⟨rfl, rfl⟩

/-- Witness 8: `dpTree` achieves `parenCost = 15125` on the CLRS 6-matrix chain. -/
theorem witness_clrs_dpTree_cost :
    parenCost clrsDims (dpTree clrsDims 0 5 (by decide)) = 15125 := rfl

end MatrixChainDp50LinearChunkSound
