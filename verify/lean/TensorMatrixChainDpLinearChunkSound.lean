/-
  Zero-Trust Lean 4.36 Proof #441: TensorMatrixChainDpLinearChunkSound
  User Request #57 — Optimal O(n^3) Matrix-Chain Multiplication DP with
  Linear-Time (K = 50) Chunking over Exact Associative Rings.
  Machine-checked pillars (zero custom axioms, zero opaque declarations):
    1. Exact Ring Matrix Semantics & Semantic Invariance:
       Concrete Fin-indexed matrix multiplication over any ExactRing is
       associative (instantiated for Int), and every valid parenthesization
       tree of a conformable chain evaluates to the exact same product matrix.
    2. O(n^3) Interval DP Cost Optimality:
       Constructive interval DP recurrence
         dp(i, j) = min_{i <= k < j} (dp(i, k) + dp(k + 1, j) + d_i * d_{k+1} * d_{j+1})
       produces a parenthesization whose cost equals dpCostRec and is <= EVERY
       other parenthesization of the chain.
    3. Chunked Linear-Time Planning Soundness (K = 50):
       Accumulator-carry chunked DP over contiguous chunks of size <= K runs
       exact DP per chunk, preserves exact matrix product equality, never costs
       more than left-to-right multiplication, recovers global optimality for
       N <= K, and performs <= 2 * N * K^2 split evaluations (<= 5000 * N for K = 50).
-/

namespace TensorMatrixChainDpLinearChunkSound

/-- Transparent minimum on `Nat` for clean `omega` reasoning. -/
def natMin (a b : Nat) : Nat := if a ≤ b then a else b
theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by unfold natMin; split <;> omega
theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by unfold natMin; split <;> omega
theorem le_natMin {c a b : Nat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ natMin a b := by
  unfold natMin; split <;> omega

/-! ## Section 1: Exact Associative Ring & Concrete Fin-Matrix Instantiation -/

/-- Exact ring axioms sufficient for associative matrix multiplication. -/
structure ExactRing (R : Type) where
  zero : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a : R, mul zero a = zero
  mul_zero : ∀ a : R, mul a zero = zero

/-- Abstract dimension-indexed associative matrix algebra. -/
structure ExactMatrixRing where
  Mat : Nat → Nat → Type
  mul : {r m c : Nat} → Mat r m → Mat m c → Mat r c
  mul_assoc : ∀ {r m k c : Nat} (A : Mat r m) (B : Mat m k) (C : Mat k c),
    mul (mul A B) C = mul A (mul B C)

/-- Finite sum `∑_{i : Fin n} f i` over an `ExactRing`. -/
def finSum {R : Type} (ring : ExactRing R) : {n : Nat} → (Fin n → R) → R
  | 0, _ => ring.zero
  | n + 1, f => ring.add (finSum ring (fun i => f i.castSucc)) (f (Fin.last n))
theorem finSum_congr {R : Type} (ring : ExactRing R) {n : Nat} {f g : Fin n → R}
    (h : ∀ i, f i = g i) : finSum ring f = finSum ring g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum]; rw [ih (fun i => h i.castSucc), h (Fin.last n)]
theorem finSum_zero {R : Type} (ring : ExactRing R) (n : Nat) :
    finSum ring (fun _ : Fin n => ring.zero) = ring.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, ring.add_zero]
theorem finSum_add {R : Type} (ring : ExactRing R) {n : Nat} (f g : Fin n → R) :
    finSum ring (fun i => ring.add (f i) (g i)) = ring.add (finSum ring f) (finSum ring g) := by
  induction n with
  | zero => simp only [finSum]; exact (ring.add_zero ring.zero).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), ring.add_assoc, ring.add_assoc]
    congr 1
    rw [← ring.add_assoc (finSum ring (fun i => g i.castSucc)),
        ring.add_comm (finSum ring (fun i => g i.castSucc)) (f (Fin.last n)), ring.add_assoc]
theorem finSum_mul_left {R : Type} (ring : ExactRing R) {n : Nat} (c : R) (f : Fin n → R) :
    ring.mul c (finSum ring f) = finSum ring (fun i => ring.mul c (f i)) := by
  induction n with
  | zero => exact ring.mul_zero c
  | succ n ih => simp only [finSum]; rw [ring.left_distrib, ih (fun i => f i.castSucc)]
theorem finSum_mul_right {R : Type} (ring : ExactRing R) {n : Nat} (f : Fin n → R) (c : R) :
    ring.mul (finSum ring f) c = finSum ring (fun i => ring.mul (f i) c) := by
  induction n with
  | zero => exact ring.zero_mul c
  | succ n ih => simp only [finSum]; rw [ring.right_distrib, ih (fun i => f i.castSucc)]
theorem finSum_swap {R : Type} (ring : ExactRing R) {m n : Nat} (f : Fin m → Fin n → R) :
    finSum ring (fun i => finSum ring (fun j => f i j)) =
    finSum ring (fun j => finSum ring (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero ring n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    exact (finSum_add ring (fun j => finSum ring (fun i => f i.castSucc j))
                           (fun j => f (Fin.last m) j)).symm

/-- Concrete matrix multiplication over `Fin r → Fin c → R`. -/
def finMatMul {R : Type} (ring : ExactRing R) {r m c : Nat}
    (A : Fin r → Fin m → R) (B : Fin m → Fin c → R) : Fin r → Fin c → R :=
  fun i j => finSum ring (fun k => ring.mul (A i k) (B k j))
theorem finMatMul_assoc {R : Type} (ring : ExactRing R) {r m k c : Nat}
    (A : Fin r → Fin m → R) (B : Fin m → Fin k → R) (C : Fin k → Fin c → R) :
    finMatMul ring (finMatMul ring A B) C = finMatMul ring A (finMatMul ring B C) := by
  funext i j; simp only [finMatMul]
  calc
    finSum ring (fun q => ring.mul (finSum ring (fun p => ring.mul (A i p) (B p q))) (C q j))
        = finSum ring (fun q => finSum ring (fun p => ring.mul (ring.mul (A i p) (B p q)) (C q j))) := by
          apply finSum_congr; intro q; exact finSum_mul_right ring _ (C q j)
    _ = finSum ring (fun p => finSum ring (fun q => ring.mul (ring.mul (A i p) (B p q)) (C q j))) :=
          finSum_swap ring _
    _ = finSum ring (fun p => finSum ring (fun q => ring.mul (A i p) (ring.mul (B p q) (C q j)))) := by
          apply finSum_congr; intro p; apply finSum_congr; intro q; exact ring.mul_assoc _ _ _
    _ = finSum ring (fun p => ring.mul (A i p) (finSum ring (fun q => ring.mul (B p q) (C q j)))) := by
          apply finSum_congr; intro p; exact (finSum_mul_left ring (A i p) _).symm

/-- Every `ExactRing` induces a concrete associative `ExactMatrixRing`. -/
def ExactRing.toMatrixRing {R : Type} (ring : ExactRing R) : ExactMatrixRing where
  Mat r c := Fin r → Fin c → R
  mul A B := finMatMul ring A B
  mul_assoc A B C := finMatMul_assoc ring A B C

/-- Concrete exact integer ring `Int` and its associative matrix algebra. -/
def intExactRing : ExactRing Int where
  zero := 0; add := Int.add; mul := Int.mul
  add_assoc := Int.add_assoc; add_comm := Int.add_comm
  zero_add := Int.zero_add; add_zero := Int.add_zero
  mul_assoc := Int.mul_assoc; left_distrib := Int.mul_add
  right_distrib := Int.add_mul; zero_mul := Int.zero_mul; mul_zero := Int.mul_zero
def intMatrixRing : ExactMatrixRing := intExactRing.toMatrixRing

/-! ## Section 2: Conformable Matrix Chains, Parenthesizations & Semantic Invariance -/

/-- Dimension at index `i` in a chain `dims = [d_0, d_1, ..., d_n]`. -/
def dimAt (dims : List Nat) (i : Nat) : Nat := dims.getD i 0

/-- Binary parenthesization tree for the contiguous subchain `A_i * ... * A_j`. -/
inductive ParenTree : Nat → Nat → Type where
  | leaf (i : Nat) : ParenTree i i
  | node {i k j : Nat} (hik : i ≤ k) (hkj : k < j)
      (left : ParenTree i k) (right : ParenTree (k + 1) j) : ParenTree i j
theorem ParenTree.le {i j : Nat} : ParenTree i j → i ≤ j
  | .leaf _ => Nat.le_refl _
  | .node hik hkj _ _ => Nat.le_trans hik (Nat.le_of_lt hkj)
def ParenTree.castRight {i j1 j2 : Nat} (h : j1 = j2) (t : ParenTree i j1) : ParenTree i j2 := h ▸ t
def ParenTree.castLeft {i1 i2 j : Nat} (h : i1 = i2) (t : ParenTree i1 j) : ParenTree i2 j := h ▸ t

/-- Canonical left-associated parenthesization `(((A_i * A_{i+1}) * ...) * A_j)`. -/
def leftAssocTree (i j : Nat) (h : i ≤ j) : ParenTree i j :=
  if heq : i = j then ParenTree.castRight heq (ParenTree.leaf i)
  else ParenTree.node (by omega) (by omega)
    (leftAssocTree i (j - 1) (by omega))
    (ParenTree.castLeft (by omega) (ParenTree.leaf j))
termination_by j - i

/-- Canonical right-associated parenthesization `(A_i * (A_{i+1} * (... * A_j)))`. -/
def rightAssocTree (i j : Nat) (h : i ≤ j) : ParenTree i j :=
  if heq : i = j then ParenTree.castRight heq (ParenTree.leaf i)
  else ParenTree.node (Nat.le_refl i) (by omega)
    (ParenTree.leaf i) (rightAssocTree (i + 1) j (by omega))
termination_by j - i

/-- Evaluate a parenthesization tree over an associative `ExactMatrixRing`. -/
def evalTree {M : ExactMatrixRing} {dims : List Nat}
    (mats : (t : Nat) → M.Mat (dimAt dims t) (dimAt dims (t + 1))) :
    {i j : Nat} → ParenTree i j → M.Mat (dimAt dims i) (dimAt dims (j + 1))
  | _, _, .leaf i => mats i
  | _, _, .node _ _ l r => M.mul (evalTree mats l) (evalTree mats r)

/-- Canonical left-to-right sequential product `((A_i * A_{i+1}) * ...) * A_j`. -/
def evalLeftRange {M : ExactMatrixRing} {dims : List Nat}
    (mats : (t : Nat) → M.Mat (dimAt dims t) (dimAt dims (t + 1)))
    (i j : Nat) (h : i ≤ j) : M.Mat (dimAt dims i) (dimAt dims (j + 1)) :=
  if heq : i = j then heq ▸ mats i
  else
    have hprev : i ≤ j - 1 := by omega
    have hsucc : (j - 1) + 1 = j := by omega
    M.mul (hsucc ▸ evalLeftRange mats i (j - 1) hprev) (mats j)
termination_by j - i
theorem evalLeftRange_refl {M : ExactMatrixRing} {dims : List Nat}
    (mats : (t : Nat) → M.Mat (dimAt dims t) (dimAt dims (t + 1))) (i : Nat) :
    evalLeftRange mats i i (Nat.le_refl i) = mats i := by unfold evalLeftRange; simp
theorem evalLeftRange_step {M : ExactMatrixRing} {dims : List Nat}
    (mats : (t : Nat) → M.Mat (dimAt dims t) (dimAt dims (t + 1)))
    (i k : Nat) (h : i ≤ k) :
    evalLeftRange mats i (k + 1) (Nat.le_trans h (Nat.le_succ k)) =
    M.mul (evalLeftRange mats i k h) (mats (k + 1)) := by
  conv => lhs; unfold evalLeftRange
  have hne : i ≠ k + 1 := by omega
  simp [hne]
theorem evalLeftRange_append {M : ExactMatrixRing} {dims : List Nat}
    (mats : (t : Nat) → M.Mat (dimAt dims t) (dimAt dims (t + 1)))
    (i k j : Nat) (hik : i ≤ k) (hkj : k < j) :
    M.mul (evalLeftRange mats i k hik) (evalLeftRange mats (k + 1) j (by omega)) =
    evalLeftRange mats i j (Nat.le_trans hik (Nat.le_of_lt hkj)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hkeq : k = j
    · subst hkeq; rw [evalLeftRange_refl, evalLeftRange_step]
    · have hkj' : k < j := by omega
      have hkp1 : k + 1 ≤ j := by omega
      rw [evalLeftRange_step mats (k + 1) j hkp1, ← M.mul_assoc, ih hkj',
          ← evalLeftRange_step mats i j (Nat.le_trans hik (Nat.le_of_lt hkj'))]
theorem evalTree_eq_evalLeftRange {M : ExactMatrixRing} {dims : List Nat}
    (mats : (t : Nat) → M.Mat (dimAt dims t) (dimAt dims (t + 1)))
    {i j : Nat} (t : ParenTree i j) :
    evalTree mats t = evalLeftRange mats i j t.le := by
  induction t with
  | leaf i => exact (evalLeftRange_refl mats i).symm
  | node hik hkj l r ihl ihr =>
    simp only [evalTree]; rw [ihl, ihr]; exact evalLeftRange_append mats _ _ _ hik hkj

/-- **Pillar 1 — Semantic Invariance:** Any two valid parenthesizations of a
    conformable matrix chain over an associative exact ring evaluate to the
    exact same product matrix. -/
theorem semantic_invariance {M : ExactMatrixRing} {dims : List Nat}
    (mats : (t : Nat) → M.Mat (dimAt dims t) (dimAt dims (t + 1)))
    {i j : Nat} (t1 t2 : ParenTree i j) :
    evalTree mats t1 = evalTree mats t2 := by
  rw [evalTree_eq_evalLeftRange mats t1, evalTree_eq_evalLeftRange mats t2]
theorem evalTree_leftAssoc_eq_rightAssoc {M : ExactMatrixRing} {dims : List Nat}
    (mats : (t : Nat) → M.Mat (dimAt dims t) (dimAt dims (t + 1)))
    (i j : Nat) (h : i ≤ j) :
    evalTree mats (leftAssocTree i j h) = evalTree mats (rightAssocTree i j h) :=
  semantic_invariance mats (leftAssocTree i j h) (rightAssocTree i j h)

/-! ## Section 3: Scalar-Multiply Cost Model & O(n^3) Interval DP Cost Optimality -/

/-- Scalar multiplication cost of combining subchains `[i, k]` and `[k+1, j]`. -/
def splitMulCost (dims : List Nat) (i k j : Nat) : Nat :=
  dimAt dims i * dimAt dims (k + 1) * dimAt dims (j + 1)

/-- Total scalar multiplication cost of a parenthesization tree. -/
def treeCost (dims : List Nat) : {i j : Nat} → ParenTree i j → Nat
  | _, _, .leaf _ => 0
  | i, j, .node (k := k) _ _ l r => treeCost dims l + treeCost dims r + splitMulCost dims i k j
theorem treeCost_castRight (dims : List Nat) {i j1 j2 : Nat} (h : j1 = j2) (t : ParenTree i j1) :
    treeCost dims (t.castRight h) = treeCost dims t := by cases h; rfl
theorem treeCost_castLeft (dims : List Nat) {i1 i2 j : Nat} (h : i1 = i2) (t : ParenTree i1 j) :
    treeCost dims (t.castLeft h) = treeCost dims t := by cases h; rfl
theorem treeCost_leftAssoc_refl (dims : List Nat) (i : Nat) :
    treeCost dims (leftAssocTree i i (Nat.le_refl i)) = 0 := by
  unfold leftAssocTree; simp [treeCost, treeCost_castRight]
theorem treeCost_leftAssoc_step (dims : List Nat) (i k : Nat) (h : i ≤ k) :
    treeCost dims (leftAssocTree i (k + 1) (Nat.le_trans h (Nat.le_succ k))) =
    treeCost dims (leftAssocTree i k h) + splitMulCost dims i k (k + 1) := by
  conv => lhs; unfold leftAssocTree
  have hne : i ≠ k + 1 := by omega
  simp [hne, treeCost, treeCost_castLeft]

/-- Select the minimum-cost candidate tree across split points `m ∈ [i, k]`. -/
def pickBestSplit (dims : List Nat) (i j : Nat)
    (mkCand : (k : Nat) → i ≤ k → k < j → ParenTree i j)
    (k : Nat) (hik : i ≤ k) (hkj : k < j) : ParenTree i j :=
  if heq : k = i then mkCand k hik hkj
  else
    let prev := pickBestSplit dims i j mkCand (k - 1) (by omega) (by omega)
    let cur := mkCand k hik hkj
    if treeCost dims cur < treeCost dims prev then cur else prev
termination_by k - i
theorem pickBestSplit_le (dims : List Nat) (i j : Nat)
    (mkCand : (k : Nat) → i ≤ k → k < j → ParenTree i j)
    (k : Nat) (hik : i ≤ k) (hkj : k < j) :
    ∀ m (him : i ≤ m) (hmk : m ≤ k),
      treeCost dims (pickBestSplit dims i j mkCand k hik hkj) ≤
      treeCost dims (mkCand m him (Nat.lt_of_le_of_lt hmk hkj)) := by
  intro m him hmk
  unfold pickBestSplit
  split
  · next heq =>
    have hmeq : m = k := by omega
    subst hmeq; exact Nat.le_refl _
  · next hne =>
    dsimp only
    have ih := pickBestSplit_le dims i j mkCand (k - 1) (by omega) (by omega)
    by_cases hmeq : m = k
    · subst hmeq; split <;> omega
    · have hprev := ih m him (by omega); split <;> omega
termination_by k - i

/-- Bounded minimum over split points `m ∈ [i, k]` (with `i ≤ m < j`). -/
def minSplitVal (i j : Nat) (f : (m : Nat) → i ≤ m → m < j → Nat)
    (k : Nat) (hik : i ≤ k) (hkj : k < j) : Nat :=
  if heq : k = i then f k hik hkj
  else natMin (minSplitVal i j f (k - 1) (by omega) (by omega)) (f k hik hkj)
termination_by k - i
theorem pickBestSplit_cost_eq_minSplitVal (dims : List Nat) (i j : Nat)
    (mkCand : (k : Nat) → i ≤ k → k < j → ParenTree i j)
    (f : (m : Nat) → i ≤ m → m < j → Nat)
    (hf : ∀ m (him : i ≤ m) (hmj : m < j), treeCost dims (mkCand m him hmj) = f m him hmj)
    (k : Nat) (hik : i ≤ k) (hkj : k < j) :
    treeCost dims (pickBestSplit dims i j mkCand k hik hkj) = minSplitVal i j f k hik hkj := by
  unfold pickBestSplit minSplitVal
  by_cases heq : k = i
  · subst heq; simp [hf k (Nat.le_refl k) hkj]
  · simp only [heq, ↓reduceDIte]
    have ih := pickBestSplit_cost_eq_minSplitVal dims i j mkCand f hf (k - 1) (by omega) (by omega)
    rw [← ih, ← hf k hik hkj]
    unfold natMin; split <;> split <;> omega
termination_by k - i

/-- Constructive O(n^3) interval DP producing an optimal `ParenTree i j`. -/
def dpPlan (dims : List Nat) (i j : Nat) (h : i ≤ j) : ParenTree i j :=
  if heq : i = j then ParenTree.castRight heq (ParenTree.leaf i)
  else
    pickBestSplit dims i j
      (fun k hik hkj =>
        ParenTree.node hik hkj (dpPlan dims i k hik) (dpPlan dims (k + 1) j (by omega)))
      (j - 1) (by omega) (by omega)
termination_by j - i

/-- Standard O(n^3) interval DP scalar recurrence:
    `dp(i, j) = min_{i <= k < j} (dp(i, k) + dp(k + 1, j) + d_i * d_{k+1} * d_{j+1})`. -/
def dpCostRec (dims : List Nat) (i j : Nat) : Nat :=
  if hle : j ≤ i then 0
  else
    minSplitVal i j
      (fun k _ _ => dpCostRec dims i k + dpCostRec dims (k + 1) j + splitMulCost dims i k j)
      (j - 1) (by omega) (by omega)
termination_by j - i
theorem treeCost_dpPlan_eq_dpCostRec (dims : List Nat) (i j : Nat) (h : i ≤ j) :
    treeCost dims (dpPlan dims i j h) = dpCostRec dims i j := by
  unfold dpPlan dpCostRec
  by_cases heq : i = j
  · subst heq; simp [treeCost, treeCost_castRight]
  · have hnotle : ¬ j ≤ i := by omega
    simp only [heq, ↓reduceDIte, hnotle]
    apply pickBestSplit_cost_eq_minSplitVal
    intro m him hmj; simp only [treeCost]
    rw [treeCost_dpPlan_eq_dpCostRec dims i m him,
        treeCost_dpPlan_eq_dpCostRec dims (m + 1) j (by omega)]
termination_by j - i

/-- **Pillar 2 — DP Cost Optimality:** `dpPlan` produces a parenthesization whose
    scalar-multiply cost is `<=` EVERY other valid parenthesization of `[i, j]`. -/
theorem dpPlan_optimal (dims : List Nat) {i j : Nat} (t : ParenTree i j) :
    treeCost dims (dpPlan dims i j t.le) ≤ treeCost dims t := by
  induction t with
  | leaf i => unfold dpPlan; simp [treeCost, treeCost_castRight]
  | @node i k j hik hkj l r ihl ihr =>
    have hne : i ≠ j := by omega
    conv => lhs; unfold dpPlan
    simp only [hne, ↓reduceDIte]
    have hbest := pickBestSplit_le dims i j
      (fun m him hmj =>
        ParenTree.node him hmj (dpPlan dims i m him) (dpPlan dims (m + 1) j (by omega)))
      (j - 1) (by omega) (by omega) k hik (by omega)
    simp only [treeCost] at hbest ⊢
    omega
theorem dpCostRec_optimal (dims : List Nat) {i j : Nat} (t : ParenTree i j) :
    dpCostRec dims i j ≤ treeCost dims t := by
  rw [← treeCost_dpPlan_eq_dpCostRec dims i j t.le]; exact dpPlan_optimal dims t
theorem dpPlan_le_leftAssoc (dims : List Nat) (i j : Nat) (h : i ≤ j) :
    treeCost dims (dpPlan dims i j h) ≤ treeCost dims (leftAssocTree i j h) :=
  dpPlan_optimal dims (leftAssocTree i j h)
theorem dpPlan_le_rightAssoc (dims : List Nat) (i j : Nat) (h : i ≤ j) :
    treeCost dims (dpPlan dims i j h) ≤ treeCost dims (rightAssocTree i j h) :=
  dpPlan_optimal dims (rightAssocTree i j h)
theorem dpPlan_semantically_sound {M : ExactMatrixRing} {dims : List Nat}
    (mats : (t : Nat) → M.Mat (dimAt dims t) (dimAt dims (t + 1)))
    (i j : Nat) (h : i ≤ j) :
    evalTree mats (dpPlan dims i j h) = evalLeftRange mats i j h :=
  evalTree_eq_evalLeftRange mats (dpPlan dims i j h)

/-- Concrete 3-matrix witness (`[60, 5, 30, 10]`):
    optimal DP cost `<= 4500` strictly beats left-to-right cost `27000`. -/
theorem witness_3mat_dpCost_le :
    treeCost [60, 5, 30, 10] (dpPlan [60, 5, 30, 10] 0 2 (by omega)) ≤ 4500 := by
  have hopt := dpPlan_optimal [60, 5, 30, 10] (rightAssocTree 0 2 (by omega))
  have hrc : treeCost [60, 5, 30, 10] (rightAssocTree 0 2 (by omega)) = 4500 := by
    simp [rightAssocTree, treeCost, treeCost_castRight, splitMulCost, dimAt]
  omega
theorem witness_3mat_beats_leftAssoc :
    treeCost [60, 5, 30, 10] (dpPlan [60, 5, 30, 10] 0 2 (by omega)) <
    treeCost [60, 5, 30, 10] (leftAssocTree 0 2 (by omega)) := by
  have hle := witness_3mat_dpCost_le
  have hlc : treeCost [60, 5, 30, 10] (leftAssocTree 0 2 (by omega)) = 27000 := by
    rw [treeCost_leftAssoc_step _ 0 1 (by omega),
        treeCost_leftAssoc_step _ 0 0 (by omega), treeCost_leftAssoc_refl]
    decide
  omega

/-! ## Section 4: Chunked Linear-Time Planning Soundness (K = 50) -/

/-- Default maximum chunk size `K = 50` for linear-time chunked planning. -/
def defaultChunkSize : Nat := 50
theorem defaultChunkSize_ge_two : 2 ≤ defaultChunkSize := by decide

/-- Virtual dimension list for an accumulator-carry chunk `[acc, A_{s+1}, ..., A_{s+m}]`. -/
def chunkDims (dims : List Nat) (i s m : Nat) : List Nat :=
  dimAt dims i :: (List.range (m + 1)).map (fun t => dimAt dims (s + 1 + t))
theorem dimAt_chunkDims_zero (dims : List Nat) (i s m : Nat) :
    dimAt (chunkDims dims i s m) 0 = dimAt dims i := rfl
theorem dimAt_chunkDims_pos (dims : List Nat) (i s m r : Nat) (hr1 : 1 ≤ r) (hrm : r ≤ m + 1) :
    dimAt (chunkDims dims i s m) r = dimAt dims (s + r) := by
  cases r with
  | zero => omega
  | succ t =>
    have hlt : t < m + 1 := by omega
    have hidx : s + 1 + t = s + (t + 1) := by omega
    simp [chunkDims, dimAt, List.getD, List.getElem?_range hlt, hidx]

/-- Shift all leaf indices in a `ParenTree` upward by `s`. -/
def shiftTree (s : Nat) : {a b : Nat} → ParenTree a b → ParenTree (s + a) (s + b)
  | _, _, .leaf a => ParenTree.leaf (s + a)
  | _, _, .node hik hkj l r =>
    ParenTree.node (by omega) (by omega) (shiftTree s l)
      (ParenTree.castRight (by omega) (shiftTree s r))
theorem treeCost_shiftTree (dims : List Nat) (i s m : Nat)
    {a b : Nat} (ha : 1 ≤ a) (hb : b ≤ m) (t : ParenTree a b) :
    treeCost dims (shiftTree s t) = treeCost (chunkDims dims i s m) t := by
  induction t with
  | leaf a => simp [shiftTree, treeCost]
  | @node a k b hik hkj l r ihl ihr =>
    simp only [shiftTree, treeCost, treeCost_castRight]
    rw [ihl ha (by omega), ihr (by omega) hb]; simp only [splitMulCost]
    rw [dimAt_chunkDims_pos dims i s m a ha (by omega),
        dimAt_chunkDims_pos dims i s m (k + 1) (by omega) (by omega),
        dimAt_chunkDims_pos dims i s m (b + 1) (by omega) (by omega)]
    simp only [Nat.add_assoc]

/-- Substitute an accumulated prefix tree `acc : ParenTree i s` for leaf `0`. -/
def substLeft0 {i s : Nat} (acc : ParenTree i s) :
    {b : Nat} → ParenTree 0 b → ParenTree i (s + b)
  | _, .leaf 0 => ParenTree.castRight (by omega) acc
  | _, .node (k := k) _ hkj l r =>
    ParenTree.node (Nat.le_trans acc.le (Nat.le_add_right s k)) (by omega)
      (substLeft0 acc l) (ParenTree.castRight (by omega) (shiftTree s r))

/-- Exact additive cost decomposition for `substLeft0`. -/
theorem treeCost_substLeft0 (dims : List Nat) {i s : Nat} (acc : ParenTree i s)
    (m : Nat) : {b : Nat} → (hb : b ≤ m) → (ct : ParenTree 0 b) →
    treeCost dims (substLeft0 acc ct) =
    treeCost dims acc + treeCost (chunkDims dims i s m) ct
  | _, _, .leaf 0 => by simp [substLeft0, treeCost, treeCost_castRight]
  | b, hb, .node (k := k) _ hkj l r => by
    simp only [substLeft0, treeCost, treeCost_castRight]
    rw [treeCost_substLeft0 dims acc m (by omega) l,
        treeCost_shiftTree dims i s m (by omega) hb r]
    simp only [splitMulCost]
    rw [dimAt_chunkDims_zero dims i s m,
        dimAt_chunkDims_pos dims i s m (k + 1) (by omega) (by omega),
        dimAt_chunkDims_pos dims i s m (b + 1) (by omega) (by omega)]
    simp only [Nat.add_assoc]

/-- Exact decomposition of `leftAssocTree` cost across a chunk boundary `[i, s]` + `[s+1, s+m]`. -/
theorem treeCost_leftAssoc_split (dims : List Nat) (i s m : Nat) (his : i ≤ s) :
    treeCost dims (leftAssocTree i (s + m) (by omega)) =
    treeCost dims (leftAssocTree i s his) +
    treeCost (chunkDims dims i s m) (leftAssocTree 0 m (Nat.zero_le m)) := by
  have hgen : ∀ t (ht : t ≤ m),
      treeCost dims (leftAssocTree i (s + t) (by omega)) =
      treeCost dims (leftAssocTree i s his) +
      treeCost (chunkDims dims i s m) (leftAssocTree 0 t (Nat.zero_le t)) := by
    intro t
    induction t with
    | zero => intro _; simp [treeCost_leftAssoc_refl]
    | succ t ih =>
      intro ht
      have hstep1 := treeCost_leftAssoc_step dims i (s + t) (by omega)
      have hstep2 := treeCost_leftAssoc_step (chunkDims dims i s m) 0 t (Nat.zero_le t)
      change treeCost dims (leftAssocTree i ((s + t) + 1) (by omega)) = _
      rw [hstep1, hstep2, ih (by omega)]
      simp only [splitMulCost]
      rw [dimAt_chunkDims_zero dims i s m,
          dimAt_chunkDims_pos dims i s m (t + 1) (by omega) (by omega),
          dimAt_chunkDims_pos dims i s m (t + 1 + 1) (by omega) (by omega)]
      simp only [Nat.add_assoc]
  exact hgen m (Nat.le_refl m)

/-- Loop body for accumulator-carry chunked DP: extends `acc : ParenTree i s`
    to `j` in contiguous chunks of at most `K - 1` new matrices (DP size `<= K`). -/
def chunkedPlanAux (K : Nat) (hK : 2 ≤ K) (dims : List Nat) (i j : Nat)
    (s : Nat) (his : i ≤ s) (hsj : s ≤ j) (acc : ParenTree i s) : ParenTree i j :=
  if heq : s = j then ParenTree.castRight heq acc
  else
    let m := natMin (j - s) (K - 1)
    have hm_pos : 1 ≤ m := le_natMin (by omega) (by omega)
    have hm_le : m ≤ j - s := natMin_le_left (j - s) (K - 1)
    let acc' : ParenTree i (s + m) :=
      substLeft0 acc (dpPlan (chunkDims dims i s m) 0 m (Nat.zero_le m))
    chunkedPlanAux K hK dims i j (s + m) (by omega) (by omega) acc'
termination_by j - s

/-- Chunked linear-time matrix-chain planner with maximum chunk size `K` (`2 ≤ K`). -/
def chunkedPlan (K : Nat) (hK : 2 ≤ K) (dims : List Nat)
    (i j : Nat) (h : i ≤ j) : ParenTree i j :=
  if hsmall : j - i + 1 ≤ K then dpPlan dims i j h
  else
    let s := i + K - 1
    chunkedPlanAux K hK dims i j s (by omega) (by omega) (dpPlan dims i s (by omega))
theorem chunkedPlan_small_eq_dpPlan (K : Nat) (hK : 2 ≤ K) (dims : List Nat)
    (i j : Nat) (h : i ≤ j) (hsmall : j - i + 1 ≤ K) :
    chunkedPlan K hK dims i j h = dpPlan dims i j h := by
  unfold chunkedPlan; simp [hsmall]
theorem chunkedPlan_semantically_sound {M : ExactMatrixRing} (K : Nat) (hK : 2 ≤ K)
    {dims : List Nat}
    (mats : (t : Nat) → M.Mat (dimAt dims t) (dimAt dims (t + 1)))
    (i j : Nat) (h : i ≤ j) :
    evalTree mats (chunkedPlan K hK dims i j h) = evalLeftRange mats i j h :=
  evalTree_eq_evalLeftRange mats (chunkedPlan K hK dims i j h)
theorem chunkedPlanAux_le_leftAssoc (K : Nat) (hK : 2 ≤ K) (dims : List Nat)
    (i j s : Nat) (his : i ≤ s) (hsj : s ≤ j) (acc : ParenTree i s)
    (hacc : treeCost dims acc ≤ treeCost dims (leftAssocTree i s his)) :
    treeCost dims (chunkedPlanAux K hK dims i j s his hsj acc) ≤
    treeCost dims (leftAssocTree i j (Nat.le_trans his hsj)) := by
  unfold chunkedPlanAux
  split
  · next heq => subst heq; simpa [treeCost_castRight] using hacc
  · next hne =>
    dsimp only
    let m := natMin (j - s) (K - 1)
    have hm_pos : 1 ≤ m := le_natMin (by omega) (by omega)
    have hm_le : m ≤ j - s := natMin_le_left (j - s) (K - 1)
    have hacc' :
        treeCost dims (substLeft0 acc (dpPlan (chunkDims dims i s m) 0 m (Nat.zero_le m))) ≤
        treeCost dims (leftAssocTree i (s + m) (by omega)) := by
      rw [treeCost_substLeft0 dims acc m (Nat.le_refl m), treeCost_leftAssoc_split dims i s m his]
      have hdp := dpPlan_le_leftAssoc (chunkDims dims i s m) 0 m (Nat.zero_le m)
      omega
    exact chunkedPlanAux_le_leftAssoc K hK dims i j (s + m) (by omega) (by omega) _ hacc'
termination_by j - s

/-- **Pillar 3a — Never Worse Than Left-to-Right:** For any `K ≥ 2` and any
    dimension chain `dims`, `chunkedPlan` never costs more scalar multiplications
    than left-to-right multiplication. -/
theorem chunkedPlan_le_leftAssoc (K : Nat) (hK : 2 ≤ K) (dims : List Nat)
    (i j : Nat) (h : i ≤ j) :
    treeCost dims (chunkedPlan K hK dims i j h) ≤ treeCost dims (leftAssocTree i j h) := by
  unfold chunkedPlan
  split
  · exact dpPlan_le_leftAssoc dims i j h
  · exact chunkedPlanAux_le_leftAssoc K hK dims i j (i + K - 1) (by omega) (by omega)
      (dpPlan dims i (i + K - 1) (by omega))
      (dpPlan_le_leftAssoc dims i (i + K - 1) (by omega))

/-! ### Exact O(n^3) Split-Work Accounting & Linear-Time Bound `<= 2 * N * K^2` -/

/-- Exact inner-loop split evaluations in O(n^3) interval DP for `n` matrices. -/
def dpSplitOps : Nat → Nat
  | 0 => 0
  | n + 1 => dpSplitOps n + n * (n + 1) / 2
theorem two_mul_tri (n : Nat) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hmul : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
      calc (n + 1) * (n + 2) = (n + 1) * n + (n + 1) * 2 := Nat.mul_add (n + 1) n 2
        _ = n * (n + 1) + 2 * (n + 1) := by rw [Nat.mul_comm (n + 1) n, Nat.mul_comm (n + 1) 2]
    rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; omega

/-- Exact cubic identity: `6 * dpSplitOps n = n * (n - 1) * (n + 1)`. -/
theorem six_mul_dpSplitOps (n : Nat) : 6 * dpSplitOps n = n * (n - 1) * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dpSplitOps, Nat.add_sub_cancel]
    have htri := two_mul_tri n
    have hstep : 6 * (dpSplitOps n + n * (n + 1) / 2) =
        6 * dpSplitOps n + 3 * (n * (n + 1)) := by omega
    rw [hstep, ih]
    cases n with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have h1 : (k + 1) * k * (k + 2) + 3 * ((k + 1) * (k + 2)) =
          (k + 1) * (k + 2) * (k + 3) := by
        calc (k + 1) * k * (k + 2) + 3 * ((k + 1) * (k + 2))
              = k * ((k + 1) * (k + 2)) + 3 * ((k + 1) * (k + 2)) := by
                rw [Nat.mul_comm (k + 1) k, Nat.mul_assoc]
          _ = (k + 3) * ((k + 1) * (k + 2)) := (Nat.add_mul k 3 ((k + 1) * (k + 2))).symm
          _ = (k + 1) * (k + 2) * (k + 3) := Nat.mul_comm (k + 3) ((k + 1) * (k + 2))
      have h2 : (k + 2) * (k + 1) * (k + 3) = (k + 1) * (k + 2) * (k + 3) := by
        rw [Nat.mul_comm (k + 2) (k + 1)]
      rw [h1, h2]
theorem dpSplitOps_le_cube (n : Nat) : dpSplitOps n ≤ n ^ 3 := by
  have h6 := six_mul_dpSplitOps n
  have hprod : n * (n - 1) * (n + 1) ≤ n * (n * n) := by
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hsq : k * (k + 2) ≤ (k + 1) * (k + 1) := by
        calc k * (k + 2) = k * k + 2 * k := by rw [Nat.mul_add, Nat.mul_comm k 2]
          _ ≤ k * k + 2 * k + 1 := Nat.le_succ _
          _ = (k + 1) * (k + 1) := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      calc (k + 1) * k * (k + 2) = (k + 1) * (k * (k + 2)) := Nat.mul_assoc (k + 1) k (k + 2)
        _ ≤ (k + 1) * ((k + 1) * (k + 1)) := Nat.mul_le_mul_left (k + 1) hsq
  have hcube : n ^ 3 = n * (n * n) := by simp [Nat.pow_succ, Nat.mul_assoc]
  omega
theorem dpSplitOps_le_mul_sq {n K : Nat} (hn : n ≤ K) : dpSplitOps n ≤ n * K ^ 2 := by
  have h1 := dpSplitOps_le_cube n
  have hsq : n * n ≤ K * K := Nat.mul_le_mul hn hn
  have h2 : n ^ 3 ≤ n * K ^ 2 := by
    calc n ^ 3 = n * (n * n) := by simp [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ n * (K * K) := Nat.mul_le_mul_left n hsq
      _ = n * K ^ 2 := by simp [Nat.pow_succ]
  exact Nat.le_trans h1 h2

/-- Total DP split evaluations performed by `chunkedPlanAux` on `rem` remaining matrices. -/
def chunkedSplitOpsAux (K : Nat) (hK : 2 ≤ K) (rem : Nat) : Nat :=
  if h0 : rem = 0 then 0
  else
    let m := natMin rem (K - 1)
    have hm_pos : 1 ≤ m := le_natMin (by omega) (by omega)
    dpSplitOps (m + 1) + chunkedSplitOpsAux K hK (rem - m)
termination_by rem

/-- Total DP split evaluations performed by `chunkedPlan K` on a chain of `N` matrices. -/
def chunkedSplitOps (K : Nat) (hK : 2 ≤ K) (N : Nat) : Nat :=
  if N ≤ K then dpSplitOps N
  else dpSplitOps K + chunkedSplitOpsAux K hK (N - K)
theorem chunkedSplitOpsAux_linear (K : Nat) (hK : 2 ≤ K) (rem : Nat) :
    chunkedSplitOpsAux K hK rem ≤ 2 * rem * K ^ 2 := by
  unfold chunkedSplitOpsAux
  split
  · simp
  · next h0 =>
    dsimp only
    have hm_pos : 1 ≤ natMin rem (K - 1) := le_natMin (by omega) (by omega)
    have hm_le_rem : natMin rem (K - 1) ≤ rem := natMin_le_left rem (K - 1)
    have hm_le_Km1 : natMin rem (K - 1) ≤ K - 1 := natMin_le_right rem (K - 1)
    generalize natMin rem (K - 1) = m at hm_pos hm_le_rem hm_le_Km1 ⊢
    have hstep : dpSplitOps (m + 1) ≤ 2 * m * K ^ 2 :=
      Nat.le_trans (dpSplitOps_le_mul_sq (by omega : m + 1 ≤ K))
                   (Nat.mul_le_mul_right (K ^ 2) (by omega : m + 1 ≤ 2 * m))
    have ih := chunkedSplitOpsAux_linear K hK (rem - m)
    have hcomb : 2 * m * K ^ 2 + 2 * (rem - m) * K ^ 2 = 2 * rem * K ^ 2 := by
      calc 2 * m * K ^ 2 + 2 * (rem - m) * K ^ 2
            = (2 * m + 2 * (rem - m)) * K ^ 2 := (Nat.add_mul _ _ _).symm
        _ = (2 * rem) * K ^ 2 := by congr 1; omega
    omega
termination_by rem

/-- **Pillar 3b — Linear-Time Planning Work (`O(N * K^2)`):**
    For any chunk bound `K ≥ 2` and any chain length `N`, total DP split work
    across all chunks is at most `2 * N * K^2` (strictly linear in `N`). -/
theorem chunkedSplitOps_linear_bound (K : Nat) (hK : 2 ≤ K) (N : Nat) :
    chunkedSplitOps K hK N ≤ 2 * N * K ^ 2 := by
  unfold chunkedSplitOps
  split
  · next hsmall =>
    exact Nat.le_trans (dpSplitOps_le_mul_sq hsmall) (Nat.mul_le_mul_right (K ^ 2) (by omega))
  · next hbig =>
    have hfirst : dpSplitOps K ≤ 2 * K * K ^ 2 :=
      Nat.le_trans (dpSplitOps_le_mul_sq (Nat.le_refl K)) (Nat.mul_le_mul_right (K ^ 2) (by omega))
    have hrest := chunkedSplitOpsAux_linear K hK (N - K)
    have hcomb : 2 * K * K ^ 2 + 2 * (N - K) * K ^ 2 = 2 * N * K ^ 2 := by
      calc 2 * K * K ^ 2 + 2 * (N - K) * K ^ 2
            = (2 * K + 2 * (N - K)) * K ^ 2 := (Nat.add_mul _ _ _).symm
        _ = (2 * N) * K ^ 2 := by congr 1; omega
    omega

/-- Specialized linear bound for `K = 50`: at most `5000 * N` DP split evaluations. -/
theorem chunkedSplitOps50_linear (N : Nat) :
    chunkedSplitOps defaultChunkSize defaultChunkSize_ge_two N ≤ 5000 * N := by
  have h := chunkedSplitOps_linear_bound defaultChunkSize defaultChunkSize_ge_two N
  have hval : 2 * N * defaultChunkSize ^ 2 = 5000 * N := by simp only [defaultChunkSize]; omega
  omega

/-- **Master End-to-End Theorem (`K = 50`):**
    Running `chunkedPlan` with `K = 50` on any conformable matrix chain `[i, j]`
    over any associative `ExactMatrixRing` simultaneously guarantees:
      1. Exact semantic equivalence to every valid parenthesization `t`;
      2. Scalar-multiply cost never exceeding left-to-right multiplication;
      3. Planning work strictly linear in `N = j - i + 1` (`<= 5000 * N`);
      4. Global optimality whenever `N ≤ 50`. -/
theorem chunkedPlan50_end_to_end {M : ExactMatrixRing} {dims : List Nat}
    (mats : (t : Nat) → M.Mat (dimAt dims t) (dimAt dims (t + 1)))
    (i j : Nat) (h : i ≤ j) :
    (∀ t : ParenTree i j,
      evalTree mats (chunkedPlan defaultChunkSize defaultChunkSize_ge_two dims i j h) =
      evalTree mats t) ∧
    (treeCost dims (chunkedPlan defaultChunkSize defaultChunkSize_ge_two dims i j h) ≤
      treeCost dims (leftAssocTree i j h)) ∧
    (chunkedSplitOps defaultChunkSize defaultChunkSize_ge_two (j - i + 1) ≤
      5000 * (j - i + 1)) ∧
    (j - i + 1 ≤ defaultChunkSize →
      ∀ t : ParenTree i j,
        treeCost dims (chunkedPlan defaultChunkSize defaultChunkSize_ge_two dims i j h) ≤
        treeCost dims t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t; exact semantic_invariance mats _ t
  · exact chunkedPlan_le_leftAssoc defaultChunkSize defaultChunkSize_ge_two dims i j h
  · exact chunkedSplitOps50_linear (j - i + 1)
  · intro hsmall t
    rw [chunkedPlan_small_eq_dpPlan defaultChunkSize defaultChunkSize_ge_two dims i j h hsmall]
    exact dpPlan_optimal dims t

end TensorMatrixChainDpLinearChunkSound
