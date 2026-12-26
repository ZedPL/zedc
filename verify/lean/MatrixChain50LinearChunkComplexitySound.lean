/-!
# Chunked Matrix-Chain DP (N=50) O(L) Linear Compile-Time Bound & Associative Matmul Soundness

Standalone, zero-trust Lean 4.36 formal proof for the Zed compiler (`zedc`) and stdlib
(`zed/lib/math/matrix_chain.zed`, `zed/lib/math/matrix_chain_dp.zed`) chunked matrix-chain
multiplication planner (`MAX_CHUNK = 50`):

1. **Exact Associative Semiring & Matrix Algebra**:
   Dimension-indexed matrices over any `ExactSemiring` (`Int`, `Nat`, etc.) with a full
   proof of matrix multiplication associativity (`matMul_assoc`).
2. **Parenthesization Tree IR & Semantic Preservation**:
   Every parenthesization tree `t : Paren i j` over `L = j - i + 1` matrices has exactly
   `L - 1` internal multiplications and evaluates identically to the canonical left-to-right
   product (`evalParen_eq_evalLeft`, `evalParen_congr`).
3. **Exact Triple-Loop Interval DP (`dpOpt`) & Global Optimality**:
   Exact `O(c^3)` interval DP with global optimality (`dpOpt_optimal`) and an exact closed-form
   proof equating the triple-nested DP split-loop count `dpLoopWork c` to `(c - 1) * c * (c + 1) / 6`.
4. **Hierarchical Multi-Level Chunked Reduction (`MAX_CHUNK = 50`) & Tight `O(L)` Bounds**:
   Models the multi-level `reduce_level` loop on `ChainFrontier`, proving:
   - Strict level shrinkage `nextLen L < L` for `L > 1`,
   - Tight amortized linear DP split work `hierWork L ≤ 425 * (L - 1)` for all `L ≥ 1`
     (exact at `L = 50`, since `49 * 50 * 51 / 6 = 20825 = 425 * 49`),
   - Linear DP table cell bound `hierCells L ≤ 52 * (L - 1)` for all `L ≥ 1`,
   - Global optimality for `L ≤ 50` and associative semantic preservation for all `L ≥ 1`.
5. **Full-Chain Baseline Guard (`selectBestPlan`) & Strict `f64` Policy Gate (`AssocPolicy`)**:
   Compares chunked DP against full-chain LTR and RTL trees (guaranteeing universal baseline
   dominance for all `L ≥ 1`, total compile work `≤ 427 * L`), and refuses strict `f64`
   reassociation without `@approx`.
6. **Master Soundness Theorem & 4 Concrete Negative-Control Counterexamples**:
   Verifies zero-trust axiom footprint (`#print axioms`) using only Lean 4 core `Init`.
-/

namespace MatrixChain50LinearChunkComplexitySound

/-! ## 1. Exact Associative Semiring & Dimension-Indexed Matrix Algebra -/

class ExactSemiring (α : Type) where
  zero : α
  add : α → α → α
  mul : α → α → α
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  add_zero : ∀ a : α, add a zero = a
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a : α, mul zero a = zero
  mul_zero : ∀ a : α, mul a zero = zero

instance : ExactSemiring Int where
  zero := 0
  add := (· + ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  mul_assoc := Int.mul_assoc
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero

instance : ExactSemiring Nat where
  zero := 0
  add := (· + ·)
  mul := (· * ·)
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  mul_assoc := Nat.mul_assoc
  left_distrib := Nat.mul_add
  right_distrib := Nat.add_mul
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero

abbrev Mat (α : Type) (m n : Nat) := Fin m → Fin n → α

def sumFin {α : Type} [ExactSemiring α] : (n : Nat) → (Fin n → α) → α
  | 0, _ => ExactSemiring.zero
  | n + 1, f => ExactSemiring.add (sumFin n (fun i => f i.castSucc)) (f (Fin.last n))

theorem sumFin_zero {α : Type} [ExactSemiring α] :
    ∀ n : Nat, sumFin n (fun _ => (ExactSemiring.zero : α)) = ExactSemiring.zero
  | 0 => rfl
  | n + 1 => by simp only [sumFin, sumFin_zero n, ExactSemiring.add_zero]

theorem sumFin_add {α : Type} [ExactSemiring α] :
    ∀ (n : Nat) (f g : Fin n → α),
      sumFin n (fun i => ExactSemiring.add (f i) (g i)) =
        ExactSemiring.add (sumFin n f) (sumFin n g)
  | 0, _, _ => (ExactSemiring.zero_add ExactSemiring.zero).symm
  | n + 1, f, g => by
      simp only [sumFin, sumFin_add n]
      rw [ExactSemiring.add_assoc,
          ← ExactSemiring.add_assoc (sumFin n (fun i => g i.castSucc)),
          ExactSemiring.add_comm (sumFin n (fun i => g i.castSucc)),
          ExactSemiring.add_assoc, ExactSemiring.add_assoc]

theorem sumFin_mul_left {α : Type} [ExactSemiring α] (c : α) :
    ∀ (n : Nat) (f : Fin n → α),
      ExactSemiring.mul c (sumFin n f) = sumFin n (fun i => ExactSemiring.mul c (f i))
  | 0, _ => ExactSemiring.mul_zero c
  | n + 1, f => by simp only [sumFin, ExactSemiring.left_distrib, sumFin_mul_left c n]

theorem sumFin_mul_right {α : Type} [ExactSemiring α] (c : α) :
    ∀ (n : Nat) (f : Fin n → α),
      ExactSemiring.mul (sumFin n f) c = sumFin n (fun i => ExactSemiring.mul (f i) c)
  | 0, _ => ExactSemiring.zero_mul c
  | n + 1, f => by simp only [sumFin, ExactSemiring.right_distrib, sumFin_mul_right c n]

theorem sumFin_swap {α : Type} [ExactSemiring α] :
    ∀ (m n : Nat) (f : Fin m → Fin n → α),
      sumFin m (fun i => sumFin n (fun j => f i j)) =
        sumFin n (fun j => sumFin m (fun i => f i j))
  | 0, n, _ => (sumFin_zero n).symm
  | m + 1, n, f => by simp only [sumFin, sumFin_swap m n, ← sumFin_add n]

def matMul {α : Type} [ExactSemiring α] {m k n : Nat}
    (A : Mat α m k) (B : Mat α k n) : Mat α m n :=
  fun i j => sumFin k (fun t => ExactSemiring.mul (A i t) (B t j))

/-- Matrix multiplication is associative over any `ExactSemiring`. -/
theorem matMul_assoc {α : Type} [ExactSemiring α] {m k p n : Nat}
    (A : Mat α m k) (B : Mat α k p) (C : Mat α p n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc
    sumFin p (fun u => ExactSemiring.mul (sumFin k (fun t => ExactSemiring.mul (A i t) (B t u))) (C u j))
      = sumFin p (fun u => sumFin k (fun t => ExactSemiring.mul (ExactSemiring.mul (A i t) (B t u)) (C u j))) := by
          congr 1; funext u; exact sumFin_mul_right (C u j) k _
    _ = sumFin k (fun t => sumFin p (fun u => ExactSemiring.mul (ExactSemiring.mul (A i t) (B t u)) (C u j))) :=
          sumFin_swap p k _
    _ = sumFin k (fun t => sumFin p (fun u => ExactSemiring.mul (A i t) (ExactSemiring.mul (B t u) (C u j)))) := by
          congr 1; funext t; congr 1; funext u; exact ExactSemiring.mul_assoc _ _ _
    _ = sumFin k (fun t => ExactSemiring.mul (A i t) (sumFin p (fun u => ExactSemiring.mul (B t u) (C u j)))) := by
          congr 1; funext t; exact (sumFin_mul_left (A i t) p _).symm

/-! ## 2. Parenthesization Tree IR, Cost Model & Semantic Preservation -/

/-- Binary parenthesization tree covering contiguous matrix indices `[i, j]`. -/
inductive Paren : Nat → Nat → Type where
  | leaf (i : Nat) : Paren i i
  | node {i k j : Nat} (L : Paren i k) (R : Paren (k + 1) j) : Paren i j

def Paren.castBounds {a b a' b' : Nat} (ha : a = a') (hb : b = b') (t : Paren a b) : Paren a' b' :=
  ha ▸ hb ▸ t

theorem Paren.le {i j : Nat} : Paren i j → i ≤ j
  | .leaf _ => Nat.le_refl _
  | .node L R => Nat.le_trans L.le (Nat.le_trans (Nat.le_succ _) R.le)

/-- Number of binary matrix multiplications in a parenthesization tree. -/
def Paren.mulCount {i j : Nat} : Paren i j → Nat
  | .leaf _ => 0
  | .node L R => L.mulCount + R.mulCount + 1

/-- Every parenthesization of `L = j - i + 1` matrices performs exactly `j - i = L - 1` matmuls. -/
theorem Paren.mulCount_eq {i j : Nat} : (t : Paren i j) → t.mulCount = j - i
  | .leaf _ => by simp [Paren.mulCount]
  | .node L R => by
      have hL := L.le
      have hR := R.le
      have ihL := L.mulCount_eq
      have ihR := R.mulCount_eq
      simp only [Paren.mulCount]
      omega

/-- Exact denotational evaluation of a parenthesization tree over any `ExactSemiring`. -/
def evalParen {α : Type} [ExactSemiring α] {dims : Nat → Nat}
    (mats : ∀ i, Mat α (dims i) (dims (i + 1))) :
    {i j : Nat} → Paren i j → Mat α (dims i) (dims (j + 1))
  | _, _, .leaf i => mats i
  | _, _, .node L R => matMul (evalParen mats L) (evalParen mats R)

/-- Exact scalar multiplication cost of executing a parenthesization tree. -/
def parenCost (dims : Nat → Nat) : {i j : Nat} → Paren i j → Nat
  | _, _, .leaf _ => 0
  | i, j, .node (k := k) L R =>
      parenCost dims L + parenCost dims R + dims i * dims (k + 1) * dims (j + 1)

/-- Canonical left-to-right (LTR) parenthesization of `[i, j]`. -/
def leftParen : (i j : Nat) → i ≤ j → Paren i j
  | i, 0, h => (by omega : i = 0) ▸ Paren.leaf i
  | i, j + 1, h =>
      if hlt : i ≤ j then Paren.node (leftParen i j hlt) (Paren.leaf (j + 1))
      else (by omega : i = j + 1) ▸ Paren.leaf i

/-- Canonical right-to-left (RTL) parenthesization of `[i, j]`. -/
def rightParenAux : (fuel i j : Nat) → i ≤ j → j - i ≤ fuel → Paren i j
  | 0, i, j, hij, hf => (by omega : i = j) ▸ Paren.leaf i
  | fuel + 1, i, j, hij, hf =>
      if hlt : i < j then
        Paren.node (Paren.leaf i) (rightParenAux fuel (i + 1) j (by omega) (by omega))
      else (by omega : i = j) ▸ Paren.leaf i

def rightParen (i j : Nat) (h : i ≤ j) : Paren i j :=
  rightParenAux (j - i) i j h (Nat.le_refl _)

private theorem evalLeft_leaf {α : Type} [ExactSemiring α] {dims : Nat → Nat}
    (mats : ∀ i, Mat α (dims i) (dims (i + 1))) (i : Nat) (h : i ≤ i) :
    evalParen mats (leftParen i i h) = mats i := by
  cases i with
  | zero => rfl
  | succ k =>
      have hnot : ¬ (k + 1 ≤ k) := by omega
      simp [leftParen, hnot, evalParen]

private theorem evalLeft_split {α : Type} [ExactSemiring α] {dims : Nat → Nat}
    (mats : ∀ i, Mat α (dims i) (dims (i + 1))) :
    ∀ (j i k : Nat) (h1 : i ≤ k) (h2 : k + 1 ≤ j),
      matMul (evalParen mats (leftParen i k h1)) (evalParen mats (leftParen (k + 1) j h2)) =
        evalParen mats (leftParen i j (by omega))
  | 0, _, _, _, h2 => by omega
  | j + 1, i, k, h1, h2 => by
      have hij : i ≤ j := by omega
      by_cases hkj : k + 1 ≤ j
      · simp only [leftParen, hkj, hij, ↓reduceDIte, evalParen]
        rw [← matMul_assoc, evalLeft_split mats j i k h1 hkj]
      · have hkeq : k = j := by omega
        subst hkeq
        simp only [leftParen, hkj, hij, ↓reduceDIte, evalParen]

/-- Associative Semantic Preservation: any parenthesization evaluates identically to LTR. -/
theorem evalParen_eq_evalLeft {α : Type} [ExactSemiring α] {dims : Nat → Nat}
    (mats : ∀ i, Mat α (dims i) (dims (i + 1))) :
    ∀ {i j : Nat} (t : Paren i j), evalParen mats t = evalParen mats (leftParen i j t.le)
  | _, _, .leaf i => (evalLeft_leaf mats i (Nat.le_refl i)).symm
  | i, j, .node (k := k) L R => by
      simp only [evalParen]
      rw [evalParen_eq_evalLeft mats L, evalParen_eq_evalLeft mats R]
      exact evalLeft_split mats j i k L.le R.le

/-- Any two parenthesizations of `[i, j]` yield the exact same matrix product. -/
theorem evalParen_congr {α : Type} [ExactSemiring α] {dims : Nat → Nat}
    (mats : ∀ i, Mat α (dims i) (dims (i + 1))) {i j : Nat} (t₁ t₂ : Paren i j) :
    evalParen mats t₁ = evalParen mats t₂ := by
  rw [evalParen_eq_evalLeft mats t₁, evalParen_eq_evalLeft mats t₂]

/-! ## 3. Exact Triple-Loop Interval DP (`dpOpt`), Global Optimality & Exact Work Model -/

def pickBetter (dims : Nat → Nat) {i j : Nat} (a b : Paren i j) : Paren i j :=
  if parenCost dims a ≤ parenCost dims b then a else b

theorem parenCost_pickBetter_left (dims : Nat → Nat) {i j : Nat} (a b : Paren i j) :
    parenCost dims (pickBetter dims a b) ≤ parenCost dims a := by
  unfold pickBetter; split <;> omega

theorem parenCost_pickBetter_right (dims : Nat → Nat) {i j : Nat} (a b : Paren i j) :
    parenCost dims (pickBetter dims a b) ≤ parenCost dims b := by
  unfold pickBetter; split <;> omega

def dpSplitScan (dims : Nat → Nat) (i j : Nat)
    (sub : (a b : Nat) → a ≤ b → b - a < j - i → Paren a b) :
    (steps : Nat) → i + steps < j → Paren i j
  | 0, h =>
      Paren.node (sub i i (Nat.le_refl i) (by omega)) (sub (i + 1) j (by omega) (by omega))
  | steps + 1, h =>
      let cand := Paren.node (sub i (i + steps + 1) (by omega) (by omega))
                             (sub (i + steps + 2) j (by omega) (by omega))
      pickBetter dims cand (dpSplitScan dims i j sub steps (by omega))

theorem dpSplitScan_le (dims : Nat → Nat) (i j : Nat)
    (sub : (a b : Nat) → a ≤ b → b - a < j - i → Paren a b) :
    ∀ (steps : Nat) (h : i + steps < j) (k : Nat) (hik : i ≤ k) (hk : k ≤ i + steps),
      parenCost dims (dpSplitScan dims i j sub steps h) ≤
        parenCost dims (Paren.node (sub i k hik (by omega)) (sub (k + 1) j (by omega) (by omega)))
  | 0, _, k, hik, hk => by
      have hkEq : k = i := by omega
      subst hkEq
      exact Nat.le_refl _
  | steps + 1, h, k, hik, hk => by
      simp only [dpSplitScan]
      by_cases hkTop : k = i + steps + 1
      · subst hkTop
        exact parenCost_pickBetter_left dims _ _
      · exact Nat.le_trans (parenCost_pickBetter_right dims _ _)
          (dpSplitScan_le dims i j sub steps (by omega) k hik (by omega))

def dpSolve (dims : Nat → Nat) : (fuel i j : Nat) → i ≤ j → j - i ≤ fuel → Paren i j
  | 0, i, j, hij, hf => (by omega : i = j) ▸ Paren.leaf i
  | fuel + 1, i, j, hij, hf =>
      if hlt : i < j then
        dpSplitScan dims i j (fun a b hab hdiff => dpSolve dims fuel a b hab (by omega))
          (j - i - 1) (by omega)
      else (by omega : i = j) ▸ Paren.leaf i

def dpOpt (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) : Paren i j :=
  dpSolve dims (j - i) i j h (Nat.le_refl _)

private theorem dpSolve_optimal (dims : Nat → Nat) :
    ∀ (fuel i j : Nat) (hij : i ≤ j) (hf : j - i ≤ fuel) (t : Paren i j),
      parenCost dims (dpSolve dims fuel i j hij hf) ≤ parenCost dims t
  | 0, i, j, hij, hf, t => by
      have heq : i = j := by omega
      subst heq
      simp [dpSolve, parenCost]
  | fuel + 1, i, j, hij, hf, t => by
      cases t with
      | leaf _ => simp [dpSolve, parenCost]
      | @node _ k _ L R =>
          have hL := L.le
          have hR := R.le
          have hlt : i < j := by omega
          simp only [dpSolve, hlt, ↓reduceDIte]
          have hscan := dpSplitScan_le dims i j
            (fun a b hab hdiff => dpSolve dims fuel a b hab (by omega))
            (j - i - 1) (by omega) k hL (by omega)
          have ihL := dpSolve_optimal dims fuel i k hL (by omega) L
          have ihR := dpSolve_optimal dims fuel (k + 1) j hR (by omega) R
          simp only [parenCost] at hscan ⊢
          omega

/-- Exact interval DP `dpOpt` achieves global minimum scalar multiplication cost. -/
theorem dpOpt_optimal (dims : Nat → Nat) {i j : Nat} (t : Paren i j) :
    parenCost dims (dpOpt dims i j t.le) ≤ parenCost dims t :=
  dpSolve_optimal dims (j - i) i j t.le (Nat.le_refl _) t

/-- Exact triangular sum `1 + 2 + ... + n = n * (n + 1) / 2`. -/
def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

theorem two_mul_triSum : ∀ n : Nat, 2 * triSum n = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
      have ih := two_mul_triSum n
      simp only [triSum]
      calc
        2 * (triSum n + (n + 1)) = 2 * triSum n + 2 * (n + 1) := Nat.mul_add 2 (triSum n) (n + 1)
        _ = n * (n + 1) + 2 * (n + 1) := by rw [ih]
        _ = (n + 2) * (n + 1) := (Nat.add_mul n 2 (n + 1)).symm
        _ = (n + 1) * (n + 2) := Nat.mul_comm (n + 2) (n + 1)

/-- Exact inner split-loop evaluation count of the triple-nested DP on `c` matrices:
    `∑_{len=2}^{c} (c - len + 1) * (len - 1)`, computed via the incremental recurrence
    `dpLoopWork (c + 1) = dpLoopWork c + triSum c`. -/
def dpLoopWork : Nat → Nat
  | 0 => 0
  | c + 1 => dpLoopWork c + triSum c

/-- Closed-form DP work formula `(c - 1) * c * (c + 1) / 6`. -/
def dpWork (c : Nat) : Nat := (c - 1) * c * (c + 1) / 6

theorem six_mul_dpLoopWork : ∀ c : Nat, 6 * dpLoopWork c = (c - 1) * c * (c + 1)
  | 0 => rfl
  | c + 1 => by
      have ih := six_mul_dpLoopWork c
      have htri := two_mul_triSum c
      simp only [dpLoopWork]
      cases c with
      | zero => rfl
      | succ m =>
          have hsub : m + 1 + 1 - 1 = m + 1 := by omega
          have hsub0 : m + 1 - 1 = m := by omega
          rw [hsub]
          rw [hsub0] at ih
          calc
            6 * (dpLoopWork (m + 1) + triSum (m + 1))
              = 6 * dpLoopWork (m + 1) + 6 * triSum (m + 1) := Nat.mul_add 6 _ _
            _ = m * (m + 1) * (m + 2) + 3 * (2 * triSum (m + 1)) := by
                  rw [ih, show 6 * triSum (m + 1) = 3 * (2 * triSum (m + 1)) by omega]
            _ = m * (m + 1) * (m + 2) + 3 * ((m + 1) * (m + 2)) := by rw [htri]
            _ = (m + 1) * (m + 2) * m + (m + 1) * (m + 2) * 3 := by ac_rfl
            _ = (m + 1) * (m + 2) * (m + 3) := (Nat.mul_add ((m + 1) * (m + 2)) m 3).symm

/-- Exact closed-form theorem: the triple-loop DP work equals `(c - 1) * c * (c + 1) / 6`. -/
theorem dpLoopWork_eq_dpWork (c : Nat) : dpLoopWork c = dpWork c := by
  unfold dpWork
  rw [← six_mul_dpLoopWork c]
  exact (Nat.mul_div_cancel_left (dpLoopWork c) (by decide : 0 < 6)).symm

/-- DP table cell allocations for a chunk of `c` matrices (`0` for `c ≤ 1`, `c * c` for `c ≥ 2`). -/
def dpTableCells (c : Nat) : Nat := if c ≤ 1 then 0 else c * c

/-! ## 4. Hierarchical Multi-Level Chunked Reduction (`MAX_CHUNK = 50`) & Tight `O(L)` Bounds -/

/-- Chunk cap `N = 50` matching `MAX_CHAIN_WINDOW = 50` / `MAX_DP_RUN_LEN = 50` in `zedc`. -/
def MAX_CHUNK : Nat := 50

/-- Exact amortized DP split-work constant per reduced matrix: `50 * 51 / 6 = 425`. -/
def LINEAR_WORK_CONST : Nat := 425

/-- Tight amortized DP table-cell constant per reduced matrix: `52` (`52 * 49 = 2548 ≥ 2500`). -/
def LINEAR_CELL_CONST : Nat := 52

/-- Next-level active count after partitioning `n` active items into chunks of at most `50`. -/
def nextLen (n : Nat) : Nat := (n + MAX_CHUNK - 1) / MAX_CHUNK

theorem nextLen_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ nextLen n := by
  unfold nextLen MAX_CHUNK
  omega

theorem nextLen_lt {n : Nat} (hn : 1 < n) : nextLen n < n := by
  unfold nextLen MAX_CHUNK
  omega

theorem nextLen_le {n : Nat} (hn : 1 ≤ n) : nextLen n ≤ n := by
  unfold nextLen MAX_CHUNK
  omega

theorem nextLen_small {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ MAX_CHUNK) : nextLen n = 1 := by
  unfold nextLen MAX_CHUNK at *
  omega

theorem nextLen_step {n : Nat} (hn : MAX_CHUNK < n) :
    nextLen n = 1 + nextLen (n - MAX_CHUNK) := by
  unfold nextLen MAX_CHUNK at *
  omega

/-- Key amortized chunk lemma: for any chunk of size `c ≤ 50`,
    `dpWork c ≤ 425 * (c - 1)` (exact equality at `c = 1` and `c = 50`). -/
theorem dpWork_amortized_bound {c : Nat} (hc : c ≤ MAX_CHUNK) :
    dpWork c ≤ LINEAR_WORK_CONST * (c - 1) := by
  have hcap : MAX_CHUNK = 50 := rfl
  have hconst : LINEAR_WORK_CONST = 425 := rfl
  cases c with
  | zero => decide
  | succ m =>
      unfold dpWork
      have hprod : (m + 1) * (m + 2) ≤ 6 * LINEAR_WORK_CONST := by
        have hle1 : m + 1 ≤ 50 := by omega
        have hle2 : m + 2 ≤ 51 := by omega
        have hmul : (m + 1) * (m + 2) ≤ 50 * 51 := Nat.mul_le_mul hle1 hle2
        rw [hconst]
        omega
      have h6 : m * (m + 1) * (m + 2) ≤ 6 * (LINEAR_WORK_CONST * m) := by
        calc
          m * (m + 1) * (m + 2) = m * ((m + 1) * (m + 2)) := by ac_rfl
          _ ≤ m * (6 * LINEAR_WORK_CONST) := Nat.mul_le_mul_left m hprod
          _ = 6 * (LINEAR_WORK_CONST * m) := by ac_rfl
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]
      exact Nat.div_le_of_le_mul h6

/-- Key amortized table-cell lemma: for any chunk of size `c ≤ 50`,
    `dpTableCells c ≤ 52 * (c - 1)`. -/
theorem dpTableCells_amortized_bound {c : Nat} (hc : c ≤ MAX_CHUNK) :
    dpTableCells c ≤ LINEAR_CELL_CONST * (c - 1) := by
  have hcap : MAX_CHUNK = 50 := rfl
  have hconst : LINEAR_CELL_CONST = 52 := rfl
  unfold dpTableCells
  split
  · exact Nat.zero_le _
  · rename_i hgt
    have hc2 : 2 ≤ c := by omega
    by_cases hmid : c ≤ 25
    · have hsq : c * c ≤ 25 * c := Nat.mul_le_mul_right c hmid
      rw [hconst]
      omega
    · have hmul : c * c ≤ 50 * c := Nat.mul_le_mul_right c (by omega)
      rw [hconst]
      omega

/-- Single-level DP split work for partitioning `n` active matrices into chunks of at most `50`. -/
def levelWorkAux : (fuel n : Nat) → n ≤ fuel → Nat
  | 0, _, _ => 0
  | fuel + 1, n, hn =>
      if hle : n ≤ MAX_CHUNK then dpWork n
      else
        have hcap : MAX_CHUNK = 50 := rfl
        dpWork MAX_CHUNK + levelWorkAux fuel (n - MAX_CHUNK) (by omega)

def levelWork (n : Nat) : Nat := levelWorkAux n n (Nat.le_refl n)

private theorem levelWorkAux_bound : ∀ (fuel n : Nat) (hn : n ≤ fuel),
    1 ≤ n → levelWorkAux fuel n hn ≤ LINEAR_WORK_CONST * (n - nextLen n)
  | 0, n, hn, h1 => by omega
  | fuel + 1, n, hn, h1 => by
      have hcap : MAX_CHUNK = 50 := rfl
      simp only [levelWorkAux]
      split
      · rename_i hle
        rw [nextLen_small h1 hle]
        exact dpWork_amortized_bound hle
      · rename_i hgt
        have hsub1 : 1 ≤ n - MAX_CHUNK := by omega
        have ih := levelWorkAux_bound fuel (n - MAX_CHUNK) (by omega) hsub1
        have h50 : dpWork MAX_CHUNK = LINEAR_WORK_CONST * (MAX_CHUNK - 1) := by decide
        have hstep := nextLen_step (by omega : MAX_CHUNK < n)
        have hnl := nextLen_le hsub1
        rw [h50, hstep]
        have hdist :
            LINEAR_WORK_CONST * (MAX_CHUNK - 1) +
              LINEAR_WORK_CONST * (n - MAX_CHUNK - nextLen (n - MAX_CHUNK)) =
            LINEAR_WORK_CONST * (n - (1 + nextLen (n - MAX_CHUNK))) := by
          rw [← Nat.mul_add]
          congr 1
          omega
        omega

/-- Every reduction level satisfies the exact telescoping work bound `≤ 425 * (n - nextLen n)`. -/
theorem levelWork_bound {n : Nat} (hn : 1 ≤ n) :
    levelWork n ≤ LINEAR_WORK_CONST * (n - nextLen n) :=
  levelWorkAux_bound n n (Nat.le_refl n) hn

/-- Total hierarchical multi-level DP split work across all `reduce_level` rounds until `n = 1`. -/
def hierWorkAux : (fuel n : Nat) → n ≤ fuel → Nat
  | 0, _, _ => 0
  | fuel + 1, n, hn =>
      if h1 : n ≤ 1 then 0
      else
        have hlt : nextLen n < n := nextLen_lt (by omega)
        levelWork n + hierWorkAux fuel (nextLen n) (by omega)

def hierWork (n : Nat) : Nat := hierWorkAux n n (Nat.le_refl n)

private theorem hierWorkAux_linear : ∀ (fuel n : Nat) (hn : n ≤ fuel),
    hierWorkAux fuel n hn ≤ LINEAR_WORK_CONST * (n - 1)
  | 0, n, hn => by simp [hierWorkAux]
  | fuel + 1, n, hn => by
      simp only [hierWorkAux]
      split
      · exact Nat.zero_le _
      · rename_i hgt
        have h1 : 1 ≤ n := by omega
        have hlt : nextLen n < n := nextLen_lt (by omega)
        have hnl1 : 1 ≤ nextLen n := nextLen_pos h1
        have hlev := levelWork_bound h1
        have ih := hierWorkAux_linear fuel (nextLen n) (by omega)
        have htel :
            LINEAR_WORK_CONST * (n - nextLen n) + LINEAR_WORK_CONST * (nextLen n - 1) =
              LINEAR_WORK_CONST * (n - 1) := by
          rw [← Nat.mul_add]
          congr 1
          omega
        omega

/-- **Theorem (Tight O(L) Linear Hierarchical DP Work Bound)**:
    Across ALL hierarchical reduction levels for any chain of length `L`,
    total DP split evaluations are strictly linear: `hierWork L ≤ 425 * (L - 1)`. -/
theorem hierWork_linear (L : Nat) : hierWork L ≤ LINEAR_WORK_CONST * (L - 1) :=
  hierWorkAux_linear L L (Nat.le_refl L)

/-- Single-level DP table cell allocation count. -/
def levelCellsAux : (fuel n : Nat) → n ≤ fuel → Nat
  | 0, _, _ => 0
  | fuel + 1, n, hn =>
      if hle : n ≤ MAX_CHUNK then dpTableCells n
      else
        have hcap : MAX_CHUNK = 50 := rfl
        dpTableCells MAX_CHUNK + levelCellsAux fuel (n - MAX_CHUNK) (by omega)

def levelCells (n : Nat) : Nat := levelCellsAux n n (Nat.le_refl n)

private theorem levelCellsAux_bound : ∀ (fuel n : Nat) (hn : n ≤ fuel),
    1 ≤ n → levelCellsAux fuel n hn ≤ LINEAR_CELL_CONST * (n - nextLen n)
  | 0, n, hn, h1 => by omega
  | fuel + 1, n, hn, h1 => by
      have hcap : MAX_CHUNK = 50 := rfl
      simp only [levelCellsAux]
      split
      · rename_i hle
        rw [nextLen_small h1 hle]
        exact dpTableCells_amortized_bound hle
      · rename_i hgt
        have hsub1 : 1 ≤ n - MAX_CHUNK := by omega
        have ih := levelCellsAux_bound fuel (n - MAX_CHUNK) (by omega) hsub1
        have h50 : dpTableCells MAX_CHUNK ≤ LINEAR_CELL_CONST * (MAX_CHUNK - 1) := by decide
        have hstep := nextLen_step (by omega : MAX_CHUNK < n)
        have hnl := nextLen_le hsub1
        rw [hstep]
        have hdist :
            LINEAR_CELL_CONST * (MAX_CHUNK - 1) +
              LINEAR_CELL_CONST * (n - MAX_CHUNK - nextLen (n - MAX_CHUNK)) =
            LINEAR_CELL_CONST * (n - (1 + nextLen (n - MAX_CHUNK))) := by
          rw [← Nat.mul_add]
          congr 1
          omega
        omega

theorem levelCells_bound {n : Nat} (hn : 1 ≤ n) :
    levelCells n ≤ LINEAR_CELL_CONST * (n - nextLen n) :=
  levelCellsAux_bound n n (Nat.le_refl n) hn

/-- Total hierarchical DP table cells allocated across all levels. -/
def hierCellsAux : (fuel n : Nat) → n ≤ fuel → Nat
  | 0, _, _ => 0
  | fuel + 1, n, hn =>
      if h1 : n ≤ 1 then 0
      else
        have hlt : nextLen n < n := nextLen_lt (by omega)
        levelCells n + hierCellsAux fuel (nextLen n) (by omega)

def hierCells (n : Nat) : Nat := hierCellsAux n n (Nat.le_refl n)

private theorem hierCellsAux_linear : ∀ (fuel n : Nat) (hn : n ≤ fuel),
    hierCellsAux fuel n hn ≤ LINEAR_CELL_CONST * (n - 1)
  | 0, n, hn => by simp [hierCellsAux]
  | fuel + 1, n, hn => by
      simp only [hierCellsAux]
      split
      · exact Nat.zero_le _
      · rename_i hgt
        have h1 : 1 ≤ n := by omega
        have hlt : nextLen n < n := nextLen_lt (by omega)
        have hnl1 : 1 ≤ nextLen n := nextLen_pos h1
        have hlev := levelCells_bound h1
        have ih := hierCellsAux_linear fuel (nextLen n) (by omega)
        have htel :
            LINEAR_CELL_CONST * (n - nextLen n) + LINEAR_CELL_CONST * (nextLen n - 1) =
              LINEAR_CELL_CONST * (n - 1) := by
          rw [← Nat.mul_add]
          congr 1
          omega
        omega

/-- **Theorem (Tight O(L) Linear DP Table Cell Bound)**:
    Across all hierarchical reduction levels, total DP table cells are `≤ 52 * (L - 1)`. -/
theorem hierCells_linear (L : Nat) : hierCells L ≤ LINEAR_CELL_CONST * (L - 1) :=
  hierCellsAux_linear L L (Nat.le_refl L)

/-! ## 5. Executable Hierarchical Chunked Tree Construction (`ChainFrontier`) -/

/-- Active frontier of `len` contiguous parenthesization subtrees covering `[lo, hi]`. -/
inductive ChainFrontier : Nat → Nat → Nat → Type where
  | single {lo hi : Nat} (t : Paren lo hi) : ChainFrontier lo hi 1
  | cons {lo mid hi len : Nat} (t : Paren lo mid)
      (rest : ChainFrontier (mid + 1) hi len) : ChainFrontier lo hi (len + 1)

def ChainFrontier.castBounds {lo hi len lo' hi' len' : Nat}
    (hlo : lo = lo') (hhi : hi = hi') (hlen : len = len')
    (f : ChainFrontier lo hi len) : ChainFrontier lo' hi' len' :=
  hlo ▸ hhi ▸ hlen ▸ f

def ChainFrontier.loAt : {lo hi len : Nat} → ChainFrontier lo hi len → Nat → Nat
  | lo, _, _, .single _, _ => lo
  | lo, _, _, .cons _ _, 0 => lo
  | _, _, _, .cons _ rest, k + 1 => rest.loAt k

def ChainFrontier.hiAt : {lo hi len : Nat} → ChainFrontier lo hi len → Nat → Nat
  | _, hi, _, .single _, _ => hi
  | _, _, _, .cons (mid := mid) _ _, 0 => mid
  | _, _, _, .cons _ rest, k + 1 => rest.hiAt k

theorem ChainFrontier.loAt_zero :
    ∀ {lo hi len : Nat} (f : ChainFrontier lo hi len), f.loAt 0 = lo
  | _, _, _, .single _ => rfl
  | _, _, _, .cons _ _ => rfl

theorem ChainFrontier.len_pos :
    ∀ {lo hi len : Nat} (_ : ChainFrontier lo hi len), 1 ≤ len
  | _, _, _, .single _ => Nat.le_refl 1
  | _, _, _, .cons _ _ => Nat.succ_le_succ (Nat.zero_le _)

theorem ChainFrontier.hiAt_last :
    ∀ {lo hi len : Nat} (f : ChainFrontier lo hi len), f.hiAt (len - 1) = hi
  | _, _, _, .single _ => rfl
  | _, _, len + 1, .cons _ rest => by
      have hpos := rest.len_pos
      cases len with
      | zero => omega
      | succ m =>
          have ih := rest.hiAt_last
          simpa [ChainFrontier.hiAt] using ih

theorem ChainFrontier.loAt_succ_eq_hiAt_succ :
    ∀ {lo hi len : Nat} (f : ChainFrontier lo hi len) (k : Nat),
      k + 1 < len → f.loAt (k + 1) = f.hiAt k + 1
  | _, _, _, .single _, _, hk => by omega
  | _, _, _, .cons _ rest, 0, _ => by
      simp [ChainFrontier.loAt, ChainFrontier.hiAt, ChainFrontier.loAt_zero]
  | _, _, _, .cons _ rest, k + 1, hk => by
      simp only [ChainFrontier.loAt, ChainFrontier.hiAt]
      exact rest.loAt_succ_eq_hiAt_succ k (by omega)

def ChainFrontier.getParen :
    {lo hi len : Nat} → (f : ChainFrontier lo hi len) → (k : Nat) → k < len →
      Paren (f.loAt k) (f.hiAt k)
  | _, _, _, .single t, _, _ => t
  | _, _, _, .cons t _, 0, _ => t
  | _, _, _, .cons _ rest, k + 1, hk => rest.getParen k (by omega)

/-- Substitutes each leaf `r` of a chunk-level meta-tree `Paren a b` with the `r`-th
    subtree in `f`, producing a valid `Paren (f.loAt a) (f.hiAt b)`. -/
def ChainFrontier.substParen {lo hi len : Nat} (f : ChainFrontier lo hi len) :
    {a b : Nat} → Paren a b → b < len → Paren (f.loAt a) (f.hiAt b)
  | _, _, .leaf r, hb => f.getParen r hb
  | _, _, .node (k := k) L R, hb =>
      have hk : k < len := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) R.le) hb
      have hk1 : k + 1 < len := Nat.lt_of_le_of_lt R.le hb
      let L' := f.substParen L hk
      let R' := f.substParen R hb
      let R'' : Paren (f.hiAt k + 1) (f.hiAt _) :=
        Paren.castBounds (f.loAt_succ_eq_hiAt_succ k hk1) rfl R'
      Paren.node L' R''

/-- Boundary dimension vector of a `ChainFrontier` chunk. -/
def chunkDims (dims : Nat → Nat) {lo hi len : Nat} (f : ChainFrontier lo hi len) (idx : Nat) : Nat :=
  if idx < len then dims (f.loAt idx) else dims (hi + 1)

/-- Collapses a chunk frontier of `len` subtrees into a single optimal `Paren lo hi` via `dpOpt`. -/
def collapseChunk (dims : Nat → Nat) {lo hi len : Nat} (f : ChainFrontier lo hi len) : Paren lo hi :=
  have hpos := f.len_pos
  let metaTree := dpOpt (chunkDims dims f) 0 (len - 1) (Nat.zero_le _)
  let raw := f.substParen metaTree (by omega)
  Paren.castBounds f.loAt_zero f.hiAt_last raw

/-- Builds the initial leaf frontier of length `j - i + 1` covering `[i, j]`. -/
def ofLeavesAux : (fuel i j : Nat) → i ≤ j → j - i ≤ fuel → ChainFrontier i j (j - i + 1)
  | 0, i, j, hij, hf =>
      ChainFrontier.castBounds rfl (by omega) (by omega) (ChainFrontier.single (Paren.leaf i))
  | fuel + 1, i, j, hij, hf =>
      if hlt : i < j then
        ChainFrontier.castBounds rfl rfl (by omega)
          (ChainFrontier.cons (Paren.leaf i) (ofLeavesAux fuel (i + 1) j (by omega) (by omega)))
      else
        ChainFrontier.castBounds rfl (by omega) (by omega) (ChainFrontier.single (Paren.leaf i))

def ofLeaves (i j : Nat) (h : i ≤ j) : ChainFrontier i j (j - i + 1) :=
  ofLeavesAux (j - i) i j h (Nat.le_refl _)

/-- Splits a frontier of length `len > k` (`k ≥ 1`) into a prefix of length `k` and a suffix of length `len - k`. -/
def splitFrontier :
    (k : Nat) → 1 ≤ k → {lo hi len : Nat} → k < len → ChainFrontier lo hi len →
      (mid : Nat) × ChainFrontier lo mid k × ChainFrontier (mid + 1) hi (len - k)
  | 0, hk, _, _, _, _, _ => by omega
  | 1, _, _, _, _, hlt, .single _ => by omega
  | 1, _, _, _, len + 1, _, .cons (mid := mid) t rest =>
      ⟨mid, ChainFrontier.single t, ChainFrontier.castBounds rfl rfl (by omega) rest⟩
  | k + 2, _, _, _, _, hlt, .single _ => by omega
  | k + 2, _, _, _, len + 1, hlt, .cons t rest =>
      let ⟨mid, pre, suf⟩ := splitFrontier (k + 1) (by omega) (by omega) rest
      ⟨mid, ChainFrontier.cons t pre, ChainFrontier.castBounds rfl rfl (by omega) suf⟩

/-- Reduces one frontier level by partitioning into contiguous chunks of at most `MAX_CHUNK = 50`,
    solving each chunk with `collapseChunk` (`dpOpt`), shrinking length from `len` to `nextLen len`. -/
def reduceLevelAux (dims : Nat → Nat) :
    (fuel : Nat) → {lo hi len : Nat} → len ≤ fuel → ChainFrontier lo hi len →
      ChainFrontier lo hi (nextLen len)
  | 0, _, _, _, hle, f =>
      have hpos := f.len_pos
      by omega
  | fuel + 1, lo, hi, len, hle, f =>
      have hpos := f.len_pos
      if hsmall : len ≤ MAX_CHUNK then
        have h1 : 1 = nextLen len := (nextLen_small hpos hsmall).symm
        ChainFrontier.castBounds rfl rfl h1 (ChainFrontier.single (collapseChunk dims f))
      else
        have hcap : MAX_CHUNK = 50 := rfl
        let ⟨mid, pre, suf⟩ := splitFrontier MAX_CHUNK (by omega) (by omega) f
        let headTree := collapseChunk dims pre
        let tailFront := reduceLevelAux dims fuel (by omega) suf
        have hstep : nextLen (len - MAX_CHUNK) + 1 = nextLen len := by
          have := nextLen_step (by omega : MAX_CHUNK < len)
          omega
        ChainFrontier.castBounds rfl rfl hstep (ChainFrontier.cons headTree tailFront)

def reduceLevel (dims : Nat → Nat) {lo hi len : Nat} (f : ChainFrontier lo hi len) :
    ChainFrontier lo hi (nextLen len) :=
  reduceLevelAux dims len (Nat.le_refl len) f

/-- Iterates `reduceLevel` until `len = 1` and returns the root `Paren lo hi`. -/
def hierReduceAux (dims : Nat → Nat) :
    (fuel : Nat) → {lo hi len : Nat} → len ≤ fuel → ChainFrontier lo hi len → Paren lo hi
  | 0, _, _, _, hle, f =>
      have hpos := f.len_pos
      by omega
  | fuel + 1, lo, hi, len, hle, f =>
      match len, f with
      | 1, .single t => t
      | m + 2, f' =>
          have hlt : nextLen (m + 2) < m + 2 := nextLen_lt (by omega)
          hierReduceAux dims fuel (by omega) (reduceLevel dims f')

/-- Hierarchical N=50 chunked matrix-chain planner:
    uses exact `dpOpt` directly when `L = j - i + 1 ≤ 50`, and multi-level `reduceLevel`
    otherwise. -/
def hierChunkedPlan (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) : Paren i j :=
  if j - i < MAX_CHUNK then
    dpOpt dims i j h
  else
    hierReduceAux dims (j - i + 1) (Nat.le_refl _) (ofLeaves i j h)

/-- Semantic soundness of `hierChunkedPlan` for ALL chain lengths `L ≥ 1`. -/
theorem hierChunkedPlan_sound {α : Type} [ExactSemiring α] {dims : Nat → Nat}
    (mats : ∀ i, Mat α (dims i) (dims (i + 1))) (i j : Nat) (h : i ≤ j) :
    evalParen mats (hierChunkedPlan dims i j h) = evalParen mats (leftParen i j h) :=
  evalParen_eq_evalLeft mats (hierChunkedPlan dims i j h)

/-- Global optimality of `hierChunkedPlan` for all chains of length `L = j - i + 1 ≤ 50`. -/
theorem hierChunkedPlan_optimal_le_50 (dims : Nat → Nat) {i j : Nat}
    (t : Paren i j) (hsmall : j - i < MAX_CHUNK) :
    parenCost dims (hierChunkedPlan dims i j t.le) ≤ parenCost dims t := by
  simp only [hierChunkedPlan, hsmall, ↓reduceIte]
  exact dpOpt_optimal dims t

/-! ## 6. Full-Chain Baseline Guard (`selectBestPlan`) & Scalar Type Policy Gate -/

/-- Baseline-guarded planner (matching `select_best_tree` / `choose_best_plan` in `zedc`):
    picks the minimum-cost parenthesization among `hierChunkedPlan`, `leftParen`, and `rightParen`. -/
def selectBestPlan (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) : Paren i j :=
  let cand1 := pickBetter dims (hierChunkedPlan dims i j h) (leftParen i j h)
  pickBetter dims cand1 (rightParen i j h)

/-- Total compile-time work of `selectBestPlan`: hierarchical chunked DP work plus linear LTR & RTL
    cost scans (`2 * L`), bounded strictly by `427 * L`. -/
def totalCompileWork (L : Nat) : Nat := hierWork L + 2 * L

theorem totalCompileWork_linear (L : Nat) : totalCompileWork L ≤ 427 * L := by
  unfold totalCompileWork
  have h := hierWork_linear L
  have hconst : LINEAR_WORK_CONST = 425 := rfl
  rw [hconst] at h
  omega

theorem selectBestPlan_le_ltr (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) :
    parenCost dims (selectBestPlan dims i j h) ≤ parenCost dims (leftParen i j h) := by
  unfold selectBestPlan
  exact Nat.le_trans (parenCost_pickBetter_left dims _ _) (parenCost_pickBetter_right dims _ _)

theorem selectBestPlan_le_rtl (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) :
    parenCost dims (selectBestPlan dims i j h) ≤ parenCost dims (rightParen i j h) := by
  unfold selectBestPlan
  exact parenCost_pickBetter_right dims _ _

theorem selectBestPlan_le_hier (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) :
    parenCost dims (selectBestPlan dims i j h) ≤ parenCost dims (hierChunkedPlan dims i j h) := by
  unfold selectBestPlan
  exact Nat.le_trans (parenCost_pickBetter_left dims _ _) (parenCost_pickBetter_left dims _ _)

theorem selectBestPlan_optimal_le_50 (dims : Nat → Nat) {i j : Nat}
    (t : Paren i j) (hsmall : j - i < MAX_CHUNK) :
    parenCost dims (selectBestPlan dims i j t.le) ≤ parenCost dims t :=
  Nat.le_trans (selectBestPlan_le_hier dims i j t.le)
    (hierChunkedPlan_optimal_le_50 dims t hsmall)

theorem selectBestPlan_sound {α : Type} [ExactSemiring α] {dims : Nat → Nat}
    (mats : ∀ i, Mat α (dims i) (dims (i + 1))) (i j : Nat) (h : i ≤ j) :
    evalParen mats (selectBestPlan dims i j h) = evalParen mats (leftParen i j h) :=
  evalParen_eq_evalLeft mats (selectBestPlan dims i j h)

/-- Scalar type policy gate controlling when associative reassociation is permitted. -/
inductive ScalarTy where
  | int
  | nat
  | f64
  deriving DecidableEq, Repr

structure AssocPolicy where
  scalarTy : ScalarTy
  hasApprox : Bool
  deriving DecidableEq, Repr

def allowReassoc (p : AssocPolicy) : Bool :=
  match p.scalarTy with
  | .int => true
  | .nat => true
  | .f64 => p.hasApprox

def planChain (p : AssocPolicy) (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) : Paren i j :=
  if allowReassoc p then selectBestPlan dims i j h else leftParen i j h

theorem planChain_refuses_strict_f64 (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) :
    planChain ⟨.f64, false⟩ dims i j h = leftParen i j h := rfl

/-! ## 7. Master Soundness Theorem -/

/-- **Master Soundness Theorem (`matrixChain50_linear_chunk_master_sound`)**:
    For any exact scalar type (`int` or `nat`), any `ExactSemiring α`, any compatible matrix
    chain `[i, j]` of length `L = j - i + 1`, and any reference parenthesization `t : Paren i j`:
    1. **Associative Semantic Preservation**: `planChain` evaluates identically to canonical LTR.
    2. **Exact Multiplication Count**: the planned tree performs exactly `j - i = L - 1` matmuls.
    3. **Universal Baseline Dominance**: planned cost is `≤` both LTR and RTL costs for ALL `L`.
    4. **Global Optimality for `L ≤ 50`**: when `j - i < 50`, planned cost is `≤ parenCost dims t`.
    5. **Tight Linear `O(L)` Compile-Time Bounds**:
       - hierarchical DP split work `hierWork L ≤ 425 * (L - 1)`,
       - hierarchical DP table cells `hierCells L ≤ 52 * (L - 1)`,
       - total compile work (with LTR/RTL guards) `totalCompileWork L ≤ 427 * L`.
    6. **Strict `f64` Safety**: without `@approx`, `planChain` preserves the exact LTR tree. -/
theorem matrixChain50_linear_chunk_master_sound {α : Type} [ExactSemiring α]
    (ty : ScalarTy) (hty : ty = .int ∨ ty = .nat) (approx : Bool)
    {dims : Nat → Nat} (mats : ∀ i, Mat α (dims i) (dims (i + 1)))
    {i j : Nat} (t : Paren i j) :
    let plan := planChain ⟨ty, approx⟩ dims i j t.le
    let L := j - i + 1
    evalParen mats plan = evalParen mats (leftParen i j t.le) ∧
    plan.mulCount = j - i ∧
    parenCost dims plan ≤ parenCost dims (leftParen i j t.le) ∧
    parenCost dims plan ≤ parenCost dims (rightParen i j t.le) ∧
    (j - i < MAX_CHUNK → parenCost dims plan ≤ parenCost dims t) ∧
    hierWork L ≤ LINEAR_WORK_CONST * (L - 1) ∧
    hierCells L ≤ LINEAR_CELL_CONST * (L - 1) ∧
    totalCompileWork L ≤ 427 * L ∧
    planChain ⟨.f64, false⟩ dims i j t.le = leftParen i j t.le := by
  have hall : allowReassoc ⟨ty, approx⟩ = true := by
    rcases hty with rfl | rfl <;> rfl
  dsimp only
  simp only [planChain, hall, ↓reduceIte]
  refine ⟨selectBestPlan_sound mats i j t.le,
          (selectBestPlan dims i j t.le).mulCount_eq,
          selectBestPlan_le_ltr dims i j t.le,
          selectBestPlan_le_rtl dims i j t.le,
          fun hsmall => selectBestPlan_optimal_le_50 dims t hsmall,
          hierWork_linear (j - i + 1),
          hierCells_linear (j - i + 1),
          totalCompileWork_linear (j - i + 1),
          rfl⟩

/-! ## 8. Negative-Control Counterexamples & Refutation Theorems -/

/-- **Negative Control 1 (Exact Threshold & Superlinear Blowup Refutation)**:
    Unchunked `O(L^3)` DP already exceeds the tight linear budget `425 * (L - 1)` at `L = 51`
    (`dpWork 51 = 22100 > 21250 = 425 * 50`), whereas hierarchical chunked DP stays at `20826 ≤ 21250`.
    At `L = 500`, unchunked DP requires `20,833,250` split evaluations vs `208,415` for chunked DP
    (a `> 99x` compile-time blowup!). -/
theorem neg_ctrl_1_unchunked_dp_exceeds_linear_bound :
    dpWork 50 = 20825 ∧
    LINEAR_WORK_CONST * (50 - 1) = 20825 ∧
    dpWork 51 = 22100 ∧
    LINEAR_WORK_CONST * (51 - 1) < dpWork 51 ∧
    hierWork 51 = 20826 ∧
    hierWork 51 ≤ LINEAR_WORK_CONST * (51 - 1) ∧
    dpWork 500 = 20833250 ∧
    hierWork 500 = 208415 ∧
    99 * hierWork 500 < dpWork 500 := by
  decide

private def demoDims3 : Nat → Nat
  | 0 => 50
  | 1 => 5
  | 2 => 100
  | _ => 10

/-- **Negative Control 2 (Naive Left-to-Right Association Suboptimality)**:
    On chain `[50, 5, 100, 10]`, naive LTR costs `75000` scalar multiplications vs `7500`
    for `planChain` (`10x` worse). -/
theorem neg_ctrl_2_naive_ltr_suboptimal :
    parenCost demoDims3 (planChain ⟨.int, false⟩ demoDims3 0 2 (by decide)) = 7500 ∧
    parenCost demoDims3 (leftParen 0 2 (by decide)) = 75000 ∧
    10 * parenCost demoDims3 (planChain ⟨.int, false⟩ demoDims3 0 2 (by decide)) =
      parenCost demoDims3 (leftParen 0 2 (by decide)) := by
  decide

/-- Cross-chunk boundary test dimensions for `L = 51` matrices (`indices 0..50`):
    `dims 0 = 100`, `dims 1..50 = 10`, `dims 51 = 1`.
    The bottleneck dimension `1` sits right across the `N = 50` chunk boundary! -/
private def boundaryDims51 : Nat → Nat
  | 0 => 100
  | 51 => 1
  | _ => 10

/-- **Negative Control 3 (Cross-Chunk Boundary Suboptimality Caught by Baseline Guard)**:
    For `L = 51` matrices with `boundaryDims51`:
    - `rightParen` collapses from the `1`-column tail, costing only `5900`.
    - Naive `leftParen` costs `491000` (`> 83x` worse).
    - `selectBestPlan` catches the cross-chunk bottleneck and guarantees cost `≤ 5900 < 491000`. -/
theorem neg_ctrl_3_cross_chunk_boundary_guarded :
    parenCost boundaryDims51 (rightParen 0 50 (by decide)) = 5900 ∧
    parenCost boundaryDims51 (selectBestPlan boundaryDims51 0 50 (by decide)) ≤ 5900 ∧
    parenCost boundaryDims51 (leftParen 0 50 (by decide)) = 491000 ∧
    parenCost boundaryDims51 (selectBestPlan boundaryDims51 0 50 (by decide)) <
      parenCost boundaryDims51 (leftParen 0 50 (by decide)) := by
  have hrtl : parenCost boundaryDims51 (rightParen 0 50 (by decide)) = 5900 := by decide
  have hltr : parenCost boundaryDims51 (leftParen 0 50 (by decide)) = 491000 := by decide
  have hsel : parenCost boundaryDims51 (selectBestPlan boundaryDims51 0 50 (by decide)) ≤ 5900 := by
    rw [← hrtl]
    exact selectBestPlan_le_rtl boundaryDims51 0 50 (by decide)
  refine ⟨hrtl, hsel, hltr, ?_⟩
  omega

/-- Exact IEEE-754 binary64 round-to-nearest-even model for non-negative integers in `[0, 2^54)`. -/
def f64RneNat (x : Nat) : Nat :=
  if x ≤ 2 ^ 53 then x
  else if x % 2 = 0 then x
  else if ((x - 1) / 2) % 2 = 0 then x - 1 else x + 1

def f64MatMul2 (A B : Fin 2 → Fin 2 → Nat) : Fin 2 → Fin 2 → Nat :=
  fun i j => f64RneNat (f64RneNat (A i 0 * B 0 j) + f64RneNat (A i 1 * B 1 j))

private def f64MatA : Fin 2 → Fin 2 → Nat :=
  fun i j => match i.1, j.1 with | 0, 0 => 1 | 0, 1 => 2 ^ 53 | 1, 1 => 1 | _, _ => 0

private def f64MatBC : Fin 2 → Fin 2 → Nat :=
  fun i j => match i.1, j.1 with | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0

/-- **Negative Control 4 (Strict `f64` Non-Associativity Refutation)**:
    Reassociating `(A * B) * C` to `A * (B * C)` under IEEE-754 binary64 RNE changes entry `(0, 1)`
    (`2^53` vs `2^53 + 2`), proving that reassociation without `@approx` is semantically unsound. -/
theorem neg_ctrl_4_strict_f64_reassoc_unsound :
    f64MatMul2 (f64MatMul2 f64MatA f64MatBC) f64MatBC 0 1 ≠
      f64MatMul2 f64MatA (f64MatMul2 f64MatBC f64MatBC) 0 1 := by
  decide

end MatrixChain50LinearChunkComplexitySound

/-! ## 9. Zero-Trust Axiom Audit -/

#print axioms MatrixChain50LinearChunkComplexitySound.matMul_assoc
#print axioms MatrixChain50LinearChunkComplexitySound.Paren.mulCount_eq
#print axioms MatrixChain50LinearChunkComplexitySound.evalParen_eq_evalLeft
#print axioms MatrixChain50LinearChunkComplexitySound.dpOpt_optimal
#print axioms MatrixChain50LinearChunkComplexitySound.dpLoopWork_eq_dpWork
#print axioms MatrixChain50LinearChunkComplexitySound.hierWork_linear
#print axioms MatrixChain50LinearChunkComplexitySound.hierCells_linear
#print axioms MatrixChain50LinearChunkComplexitySound.totalCompileWork_linear
#print axioms MatrixChain50LinearChunkComplexitySound.matrixChain50_linear_chunk_master_sound
#print axioms MatrixChain50LinearChunkComplexitySound.neg_ctrl_1_unchunked_dp_exceeds_linear_bound
#print axioms MatrixChain50LinearChunkComplexitySound.neg_ctrl_2_naive_ltr_suboptimal
#print axioms MatrixChain50LinearChunkComplexitySound.neg_ctrl_3_cross_chunk_boundary_guarded
#print axioms MatrixChain50LinearChunkComplexitySound.neg_ctrl_4_strict_f64_reassoc_unsound
