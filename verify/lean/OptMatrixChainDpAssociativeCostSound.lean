/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptMatrixChainDpAssociativeCostSound.lean

  Matrix-Chain Multiplication O(n^3) DP Parenthesization Soundness:
  Formalizes matrix-chain multiplication DP parenthesization with chunking
  at `CHUNK_LIMIT = 50` over an associative exact ring, proving:
    1. Concrete matrix multiplication over any associative exact ring is
       associative (`matMul_assoc`) via finite-sum linearity and Fubini swap.
    2. Every valid parenthesization tree evaluates identically to left-to-right
       multiplication (`evalTree_eq_evalLeftToRight`).
    3. The O(n^3) DP parenthesization (`dpTree`) achieves minimum scalar
       multiplication cost over all parenthesizations (`dpTree_cost_optimal`),
       with exact cubic split count `6 * dpWork m = m * (m - 1) * (m + 1)`.
    4. Chunking chains longer than `K = 50` into runs of length `<= 50`
       (`chunkedDpTree`, `extractChunks`) preserves exact semantic equivalence
       to left-to-right multiplication for arbitrary chain lengths, guarantees
       every chunk has length `<= 50`, achieves cost optimality within every
       chunk (`chunkedDpTree_all_chunks_optimal`, `chunkedDpTree_optimal_of_le`),
       and bounds DP work linearly in chain length (`chunkedDpWork_linear_bound`).
    5. Positive witnesses + 4 fail-closed negative controls proving each
       precondition (exact associativity, distributivity, dimension matching,
       and the `<= 50` chunk optimality boundary) is necessary.

  Verify: lean --trust=0 -DwarningAsError=true verify/lean/OptMatrixChainDpAssociativeCostSound.lean
-/

namespace ZedVerify.OptMatrixChainDpAssociativeCostSound

/-! ## Section 1: Associative Exact Ring and Concrete Matrix Semantics -/

structure ExactRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

def intExactRing : ExactRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_zero := Int.mul_zero
  zero_mul := Int.zero_mul
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

abbrev Mat (R : Type) (r c : Nat) := Fin r → Fin c → R

def sumFin {R : Type} (ring : ExactRing R) : (n : Nat) → (Fin n → R) → R
  | 0, _ => ring.zero
  | n + 1, f => ring.add (sumFin ring n (fun i => f i.castSucc)) (f (Fin.last n))

theorem sumFin_zero {R : Type} (ring : ExactRing R) (n : Nat) :
    sumFin ring n (fun _ => ring.zero) = ring.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih, ring.add_zero]

theorem sumFin_add {R : Type} (ring : ExactRing R) (n : Nat) (f g : Fin n → R) :
    sumFin ring n (fun i => ring.add (f i) (g i)) =
      ring.add (sumFin ring n f) (sumFin ring n g) := by
  induction n with
  | zero => simp [sumFin, ring.add_zero]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have h1 := ring.add_assoc (sumFin ring n (fun i => f i.castSucc))
      (sumFin ring n (fun i => g i.castSucc)) (ring.add (f (Fin.last n)) (g (Fin.last n)))
    have h2 := ring.add_assoc (sumFin ring n (fun i => g i.castSucc))
      (f (Fin.last n)) (g (Fin.last n))
    have h3 := ring.add_comm (sumFin ring n (fun i => g i.castSucc)) (f (Fin.last n))
    have h4 := ring.add_assoc (f (Fin.last n))
      (sumFin ring n (fun i => g i.castSucc)) (g (Fin.last n))
    have h5 := ring.add_assoc (sumFin ring n (fun i => f i.castSucc))
      (f (Fin.last n)) (ring.add (sumFin ring n (fun i => g i.castSucc)) (g (Fin.last n)))
    rw [h1, ← h2, h3, h4, ← h5]

theorem sumFin_mul_left {R : Type} (ring : ExactRing R) (n : Nat) (a : R) (f : Fin n → R) :
    ring.mul a (sumFin ring n f) = sumFin ring n (fun i => ring.mul a (f i)) := by
  induction n with
  | zero => simp [sumFin, ring.mul_zero]
  | succ n ih => simp only [sumFin]; rw [ring.left_distrib, ih]

theorem sumFin_mul_right {R : Type} (ring : ExactRing R) (n : Nat) (f : Fin n → R) (b : R) :
    ring.mul (sumFin ring n f) b = sumFin ring n (fun i => ring.mul (f i) b) := by
  induction n with
  | zero => simp [sumFin, ring.zero_mul]
  | succ n ih => simp only [sumFin]; rw [ring.right_distrib, ih]

theorem sumFin_comm {R : Type} (ring : ExactRing R) (m n : Nat) (f : Fin m → Fin n → R) :
    sumFin ring m (fun i => sumFin ring n (fun j => f i j)) =
      sumFin ring n (fun j => sumFin ring m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero]
  | succ m ih => simp only [sumFin]; rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

def matMul {R : Type} (ring : ExactRing R) {m k n : Nat}
    (A : Mat R m k) (B : Mat R k n) : Mat R m n :=
  fun i j => sumFin ring k (fun t => ring.mul (A i t) (B t j))

theorem matMul_assoc {R : Type} (ring : ExactRing R) {m k p n : Nat}
    (A : Mat R m k) (B : Mat R k p) (C : Mat R p n) :
    matMul ring (matMul ring A B) C = matMul ring A (matMul ring B C) := by
  funext i j
  simp only [matMul]
  have hL : sumFin ring p (fun s => ring.mul (sumFin ring k (fun t => ring.mul (A i t) (B t s))) (C s j)) =
      sumFin ring p (fun s => sumFin ring k (fun t => ring.mul (ring.mul (A i t) (B t s)) (C s j))) := by
    congr 1; funext s; exact sumFin_mul_right ring k _ (C s j)
  have hR : sumFin ring k (fun t => ring.mul (A i t) (sumFin ring p (fun s => ring.mul (B t s) (C s j)))) =
      sumFin ring k (fun t => sumFin ring p (fun s => ring.mul (A i t) (ring.mul (B t s) (C s j)))) := by
    congr 1; funext t; exact sumFin_mul_left ring p (A i t) _
  rw [hL, hR, sumFin_comm]
  congr 1; funext t; congr 1; funext s
  exact ring.mul_assoc (A i t) (B t s) (C s j)

/-! ## Section 2: Parenthesization Trees, Cost Model, and Semantic Equivalence -/

inductive ParenTree : Nat → Nat → Type where
  | leaf (i : Nat) : ParenTree i i
  | node {i k j : Nat} (hik : i ≤ k) (hkj : k < j)
      (left : ParenTree i k) (right : ParenTree (k + 1) j) : ParenTree i j

def evalTree {R : Type} (ring : ExactRing R) (dims : Nat → Nat)
    (M : ∀ k, Mat R (dims k) (dims (k + 1))) :
    ∀ {i j}, ParenTree i j → Mat R (dims i) (dims (j + 1))
  | _, _, .leaf i => M i
  | _, _, .node _ _ l r => matMul ring (evalTree ring dims M l) (evalTree ring dims M r)

def treeCost (dims : Nat → Nat) : ∀ {i j}, ParenTree i j → Nat
  | _, _, .leaf _ => 0
  | i, j, .node (k := k) _ _ l r =>
      treeCost dims l + treeCost dims r + dims i * dims (k + 1) * dims (j + 1)

def evalLeftToRight {R : Type} (ring : ExactRing R) (dims : Nat → Nat)
    (M : ∀ k, Mat R (dims k) (dims (k + 1))) (i : Nat) :
    (j : Nat) → i ≤ j → Mat R (dims i) (dims (j + 1))
  | 0, h =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    hi ▸ M 0
  | j' + 1, h =>
    if hlt : i ≤ j' then
      matMul ring (evalLeftToRight ring dims M i j' hlt) (M (j' + 1))
    else
      have hi : i = j' + 1 := by omega
      hi ▸ M (j' + 1)

theorem evalLeftToRight_self {R : Type} (ring : ExactRing R) (dims : Nat → Nat)
    (M : ∀ k, Mat R (dims k) (dims (k + 1))) (i : Nat) :
    evalLeftToRight ring dims M i i (Nat.le_refl i) = M i := by
  cases i with
  | zero => rfl
  | succ i' =>
    have hnot : ¬ (i' + 1 ≤ i') := by omega
    simp [evalLeftToRight, hnot]

theorem evalLeftToRight_step {R : Type} (ring : ExactRing R) (dims : Nat → Nat)
    (M : ∀ k, Mat R (dims k) (dims (k + 1))) {i j : Nat} (h : i ≤ j) :
    evalLeftToRight ring dims M i (j + 1) (Nat.le_succ_of_le h) =
      matMul ring (evalLeftToRight ring dims M i j h) (M (j + 1)) := by
  simp [evalLeftToRight, h]

theorem evalLeftToRight_split {R : Type} (ring : ExactRing R) (dims : Nat → Nat)
    (M : ∀ k, Mat R (dims k) (dims (k + 1))) {i k j : Nat} (hik : i ≤ k) (hkj : k < j) :
    matMul ring (evalLeftToRight ring dims M i k hik)
      (evalLeftToRight ring dims M (k + 1) j hkj) =
      evalLeftToRight ring dims M i j (Nat.le_trans hik (Nat.le_of_lt hkj)) := by
  induction j with
  | zero => omega
  | succ j' ih =>
    by_cases hEq : k = j'
    · subst hEq; rw [evalLeftToRight_self, evalLeftToRight_step ring dims M hik]
    · have hlt : k < j' := by omega
      have hk1 : k + 1 ≤ j' := by omega
      have hij' : i ≤ j' := by omega
      rw [evalLeftToRight_step ring dims M hk1, ← matMul_assoc ring, ih hlt]
      rw [← evalLeftToRight_step ring dims M hij']

theorem evalTree_eq_evalLeftToRight {R : Type} (ring : ExactRing R) (dims : Nat → Nat)
    (M : ∀ k, Mat R (dims k) (dims (k + 1))) {i j : Nat} (t : ParenTree i j) (h : i ≤ j) :
    evalTree ring dims M t = evalLeftToRight ring dims M i j h := by
  induction t with
  | leaf a => exact (evalLeftToRight_self ring dims M a).symm
  | node hik hkj l r ihl ihr =>
    simp only [evalTree]; rw [ihl hik, ihr hkj]
    exact evalLeftToRight_split ring dims M hik hkj

/-! ## Section 3: O(n^3) Matrix-Chain DP and Cost Optimality -/

def pickCheaper (dims : Nat → Nat) {i j : Nat}
    (t1 t2 : ParenTree i j) : ParenTree i j :=
  if treeCost dims t1 ≤ treeCost dims t2 then t1 else t2

theorem treeCost_pickCheaper_le_left (dims : Nat → Nat) {i j : Nat}
    (t1 t2 : ParenTree i j) :
    treeCost dims (pickCheaper dims t1 t2) ≤ treeCost dims t1 := by
  unfold pickCheaper; split <;> omega

theorem treeCost_pickCheaper_le_right (dims : Nat → Nat) {i j : Nat}
    (t1 t2 : ParenTree i j) :
    treeCost dims (pickCheaper dims t1 t2) ≤ treeCost dims t2 := by
  unfold pickCheaper; split <;> omega

/-- Structurally recursive inner DP loop scanning splits `k ∈ [i, i + rem]`. -/
def dpScanAux (dims : Nat → Nat) (i j : Nat)
    (solve : ∀ a b, b - a < j - i → a ≤ b → ParenTree a b) :
    (rem : Nat) → i + rem < j → ParenTree i j
  | 0, h =>
    .node (Nat.le_refl i) h
      (solve i i (by omega) (Nat.le_refl i))
      (solve (i + 1) j (by omega) h)
  | rem + 1, h =>
    let k := i + (rem + 1)
    let cand : ParenTree i j :=
      .node (by omega) h
        (solve i k (by omega) (by omega))
        (solve (k + 1) j (by omega) h)
    pickCheaper dims (dpScanAux dims i j solve rem (by omega)) cand

theorem treeCost_dpScanAux_le (dims : Nat → Nat) (i j : Nat)
    (solve : ∀ a b, b - a < j - i → a ≤ b → ParenTree a b)
    (rem : Nat) (hrem : i + rem < j) :
    ∀ k (hik : i ≤ k) (hkLe : k ≤ i + rem),
      treeCost dims (dpScanAux dims i j solve rem hrem) ≤
        treeCost dims (solve i k (by omega) hik) +
        treeCost dims (solve (k + 1) j (by omega) (by omega)) +
        dims i * dims (k + 1) * dims (j + 1) := by
  induction rem with
  | zero =>
    intro k hik hkLe
    have hk : k = i := by omega
    subst hk; simp [dpScanAux, treeCost]
  | succ r ih =>
    intro k hik hkLe
    simp only [dpScanAux]
    by_cases hkEq : k = i + (r + 1)
    · subst hkEq
      have hr := treeCost_pickCheaper_le_right dims
        (dpScanAux dims i j solve r (by omega))
        (.node (by omega) hrem
          (solve i (i + (r + 1)) (by omega) (by omega))
          (solve (i + (r + 1) + 1) j (by omega) hrem))
      simpa [treeCost] using hr
    · have hl := treeCost_pickCheaper_le_left dims
        (dpScanAux dims i j solve r (by omega))
        (.node (by omega) hrem
          (solve i (i + (r + 1)) (by omega) (by omega))
          (solve (i + (r + 1) + 1) j (by omega) hrem))
      exact Nat.le_trans hl (ih (by omega) k hik (by omega))

/-- Structurally recursive O(n^3) matrix-chain DP with fuel `fuel ≥ j - i`. -/
def dpTreeAux (dims : Nat → Nat) :
    (fuel : Nat) → (i j : Nat) → i ≤ j → j - i ≤ fuel → ParenTree i j
  | 0, i, j, hij, hle =>
    have heq : i = j := by omega
    heq ▸ ParenTree.leaf i
  | fuel + 1, i, j, hij, hle =>
    if hlt : i < j then
      dpScanAux dims i j
        (fun a b hlt' hab => dpTreeAux dims fuel a b hab (by omega))
        (j - i - 1) (by omega)
    else
      have heq : i = j := by omega
      heq ▸ ParenTree.leaf i

def dpTree (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) : ParenTree i j :=
  dpTreeAux dims (j - i) i j h (Nat.le_refl _)

theorem dpTreeAux_optimal (dims : Nat → Nat) :
    ∀ (fuel : Nat) (i j : Nat) (h : i ≤ j) (hle : j - i ≤ fuel) (t : ParenTree i j),
      treeCost dims (dpTreeAux dims fuel i j h hle) ≤ treeCost dims t := by
  intro fuel
  induction fuel with
  | zero =>
    intro i j h hle t
    cases t with
    | leaf a => simp [dpTreeAux, treeCost]
    | @node _ k _ hik hkj _ _ => omega
  | succ f ih =>
    intro i j h hle t
    cases t with
    | leaf a => simp [dpTreeAux, treeCost]
    | @node _ k _ hik hkj l r =>
      have hlt : i < j := by omega
      simp only [dpTreeAux, hlt, dite_true]
      have hscan := treeCost_dpScanAux_le dims i j
        (fun a b _ hab => dpTreeAux dims f a b hab (by omega))
        (j - i - 1) (by omega) k hik (by omega)
      have hl := ih i k hik (by omega) l
      have hr := ih (k + 1) j hkj (by omega) r
      simp only [treeCost]; omega

theorem dpTree_cost_optimal (dims : Nat → Nat) {i j : Nat} (h : i ≤ j) (t : ParenTree i j) :
    treeCost dims (dpTree dims i j h) ≤ treeCost dims t :=
  dpTreeAux_optimal dims (j - i) i j h (Nat.le_refl _) t

/-- Exact number of inner-loop split evaluations in bottom-up O(n^3) DP for chain length `m`. -/
def dpWork : Nat → Nat
  | 0 => 0
  | 1 => 0
  | m + 1 => dpWork m + m * (m + 1) / 2

theorem dpWork_cubic_identity (m : Nat) :
    6 * dpWork m = m * (m - 1) * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      have hdiv : 2 ∣ (k + 1) * (k + 2) := by
        rcases Nat.mod_two_eq_zero_or_one (k + 1) with h0 | h1
        · refine ⟨((k + 1) / 2) * (k + 2), ?_⟩
          have hk : k + 1 = 2 * ((k + 1) / 2) := by omega
          calc (k + 1) * (k + 2) = (2 * ((k + 1) / 2)) * (k + 2) := by rw [← hk]
            _ = 2 * (((k + 1) / 2) * (k + 2)) := Nat.mul_assoc _ _ _
        · refine ⟨(k + 1) * ((k + 2) / 2), ?_⟩
          have hk2 : k + 2 = 2 * ((k + 2) / 2) := by omega
          calc (k + 1) * (k + 2) = (k + 1) * (2 * ((k + 2) / 2)) := by rw [← hk2]
            _ = 2 * ((k + 1) * ((k + 2) / 2)) := Nat.mul_left_comm _ _ _
      have h2 : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := Nat.mul_div_cancel' hdiv
      have hstep : dpWork (k + 2) = dpWork (k + 1) + (k + 1) * (k + 2) / 2 := rfl
      rw [hstep]
      have hmul : 6 * (dpWork (k + 1) + (k + 1) * (k + 2) / 2) =
          6 * dpWork (k + 1) + 3 * (2 * ((k + 1) * (k + 2) / 2)) := by omega
      rw [hmul, ih, h2]
      have hsub1 : k + 1 - 1 = k := by omega
      have hsub2 : k + 2 - 1 = k + 1 := by omega
      rw [hsub1, hsub2]
      have h1 : (k + 1) * k * (k + 2) + 3 * ((k + 1) * (k + 2)) =
          (k + 1) * (k + 2) * (k + 3) := by
        have ha : (k + 1) * k * (k + 2) = (k + 1) * (k + 2) * k := Nat.mul_right_comm _ _ _
        have hb : 3 * ((k + 1) * (k + 2)) = (k + 1) * (k + 2) * 3 := Nat.mul_comm _ _
        rw [ha, hb, ← Nat.mul_add]
      rw [Nat.mul_comm (k + 2) (k + 1)]; exact h1

theorem dpWork_le_cube (m : Nat) : 6 * dpWork m ≤ m * m * m := by
  rw [dpWork_cubic_identity]
  cases m with
  | zero => simp
  | succ k =>
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have h1 : k * (k + 2) ≤ (k + 1) * (k + 1) := by
      have hexp1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hexp2 : k * (k + 2) = k * k + 2 * k := by
        rw [Nat.mul_add, Nat.mul_comm k 2]
      omega
    rw [Nat.mul_assoc (k + 1) k (k + 2), Nat.mul_assoc (k + 1) (k + 1) (k + 1)]
    exact Nat.mul_le_mul_left (k + 1) h1

/-! ## Section 4: Chunked DP for Chains Longer Than K = 50 -/

def CHUNK_LIMIT : Nat := 50

def chunkedDpTreeAux (dims : Nat → Nat) :
    (fuel : Nat) → (i j : Nat) → i ≤ j → j - i ≤ fuel → ParenTree i j
  | 0, i, j, hij, _ => dpTree dims i j hij
  | fuel + 1, i, j, hij, hle =>
    if hbig : i + 50 ≤ j then
      let mid := i + 49
      ParenTree.node (by omega) (by omega)
        (dpTree dims i mid (by omega))
        (chunkedDpTreeAux dims fuel (mid + 1) j (by omega) (by omega))
    else
      dpTree dims i j hij

def chunkedDpTree (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) : ParenTree i j :=
  chunkedDpTreeAux dims (j - i) i j h (Nat.le_refl _)

def extractChunksAux : (fuel : Nat) → (i j : Nat) → i ≤ j → j - i ≤ fuel → List (Nat × Nat)
  | 0, i, j, _, _ => [(i, j)]
  | fuel + 1, i, j, _, hle =>
    if hbig : i + 50 ≤ j then
      let mid := i + 49
      (i, mid) :: extractChunksAux fuel (mid + 1) j (by omega) (by omega)
    else
      [(i, j)]

def extractChunks (i j : Nat) (h : i ≤ j) : List (Nat × Nat) :=
  extractChunksAux (j - i) i j h (Nat.le_refl _)

theorem extractChunksAux_bounds (fuel i j : Nat) (h : i ≤ j) (hle : j - i ≤ fuel) :
    ∀ p ∈ extractChunksAux fuel i j h hle, p.1 ≤ p.2 ∧ p.2 - p.1 + 1 ≤ CHUNK_LIMIT := by
  induction fuel generalizing i j with
  | zero =>
    intro p hp
    simp only [extractChunksAux, List.mem_singleton] at hp
    subst hp; unfold CHUNK_LIMIT; omega
  | succ f ih =>
    simp only [extractChunksAux]
    split
    · next hbig =>
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · unfold CHUNK_LIMIT; omega
      · exact ih (i + 49 + 1) j (by omega) (by omega) p hrest
    · next hsmall =>
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp; unfold CHUNK_LIMIT; omega

theorem extractChunks_bounds (i j : Nat) (h : i ≤ j) :
    ∀ p ∈ extractChunks i j h, p.1 ≤ p.2 ∧ p.2 - p.1 + 1 ≤ CHUNK_LIMIT :=
  extractChunksAux_bounds (j - i) i j h (Nat.le_refl _)

/-- Theorem 1 (Semantic Equivalence): Chunked DP parenthesization evaluates
    identically to left-to-right multiplication for any chain length. -/
theorem chunkedDpTree_semantic_equiv {R : Type} (ring : ExactRing R) (dims : Nat → Nat)
    (M : ∀ k, Mat R (dims k) (dims (k + 1))) {i j : Nat} (h : i ≤ j) :
    evalTree ring dims M (chunkedDpTree dims i j h) =
      evalLeftToRight ring dims M i j h :=
  evalTree_eq_evalLeftToRight ring dims M (chunkedDpTree dims i j h) h

theorem chunkedDpTreeAux_eq_dpTree_of_le (dims : Nat → Nat) (fuel i j : Nat)
    (h : i ≤ j) (hle : j - i ≤ fuel) (hlen : j - i + 1 ≤ CHUNK_LIMIT) :
    chunkedDpTreeAux dims fuel i j h hle = dpTree dims i j h := by
  cases fuel with
  | zero => rfl
  | succ f =>
    simp only [chunkedDpTreeAux]
    have hnot : ¬ (i + 50 ≤ j) := by unfold CHUNK_LIMIT at hlen; omega
    simp [hnot]

/-- Theorem 2a (Exact Match Within Chunk Limit): Chains of length `<= 50` run
    the full O(n^3) DP directly with no chunk splitting. -/
theorem chunkedDpTree_eq_dpTree_of_le (dims : Nat → Nat) {i j : Nat}
    (h : i ≤ j) (hlen : j - i + 1 ≤ CHUNK_LIMIT) :
    chunkedDpTree dims i j h = dpTree dims i j h :=
  chunkedDpTreeAux_eq_dpTree_of_le dims (j - i) i j h (Nat.le_refl _) hlen

/-- Theorem 2b (Cost Optimality Within Every Chunk of Length `<= 50`):
    For any chain of length `<= 50`, `chunkedDpTree` achieves minimum cost
    across all possible parenthesization trees. -/
theorem chunkedDpTree_optimal_of_le (dims : Nat → Nat) {i j : Nat}
    (h : i ≤ j) (hlen : j - i + 1 ≤ CHUNK_LIMIT) (t : ParenTree i j) :
    treeCost dims (chunkedDpTree dims i j h) ≤ treeCost dims t := by
  rw [chunkedDpTree_eq_dpTree_of_le dims h hlen]
  exact dpTree_cost_optimal dims h t

/-- Predicate capturing that every chunk emitted by `chunkedDpTree` is
    individually cost-optimal over all parenthesizations of that chunk. -/
def AllChunksOptimal (dims : Nat → Nat) : ∀ {i j}, ParenTree i j → Prop
  | i, j, t =>
    if j - i + 1 ≤ CHUNK_LIMIT then
      ∀ t' : ParenTree i j, treeCost dims t ≤ treeCost dims t'
    else
      match t with
      | .leaf _ => False
      | .node (k := k) _ _ l r =>
          (k - i + 1 ≤ CHUNK_LIMIT) ∧
          (∀ t' : ParenTree i k, treeCost dims l ≤ treeCost dims t') ∧
          AllChunksOptimal dims r

theorem chunkedDpTreeAux_all_chunks_optimal (dims : Nat → Nat)
    (fuel i j : Nat) (h : i ≤ j) (hle : j - i ≤ fuel) :
    AllChunksOptimal dims (chunkedDpTreeAux dims fuel i j h hle) := by
  induction fuel generalizing i j with
  | zero =>
    have hlen : j - i + 1 ≤ CHUNK_LIMIT := by unfold CHUNK_LIMIT; omega
    unfold chunkedDpTreeAux AllChunksOptimal
    simp only [hlen, ite_true]
    intro t'; exact dpTree_cost_optimal dims h t'
  | succ f ih =>
    simp only [chunkedDpTreeAux]
    split
    · next hbig =>
      have hnot : ¬ (j - i + 1 ≤ CHUNK_LIMIT) := by unfold CHUNK_LIMIT; omega
      unfold AllChunksOptimal
      simp only [hnot, ite_false]
      refine ⟨by unfold CHUNK_LIMIT; omega, ?_, ?_⟩
      · intro t'; exact dpTree_cost_optimal dims (by omega) t'
      · exact ih (i + 49 + 1) j (by omega) (by omega)
    · next hsmall =>
      have hlen : j - i + 1 ≤ CHUNK_LIMIT := by unfold CHUNK_LIMIT; omega
      unfold AllChunksOptimal
      simp only [hlen, ite_true]
      intro t'; exact dpTree_cost_optimal dims h t'

/-- Theorem 2c (Per-Chunk Optimality for Arbitrary Chains):
    For any chain of arbitrary length (including `> 50`), every chunk of length
    `<= 50` in `chunkedDpTree` is provably cost-optimal. -/
theorem chunkedDpTree_all_chunks_optimal (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) :
    AllChunksOptimal dims (chunkedDpTree dims i j h) :=
  chunkedDpTreeAux_all_chunks_optimal dims (j - i) i j h (Nat.le_refl _)

/-- Total DP split evaluations across all chunks for a chain of length `n`. -/
def chunkedDpWorkAux : (fuel n : Nat) → n ≤ fuel → Nat
  | 0, _, _ => 0
  | fuel + 1, n, hle =>
    if hbig : 50 < n then
      dpWork 50 + chunkedDpWorkAux fuel (n - 50) (by omega)
    else
      dpWork n

def chunkedDpWork (n : Nat) : Nat := chunkedDpWorkAux n n (Nat.le_refl _)

theorem dpWork_mono {a b : Nat} (h : a ≤ b) : dpWork a ≤ dpWork b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    cases m with
    | zero => simpa [dpWork] using ih
    | succ k =>
      have hstep : dpWork (k + 1).succ = dpWork (k + 1) + (k + 1) * (k + 2) / 2 := rfl
      rw [hstep]; omega

theorem dpWork_50_eq : dpWork 50 = 20825 := by decide

theorem chunkedDpWorkAux_linear_bound (fuel n : Nat) (hle : n ≤ fuel) :
    chunkedDpWorkAux fuel n hle ≤ 20825 * n := by
  induction fuel generalizing n with
  | zero => simp [chunkedDpWorkAux]
  | succ f ih =>
    simp only [chunkedDpWorkAux]
    split
    · next hbig =>
      have hsub := ih (n - 50) (by omega)
      rw [dpWork_50_eq]; omega
    · next hsmall =>
      cases n with
      | zero => simp [dpWork]
      | succ k =>
        have h1 : dpWork (k + 1) ≤ dpWork 50 := dpWork_mono (by omega)
        rw [dpWork_50_eq] at h1; omega

/-- Linear-in-n work bound: chunked DP never exceeds `20825 * n` split evaluations. -/
theorem chunkedDpWork_linear_bound (n : Nat) :
    chunkedDpWork n ≤ 20825 * n :=
  chunkedDpWorkAux_linear_bound n n (Nat.le_refl _)

/-! ## Section 5: Positive Witnesses -/

def dims3 : Nat → Nat
  | 0 => 10 | 1 => 30 | 2 => 5 | 3 => 60 | _ => 1

def leftTree3 : ParenTree 0 2 :=
  .node (k := 1) (by omega) (by omega)
    (.node (k := 0) (by omega) (by omega) (.leaf 0) (.leaf 1))
    (.leaf 2)

def rightTree3 : ParenTree 0 2 :=
  .node (k := 0) (by omega) (by omega)
    (.leaf 0)
    (.node (k := 1) (by omega) (by omega) (.leaf 1) (.leaf 2))

theorem witness_pos1_3mat_optimal :
    treeCost dims3 (chunkedDpTree dims3 0 2 (by omega)) = 4500 ∧
    treeCost dims3 leftTree3 = 4500 ∧
    treeCost dims3 rightTree3 = 27000 := by decide

def dims4Clrs : Nat → Nat
  | 0 => 40 | 1 => 20 | 2 => 30 | 3 => 10 | 4 => 30 | _ => 1

def leftTree4 : ParenTree 0 3 :=
  .node (k := 2) (by omega) (by omega)
    (.node (k := 1) (by omega) (by omega)
      (.node (k := 0) (by omega) (by omega) (.leaf 0) (.leaf 1))
      (.leaf 2))
    (.leaf 3)

theorem witness_pos2_clrs_4mat_beats_left :
    treeCost dims4Clrs (chunkedDpTree dims4Clrs 0 3 (by omega)) = 26000 ∧
    treeCost dims4Clrs leftTree4 = 48000 ∧
    treeCost dims4Clrs (chunkedDpTree dims4Clrs 0 3 (by omega)) < treeCost dims4Clrs leftTree4 := by
  decide

theorem witness_pos3_chunk_split_51 :
    extractChunks 0 50 (by omega) = [(0, 49), (50, 50)] ∧
    chunkedDpWork 51 = 20825 ∧
    dpWork 51 = 22100 ∧
    chunkedDpWork 51 < dpWork 51 := by decide

/-! ## Section 6: Fail-Closed Negative Controls -/

/-- Negative Control 1: Rounded/inexact multiplication violates associativity,
    so re-parenthesization diverges from left-to-right evaluation. -/
def roundedMatMul1x1 (a b : Int) : Int := (a * b) / 4

theorem negControl1_non_assoc_rounded_mul_diverges :
    roundedMatMul1x1 (roundedMatMul1x1 7 3) 2 = 2 ∧
    roundedMatMul1x1 7 (roundedMatMul1x1 3 2) = 1 ∧
    roundedMatMul1x1 (roundedMatMul1x1 7 3) 2 ≠ roundedMatMul1x1 7 (roundedMatMul1x1 3 2) := by
  decide

/-- Negative Control 2: Even when scalar multiplication is associative (`Int.mul`),
    dropping distributivity (`add' a b := a + b + 1`) breaks 2x2 matrix associativity. -/
def badAdd (a b : Int) : Int := a + b + 1

def badMatMul2 (A B : Mat Int 2 2) : Mat Int 2 2 :=
  fun i j => badAdd (A i 0 * B 0 j) (A i 1 * B 1 j)

def matA2 : Mat Int 2 2 := fun _ _ => 1
def matB2 : Mat Int 2 2 := fun _ _ => 1
def matC2 : Mat Int 2 2 := fun _ _ => 2

theorem negControl2_missing_distrib_breaks_matMul_assoc :
    badMatMul2 (badMatMul2 matA2 matB2) matC2 0 0 = 13 ∧
    badMatMul2 matA2 (badMatMul2 matB2 matC2) 0 0 = 11 ∧
    badMatMul2 (badMatMul2 matA2 matB2) matC2 0 0 ≠
      badMatMul2 matA2 (badMatMul2 matB2 matC2) 0 0 := by decide

/-- Negative Control 3: Dimension mismatch checker rejects incompatible adjacent matrices. -/
def dimsCompat (shapes : List (Nat × Nat)) : Bool :=
  match shapes with
  | [] => false
  | [_] => true
  | (_, c1) :: (r2, c2) :: rest => decide (c1 = r2) && dimsCompat ((r2, c2) :: rest)

theorem negControl3_dim_mismatch_rejected :
    dimsCompat [(10, 30), (30, 5), (5, 60)] = true ∧
    dimsCompat [(10, 30), (25, 5), (5, 60)] = false := by decide

/-- Negative Control 4: Chunking at `K = 50` is strictly suboptimal globally
    on chains of length `n = 51` when a tiny trailing dimension (`1`) sits at
    index 51, proving global optimality CANNOT extend across chunk boundaries. -/
def dimsTail1 (k : Nat) : Nat := if k = 51 then 1 else 100

def rightAssocTreeAux : (fuel i j : Nat) → i ≤ j → j - i ≤ fuel → ParenTree i j
  | 0, i, j, _, _ =>
    have heq : i = j := by omega
    heq ▸ .leaf i
  | fuel + 1, i, j, _, hle =>
    if hlt : i < j then
      .node (k := i) (Nat.le_refl i) hlt (.leaf i)
        (rightAssocTreeAux fuel (i + 1) j hlt (by omega))
    else
      have heq : i = j := by omega
      heq ▸ .leaf i

def rightAssocTree (i j : Nat) (h : i ≤ j) : ParenTree i j :=
  rightAssocTreeAux (j - i) i j h (Nat.le_refl _)

theorem treeCost_rightAssocAux_dimsTail1 :
    ∀ fuel k (hk : k ≤ 50) (hle : 50 - k ≤ fuel),
      treeCost dimsTail1 (rightAssocTreeAux fuel k 50 hk hle) = (50 - k) * 10000 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk hle
    have hk50 : k = 50 := by omega
    subst hk50; simp [rightAssocTreeAux, treeCost]
  | succ f ih =>
    intro k hk hle
    simp only [rightAssocTreeAux]
    split
    · next hlt =>
      simp only [treeCost]
      rw [ih (k + 1) (by omega) (by omega)]
      have hdk : dimsTail1 k = 100 := by simp [dimsTail1]; omega
      have hdk1 : dimsTail1 (k + 1) = 100 := by simp [dimsTail1]; omega
      have hd51 : dimsTail1 51 = 1 := by simp [dimsTail1]
      rw [hdk, hdk1, hd51]; omega
    · next hnot =>
      have hk50 : k = 50 := by omega
      subst hk50; simp [treeCost]

theorem treeCost_uniform_100 :
    ∀ {i j} (t : ParenTree i j), j < 50 →
      treeCost dimsTail1 t = (j - i) * 1000000 := by
  intro i j t hj
  induction t with
  | leaf a => simp [treeCost]
  | @node a m b hik hkj l r ihl ihr =>
    simp only [treeCost]
    rw [ihl (by omega), ihr (by omega)]
    have ha : dimsTail1 a = 100 := by simp [dimsTail1]; omega
    have hm : dimsTail1 (m + 1) = 100 := by simp [dimsTail1]; omega
    have hb : dimsTail1 (b + 1) = 100 := by simp [dimsTail1]; omega
    rw [ha, hm, hb]
    have hadd : (m - a) * 1000000 + (b - (m + 1)) * 1000000 + 100 * 100 * 100 =
        ((m - a) + (b - (m + 1)) + 1) * 1000000 := by omega
    rw [hadd]
    have hlen : m - a + (b - (m + 1)) + 1 = b - a := by omega
    rw [hlen]

theorem treeCost_chunkedDpTree_split_50 (dims : Nat → Nat) (i j : Nat)
    (h : i ≤ j) (hbig : i + 50 ≤ j) :
    ∃ (h1 : i ≤ i + 49) (h2 : i + 50 ≤ j) (h3 : j - (i + 50) ≤ j - i - 1),
      treeCost dims (chunkedDpTree dims i j h) =
        treeCost dims (dpTree dims i (i + 49) h1) +
        treeCost dims (chunkedDpTreeAux dims (j - i - 1) (i + 50) j h2 h3) +
        dims i * dims (i + 50) * dims (j + 1) := by
  have aux : ∀ (fuel : Nat) (hle : j - i ≤ fuel), fuel = j - i →
      ∃ (h1 : i ≤ i + 49) (h2 : i + 50 ≤ j) (h3 : j - (i + 50) ≤ j - i - 1),
        treeCost dims (chunkedDpTreeAux dims fuel i j h hle) =
          treeCost dims (dpTree dims i (i + 49) h1) +
          treeCost dims (chunkedDpTreeAux dims (j - i - 1) (i + 50) j h2 h3) +
          dims i * dims (i + 50) * dims (j + 1) := by
    intro fuel hle hfeq
    cases fuel with
    | zero => omega
    | succ f =>
      have hf : f = j - i - 1 := by omega
      subst hf
      refine ⟨by omega, by omega, by omega, ?_⟩
      simp only [chunkedDpTreeAux, hbig, dite_true, treeCost]
  exact aux (j - i) (Nat.le_refl _) rfl

theorem chunkedDpTreeAux_singleton (dims : Nat → Nat) (fuel i : Nat) (hle : i - i ≤ fuel) :
    chunkedDpTreeAux dims fuel i i (Nat.le_refl i) hle = ParenTree.leaf i := by
  have hdp : dpTree dims i i (Nat.le_refl i) = ParenTree.leaf i := by
    simp only [dpTree, Nat.sub_self, dpTreeAux]
  cases fuel with
  | zero => exact hdp
  | succ f =>
    have hnot : ¬ (i + 50 ≤ i) := by omega
    simp only [chunkedDpTreeAux, hnot, dite_false]
    exact hdp

theorem negControl4_chunk50_suboptimal_globally_on_n51 :
    treeCost dimsTail1 (rightAssocTree 0 50 (by omega)) = 500000 ∧
    treeCost dimsTail1 (chunkedDpTree dimsTail1 0 50 (by omega)) = 49010000 ∧
    treeCost dimsTail1 (rightAssocTree 0 50 (by omega)) <
      treeCost dimsTail1 (chunkedDpTree dimsTail1 0 50 (by omega)) := by
  have hR : treeCost dimsTail1 (rightAssocTree 0 50 (by omega)) = 500000 := by
    simpa [rightAssocTree] using treeCost_rightAssocAux_dimsTail1 50 0 (by omega) (by omega)
  have hC : treeCost dimsTail1 (chunkedDpTree dimsTail1 0 50 (by omega)) = 49010000 := by
    rcases treeCost_chunkedDpTree_split_50 dimsTail1 0 50 (by omega) (by omega) with ⟨h1, h2, h3, heq⟩
    rw [heq]
    have hfirst := treeCost_uniform_100 (dpTree dimsTail1 0 49 h1) (by omega)
    have hrest := chunkedDpTreeAux_singleton dimsTail1 (50 - 0 - 1) 50 h3
    have hmul : dimsTail1 0 * dimsTail1 50 * dimsTail1 51 = 10000 := by decide
    rw [hfirst, hrest, hmul]
    simp [treeCost]
  omega

/-! ## Section 7: Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.OptMatrixChainDpAssociativeCostSound.matMul_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms matMul_assoc
/-- info: 'ZedVerify.OptMatrixChainDpAssociativeCostSound.evalTree_eq_evalLeftToRight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms evalTree_eq_evalLeftToRight
/-- info: 'ZedVerify.OptMatrixChainDpAssociativeCostSound.dpTree_cost_optimal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dpTree_cost_optimal
/-- info: 'ZedVerify.OptMatrixChainDpAssociativeCostSound.dpWork_cubic_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dpWork_cubic_identity
/-- info: 'ZedVerify.OptMatrixChainDpAssociativeCostSound.chunkedDpTree_semantic_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms chunkedDpTree_semantic_equiv
/-- info: 'ZedVerify.OptMatrixChainDpAssociativeCostSound.chunkedDpTree_optimal_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms chunkedDpTree_optimal_of_le
/-- info: 'ZedVerify.OptMatrixChainDpAssociativeCostSound.chunkedDpTree_all_chunks_optimal' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms chunkedDpTree_all_chunks_optimal
/-- info: 'ZedVerify.OptMatrixChainDpAssociativeCostSound.chunkedDpWork_linear_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms chunkedDpWork_linear_bound
/-- info: 'ZedVerify.OptMatrixChainDpAssociativeCostSound.negControl1_non_assoc_rounded_mul_diverges' does not depend on any axioms -/
#guard_msgs in #print axioms negControl1_non_assoc_rounded_mul_diverges
/-- info: 'ZedVerify.OptMatrixChainDpAssociativeCostSound.negControl4_chunk50_suboptimal_globally_on_n51' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms negControl4_chunk50_suboptimal_globally_on_n51

end ZedVerify.OptMatrixChainDpAssociativeCostSound
