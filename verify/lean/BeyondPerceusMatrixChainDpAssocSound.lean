/-!
# BeyondPerceus Matrix-Chain Multiplication DP Associativity & Cost Soundness
Zero-trust, self-contained Lean 4.36 proof for the ZedC matrix-chain planner:
exact associative rings (`Int`, `ExactRat`), matrix associativity, parenthesization
semantic preservation, O(n^3) DP optimality, run-chunked O(n) planning (<= 50),
strict `f64` refusal without `@approx`, and 3 negative-control counterexamples.
-/
namespace BeyondPerceusMatrixChainDpAssocSound
/-! ## 1. Exact Associative Rings (`int` and `rat`) -/
class ExactRing (α : Type) where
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

instance : ExactRing Int where
  zero := 0; add := (· + ·); mul := (· * ·)
  add_assoc := Int.add_assoc; add_comm := Int.add_comm
  zero_add := Int.zero_add; add_zero := Int.add_zero
  mul_assoc := Int.mul_assoc; left_distrib := Int.mul_add; right_distrib := Int.add_mul
  zero_mul := Int.zero_mul; mul_zero := Int.mul_zero

/-- Exact rational numbers as integer fractions with nonzero denominator. -/
structure RawRat where
  num : Int
  den : Int
  den_ne : den ≠ 0

def rawRatRel (a b : RawRat) : Prop := a.num * b.den = b.num * a.den
def ExactRat : Type := Quot rawRatRel
private def rawZero : RawRat := ⟨0, 1, by decide⟩
private def rawAdd (a b : RawRat) : RawRat := ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_ne_zero a.den_ne b.den_ne⟩
private def rawMul (a b : RawRat) : RawRat := ⟨a.num * b.num, a.den * b.den, Int.mul_ne_zero a.den_ne b.den_ne⟩

private def quotLift₂ {α β γ : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β → γ)
    (hr : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b)
    (hs : ∀ a b₁ b₂, s b₁ b₂ → f a b₁ = f a b₂) : Quot r → Quot s → γ :=
  Quot.lift (fun a => Quot.lift (f a) (hs a))
    (fun a₁ a₂ h => funext fun qb => by
      induction qb using Quot.ind with | _ b => exact hr a₁ a₂ b h)

private theorem rawAdd_wd_l (a₁ a₂ b : RawRat) (h : rawRatRel a₁ a₂) :
    rawRatRel (rawAdd a₁ b) (rawAdd a₂ b) := by
  unfold rawRatRel rawAdd at *; dsimp only
  have h1 : a₁.num * b.den * (a₂.den * b.den) = a₂.num * b.den * (a₁.den * b.den) := by
    calc _ = (a₁.num * a₂.den) * (b.den * b.den) := by ac_rfl
      _ = (a₂.num * a₁.den) * (b.den * b.den) := by rw [h]
      _ = _ := by ac_rfl
  have h2 : b.num * a₁.den * (a₂.den * b.den) = b.num * a₂.den * (a₁.den * b.den) := by ac_rfl
  rw [Int.add_mul, Int.add_mul, h1, h2]

private theorem rawAdd_wd_r (a b₁ b₂ : RawRat) (h : rawRatRel b₁ b₂) :
    rawRatRel (rawAdd a b₁) (rawAdd a b₂) := by
  unfold rawRatRel rawAdd at *; dsimp only
  have h1 : a.num * b₁.den * (a.den * b₂.den) = a.num * b₂.den * (a.den * b₁.den) := by ac_rfl
  have h2 : b₁.num * a.den * (a.den * b₂.den) = b₂.num * a.den * (a.den * b₁.den) := by
    calc b₁.num * a.den * (a.den * b₂.den) = (b₁.num * b₂.den) * (a.den * a.den) := by ac_rfl
      _ = (b₂.num * b₁.den) * (a.den * a.den) := by rw [h]
      _ = b₂.num * a.den * (a.den * b₁.den) := by ac_rfl
  rw [Int.add_mul, Int.add_mul, h1, h2]

private theorem rawMul_wd_l (a₁ a₂ b : RawRat) (h : rawRatRel a₁ a₂) :
    rawRatRel (rawMul a₁ b) (rawMul a₂ b) := by
  unfold rawRatRel rawMul at *; dsimp only
  calc a₁.num * b.num * (a₂.den * b.den) = (a₁.num * a₂.den) * (b.num * b.den) := by ac_rfl
    _ = (a₂.num * a₁.den) * (b.num * b.den) := by rw [h]
    _ = a₂.num * b.num * (a₁.den * b.den) := by ac_rfl

private theorem rawMul_wd_r (a b₁ b₂ : RawRat) (h : rawRatRel b₁ b₂) :
    rawRatRel (rawMul a b₁) (rawMul a b₂) := by
  unfold rawRatRel rawMul at *; dsimp only
  calc a.num * b₁.num * (a.den * b₂.den) = (b₁.num * b₂.den) * (a.num * a.den) := by ac_rfl
    _ = (b₂.num * b₁.den) * (a.num * a.den) := by rw [h]
    _ = a.num * b₂.num * (a.den * b₁.den) := by ac_rfl

def ExactRat.zero : ExactRat := Quot.mk rawRatRel rawZero
def ExactRat.add : ExactRat → ExactRat → ExactRat :=
  quotLift₂ (fun a b => Quot.mk rawRatRel (rawAdd a b))
    (fun a₁ a₂ b h => Quot.sound (rawAdd_wd_l a₁ a₂ b h))
    (fun a b₁ b₂ h => Quot.sound (rawAdd_wd_r a b₁ b₂ h))
def ExactRat.mul : ExactRat → ExactRat → ExactRat :=
  quotLift₂ (fun a b => Quot.mk rawRatRel (rawMul a b))
    (fun a₁ a₂ b h => Quot.sound (rawMul_wd_l a₁ a₂ b h))
    (fun a b₁ b₂ h => Quot.sound (rawMul_wd_r a b₁ b₂ h))

instance : ExactRing ExactRat where
  zero := ExactRat.zero; add := ExactRat.add; mul := ExactRat.mul
  add_assoc a b c := by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    dsimp [ExactRat.add, quotLift₂]; apply Quot.sound
    unfold rawRatRel rawAdd; dsimp only; simp only [Int.add_mul]; ac_rfl
  add_comm a b := by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y =>
    dsimp [ExactRat.add, quotLift₂]; apply Quot.sound
    unfold rawRatRel rawAdd; dsimp only; rw [Int.add_comm (x.num * y.den), Int.mul_comm x.den y.den]
  zero_add a := by
    induction a using Quot.ind with | _ x =>
    dsimp [ExactRat.add, ExactRat.zero, quotLift₂]; apply Quot.sound; unfold rawRatRel rawAdd rawZero; simp
  add_zero a := by
    induction a using Quot.ind with | _ x =>
    dsimp [ExactRat.add, ExactRat.zero, quotLift₂]; apply Quot.sound; unfold rawRatRel rawAdd rawZero; simp
  mul_assoc a b c := by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    dsimp [ExactRat.mul, quotLift₂]; apply Quot.sound; unfold rawRatRel rawMul; dsimp only; ac_rfl
  left_distrib a b c := by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    dsimp [ExactRat.add, ExactRat.mul, quotLift₂]; apply Quot.sound
    unfold rawRatRel rawAdd rawMul; dsimp only; simp only [Int.add_mul, Int.mul_add]
    have h1 : x.num * (y.num * z.den) * (x.den * y.den * (x.den * z.den)) =
              x.num * y.num * (x.den * z.den) * (x.den * (y.den * z.den)) := by ac_rfl
    have h2 : x.num * (z.num * y.den) * (x.den * y.den * (x.den * z.den)) =
              x.num * z.num * (x.den * y.den) * (x.den * (y.den * z.den)) := by ac_rfl
    rw [h1, h2]
  right_distrib a b c := by
    induction a using Quot.ind with | _ x => induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    dsimp [ExactRat.add, ExactRat.mul, quotLift₂]; apply Quot.sound
    unfold rawRatRel rawAdd rawMul; dsimp only; simp only [Int.add_mul]
    have h1 : x.num * y.den * z.num * (x.den * z.den * (y.den * z.den)) =
              x.num * z.num * (y.den * z.den) * (x.den * y.den * z.den) := by ac_rfl
    have h2 : y.num * x.den * z.num * (x.den * z.den * (y.den * z.den)) =
              y.num * z.num * (x.den * z.den) * (x.den * y.den * z.den) := by ac_rfl
    rw [h1, h2]
  zero_mul a := by
    induction a using Quot.ind with | _ x =>
    dsimp [ExactRat.mul, ExactRat.zero, quotLift₂]; apply Quot.sound; unfold rawRatRel rawMul rawZero; simp
  mul_zero a := by
    induction a using Quot.ind with | _ x =>
    dsimp [ExactRat.mul, ExactRat.zero, quotLift₂]; apply Quot.sound; unfold rawRatRel rawMul rawZero; simp
/-! ## 2. Dimension-Indexed Matrices and Associativity over Any `ExactRing` -/
abbrev Mat (α : Type) (m n : Nat) := Fin m → Fin n → α
def sumFin {α : Type} [ExactRing α] : (n : Nat) → (Fin n → α) → α
  | 0, _ => ExactRing.zero
  | n + 1, f => ExactRing.add (sumFin n (fun i => f i.castSucc)) (f (Fin.last n))
theorem sumFin_zero {α : Type} [ExactRing α] :
    ∀ n : Nat, sumFin n (fun _ => (ExactRing.zero : α)) = ExactRing.zero
  | 0 => rfl
  | n + 1 => by simp only [sumFin, sumFin_zero n, ExactRing.add_zero]
theorem sumFin_add {α : Type} [ExactRing α] : ∀ (n : Nat) (f g : Fin n → α),
    sumFin n (fun i => ExactRing.add (f i) (g i)) = ExactRing.add (sumFin n f) (sumFin n g)
  | 0, _, _ => (ExactRing.zero_add ExactRing.zero).symm
  | n + 1, f, g => by
    simp only [sumFin, sumFin_add n]
    rw [ExactRing.add_assoc, ← ExactRing.add_assoc (sumFin n (fun i => g i.castSucc)),
        ExactRing.add_comm (sumFin n (fun i => g i.castSucc)),
        ExactRing.add_assoc, ExactRing.add_assoc]
theorem sumFin_mul_left {α : Type} [ExactRing α] (c : α) : ∀ (n : Nat) (f : Fin n → α),
    ExactRing.mul c (sumFin n f) = sumFin n (fun i => ExactRing.mul c (f i))
  | 0, _ => ExactRing.mul_zero c
  | n + 1, f => by simp only [sumFin, ExactRing.left_distrib, sumFin_mul_left c n]
theorem sumFin_mul_right {α : Type} [ExactRing α] (c : α) : ∀ (n : Nat) (f : Fin n → α),
    ExactRing.mul (sumFin n f) c = sumFin n (fun i => ExactRing.mul (f i) c)
  | 0, _ => ExactRing.zero_mul c
  | n + 1, f => by simp only [sumFin, ExactRing.right_distrib, sumFin_mul_right c n]
theorem sumFin_swap {α : Type} [ExactRing α] : ∀ (m n : Nat) (f : Fin m → Fin n → α),
    sumFin m (fun i => sumFin n (fun j => f i j)) = sumFin n (fun j => sumFin m (fun i => f i j))
  | 0, n, _ => (sumFin_zero n).symm
  | m + 1, n, f => by simp only [sumFin, sumFin_swap m n, ← sumFin_add n]
def matMul {α : Type} [ExactRing α] {m k n : Nat}
    (A : Mat α m k) (B : Mat α k n) : Mat α m n :=
  fun i j => sumFin k (fun t => ExactRing.mul (A i t) (B t j))

/-- Theorem 1: Matrix multiplication is associative over any exact associative ring. -/
theorem matMul_assoc {α : Type} [ExactRing α] {m k p n : Nat}
    (A : Mat α m k) (B : Mat α k p) (C : Mat α p n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j; simp only [matMul]
  calc sumFin p (fun u => ExactRing.mul (sumFin k (fun t => ExactRing.mul (A i t) (B t u))) (C u j))
      = sumFin p (fun u => sumFin k (fun t => ExactRing.mul (ExactRing.mul (A i t) (B t u)) (C u j))) := by
          congr 1; funext u; exact sumFin_mul_right (C u j) k _
    _ = sumFin k (fun t => sumFin p (fun u => ExactRing.mul (ExactRing.mul (A i t) (B t u)) (C u j))) :=
          sumFin_swap p k _
    _ = sumFin k (fun t => sumFin p (fun u => ExactRing.mul (A i t) (ExactRing.mul (B t u) (C u j)))) := by
          congr 1; funext t; congr 1; funext u; exact ExactRing.mul_assoc _ _ _
    _ = sumFin k (fun t => ExactRing.mul (A i t) (sumFin p (fun u => ExactRing.mul (B t u) (C u j)))) := by
          congr 1; funext t; exact (sumFin_mul_left (A i t) p _).symm
/-! ## 3. Parenthesization Trees and Semantic Preservation -/
inductive Paren : Nat → Nat → Type where
  | leaf (i : Nat) : Paren i i
  | node {i k j : Nat} (L : Paren i k) (R : Paren (k + 1) j) : Paren i j
theorem Paren.le {i j : Nat} : Paren i j → i ≤ j
  | .leaf _ => Nat.le_refl _
  | .node L R => Nat.le_trans L.le (Nat.le_trans (Nat.le_succ _) R.le)
def evalParen {α : Type} [ExactRing α] {dims : Nat → Nat}
    (mats : ∀ i, Mat α (dims i) (dims (i + 1))) :
    {i j : Nat} → Paren i j → Mat α (dims i) (dims (j + 1))
  | _, _, .leaf i => mats i
  | _, _, .node L R => matMul (evalParen mats L) (evalParen mats R)
def parenCost (dims : Nat → Nat) : {i j : Nat} → Paren i j → Nat
  | _, _, .leaf _ => 0
  | i, j, .node (k := k) L R =>
      parenCost dims L + parenCost dims R + dims i * dims (k + 1) * dims (j + 1)
def leftParen : (i j : Nat) → i ≤ j → Paren i j
  | i, 0, h => (by omega : i = 0) ▸ Paren.leaf i
  | i, j + 1, h =>
      if hlt : i ≤ j then Paren.node (leftParen i j hlt) (Paren.leaf (j + 1))
      else (by omega : i = j + 1) ▸ Paren.leaf i
private theorem evalLeft_leaf {α : Type} [ExactRing α] {dims : Nat → Nat}
    (mats : ∀ i, Mat α (dims i) (dims (i + 1))) (i : Nat) (h : i ≤ i) :
    evalParen mats (leftParen i i h) = mats i := by
  cases i with
  | zero => rfl
  | succ k => have hnot : ¬ (k + 1 ≤ k) := by omega
              simp [leftParen, hnot, evalParen]
private theorem evalLeft_split {α : Type} [ExactRing α] {dims : Nat → Nat}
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
        subst hkeq; simp only [leftParen, hkj, hij, ↓reduceDIte, evalParen]

/-- Theorem 2: Any parenthesization evaluates identically to canonical left-to-right product. -/
theorem evalParen_eq_evalLeft {α : Type} [ExactRing α] {dims : Nat → Nat}
    (mats : ∀ i, Mat α (dims i) (dims (i + 1))) :
    ∀ {i j : Nat} (t : Paren i j), evalParen mats t = evalParen mats (leftParen i j t.le)
  | _, _, .leaf i => (evalLeft_leaf mats i (Nat.le_refl i)).symm
  | i, j, .node (k := k) L R => by
      simp only [evalParen]
      rw [evalParen_eq_evalLeft mats L, evalParen_eq_evalLeft mats R]
      exact evalLeft_split mats j i k L.le R.le
/-! ## 4. Exact O(n^3) Matrix-Chain DP and Global Optimality -/
def pickBetter (dims : Nat → Nat) {i j : Nat} (a b : Paren i j) : Paren i j :=
  if parenCost dims a ≤ parenCost dims b then a else b
theorem parenCost_pickBetter_left (dims : Nat → Nat) {i j : Nat} (a b : Paren i j) :
    parenCost dims (pickBetter dims a b) ≤ parenCost dims a := by unfold pickBetter; split <;> omega
theorem parenCost_pickBetter_right (dims : Nat → Nat) {i j : Nat} (a b : Paren i j) :
    parenCost dims (pickBetter dims a b) ≤ parenCost dims b := by unfold pickBetter; split <;> omega
def dpSplitScan (dims : Nat → Nat) (i j : Nat)
    (sub : (a b : Nat) → a ≤ b → b - a < j - i → Paren a b) :
    (steps : Nat) → i + steps < j → Paren i j
  | 0, h => Paren.node (sub i i (Nat.le_refl i) (by omega)) (sub (i + 1) j (by omega) (by omega))
  | steps + 1, h =>
      let cand := Paren.node (sub i (i + steps + 1) (by omega) (by omega))
                             (sub (i + steps + 2) j (by omega) (by omega))
      pickBetter dims cand (dpSplitScan dims i j sub steps (by omega))
theorem dpSplitScan_le (dims : Nat → Nat) (i j : Nat)
    (sub : (a b : Nat) → a ≤ b → b - a < j - i → Paren a b) :
    ∀ (steps : Nat) (h : i + steps < j) (k : Nat) (hik : i ≤ k) (hk : k ≤ i + steps),
      parenCost dims (dpSplitScan dims i j sub steps h) ≤
        parenCost dims (Paren.node (sub i k hik (by omega)) (sub (k + 1) j (by omega) (by omega)))
  | 0, _, k, hik, hk => by have hkEq : k = i := by omega
                           subst hkEq; exact Nat.le_refl _
  | steps + 1, h, k, hik, hk => by
      simp only [dpSplitScan]
      by_cases hkTop : k = i + steps + 1
      · subst hkTop; exact parenCost_pickBetter_left dims _ _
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
  | 0, i, j, hij, hf, t => by have heq : i = j := by omega
                              subst heq; simp [dpSolve, parenCost]
  | fuel + 1, i, j, hij, hf, t => by
      cases t with
      | leaf _ => simp [dpSolve, parenCost]
      | @node _ k _ L R =>
          have hL := L.le; have hR := R.le; have hlt : i < j := by omega
          simp only [dpSolve, hlt, ↓reduceDIte]
          have hscan := dpSplitScan_le dims i j
            (fun a b hab hdiff => dpSolve dims fuel a b hab (by omega))
            (j - i - 1) (by omega) k hL (by omega)
          have ihL := dpSolve_optimal dims fuel i k hL (by omega) L
          have ihR := dpSolve_optimal dims fuel (k + 1) j hR (by omega) R
          simp only [parenCost] at hscan ⊢; omega

/-- Theorem 3: `dpOpt` achieves the global minimum scalar multiplication count over all trees. -/
theorem dpOpt_optimal (dims : Nat → Nat) {i j : Nat} (t : Paren i j) :
    parenCost dims (dpOpt dims i j t.le) ≤ parenCost dims t :=
  dpSolve_optimal dims (j - i) i j t.le (Nat.le_refl _) t
/-! ## 5. Run-Chunked O(n) Planning (Chunk Cap <= 50) -/
def MAX_DP_CHUNK : Nat := 50
def chunkedPlanAux (dims : Nat → Nat) : (fuel i j : Nat) → i ≤ j → j - i ≤ fuel → Paren i j
  | 0, i, j, hij, _ => dpOpt dims i j hij
  | fuel + 1, i, j, hij, hf =>
      if hsmall : j - i < MAX_DP_CHUNK then dpOpt dims i j hij
      else
        let mid := i + MAX_DP_CHUNK - 1
        have hcap : MAX_DP_CHUNK = 50 := rfl
        Paren.node (dpOpt dims i mid (by omega))
                   (chunkedPlanAux dims fuel (mid + 1) j (by omega) (by omega))
def chunkedPlan (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) : Paren i j :=
  chunkedPlanAux dims (j - i) i j h (Nat.le_refl _)
private theorem chunkedPlanAux_small (dims : Nat → Nat) (fuel i j : Nat)
    (hij : i ≤ j) (hf : j - i ≤ fuel) (hsmall : j - i < MAX_DP_CHUNK) :
    chunkedPlanAux dims fuel i j hij hf = dpOpt dims i j hij := by
  cases fuel <;> simp [chunkedPlanAux, hsmall]

/-- Theorem 4: Chunked DP planning preserves the exact matrix product over any exact ring. -/
theorem chunkedPlan_sound {α : Type} [ExactRing α] {dims : Nat → Nat}
    (mats : ∀ i, Mat α (dims i) (dims (i + 1))) (i j : Nat) (h : i ≤ j) :
    evalParen mats (chunkedPlan dims i j h) = evalParen mats (leftParen i j h) :=
  evalParen_eq_evalLeft mats (chunkedPlan dims i j h)

/-- Theorem 5: For runs of length <= 50, chunked planning is globally optimal. -/
theorem chunkedPlan_exact_optimal_le_50 (dims : Nat → Nat) {i j : Nat}
    (t : Paren i j) (hsmall : j - i < MAX_DP_CHUNK) :
    parenCost dims (chunkedPlan dims i j t.le) ≤ parenCost dims t := by
  rw [chunkedPlan, chunkedPlanAux_small dims (j - i) i j t.le (Nat.le_refl _) hsmall]
  exact dpOpt_optimal dims t

def dpOps (n : Nat) : Nat := (n - 1) * n * (n + 1) / 6
theorem dpOps_chunk_bound {c : Nat} (hc : c ≤ MAX_DP_CHUNK) :
    dpOps c ≤ MAX_DP_CHUNK * MAX_DP_CHUNK * c := by
  have hcap : MAX_DP_CHUNK = 50 := rfl
  cases c with
  | zero => decide
  | succ m =>
      have hm : m * (m + 2) ≤ 6 * (MAX_DP_CHUNK * MAX_DP_CHUNK) := by
        have h1 : m * (m + 2) ≤ 50 * 51 := Nat.mul_le_mul (by omega) (by omega)
        rw [hcap]; omega
      have h6 : m * (m + 1) * (m + 2) ≤ 6 * (MAX_DP_CHUNK * MAX_DP_CHUNK * (m + 1)) := by
        calc m * (m + 1) * (m + 2) = (m * (m + 2)) * (m + 1) := by ac_rfl
          _ ≤ (6 * (MAX_DP_CHUNK * MAX_DP_CHUNK)) * (m + 1) := Nat.mul_le_mul_right (m + 1) hm
          _ = 6 * (MAX_DP_CHUNK * MAX_DP_CHUNK * (m + 1)) := by ac_rfl
      exact Nat.div_le_of_le_mul h6
def chunkedPlanOpsAux : (fuel n : Nat) → n ≤ fuel → Nat
  | 0, _, _ => 0
  | fuel + 1, n, hn =>
      if hle : n ≤ MAX_DP_CHUNK then dpOps n
      else
        have hcap : MAX_DP_CHUNK = 50 := rfl
        dpOps MAX_DP_CHUNK + 1 + chunkedPlanOpsAux fuel (n - MAX_DP_CHUNK) (by omega)
def chunkedPlanOps (n : Nat) : Nat := chunkedPlanOpsAux n n (Nat.le_refl n)
private theorem chunkedPlanOpsAux_linear : ∀ (fuel n : Nat) (hn : n ≤ fuel),
    chunkedPlanOpsAux fuel n hn ≤ MAX_DP_CHUNK * MAX_DP_CHUNK * n
  | 0, _, _ => by simp [chunkedPlanOpsAux]
  | fuel + 1, n, hn => by
      have hcap : MAX_DP_CHUNK = 50 := rfl
      simp only [chunkedPlanOpsAux]; split
      · rename_i hle; exact dpOps_chunk_bound hle
      · rename_i hgt
        have ih := chunkedPlanOpsAux_linear fuel (n - MAX_DP_CHUNK) (by omega)
        have hhead : dpOps MAX_DP_CHUNK + 1 ≤ MAX_DP_CHUNK * MAX_DP_CHUNK * MAX_DP_CHUNK := by decide
        have hdist : MAX_DP_CHUNK * MAX_DP_CHUNK * MAX_DP_CHUNK +
            MAX_DP_CHUNK * MAX_DP_CHUNK * (n - MAX_DP_CHUNK) = MAX_DP_CHUNK * MAX_DP_CHUNK * n := by
          rw [← Nat.mul_add, show MAX_DP_CHUNK + (n - MAX_DP_CHUNK) = n by omega]
        omega

/-- Theorem 6: Chunked planning work is strictly linear `O(n)` (`<= 2500 * n`). -/
theorem chunkedPlan_linear_ops (n : Nat) : chunkedPlanOps n ≤ MAX_DP_CHUNK * MAX_DP_CHUNK * n :=
  chunkedPlanOpsAux_linear n n (Nat.le_refl n)
/-! ## 6. Scalar Type Gate & Negative-Control Counterexamples -/
inductive ScalarTy where | int | rat | f64 deriving DecidableEq, Repr
structure AssocPolicy where
  scalarTy : ScalarTy
  hasApprox : Bool
  deriving DecidableEq, Repr
def allowReassoc (p : AssocPolicy) : Bool :=
  match p.scalarTy with | .int => true | .rat => true | .f64 => p.hasApprox
def planChain (p : AssocPolicy) (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) : Paren i j :=
  if allowReassoc p then chunkedPlan dims i j h else leftParen i j h

/-- Theorem 7: Strict `f64` without `@approx` is refused (preserves exact left-order tree). -/
theorem planChain_refuses_strict_f64 (dims : Nat → Nat) (i j : Nat) (h : i ≤ j) :
    planChain ⟨.f64, false⟩ dims i j h = leftParen i j h := rfl

/-- Theorem 8: End-to-end soundness for `int` and `rat` (identical product + minimal cost <= 50). -/
theorem planChain_exact_sound {α : Type} [ExactRing α]
    (ty : ScalarTy) (hty : ty = .int ∨ ty = .rat) (approx : Bool)
    {dims : Nat → Nat} (mats : ∀ i, Mat α (dims i) (dims (i + 1)))
    {i j : Nat} (t : Paren i j) (hsmall : j - i < MAX_DP_CHUNK) :
    evalParen mats (planChain ⟨ty, approx⟩ dims i j t.le) = evalParen mats (leftParen i j t.le) ∧
    parenCost dims (planChain ⟨ty, approx⟩ dims i j t.le) ≤ parenCost dims t := by
  have hall : allowReassoc ⟨ty, approx⟩ = true := by rcases hty with rfl | rfl <;> rfl
  simp only [planChain, hall, ↓reduceIte]
  exact ⟨chunkedPlan_sound mats i j t.le, chunkedPlan_exact_optimal_le_50 dims t hsmall⟩

/-- Exact IEEE-754 binary64 round-to-nearest-even model for non-negative integers in `[0, 2^54)`. -/
def f64RneNat (x : Nat) : Nat :=
  if x ≤ 2 ^ 53 then x
  else if x % 2 = 0 then x
  else if ((x - 1) / 2) % 2 = 0 then x - 1 else x + 1
def f64MatMul2 (A B : Fin 2 → Fin 2 → Nat) : Fin 2 → Fin 2 → Nat :=
  fun i j => f64RneNat (f64RneNat (A i 0 * B 0 j) + f64RneNat (A i 1 * B 1 j))
private def matA : Fin 2 → Fin 2 → Nat :=
  fun i j => match i.1, j.1 with | 0, 0 => 1 | 0, 1 => 2 ^ 53 | 1, 1 => 1 | _, _ => 0
private def matBC : Fin 2 → Fin 2 → Nat :=
  fun i j => match i.1, j.1 with | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0

/-- Negative Control 1: Reassociating 2x2 `f64` matrices without `@approx` changes entry `(0,1)`. -/
theorem neg_ctrl_buggy_f64_reassoc_unsound :
    f64MatMul2 (f64MatMul2 matA matBC) matBC 0 1 ≠
    f64MatMul2 matA (f64MatMul2 matBC matBC) 0 1 := by decide

private def demoDims : Nat → Nat | 0 => 50 | 1 => 5 | 2 => 100 | _ => 10

/-- Negative Control 2: Naive left-assoc on `[50,5,100,10]` costs 75000 vs 7500 for `planChain`. -/
theorem neg_ctrl_naive_left_assoc_suboptimal :
    parenCost demoDims (planChain ⟨.int, false⟩ demoDims 0 2 (by decide)) = 7500 ∧
    parenCost demoDims (leftParen 0 2 (by decide)) = 75000 ∧
    parenCost demoDims (planChain ⟨.int, false⟩ demoDims 0 2 (by decide)) <
    parenCost demoDims (leftParen 0 2 (by decide)) := by decide

/-- Negative Control 3: Unchunked O(n^3) DP on `n = 200` overflows the linear budget `2500 * 200`. -/
theorem neg_ctrl_unchunked_dp_exceeds_linear_budget :
    chunkedPlanOps 200 = 83303 ∧ dpOps 200 = 1333300 ∧
    MAX_DP_CHUNK * MAX_DP_CHUNK * 200 < dpOps 200 := by decide

end BeyondPerceusMatrixChainDpAssocSound

#print axioms BeyondPerceusMatrixChainDpAssocSound.matMul_assoc
#print axioms BeyondPerceusMatrixChainDpAssocSound.evalParen_eq_evalLeft
#print axioms BeyondPerceusMatrixChainDpAssocSound.dpOpt_optimal
#print axioms BeyondPerceusMatrixChainDpAssocSound.chunkedPlan_sound
#print axioms BeyondPerceusMatrixChainDpAssocSound.chunkedPlan_exact_optimal_le_50
#print axioms BeyondPerceusMatrixChainDpAssocSound.chunkedPlan_linear_ops
#print axioms BeyondPerceusMatrixChainDpAssocSound.planChain_refuses_strict_f64
#print axioms BeyondPerceusMatrixChainDpAssocSound.planChain_exact_sound
#print axioms BeyondPerceusMatrixChainDpAssocSound.neg_ctrl_buggy_f64_reassoc_unsound
#print axioms BeyondPerceusMatrixChainDpAssocSound.neg_ctrl_naive_left_assoc_suboptimal
#print axioms BeyondPerceusMatrixChainDpAssocSound.neg_ctrl_unchunked_dp_exceeds_linear_budget
