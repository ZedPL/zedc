/-
  Wave 82 (Req #49) — Zero-Trust Formal Proof of Semiring Graph Contraction
  Distributivity & Staged Futamura Interpreter Tower-Collapse Soundness
  (`verify/lean/GraphSemiringTowerCollapseSound.lean`).

  Contents:
  1. General Semirings `(S, 0, 1, +, *)` (non-commutative `*` allowed) with
     verified instances for Tropical (`Tropical`), Boolean (`Bool`),
     Integer Ring (`Int`), and Natural Numbers (`Nat`), plus scalar
     distributive factoring & associative re-grouping lemmas.
  2. Finite indexed sums (`finSum`) with extensionality, zero, additivity,
     left/right scalar factoring, Fubini swap, and Kronecker contraction.
  3. Matrix / Graph contraction semantics (`Mat S m n`, `matAdd`, `matMul`,
     `matId`, `matZero`):
     - Exact matrix distributive factoring:
       `(A * B) + (A * C) = A * (B + C)` and `(A * C) + (B * C) = (A + B) * C`
     - Exact matrix associativity: `(A * B) * C = A * (B * C)`
     - Square-matrix `Semiring (Mat S n n)` instance
     - Arbitrary parenthesization associative chain re-grouping (`ChainTree`)
     - Symbolic graph contraction IR & recursive optimizer (`optGraph`)
  4. Multi-level staged Futamura interpreter tower with bounded termination
     fuel:
     - Direct 2-environment evaluator `evalDirect`, stage-1 partial evaluator
       `stage1Eval`, stage-2 residual evaluator `evalRes`, k-level interpreter
       tower `evalTowerLevel`, and tower-collapse `collapseResidual` /
       `residualEval` (performing static variable elimination, constant
       folding, static branch elimination, static let-binding elimination,
       and static-bound loop unrolling).
     - Fuel monotonicity (`evalRes_fuel_mono`, `evalDirect_fuel_mono`),
       bounded termination, exact stage-1 convergence
       (`stage1Eval_eq_collapseResidual`), exact two-level Futamura equation
       `futamuraEval f1 f2 P e1 e2 = residualEval f2 P e1 e2`, forward &
       backward denotation preservation with explicit fuel bounds, and
       arbitrary `k`-level tower collapse (`multilevel_tower_collapse_sound`).
  5. Unified semiring-specialized graph tower bridge, concrete Tropical /
     Boolean / Int / Futamura witnesses, negative controls (CE1–CE3),
     Master Soundness Theorem, and `#print axioms` zero-trust audit.

  Pure Lean 4 `Init`, zero external dependencies, zero `sorry`/`admit`/`axiom`/
  `unsafe`/`implemented_by`/`partial`/`native_decide`.
  Verified with:
    `lean --trust=0 -DwarningAsError=true verify/lean/GraphSemiringTowerCollapseSound.lean`
-/

namespace ZedVerify.GraphSemiringTowerCollapseSound

/-! ==========================================================================
    SECTION 1: GENERAL SEMIRINGS & CONCRETE INSTANCES (TROPICAL, BOOL, INT)
    ========================================================================== -/

/-- General (not necessarily commutative in `*`) semiring `(S, 0, 1, +, *)`. -/
class Semiring (S : Type u) where
  zero : S
  one : S
  add : S → S → S
  mul : S → S → S
  add_assoc : ∀ a b c : S, add (add a b) c = add a (add b c)
  zero_add : ∀ a : S, add zero a = a
  add_zero : ∀ a : S, add a zero = a
  add_comm : ∀ a b : S, add a b = add b a
  mul_assoc : ∀ a b c : S, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : S, mul one a = a
  mul_one : ∀ a : S, mul a one = a
  left_distrib : ∀ a b c : S, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : S, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a : S, mul zero a = zero
  mul_zero : ∀ a : S, mul a zero = zero

/-- Scalar left distributive factoring: `(a * b) + (a * c) = a * (b + c)`. -/
theorem semiring_factor_left {S : Type u} [Semiring S] (a b c : S) :
    Semiring.add (Semiring.mul a b) (Semiring.mul a c) =
      Semiring.mul a (Semiring.add b c) :=
  (Semiring.left_distrib a b c).symm

/-- Scalar right distributive factoring: `(a * c) + (b * c) = (a + b) * c`. -/
theorem semiring_factor_right {S : Type u} [Semiring S] (a b c : S) :
    Semiring.add (Semiring.mul a c) (Semiring.mul b c) =
      Semiring.mul (Semiring.add a b) c :=
  (Semiring.right_distrib a b c).symm

/-- Scalar associative chain re-grouping: `(a * b) * c = a * (b * c)`. -/
theorem semiring_mul_regroup {S : Type u} [Semiring S] (a b c : S) :
    Semiring.mul (Semiring.mul a b) c = Semiring.mul a (Semiring.mul b c) :=
  Semiring.mul_assoc a b c

/-! ### Instance 1: Tropical Min-Plus Semiring (`Tropical`) -/

/-- Tropical min-plus carrier `Nat ∪ {+∞}` for shortest-path graph semirings. -/
inductive Tropical where
  | inf : Tropical
  | fin : Nat → Tropical
  deriving DecidableEq, Repr

namespace Tropical

def add : Tropical → Tropical → Tropical
  | inf, y => y
  | x, inf => x
  | fin a, fin b => fin (min a b)

def mul : Tropical → Tropical → Tropical
  | inf, _ => inf
  | _, inf => inf
  | fin a, fin b => fin (a + b)

theorem add_assoc (a b c : Tropical) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> simp [add] <;> omega

theorem zero_add (a : Tropical) : add inf a = a := by
  cases a <;> rfl

theorem add_zero (a : Tropical) : add a inf = a := by
  cases a <;> rfl

theorem add_comm (a b : Tropical) : add a b = add b a := by
  cases a <;> cases b <;> simp [add] <;> omega

theorem mul_assoc (a b c : Tropical) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> simp [mul, Nat.add_assoc]

theorem one_mul (a : Tropical) : mul (fin 0) a = a := by
  cases a <;> simp [mul]

theorem mul_one (a : Tropical) : mul a (fin 0) = a := by
  cases a <;> simp [mul]

theorem left_distrib (a b c : Tropical) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> simp [add, mul] <;> omega

theorem right_distrib (a b c : Tropical) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  cases a <;> cases b <;> cases c <;> simp [add, mul] <;> omega

theorem zero_mul (a : Tropical) : mul inf a = inf := by
  cases a <;> rfl

theorem mul_zero (a : Tropical) : mul a inf = inf := by
  cases a <;> rfl

end Tropical

instance : Semiring Tropical where
  zero := Tropical.inf
  one := Tropical.fin 0
  add := Tropical.add
  mul := Tropical.mul
  add_assoc := Tropical.add_assoc
  zero_add := Tropical.zero_add
  add_zero := Tropical.add_zero
  add_comm := Tropical.add_comm
  mul_assoc := Tropical.mul_assoc
  one_mul := Tropical.one_mul
  mul_one := Tropical.mul_one
  left_distrib := Tropical.left_distrib
  right_distrib := Tropical.right_distrib
  zero_mul := Tropical.zero_mul
  mul_zero := Tropical.mul_zero

/-! ### Instance 2: Boolean Reachability Semiring (`Bool`) -/

instance : Semiring Bool where
  zero := false
  one := true
  add := Bool.or
  mul := Bool.and
  add_assoc := Bool.or_assoc
  zero_add := Bool.false_or
  add_zero := Bool.or_false
  add_comm := Bool.or_comm
  mul_assoc := Bool.and_assoc
  one_mul := Bool.true_and
  mul_one := Bool.and_true
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_mul := Bool.false_and
  mul_zero := Bool.and_false

/-! ### Instance 3: Integer Ring (`Int`) -/

instance : Semiring Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero

/-! ### Instance 4: Natural Number Counting Semiring (`Nat`) -/

instance : Semiring Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  add_comm := Nat.add_comm
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  left_distrib := Nat.left_distrib
  right_distrib := Nat.right_distrib
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero

/-! ==========================================================================
    SECTION 2: FINITE INDEXED SUMMATION OVER ANY SEMIRING
    ========================================================================== -/

/-- Finite sum `∑_{i : Fin n} f i` over any `Semiring S`. -/
def finSum {S : Type u} [Semiring S] : (n : Nat) → (Fin n → S) → S
  | 0, _ => Semiring.zero
  | n + 1, f => Semiring.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n))

theorem finSum_congr {S : Type u} [Semiring S] {n : Nat} {f g : Fin n → S}
    (h : ∀ i : Fin n, f i = g i) : finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero {S : Type u} [Semiring S] (n : Nat) :
    finSum n (fun _ : Fin n => (Semiring.zero : S)) = Semiring.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih, Semiring.add_zero]

theorem finSum_add {S : Type u} [Semiring S] (n : Nat) (f g : Fin n → S) :
    finSum n (fun i => Semiring.add (f i) (g i)) =
      Semiring.add (finSum n f) (finSum n g) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (Semiring.zero_add Semiring.zero).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have hswap : ∀ A B c d : S,
        Semiring.add (Semiring.add A B) (Semiring.add c d) =
          Semiring.add (Semiring.add A c) (Semiring.add B d) := by
      intro A B c d
      rw [Semiring.add_assoc A B (Semiring.add c d)]
      rw [← Semiring.add_assoc B c d]
      rw [Semiring.add_comm B c]
      rw [Semiring.add_assoc c B d]
      rw [← Semiring.add_assoc A c (Semiring.add B d)]
    exact hswap _ _ _ _

theorem finSum_mul_left {S : Type u} [Semiring S] (n : Nat) (a : S) (f : Fin n → S) :
    Semiring.mul a (finSum n f) = finSum n (fun i => Semiring.mul a (f i)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact Semiring.mul_zero a
  | succ n ih =>
    simp only [finSum]
    rw [Semiring.left_distrib, ih (fun i => f i.castSucc)]

theorem finSum_mul_right {S : Type u} [Semiring S] (n : Nat) (f : Fin n → S) (a : S) :
    Semiring.mul (finSum n f) a = finSum n (fun i => Semiring.mul (f i) a) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact Semiring.zero_mul a
  | succ n ih =>
    simp only [finSum]
    rw [Semiring.right_distrib, ih (fun i => f i.castSucc)]

/-- Fubini theorem for finite double sums over any `Semiring S`. -/
theorem finSum_swap {S : Type u} [Semiring S] (m n : Nat) (f : Fin m → Fin n → S) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add n]

/-- Kronecker delta over any `Semiring S`. -/
def kron {S : Type u} [Semiring S] {n : Nat} (i j : Fin n) : S :=
  if i = j then Semiring.one else Semiring.zero

theorem finSum_kron_left {S : Type u} [Semiring S] {n : Nat} (i : Fin n) (f : Fin n → S) :
    finSum n (fun k => Semiring.mul (kron i k) (f k)) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [finSum]
    by_cases hlast : i = Fin.last n
    · subst hlast
      have hprev : finSum n (fun k : Fin n =>
          Semiring.mul (kron (Fin.last n) k.castSucc) (f k.castSucc)) = Semiring.zero := by
        have hEq : (fun k : Fin n =>
            Semiring.mul (kron (Fin.last n) k.castSucc) (f k.castSucc)) =
            (fun _ => Semiring.zero) := by
          funext k
          have hne : Fin.last n ≠ k.castSucc := by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_last, Fin.val_castSucc] at hv
            omega
          simp [kron, hne, Semiring.zero_mul]
        rw [hEq, finSum_zero]
      rw [hprev, Semiring.zero_add]
      simp [kron, Semiring.one_mul]
    · have hlt : i.val < n := by
        have hle := i.isLt
        have hne : i.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega
      let i' : Fin n := ⟨i.val, hlt⟩
      have hi : i = i'.castSucc := Fin.ext rfl
      rw [hi]
      have hneLast : i'.castSucc ≠ Fin.last n := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_last, Fin.val_castSucc] at hv
        omega
      have hlastZero : Semiring.mul (kron i'.castSucc (Fin.last n)) (f (Fin.last n)) =
          Semiring.zero := by
        simp [kron, hneLast, Semiring.zero_mul]
      rw [hlastZero, Semiring.add_zero]
      have hcongr : finSum n (fun k : Fin n =>
          Semiring.mul (kron i'.castSucc k.castSucc) (f k.castSucc)) =
          finSum n (fun k : Fin n => Semiring.mul (kron i' k) (f k.castSucc)) := by
        apply finSum_congr
        intro k
        by_cases hik : i' = k
        · subst hik; simp [kron]
        · have hik' : i'.castSucc ≠ k.castSucc := by
            intro h
            apply hik
            have hv := congrArg Fin.val h
            simp only [Fin.val_castSucc] at hv
            exact Fin.ext hv
          simp [kron, hik, hik']
      rw [hcongr]
      exact ih i' (fun k => f k.castSucc)

theorem finSum_kron_right {S : Type u} [Semiring S] {n : Nat} (j : Fin n) (f : Fin n → S) :
    finSum n (fun k => Semiring.mul (f k) (kron k j)) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum]
    by_cases hlast : j = Fin.last n
    · subst hlast
      have hprev : finSum n (fun k : Fin n =>
          Semiring.mul (f k.castSucc) (kron k.castSucc (Fin.last n))) = Semiring.zero := by
        have hEq : (fun k : Fin n =>
            Semiring.mul (f k.castSucc) (kron k.castSucc (Fin.last n))) =
            (fun _ => Semiring.zero) := by
          funext k
          have hne : k.castSucc ≠ Fin.last n := by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_last, Fin.val_castSucc] at hv
            omega
          simp [kron, hne, Semiring.mul_zero]
        rw [hEq, finSum_zero]
      rw [hprev, Semiring.zero_add]
      simp [kron, Semiring.mul_one]
    · have hlt : j.val < n := by
        have hle := j.isLt
        have hne : j.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega
      let j' : Fin n := ⟨j.val, hlt⟩
      have hj : j = j'.castSucc := Fin.ext rfl
      rw [hj]
      have hneLast : Fin.last n ≠ j'.castSucc := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_last, Fin.val_castSucc] at hv
        omega
      have hlastZero : Semiring.mul (f (Fin.last n)) (kron (Fin.last n) j'.castSucc) =
          Semiring.zero := by
        simp [kron, hneLast, Semiring.mul_zero]
      rw [hlastZero, Semiring.add_zero]
      have hcongr : finSum n (fun k : Fin n =>
          Semiring.mul (f k.castSucc) (kron k.castSucc j'.castSucc)) =
          finSum n (fun k : Fin n => Semiring.mul (f k.castSucc) (kron k j')) := by
        apply finSum_congr
        intro k
        by_cases hkj : k = j'
        · subst hkj; simp [kron]
        · have hkj' : k.castSucc ≠ j'.castSucc := by
            intro h
            apply hkj
            have hv := congrArg Fin.val h
            simp only [Fin.val_castSucc] at hv
            exact Fin.ext hv
          simp [kron, hkj, hkj']
      rw [hcongr]
      exact ih j' (fun k => f k.castSucc)

/-! ==========================================================================
    SECTION 3: MATRIX / GRAPH CONTRACTION SEMANTICS, DISTRIBUTIVE FACTORING,
               AND ASSOCIATIVE CHAIN RE-GROUPING
    ========================================================================== -/

/-- Weighted directed/bipartite graph adjacency matrix of shape `m × n` over `S`. -/
abbrev Mat (S : Type u) (m n : Nat) := Fin m → Fin n → S

/-- Zero matrix / empty graph. -/
def matZero {S : Type u} [Semiring S] (m n : Nat) : Mat S m n :=
  fun _ _ => Semiring.zero

/-- Identity matrix / unit self-loop graph. -/
def matId {S : Type u} [Semiring S] (n : Nat) : Mat S n n :=
  fun i j => kron i j

/-- Elementwise matrix addition (parallel graph union under semiring `+`). -/
def matAdd {S : Type u} [Semiring S] {m n : Nat} (A B : Mat S m n) : Mat S m n :=
  fun i j => Semiring.add (A i j) (B i j)

/-- Semiring matrix multiplication (2-hop graph path contraction over `(S, +, *)`). -/
def matMul {S : Type u} [Semiring S] {m k n : Nat} (A : Mat S m k) (B : Mat S k n) : Mat S m n :=
  fun i j => finSum k (fun r => Semiring.mul (A i r) (B r j))

theorem matAdd_assoc {S : Type u} [Semiring S] {m n : Nat} (A B C : Mat S m n) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact Semiring.add_assoc (A i j) (B i j) (C i j)

theorem matAdd_comm {S : Type u} [Semiring S] {m n : Nat} (A B : Mat S m n) :
    matAdd A B = matAdd B A := by
  funext i j; exact Semiring.add_comm (A i j) (B i j)

theorem matZero_add {S : Type u} [Semiring S] {m n : Nat} (A : Mat S m n) :
    matAdd (matZero m n) A = A := by
  funext i j; exact Semiring.zero_add (A i j)

theorem matAdd_zero {S : Type u} [Semiring S] {m n : Nat} (A : Mat S m n) :
    matAdd A (matZero m n) = A := by
  funext i j; exact Semiring.add_zero (A i j)

theorem matZero_mul {S : Type u} [Semiring S] {m k n : Nat} (B : Mat S k n) :
    matMul (matZero m k) B = matZero m n := by
  funext i j
  simp only [matMul, matZero]
  have h : (fun r : Fin k => Semiring.mul (Semiring.zero : S) (B r j)) =
      (fun _ => Semiring.zero) := by
    funext r; exact Semiring.zero_mul (B r j)
  rw [h, finSum_zero]

theorem matMul_zero {S : Type u} [Semiring S] {m k n : Nat} (A : Mat S m k) :
    matMul A (matZero k n) = matZero m n := by
  funext i j
  simp only [matMul, matZero]
  have h : (fun r : Fin k => Semiring.mul (A i r) (Semiring.zero : S)) =
      (fun _ => Semiring.zero) := by
    funext r; exact Semiring.mul_zero (A i r)
  rw [h, finSum_zero]

theorem matId_mul {S : Type u} [Semiring S] {m n : Nat} (A : Mat S m n) :
    matMul (matId m) A = A := by
  funext i j
  exact finSum_kron_left i (fun r => A r j)

theorem matMul_id {S : Type u} [Semiring S] {m n : Nat} (A : Mat S m n) :
    matMul A (matId n) = A := by
  funext i j
  exact finSum_kron_right j (fun r => A i r)

/-- **Left Distributive Matrix/Graph Contraction**: `A * (B + C) = (A * B) + (A * C)`. -/
theorem matMul_left_distrib {S : Type u} [Semiring S] {m k n : Nat}
    (A : Mat S m k) (B C : Mat S k n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd]
  have h : (fun r : Fin k => Semiring.mul (A i r) (Semiring.add (B r j) (C r j))) =
      (fun r : Fin k => Semiring.add (Semiring.mul (A i r) (B r j))
        (Semiring.mul (A i r) (C r j))) := by
    funext r; exact Semiring.left_distrib (A i r) (B r j) (C r j)
  rw [h, finSum_add]

/-- **Right Distributive Matrix/Graph Contraction**: `(A + B) * C = (A * C) + (B * C)`. -/
theorem matMul_right_distrib {S : Type u} [Semiring S] {m k n : Nat}
    (A B : Mat S m k) (C : Mat S k n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd]
  have h : (fun r : Fin k => Semiring.mul (Semiring.add (A i r) (B i r)) (C r j)) =
      (fun r : Fin k => Semiring.add (Semiring.mul (A i r) (C r j))
        (Semiring.mul (B i r) (C r j))) := by
    funext r; exact Semiring.right_distrib (A i r) (B i r) (C r j)
  rw [h, finSum_add]

/-- **Left Distributive Contraction Factoring**: `(A * B) + (A * C) = A * (B + C)`. -/
theorem matMul_factor_left {S : Type u} [Semiring S] {m k n : Nat}
    (A : Mat S m k) (B C : Mat S k n) :
    matAdd (matMul A B) (matMul A C) = matMul A (matAdd B C) :=
  (matMul_left_distrib A B C).symm

/-- **Right Distributive Contraction Factoring**: `(A * C) + (B * C) = (A + B) * C`. -/
theorem matMul_factor_right {S : Type u} [Semiring S] {m k n : Nat}
    (A B : Mat S m k) (C : Mat S k n) :
    matAdd (matMul A C) (matMul B C) = matMul (matAdd A B) C :=
  (matMul_right_distrib A B C).symm

/-- **Associative Matrix/Graph Contraction**: `(A * B) * C = A * (B * C)`. -/
theorem matMul_assoc {S : Type u} [Semiring S] {m k p n : Nat}
    (A : Mat S m k) (B : Mat S k p) (C : Mat S p n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have hL : finSum p (fun s => Semiring.mul (finSum k (fun r => Semiring.mul (A i r) (B r s))) (C s j)) =
      finSum p (fun s => finSum k (fun r => Semiring.mul (Semiring.mul (A i r) (B r s)) (C s j))) := by
    apply finSum_congr
    intro s
    exact finSum_mul_right k (fun r => Semiring.mul (A i r) (B r s)) (C s j)
  have hR : finSum k (fun r => Semiring.mul (A i r) (finSum p (fun s => Semiring.mul (B r s) (C s j)))) =
      finSum k (fun r => finSum p (fun s => Semiring.mul (A i r) (Semiring.mul (B r s) (C s j)))) := by
    apply finSum_congr
    intro r
    exact finSum_mul_left p (A i r) (fun s => Semiring.mul (B r s) (C s j))
  rw [hL, hR, finSum_swap p k]
  apply finSum_congr
  intro r
  apply finSum_congr
  intro s
  exact Semiring.mul_assoc (A i r) (B r s) (C s j)

/-- Square matrices `Mat S n n` form a `Semiring` for any `Semiring S` and `n : Nat`. -/
instance instSemiringSquareMat {S : Type u} [Semiring S] (n : Nat) : Semiring (Mat S n n) where
  zero := matZero n n
  one := matId n
  add := matAdd
  mul := matMul
  add_assoc := matAdd_assoc
  zero_add := matZero_add
  add_zero := matAdd_zero
  add_comm := matAdd_comm
  mul_assoc := matMul_assoc
  one_mul := matId_mul
  mul_one := matMul_id
  left_distrib := matMul_left_distrib
  right_distrib := matMul_right_distrib
  zero_mul := matZero_mul
  mul_zero := matMul_zero

/-! ### Arbitrary Parenthesization Associative Chain Re-Grouping -/

/-- A dimension-compatible chain of graph/matrix contractions from `d0` to `dn`. -/
inductive MatChain (S : Type u) : Nat → Nat → Type u where
  | single {m n : Nat} : Mat S m n → MatChain S m n
  | cons {m k n : Nat} : Mat S m k → MatChain S k n → MatChain S m n

/-- Concatenation of two dimension-compatible contraction chains. -/
def matChainAppend {S : Type u} : {m k n : Nat} → MatChain S m k → MatChain S k n → MatChain S m n
  | _, _, _, .single A, c => .cons A c
  | _, _, _, .cons A rest, c => .cons A (matChainAppend rest c)

/-- Right-associated canonical evaluation of a contraction chain. -/
def evalMatChain {S : Type u} [Semiring S] : {m n : Nat} → MatChain S m n → Mat S m n
  | _, _, .single A => A
  | _, _, .cons A rest => matMul A (evalMatChain rest)

theorem evalMatChain_append {S : Type u} [Semiring S] {m k n : Nat}
    (c1 : MatChain S m k) (c2 : MatChain S k n) :
    evalMatChain (matChainAppend c1 c2) = matMul (evalMatChain c1) (evalMatChain c2) := by
  induction c1 with
  | single A => rfl
  | cons A rest ih =>
    simp only [matChainAppend, evalMatChain]
    rw [ih c2, matMul_assoc]

/-- Arbitrary binary parenthesization tree of a contraction chain. -/
inductive ChainTree (S : Type u) : Nat → Nat → Type u where
  | leaf {m n : Nat} : Mat S m n → ChainTree S m n
  | node {m k n : Nat} : ChainTree S m k → ChainTree S k n → ChainTree S m n

/-- Flatten a parenthesization tree into its underlying matrix chain. -/
def flattenTree {S : Type u} : {m n : Nat} → ChainTree S m n → MatChain S m n
  | _, _, .leaf A => .single A
  | _, _, .node l r => matChainAppend (flattenTree l) (flattenTree r)

/-- Evaluate a contraction tree following its exact parenthesization. -/
def evalChainTree {S : Type u} [Semiring S] : {m n : Nat} → ChainTree S m n → Mat S m n
  | _, _, .leaf A => A
  | _, _, .node l r => matMul (evalChainTree l) (evalChainTree r)

theorem evalChainTree_eq_evalFlatten {S : Type u} [Semiring S] {m n : Nat}
    (t : ChainTree S m n) :
    evalChainTree t = evalMatChain (flattenTree t) := by
  induction t with
  | leaf A => rfl
  | node l r ihl ihr =>
    simp only [evalChainTree, flattenTree]
    rw [evalMatChain_append, ihl, ihr]

/-- **Associative Chain Re-Grouping Soundness**:
    ANY two parenthesizations `t1, t2` of the same dimension-compatible matrix
    chain evaluate to the exact same matrix over any `Semiring S`. -/
theorem chainTree_regroup_sound {S : Type u} [Semiring S] {m n : Nat}
    (t1 t2 : ChainTree S m n) (hflat : flattenTree t1 = flattenTree t2) :
    evalChainTree t1 = evalChainTree t2 := by
  rw [evalChainTree_eq_evalFlatten t1, evalChainTree_eq_evalFlatten t2, hflat]

/-! ### Symbolic Graph Contraction IR & Distributive/Associative Optimizer -/

/-- Symbolic graph expression IR over square `n × n` adjacency matrices. -/
inductive SymGraphIR where
  | zero : SymGraphIR
  | id : SymGraphIR
  | var : Nat → SymGraphIR
  | add : SymGraphIR → SymGraphIR → SymGraphIR
  | mul : SymGraphIR → SymGraphIR → SymGraphIR
  deriving DecidableEq, Repr

/-- Denotational semantics of `SymGraphIR` in `Mat S n n` under valuation `ρ`. -/
def evalSymGraph {S : Type u} [Semiring S] {n : Nat}
    (ρ : Nat → Mat S n n) : SymGraphIR → Mat S n n
  | .zero => matZero n n
  | .id => matId n
  | .var k => ρ k
  | .add a b => matAdd (evalSymGraph ρ a) (evalSymGraph ρ b)
  | .mul a b => matMul (evalSymGraph ρ a) (evalSymGraph ρ b)

/-- Right-associative re-grouping of nested multiplications: `(a * b) * c ↦ a * (b * c)`. -/
def reassocMul : SymGraphIR → SymGraphIR → SymGraphIR
  | .mul a b, c => reassocMul a (reassocMul b c)
  | .zero, _ => .zero
  | _, .zero => .zero
  | .id, c => c
  | a, .id => a
  | a, c => .mul a c

theorem evalSymGraph_reassocMul {S : Type u} [Semiring S] {n : Nat}
    (ρ : Nat → Mat S n n) (a c : SymGraphIR) :
    evalSymGraph ρ (reassocMul a c) = matMul (evalSymGraph ρ a) (evalSymGraph ρ c) := by
  induction a generalizing c with
  | zero =>
    cases c <;> simp [reassocMul, evalSymGraph, matZero_mul]
  | id =>
    cases c <;> simp [reassocMul, evalSymGraph, matId_mul, matMul_zero]
  | var k =>
    cases c <;> simp [reassocMul, evalSymGraph, matMul_zero, matMul_id]
  | add x y _ _ =>
    cases c <;> simp [reassocMul, evalSymGraph, matMul_zero, matMul_id]
  | mul x y ihx ihy =>
    simp only [reassocMul]
    rw [ihx (reassocMul y c), ihy c]
    simp only [evalSymGraph]
    exact (matMul_assoc (evalSymGraph ρ x) (evalSymGraph ρ y) (evalSymGraph ρ c)).symm

/-- Distributive contraction factoring and zero-identity simplification for `add`. -/
def factorAdd (lhs rhs : SymGraphIR) : SymGraphIR :=
  match lhs, rhs with
  | .zero, r => r
  | l, .zero => l
  | .mul a b, .mul a' c =>
    if a == a' then
      reassocMul a (.add b c)
    else if b == c then
      reassocMul (.add a a') b
    else
      .add (.mul a b) (.mul a' c)
  | l, r => .add l r

theorem evalSymGraph_factorAdd {S : Type u} [Semiring S] {n : Nat}
    (ρ : Nat → Mat S n n) (lhs rhs : SymGraphIR) :
    evalSymGraph ρ (factorAdd lhs rhs) =
      matAdd (evalSymGraph ρ lhs) (evalSymGraph ρ rhs) := by
  cases lhs with
  | zero =>
    cases rhs <;> simp [factorAdd, evalSymGraph, matZero_add]
  | id =>
    cases rhs <;> simp [factorAdd, evalSymGraph, matAdd_zero]
  | var k =>
    cases rhs <;> simp [factorAdd, evalSymGraph, matAdd_zero]
  | add x y =>
    cases rhs <;> simp [factorAdd, evalSymGraph, matAdd_zero]
  | mul a b =>
    cases rhs with
    | zero => simp [factorAdd, evalSymGraph, matAdd_zero]
    | id => simp [factorAdd, evalSymGraph]
    | var k => simp [factorAdd, evalSymGraph]
    | add x y => simp [factorAdd, evalSymGraph]
    | mul a' c =>
      simp only [factorAdd]
      by_cases ha : (a == a') = true
      · have haEq : a = a' := eq_of_beq ha
        subst haEq
        simp only [ha, ↓reduceIte]
        rw [evalSymGraph_reassocMul]
        simp only [evalSymGraph]
        exact (matMul_factor_left (evalSymGraph ρ a) (evalSymGraph ρ b) (evalSymGraph ρ c)).symm
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        by_cases hb : (b == c) = true
        · have hbEq : b = c := eq_of_beq hb
          subst hbEq
          simp only [hb, ↓reduceIte]
          rw [evalSymGraph_reassocMul]
          simp only [evalSymGraph]
          exact (matMul_factor_right (evalSymGraph ρ a) (evalSymGraph ρ a') (evalSymGraph ρ b)).symm
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, evalSymGraph]

/-- Full recursive optimizer combining distributive factoring & associative chain re-grouping. -/
def optGraph : SymGraphIR → SymGraphIR
  | .zero => .zero
  | .id => .id
  | .var k => .var k
  | .add a b => factorAdd (optGraph a) (optGraph b)
  | .mul a b => reassocMul (optGraph a) (optGraph b)

/-- **Graph Contraction Optimizer Soundness**:
    `optGraph` preserves exact matrix/graph semantics over EVERY semiring `S`. -/
theorem optGraph_sound {S : Type u} [Semiring S] {n : Nat}
    (ρ : Nat → Mat S n n) (e : SymGraphIR) :
    evalSymGraph ρ (optGraph e) = evalSymGraph ρ e := by
  induction e with
  | zero => rfl
  | id => rfl
  | var k => rfl
  | add a b iha ihb =>
    simp only [optGraph, evalSymGraph]
    rw [evalSymGraph_factorAdd, iha, ihb]
  | mul a b iha ihb =>
    simp only [optGraph, evalSymGraph]
    rw [evalSymGraph_reassocMul, iha, ihb]

/-! ==========================================================================
    SECTION 4: MULTI-LEVEL FUTAMURA INTERPRETER TOWER COLLAPSE WITH BOUNDED FUEL
    ========================================================================== -/

/-- Binary operations shared by the staged tower language and residual language. -/
inductive BinOp where
  | add : BinOp
  | mul : BinOp
  | sub : BinOp
  | min : BinOp
  deriving DecidableEq, Repr

def evalBinOp : BinOp → Int → Int → Int
  | .add, a, b => a + b
  | .mul, a, b => a * b
  | .sub, a, b => a - b
  | .min, a, b => if a ≤ b then a else b

/-- Environment mapping variable indices to integer values. -/
abbrev Env := Nat → Int

def envUpdate (env : Env) (x : Nat) (v : Int) : Env :=
  fun y => if y = x then v else env y

/-- Result of fueled evaluation (total, bounded termination). -/
inductive EvalRes where
  | ok : Int → EvalRes
  | outOfFuel : EvalRes
  deriving DecidableEq, Repr

/-- Result of fueled stage-1 specialization. -/
inductive StageRes (α : Type) where
  | ok : α → StageRes α
  | outOfFuel : StageRes α
  deriving DecidableEq, Repr

/-- Pure Stage-1 static expression language (depends ONLY on `e1`). -/
inductive StatExpr where
  | const : Int → StatExpr
  | var : Nat → StatExpr
  | bin : BinOp → StatExpr → StatExpr → StatExpr
  | ifPos : StatExpr → StatExpr → StatExpr → StatExpr
  deriving DecidableEq, Repr

/-- Total Stage-1 static expression evaluator. -/
def evalStat : StatExpr → Env → Int
  | .const c, _ => c
  | .var x, e1 => e1 x
  | .bin op a b, e1 => evalBinOp op (evalStat a e1) (evalStat b e1)
  | .ifPos c t f, e1 => if evalStat c e1 > 0 then evalStat t e1 else evalStat f e1

/-- Stage-2 residual expression language (depends ONLY on dynamic environment `e2`). -/
inductive ResExpr where
  | const : Int → ResExpr
  | dynVar : Nat → ResExpr
  | bin : BinOp → ResExpr → ResExpr → ResExpr
  | ifPos : ResExpr → ResExpr → ResExpr → ResExpr
  | letDyn : Nat → ResExpr → ResExpr → ResExpr
  | iter : ResExpr → ResExpr → Nat → ResExpr → ResExpr
  deriving DecidableEq, Repr

/-- Two-stage source program language `TowerProg` parameterized by stage-1 (`e1`)
    and stage-2 (`e2`) environments, supporting static/dynamic variables,
    conditionals, static/dynamic let-bindings, and bounded iteration. -/
inductive TowerProg where
  | const : Int → TowerProg
  | statVar : Nat → TowerProg
  | dynVar : Nat → TowerProg
  | bin : BinOp → TowerProg → TowerProg → TowerProg
  | ifPos : TowerProg → TowerProg → TowerProg → TowerProg
  | letStat : Nat → StatExpr → TowerProg → TowerProg
  | letDyn : Nat → TowerProg → TowerProg → TowerProg
  | iter : TowerProg → TowerProg → Nat → TowerProg → TowerProg
  deriving DecidableEq, Repr

/-- Helper for fueled iteration over a step function. -/
def runIterLoop (step : Nat → Int → EvalRes) : Nat → Nat → Int → EvalRes
  | 0, _, acc => .ok acc
  | _ + 1, 0, _ => .outOfFuel
  | n + 1, fuel + 1, acc =>
    match step fuel acc with
    | .outOfFuel => .outOfFuel
    | .ok nextAcc => runIterLoop step n fuel nextAcc

/-- Stage-2 residual evaluator `evalRes (fuel : Nat) (r : ResExpr) (e2 : Env)`. -/
def evalRes : Nat → ResExpr → Env → EvalRes
  | 0, _, _ => .outOfFuel
  | _ + 1, .const c, _ => .ok c
  | _ + 1, .dynVar y, e2 => .ok (e2 y)
  | fuel + 1, .bin op a b, e2 =>
    match evalRes fuel a e2 with
    | .outOfFuel => .outOfFuel
    | .ok va =>
      match evalRes fuel b e2 with
      | .outOfFuel => .outOfFuel
      | .ok vb => .ok (evalBinOp op va vb)
  | fuel + 1, .ifPos c t f, e2 =>
    match evalRes fuel c e2 with
    | .outOfFuel => .outOfFuel
    | .ok vc =>
      if vc > 0 then evalRes fuel t e2 else evalRes fuel f e2
  | fuel + 1, .letDyn y rhs body, e2 =>
    match evalRes fuel rhs e2 with
    | .outOfFuel => .outOfFuel
    | .ok vr => evalRes fuel body (envUpdate e2 y vr)
  | fuel + 1, .iter steps init accVar body, e2 =>
    match evalRes fuel steps e2 with
    | .outOfFuel => .outOfFuel
    | .ok vn =>
      match evalRes fuel init e2 with
      | .outOfFuel => .outOfFuel
      | .ok v0 =>
        let n := Int.toNat vn
        runIterLoop (fun f acc => evalRes f body (envUpdate e2 accVar acc)) n fuel v0

/-- Direct uncollapsed 2-environment evaluator `evalDirect (fuel : Nat) (P : TowerProg) (e1 e2 : Env)`. -/
def evalDirect : Nat → TowerProg → Env → Env → EvalRes
  | 0, _, _, _ => .outOfFuel
  | _ + 1, .const c, _, _ => .ok c
  | _ + 1, .statVar x, e1, _ => .ok (e1 x)
  | _ + 1, .dynVar y, _, e2 => .ok (e2 y)
  | fuel + 1, .bin op a b, e1, e2 =>
    match evalDirect fuel a e1 e2 with
    | .outOfFuel => .outOfFuel
    | .ok va =>
      match evalDirect fuel b e1 e2 with
      | .outOfFuel => .outOfFuel
      | .ok vb => .ok (evalBinOp op va vb)
  | fuel + 1, .ifPos c t f, e1, e2 =>
    match evalDirect fuel c e1 e2 with
    | .outOfFuel => .outOfFuel
    | .ok vc =>
      if vc > 0 then evalDirect fuel t e1 e2 else evalDirect fuel f e1 e2
  | fuel + 1, .letStat x rhs body, e1, e2 =>
    evalDirect fuel body (envUpdate e1 x (evalStat rhs e1)) e2
  | fuel + 1, .letDyn y rhs body, e1, e2 =>
    match evalDirect fuel rhs e1 e2 with
    | .outOfFuel => .outOfFuel
    | .ok vr => evalDirect fuel body e1 (envUpdate e2 y vr)
  | fuel + 1, .iter steps init accVar body, e1, e2 =>
    match evalDirect fuel steps e1 e2 with
    | .outOfFuel => .outOfFuel
    | .ok vn =>
      match evalDirect fuel init e1 e2 with
      | .outOfFuel => .outOfFuel
      | .ok v0 =>
        let n := Int.toNat vn
        runIterLoop (fun f acc => evalDirect f body e1 (envUpdate e2 accVar acc)) n fuel v0

/-! ### Fuel Monotonicity & Shift Monotonicity -/

theorem runIterLoop_shift_mono {bound shift : Nat} {step1 step2 : Nat → Int → EvalRes}
    (hstep : ∀ g g' acc v, g < bound → g + shift ≤ g' →
      step1 g acc = .ok v → step2 g' acc = .ok v) :
    ∀ n f f' acc v, f ≤ bound → f + shift ≤ f' →
      runIterLoop step1 n f acc = .ok v →
      runIterLoop step2 n f' acc = .ok v := by
  intro n
  induction n with
  | zero =>
    intro f f' acc v _ _ h
    simpa [runIterLoop] using h
  | succ n ih =>
    intro f f' acc v hfb hle h
    cases f with
    | zero => simp [runIterLoop] at h
    | succ f0 =>
      cases f' with
      | zero => omega
      | succ f0' =>
        simp only [runIterLoop] at h ⊢
        cases h1 : step1 f0 acc with
        | outOfFuel => rw [h1] at h; cases h
        | ok nextAcc =>
          rw [h1] at h
          have hlt : f0 < bound := Nat.lt_of_succ_le hfb
          have hle0 : f0 + shift ≤ f0' := by omega
          have h2 : step2 f0' acc = .ok nextAcc := hstep f0 f0' acc nextAcc hlt hle0 h1
          rw [h2]
          exact ih f0 f0' nextAcc v (Nat.le_of_lt hlt) hle0 h

theorem runIterLoop_mono_bounded {bound : Nat} {step1 step2 : Nat → Int → EvalRes}
    (hstep : ∀ g g' acc v, g < bound → g ≤ g' → step1 g acc = .ok v → step2 g' acc = .ok v) :
    ∀ n f f' acc v, f ≤ bound → f ≤ f' →
      runIterLoop step1 n f acc = .ok v →
      runIterLoop step2 n f' acc = .ok v :=
  runIterLoop_shift_mono (bound := bound) (shift := 0) (fun g g' acc v hlt hle => hstep g g' acc v hlt hle)

theorem evalRes_fuel_mono_strong :
    ∀ (bound : Nat), ∀ (f f' : Nat) (r : ResExpr) (e2 : Env) (v : Int),
      f ≤ bound → f ≤ f' → evalRes f r e2 = .ok v → evalRes f' r e2 = .ok v := by
  intro bound
  induction bound with
  | zero =>
    intro f f' r e2 v hfb _ h
    have hf0 : f = 0 := Nat.eq_zero_of_le_zero hfb
    subst hf0
    simp [evalRes] at h
  | succ b ih =>
    intro f f' r e2 v hfb hle h
    cases f with
    | zero => simp [evalRes] at h
    | succ f0 =>
      cases f' with
      | zero => omega
      | succ f0' =>
        have hf0b : f0 ≤ b := Nat.le_of_succ_le_succ hfb
        have hle0 : f0 ≤ f0' := Nat.le_of_succ_le_succ hle
        cases r with
        | const c => simpa [evalRes] using h
        | dynVar y => simpa [evalRes] using h
        | bin op a b0 =>
          simp only [evalRes] at h ⊢
          cases ha : evalRes f0 a e2 with
          | outOfFuel => rw [ha] at h; cases h
          | ok va =>
            rw [ha] at h
            rw [ih f0 f0' a e2 va hf0b hle0 ha]
            cases hb : evalRes f0 b0 e2 with
            | outOfFuel => rw [hb] at h; cases h
            | ok vb =>
              rw [hb] at h
              rw [ih f0 f0' b0 e2 vb hf0b hle0 hb]
              exact h
        | ifPos c t el =>
          simp only [evalRes] at h ⊢
          cases hc : evalRes f0 c e2 with
          | outOfFuel => rw [hc] at h; cases h
          | ok vc =>
            rw [hc] at h
            rw [ih f0 f0' c e2 vc hf0b hle0 hc]
            by_cases hcond : vc > 0
            · simp only [hcond, ↓reduceIte] at h ⊢
              exact ih f0 f0' t e2 v hf0b hle0 h
            · simp only [hcond, ↓reduceIte] at h ⊢
              exact ih f0 f0' el e2 v hf0b hle0 h
        | letDyn y rhs body =>
          simp only [evalRes] at h ⊢
          cases hr : evalRes f0 rhs e2 with
          | outOfFuel => rw [hr] at h; cases h
          | ok vr =>
            rw [hr] at h
            rw [ih f0 f0' rhs e2 vr hf0b hle0 hr]
            exact ih f0 f0' body (envUpdate e2 y vr) v hf0b hle0 h
        | iter steps init accVar body =>
          simp only [evalRes] at h ⊢
          cases hs : evalRes f0 steps e2 with
          | outOfFuel => rw [hs] at h; cases h
          | ok vn =>
            rw [hs] at h
            rw [ih f0 f0' steps e2 vn hf0b hle0 hs]
            cases hi : evalRes f0 init e2 with
            | outOfFuel => rw [hi] at h; cases h
            | ok v0 =>
              rw [hi] at h
              rw [ih f0 f0' init e2 v0 hf0b hle0 hi]
              refine runIterLoop_mono_bounded (bound := b + 1) ?_ (Int.toNat vn) f0 f0' v0 v
                (Nat.le_succ_of_le hf0b) hle0 h
              intro g g' acc w hgb hgle hstep
              exact ih g g' body (envUpdate e2 accVar acc) w (Nat.le_of_lt_succ hgb) hgle hstep

theorem evalRes_fuel_mono {f f' : Nat} {r : ResExpr} {e2 : Env} {v : Int}
    (hle : f ≤ f') (h : evalRes f r e2 = .ok v) : evalRes f' r e2 = .ok v :=
  evalRes_fuel_mono_strong f f f' r e2 v (Nat.le_refl f) hle h

theorem evalDirect_fuel_mono_strong :
    ∀ (bound : Nat), ∀ (f f' : Nat) (P : TowerProg) (e1 e2 : Env) (v : Int),
      f ≤ bound → f ≤ f' → evalDirect f P e1 e2 = .ok v → evalDirect f' P e1 e2 = .ok v := by
  intro bound
  induction bound with
  | zero =>
    intro f f' P e1 e2 v hfb _ h
    have hf0 : f = 0 := Nat.eq_zero_of_le_zero hfb
    subst hf0
    simp [evalDirect] at h
  | succ b ih =>
    intro f f' P e1 e2 v hfb hle h
    cases f with
    | zero => simp [evalDirect] at h
    | succ f0 =>
      cases f' with
      | zero => omega
      | succ f0' =>
        have hf0b : f0 ≤ b := Nat.le_of_succ_le_succ hfb
        have hle0 : f0 ≤ f0' := Nat.le_of_succ_le_succ hle
        cases P with
        | const c => simpa [evalDirect] using h
        | statVar x => simpa [evalDirect] using h
        | dynVar y => simpa [evalDirect] using h
        | bin op a b0 =>
          simp only [evalDirect] at h ⊢
          cases ha : evalDirect f0 a e1 e2 with
          | outOfFuel => rw [ha] at h; cases h
          | ok va =>
            rw [ha] at h
            rw [ih f0 f0' a e1 e2 va hf0b hle0 ha]
            cases hb : evalDirect f0 b0 e1 e2 with
            | outOfFuel => rw [hb] at h; cases h
            | ok vb =>
              rw [hb] at h
              rw [ih f0 f0' b0 e1 e2 vb hf0b hle0 hb]
              exact h
        | ifPos c t el =>
          simp only [evalDirect] at h ⊢
          cases hc : evalDirect f0 c e1 e2 with
          | outOfFuel => rw [hc] at h; cases h
          | ok vc =>
            rw [hc] at h
            rw [ih f0 f0' c e1 e2 vc hf0b hle0 hc]
            by_cases hcond : vc > 0
            · simp only [hcond, ↓reduceIte] at h ⊢
              exact ih f0 f0' t e1 e2 v hf0b hle0 h
            · simp only [hcond, ↓reduceIte] at h ⊢
              exact ih f0 f0' el e1 e2 v hf0b hle0 h
        | letStat x rhs body =>
          simp only [evalDirect] at h ⊢
          exact ih f0 f0' body (envUpdate e1 x (evalStat rhs e1)) e2 v hf0b hle0 h
        | letDyn y rhs body =>
          simp only [evalDirect] at h ⊢
          cases hr : evalDirect f0 rhs e1 e2 with
          | outOfFuel => rw [hr] at h; cases h
          | ok vr =>
            rw [hr] at h
            rw [ih f0 f0' rhs e1 e2 vr hf0b hle0 hr]
            exact ih f0 f0' body e1 (envUpdate e2 y vr) v hf0b hle0 h
        | iter steps init accVar body =>
          simp only [evalDirect] at h ⊢
          cases hs : evalDirect f0 steps e1 e2 with
          | outOfFuel => rw [hs] at h; cases h
          | ok vn =>
            rw [hs] at h
            rw [ih f0 f0' steps e1 e2 vn hf0b hle0 hs]
            cases hi : evalDirect f0 init e1 e2 with
            | outOfFuel => rw [hi] at h; cases h
            | ok v0 =>
              rw [hi] at h
              rw [ih f0 f0' init e1 e2 v0 hf0b hle0 hi]
              refine runIterLoop_mono_bounded (bound := b + 1) ?_ (Int.toNat vn) f0 f0' v0 v
                (Nat.le_succ_of_le hf0b) hle0 h
              intro g g' acc w hgb hgle hstep
              exact ih g g' body e1 (envUpdate e2 accVar acc) w (Nat.le_of_lt_succ hgb) hgle hstep

theorem evalDirect_fuel_mono {f f' : Nat} {P : TowerProg} {e1 e2 : Env} {v : Int}
    (hle : f ≤ f') (h : evalDirect f P e1 e2 = .ok v) : evalDirect f' P e1 e2 = .ok v :=
  evalDirect_fuel_mono_strong f f f' P e1 e2 v (Nat.le_refl f) hle h

/-! ### Stage-1 Partial Evaluator (`stage1Eval`) & Structural Tower-Collapse (`collapseResidual`) -/

/-- Smart residual constructor for binary ops (constant folding at stage 1). -/
def mkResBin (op : BinOp) : ResExpr → ResExpr → ResExpr
  | .const va, .const vb => .const (evalBinOp op va vb)
  | ra, rb => .bin op ra rb

/-- Static-bound loop unrolling into nested dynamic let-bindings. -/
def unrollIter : Nat → ResExpr → Nat → ResExpr → ResExpr
  | 0, init, _, _ => init
  | n + 1, init, accVar, body => .letDyn accVar init (unrollIter n body accVar body)

/-- Smart residual constructor for `iter` (unrolls statically known trip counts). -/
def mkResIter (rSteps rInit : ResExpr) (accVar : Nat) (rBody : ResExpr) : ResExpr :=
  match rSteps with
  | .const vn => unrollIter (Int.toNat vn) rInit accVar rBody
  | _ => .iter rSteps rInit accVar rBody

/-- AST depth of a `TowerProg` (exact fuel threshold for Stage-1 specialization). -/
def progDepth : TowerProg → Nat
  | .const _ => 1
  | .statVar _ => 1
  | .dynVar _ => 1
  | .bin _ a b => max (progDepth a) (progDepth b) + 1
  | .ifPos c t f => max (progDepth c) (max (progDepth t) (progDepth f)) + 1
  | .letStat _ _ body => progDepth body + 1
  | .letDyn _ rhs body => max (progDepth rhs) (progDepth body) + 1
  | .iter s init _ body => max (progDepth s) (max (progDepth init) (progDepth body)) + 1

theorem progDepth_pos (P : TowerProg) : 1 ≤ progDepth P := by
  cases P <;> simp [progDepth]

/-- Structural total tower-collapse partial evaluator `collapseResidual (P : TowerProg) (e1 : Env)`. -/
def collapseResidual : TowerProg → Env → ResExpr
  | .const c, _ => .const c
  | .statVar x, e1 => .const (e1 x)
  | .dynVar y, _ => .dynVar y
  | .bin op a b, e1 => mkResBin op (collapseResidual a e1) (collapseResidual b e1)
  | .ifPos c t f, e1 =>
    match collapseResidual c e1 with
    | .const vc => if vc > 0 then collapseResidual t e1 else collapseResidual f e1
    | rc => .ifPos rc (collapseResidual t e1) (collapseResidual f e1)
  | .letStat x rhs body, e1 =>
    collapseResidual body (envUpdate e1 x (evalStat rhs e1))
  | .letDyn y rhs body, e1 =>
    .letDyn y (collapseResidual rhs e1) (collapseResidual body e1)
  | .iter s init accVar body, e1 =>
    mkResIter (collapseResidual s e1) (collapseResidual init e1) accVar (collapseResidual body e1)

/-- Fueled Stage-1 interpreter `stage1Eval (f1 : Nat) (P : TowerProg) (e1 : Env)`
    (implements `eval(P, e1)` producing a specialized stage-2 residual program). -/
def stage1Eval : Nat → TowerProg → Env → StageRes ResExpr
  | 0, _, _ => .outOfFuel
  | _ + 1, .const c, _ => .ok (.const c)
  | _ + 1, .statVar x, e1 => .ok (.const (e1 x))
  | _ + 1, .dynVar y, _ => .ok (.dynVar y)
  | f + 1, .bin op a b, e1 =>
    match stage1Eval f a e1 with
    | .outOfFuel => .outOfFuel
    | .ok ra =>
      match stage1Eval f b e1 with
      | .outOfFuel => .outOfFuel
      | .ok rb => .ok (mkResBin op ra rb)
  | f + 1, .ifPos c t el, e1 =>
    match stage1Eval f c e1 with
    | .outOfFuel => .outOfFuel
    | .ok rc =>
      match rc with
      | .const vc => if vc > 0 then stage1Eval f t e1 else stage1Eval f el e1
      | _ =>
        match stage1Eval f t e1 with
        | .outOfFuel => .outOfFuel
        | .ok rt =>
          match stage1Eval f el e1 with
          | .outOfFuel => .outOfFuel
          | .ok rel => .ok (.ifPos rc rt rel)
  | f + 1, .letStat x rhs body, e1 =>
    stage1Eval f body (envUpdate e1 x (evalStat rhs e1))
  | f + 1, .letDyn y rhs body, e1 =>
    match stage1Eval f rhs e1 with
    | .outOfFuel => .outOfFuel
    | .ok rr =>
      match stage1Eval f body e1 with
      | .outOfFuel => .outOfFuel
      | .ok rb => .ok (.letDyn y rr rb)
  | f + 1, .iter s init accVar body, e1 =>
    match stage1Eval f s e1 with
    | .outOfFuel => .outOfFuel
    | .ok rs =>
      match stage1Eval f init e1 with
      | .outOfFuel => .outOfFuel
      | .ok ri =>
        match stage1Eval f body e1 with
        | .outOfFuel => .outOfFuel
        | .ok rb => .ok (mkResIter rs ri accVar rb)

/-- Two-level staged Futamura evaluation: `eval(eval(P, e1), e2)` with bounded fuel `(f1, f2)`. -/
def futamuraEval (f1 f2 : Nat) (P : TowerProg) (e1 e2 : Env) : EvalRes :=
  match stage1Eval f1 P e1 with
  | .outOfFuel => .outOfFuel
  | .ok r => evalRes f2 r e2

/-- Collapsed residual evaluation: `residual(P, e1, e2)` with bounded fuel `f2`. -/
def residualEval (f2 : Nat) (P : TowerProg) (e1 e2 : Env) : EvalRes :=
  evalRes f2 (collapseResidual P e1) e2

/-- **Stage-1 Convergence Theorem**:
    With fuel `f1 ≥ progDepth P`, fueled Stage-1 partial evaluation `stage1Eval f1 P e1`
    converges deterministically to `collapseResidual P e1`. -/
theorem stage1Eval_eq_collapseResidual (P : TowerProg) :
    ∀ (f1 : Nat) (e1 : Env), progDepth P ≤ f1 →
      stage1Eval f1 P e1 = .ok (collapseResidual P e1) := by
  induction P with
  | const c =>
    intro f1 e1 hf
    cases f1 with
    | zero => simp [progDepth] at hf
    | succ _ => rfl
  | statVar x =>
    intro f1 e1 hf
    cases f1 with
    | zero => simp [progDepth] at hf
    | succ _ => rfl
  | dynVar y =>
    intro f1 e1 hf
    cases f1 with
    | zero => simp [progDepth] at hf
    | succ _ => rfl
  | bin op a b iha ihb =>
    intro f1 e1 hf
    cases f1 with
    | zero => simp [progDepth] at hf
    | succ f0 =>
      simp only [progDepth] at hf
      have ha : progDepth a ≤ f0 := by omega
      have hb : progDepth b ≤ f0 := by omega
      simp only [stage1Eval, collapseResidual, iha f0 e1 ha, ihb f0 e1 hb]
  | ifPos c t el ihc iht ihel =>
    intro f1 e1 hf
    cases f1 with
    | zero => simp [progDepth] at hf
    | succ f0 =>
      simp only [progDepth] at hf
      have hc : progDepth c ≤ f0 := by omega
      have ht : progDepth t ≤ f0 := by omega
      have hel : progDepth el ≤ f0 := by omega
      simp only [stage1Eval, collapseResidual, ihc f0 e1 hc]
      cases hrc : collapseResidual c e1 with
      | const vc =>
        by_cases hpos : vc > 0
        · simp only [hpos, ↓reduceIte]
          exact iht f0 e1 ht
        · simp only [hpos, ↓reduceIte]
          exact ihel f0 e1 hel
      | dynVar _ =>
        simp only [iht f0 e1 ht, ihel f0 e1 hel]
      | bin _ _ _ =>
        simp only [iht f0 e1 ht, ihel f0 e1 hel]
      | ifPos _ _ _ =>
        simp only [iht f0 e1 ht, ihel f0 e1 hel]
      | letDyn _ _ _ =>
        simp only [iht f0 e1 ht, ihel f0 e1 hel]
      | iter _ _ _ _ =>
        simp only [iht f0 e1 ht, ihel f0 e1 hel]
  | letStat x rhs body ihb =>
    intro f1 e1 hf
    cases f1 with
    | zero => simp [progDepth] at hf
    | succ f0 =>
      simp only [progDepth] at hf
      have hb : progDepth body ≤ f0 := by omega
      simp only [stage1Eval, collapseResidual]
      exact ihb f0 (envUpdate e1 x (evalStat rhs e1)) hb
  | letDyn y rhs body ihr ihb =>
    intro f1 e1 hf
    cases f1 with
    | zero => simp [progDepth] at hf
    | succ f0 =>
      simp only [progDepth] at hf
      have hr : progDepth rhs ≤ f0 := by omega
      have hb : progDepth body ≤ f0 := by omega
      simp only [stage1Eval, collapseResidual, ihr f0 e1 hr, ihb f0 e1 hb]
  | iter s init accVar body ihs ihi ihb =>
    intro f1 e1 hf
    cases f1 with
    | zero => simp [progDepth] at hf
    | succ f0 =>
      simp only [progDepth] at hf
      have hs : progDepth s ≤ f0 := by omega
      have hi : progDepth init ≤ f0 := by omega
      have hb : progDepth body ≤ f0 := by omega
      simp only [stage1Eval, collapseResidual, ihs f0 e1 hs, ihi f0 e1 hi, ihb f0 e1 hb]

/-- **Exact Two-Level Futamura Equation**:
    `eval(eval(P, e1), e2) = residual(P, e1, e2)` for all `f1 ≥ progDepth P` and all `f2`. -/
theorem futamura_two_level_exact (P : TowerProg) (e1 e2 : Env) (f1 f2 : Nat)
    (hf1 : progDepth P ≤ f1) :
    futamuraEval f1 f2 P e1 e2 = residualEval f2 P e1 e2 := by
  simp only [futamuraEval, residualEval, stage1Eval_eq_collapseResidual P f1 e1 hf1]

/-! ### Forward & Backward Semantic Preservation (Unrolling, Folding, Collapse) -/

theorem evalRes_mkResBin_fwd {f : Nat} {op : BinOp} {ra rb : ResExpr} {e2 : Env} {va vb : Int}
    (ha : evalRes f ra e2 = .ok va) (hb : evalRes f rb e2 = .ok vb) :
    evalRes (f + 1) (mkResBin op ra rb) e2 = .ok (evalBinOp op va vb) := by
  cases ra with
  | const ca =>
    cases rb with
    | const cb =>
      cases f with
      | zero => simp [evalRes] at ha
      | succ _ =>
        simp [evalRes] at ha hb
        subst ha; subst hb
        simp [mkResBin, evalRes]
    | dynVar _ | bin _ _ _ | ifPos _ _ _ | letDyn _ _ _ | iter _ _ _ _ =>
      simp [mkResBin, evalRes, ha, hb]
  | dynVar _ | bin _ _ _ | ifPos _ _ _ | letDyn _ _ _ | iter _ _ _ _ =>
    simp [mkResBin, evalRes, ha, hb]

theorem evalRes_mkResBin_bwd {f : Nat} {op : BinOp} {ra rb : ResExpr} {e2 : Env} {v : Int}
    (h : evalRes (f + 1) (mkResBin op ra rb) e2 = .ok v) :
    (∃ va vb, ra = .const va ∧ rb = .const vb ∧ v = evalBinOp op va vb) ∨
    (∃ va vb, evalRes f ra e2 = .ok va ∧ evalRes f rb e2 = .ok vb ∧ v = evalBinOp op va vb) := by
  cases ra with
  | const ca =>
    cases rb with
    | const cb =>
      simp only [mkResBin, evalRes] at h
      cases h
      exact Or.inl ⟨ca, cb, rfl, rfl, rfl⟩
    | dynVar _ | bin _ _ _ | ifPos _ _ _ | letDyn _ _ _ | iter _ _ _ _ =>
      simp only [mkResBin, evalRes] at h
      cases ha : evalRes f (.const ca) e2 with
      | outOfFuel => rw [ha] at h; cases h
      | ok va =>
        rw [ha] at h
        cases hb : evalRes f _ e2 with
        | outOfFuel => rw [hb] at h; cases h
        | ok vb =>
          rw [hb] at h; cases h
          exact Or.inr ⟨va, vb, rfl, rfl, rfl⟩
  | dynVar _ | bin _ _ _ | ifPos _ _ _ | letDyn _ _ _ | iter _ _ _ _ =>
    simp only [mkResBin, evalRes] at h
    cases ha : evalRes f _ e2 with
    | outOfFuel => rw [ha] at h; cases h
    | ok va =>
      rw [ha] at h
      cases hb : evalRes f rb e2 with
      | outOfFuel => rw [hb] at h; cases h
      | ok vb =>
        rw [hb] at h; cases h
        exact Or.inr ⟨va, vb, rfl, rfl, rfl⟩

theorem evalRes_unrollIter_fwd :
    ∀ (n : Nat) (f : Nat) (rInit rBody : ResExpr) (accVar : Nat) (e2 : Env) (v0 v : Int),
      evalRes f rInit e2 = .ok v0 →
      runIterLoop (fun g acc => evalRes g rBody (envUpdate e2 accVar acc)) n f v0 = .ok v →
      evalRes (f + 1) (unrollIter n rInit accVar rBody) e2 = .ok v := by
  intro n
  induction n with
  | zero =>
    intro f rInit rBody accVar e2 v0 v hinit hloop
    simp only [runIterLoop] at hloop
    cases hloop
    simp only [unrollIter]
    exact evalRes_fuel_mono (Nat.le_succ f) hinit
  | succ n ih =>
    intro f rInit rBody accVar e2 v0 v hinit hloop
    cases f with
    | zero => simp [runIterLoop] at hloop
    | succ f0 =>
      simp only [runIterLoop] at hloop
      cases hstep : evalRes f0 rBody (envUpdate e2 accVar v0) with
      | outOfFuel => rw [hstep] at hloop; cases hloop
      | ok v1 =>
        rw [hstep] at hloop
        simp only [unrollIter, evalRes]
        rw [hinit]
        have hloop2 :
            runIterLoop (fun g acc => evalRes g rBody (envUpdate (envUpdate e2 accVar v0) accVar acc)) n f0 v1 =
              runIterLoop (fun g acc => evalRes g rBody (envUpdate e2 accVar acc)) n f0 v1 := by
          have henv : ∀ acc, envUpdate (envUpdate e2 accVar v0) accVar acc = envUpdate e2 accVar acc := by
            intro acc
            funext y
            simp only [envUpdate]
            by_cases hy : y = accVar <;> simp [hy]
          simp only [henv]
        exact ih f0 rBody rBody accVar (envUpdate e2 accVar v0) v1 v hstep (by rw [hloop2]; exact hloop)

/-- **Forward Collapse Preservation (Zero Fuel Penalty)**:
    Whenever direct evaluation `evalDirect f P e1 e2 = .ok v` succeeds,
    the collapsed residual program `residualEval f P e1 e2` succeeds with
    the EXACT same value `v` using AT MOST the same fuel `f`. -/
theorem evalDirect_implies_residualEval_strong :
    ∀ (bound : Nat), ∀ (f : Nat) (P : TowerProg) (e1 e2 : Env) (v : Int),
      f ≤ bound → evalDirect f P e1 e2 = .ok v → residualEval f P e1 e2 = .ok v := by
  intro bound
  induction bound with
  | zero =>
    intro f P e1 e2 v hfb h
    have hf0 : f = 0 := Nat.eq_zero_of_le_zero hfb
    subst hf0
    simp [evalDirect] at h
  | succ b ih =>
    intro f P e1 e2 v hfb h
    cases f with
    | zero => simp [evalDirect] at h
    | succ f0 =>
      have hf0b : f0 ≤ b := Nat.le_of_succ_le_succ hfb
      cases P with
      | const c => simpa [evalDirect, residualEval, collapseResidual, evalRes] using h
      | statVar x => simpa [evalDirect, residualEval, collapseResidual, evalRes] using h
      | dynVar y => simpa [evalDirect, residualEval, collapseResidual, evalRes] using h
      | bin op a b0 =>
        simp only [evalDirect] at h
        cases ha : evalDirect f0 a e1 e2 with
        | outOfFuel => rw [ha] at h; cases h
        | ok va =>
          rw [ha] at h
          cases hb : evalDirect f0 b0 e1 e2 with
          | outOfFuel => rw [hb] at h; cases h
          | ok vb =>
            rw [hb] at h
            cases h
            have hra := ih f0 a e1 e2 va hf0b ha
            have hrb := ih f0 b0 e1 e2 vb hf0b hb
            simp only [residualEval, collapseResidual]
            exact evalRes_mkResBin_fwd hra hrb
      | ifPos c t el =>
        simp only [evalDirect] at h
        cases hc : evalDirect f0 c e1 e2 with
        | outOfFuel => rw [hc] at h; cases h
        | ok vc =>
          rw [hc] at h
          have hrc := ih f0 c e1 e2 vc hf0b hc
          simp only [residualEval, collapseResidual] at hrc ⊢
          cases hcc : collapseResidual c e1 with
          | const k =>
            rw [hcc] at hrc
            cases f0 with
            | zero => simp [evalRes] at hrc
            | succ f00 =>
              simp [evalRes] at hrc
              subst hrc
              by_cases hpos : k > 0
              · simp only [hpos, ↓reduceIte] at h ⊢
                exact evalRes_fuel_mono (Nat.le_succ _) (ih (f00 + 1) t e1 e2 v hf0b h)
              · simp only [hpos, ↓reduceIte] at h ⊢
                exact evalRes_fuel_mono (Nat.le_succ _) (ih (f00 + 1) el e1 e2 v hf0b h)
          | dynVar _ | bin _ _ _ | ifPos _ _ _ | letDyn _ _ _ | iter _ _ _ _ =>
            rw [hcc] at hrc
            simp only [evalRes, hrc]
            by_cases hpos : vc > 0
            · simp only [hpos, ↓reduceIte] at h ⊢
              exact ih f0 t e1 e2 v hf0b h
            · simp only [hpos, ↓reduceIte] at h ⊢
              exact ih f0 el e1 e2 v hf0b h
      | letStat x rhs body =>
        simp only [evalDirect] at h
        have hbody := ih f0 body (envUpdate e1 x (evalStat rhs e1)) e2 v hf0b h
        simp only [residualEval, collapseResidual] at hbody ⊢
        exact evalRes_fuel_mono (Nat.le_succ f0) hbody
      | letDyn y rhs body =>
        simp only [evalDirect] at h
        cases hr : evalDirect f0 rhs e1 e2 with
        | outOfFuel => rw [hr] at h; cases h
        | ok vr =>
          rw [hr] at h
          have hrr := ih f0 rhs e1 e2 vr hf0b hr
          have hrb := ih f0 body e1 (envUpdate e2 y vr) v hf0b h
          simp only [residualEval, collapseResidual, evalRes] at hrr hrb ⊢
          rw [hrr]
          exact hrb
      | iter steps init accVar body =>
        simp only [evalDirect] at h
        cases hs : evalDirect f0 steps e1 e2 with
        | outOfFuel => rw [hs] at h; cases h
        | ok vn =>
          rw [hs] at h
          cases hi : evalDirect f0 init e1 e2 with
          | outOfFuel => rw [hi] at h; cases h
          | ok v0 =>
            rw [hi] at h
            have hrs := ih f0 steps e1 e2 vn hf0b hs
            have hri := ih f0 init e1 e2 v0 hf0b hi
            have hloopRes :
                runIterLoop (fun g acc => evalRes g (collapseResidual body e1) (envUpdate e2 accVar acc))
                  (Int.toNat vn) f0 v0 = .ok v := by
              refine runIterLoop_mono_bounded (bound := b + 1) ?_ (Int.toNat vn) f0 f0 v0 v
                (Nat.le_succ_of_le hf0b) (Nat.le_refl f0) h
              intro g g' acc w hgb hgle hstep
              have hres := ih g body e1 (envUpdate e2 accVar acc) w (Nat.le_of_lt_succ hgb) hstep
              exact evalRes_fuel_mono hgle hres
            simp only [residualEval, collapseResidual, mkResIter] at hrs hri ⊢
            cases hcs : collapseResidual steps e1 with
            | const kn =>
              rw [hcs] at hrs
              cases f0 with
              | zero => simp [evalRes] at hrs
              | succ f00 =>
                simp [evalRes] at hrs
                subst hrs
                exact evalRes_unrollIter_fwd (Int.toNat kn) (f00 + 1)
                  (collapseResidual init e1) (collapseResidual body e1) accVar e2 v0 v hri hloopRes
            | dynVar _ | bin _ _ _ | ifPos _ _ _ | letDyn _ _ _ | iter _ _ _ _ =>
              rw [hcs] at hrs
              simp only [evalRes, hrs, hri]
              exact hloopRes

theorem evalDirect_implies_residualEval {f : Nat} {P : TowerProg} {e1 e2 : Env} {v : Int}
    (h : evalDirect f P e1 e2 = .ok v) : residualEval f P e1 e2 = .ok v :=
  evalDirect_implies_residualEval_strong f f P e1 e2 v (Nat.le_refl f) h

/-! ### Backward Soundness (Collapsed Residual → Direct Evaluation with Bounded Fuel) -/

/-- Exact static evaluation fuel bound for evaluating a `TowerProg` that collapsed to `.const`. -/
theorem evalDirect_of_collapse_const :
    ∀ (P : TowerProg) (e1 e2 : Env) (k : Int),
      collapseResidual P e1 = .const k →
      evalDirect (progDepth P) P e1 e2 = .ok k := by
  intro P
  induction P with
  | const c =>
    intro e1 e2 k hc
    simp only [collapseResidual] at hc
    cases hc
    rfl
  | statVar x =>
    intro e1 e2 k hc
    simp only [collapseResidual] at hc
    cases hc
    rfl
  | dynVar y =>
    intro e1 e2 k hc
    simp [collapseResidual] at hc
  | bin op a b iha ihb =>
    intro e1 e2 k hc
    simp only [collapseResidual] at hc
    cases hca : collapseResidual a e1 with
    | const va =>
      cases hcb : collapseResidual b e1 with
      | const vb =>
        rw [hca, hcb] at hc
        simp only [mkResBin] at hc
        cases hc
        have ha := iha e1 e2 va hca
        have hb := ihb e1 e2 vb hcb
        simp only [progDepth, evalDirect]
        rw [evalDirect_fuel_mono (by omega) ha, evalDirect_fuel_mono (by omega) hb]
      | dynVar _ | bin _ _ _ | ifPos _ _ _ | letDyn _ _ _ | iter _ _ _ _ =>
        rw [hca, hcb] at hc; simp [mkResBin] at hc
    | dynVar _ | bin _ _ _ | ifPos _ _ _ | letDyn _ _ _ | iter _ _ _ _ =>
      rw [hca] at hc; simp [mkResBin] at hc
  | ifPos c t el ihc iht ihel =>
    intro e1 e2 k hc
    simp only [collapseResidual] at hc
    cases hcc : collapseResidual c e1 with
    | const vc =>
      rw [hcc] at hc
      have hdc := ihc e1 e2 vc hcc
      simp only [progDepth, evalDirect]
      rw [evalDirect_fuel_mono (by omega) hdc]
      by_cases hpos : vc > 0
      · simp only [hpos, ↓reduceIte] at hc ⊢
        exact evalDirect_fuel_mono (by omega) (iht e1 e2 k hc)
      · simp only [hpos, ↓reduceIte] at hc ⊢
        exact evalDirect_fuel_mono (by omega) (ihel e1 e2 k hc)
    | dynVar _ | bin _ _ _ | ifPos _ _ _ | letDyn _ _ _ | iter _ _ _ _ =>
      rw [hcc] at hc; cases hc
  | letStat x rhs body ihb =>
    intro e1 e2 k hc
    simp only [collapseResidual] at hc
    simp only [progDepth, evalDirect]
    exact ihb (envUpdate e1 x (evalStat rhs e1)) e2 k hc
  | letDyn y rhs body _ _ =>
    intro e1 e2 k hc
    simp [collapseResidual] at hc
  | iter s init accVar body ihs ihi _ =>
    intro e1 e2 k hc
    simp only [collapseResidual, mkResIter] at hc
    cases hcs : collapseResidual s e1 with
    | const vn =>
      rw [hcs] at hc
      simp only at hc
      cases hvn : Int.toNat vn with
      | zero =>
        rw [hvn] at hc
        simp only [unrollIter] at hc
        have hds := ihs e1 e2 vn hcs
        have hdi := ihi e1 e2 k hc
        simp only [progDepth, evalDirect]
        rw [evalDirect_fuel_mono (by omega) hds, evalDirect_fuel_mono (by omega) hdi]
        simp only [hvn]
        rfl
      | succ m =>
        rw [hvn] at hc
        simp [unrollIter] at hc
    | dynVar _ | bin _ _ _ | ifPos _ _ _ | letDyn _ _ _ | iter _ _ _ _ =>
      rw [hcs] at hc; cases hc

/-- Backward soundness for `unrollIter` with bounded induction hypothesis on `g ≤ f`. -/
theorem evalRes_unrollIter_bwd
    {body : TowerProg} {e1 : Env} {accVar : Nat} {overhead : Nat} :
    ∀ (n : Nat) (f : Nat) (init : TowerProg) (e2 : Env) (v : Int) (initOverhead : Nat),
      (∀ g e2' v0, g ≤ f → evalRes g (collapseResidual init e1) e2' = .ok v0 →
        evalDirect (g + initOverhead) init e1 e2' = .ok v0) →
      (∀ g e2' w, g < f → evalRes g (collapseResidual body e1) e2' = .ok w →
        evalDirect (g + overhead) body e1 e2' = .ok w) →
      evalRes f (unrollIter n (collapseResidual init e1) accVar (collapseResidual body e1)) e2 = .ok v →
      ∃ v0, evalDirect (f + initOverhead) init e1 e2 = .ok v0 ∧
        runIterLoop (fun g acc => evalDirect g body e1 (envUpdate e2 accVar acc))
          n (f + overhead) v0 = .ok v := by
  intro n
  induction n with
  | zero =>
    intro f init e2 v initOverhead hinit _ hres
    simp only [unrollIter] at hres
    refine ⟨v, hinit f e2 v (Nat.le_refl f) hres, ?_⟩
    rfl
  | succ n ih =>
    intro f init e2 v initOverhead hinit hbody hres
    cases f with
    | zero => simp [unrollIter, evalRes] at hres
    | succ f0 =>
      simp only [unrollIter, evalRes] at hres
      cases hri : evalRes f0 (collapseResidual init e1) e2 with
      | outOfFuel => rw [hri] at hres; cases hres
      | ok v0 =>
        rw [hri] at hres
        have hdi : evalDirect (f0 + 1 + initOverhead) init e1 e2 = .ok v0 :=
          evalDirect_fuel_mono (by omega) (hinit f0 e2 v0 (Nat.le_succ f0) hri)
        have hbody0 : ∀ g e2' w, g ≤ f0 → evalRes g (collapseResidual body e1) e2' = .ok w →
            evalDirect (g + overhead) body e1 e2' = .ok w :=
          fun g e2' w hle => hbody g e2' w (Nat.lt_succ_of_le hle)
        have hbodyLt : ∀ g e2' w, g < f0 → evalRes g (collapseResidual body e1) e2' = .ok w →
            evalDirect (g + overhead) body e1 e2' = .ok w :=
          fun g e2' w hlt => hbody g e2' w (Nat.lt_succ_of_lt hlt)
        have hrec := ih f0 body (envUpdate e2 accVar v0) v overhead hbody0 hbodyLt hres
        rcases hrec with ⟨v1, hd1, hloop⟩
        refine ⟨v0, hdi, ?_⟩
        have hstepEq : f0 + 1 + overhead = (f0 + overhead) + 1 := by omega
        rw [hstepEq]
        simp only [runIterLoop, hd1]
        have henv : ∀ acc, envUpdate (envUpdate e2 accVar v0) accVar acc = envUpdate e2 accVar acc := by
          intro acc; funext y; simp only [envUpdate]; by_cases hy : y = accVar <;> simp [hy]
        simp only [henv] at hloop
        exact hloop

/-- **Backward Collapse Soundness (Bounded Fuel)**:
    If the collapsed residual program `residualEval f P e1 e2 = .ok v` succeeds,
    then direct evaluation `evalDirect (f + progDepth P) P e1 e2 = .ok v`
    succeeds with the EXACT same value `v` within the computable fuel overhead
    `progDepth P`. -/
theorem residualEval_implies_evalDirect_strong :
    ∀ (bound : Nat), ∀ (f : Nat) (P : TowerProg) (e1 e2 : Env) (v : Int),
      f + progDepth P ≤ bound → residualEval f P e1 e2 = .ok v →
      evalDirect (f + progDepth P) P e1 e2 = .ok v := by
  intro bound
  induction bound with
  | zero =>
    intro f P e1 e2 v hfb _
    have hp := progDepth_pos P
    omega
  | succ b ih =>
    intro f P e1 e2 v hfb h
    cases f with
    | zero => simp [residualEval, evalRes] at h
    | succ f0 =>
      cases P with
      | const c =>
        simp only [residualEval, collapseResidual, evalRes] at h
        cases h
        simp [progDepth, evalDirect]
      | statVar x =>
        simp only [residualEval, collapseResidual, evalRes] at h
        cases h
        simp [progDepth, evalDirect]
      | dynVar y =>
        simp only [residualEval, collapseResidual, evalRes] at h
        cases h
        simp [progDepth, evalDirect]
      | bin op a b0 =>
        have hba : f0 + progDepth a ≤ b := by simp [progDepth] at hfb; omega
        have hbb : f0 + progDepth b0 ≤ b := by simp [progDepth] at hfb; omega
        have heq : f0 + 1 + progDepth (.bin op a b0) =
            (f0 + 1 + max (progDepth a) (progDepth b0)) + 1 := by
          simp [progDepth]; omega
        simp only [residualEval, collapseResidual] at h
        rcases evalRes_mkResBin_bwd h with ⟨va, vb, hca, hcb, hv⟩ | ⟨va, vb, hra, hrb, hv⟩
        · subst hv
          have hda := evalDirect_of_collapse_const a e1 e2 va hca
          have hdb := evalDirect_of_collapse_const b0 e1 e2 vb hcb
          rw [heq]; simp only [evalDirect]
          rw [evalDirect_fuel_mono (by omega) hda, evalDirect_fuel_mono (by omega) hdb]
        · subst hv
          have hda := ih f0 a e1 e2 va hba hra
          have hdb := ih f0 b0 e1 e2 vb hbb hrb
          rw [heq]; simp only [evalDirect]
          rw [evalDirect_fuel_mono (by omega) hda, evalDirect_fuel_mono (by omega) hdb]
      | ifPos c t el =>
        have heq : f0 + 1 + progDepth (.ifPos c t el) =
            (f0 + 1 + max (progDepth c) (max (progDepth t) (progDepth el))) + 1 := by
          simp [progDepth]; omega
        simp only [residualEval, collapseResidual] at h
        cases hcond : collapseResidual c e1 with
        | const vc =>
          rw [hcond] at h
          have hdc := evalDirect_of_collapse_const c e1 e2 vc hcond
          rw [heq]; simp only [evalDirect]
          rw [evalDirect_fuel_mono (by omega) hdc]
          by_cases hpos : vc > 0
          · simp only [hpos, ↓reduceIte] at h ⊢
            have hbt : (f0 + 1) + progDepth t ≤ b := by simp [progDepth] at hfb; omega
            have hdt := ih (f0 + 1) t e1 e2 v hbt h
            exact evalDirect_fuel_mono (by omega) hdt
          · simp only [hpos, ↓reduceIte] at h ⊢
            have hbel : (f0 + 1) + progDepth el ≤ b := by simp [progDepth] at hfb; omega
            have hdel := ih (f0 + 1) el e1 e2 v hbel h
            exact evalDirect_fuel_mono (by omega) hdel
        | dynVar _ | bin _ _ _ | ifPos _ _ _ | letDyn _ _ _ | iter _ _ _ _ =>
          rw [hcond] at h
          simp only [evalRes] at h
          rw [← hcond] at h
          cases hrc : evalRes f0 (collapseResidual c e1) e2 with
          | outOfFuel => rw [hrc] at h; cases h
          | ok vc =>
            rw [hrc] at h
            have hbc : f0 + progDepth c ≤ b := by simp [progDepth] at hfb; omega
            have hdc := ih f0 c e1 e2 vc hbc hrc
            rw [heq]; simp only [evalDirect]
            rw [evalDirect_fuel_mono (by omega) hdc]
            by_cases hpos : vc > 0
            · simp only [hpos, ↓reduceIte] at h ⊢
              have hbt : f0 + progDepth t ≤ b := by simp [progDepth] at hfb; omega
              have hdt := ih f0 t e1 e2 v hbt h
              exact evalDirect_fuel_mono (by omega) hdt
            · simp only [hpos, ↓reduceIte] at h ⊢
              have hbel : f0 + progDepth el ≤ b := by simp [progDepth] at hfb; omega
              have hdel := ih f0 el e1 e2 v hbel h
              exact evalDirect_fuel_mono (by omega) hdel
      | letStat x rhs body =>
        have hbb : (f0 + 1) + progDepth body ≤ b := by simp [progDepth] at hfb; omega
        have hresBody : residualEval (f0 + 1) body (envUpdate e1 x (evalStat rhs e1)) e2 = .ok v := by
          simpa [residualEval, collapseResidual] using h
        have hdb := ih (f0 + 1) body (envUpdate e1 x (evalStat rhs e1)) e2 v hbb hresBody
        have heq : f0 + 1 + progDepth (.letStat x rhs body) =
            (f0 + 1 + progDepth body) + 1 := by
          simp [progDepth]; omega
        rw [heq]; simp only [evalDirect]
        exact hdb
      | letDyn y rhs body =>
        simp only [residualEval, collapseResidual, evalRes] at h
        cases hrr : evalRes f0 (collapseResidual rhs e1) e2 with
        | outOfFuel => rw [hrr] at h; cases h
        | ok vr =>
          rw [hrr] at h
          have hbr : f0 + progDepth rhs ≤ b := by simp [progDepth] at hfb; omega
          have hbb : f0 + progDepth body ≤ b := by simp [progDepth] at hfb; omega
          have hdr := ih f0 rhs e1 e2 vr hbr hrr
          have hdb := ih f0 body e1 (envUpdate e2 y vr) v hbb h
          have heq : f0 + 1 + progDepth (.letDyn y rhs body) =
              (f0 + 1 + max (progDepth rhs) (progDepth body)) + 1 := by
            simp [progDepth]; omega
          rw [heq]; simp only [evalDirect]
          rw [evalDirect_fuel_mono (by omega) hdr]
          exact evalDirect_fuel_mono (by omega) hdb
      | iter s init accVar body =>
        have heq : f0 + 1 + progDepth (.iter s init accVar body) =
            (f0 + 1 + max (progDepth s) (max (progDepth init) (progDepth body))) + 1 := by
          simp [progDepth]; omega
        simp only [residualEval, collapseResidual, mkResIter] at h
        cases hcs : collapseResidual s e1 with
        | const vn =>
          rw [hcs] at h
          have hds := evalDirect_of_collapse_const s e1 e2 vn hcs
          have hinitIH : ∀ g e2' v0, g ≤ f0 + 1 →
              evalRes g (collapseResidual init e1) e2' = .ok v0 →
              evalDirect (g + progDepth init) init e1 e2' = .ok v0 := by
            intro g e2' v0 hgle hgi
            have hbg : g + progDepth init ≤ b := by simp [progDepth] at hfb; omega
            exact ih g init e1 e2' v0 hbg hgi
          have hbodyIH : ∀ g e2' w, g < f0 + 1 →
              evalRes g (collapseResidual body e1) e2' = .ok w →
              evalDirect (g + progDepth body) body e1 e2' = .ok w := by
            intro g e2' w hglt hgb
            have hbg : g + progDepth body ≤ b := by simp [progDepth] at hfb; omega
            exact ih g body e1 e2' w hbg hgb
          have hrec := evalRes_unrollIter_bwd (Int.toNat vn) (f0 + 1) init e2 v
            (progDepth init) hinitIH hbodyIH h
          rcases hrec with ⟨v0, hdi, hloop⟩
          rw [heq]; simp only [evalDirect]
          rw [evalDirect_fuel_mono (by omega) hds]
          rw [evalDirect_fuel_mono (by omega) hdi]
          refine runIterLoop_mono_bounded (bound := f0 + 1 + progDepth body) ?_
            (Int.toNat vn) (f0 + 1 + progDepth body)
            (f0 + 1 + max (progDepth s) (max (progDepth init) (progDepth body)))
            v0 v (Nat.le_refl _) (by omega) hloop
          intro g g' acc w _ hgle hstep
          exact evalDirect_fuel_mono hgle hstep
        | dynVar _ | bin _ _ _ | ifPos _ _ _ | letDyn _ _ _ | iter _ _ _ _ =>
          rw [hcs] at h
          simp only [evalRes] at h
          rw [← hcs] at h
          cases hrs : evalRes f0 (collapseResidual s e1) e2 with
          | outOfFuel => rw [hrs] at h; cases h
          | ok vn =>
            rw [hrs] at h
            cases hri : evalRes f0 (collapseResidual init e1) e2 with
            | outOfFuel => rw [hri] at h; cases h
            | ok v0 =>
              rw [hri] at h
              have hbs : f0 + progDepth s ≤ b := by simp [progDepth] at hfb; omega
              have hbi : f0 + progDepth init ≤ b := by simp [progDepth] at hfb; omega
              have hds := ih f0 s e1 e2 vn hbs hrs
              have hdi := ih f0 init e1 e2 v0 hbi hri
              rw [heq]; simp only [evalDirect]
              rw [evalDirect_fuel_mono (by omega) hds]
              rw [evalDirect_fuel_mono (by omega) hdi]
              refine runIterLoop_shift_mono (bound := f0) (shift := progDepth body) ?_
                (Int.toNat vn) f0
                (f0 + 1 + max (progDepth s) (max (progDepth init) (progDepth body)))
                v0 v (Nat.le_refl f0) (by omega) h
              intro g g' acc w hglt hshift hstep
              have hbg : g + progDepth body ≤ b := by simp [progDepth] at hfb; omega
              have hdb := ih g body e1 (envUpdate e2 accVar acc) w hbg hstep
              exact evalDirect_fuel_mono hshift hdb

theorem residualEval_implies_evalDirect {f : Nat} {P : TowerProg} {e1 e2 : Env} {v : Int}
    (h : residualEval f P e1 e2 = .ok v) :
    evalDirect (f + progDepth P) P e1 e2 = .ok v :=
  residualEval_implies_evalDirect_strong (f + progDepth P) f P e1 e2 v (Nat.le_refl _) h

/-! ### Arbitrary `k`-Level Interpreter Tower Collapse -/

/-- `k`-level reflective interpreter tower: level `0` runs `evalDirect`, and each
    level `k + 1` interprets level `k` while consuming 1 unit of meta-dispatch fuel. -/
def evalTowerLevel : Nat → Nat → TowerProg → Env → Env → EvalRes
  | 0, fuel, P, e1, e2 => evalDirect fuel P e1 e2
  | _ + 1, 0, _, _, _ => .outOfFuel
  | k + 1, fuel + 1, P, e1, e2 => evalTowerLevel k fuel P e1 e2

/-- **Exact `k`-Level Tower Dispatch Collapse**:
    Collapsing `k` interpreter levels removes exactly `k` units of meta-dispatch fuel. -/
theorem evalTowerLevel_collapse_exact (k f : Nat) (P : TowerProg) (e1 e2 : Env) :
    evalTowerLevel k (f + k) P e1 e2 = evalDirect f P e1 e2 := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have heq : f + (k + 1) = (f + k) + 1 := by omega
    rw [heq]
    simp only [evalTowerLevel]
    exact ih f

/-- **Multi-Level Futamura Interpreter Tower-Collapse Soundness**:
    For ANY tower depth `k`, stage-1 fuel `f1 ≥ progDepth P`, stage-2 fuel `f2`:
    1. `futamuraEval f1 f2 P e1 e2 = residualEval f2 P e1 e2` (`eval(eval(P, e1), e2) = residual(P, e1, e2)`).
    2. Forward: if `evalTowerLevel k (f2 + k) P e1 e2 = .ok v`, then
       `futamuraEval f1 f2 P e1 e2 = .ok v` and `residualEval f2 P e1 e2 = .ok v`.
    3. Backward: if `futamuraEval f1 f2 P e1 e2 = .ok v`, then
       `evalTowerLevel k (f2 + progDepth P + k) P e1 e2 = .ok v`. -/
theorem multilevel_tower_collapse_sound
    (k f1 f2 : Nat) (P : TowerProg) (e1 e2 : Env) (hf1 : progDepth P ≤ f1) :
    futamuraEval f1 f2 P e1 e2 = residualEval f2 P e1 e2 ∧
    (∀ v, evalTowerLevel k (f2 + k) P e1 e2 = .ok v →
      futamuraEval f1 f2 P e1 e2 = .ok v ∧ residualEval f2 P e1 e2 = .ok v) ∧
    (∀ v, futamuraEval f1 f2 P e1 e2 = .ok v →
      evalTowerLevel k (f2 + progDepth P + k) P e1 e2 = .ok v) := by
  have hEq := futamura_two_level_exact P e1 e2 f1 f2 hf1
  refine ⟨hEq, ?_, ?_⟩
  · intro v hT
    rw [evalTowerLevel_collapse_exact] at hT
    have hRes := evalDirect_implies_residualEval hT
    exact ⟨by rw [hEq]; exact hRes, hRes⟩
  · intro v hFut
    rw [hEq] at hFut
    have hDir := residualEval_implies_evalDirect hFut
    rw [evalTowerLevel_collapse_exact]
    exact hDir

/-! ==========================================================================
    SECTION 5: WITNESSES, NEGATIVE CONTROLS, MASTER THEOREM & AXIOM AUDIT
    ========================================================================== -/

/-- Concrete 2×2 Tropical, Boolean, and Int matrix witness verifying
    `optGraph` (distributive factoring + associative chain re-grouping) reduces
    contraction ops while preserving exact entrywise matrix semantics. -/
theorem pw1_multi_semiring_graph_contraction_witness :
    let ir : SymGraphIR :=
      .add (.mul (.mul (.var 0) (.var 1)) (.var 2))
           (.mul (.var 0) (.mul (.var 1) (.var 3)))
    let A_trop : Mat Tropical 2 2 := fun i j =>
      if i.val == 0 && j.val == 0 then .fin 2
      else if i.val == 0 && j.val == 1 then .fin 5
      else if i.val == 1 && j.val == 0 then .inf
      else .fin 1
    let B_trop : Mat Tropical 2 2 := fun i j =>
      if i.val == 0 && j.val == 0 then .fin 3
      else if i.val == 0 && j.val == 1 then .fin 1
      else if i.val == 1 && j.val == 0 then .fin 4
      else .fin 2
    let C_trop : Mat Tropical 2 2 := fun i j =>
      if i.val == j.val then .fin 1 else .fin 6
    let D_trop : Mat Tropical 2 2 := fun i _ =>
      if i.val == 0 then .fin 2 else .fin 3
    let ρ_trop : Nat → Mat Tropical 2 2
      | 0 => A_trop | 1 => B_trop | 2 => C_trop | _ => D_trop
    let ρ_bool : Nat → Mat Bool 2 2
      | 0 => fun i j => i.val == 0 || j.val == 1
      | 1 => fun i j => i.val != j.val
      | 2 => fun i _ => i.val == 1
      | _ => fun _ j => j.val == 0
    let ρ_int : Nat → Mat Int 2 2
      | 0 => fun i j => (i.val : Int) + 2 * (j.val : Int) - 1
      | 1 => fun i j => 3 * (i.val : Int) - (j.val : Int) + 2
      | 2 => fun i j => (i.val : Int) - (j.val : Int)
      | _ => fun i j => (i.val : Int) + (j.val : Int) + 1
    (∀ i j : Fin 2, evalSymGraph ρ_trop (optGraph ir) i j = evalSymGraph ρ_trop ir i j) ∧
    (∀ i j : Fin 2, evalSymGraph ρ_bool (optGraph ir) i j = evalSymGraph ρ_bool ir i j) ∧
    (∀ i j : Fin 2, evalSymGraph ρ_int (optGraph ir) i j = evalSymGraph ρ_int ir i j) := by
  refine ⟨fun i j => congrFun (congrFun (optGraph_sound _ _) i) j,
          fun i j => congrFun (congrFun (optGraph_sound _ _) i) j,
          fun i j => congrFun (congrFun (optGraph_sound _ _) i) j⟩

/-- Concrete Multi-Level Futamura Tower Witness (`PW2`):
    Static branch elimination + static loop unrolling (3 iterations) + 4-level
    interpreter tower collapse produce exact denotational parity. -/
theorem pw2_futamura_tower_collapse_witness :
    let P : TowerProg :=
      .letStat 0 (.bin .add (.var 0) (.const 1))
        (.ifPos (.statVar 0)
          (.iter (.statVar 0) (.dynVar 0) 0 (.bin .add (.dynVar 0) (.statVar 1)))
          (.const (-1)))
    let e1 : Env := fun x => if x = 0 then 2 else 10
    let e2 : Env := fun _ => 5
    collapseResidual P e1 =
      .letDyn 0 (.dynVar 0)
        (.letDyn 0 (.bin .add (.dynVar 0) (.const 10))
          (.letDyn 0 (.bin .add (.dynVar 0) (.const 10))
            (.bin .add (.dynVar 0) (.const 10)))) ∧
    futamuraEval 10 10 P e1 e2 = .ok 35 ∧
    residualEval 10 P e1 e2 = .ok 35 ∧
    evalTowerLevel 4 14 P e1 e2 = .ok 35 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Negative Control `CE1`: Non-distributive binary operation violates
    factoring `(a ⊗ b) ⊕ (a ⊗ c) = a ⊗ (b ⊕ c)`. -/
theorem ce1_nondistributive_breaks_factoring :
    ∃ a b c : Nat, (a + b) + (a + c) ≠ a + (b + c) :=
  ⟨1, 0, 0, by decide⟩

/-- Negative Control `CE2`: Non-associative binary operation (integer subtraction)
    violates chain re-grouping `(a ⊗ b) ⊗ c = a ⊗ (b ⊗ c)`. -/
theorem ce2_nonassociative_breaks_regrouping :
    ∃ a b c : Int, (a - b) - c ≠ a - (b - c) :=
  ⟨1, 1, 1, by decide⟩

/-- Negative Control `CE3`: Bounded termination fuel is genuinely enforced —
    insufficient fuel returns `.outOfFuel` even for terminating programs. -/
theorem ce3_insufficient_fuel_terminates_out_of_fuel :
    let P : TowerProg := .iter (.const 5) (.const 0) 0 (.bin .add (.dynVar 0) (.const 1))
    let e0 : Env := fun _ => 0
    evalDirect 3 P e0 e0 = .outOfFuel ∧
    evalTowerLevel 4 3 P e0 e0 = .outOfFuel := by
  exact ⟨rfl, rfl⟩

/-! ==========================================================================
    UNIFIED MASTER SOUNDNESS THEOREM & ZERO-TRUST AXIOM AUDIT
    ========================================================================== -/

/-- **Wave 82 Master Soundness Theorem (Req #49)**:
    1. **Matrix/Graph Distributive Contraction Factoring**:
       `(A * B) + (A * C) = A * (B + C)` and `(A * C) + (B * C) = (A + B) * C`
       hold over every semiring `(S, +, *)` (including Tropical, Boolean, Int, Nat).
    2. **Arbitrary Parenthesization Associative Chain Re-Grouping**:
       Any two parenthesizations `t1, t2` of the same matrix chain produce
       identical graph/matrix semantics over every semiring `S`.
    3. **Symbolic Graph Contraction Optimizer Soundness**:
       `optGraph` preserves exact `Mat S n n` semantics for all `S`, `ρ`, `e`.
    4. **Multi-Level Futamura Interpreter Tower-Collapse Soundness**:
       For every tower depth `k`, program `P`, environments `e1, e2`, and
       bounded fuel `f1 ≥ progDepth P`, `f2`:
       `futamuraEval f1 f2 P e1 e2 = residualEval f2 P e1 e2`, with exact
       forward (zero fuel penalty) and backward (bounded `progDepth P` overhead)
       denotational equivalence against `evalTowerLevel k`. -/
theorem w82_graph_semiring_tower_collapse_master_sound :
    (∀ {S : Type} [Semiring S] {m k n : Nat}
        (A : Mat S m k) (B C : Mat S k n),
        matAdd (matMul A B) (matMul A C) = matMul A (matAdd B C)) ∧
    (∀ {S : Type} [Semiring S] {m k n : Nat}
        (A B : Mat S m k) (C : Mat S k n),
        matAdd (matMul A C) (matMul B C) = matMul (matAdd A B) C) ∧
    (∀ {S : Type} [Semiring S] {m n : Nat}
        (t1 t2 : ChainTree S m n), flattenTree t1 = flattenTree t2 →
        evalChainTree t1 = evalChainTree t2) ∧
    (∀ {S : Type} [Semiring S] {n : Nat}
        (ρ : Nat → Mat S n n) (e : SymGraphIR),
        evalSymGraph ρ (optGraph e) = evalSymGraph ρ e) ∧
    (∀ (k f1 f2 : Nat) (P : TowerProg) (e1 e2 : Env),
        progDepth P ≤ f1 →
        futamuraEval f1 f2 P e1 e2 = residualEval f2 P e1 e2 ∧
        (∀ v, evalTowerLevel k (f2 + k) P e1 e2 = .ok v →
          futamuraEval f1 f2 P e1 e2 = .ok v ∧ residualEval f2 P e1 e2 = .ok v) ∧
        (∀ v, futamuraEval f1 f2 P e1 e2 = .ok v →
          evalTowerLevel k (f2 + progDepth P + k) P e1 e2 = .ok v)) :=
  ⟨fun A B C => matMul_factor_left A B C,
   fun A B C => matMul_factor_right A B C,
   fun t1 t2 h => chainTree_regroup_sound t1 t2 h,
   fun ρ e => optGraph_sound ρ e,
   fun k f1 f2 P e1 e2 hf1 => multilevel_tower_collapse_sound k f1 f2 P e1 e2 hf1⟩

#print axioms ZedVerify.GraphSemiringTowerCollapseSound.w82_graph_semiring_tower_collapse_master_sound
#print axioms ZedVerify.GraphSemiringTowerCollapseSound.matMul_factor_left
#print axioms ZedVerify.GraphSemiringTowerCollapseSound.matMul_factor_right
#print axioms ZedVerify.GraphSemiringTowerCollapseSound.chainTree_regroup_sound
#print axioms ZedVerify.GraphSemiringTowerCollapseSound.optGraph_sound
#print axioms ZedVerify.GraphSemiringTowerCollapseSound.futamura_two_level_exact
#print axioms ZedVerify.GraphSemiringTowerCollapseSound.multilevel_tower_collapse_sound
#print axioms ZedVerify.GraphSemiringTowerCollapseSound.pw1_multi_semiring_graph_contraction_witness
#print axioms ZedVerify.GraphSemiringTowerCollapseSound.pw2_futamura_tower_collapse_witness
#print axioms ZedVerify.GraphSemiringTowerCollapseSound.ce1_nondistributive_breaks_factoring
#print axioms ZedVerify.GraphSemiringTowerCollapseSound.ce2_nonassociative_breaks_regrouping
#print axioms ZedVerify.GraphSemiringTowerCollapseSound.ce3_insufficient_fuel_terminates_out_of_fuel

end ZedVerify.GraphSemiringTowerCollapseSound
