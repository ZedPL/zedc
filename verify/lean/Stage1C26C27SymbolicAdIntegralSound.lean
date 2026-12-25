/-
  Wave 51 — Stage 1 C26 & C27 Exact Symbolic AD & Symbolic Polynomial Integration Soundness Proofs
  (`w51_lean_stage1c26c27symbolicadintegralsound`).

  Models and machine-checks CLAUDE_AUDIT C26 & C27 (`zed/selfhost/stage1_driver/lower_ad_sym.zed`,
  `lower_ad_sym_diff.zed`, `lower_ad_sym_int.zed`, and `zed/selfhost/opt/symbolic/integral.zed`):
  1. Exact Rational Field Arithmetic (`RatQ`) with strictly positive denominators by construction,
     ring/field congruence laws, exact division by `(k + 1 : Nat)`, and comparison invariance.
  2. Exact Dual-Number Algebra (`DualQ`) for Forward-Mode JVP (`evalDual`):
     - Primal preservation, exact power rule for arbitrary degree `k : Nat`, tangent linearity,
       and equivalence with symbolic differentiation (`evalDual.tan ≈ evalRat (symDiff e var) * dx`).
  3. Exact Reverse-Mode VJP (`evalVjp`), Forward-Reverse Adjoint Duality, Symbolic Chain Rule
     (`d/dx [f(g(x))] = f'(g(x)) * g'(x)`), Piecewise `if` Branch Preservation, and Negative Control
     proving non-zero drift of central finite differences vs zero drift of symbolic/dual AD (C26).
  4. Degree-Unbounded Exact Rational Polynomial Antiderivatives (`RatPoly`, `integratePoly`,
     `diffPoly`, `polyToExpr`):
     - Exact Fundamental Theorem of Calculus `diffPoly (integratePoly p) ≈ p` for arbitrary degree,
       reification soundness `symDiff (polyToExpr (integratePoly p) var) ≈ p`, zero-at-origin
       normalization, linearity, and integer-carrier divisibility fail-closed gate (`#notInCarrier`).
  5. Extended Symbolic Integrands (`ExtExpr`, `extractPoly`, `symIntegrateExt`) & Fail-Closed
     `#noClosedForm` Gate (C27):
     - Exact soundness for extracted polynomials and elementary `exp`/`sin`/`cos` primitives,
       and fail-closed `#noClosedForm` refusal on non-elementary Liouville forms (`exp(x^2)`,
       `sin(x)/x`, `1/log(x)`, `sqrt(1+x^3)`), arbitrary non-variable elementary compositions,
       piecewise expressions, and opaque dynamic AD/integral lowering.

  Standalone zero-trust Lean 4.36 proof (zero external imports, core foundations only).
-/

namespace ZedVerify.Stage1C26C27SymbolicAdIntegralSound

/-! ============================================================================
    PART 1: EXACT RATIONAL ARITHMETIC (`RatQ`) — ZERO FLOATING-POINT DRIFT
    ============================================================================ -/

/-- Exact rational number `num / (denPred + 1)` with strictly positive denominator by construction. -/
structure RatQ where
  num : Int
  denPred : Nat

/-- Strictly positive integer denominator `denPred + 1`. -/
def RatQ.den (q : RatQ) : Int :=
  ((q.denPred + 1 : Nat) : Int)

theorem RatQ.den_pos (q : RatQ) : q.den > 0 := by
  unfold RatQ.den
  omega

theorem RatQ.den_ne_zero (q : RatQ) : q.den ≠ 0 := by
  have h := q.den_pos
  omega

/-- Exact rational equivalence `a.num * b.den = b.num * a.den`. -/
def RatQ.eqv (a b : RatQ) : Prop :=
  a.num * b.den = b.num * a.den

infix:50 " ≈q " => RatQ.eqv

/-- Embeds an exact integer `z` as `z / 1`. -/
def RatQ.ofInt (z : Int) : RatQ := ⟨z, 0⟩

/-- Embeds a natural number `n` as `n / 1`. -/
def RatQ.ofNat (n : Nat) : RatQ := ⟨(n : Int), 0⟩

def RatQ.zero : RatQ := ⟨0, 0⟩
def RatQ.one : RatQ := ⟨1, 0⟩

theorem RatQ.ofInt_den (z : Int) : (RatQ.ofInt z).den = 1 := rfl
theorem RatQ.ofNat_den (n : Nat) : (RatQ.ofNat n).den = 1 := rfl
theorem RatQ.zero_den : RatQ.zero.den = 1 := rfl
theorem RatQ.one_den : RatQ.one.den = 1 := rfl

private theorem mul_succ_pred (a b : Nat) :
    ((((a + 1) * (b + 1) - 1) + 1 : Nat) : Int) = ((a + 1 : Nat) : Int) * ((b + 1 : Nat) : Int) := by
  have hpos : (a + 1) * (b + 1) ≥ 1 := by
    have ha : a + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le a)
    have hb : b + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le b)
    exact Nat.mul_le_mul ha hb
  have hnat : ((a + 1) * (b + 1) - 1) + 1 = (a + 1) * (b + 1) := Nat.sub_add_cancel hpos
  rw [hnat]
  exact Int.natCast_mul (a + 1) (b + 1)

/-- Exact negation `-a`. -/
def RatQ.neg (a : RatQ) : RatQ := ⟨-a.num, a.denPred⟩

/-- Exact addition `a + b`. -/
def RatQ.add (a b : RatQ) : RatQ :=
  ⟨a.num * b.den + b.num * a.den, (a.denPred + 1) * (b.denPred + 1) - 1⟩

/-- Exact subtraction `a - b`. -/
def RatQ.sub (a b : RatQ) : RatQ :=
  RatQ.add a (RatQ.neg b)

/-- Exact multiplication `a * b`. -/
def RatQ.mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, (a.denPred + 1) * (b.denPred + 1) - 1⟩

/-- Exact division by a positive natural `(k + 1)`: `a / (k + 1)`. -/
def RatQ.divSucc (a : RatQ) (k : Nat) : RatQ :=
  ⟨a.num, (a.denPred + 1) * (k + 1) - 1⟩

/-- Exact non-negative integer power `a ^ k`. -/
def RatQ.pow (a : RatQ) : Nat → RatQ
  | 0 => RatQ.one
  | k + 1 => RatQ.mul a (RatQ.pow a k)

theorem RatQ.neg_den (a : RatQ) : (RatQ.neg a).den = a.den := rfl

theorem RatQ.add_den (a b : RatQ) : (RatQ.add a b).den = a.den * b.den := by
  unfold RatQ.add RatQ.den
  exact mul_succ_pred a.denPred b.denPred

theorem RatQ.mul_den (a b : RatQ) : (RatQ.mul a b).den = a.den * b.den := by
  unfold RatQ.mul RatQ.den
  exact mul_succ_pred a.denPred b.denPred

theorem RatQ.divSucc_den (a : RatQ) (k : Nat) :
    (RatQ.divSucc a k).den = a.den * ((k + 1 : Nat) : Int) := by
  unfold RatQ.divSucc RatQ.den
  exact mul_succ_pred a.denPred k

theorem RatQ.eqv_refl (a : RatQ) : a ≈q a := rfl

theorem RatQ.eqv_symm {a b : RatQ} (h : a ≈q b) : b ≈q a := h.symm

theorem RatQ.eqv_trans {a b c : RatQ} (hab : a ≈q b) (hbc : b ≈q c) : a ≈q c := by
  unfold RatQ.eqv at *
  have hb : b.den ≠ 0 := b.den_ne_zero
  apply Int.eq_of_mul_eq_mul_right hb
  calc
    a.num * c.den * b.den = (a.num * b.den) * c.den := by
      rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := by
      rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = c.num * a.den * b.den := by
      rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]

theorem RatQ.neg_congr {a b : RatQ} (h : a ≈q b) : RatQ.neg a ≈q RatQ.neg b := by
  unfold RatQ.eqv RatQ.neg at *
  change (-a.num) * b.den = (-b.num) * a.den
  rw [Int.neg_mul, Int.neg_mul, h]

theorem RatQ.add_congr {a1 a2 b1 b2 : RatQ} (ha : a1 ≈q a2) (hb : b1 ≈q b2) :
    RatQ.add a1 b1 ≈q RatQ.add a2 b2 := by
  unfold RatQ.eqv at *
  rw [RatQ.add_den, RatQ.add_den]
  change (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
         (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
  rw [Int.add_mul, Int.add_mul]
  have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc
      a1.num * b1.den * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b1.den a2.den b2.den,
              Int.mul_comm b1.den a2.den, Int.mul_assoc a2.den b1.den b2.den, ← Int.mul_assoc]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc a1.den b1.den b2.den,
              Int.mul_comm (a1.den * b1.den) b2.den, ← Int.mul_assoc]
  have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc
      b1.num * a1.den * (a2.den * b2.den)
        = (b1.num * b2.den) * (a1.den * a2.den) := by
          rw [Int.mul_assoc, Int.mul_comm a2.den b2.den, ← Int.mul_assoc a1.den b2.den a2.den,
              Int.mul_comm a1.den b2.den, Int.mul_assoc b2.den a1.den a2.den, ← Int.mul_assoc]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by
          rw [Int.mul_assoc, Int.mul_comm a1.den a2.den, ← Int.mul_assoc b1.den a2.den a1.den,
              Int.mul_comm b1.den a2.den, Int.mul_assoc a2.den b1.den a1.den,
              Int.mul_comm b1.den a1.den, ← Int.mul_assoc]
  rw [h1, h2]

theorem RatQ.sub_congr {a1 a2 b1 b2 : RatQ} (ha : a1 ≈q a2) (hb : b1 ≈q b2) :
    RatQ.sub a1 b1 ≈q RatQ.sub a2 b2 :=
  RatQ.add_congr ha (RatQ.neg_congr hb)

theorem RatQ.mul_congr {a1 a2 b1 b2 : RatQ} (ha : a1 ≈q a2) (hb : b1 ≈q b2) :
    RatQ.mul a1 b1 ≈q RatQ.mul a2 b2 := by
  unfold RatQ.eqv at *
  rw [RatQ.mul_den, RatQ.mul_den]
  change (a1.num * b1.num) * (a2.den * b2.den) = (a2.num * b2.num) * (a1.den * b1.den)
  calc
    a1.num * b1.num * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by
        rw [Int.mul_assoc, ← Int.mul_assoc b1.num a2.den b2.den,
            Int.mul_comm b1.num a2.den, Int.mul_assoc a2.den b1.num b2.den, ← Int.mul_assoc]
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (a1.den * b1.den) := by
        rw [Int.mul_assoc, ← Int.mul_assoc a1.den b2.num b1.den,
            Int.mul_comm a1.den b2.num, Int.mul_assoc b2.num a1.den b1.den, ← Int.mul_assoc]

theorem RatQ.pow_congr {a b : RatQ} (h : a ≈q b) (k : Nat) : RatQ.pow a k ≈q RatQ.pow b k := by
  induction k with
  | zero => exact RatQ.eqv_refl _
  | succ k ih => exact RatQ.mul_congr h ih

theorem RatQ.add_comm (a b : RatQ) : RatQ.add a b ≈q RatQ.add b a := by
  unfold RatQ.eqv
  rw [RatQ.add_den, RatQ.add_den]
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [Int.add_comm (a.num * b.den) (b.num * a.den), Int.mul_comm b.den a.den]

theorem RatQ.add_assoc (a b c : RatQ) :
    RatQ.add (RatQ.add a b) c ≈q RatQ.add a (RatQ.add b c) := by
  unfold RatQ.eqv
  rw [RatQ.add_den, RatQ.add_den, RatQ.add_den, RatQ.add_den]
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
           (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
           ((a.den * b.den) * c.den)
  have h1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
            a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · exact Int.mul_assoc a.num b.den c.den
    · congr 1
      · rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      · rw [Int.mul_comm a.den b.den, ← Int.mul_assoc]
  rw [h1, Int.mul_assoc]

theorem RatQ.add_zero (a : RatQ) : RatQ.add a RatQ.zero ≈q a := by
  unfold RatQ.eqv
  rw [RatQ.add_den]
  change (a.num * 1 + 0 * a.den) * a.den = a.num * (a.den * 1)
  rw [Int.mul_one, Int.zero_mul, Int.add_zero, Int.mul_one]

theorem RatQ.zero_add (a : RatQ) : RatQ.add RatQ.zero a ≈q a :=
  RatQ.eqv_trans (RatQ.add_comm RatQ.zero a) (RatQ.add_zero a)

theorem RatQ.mul_comm (a b : RatQ) : RatQ.mul a b ≈q RatQ.mul b a := by
  unfold RatQ.eqv
  rw [RatQ.mul_den, RatQ.mul_den]
  change (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  rw [Int.mul_comm a.num b.num, Int.mul_comm b.den a.den]

theorem RatQ.mul_assoc (a b c : RatQ) :
    RatQ.mul (RatQ.mul a b) c ≈q RatQ.mul a (RatQ.mul b c) := by
  unfold RatQ.eqv
  rw [RatQ.mul_den, RatQ.mul_den, RatQ.mul_den, RatQ.mul_den]
  change (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]

theorem RatQ.mul_one (a : RatQ) : RatQ.mul a RatQ.one ≈q a := by
  unfold RatQ.eqv
  rw [RatQ.mul_den]
  change (a.num * 1) * a.den = a.num * (a.den * 1)
  rw [Int.mul_one, Int.mul_one]

theorem RatQ.one_mul (a : RatQ) : RatQ.mul RatQ.one a ≈q a :=
  RatQ.eqv_trans (RatQ.mul_comm RatQ.one a) (RatQ.mul_one a)

theorem RatQ.mul_zero (a : RatQ) : RatQ.mul a RatQ.zero ≈q RatQ.zero := by
  unfold RatQ.eqv
  rw [RatQ.mul_den]
  change (a.num * 0) * 1 = 0 * (a.den * 1)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem RatQ.zero_mul (a : RatQ) : RatQ.mul RatQ.zero a ≈q RatQ.zero :=
  RatQ.eqv_trans (RatQ.mul_comm RatQ.zero a) (RatQ.mul_zero a)

theorem RatQ.left_distrib (a b c : RatQ) :
    RatQ.mul a (RatQ.add b c) ≈q RatQ.add (RatQ.mul a b) (RatQ.mul a c) := by
  unfold RatQ.eqv
  rw [RatQ.mul_den, RatQ.add_den, RatQ.add_den, RatQ.mul_den, RatQ.mul_den]
  change (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
         (a.num * b.num * (a.den * c.den) + a.num * c.num * (a.den * b.den)) *
           (a.den * (b.den * c.den))
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1
  · calc
      a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den))
        = (a.num * b.num) * (c.den * (a.den * b.den * (a.den * c.den))) := by
          rw [← Int.mul_assoc a.num b.num c.den, Int.mul_assoc (a.num * b.num)]
      _ = (a.num * b.num) * ((a.den * c.den) * (a.den * (b.den * c.den))) := by
          congr 1
          calc
            c.den * (a.den * b.den * (a.den * c.den))
              = (a.den * c.den) * (c.den * (a.den * b.den)) := by
                rw [Int.mul_comm (a.den * b.den) (a.den * c.den), ← Int.mul_assoc,
                    Int.mul_comm c.den (a.den * c.den), Int.mul_assoc]
            _ = (a.den * c.den) * (a.den * (b.den * c.den)) := by
                congr 1
                rw [Int.mul_comm c.den (a.den * b.den), Int.mul_assoc]
      _ = a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by
          rw [← Int.mul_assoc]
  · calc
      a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den))
        = (a.num * c.num) * (b.den * (a.den * b.den * (a.den * c.den))) := by
          rw [← Int.mul_assoc a.num c.num b.den, Int.mul_assoc (a.num * c.num)]
      _ = (a.num * c.num) * ((a.den * b.den) * (a.den * (b.den * c.den))) := by
          congr 1
          calc
            b.den * (a.den * b.den * (a.den * c.den))
              = (a.den * b.den) * (b.den * (a.den * c.den)) := by
                rw [← Int.mul_assoc, Int.mul_comm b.den (a.den * b.den), Int.mul_assoc]
            _ = (a.den * b.den) * (a.den * (b.den * c.den)) := by
                congr 1
                rw [← Int.mul_assoc, Int.mul_comm b.den a.den, Int.mul_assoc]
      _ = a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by
          rw [← Int.mul_assoc]

theorem RatQ.right_distrib (a b c : RatQ) :
    RatQ.mul (RatQ.add a b) c ≈q RatQ.add (RatQ.mul a c) (RatQ.mul b c) :=
  RatQ.eqv_trans (RatQ.mul_comm _ _)
    (RatQ.eqv_trans (RatQ.left_distrib c a b)
      (RatQ.add_congr (RatQ.mul_comm c a) (RatQ.mul_comm c b)))

theorem RatQ.neg_mul_left (a b : RatQ) : RatQ.mul (RatQ.neg a) b ≈q RatQ.neg (RatQ.mul a b) := by
  unfold RatQ.eqv
  rw [RatQ.mul_den, RatQ.neg_den, RatQ.mul_den]
  change ((-a.num) * b.num) * (a.den * b.den) = (-(a.num * b.num)) * (a.den * b.den)
  rw [Int.neg_mul]

theorem RatQ.neg_mul_right (a b : RatQ) : RatQ.mul a (RatQ.neg b) ≈q RatQ.neg (RatQ.mul a b) :=
  RatQ.eqv_trans (RatQ.mul_comm _ _)
    (RatQ.eqv_trans (RatQ.neg_mul_left b a) (RatQ.neg_congr (RatQ.mul_comm b a)))

theorem RatQ.neg_add_dist (a b : RatQ) :
    RatQ.add (RatQ.neg a) (RatQ.neg b) ≈q RatQ.neg (RatQ.add a b) := by
  unfold RatQ.eqv
  rw [RatQ.add_den, RatQ.neg_den, RatQ.neg_den, RatQ.neg_den, RatQ.add_den]
  change ((-a.num) * b.den + (-b.num) * a.den) * (a.den * b.den) =
         (-(a.num * b.den + b.num * a.den)) * (a.den * b.den)
  rw [Int.neg_mul, Int.neg_mul, Int.neg_add]

theorem RatQ.add_neg_self (a : RatQ) : RatQ.add a (RatQ.neg a) ≈q RatQ.zero := by
  unfold RatQ.eqv
  rw [RatQ.add_den, RatQ.zero_den]
  change (a.num * a.den + (-a.num) * a.den) * 1 = 0 * (a.den * a.den)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem RatQ.sub_zero (a : RatQ) : RatQ.sub a RatQ.zero ≈q a := by
  unfold RatQ.sub
  exact RatQ.add_zero a

/-- Core C27 cancellation identity: `(a / (k + 1)) * (k + 1) ≈q a` for ALL `k : Nat`. -/
theorem RatQ.divSucc_mul_cancel (a : RatQ) (k : Nat) :
    RatQ.mul (RatQ.divSucc a k) (RatQ.ofNat (k + 1)) ≈q a := by
  unfold RatQ.eqv
  rw [RatQ.mul_den, RatQ.divSucc_den, RatQ.ofNat_den, Int.mul_one]
  change (a.num * ((k + 1 : Nat) : Int)) * a.den = a.num * (a.den * ((k + 1 : Nat) : Int))
  rw [Int.mul_assoc, Int.mul_comm (((k + 1 : Nat) : Int)) a.den, ← Int.mul_assoc]

/-- Exact rational scaling by `(n + 1)` splits as `a + n * a`. -/
theorem RatQ.ofNat_succ_mul (n : Nat) (a : RatQ) :
    RatQ.mul (RatQ.ofNat (n + 1)) a ≈q RatQ.add a (RatQ.mul (RatQ.ofNat n) a) := by
  unfold RatQ.eqv
  rw [RatQ.mul_den, RatQ.add_den, RatQ.mul_den, RatQ.ofNat_den, RatQ.ofNat_den, Int.one_mul]
  change (((n + 1 : Nat) : Int) * a.num) * (a.den * a.den) =
         (a.num * (RatQ.mul (RatQ.ofNat n) a).den + ((n : Int) * a.num) * a.den) * a.den
  rw [RatQ.mul_den, RatQ.ofNat_den, Int.one_mul]
  have hcast : ((n + 1 : Nat) : Int) = 1 + (n : Int) := by omega
  rw [hcast, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul,
      Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]

/-- Exact comparison operators for piecewise symbolic expressions (`lower_ad_sym_diff.zed`). -/
inductive CmpOp where
  | lt | le | gt | ge | eq | ne

/-- Exact cross-multiplied rational comparison (`ln * rd <op> rn * ld`). -/
def evalCmpRat (op : CmpOp) (l r : RatQ) : Bool :=
  let lv := l.num * r.den
  let rv := r.num * l.den
  match op with
  | .lt => decide (lv < rv)
  | .le => decide (lv ≤ rv)
  | .gt => decide (lv > rv)
  | .ge => decide (lv ≥ rv)
  | .eq => decide (lv = rv)
  | .ne => decide (lv ≠ rv)

private theorem int_lt_iff_mul_pos {x y d : Int} (hd : d > 0) : x < y ↔ x * d < y * d := by
  constructor
  · intro h
    have hsub : 0 < (y - x) * d := Int.mul_pos (by omega) hd
    rw [Int.sub_mul] at hsub
    omega
  · intro h
    by_cases hxy : x < y
    · exact hxy
    · have hge : 0 ≤ (x - y) * d := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul] at hge
      omega

private theorem int_le_iff_mul_pos {x y d : Int} (hd : d > 0) : x ≤ y ↔ x * d ≤ y * d := by
  constructor
  · intro h
    have hsub : 0 ≤ (y - x) * d := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at hsub
    omega
  · intro h
    by_cases hxy : x ≤ y
    · exact hxy
    · have hgt : 0 < (x - y) * d := Int.mul_pos (by omega) hd
      rw [Int.sub_mul] at hgt
      omega

/-- Rational comparisons are invariant under exact rational equivalence `≈q`. -/
theorem evalCmpRat_congr (op : CmpOp) {l1 l2 r1 r2 : RatQ} (hl : l1 ≈q l2) (hr : r1 ≈q r2) :
    evalCmpRat op l1 r1 = evalCmpRat op l2 r2 := by
  unfold RatQ.eqv at hl hr
  have hd1 : l2.den * r2.den > 0 := Int.mul_pos l2.den_pos r2.den_pos
  have hd2 : l1.den * r1.den > 0 := Int.mul_pos l1.den_pos r1.den_pos
  have hlhs : (l1.num * r1.den) * (l2.den * r2.den) = (l2.num * r2.den) * (l1.den * r1.den) := by
    calc
      l1.num * r1.den * (l2.den * r2.den)
        = (l1.num * l2.den) * (r1.den * r2.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc r1.den l2.den r2.den,
              Int.mul_comm r1.den l2.den, Int.mul_assoc l2.den r1.den r2.den, ← Int.mul_assoc]
      _ = (l2.num * l1.den) * (r1.den * r2.den) := by rw [hl]
      _ = l2.num * r2.den * (l1.den * r1.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc l1.den r1.den r2.den,
              Int.mul_comm (l1.den * r1.den) r2.den, ← Int.mul_assoc]
  have hrhs : (r1.num * l1.den) * (l2.den * r2.den) = (r2.num * l2.den) * (l1.den * r1.den) := by
    calc
      r1.num * l1.den * (l2.den * r2.den)
        = (r1.num * r2.den) * (l1.den * l2.den) := by
          rw [Int.mul_assoc, Int.mul_comm l2.den r2.den, ← Int.mul_assoc l1.den r2.den l2.den,
              Int.mul_comm l1.den r2.den, Int.mul_assoc r2.den l1.den l2.den, ← Int.mul_assoc]
      _ = (r2.num * r1.den) * (l1.den * l2.den) := by rw [hr]
      _ = r2.num * l2.den * (l1.den * r1.den) := by
          rw [Int.mul_assoc, Int.mul_comm l1.den l2.den, ← Int.mul_assoc r1.den l2.den l1.den,
              Int.mul_comm r1.den l2.den, Int.mul_assoc l2.den r1.den l1.den,
              Int.mul_comm r1.den l1.den, ← Int.mul_assoc]
  have hlt : l1.num * r1.den < r1.num * l1.den ↔ l2.num * r2.den < r2.num * l2.den := by
    rw [int_lt_iff_mul_pos hd1, hlhs, hrhs, ← int_lt_iff_mul_pos hd2]
  have hle : l1.num * r1.den ≤ r1.num * l1.den ↔ l2.num * r2.den ≤ r2.num * l2.den := by
    rw [int_le_iff_mul_pos hd1, hlhs, hrhs, ← int_le_iff_mul_pos hd2]
  have hgt : l1.num * r1.den > r1.num * l1.den ↔ l2.num * r2.den > r2.num * l2.den := by
    rw [gt_iff_lt, gt_iff_lt, int_lt_iff_mul_pos hd1, hlhs, hrhs, ← int_lt_iff_mul_pos hd2]
  have hge : l1.num * r1.den ≥ r1.num * l1.den ↔ l2.num * r2.den ≥ r2.num * l2.den := by
    rw [ge_iff_le, ge_iff_le, int_le_iff_mul_pos hd1, hlhs, hrhs, ← int_le_iff_mul_pos hd2]
  have heq : l1.num * r1.den = r1.num * l1.den ↔ l2.num * r2.den = r2.num * l2.den := by
    constructor
    · intro h
      have hm : (l1.num * r1.den) * (l2.den * r2.den) = (r1.num * l1.den) * (l2.den * r2.den) :=
        congrArg (· * (l2.den * r2.den)) h
      rw [hlhs, hrhs] at hm
      exact Int.eq_of_mul_eq_mul_right (by omega) hm
    · intro h
      have hm : (l2.num * r2.den) * (l1.den * r1.den) = (r2.num * l2.den) * (l1.den * r1.den) :=
        congrArg (· * (l1.den * r1.den)) h
      rw [← hlhs, ← hrhs] at hm
      exact Int.eq_of_mul_eq_mul_right (by omega) hm
  cases op with
  | lt => exact decide_eq_decide.mpr hlt
  | le => exact decide_eq_decide.mpr hle
  | gt => exact decide_eq_decide.mpr hgt
  | ge => exact decide_eq_decide.mpr hge
  | eq => exact decide_eq_decide.mpr heq
  | ne => exact decide_eq_decide.mpr (not_congr heq)

/-! ============================================================================
    PART 2: EXACT DUAL NUMBERS (`DualQ`) — FORWARD-MODE JVP ALGEBRA (C26)
    ============================================================================ -/

/-- Exact dual number `val + tan * ε` (`ε² = 0`) over `RatQ`. -/
structure DualQ where
  val : RatQ
  tan : RatQ

def DualQ.const (c : RatQ) : DualQ := ⟨c, RatQ.zero⟩
def DualQ.neg (a : DualQ) : DualQ := ⟨RatQ.neg a.val, RatQ.neg a.tan⟩
def DualQ.add (a b : DualQ) : DualQ := ⟨RatQ.add a.val b.val, RatQ.add a.tan b.tan⟩
def DualQ.sub (a b : DualQ) : DualQ := ⟨RatQ.sub a.val b.val, RatQ.sub a.tan b.tan⟩

def DualQ.mul (a b : DualQ) : DualQ :=
  ⟨RatQ.mul a.val b.val, RatQ.add (RatQ.mul a.tan b.val) (RatQ.mul a.val b.tan)⟩

def DualQ.pow (a : DualQ) : Nat → DualQ
  | 0 => DualQ.const RatQ.one
  | k + 1 => DualQ.mul a (DualQ.pow a k)

/-- Exact primal value of dual power `d^k` equals `(d.val)^k` for all `k : Nat`. -/
theorem DualQ.pow_val (d : DualQ) (k : Nat) :
    (DualQ.pow d k).val ≈q RatQ.pow d.val k := by
  induction k with
  | zero => exact RatQ.eqv_refl _
  | succ k ih => exact RatQ.mul_congr (RatQ.eqv_refl _) ih

/-- Exact tangent of dual power `d^(k+1)` equals `(k+1) * (d.val)^k * d.tan` for ALL `k : Nat`. -/
theorem DualQ.pow_tan (d : DualQ) (k : Nat) :
    (DualQ.pow d (k + 1)).tan ≈q
      RatQ.mul (RatQ.mul (RatQ.ofNat (k + 1)) (RatQ.pow d.val k)) d.tan := by
  induction k with
  | zero =>
    simp only [DualQ.pow, DualQ.mul, DualQ.const, RatQ.pow]
    have h1 : RatQ.add (RatQ.mul d.tan RatQ.one) (RatQ.mul d.val RatQ.zero) ≈q d.tan :=
      RatQ.eqv_trans
        (RatQ.add_congr (RatQ.mul_one d.tan) (RatQ.mul_zero d.val))
        (RatQ.add_zero d.tan)
    have h2 : RatQ.mul (RatQ.mul (RatQ.ofNat 1) RatQ.one) d.tan ≈q d.tan :=
      RatQ.eqv_trans (RatQ.mul_congr (RatQ.mul_one _) (RatQ.eqv_refl _)) (RatQ.one_mul d.tan)
    exact RatQ.eqv_trans h1 (RatQ.eqv_symm h2)
  | succ k ih =>
    change RatQ.add (RatQ.mul d.tan (DualQ.pow d (k + 1)).val)
                    (RatQ.mul d.val (DualQ.pow d (k + 1)).tan) ≈q
           RatQ.mul (RatQ.mul (RatQ.ofNat (k + 2)) (RatQ.pow d.val (k + 1))) d.tan
    have hterm1 : RatQ.mul d.tan (DualQ.pow d (k + 1)).val ≈q
                  RatQ.mul (RatQ.pow d.val (k + 1)) d.tan :=
      RatQ.eqv_trans
        (RatQ.mul_congr (RatQ.eqv_refl _) (DualQ.pow_val d (k + 1)))
        (RatQ.mul_comm d.tan (RatQ.pow d.val (k + 1)))
    have hterm2 : RatQ.mul d.val (DualQ.pow d (k + 1)).tan ≈q
                  RatQ.mul (RatQ.mul (RatQ.ofNat (k + 1)) (RatQ.pow d.val (k + 1))) d.tan := by
      have step1 := RatQ.mul_congr (RatQ.eqv_refl d.val) ih
      have step2 : RatQ.mul d.val (RatQ.mul (RatQ.mul (RatQ.ofNat (k + 1)) (RatQ.pow d.val k)) d.tan) ≈q
                   RatQ.mul (RatQ.mul (RatQ.ofNat (k + 1)) (RatQ.mul d.val (RatQ.pow d.val k))) d.tan :=
        RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc _ _ _))
          (RatQ.mul_congr
            (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc _ _ _))
              (RatQ.eqv_trans (RatQ.mul_congr (RatQ.mul_comm d.val (RatQ.ofNat (k + 1))) (RatQ.eqv_refl _))
                (RatQ.mul_assoc _ _ _)))
            (RatQ.eqv_refl _))
      exact RatQ.eqv_trans step1 step2
    have hsum := RatQ.add_congr hterm1 hterm2
    have hrhs : RatQ.mul (RatQ.mul (RatQ.ofNat (k + 2)) (RatQ.pow d.val (k + 1))) d.tan ≈q
                RatQ.add (RatQ.mul (RatQ.pow d.val (k + 1)) d.tan)
                         (RatQ.mul (RatQ.mul (RatQ.ofNat (k + 1)) (RatQ.pow d.val (k + 1))) d.tan) :=
      RatQ.eqv_trans
        (RatQ.mul_congr (RatQ.ofNat_succ_mul (k + 1) (RatQ.pow d.val (k + 1))) (RatQ.eqv_refl _))
        (RatQ.right_distrib _ _ _)
    exact RatQ.eqv_trans hsum (RatQ.eqv_symm hrhs)

/-! ============================================================================
    PART 3: SYMBOLIC AST (`SymExpr`), EXACT `symDiff`, DUAL JVP, REVERSE VJP,
            CHAIN RULE & PIECEWISE BRANCH PRESERVATION (C26)
    ============================================================================ -/

/-- Exact rational symbolic expression tree mirroring Stage 1 `SymNode` (`lower_ad_sym_diff.zed`). -/
inductive SymExpr where
  | sRat (q : RatQ)
  | sVar (id : Nat)
  | sNeg (u : SymExpr)
  | sAdd (u v : SymExpr)
  | sSub (u v : SymExpr)
  | sMul (u v : SymExpr)
  | sPow (u : SymExpr) (k : Nat)
  | sIf (op : CmpOp) (cl cr tb eb : SymExpr)

/-- Variable environment mapping variable IDs to exact rational values. -/
abbrev RatEnv := Nat → RatQ

/-- Updates variable `var` in `env` to `v`. -/
def RatEnv.update (env : RatEnv) (var : Nat) (v : RatQ) : RatEnv :=
  fun i => if i == var then v else env i

/-- Exact rational evaluator mirroring `sym_eval_rat` (`lower_ad_sym_int.zed`). -/
def evalRat (env : RatEnv) : SymExpr → RatQ
  | .sRat q => q
  | .sVar id => env id
  | .sNeg u => RatQ.neg (evalRat env u)
  | .sAdd u v => RatQ.add (evalRat env u) (evalRat env v)
  | .sSub u v => RatQ.sub (evalRat env u) (evalRat env v)
  | .sMul u v => RatQ.mul (evalRat env u) (evalRat env v)
  | .sPow u k => RatQ.pow (evalRat env u) k
  | .sIf op cl cr tb eb =>
    if evalCmpRat op (evalRat env cl) (evalRat env cr) then evalRat env tb else evalRat env eb

/-- Exact symbolic differentiation mirroring `sym_diff_node` (`lower_ad_sym_diff.zed`). -/
def symDiff (e : SymExpr) (var : Nat) : SymExpr :=
  match e with
  | .sRat _ => .sRat RatQ.zero
  | .sVar id => if id == var then .sRat RatQ.one else .sRat RatQ.zero
  | .sNeg u => .sNeg (symDiff u var)
  | .sAdd u v => .sAdd (symDiff u var) (symDiff v var)
  | .sSub u v => .sSub (symDiff u var) (symDiff v var)
  | .sMul u v => .sAdd (.sMul (symDiff u var) v) (.sMul u (symDiff v var))
  | .sPow _ 0 => .sRat RatQ.zero
  | .sPow u (k + 1) =>
    .sMul (.sMul (.sRat (RatQ.ofNat (k + 1))) (.sPow u k)) (symDiff u var)
  | .sIf op cl cr tb eb => .sIf op cl cr (symDiff tb var) (symDiff eb var)

/-- Forward-mode dual-number JVP evaluator with exact primal guard selection. -/
def evalDual (env : RatEnv) (var : Nat) (dx : RatQ) : SymExpr → DualQ
  | .sRat q => DualQ.const q
  | .sVar id => if id == var then ⟨env id, dx⟩ else DualQ.const (env id)
  | .sNeg u => DualQ.neg (evalDual env var dx u)
  | .sAdd u v => DualQ.add (evalDual env var dx u) (evalDual env var dx v)
  | .sSub u v => DualQ.sub (evalDual env var dx u) (evalDual env var dx v)
  | .sMul u v => DualQ.mul (evalDual env var dx u) (evalDual env var dx v)
  | .sPow u k => DualQ.pow (evalDual env var dx u) k
  | .sIf op cl cr tb eb =>
    if evalCmpRat op (evalRat env cl) (evalRat env cr) then
      evalDual env var dx tb
    else
      evalDual env var dx eb

/-- Reverse-mode VJP adjoint evaluator propagating `cot` backward into `var`. -/
def evalVjp (env : RatEnv) (var : Nat) : SymExpr → RatQ → RatQ
  | .sRat _, _ => RatQ.zero
  | .sVar id, cot => if id == var then cot else RatQ.zero
  | .sNeg u, cot => evalVjp env var u (RatQ.neg cot)
  | .sAdd u v, cot => RatQ.add (evalVjp env var u cot) (evalVjp env var v cot)
  | .sSub u v, cot => RatQ.add (evalVjp env var u cot) (evalVjp env var v (RatQ.neg cot))
  | .sMul u v, cot =>
    RatQ.add (evalVjp env var u (RatQ.mul cot (evalRat env v)))
             (evalVjp env var v (RatQ.mul cot (evalRat env u)))
  | .sPow _ 0, _ => RatQ.zero
  | .sPow u (k + 1), cot =>
    let localD := RatQ.mul (RatQ.ofNat (k + 1)) (RatQ.pow (evalRat env u) k)
    evalVjp env var u (RatQ.mul cot localD)
  | .sIf op cl cr tb eb, cot =>
    if evalCmpRat op (evalRat env cl) (evalRat env cr) then
      evalVjp env var tb cot
    else
      evalVjp env var eb cot

/-- Syntactic substitution `e[var := g]` for symbolic composition `f(g(x))`. -/
def substExpr (e : SymExpr) (var : Nat) (g : SymExpr) : SymExpr :=
  match e with
  | .sRat q => .sRat q
  | .sVar id => if id == var then g else .sVar id
  | .sNeg u => .sNeg (substExpr u var g)
  | .sAdd u v => .sAdd (substExpr u var g) (substExpr v var g)
  | .sSub u v => .sSub (substExpr u var g) (substExpr v var g)
  | .sMul u v => .sMul (substExpr u var g) (substExpr v var g)
  | .sPow u k => .sPow (substExpr u var g) k
  | .sIf op cl cr tb eb =>
    .sIf op (substExpr cl var g) (substExpr cr var g) (substExpr tb var g) (substExpr eb var g)

/-- Theorem 1 (C26): Dual-number JVP evaluation preserves the exact primal value for every `SymExpr`. -/
theorem evalDual_primal_eqv (env : RatEnv) (var : Nat) (dx : RatQ) (e : SymExpr) :
    (evalDual env var dx e).val ≈q evalRat env e := by
  induction e with
  | sRat q => exact RatQ.eqv_refl q
  | sVar id =>
    simp only [evalDual, evalRat]
    cases (id == var) <;> exact RatQ.eqv_refl _
  | sNeg u ih => exact RatQ.neg_congr ih
  | sAdd u v ihu ihv => exact RatQ.add_congr ihu ihv
  | sSub u v ihu ihv => exact RatQ.sub_congr ihu ihv
  | sMul u v ihu ihv => exact RatQ.mul_congr ihu ihv
  | sPow u k ih =>
    exact RatQ.eqv_trans (DualQ.pow_val (evalDual env var dx u) k) (RatQ.pow_congr ih k)
  | sIf op cl cr tb eb _ _ iht ihe =>
    simp only [evalDual, evalRat]
    cases evalCmpRat op (evalRat env cl) (evalRat env cr)
    · exact ihe
    · exact iht

/-- Theorem 2 (C26): Fundamental Theorem of Forward-Mode Dual JVP — dual tangent equals exact
    symbolic derivative multiplied by input tangent `dx` across all arithmetic, powers, and branches. -/
theorem evalDual_tangent_eq_symDiff_mul (env : RatEnv) (var : Nat) (dx : RatQ) (e : SymExpr) :
    (evalDual env var dx e).tan ≈q RatQ.mul (evalRat env (symDiff e var)) dx := by
  induction e with
  | sRat _ =>
    simp only [evalDual, DualQ.const, symDiff, evalRat]
    exact RatQ.eqv_symm (RatQ.zero_mul dx)
  | sVar id =>
    simp only [evalDual, symDiff]
    cases (id == var)
    · simp only [DualQ.const]
      exact RatQ.eqv_symm (RatQ.zero_mul dx)
    · exact RatQ.eqv_symm (RatQ.one_mul dx)
  | sNeg u ih =>
    simp only [evalDual, DualQ.neg, symDiff, evalRat]
    exact RatQ.eqv_trans (RatQ.neg_congr ih) (RatQ.eqv_symm (RatQ.neg_mul_left _ _))
  | sAdd u v ihu ihv =>
    simp only [evalDual, DualQ.add, symDiff, evalRat]
    exact RatQ.eqv_trans (RatQ.add_congr ihu ihv) (RatQ.eqv_symm (RatQ.right_distrib _ _ _))
  | sSub u v ihu ihv =>
    simp only [evalDual, DualQ.sub, symDiff, evalRat, RatQ.sub]
    exact RatQ.eqv_trans
      (RatQ.add_congr ihu (RatQ.eqv_trans (RatQ.neg_congr ihv) (RatQ.eqv_symm (RatQ.neg_mul_left _ _))))
      (RatQ.eqv_symm (RatQ.right_distrib _ _ _))
  | sMul u v ihu ihv =>
    simp only [evalDual, DualQ.mul, symDiff, evalRat]
    have hpu := evalDual_primal_eqv env var dx u
    have hpv := evalDual_primal_eqv env var dx v
    have ht1 : RatQ.mul (evalDual env var dx u).tan (evalDual env var dx v).val ≈q
               RatQ.mul (RatQ.mul (evalRat env (symDiff u var)) (evalRat env v)) dx :=
      RatQ.eqv_trans (RatQ.mul_congr ihu hpv)
        (RatQ.eqv_trans (RatQ.mul_assoc _ _ _)
          (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.mul_comm dx (evalRat env v)))
            (RatQ.eqv_symm (RatQ.mul_assoc _ _ _))))
    have ht2 : RatQ.mul (evalDual env var dx u).val (evalDual env var dx v).tan ≈q
               RatQ.mul (RatQ.mul (evalRat env u) (evalRat env (symDiff v var))) dx :=
      RatQ.eqv_trans (RatQ.mul_congr hpu ihv) (RatQ.eqv_symm (RatQ.mul_assoc _ _ _))
    exact RatQ.eqv_trans (RatQ.add_congr ht1 ht2) (RatQ.eqv_symm (RatQ.right_distrib _ _ _))
  | sPow u k ih =>
    cases k with
    | zero =>
      simp only [evalDual, DualQ.pow, DualQ.const, symDiff, evalRat]
      exact RatQ.eqv_symm (RatQ.zero_mul dx)
    | succ k =>
      simp only [evalDual, symDiff, evalRat]
      have hpu := evalDual_primal_eqv env var dx u
      have hpow := DualQ.pow_tan (evalDual env var dx u) k
      have h1 : RatQ.mul (RatQ.mul (RatQ.ofNat (k + 1)) (RatQ.pow (evalDual env var dx u).val k))
                         (evalDual env var dx u).tan ≈q
                RatQ.mul (RatQ.mul (RatQ.ofNat (k + 1)) (RatQ.pow (evalRat env u) k))
                         (RatQ.mul (evalRat env (symDiff u var)) dx) :=
        RatQ.mul_congr (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.pow_congr hpu k)) ih
      exact RatQ.eqv_trans (RatQ.eqv_trans hpow h1) (RatQ.eqv_symm (RatQ.mul_assoc _ _ _))
  | sIf op cl cr tb eb _ _ iht ihe =>
    simp only [evalDual, symDiff, evalRat]
    cases evalCmpRat op (evalRat env cl) (evalRat env cr)
    · exact ihe
    · exact iht

/-- Theorem 3 (C26): Unit-tangent JVP equals the exact symbolic derivative `symDiff`. -/
theorem evalDual_unit_tangent_eq_symDiff (env : RatEnv) (var : Nat) (e : SymExpr) :
    (evalDual env var RatQ.one e).tan ≈q evalRat env (symDiff e var) :=
  RatQ.eqv_trans (evalDual_tangent_eq_symDiff_mul env var RatQ.one e) (RatQ.mul_one _)

/-- Theorem 4 (C26): Forward-mode JVP is exactly linear (homogeneous) in the input tangent `dx`. -/
theorem evalDual_tangent_linear (env : RatEnv) (var : Nat) (s dx : RatQ) (e : SymExpr) :
    (evalDual env var (RatQ.mul s dx) e).tan ≈q RatQ.mul s (evalDual env var dx e).tan := by
  have h1 := evalDual_tangent_eq_symDiff_mul env var (RatQ.mul s dx) e
  have h2 := RatQ.mul_congr (RatQ.eqv_refl s) (evalDual_tangent_eq_symDiff_mul env var dx e)
  have h3 : RatQ.mul (evalRat env (symDiff e var)) (RatQ.mul s dx) ≈q
            RatQ.mul s (RatQ.mul (evalRat env (symDiff e var)) dx) :=
    RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc _ _ _))
      (RatQ.eqv_trans (RatQ.mul_congr (RatQ.mul_comm _ s) (RatQ.eqv_refl dx))
        (RatQ.mul_assoc _ _ _))
  exact RatQ.eqv_trans (RatQ.eqv_trans h1 h3) (RatQ.eqv_symm h2)

/-- Theorem 5 (C26): Reverse-mode VJP soundness — `evalVjp env var e cot ≈q cot * (∂e/∂var)`. -/
theorem evalVjp_eq_cotangent_mul_symDiff (env : RatEnv) (var : Nat) (e : SymExpr) :
    ∀ cot : RatQ, evalVjp env var e cot ≈q RatQ.mul cot (evalRat env (symDiff e var)) := by
  induction e with
  | sRat _ =>
    intro cot
    simp only [evalVjp, symDiff, evalRat]
    exact RatQ.eqv_symm (RatQ.mul_zero cot)
  | sVar id =>
    intro cot
    simp only [evalVjp, symDiff]
    cases (id == var)
    · exact RatQ.eqv_symm (RatQ.mul_zero cot)
    · exact RatQ.eqv_symm (RatQ.mul_one cot)
  | sNeg u ih =>
    intro cot
    simp only [evalVjp, symDiff, evalRat]
    exact RatQ.eqv_trans (ih (RatQ.neg cot))
      (RatQ.eqv_trans (RatQ.neg_mul_left _ _) (RatQ.eqv_symm (RatQ.neg_mul_right _ _)))
  | sAdd u v ihu ihv =>
    intro cot
    simp only [evalVjp, symDiff, evalRat]
    exact RatQ.eqv_trans (RatQ.add_congr (ihu cot) (ihv cot))
      (RatQ.eqv_symm (RatQ.left_distrib _ _ _))
  | sSub u v ihu ihv =>
    intro cot
    simp only [evalVjp, symDiff, evalRat, RatQ.sub]
    exact RatQ.eqv_trans
      (RatQ.add_congr (ihu cot)
        (RatQ.eqv_trans (ihv (RatQ.neg cot))
          (RatQ.eqv_trans (RatQ.neg_mul_left _ _) (RatQ.eqv_symm (RatQ.neg_mul_right _ _)))))
      (RatQ.eqv_symm (RatQ.left_distrib _ _ _))
  | sMul u v ihu ihv =>
    intro cot
    simp only [evalVjp, symDiff, evalRat]
    have ht1 : RatQ.mul (RatQ.mul cot (evalRat env v)) (evalRat env (symDiff u var)) ≈q
               RatQ.mul cot (RatQ.mul (evalRat env (symDiff u var)) (evalRat env v)) :=
      RatQ.eqv_trans (RatQ.mul_assoc _ _ _)
        (RatQ.mul_congr (RatQ.eqv_refl cot) (RatQ.mul_comm _ _))
    have ht2 : RatQ.mul (RatQ.mul cot (evalRat env u)) (evalRat env (symDiff v var)) ≈q
               RatQ.mul cot (RatQ.mul (evalRat env u) (evalRat env (symDiff v var))) :=
      RatQ.mul_assoc _ _ _
    exact RatQ.eqv_trans
      (RatQ.add_congr (RatQ.eqv_trans (ihu _) ht1) (RatQ.eqv_trans (ihv _) ht2))
      (RatQ.eqv_symm (RatQ.left_distrib _ _ _))
  | sPow u k ih =>
    intro cot
    cases k with
    | zero =>
      simp only [evalVjp, symDiff, evalRat]
      exact RatQ.eqv_symm (RatQ.mul_zero cot)
    | succ k =>
      simp only [evalVjp, symDiff, evalRat]
      exact RatQ.eqv_trans (ih _) (RatQ.mul_assoc _ _ _)
  | sIf op cl cr tb eb _ _ iht ihe =>
    intro cot
    simp only [evalVjp, symDiff, evalRat]
    cases evalCmpRat op (evalRat env cl) (evalRat env cr)
    · exact ihe cot
    · exact iht cot

/-- Theorem 6 (C26): Exact Forward-Reverse Adjoint Duality `⟨cot, JVP(e, dx)⟩ = ⟨VJP(e, cot), dx⟩`. -/
theorem jvp_vjp_adjoint_identity (env : RatEnv) (var : Nat) (dx cot : RatQ) (e : SymExpr) :
    RatQ.mul cot (evalDual env var dx e).tan ≈q RatQ.mul (evalVjp env var e cot) dx := by
  have hjvp := RatQ.mul_congr (RatQ.eqv_refl cot) (evalDual_tangent_eq_symDiff_mul env var dx e)
  have hvjp := RatQ.mul_congr (evalVjp_eq_cotangent_mul_symDiff env var e cot) (RatQ.eqv_refl dx)
  exact RatQ.eqv_trans hjvp (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc _ _ _)) (RatQ.eqv_symm hvjp))

/-- Substitution evaluation lemma: `evalRat env (substExpr f var g) ≈q evalRat (env[var := evalRat env g]) f`. -/
theorem evalRat_substExpr (env : RatEnv) (var : Nat) (g f : SymExpr) :
    evalRat env (substExpr f var g) ≈q evalRat (RatEnv.update env var (evalRat env g)) f := by
  induction f with
  | sRat q => exact RatQ.eqv_refl q
  | sVar id =>
    simp only [substExpr, evalRat, RatEnv.update]
    cases (id == var)
    · exact RatQ.eqv_refl _
    · simp only [↓reduceIte]
      exact RatQ.eqv_refl _
  | sNeg u ih => exact RatQ.neg_congr ih
  | sAdd u v ihu ihv => exact RatQ.add_congr ihu ihv
  | sSub u v ihu ihv => exact RatQ.sub_congr ihu ihv
  | sMul u v ihu ihv => exact RatQ.mul_congr ihu ihv
  | sPow u k ih => exact RatQ.pow_congr ih k
  | sIf op cl cr tb eb ihcl ihcr iht ihe =>
    simp only [substExpr, evalRat]
    rw [evalCmpRat_congr op ihcl ihcr]
    cases evalCmpRat op (evalRat (RatEnv.update env var (evalRat env g)) cl)
                        (evalRat (RatEnv.update env var (evalRat env g)) cr)
    · exact ihe
    · exact iht

/-- Theorem 7 (C26): Exact Symbolic Chain Rule `d/dx [f(g(x))] = f'(g(x)) * g'(x)` across
    all arithmetic, arbitrary-degree powers, and piecewise `if` branches. -/
theorem symDiff_subst_chain_rule (env : RatEnv) (var : Nat) (g f : SymExpr) :
    evalRat env (symDiff (substExpr f var g) var) ≈q
      RatQ.mul (evalRat (RatEnv.update env var (evalRat env g)) (symDiff f var))
               (evalRat env (symDiff g var)) := by
  induction f with
  | sRat _ =>
    simp only [substExpr, symDiff, evalRat]
    exact RatQ.eqv_symm (RatQ.zero_mul _)
  | sVar id =>
    simp only [substExpr, symDiff]
    cases h : (id == var)
    · simp only [Bool.false_eq_true, ↓reduceIte, symDiff, h, evalRat]
      exact RatQ.eqv_symm (RatQ.zero_mul _)
    · simp only [↓reduceIte, evalRat]
      exact RatQ.eqv_symm (RatQ.one_mul _)
  | sNeg u ih =>
    simp only [substExpr, symDiff, evalRat]
    exact RatQ.eqv_trans (RatQ.neg_congr ih) (RatQ.eqv_symm (RatQ.neg_mul_left _ _))
  | sAdd u v ihu ihv =>
    simp only [substExpr, symDiff, evalRat]
    exact RatQ.eqv_trans (RatQ.add_congr ihu ihv) (RatQ.eqv_symm (RatQ.right_distrib _ _ _))
  | sSub u v ihu ihv =>
    simp only [substExpr, symDiff, evalRat, RatQ.sub]
    exact RatQ.eqv_trans
      (RatQ.add_congr ihu
        (RatQ.eqv_trans (RatQ.neg_congr ihv) (RatQ.eqv_symm (RatQ.neg_mul_left _ _))))
      (RatQ.eqv_symm (RatQ.right_distrib _ _ _))
  | sMul u v ihu ihv =>
    simp only [substExpr, symDiff, evalRat]
    have hsu := evalRat_substExpr env var g u
    have hsv := evalRat_substExpr env var g v
    have ht1 : RatQ.mul (evalRat env (symDiff (substExpr u var g) var))
                        (evalRat env (substExpr v var g)) ≈q
               RatQ.mul (RatQ.mul (evalRat (RatEnv.update env var (evalRat env g)) (symDiff u var))
                                  (evalRat (RatEnv.update env var (evalRat env g)) v))
                        (evalRat env (symDiff g var)) :=
      RatQ.eqv_trans (RatQ.mul_congr ihu hsv)
        (RatQ.eqv_trans (RatQ.mul_assoc _ _ _)
          (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.mul_comm _ _))
            (RatQ.eqv_symm (RatQ.mul_assoc _ _ _))))
    have ht2 : RatQ.mul (evalRat env (substExpr u var g))
                        (evalRat env (symDiff (substExpr v var g) var)) ≈q
               RatQ.mul (RatQ.mul (evalRat (RatEnv.update env var (evalRat env g)) u)
                                  (evalRat (RatEnv.update env var (evalRat env g)) (symDiff v var)))
                        (evalRat env (symDiff g var)) :=
      RatQ.eqv_trans (RatQ.mul_congr hsu ihv) (RatQ.eqv_symm (RatQ.mul_assoc _ _ _))
    exact RatQ.eqv_trans (RatQ.add_congr ht1 ht2) (RatQ.eqv_symm (RatQ.right_distrib _ _ _))
  | sPow u k ih =>
    cases k with
    | zero =>
      simp only [substExpr, symDiff, evalRat]
      exact RatQ.eqv_symm (RatQ.zero_mul _)
    | succ k =>
      simp only [substExpr, symDiff, evalRat]
      have hsu := evalRat_substExpr env var g u
      exact RatQ.eqv_trans
        (RatQ.mul_congr (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.pow_congr hsu k)) ih)
        (RatQ.eqv_symm (RatQ.mul_assoc _ _ _))
  | sIf op cl cr tb eb _ _ iht ihe =>
    simp only [substExpr, symDiff, evalRat]
    rw [evalCmpRat_congr op (evalRat_substExpr env var g cl) (evalRat_substExpr env var g cr)]
    cases evalCmpRat op (evalRat (RatEnv.update env var (evalRat env g)) cl)
                        (evalRat (RatEnv.update env var (evalRat env g)) cr)
    · exact ihe
    · exact iht

/-- Theorem 8 (C26): Piecewise branch preservation (`then` branch) — differentiating an `if`
    preserves the exact guard condition and evaluates the `then`-branch derivative when true. -/
theorem symDiff_piecewise_then_branch (env : RatEnv) (var : Nat)
    (op : CmpOp) (cl cr tb eb : SymExpr)
    (hcond : evalCmpRat op (evalRat env cl) (evalRat env cr) = true) :
    evalRat env (symDiff (.sIf op cl cr tb eb) var) = evalRat env (symDiff tb var) := by
  simp [symDiff, evalRat, hcond]

/-- Theorem 9 (C26): Piecewise branch preservation (`else` branch) — differentiating an `if`
    preserves the exact guard condition and evaluates the `else`-branch derivative when false. -/
theorem symDiff_piecewise_else_branch (env : RatEnv) (var : Nat)
    (op : CmpOp) (cl cr tb eb : SymExpr)
    (hcond : evalCmpRat op (evalRat env cl) (evalRat env cr) = false) :
    evalRat env (symDiff (.sIf op cl cr tb eb) var) = evalRat env (symDiff eb var) := by
  simp [symDiff, evalRat, hcond]

/-- Theorem 10 (C26 Negative Control — Zero Finite-Difference Drift):
    For `f(x) = x^3`, the central finite-difference numerator `f(x + h) - f(x - h)` differs from
    the exact derivative product `2h * (3x^2)` by `2h^3 ≠ 0` for EVERY non-zero step `h`,
    whereas symbolic AD and dual-number JVP compute `3x^2` with exact zero drift. -/
theorem finite_diff_cubic_has_nonzero_drift (x h : Int) (hh : h ≠ 0) :
    ((x + h) * (x + h) * (x + h) - (x - h) * (x - h) * (x - h)) ≠ (2 * h) * (3 * x * x) := by
  intro heq
  have c1 : h * x * x = x * x * h := by
    rw [Int.mul_comm h x, Int.mul_assoc, Int.mul_comm h x, ← Int.mul_assoc]
  have c2 : x * h * x = x * x * h := by
    rw [Int.mul_assoc, Int.mul_comm h x, ← Int.mul_assoc]
  have c3 : h * x * h = x * h * h := by
    rw [Int.mul_comm h x]
  have c4 : h * h * x = x * h * h := by
    rw [Int.mul_comm (h * h) x, ← Int.mul_assoc]
  have h1 : (x + h) * (x + h) * (x + h) =
            x * x * x + 3 * (x * x * h) + 3 * (x * h * h) + h * h * h := by
    simp only [Int.add_mul, Int.mul_add]
    rw [c1, c2, c3, c4]
    omega
  have h2 : (x - h) * (x - h) * (x - h) =
            x * x * x - 3 * (x * x * h) + 3 * (x * h * h) - h * h * h := by
    simp only [Int.sub_mul, Int.mul_sub]
    rw [c1, c2, c3, c4]
    omega
  have h3 : (2 * h) * (3 * x * x) = 6 * (x * x * h) := by
    calc
      (2 * h) * (3 * x * x) = 2 * (h * (3 * (x * x))) := by
        rw [Int.mul_assoc, Int.mul_assoc 3 x x]
      _ = 2 * (3 * ((x * x) * h)) := by
        congr 1
        rw [Int.mul_comm h (3 * (x * x)), Int.mul_assoc]
      _ = (2 * 3) * (x * x * h) := by rw [← Int.mul_assoc]
      _ = 6 * (x * x * h) := rfl
  have hzero : 2 * (h * h * h) = 0 := by
    rw [h1, h2, h3] at heq
    omega
  have hcube : h * h * h = 0 := by omega
  rcases Int.mul_eq_zero.mp hcube with hsq | h0
  · rcases Int.mul_eq_zero.mp hsq with h0 | h0 <;> exact hh h0
  · exact hh h0

/-- Theorem 11 (C26): Symbolic AD on `f(x) = x^3` has exact zero drift (`3 * x^2`). -/
theorem symbolic_ad_cubic_zero_drift (env : RatEnv) (var : Nat) :
    evalRat env (symDiff (.sPow (.sVar var) 3) var) ≈q
      RatQ.mul (RatQ.ofNat 3) (RatQ.pow (env var) 2) := by
  simp only [symDiff, beq_self_eq_true, ↓reduceIte, evalRat]
  exact RatQ.mul_one _

/-! ============================================================================
    PART 4: EXACT RATIONAL POLYNOMIALS & DEGREE-UNBOUNDED ANTIDERIVATIVES (C27)
    ============================================================================ -/

/-- One polynomial monomial term `coeff * x^deg` (`PolyTermIntegral` / `SymTerm`). -/
structure PolyTerm where
  coeff : RatQ
  deg : Nat

/-- Univariate rational polynomial represented as a sum of monomial terms. -/
abbrev RatPoly := List PolyTerm

/-- Evaluates a single monomial `t.coeff * x^(t.deg)`. -/
def evalPolyTerm (t : PolyTerm) (x : RatQ) : RatQ :=
  RatQ.mul t.coeff (RatQ.pow x t.deg)

/-- Evaluates a rational polynomial at `x`. -/
def evalPoly : RatPoly → RatQ → RatQ
  | [], _ => RatQ.zero
  | t :: ts, x => RatQ.add (evalPolyTerm t x) (evalPoly ts x)

/-- Exact polynomial addition via concatenation of terms. -/
def polyAdd (p q : RatPoly) : RatPoly := p ++ q

/-- Exact polynomial negation. -/
def polyNeg (p : RatPoly) : RatPoly := p.map (fun t => ⟨RatQ.neg t.coeff, t.deg⟩)

/-- Multiplies a polynomial by a single monomial term. -/
def polyMulTerm (t : PolyTerm) (q : RatPoly) : RatPoly :=
  q.map (fun s => ⟨RatQ.mul t.coeff s.coeff, t.deg + s.deg⟩)

/-- Exact polynomial multiplication. -/
def polyMul : RatPoly → RatPoly → RatPoly
  | [], _ => []
  | t :: ts, q => polyAdd (polyMulTerm t q) (polyMul ts q)

/-- Exact polynomial power `p^k` for arbitrary `k : Nat`. -/
def polyPow (p : RatPoly) : Nat → RatPoly
  | 0 => [⟨RatQ.one, 0⟩]
  | k + 1 => polyMul p (polyPow p k)

/-- Exact formal derivative of one monomial term. -/
def diffPolyTerm (t : PolyTerm) : PolyTerm :=
  match t.deg with
  | 0 => ⟨RatQ.zero, 0⟩
  | d + 1 => ⟨RatQ.mul t.coeff (RatQ.ofNat (d + 1)), d⟩

/-- Exact formal derivative of a polynomial. -/
def diffPoly (p : RatPoly) : RatPoly := p.map diffPolyTerm

/-- Degree-unbounded exact antiderivative of one monomial: `(c / (d + 1)) * x^(d + 1)`. -/
def integratePolyTerm (t : PolyTerm) : PolyTerm :=
  ⟨RatQ.divSucc t.coeff t.deg, t.deg + 1⟩

/-- Degree-unbounded exact antiderivative of a polynomial (`integrate_poly_terms`). -/
def integratePoly (p : RatPoly) : RatPoly := p.map integratePolyTerm

/-- Reifies a `RatPoly` back into a `SymExpr` in variable `var` (matching `sym_integrate_node`). -/
def polyToExpr (p : RatPoly) (var : Nat) : SymExpr :=
  match p with
  | [] => .sRat RatQ.zero
  | t :: ts => .sAdd (.sMul (.sRat t.coeff) (.sPow (.sVar var) t.deg)) (polyToExpr ts var)

theorem RatQ.pow_add (x : RatQ) (a b : Nat) :
    RatQ.pow x (a + b) ≈q RatQ.mul (RatQ.pow x a) (RatQ.pow x b) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact RatQ.eqv_symm (RatQ.one_mul _)
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [RatQ.pow]
    exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl x) ih) (RatQ.eqv_symm (RatQ.mul_assoc _ _ _))

/-- Theorem 12 (C27): Exact polynomial addition homomorphism. -/
theorem evalPoly_add (p q : RatPoly) (x : RatQ) :
    evalPoly (polyAdd p q) x ≈q RatQ.add (evalPoly p x) (evalPoly q x) := by
  induction p with
  | nil => exact RatQ.eqv_symm (RatQ.zero_add _)
  | cons t ts ih =>
    simp only [polyAdd, List.cons_append, evalPoly]
    exact RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) ih)
      (RatQ.eqv_symm (RatQ.add_assoc _ _ _))

/-- Theorem 13 (C27): Exact polynomial negation homomorphism. -/
theorem evalPoly_neg (p : RatPoly) (x : RatQ) :
    evalPoly (polyNeg p) x ≈q RatQ.neg (evalPoly p x) := by
  induction p with
  | nil => exact RatQ.eqv_refl _
  | cons t ts ih =>
    simp only [polyNeg, List.map_cons, evalPoly, evalPolyTerm]
    have h1 := RatQ.neg_mul_left t.coeff (RatQ.pow x t.deg)
    exact RatQ.eqv_trans (RatQ.add_congr h1 ih) (RatQ.neg_add_dist _ _)

/-- Theorem 14 (C27): Exact monomial-times-polynomial homomorphism. -/
theorem evalPoly_mulTerm (t : PolyTerm) (q : RatPoly) (x : RatQ) :
    evalPoly (polyMulTerm t q) x ≈q RatQ.mul (evalPolyTerm t x) (evalPoly q x) := by
  induction q with
  | nil =>
    simp only [polyMulTerm, List.map_nil, evalPoly]
    exact RatQ.eqv_symm (RatQ.mul_zero _)
  | cons s ss ih =>
    simp only [polyMulTerm, List.map_cons, evalPoly, evalPolyTerm]
    have hhead : RatQ.mul (RatQ.mul t.coeff s.coeff) (RatQ.pow x (t.deg + s.deg)) ≈q
                 RatQ.mul (RatQ.mul t.coeff (RatQ.pow x t.deg))
                          (RatQ.mul s.coeff (RatQ.pow x s.deg)) := by
      have hp := RatQ.mul_congr (RatQ.eqv_refl (RatQ.mul t.coeff s.coeff)) (RatQ.pow_add x t.deg s.deg)
      have hre : RatQ.mul (RatQ.mul t.coeff s.coeff) (RatQ.mul (RatQ.pow x t.deg) (RatQ.pow x s.deg)) ≈q
                 RatQ.mul (RatQ.mul t.coeff (RatQ.pow x t.deg)) (RatQ.mul s.coeff (RatQ.pow x s.deg)) :=
        RatQ.eqv_trans (RatQ.mul_assoc _ _ _)
          (RatQ.eqv_trans
            (RatQ.mul_congr (RatQ.eqv_refl t.coeff)
              (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc _ _ _))
                (RatQ.eqv_trans (RatQ.mul_congr (RatQ.mul_comm s.coeff (RatQ.pow x t.deg)) (RatQ.eqv_refl _))
                  (RatQ.mul_assoc _ _ _))))
            (RatQ.eqv_symm (RatQ.mul_assoc _ _ _)))
      exact RatQ.eqv_trans hp hre
    exact RatQ.eqv_trans (RatQ.add_congr hhead ih) (RatQ.eqv_symm (RatQ.left_distrib _ _ _))

/-- Theorem 15 (C27): Exact polynomial multiplication homomorphism. -/
theorem evalPoly_mul (p q : RatPoly) (x : RatQ) :
    evalPoly (polyMul p q) x ≈q RatQ.mul (evalPoly p x) (evalPoly q x) := by
  induction p with
  | nil =>
    simp only [polyMul, evalPoly]
    exact RatQ.eqv_symm (RatQ.zero_mul _)
  | cons t ts ih =>
    simp only [polyMul, evalPoly]
    exact RatQ.eqv_trans (evalPoly_add (polyMulTerm t q) (polyMul ts q) x)
      (RatQ.eqv_trans (RatQ.add_congr (evalPoly_mulTerm t q x) ih)
        (RatQ.eqv_symm (RatQ.right_distrib _ _ _)))

/-- Theorem 16 (C27): Exact polynomial power homomorphism for arbitrary `k : Nat`. -/
theorem evalPoly_pow (p : RatPoly) (k : Nat) (x : RatQ) :
    evalPoly (polyPow p k) x ≈q RatQ.pow (evalPoly p x) k := by
  induction k with
  | zero =>
    simp only [polyPow, evalPoly, evalPolyTerm, RatQ.pow]
    exact RatQ.eqv_trans (RatQ.add_zero _) (RatQ.mul_one _)
  | succ k ih =>
    simp only [polyPow, RatQ.pow]
    exact RatQ.eqv_trans (evalPoly_mul p (polyPow p k) x)
      (RatQ.mul_congr (RatQ.eqv_refl _) ih)

/-- Theorem 17 (C27): Single-term exact Fundamental Theorem of Calculus for EVERY degree `d : Nat`. -/
theorem diffPolyTerm_integratePolyTerm (t : PolyTerm) (x : RatQ) :
    evalPolyTerm (diffPolyTerm (integratePolyTerm t)) x ≈q evalPolyTerm t x := by
  simp only [integratePolyTerm, diffPolyTerm, evalPolyTerm]
  exact RatQ.mul_congr (RatQ.divSucc_mul_cancel t.coeff t.deg) (RatQ.eqv_refl _)

/-- Theorem 18 (C27): Degree-Unbounded Fundamental Theorem of Calculus on `RatPoly` —
    differentiating `integratePoly p` recovers `p` EXACTLY at every `x : RatQ` with zero degree cap. -/
theorem diffPoly_integratePoly_exact (p : RatPoly) (x : RatQ) :
    evalPoly (diffPoly (integratePoly p)) x ≈q evalPoly p x := by
  induction p with
  | nil => exact RatQ.eqv_refl _
  | cons t ts ih =>
    simp only [integratePoly, diffPoly, List.map_cons, evalPoly]
    exact RatQ.add_congr (diffPolyTerm_integratePolyTerm t x) ih

/-- Theorem 19 (C27): Explicit degree-unbounded monomial witness for arbitrary `n : Nat` (no cap). -/
theorem integratePoly_degree_unbounded (c : RatQ) (n : Nat) (x : RatQ) :
    evalPoly (diffPoly (integratePoly [⟨c, n⟩])) x ≈q RatQ.mul c (RatQ.pow x n) := by
  have h := diffPoly_integratePoly_exact [⟨c, n⟩] x
  exact RatQ.eqv_trans h (RatQ.add_zero _)

/-- Theorem 20 (C27): Reification `polyToExpr` preserves exact rational polynomial semantics. -/
theorem evalRat_polyToExpr (env : RatEnv) (var : Nat) (p : RatPoly) :
    evalRat env (polyToExpr p var) ≈q evalPoly p (env var) := by
  induction p with
  | nil => exact RatQ.eqv_refl _
  | cons t ts ih =>
    simp only [polyToExpr, evalRat, evalPoly, evalPolyTerm]
    exact RatQ.add_congr (RatQ.eqv_refl _) ih

/-- Theorem 21 (C27): Symbolic AST differentiation of `polyToExpr p var` equals `diffPoly p`. -/
theorem symDiff_polyToExpr_eq_diffPoly (env : RatEnv) (var : Nat) (p : RatPoly) :
    evalRat env (symDiff (polyToExpr p var) var) ≈q evalPoly (diffPoly p) (env var) := by
  induction p with
  | nil => exact RatQ.eqv_refl _
  | cons t ts ih =>
    rcases t with ⟨tc, td⟩
    simp only [polyToExpr, symDiff, evalRat, diffPoly, List.map_cons, evalPoly]
    have hterm :
        RatQ.add (RatQ.mul RatQ.zero (RatQ.pow (env var) td))
                 (RatQ.mul tc (evalRat env (symDiff (.sPow (.sVar var) td) var))) ≈q
        evalPolyTerm (diffPolyTerm ⟨tc, td⟩) (env var) := by
      cases td with
      | zero =>
        simp only [symDiff, evalRat, diffPolyTerm, evalPolyTerm, RatQ.pow]
        have hz1 := RatQ.zero_mul RatQ.one
        have hz2 := RatQ.mul_zero tc
        have hz3 := RatQ.zero_mul RatQ.one
        exact RatQ.eqv_trans (RatQ.add_congr hz1 hz2)
          (RatQ.eqv_trans (RatQ.add_zero _) (RatQ.eqv_symm hz3))
      | succ d =>
        simp only [symDiff, beq_self_eq_true, ↓reduceIte, evalRat, diffPolyTerm, evalPolyTerm]
        have hz1 := RatQ.zero_mul (RatQ.pow (env var) (d + 1))
        have hmul1 : RatQ.mul tc
                       (RatQ.mul (RatQ.mul (RatQ.ofNat (d + 1)) (RatQ.pow (env var) d)) RatQ.one) ≈q
                     RatQ.mul (RatQ.mul tc (RatQ.ofNat (d + 1))) (RatQ.pow (env var) d) :=
          RatQ.eqv_trans
            (RatQ.mul_congr (RatQ.eqv_refl tc) (RatQ.mul_one _))
            (RatQ.eqv_symm (RatQ.mul_assoc _ _ _))
        exact RatQ.eqv_trans (RatQ.add_congr hz1 hmul1) (RatQ.zero_add _)
    exact RatQ.add_congr hterm ih

/-- Theorem 22 (C27): End-to-End Symbolic FTC in `SymExpr` — symbolically differentiating the
    reified antiderivative `polyToExpr (integratePoly p) var` recovers `p` EXACTLY. -/
theorem symDiff_polyToExpr_integratePoly (env : RatEnv) (var : Nat) (p : RatPoly) :
    evalRat env (symDiff (polyToExpr (integratePoly p) var) var) ≈q evalPoly p (env var) :=
  RatQ.eqv_trans (symDiff_polyToExpr_eq_diffPoly env var (integratePoly p))
    (diffPoly_integratePoly_exact p (env var))

/-- Theorem 23 (C27): Exact antiderivatives satisfy `F(0) = 0` (matching `F(b) - F(0) + c0`). -/
theorem integratePoly_zero_at_origin (p : RatPoly) :
    evalPoly (integratePoly p) RatQ.zero ≈q RatQ.zero := by
  induction p with
  | nil => exact RatQ.eqv_refl _
  | cons t ts ih =>
    simp only [integratePoly, List.map_cons, evalPoly, evalPolyTerm, integratePolyTerm, RatQ.pow]
    have ht : RatQ.mul (RatQ.divSucc t.coeff t.deg) (RatQ.mul RatQ.zero (RatQ.pow RatQ.zero t.deg)) ≈q
              RatQ.zero :=
      RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.zero_mul _)) (RatQ.mul_zero _)
    exact RatQ.eqv_trans (RatQ.add_congr ht ih) (RatQ.add_zero _)

/-- Theorem 24 (C27): Linearity of exact symbolic polynomial integration. -/
theorem integratePoly_linear_add (p q : RatPoly) (x : RatQ) :
    evalPoly (integratePoly (polyAdd p q)) x ≈q
      RatQ.add (evalPoly (integratePoly p) x) (evalPoly (integratePoly q) x) := by
  unfold integratePoly polyAdd
  rw [List.map_append]
  exact evalPoly_add (p.map integratePolyTerm) (q.map integratePolyTerm) x

/-- Integer-carrier term integration (`integrate_poly_term` with `is_int_carrier = true`). -/
def integrateIntTerm (coeff : Int) (deg : Nat) : Option (Int × Nat) :=
  if coeff % ((deg + 1 : Nat) : Int) == 0 then
    some (coeff / ((deg + 1 : Nat) : Int), deg + 1)
  else
    none

/-- Theorem 25 (C27): Integer-carrier integration succeeds ONLY when `(deg + 1)` divides `coeff`
    evenly and recovers `coeff` exactly upon differentiation. -/
theorem integrateIntTerm_sound (coeff : Int) (deg : Nat) (q : Int) (d' : Nat)
    (h : integrateIntTerm coeff deg = some (q, d')) :
    d' = deg + 1 ∧ q * (d' : Int) = coeff := by
  unfold integrateIntTerm at h
  by_cases hrem : coeff % ((deg + 1 : Nat) : Int) = 0
  · have hb : (coeff % ((deg + 1 : Nat) : Int) == 0) = true := beq_iff_eq.mpr hrem
    rw [hb] at h
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hq, hd⟩
    refine ⟨hd.symm, ?_⟩
    rw [← hq, ← hd]
    have hed := Int.ediv_mul_add_emod coeff ((deg + 1 : Nat) : Int)
    rw [hrem, Int.add_zero] at hed
    exact hed
  · have hb : (coeff % ((deg + 1 : Nat) : Int) == 0) = false := beq_false_of_ne hrem
    rw [hb] at h
    simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

/-- Theorem 26 (C27): Integer-carrier integration fails closed (`none` / `#notInCarrier`) whenever
    `(deg + 1)` does not divide `coeff` evenly (e.g., `∫ x dx = x²/2 ∉ ℤ[x]`). -/
theorem integrateIntTerm_fail_closed (coeff : Int) (deg : Nat)
    (hndiv : coeff % ((deg + 1 : Nat) : Int) ≠ 0) :
    integrateIntTerm coeff deg = none := by
  unfold integrateIntTerm
  have hb : (coeff % ((deg + 1 : Nat) : Int) == 0) = false := beq_false_of_ne hndiv
  rw [hb]
  rfl

/-! ============================================================================
    PART 5: EXTENDED SYMBOLIC INTEGRANDS & FAIL-CLOSED `#noClosedForm` GATE (C27)
    ============================================================================ -/

/-- Elementary unary functions supported in Stage 1 symbolic AST (`lower_ad_sym_diff.zed`). -/
inductive ElemFn where
  | exp | sin | cos | log | sqrt

/-- Normative refusal reason carried in `#noClosedForm(why: ...)` (`opt/symbolic/integral.zed`). -/
inductive NoClosedFormReason where
  | notInCarrier | notElementary | outsideFragment

/-- Extended symbolic expression mirroring Stage 1 `SymNode` including division and elementary calls. -/
inductive ExtExpr where
  | eRat (q : RatQ)
  | eVar (id : Nat)
  | eNeg (u : ExtExpr)
  | eAdd (u v : ExtExpr)
  | eSub (u v : ExtExpr)
  | eMul (u v : ExtExpr)
  | eDiv (u v : ExtExpr)
  | ePow (u : ExtExpr) (k : Nat)
  | eCall1 (fn : ElemFn) (arg : ExtExpr)
  | eIf (op : CmpOp) (cl cr tb eb : ExtExpr)

/-- Closed-form symbolic antiderivative representation (`sym_integrate_node`). -/
inductive ExtAntideriv where
  | polyAnti (p : RatPoly)
  | elemExp (var : Nat)
  | elemNegCos (var : Nat)
  | elemSin (var : Nat)

/-- Result of Stage 1 symbolic integration: exact antiderivative or fail-closed `#noClosedForm`. -/
inductive IntegralOutcome where
  | ok (anti : ExtAntideriv)
  | noClosedForm (why : NoClosedFormReason)

/-- Exact polynomial extractor mirroring `node_to_poly` (`lower_ad_sym_int.zed`), degree-unbounded. -/
def extractPoly (e : ExtExpr) (var : Nat) : Option RatPoly :=
  match e with
  | .eRat q => some [⟨q, 0⟩]
  | .eVar id => if id == var then some [⟨RatQ.one, 1⟩] else none
  | .eNeg u => (extractPoly u var).map polyNeg
  | .eAdd u v =>
    match extractPoly u var, extractPoly v var with
    | some pu, some pv => some (polyAdd pu pv)
    | _, _ => none
  | .eSub u v =>
    match extractPoly u var, extractPoly v var with
    | some pu, some pv => some (polyAdd pu (polyNeg pv))
    | _, _ => none
  | .eMul u v =>
    match extractPoly u var, extractPoly v var with
    | some pu, some pv => some (polyMul pu pv)
    | _, _ => none
  | .ePow u k => (extractPoly u var).map (fun pu => polyPow pu k)
  | .eDiv _ _ => none
  | .eCall1 _ _ => none
  | .eIf _ _ _ _ _ => none

/-- Exact rational evaluator for polynomial-fragment `ExtExpr` (`none` outside polynomial ring). -/
def evalExtRat (env : RatEnv) : ExtExpr → Option RatQ
  | .eRat q => some q
  | .eVar id => some (env id)
  | .eNeg u => (evalExtRat env u).map RatQ.neg
  | .eAdd u v =>
    match evalExtRat env u, evalExtRat env v with
    | some a, some b => some (RatQ.add a b)
    | _, _ => none
  | .eSub u v =>
    match evalExtRat env u, evalExtRat env v with
    | some a, some b => some (RatQ.sub a b)
    | _, _ => none
  | .eMul u v =>
    match evalExtRat env u, evalExtRat env v with
    | some a, some b => some (RatQ.mul a b)
    | _, _ => none
  | .ePow u k => (evalExtRat env u).map (fun a => RatQ.pow a k)
  | .eDiv _ _ => none
  | .eCall1 _ _ => none
  | .eIf _ _ _ _ _ => none

/-- Stage 1 symbolic integrator mirroring `sym_integrate_node` (`lower_ad_sym_int.zed`). -/
def symIntegrateExt (e : ExtExpr) (var : Nat) : IntegralOutcome :=
  match extractPoly e var with
  | some p => .ok (.polyAnti (integratePoly p))
  | none =>
    match e with
    | .eCall1 .exp (.eVar id) =>
      if id == var then .ok (.elemExp var) else .noClosedForm .outsideFragment
    | .eCall1 .sin (.eVar id) =>
      if id == var then .ok (.elemNegCos var) else .noClosedForm .outsideFragment
    | .eCall1 .cos (.eVar id) =>
      if id == var then .ok (.elemSin var) else .noClosedForm .outsideFragment
    | .eCall1 _ _ => .noClosedForm .notElementary
    | .eDiv _ _ => .noClosedForm .notElementary
    | _ => .noClosedForm .outsideFragment

/-- Theorem 27 (C27): Polynomial extraction soundness — whenever `extractPoly e var = some p`,
    `e` evaluates identically to `evalPoly p (env var)`. -/
theorem extractPoly_sound (env : RatEnv) (var : Nat) (e : ExtExpr) :
    ∀ p : RatPoly, extractPoly e var = some p →
      ∃ v : RatQ, evalExtRat env e = some v ∧ v ≈q evalPoly p (env var) := by
  induction e with
  | eRat q =>
    intro p hp
    simp only [extractPoly, Option.some.injEq] at hp
    subst hp
    refine ⟨q, rfl, ?_⟩
    simp only [evalPoly, evalPolyTerm, RatQ.pow]
    exact RatQ.eqv_symm (RatQ.eqv_trans (RatQ.add_zero _) (RatQ.mul_one q))
  | eVar id =>
    intro p hp
    unfold extractPoly at hp
    cases hid : (id == var) with
    | false => simp [hid] at hp
    | true =>
      simp [hid] at hp
      subst hp
      have heq : id = var := beq_iff_eq.mp hid
      subst heq
      refine ⟨env id, rfl, ?_⟩
      simp only [evalPoly, evalPolyTerm, RatQ.pow]
      exact RatQ.eqv_symm
        (RatQ.eqv_trans (RatQ.add_zero _)
          (RatQ.eqv_trans (RatQ.one_mul _) (RatQ.mul_one _)))
  | eNeg u ih =>
    intro p hp
    unfold extractPoly at hp
    cases hu : extractPoly u var with
    | none => simp [hu] at hp
    | some pu =>
      simp [hu] at hp
      subst hp
      rcases ih pu hu with ⟨vu, hevu, hq⟩
      refine ⟨RatQ.neg vu, ?_, RatQ.eqv_trans (RatQ.neg_congr hq) (RatQ.eqv_symm (evalPoly_neg pu _))⟩
      simp [evalExtRat, hevu]
  | eAdd u v ihu ihv =>
    intro p hp
    unfold extractPoly at hp
    cases hu : extractPoly u var with
    | none => simp [hu] at hp
    | some pu =>
      cases hv : extractPoly v var with
      | none => simp [hu, hv] at hp
      | some pv =>
        simp [hu, hv] at hp
        subst hp
        rcases ihu pu hu with ⟨vu, hevu, hqu⟩
        rcases ihv pv hv with ⟨vv, hevv, hqv⟩
        refine ⟨RatQ.add vu vv, ?_,
          RatQ.eqv_trans (RatQ.add_congr hqu hqv) (RatQ.eqv_symm (evalPoly_add pu pv _))⟩
        simp [evalExtRat, hevu, hevv]
  | eSub u v ihu ihv =>
    intro p hp
    unfold extractPoly at hp
    cases hu : extractPoly u var with
    | none => simp [hu] at hp
    | some pu =>
      cases hv : extractPoly v var with
      | none => simp [hu, hv] at hp
      | some pv =>
        simp [hu, hv] at hp
        subst hp
        rcases ihu pu hu with ⟨vu, hevu, hqu⟩
        rcases ihv pv hv with ⟨vv, hevv, hqv⟩
        refine ⟨RatQ.sub vu vv, ?_, ?_⟩
        · simp [evalExtRat, hevu, hevv]
        · unfold RatQ.sub
          exact RatQ.eqv_trans
            (RatQ.add_congr hqu (RatQ.eqv_trans (RatQ.neg_congr hqv) (RatQ.eqv_symm (evalPoly_neg pv _))))
            (RatQ.eqv_symm (evalPoly_add pu (polyNeg pv) _))
  | eMul u v ihu ihv =>
    intro p hp
    unfold extractPoly at hp
    cases hu : extractPoly u var with
    | none => simp [hu] at hp
    | some pu =>
      cases hv : extractPoly v var with
      | none => simp [hu, hv] at hp
      | some pv =>
        simp [hu, hv] at hp
        subst hp
        rcases ihu pu hu with ⟨vu, hevu, hqu⟩
        rcases ihv pv hv with ⟨vv, hevv, hqv⟩
        refine ⟨RatQ.mul vu vv, ?_,
          RatQ.eqv_trans (RatQ.mul_congr hqu hqv) (RatQ.eqv_symm (evalPoly_mul pu pv _))⟩
        simp [evalExtRat, hevu, hevv]
  | ePow u k ih =>
    intro p hp
    unfold extractPoly at hp
    cases hu : extractPoly u var with
    | none => simp [hu] at hp
    | some pu =>
      simp [hu] at hp
      subst hp
      rcases ih pu hu with ⟨vu, hevu, hqu⟩
      refine ⟨RatQ.pow vu k, ?_,
        RatQ.eqv_trans (RatQ.pow_congr hqu k) (RatQ.eqv_symm (evalPoly_pow pu k _))⟩
      simp [evalExtRat, hevu]
  | eDiv _ _ =>
    intro p hp; simp [extractPoly] at hp
  | eCall1 _ _ =>
    intro p hp; simp [extractPoly] at hp
  | eIf _ _ _ _ _ =>
    intro p hp; simp [extractPoly] at hp

/-- Theorem 28 (C27): End-to-End Polynomial Integration Soundness — whenever `symIntegrateExt e var`
    returns `.ok (.polyAnti F)`, differentiating `F` recovers the exact value of `e` at every `env`. -/
theorem symIntegrateExt_poly_sound (env : RatEnv) (var : Nat) (e : ExtExpr) (F : RatPoly)
    (h : symIntegrateExt e var = .ok (.polyAnti F)) :
    ∃ v : RatQ, evalExtRat env e = some v ∧ evalPoly (diffPoly F) (env var) ≈q v := by
  unfold symIntegrateExt at h
  cases hex : extractPoly e var with
  | some p =>
    simp [hex] at h
    subst h
    rcases extractPoly_sound env var e p hex with ⟨v, hev, hqv⟩
    exact ⟨v, hev, RatQ.eqv_trans (diffPoly_integratePoly_exact p (env var)) (RatQ.eqv_symm hqv)⟩
  | none =>
    simp [hex] at h
    cases e with
    | eCall1 fn arg =>
      cases fn <;> cases arg <;> simp at h
      · split at h <;> cases h
      · split at h <;> cases h
      · split at h <;> cases h
    | eDiv _ _ => simp at h
    | _ => simp at h

/-- Theorem 29 (C27 Fail-Closed): Gaussian integrand `exp(x^2)` is refused with `#noClosedForm`. -/
theorem symIntegrateExt_exp_x_sq_refused (var : Nat) :
    symIntegrateExt (.eCall1 .exp (.ePow (.eVar var) 2)) var = .noClosedForm .notElementary := rfl

/-- Theorem 30 (C27 Fail-Closed): Sinc integrand `sin(x) / x` is refused with `#noClosedForm`. -/
theorem symIntegrateExt_sinc_refused (var : Nat) :
    symIntegrateExt (.eDiv (.eCall1 .sin (.eVar var)) (.eVar var)) var =
      .noClosedForm .notElementary := rfl

/-- Theorem 31 (C27 Fail-Closed): Logarithmic integral `1 / log(x)` is refused with `#noClosedForm`. -/
theorem symIntegrateExt_inv_log_refused (var : Nat) :
    symIntegrateExt (.eDiv (.eRat RatQ.one) (.eCall1 .log (.eVar var))) var =
      .noClosedForm .notElementary := rfl

/-- Theorem 32 (C27 Fail-Closed): Elliptic integrand `sqrt(1 + x^3)` is refused with `#noClosedForm`. -/
theorem symIntegrateExt_elliptic_refused (var : Nat) :
    symIntegrateExt (.eCall1 .sqrt (.eAdd (.eRat RatQ.one) (.ePow (.eVar var) 3))) var =
      .noClosedForm .notElementary := rfl

/-- Theorem 33 (C27 Fail-Closed): Any division integrand fails closed with `#noClosedForm`. -/
theorem symIntegrateExt_div_refused (u v : ExtExpr) (var : Nat) :
    symIntegrateExt (.eDiv u v) var = .noClosedForm .notElementary := rfl

/-- Theorem 34 (C27 Fail-Closed): Any composite elementary call `fn(u^k)`
    fails closed with `#noClosedForm` (never returns a bogus approximation). -/
theorem symIntegrateExt_elem_pow_refused (fn : ElemFn) (u : ExtExpr) (k var : Nat) :
    symIntegrateExt (.eCall1 fn (.ePow u k)) var = .noClosedForm .notElementary := by
  cases fn <;> rfl

/-- Theorem 35 (C27 Fail-Closed): Piecewise `if` integrands fail closed with `#noClosedForm`. -/
theorem symIntegrateExt_if_refused (op : CmpOp) (cl cr tb eb : ExtExpr) (var : Nat) :
    symIntegrateExt (.eIf op cl cr tb eb) var = .noClosedForm .outsideFragment := rfl

/-! ============================================================================
    PART 6: STAGE 1 STATIC CHECK GATE & COMBINED C26/C27 MASTER SOUNDNESS
    ============================================================================ -/

/-- Stage 1 AD/integral call kind (`lower_ad_sym.zed`, `lower_ad_sym_int.zed`). -/
inductive Stage1CalculusOp where
  | opGrad
  | opJvp
  | opVjp
  | opIntegral

/-- Stage 1 static check outcome for AD and integral calls (zero finite-difference fallback). -/
inductive StaticGateOutcome where
  | gateOk
  | gateErrUnsupportedAd
  | gateErrNoClosedForm (why : NoClosedFormReason)

/-- Models `sym_check_ad_call` + `lower_ad_grad_curried` + `lower_ad_symbolic_ext`:
    - Opaque/dynamic callable (`none`) is ALWAYS rejected fail-closed (no finite-difference fallback).
    - `integral` passes iff `symIntegrateExt` returns `.ok _`; otherwise rejects with `#noClosedForm`.
    - `grad`/`jvp`/`vjp` pass iff a symbolic expression is lifted. -/
def stage1StaticCalculusGate (op : Stage1CalculusOp) (lifted : Option ExtExpr) (var : Nat) :
    StaticGateOutcome :=
  match lifted with
  | none =>
    match op with
    | .opIntegral => .gateErrNoClosedForm .outsideFragment
    | _ => .gateErrUnsupportedAd
  | some e =>
    match op with
    | .opIntegral =>
      match symIntegrateExt e var with
      | .ok _ => .gateOk
      | .noClosedForm why => .gateErrNoClosedForm why
    | _ => .gateOk

/-- Theorem 36 (C26/C27 Gate): Opaque dynamic `grad`/`jvp`/`vjp` NEVER falls back to finite
    differences — fails closed with `gateErrUnsupportedAd`. -/
theorem stage1_opaque_ad_fail_closed (op : Stage1CalculusOp) (var : Nat)
    (hnotInt : op ≠ .opIntegral) :
    stage1StaticCalculusGate op none var = .gateErrUnsupportedAd := by
  cases op with
  | opGrad => rfl
  | opJvp => rfl
  | opVjp => rfl
  | opIntegral => exact absurd rfl hnotInt

/-- Theorem 37 (C27 Gate): Static gate accepts `integral(e)` iff `symIntegrateExt e var` succeeds;
    any `#noClosedForm` refusal is propagated fail-closed. -/
theorem stage1_integral_gate_sound (e : ExtExpr) (var : Nat) :
    stage1StaticCalculusGate .opIntegral (some e) var = .gateOk ↔
      ∃ anti : ExtAntideriv, symIntegrateExt e var = .ok anti := by
  simp only [stage1StaticCalculusGate]
  cases h : symIntegrateExt e var with
  | ok anti =>
    constructor
    · intro _; exact ⟨anti, rfl⟩
    · intro _; rfl
  | noClosedForm why =>
    constructor
    · intro hok; cases hok
    · intro ⟨_, hbad⟩; cases hbad

/-- Theorem 38 (Master C26 & C27 Soundness Theorem):
    Simultaneously certifies:
    (1) Exact dual-number JVP equals symbolic derivative × `dx`,
    (2) Exact reverse-mode VJP satisfies forward-reverse adjoint duality,
    (3) Exact symbolic chain rule holds for arbitrary composition `f(g(x))`,
    (4) Degree-unbounded polynomial antiderivative differentiation recovers `p` in `SymExpr`,
    (5) Non-elementary integrands (`exp(x^2)`, `sin(x)/x`) fail closed with `#noClosedForm`, and
    (6) Central finite differences exhibit strictly non-zero drift on `x^3` for all `h ≠ 0`. -/
theorem stage1_c26_c27_master_soundness
    (env : RatEnv) (var : Nat) (dx cot : RatQ) (e g : SymExpr) (p : RatPoly)
    (x h : Int) (hh : h ≠ 0) :
    ((evalDual env var dx e).tan ≈q RatQ.mul (evalRat env (symDiff e var)) dx) ∧
    (RatQ.mul cot (evalDual env var dx e).tan ≈q RatQ.mul (evalVjp env var e cot) dx) ∧
    (evalRat env (symDiff (substExpr e var g) var) ≈q
      RatQ.mul (evalRat (RatEnv.update env var (evalRat env g)) (symDiff e var))
               (evalRat env (symDiff g var))) ∧
    (evalRat env (symDiff (polyToExpr (integratePoly p) var) var) ≈q evalPoly p (env var)) ∧
    (symIntegrateExt (.eCall1 .exp (.ePow (.eVar var) 2)) var = .noClosedForm .notElementary) ∧
    (symIntegrateExt (.eDiv (.eCall1 .sin (.eVar var)) (.eVar var)) var = .noClosedForm .notElementary) ∧
    (((x + h) * (x + h) * (x + h) - (x - h) * (x - h) * (x - h)) ≠ (2 * h) * (3 * x * x)) :=
  ⟨evalDual_tangent_eq_symDiff_mul env var dx e,
   jvp_vjp_adjoint_identity env var dx cot e,
   symDiff_subst_chain_rule env var g e,
   symDiff_polyToExpr_integratePoly env var p,
   symIntegrateExt_exp_x_sq_refused var,
   symIntegrateExt_sinc_refused var,
   finite_diff_cubic_has_nonzero_drift x h hh⟩

end ZedVerify.Stage1C26C27SymbolicAdIntegralSound
