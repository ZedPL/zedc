/-
  Wave 62 — Stage 1 C27 & C26 Symbolic Antiderivative `integral(f)(x, c) = F(x) + c`,
  BigInt-Safe Integer Polynomial Emission, Exact Integer-Carrier `#noClosedForm` Gate,
  `log(|x|)` Signed-Domain Soundness, and `SymAst` DAG Memoization Equivalence
  (`verify/lean/Stage1C27SymbolicIntegralBigIntSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`, `C27`, and `C26`):
  This standalone, zero-trust Lean 4.36 formalization models and machine-checks the
  five core soundness obligations for Zed Stage 1 symbolic integration and AD:
    1. Exact symbolic antiderivative `integral(f)(x, c) = F(x) + c`:
       Fundamental Theorem of Calculus `d/dx (F(x) + c) = f(x)` for arbitrary-degree
       rational polynomials, `F(0) = 0` normalization, constant-of-integration `c`
       cancellation in definite integrals `F(b) - F(a)`, additivity, antisymmetry,
       and linearity.
    2. BigInt-safe integer polynomial emission (`emit_sym_int_integral` /
       `emit_scaled_poly_at`):
       Exact LCM scaling `L = lcm_i (d_i + 1)` and arbitrary-precision BigInt
       evaluation `evalScaledBigInt p L x`, proving exact equality with rational
       antiderivatives without overflow, together with concrete counterexamples
       refuting fixed-width 64-bit two's-complement (`i64`) emission on both
       high-degree (`11 * x^10` at `x = 100`) and intermediate-LCM overflow cases.
    3. Exact integer-carrier `#noClosedForm` gate for fractional coefficients:
       Like-degree polynomial normalization followed by exact divisibility checking
       `(d + 1) | c`, proving that admitted polynomials yield exact `Z[x]`
       antiderivatives for all `x, c : Int`, while fractional antiderivatives
       (`x -> x^2/2`, `x^2 -> x^3/3`) fail closed with `#noClosedForm` rather than
       silently truncating under `IR_DIV`.
    4. `log(|x|)` signed-domain soundness for `1/x` and linear reciprocals
       `c / (a * x + b)`:
       Proving that `log(|a * x + b|)` is in-domain on both connected components
       `a * x + b > 0` and `a * x + b < 0`, differentiates to `a / (a * x + b)` on
       both branches, and rejects intervals crossing the pole `a * x + b = 0`; with
       concrete counterexamples refuting raw `log(x)` on `x < 0` and naive
       definite integration across `0`.
    5. `SymAst` DAG memoization equivalence & complexity separation (C26):
       Formalizing the append-only flat-arena `SymAst` DAG, arena monotonicity,
       unmemoized vs. memoized symbolic differentiation, proving full semantic
       equivalence on every well-formed DAG, and constructively proving exponential
       `2^(k + 1) - 1` visit blowup on unmemoized `k`-level diamond DAGs vs. linear
       `k + 1` unique visits under memoization.

  Aligned with Stage 1 implementation files:
    - `zed/selfhost/stage1_driver/lower_ad_sym_int.zed`
    - `zed/selfhost/stage1_driver/lower_ad_sym_diff.zed`
    - `zed/selfhost/stage1_driver/lower_ad_sym_emit.zed`
    - `zed/selfhost/stage1_driver/lower_ad_integral.zed`

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`,
  zero `implemented_by`, zero `extern`, zero `partial`, zero `native_decide`,
  zero `Lean.ofReduceBool`. Verified under `lean --trust=0 -DwarningAsError=true`
  and `leanchecker --fresh`.
-/

namespace ZedVerify.Stage1C27SymbolicIntegralBigIntSound

/-! ## 1. Exact Rational Field Arithmetic (`RatQ`) and Ring/Field Laws -/

/-- Exact rational number `num / den` with strictly positive denominator. -/
structure RatQ where
  num : Int
  den : Int
  den_pos : 0 < den
  deriving DecidableEq, Repr

/-- Cross-multiplication equivalence `a.num * b.den = b.num * a.den`. -/
def qEq (a b : RatQ) : Prop :=
  a.num * b.den = b.num * a.den

infix:50 " ≈q " => qEq

/-- Decidable boolean check for rational equivalence. -/
def qEqBool (a b : RatQ) : Bool :=
  decide (a.num * b.den = b.num * a.den)

theorem qEqBool_eq_true_iff (a b : RatQ) : qEqBool a b = true ↔ a ≈q b := by
  simp [qEqBool, qEq]

/-- Rational zero `0 / 1`. -/
def qZero : RatQ := ⟨0, 1, by omega⟩

/-- Rational one `1 / 1`. -/
def qOne : RatQ := ⟨1, 1, by omega⟩

/-- Embed an arbitrary-precision integer `n : Int` as `n / 1`. -/
def qOfInt (n : Int) : RatQ := ⟨n, 1, by omega⟩

/-- Embed a natural number `n : Nat` as `n / 1`. -/
def qOfNat (n : Nat) : RatQ := ⟨(n : Int), 1, by omega⟩

/-- Construct `n / (d + 1)` safely for any `n : Int`, `d : Nat`. -/
def qOfIntDivSucc (n : Int) (d : Nat) : RatQ :=
  ⟨n, (d + 1 : Int), by omega⟩

/-- Exact rational negation `-(num / den) = (-num) / den`. -/
def qNeg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

/-- Exact rational addition `a + b`. -/
def qAdd (a b : RatQ) : RatQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational subtraction `a - b`. -/
def qSub (a b : RatQ) : RatQ :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational multiplication `a * b`. -/
def qMul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational division by a nonzero positive natural `k + 1`. -/
def qDivSucc (a : RatQ) (k : Nat) : RatQ :=
  ⟨a.num, a.den * (k + 1 : Int), Int.mul_pos a.den_pos (by omega)⟩

/-- Exact rational multiplicative inverse (returns `none` iff `a.num = 0`). -/
def qInv (a : RatQ) : Option RatQ :=
  if hpos : 0 < a.num then
    some ⟨a.den, a.num, hpos⟩
  else if hneg : a.num < 0 then
    some ⟨-a.den, -a.num, by omega⟩
  else
    none

/-- Exact rational division `a / b` (returns `none` iff `b.num = 0`). -/
def qDiv (a b : RatQ) : Option RatQ :=
  match qInv b with
  | none => none
  | some bi => some (qMul a bi)

/-- Exact rational natural-number power `a^k`. -/
def qPow (a : RatQ) : Nat → RatQ
  | 0 => qOne
  | k + 1 => qMul a (qPow a k)

/-- Exact rational absolute value `|num| / den`. -/
def qAbs (a : RatQ) : RatQ :=
  ⟨if a.num < 0 then -a.num else a.num, a.den, a.den_pos⟩

/-- Exact strict positivity predicate `0 < a` (since `0 < a.den`, equivalent to `0 < a.num`). -/
def qIsPos (a : RatQ) : Bool := decide (0 < a.num)

/-- Exact strict negativity predicate `a < 0`. -/
def qIsNeg (a : RatQ) : Bool := decide (a.num < 0)

/-- Exact non-zero predicate `a ≠ 0`. -/
def qIsNonZero (a : RatQ) : Bool := decide (a.num ≠ 0)

/-- Exact GCD normalization mirroring `q_norm` in `lower_ad_sym_diff.zed`. -/
def qNorm (a : RatQ) : RatQ :=
  let gNat := Nat.gcd a.num.natAbs a.den.natAbs
  if hg : 0 < gNat then
    let g : Int := (gNat : Int)
    ⟨a.num / g, a.den / g, by
      have hdpos : 0 < a.den := a.den_pos
      have hdvdNat : gNat ∣ a.den.natAbs := Nat.gcd_dvd_right _ _
      have hg_le_den : gNat ≤ a.den.natAbs := Nat.le_of_dvd (by omega) hdvdNat
      have hg_pos : (0 : Int) < g := by omega
      have hden_ge : g ≤ a.den := by omega
      exact Int.ediv_pos_of_pos_of_dvd hdpos (by omega) (by
        have h1 : (gNat : Int) ∣ (a.den.natAbs : Int) := Int.ofNat_dvd.mpr hdvdNat
        have h2 : (a.den.natAbs : Int) = a.den := by omega
        rw [h2] at h1
        exact h1)⟩
  else
    a

theorem qEq_refl (a : RatQ) : a ≈q a := rfl

theorem qEq_symm {a b : RatQ} (h : a ≈q b) : b ≈q a := h.symm

theorem qEq_trans {a b c : RatQ} (hab : a ≈q b) (hbc : b ≈q c) : a ≈q c := by
  unfold qEq at *
  have hb : b.den ≠ 0 := by have := b.den_pos; omega
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem qNorm_eq (a : RatQ) : qNorm a ≈q a := by
  unfold qNorm qEq
  dsimp only
  split
  · rename_i hg
    let gNat := Nat.gcd a.num.natAbs a.den.natAbs
    have hdvd1 : (gNat : Int) ∣ a.num := by
      have h := Nat.gcd_dvd_left a.num.natAbs a.den.natAbs
      exact Int.ofNat_dvd_left.mpr h
    have hdvd2 : (gNat : Int) ∣ a.den := by
      have h := Nat.gcd_dvd_right a.num.natAbs a.den.natAbs
      exact Int.ofNat_dvd_left.mpr h
    rcases hdvd1 with ⟨k1, hk1⟩
    rcases hdvd2 with ⟨k2, hk2⟩
    have hg0 : (gNat : Int) ≠ 0 := by omega
    have hdiv1 : a.num / (gNat : Int) = k1 := by
      rw [hk1, Int.mul_ediv_cancel_left k1 hg0]
    have hdiv2 : a.den / (gNat : Int) = k2 := by
      rw [hk2, Int.mul_ediv_cancel_left k2 hg0]
    dsimp only
    rw [hdiv1, hdiv2, hk1, hk2]
    rw [Int.mul_left_comm, ← Int.mul_assoc]
  · rfl

theorem qNeg_congr {a b : RatQ} (h : a ≈q b) : qNeg a ≈q qNeg b := by
  unfold qEq qNeg at *
  simp only [Int.neg_mul]
  exact congrArg Neg.neg h

theorem qAdd_congr {a1 a2 b1 b2 : RatQ} (ha : a1 ≈q a2) (hb : b1 ≈q b2) :
    qAdd a1 b1 ≈q qAdd a2 b2 := by
  unfold qEq qAdd at *
  dsimp only
  rw [Int.add_mul, Int.add_mul]
  have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc a1.num * b1.den * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm b1.den a2.den, ← Int.mul_assoc]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by
            rw [Int.mul_assoc, Int.mul_comm b1.den b2.den, Int.mul_left_comm a1.den b2.den, ← Int.mul_assoc]
  have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc b1.num * a1.den * (a2.den * b2.den)
        = (b1.num * b2.den) * (a1.den * a2.den) := by
            rw [Int.mul_assoc, Int.mul_comm a2.den b2.den, Int.mul_left_comm a1.den b2.den, ← Int.mul_assoc]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by
            rw [Int.mul_assoc, Int.mul_comm a1.den a2.den, Int.mul_left_comm b1.den a2.den,
                Int.mul_comm b1.den a1.den, ← Int.mul_assoc]
  rw [h1, h2]

theorem qSub_congr {a1 a2 b1 b2 : RatQ} (ha : a1 ≈q a2) (hb : b1 ≈q b2) :
    qSub a1 b1 ≈q qSub a2 b2 := by
  unfold qEq qSub at *
  dsimp only
  rw [Int.sub_mul, Int.sub_mul]
  have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc a1.num * b1.den * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm b1.den a2.den, ← Int.mul_assoc]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by
            rw [Int.mul_assoc, Int.mul_comm b1.den b2.den, Int.mul_left_comm a1.den b2.den, ← Int.mul_assoc]
  have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc b1.num * a1.den * (a2.den * b2.den)
        = (b1.num * b2.den) * (a1.den * a2.den) := by
            rw [Int.mul_assoc, Int.mul_comm a2.den b2.den, Int.mul_left_comm a1.den b2.den, ← Int.mul_assoc]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by
            rw [Int.mul_assoc, Int.mul_comm a1.den a2.den, Int.mul_left_comm b1.den a2.den,
                Int.mul_comm b1.den a1.den, ← Int.mul_assoc]
  rw [h1, h2]

theorem qMul_congr {a1 a2 b1 b2 : RatQ} (ha : a1 ≈q a2) (hb : b1 ≈q b2) :
    qMul a1 b1 ≈q qMul a2 b2 := by
  unfold qEq qMul at *
  dsimp only
  calc a1.num * b1.num * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm b1.num a2.den, ← Int.mul_assoc]
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (a1.den * b1.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm a1.den b2.num, ← Int.mul_assoc]

theorem qPow_congr {a b : RatQ} (h : a ≈q b) : ∀ k : Nat, qPow a k ≈q qPow b k
  | 0 => qEq_refl qOne
  | k + 1 => qMul_congr h (qPow_congr h k)

theorem qAdd_comm (a b : RatQ) : qAdd a b ≈q qAdd b a := by
  unfold qEq qAdd
  dsimp only
  rw [Int.add_comm (a.num * b.den), Int.mul_comm a.den b.den]

theorem qAdd_assoc (a b c : RatQ) : qAdd (qAdd a b) c ≈q qAdd a (qAdd b c) := by
  unfold qEq qAdd
  dsimp only
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
            a.num * (b.den * c.den) * (a.den * b.den * c.den) := by
    rw [Int.mul_assoc a.num b.den c.den, Int.mul_assoc a.den b.den c.den]
  have h2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
            b.num * c.den * a.den * (a.den * b.den * c.den) := by
    rw [Int.mul_right_comm b.num a.den c.den, Int.mul_assoc a.den b.den c.den]
  have h3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
            c.num * b.den * a.den * (a.den * b.den * c.den) := by
    rw [Int.mul_comm a.den b.den, ← Int.mul_assoc c.num b.den a.den]
    rw [Int.mul_comm b.den a.den, Int.mul_assoc a.den b.den c.den]
  rw [h1, h2, h3, Int.add_assoc, Int.add_mul (b.num * c.den) (c.num * b.den) a.den,
      Int.add_mul (b.num * c.den * a.den) (c.num * b.den * a.den)]

theorem qAdd_zero_left (a : RatQ) : qAdd qZero a ≈q a := by
  unfold qEq qAdd qZero
  simp

theorem qAdd_zero_right (a : RatQ) : qAdd a qZero ≈q a := by
  unfold qEq qAdd qZero
  simp

theorem qAdd_neg_cancel (a : RatQ) : qAdd a (qNeg a) ≈q qZero := by
  unfold qEq qAdd qNeg qZero
  simp only [Int.neg_mul, Int.mul_one, Int.zero_mul]
  omega

theorem qSub_eq_add_neg (a b : RatQ) : qSub a b ≈q qAdd a (qNeg b) := by
  unfold qEq qSub qAdd qNeg
  dsimp only
  rw [Int.neg_mul, Int.sub_eq_add_neg]

theorem qSub_self (a : RatQ) : qSub a a ≈q qZero := by
  unfold qEq qSub qZero
  simp

theorem qSub_zero_right (a : RatQ) : qSub a qZero ≈q a := by
  unfold qEq qSub qZero
  simp

theorem qSub_add_cancel (a b : RatQ) : qAdd (qSub a b) b ≈q a := by
  unfold qEq qAdd qSub
  dsimp only
  rw [Int.sub_mul, Int.mul_assoc a.den b.den b.den]
  have h : b.num * a.den * b.den = b.num * (a.den * b.den) := by
    rw [Int.mul_assoc]
  rw [h, Int.sub_add_cancel]
  rw [Int.mul_assoc a.num b.den b.den, Int.mul_right_comm a.num (b.den * b.den) a.den, Int.mul_assoc]

theorem qAdd_sub_cancel (a b : RatQ) : qSub (qAdd a b) b ≈q a := by
  unfold qEq qAdd qSub
  dsimp only
  rw [Int.add_mul, Int.mul_assoc a.den b.den b.den]
  have h : b.num * a.den * b.den = b.num * (a.den * b.den) := by
    rw [Int.mul_assoc]
  rw [h, Int.add_sub_cancel]
  rw [Int.mul_assoc a.num b.den b.den, Int.mul_right_comm a.num (b.den * b.den) a.den, Int.mul_assoc]

theorem qSub_const_cancel (a b c : RatQ) :
    qSub (qAdd a c) (qAdd b c) ≈q qSub a b := by
  unfold qEq qSub qAdd
  dsimp only
  have hL :
      ((a.num * c.den + c.num * a.den) * (b.den * c.den) -
       (b.num * c.den + c.num * b.den) * (a.den * c.den)) * (a.den * b.den) =
      (a.num * b.den - b.num * a.den) * (c.den * c.den) * (a.den * b.den) := by
    rw [Int.add_mul, Int.add_mul]
    have t1 : a.num * c.den * (b.den * c.den) = a.num * b.den * (c.den * c.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm c.den b.den, ← Int.mul_assoc]
    have t2 : b.num * c.den * (a.den * c.den) = b.num * a.den * (c.den * c.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm c.den a.den, ← Int.mul_assoc]
    have t3 : c.num * a.den * (b.den * c.den) = c.num * b.den * (a.den * c.den) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm a.den b.den]
    rw [t1, t2, t3]
    have hcancel : ∀ x y z : Int, (x + z) - (y + z) = x - y := by intro x y z; omega
    rw [hcancel, ← Int.sub_mul]
  rw [hL]
  rw [Int.mul_assoc (a.num * b.den - b.num * a.den)]
  congr 1
  calc c.den * c.den * (a.den * b.den)
      = a.den * c.den * (b.den * c.den) := by
          rw [Int.mul_comm (c.den * c.den), Int.mul_assoc, Int.mul_left_comm b.den c.den,
              ← Int.mul_assoc]

theorem qSub_antisymm (a b : RatQ) : qSub b a ≈q qNeg (qSub a b) := by
  unfold qEq qSub qNeg
  dsimp only
  have h1 : (b.num * a.den - a.num * b.den) = -(a.num * b.den - b.num * a.den) := by omega
  rw [h1, Int.mul_comm b.den a.den]

theorem qSub_telescoping (a m b : RatQ) :
    qAdd (qSub m a) (qSub b m) ≈q qSub b a := by
  unfold qEq qAdd qSub
  dsimp only
  have h1 : (m.num * a.den - a.num * m.den) * (b.den * m.den) +
            (b.num * m.den - m.num * b.den) * (m.den * a.den) =
            (b.num * a.den - a.num * b.den) * (m.den * m.den) := by
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have t1 : m.num * a.den * (b.den * m.den) = m.num * b.den * (m.den * a.den) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm b.den m.den, Int.mul_left_comm a.den m.den,
          Int.mul_comm a.den b.den, Int.mul_left_comm m.den b.den]
    have t2 : a.num * m.den * (b.den * m.den) = a.num * b.den * (m.den * m.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm m.den b.den, ← Int.mul_assoc]
    have t3 : b.num * m.den * (m.den * a.den) = b.num * a.den * (m.den * m.den) := by
      rw [Int.mul_assoc, Int.mul_comm m.den a.den, Int.mul_left_comm m.den a.den, ← Int.mul_assoc]
    rw [t1, t2, t3]
    omega
  rw [h1, Int.mul_assoc]
  congr 1
  calc m.den * m.den * (b.den * a.den)
      = m.den * a.den * (b.den * m.den) := by
          rw [Int.mul_assoc, Int.mul_comm b.den a.den, Int.mul_left_comm m.den a.den,
              Int.mul_comm m.den b.den, ← Int.mul_assoc]

theorem qMul_comm (a b : RatQ) : qMul a b ≈q qMul b a := by
  unfold qEq qMul
  dsimp only
  rw [Int.mul_comm a.num b.num, Int.mul_comm a.den b.den]

theorem qMul_assoc (a b c : RatQ) : qMul (qMul a b) c ≈q qMul a (qMul b c) := by
  unfold qEq qMul
  dsimp only
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]

theorem qMul_one_left (a : RatQ) : qMul qOne a ≈q a := by
  unfold qEq qMul qOne
  simp

theorem qMul_one_right (a : RatQ) : qMul a qOne ≈q a := by
  unfold qEq qMul qOne
  simp

theorem qMul_zero_left (a : RatQ) : qMul qZero a ≈q qZero := by
  unfold qEq qMul qZero
  simp

theorem qMul_zero_right (a : RatQ) : qMul a qZero ≈q qZero := by
  unfold qEq qMul qZero
  simp

theorem qMul_add_distrib_left (a b c : RatQ) :
    qMul a (qAdd b c) ≈q qAdd (qMul a b) (qMul a c) := by
  unfold qEq qMul qAdd
  dsimp only
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by
    rw [← Int.mul_assoc a.num b.num c.den]
    calc a.num * b.num * c.den * (a.den * b.den * (a.den * c.den))
        = (a.num * b.num) * ((c.den * (a.den * c.den)) * (a.den * b.den)) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den * b.den) (a.den * c.den), ← Int.mul_assoc c.den]
      _ = (a.num * b.num) * ((a.den * c.den) * (a.den * (b.den * c.den))) := by
            congr 1
            rw [Int.mul_comm c.den (a.den * c.den), Int.mul_assoc (a.den * c.den),
                Int.mul_comm c.den (a.den * b.den), Int.mul_assoc a.den b.den c.den]
      _ = a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by
            rw [← Int.mul_assoc]
  have h2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by
    rw [← Int.mul_assoc a.num c.num b.den]
    calc a.num * c.num * b.den * (a.den * b.den * (a.den * c.den))
        = (a.num * c.num) * ((b.den * (a.den * b.den)) * (a.den * c.den)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc b.den]
      _ = (a.num * c.num) * ((a.den * b.den) * (a.den * (b.den * c.den))) := by
            congr 1
            rw [Int.mul_comm b.den (a.den * b.den), Int.mul_assoc (a.den * b.den),
                Int.mul_left_comm b.den a.den c.den]
      _ = a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by
            rw [← Int.mul_assoc]
  rw [h1, h2]

theorem qMul_add_distrib_right (a b c : RatQ) :
    qMul (qAdd a b) c ≈q qAdd (qMul a c) (qMul b c) :=
  qEq_trans (qMul_comm (qAdd a b) c)
    (qEq_trans (qMul_add_distrib_left c a b)
      (qAdd_congr (qMul_comm c a) (qMul_comm c b)))

theorem qNeg_mul_left (a b : RatQ) : qMul (qNeg a) b ≈q qNeg (qMul a b) := by
  unfold qEq qMul qNeg
  simp [Int.neg_mul]

theorem qNeg_mul_right (a b : RatQ) : qMul a (qNeg b) ≈q qNeg (qMul a b) := by
  unfold qEq qMul qNeg
  simp [Int.mul_neg]

theorem qNeg_add (a b : RatQ) : qNeg (qAdd a b) ≈q qAdd (qNeg a) (qNeg b) := by
  unfold qEq qNeg qAdd
  dsimp only
  simp only [Int.neg_mul, Int.neg_add, Int.add_mul]

theorem qNeg_neg (a : RatQ) : qNeg (qNeg a) ≈q a := by
  unfold qEq qNeg
  simp

theorem qOfInt_add (a b : Int) : qOfInt (a + b) ≈q qAdd (qOfInt a) (qOfInt b) := by
  unfold qEq qOfInt qAdd
  simp

theorem qOfInt_sub (a b : Int) : qOfInt (a - b) ≈q qSub (qOfInt a) (qOfInt b) := by
  unfold qEq qOfInt qSub
  simp

theorem qOfInt_mul (a b : Int) : qOfInt (a * b) ≈q qMul (qOfInt a) (qOfInt b) := by
  unfold qEq qOfInt qMul
  simp

theorem qOfInt_neg (a : Int) : qOfInt (-a) ≈q qNeg (qOfInt a) := by
  unfold qEq qOfInt qNeg
  simp

theorem qOfInt_pow (a : Int) : ∀ k : Nat, qOfInt (a ^ k) ≈q qPow (qOfInt a) k
  | 0 => by unfold qEq qOfInt qPow qOne; simp
  | k + 1 => by
      have ih := qOfInt_pow a k
      have hpow : a ^ (k + 1) = a * a ^ k := by
        rw [Int.pow_succ, Int.mul_comm]
      rw [hpow, qPow]
      exact qEq_trans (qOfInt_mul a (a ^ k)) (qMul_congr (qEq_refl _) ih)

theorem qOfInt_inj {a b : Int} (h : qOfInt a ≈q qOfInt b) : a = b := by
  unfold qEq qOfInt at h
  simp at h
  exact h

/-- Core C27 FTC cancellation: `(a / (k + 1)) * (k + 1) ≈q a` for ALL `k : Nat`. -/
theorem qDivSucc_mul_cancel (a : RatQ) (k : Nat) :
    qMul (qDivSucc a k) (qOfNat (k + 1)) ≈q a := by
  unfold qEq qMul qDivSucc qOfNat
  dsimp only
  simp only [Int.mul_one]
  rw [Int.mul_right_comm a.num ((k + 1 : Nat) : Int) a.den]
  have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
  rw [hk, Int.mul_assoc a.num a.den ((k : Int) + 1)]

/-- Core BigInt scaling identity: if `(d + 1) ∣ L` with `0 < L`, then
    `(c * (L / (d + 1))) / L ≈q c / (d + 1)`. -/
theorem qScaled_coeff_eq (c : Int) (d L : Nat) (_hL : 0 < L) (hdvd : (d + 1) ∣ L) :
    qOfInt (c * ((L / (d + 1) : Nat) : Int)) ≈q
      qMul (qOfInt (L : Int)) (qDivSucc (qOfInt c) d) := by
  unfold qEq qOfInt qMul qDivSucc
  dsimp only
  simp only [Int.one_mul, Int.mul_one]
  have hmul : (L / (d + 1)) * (d + 1) = L := Nat.div_mul_cancel hdvd
  have hmulI : ((L / (d + 1) : Nat) : Int) * ((d : Int) + 1) = (L : Int) := by
    have h1 : (((L / (d + 1)) * (d + 1) : Nat) : Int) = (L : Int) := congrArg Int.ofNat hmul
    rw [Int.natCast_mul, Int.natCast_add] at h1
    exact h1
  calc c * ((L / (d + 1) : Nat) : Int) * ((d : Int) + 1)
      = c * (((L / (d + 1) : Nat) : Int) * ((d : Int) + 1)) := by rw [Int.mul_assoc]
    _ = c * (L : Int) := by rw [hmulI]
    _ = (L : Int) * c := by rw [Int.mul_comm]

theorem qInv_mul_right {a inv : RatQ} (h : qInv a = some inv) : qMul a inv ≈q qOne := by
  unfold qInv at h
  split at h
  · injection h with h; subst h
    unfold qEq qMul qOne; simp [Int.mul_comm]
  · split at h
    · injection h with h; subst h
      unfold qEq qMul qOne; simp [Int.mul_neg, Int.mul_comm]
    · cases h

theorem qInv_some_of_ne_zero (a : RatQ) (hne : a.num ≠ 0) : ∃ inv, qInv a = some inv := by
  unfold qInv
  by_cases hp : 0 < a.num
  · exact ⟨⟨a.den, a.num, hp⟩, by simp [hp]⟩
  · have hn : a.num < 0 := by omega
    exact ⟨⟨-a.den, -a.num, by omega⟩, by simp [hp, hn]⟩

theorem qInv_none_of_zero (a : RatQ) (hz : a.num = 0) : qInv a = none := by
  unfold qInv
  simp [hz]

/-! ## 2. Exact Univariate Polynomials, `integral(f)(x, c) = F(x) + c`, and FTC -/

/-- Exact rational monomial `coeff * x^deg`. -/
structure RatTerm where
  coeff : RatQ
  deg : Nat
  deriving DecidableEq, Repr

abbrev RatPoly := List RatTerm

/-- Evaluate a single monomial `c * x^d` at `x`. -/
def evalTerm (t : RatTerm) (x : RatQ) : RatQ :=
  qMul t.coeff (qPow x t.deg)

/-- Evaluate a rational polynomial as the sum of its monomials. -/
def evalPoly : RatPoly → RatQ → RatQ
  | [], _ => qZero
  | t :: ts, x => qAdd (evalTerm t x) (evalPoly ts x)

/-- Polynomial addition (concatenation of term lists). -/
def polyAdd (p q : RatPoly) : RatPoly := p ++ q

/-- Polynomial negation. -/
def polyNeg (p : RatPoly) : RatPoly :=
  p.map fun t => ⟨qNeg t.coeff, t.deg⟩

/-- Scalar multiplication of a polynomial. -/
def polyScale (α : RatQ) (p : RatPoly) : RatPoly :=
  p.map fun t => ⟨qMul α t.coeff, t.deg⟩

/-- Monomial times polynomial. -/
def polyMulTerm (t : RatTerm) (q : RatPoly) : RatPoly :=
  q.map fun u => ⟨qMul t.coeff u.coeff, t.deg + u.deg⟩

/-- Exact polynomial multiplication. -/
def polyMul : RatPoly → RatPoly → RatPoly
  | [], _ => []
  | t :: ts, q => polyAdd (polyMulTerm t q) (polyMul ts q)

/-- Exact polynomial power `p^k`. -/
def polyPow (p : RatPoly) : Nat → RatPoly
  | 0 => [⟨qOne, 0⟩]
  | k + 1 => polyMul p (polyPow p k)

/-- Formal derivative of a single monomial: `d/dx (c * x^0) = 0`, `d/dx (c * x^(k+1)) = (c * (k+1)) * x^k`. -/
def diffTerm (t : RatTerm) : RatTerm :=
  match t.deg with
  | 0 => ⟨qZero, 0⟩
  | k + 1 => ⟨qMul t.coeff (qOfNat (k + 1)), k⟩

/-- Formal derivative of a polynomial. -/
def diffPoly (p : RatPoly) : RatPoly :=
  p.map diffTerm

/-- Exact antiderivative of a single monomial: `∫ c * x^d dx = (c / (d + 1)) * x^(d + 1)`. -/
def intTerm (t : RatTerm) : RatTerm :=
  ⟨qDivSucc t.coeff t.deg, t.deg + 1⟩

/-- Exact degree-unbounded polynomial antiderivative `F` with `F(0) = 0`. -/
def intPoly (p : RatPoly) : RatPoly :=
  p.map intTerm

/-- Symbolic indefinite antiderivative `integral(f)(x, c) = F(x) + c`. -/
def indefIntegral (p : RatPoly) (x c : RatQ) : RatQ :=
  qAdd (evalPoly (intPoly p) x) c

/-- Symbolic indefinite antiderivative polynomial `F(x) + c` as a `RatPoly`. -/
def indefIntegralPoly (p : RatPoly) (c : RatQ) : RatPoly :=
  intPoly p ++ [⟨c, 0⟩]

/-- Symbolic definite integral `∫_a^b f(t) dt = F(b) - F(a)`. -/
def defIntegral (p : RatPoly) (a b : RatQ) : RatQ :=
  qSub (evalPoly (intPoly p) b) (evalPoly (intPoly p) a)

/-- Stage 1 `sym_integral_ast_int` / `sym_integral_ast_f64` form: `F(b) - F(0) + c0`. -/
def defIntegralFromZero (p : RatPoly) (b c0 : RatQ) : RatQ :=
  qAdd (qSub (evalPoly (intPoly p) b) (evalPoly (intPoly p) qZero)) c0

theorem evalPoly_append (p q : RatPoly) (x : RatQ) :
    evalPoly (p ++ q) x ≈q qAdd (evalPoly p x) (evalPoly q x) := by
  induction p with
  | nil =>
      simp only [List.nil_append, evalPoly]
      exact qEq_symm (qAdd_zero_left _)
  | cons t ts ih =>
      simp only [List.cons_append, evalPoly]
      exact qEq_trans (qAdd_congr (qEq_refl _) ih) (qEq_symm (qAdd_assoc _ _ _))

theorem evalPoly_add (p q : RatPoly) (x : RatQ) :
    evalPoly (polyAdd p q) x ≈q qAdd (evalPoly p x) (evalPoly q x) :=
  evalPoly_append p q x

theorem evalPoly_neg (p : RatPoly) (x : RatQ) :
    evalPoly (polyNeg p) x ≈q qNeg (evalPoly p x) := by
  induction p with
  | nil =>
      simp only [polyNeg, List.map_nil, evalPoly]
      unfold qEq qNeg qZero; simp
  | cons t ts ih =>
      simp only [polyNeg, List.map_cons, evalPoly, evalTerm]
      exact qEq_trans (qAdd_congr (qNeg_mul_left _ _) ih) (qEq_symm (qNeg_add _ _))

theorem evalPoly_scale (α : RatQ) (p : RatPoly) (x : RatQ) :
    evalPoly (polyScale α p) x ≈q qMul α (evalPoly p x) := by
  induction p with
  | nil =>
      simp only [polyScale, List.map_nil, evalPoly]
      exact qEq_symm (qMul_zero_right α)
  | cons t ts ih =>
      simp only [polyScale, List.map_cons, evalPoly, evalTerm]
      have h1 : qMul (qMul α t.coeff) (qPow x t.deg) ≈q qMul α (qMul t.coeff (qPow x t.deg)) :=
        qMul_assoc α t.coeff (qPow x t.deg)
      exact qEq_trans (qAdd_congr h1 ih) (qEq_symm (qMul_add_distrib_left _ _ _))

theorem qPow_add (x : RatQ) (m n : Nat) : qPow x (m + n) ≈q qMul (qPow x m) (qPow x n) := by
  induction m with
  | zero =>
      simp only [Nat.zero_add, qPow]
      exact qEq_symm (qMul_one_left _)
  | succ m ih =>
      rw [Nat.succ_add, qPow, qPow]
      exact qEq_trans (qMul_congr (qEq_refl x) ih) (qEq_symm (qMul_assoc x (qPow x m) (qPow x n)))

theorem evalPoly_mulTerm (t : RatTerm) (q : RatPoly) (x : RatQ) :
    evalPoly (polyMulTerm t q) x ≈q qMul (evalTerm t x) (evalPoly q x) := by
  induction q with
  | nil =>
      simp only [polyMulTerm, List.map_nil, evalPoly]
      exact qEq_symm (qMul_zero_right _)
  | cons u us ih =>
      simp only [polyMulTerm, List.map_cons, evalPoly, evalTerm]
      have hterm : qMul (qMul t.coeff u.coeff) (qPow x (t.deg + u.deg)) ≈q
                   qMul (qMul t.coeff (qPow x t.deg)) (qMul u.coeff (qPow x u.deg)) := by
        have hp := qPow_add x t.deg u.deg
        have h1 := qMul_congr (qEq_refl (qMul t.coeff u.coeff)) hp
        refine qEq_trans h1 ?_
        unfold qEq qMul
        dsimp only
        have hnum : t.coeff.num * u.coeff.num * ((qPow x t.deg).num * (qPow x u.deg).num) =
                    t.coeff.num * (qPow x t.deg).num * (u.coeff.num * (qPow x u.deg).num) := by
          rw [Int.mul_assoc, Int.mul_left_comm u.coeff.num (qPow x t.deg).num, ← Int.mul_assoc]
        have hden : t.coeff.den * u.coeff.den * ((qPow x t.deg).den * (qPow x u.deg).den) =
                    t.coeff.den * (qPow x t.deg).den * (u.coeff.den * (qPow x u.deg).den) := by
          rw [Int.mul_assoc, Int.mul_left_comm u.coeff.den (qPow x t.deg).den, ← Int.mul_assoc]
        rw [hnum, hden]
      exact qEq_trans (qAdd_congr hterm ih) (qEq_symm (qMul_add_distrib_left _ _ _))

theorem evalPoly_mul (p q : RatPoly) (x : RatQ) :
    evalPoly (polyMul p q) x ≈q qMul (evalPoly p x) (evalPoly q x) := by
  induction p with
  | nil =>
      simp only [polyMul, evalPoly]
      exact qEq_symm (qMul_zero_left _)
  | cons t ts ih =>
      simp only [polyMul, evalPoly]
      have h1 := evalPoly_add (polyMulTerm t q) (polyMul ts q) x
      have h2 := qAdd_congr (evalPoly_mulTerm t q x) ih
      exact qEq_trans h1 (qEq_trans h2 (qEq_symm (qMul_add_distrib_right _ _ _)))

theorem evalPoly_pow (p : RatPoly) (k : Nat) (x : RatQ) :
    evalPoly (polyPow p k) x ≈q qPow (evalPoly p x) k := by
  induction k with
  | zero =>
      simp only [polyPow, evalPoly, evalTerm, qPow]
      exact qEq_trans (qAdd_zero_right _) (qMul_one_left _)
  | succ k ih =>
      simp only [polyPow, qPow]
      exact qEq_trans (evalPoly_mul p (polyPow p k) x) (qMul_congr (qEq_refl _) ih)

theorem evalPoly_indefIntegralPoly (p : RatPoly) (x c : RatQ) :
    evalPoly (indefIntegralPoly p c) x ≈q indefIntegral p x c := by
  unfold indefIntegralPoly indefIntegral
  have h1 := evalPoly_append (intPoly p) [⟨c, 0⟩] x
  have hc : evalPoly [⟨c, 0⟩] x ≈q c := by
    simp only [evalPoly, evalTerm, qPow]
    exact qEq_trans (qAdd_zero_right _) (qMul_one_right c)
  exact qEq_trans h1 (qAdd_congr (qEq_refl _) hc)

/-- Theorem 1 (C27): Exact antiderivative vanishes at `x = 0`: `F(0) = 0`. -/
theorem intPoly_eval_zero (p : RatPoly) :
    evalPoly (intPoly p) qZero ≈q qZero := by
  induction p with
  | nil => exact qEq_refl qZero
  | cons t ts ih =>
      simp only [intPoly, List.map_cons, evalPoly, evalTerm, intTerm, qPow]
      have h0 : qMul (qDivSucc t.coeff t.deg) (qMul qZero (qPow qZero t.deg)) ≈q qZero := by
        exact qEq_trans (qMul_congr (qEq_refl _) (qMul_zero_left _)) (qMul_zero_right _)
      exact qEq_trans (qAdd_congr h0 ih) (qAdd_zero_left qZero)

/-- Theorem 2 (C27): `integral(f)(0, c) = c`. -/
theorem indefIntegral_at_zero (p : RatPoly) (c : RatQ) :
    indefIntegral p qZero c ≈q c := by
  unfold indefIntegral
  exact qEq_trans (qAdd_congr (intPoly_eval_zero p) (qEq_refl c)) (qAdd_zero_left c)

/-- Theorem 3 (C27): Stage 1 `F(b) - F(0) + c0` equals `integral(f)(b, c0) = F(b) + c0`. -/
theorem defIntegralFromZero_eq_indef (p : RatPoly) (b c0 : RatQ) :
    defIntegralFromZero p b c0 ≈q indefIntegral p b c0 := by
  unfold defIntegralFromZero indefIntegral
  have hsub : qSub (evalPoly (intPoly p) b) (evalPoly (intPoly p) qZero) ≈q
              evalPoly (intPoly p) b :=
    qEq_trans (qSub_congr (qEq_refl _) (intPoly_eval_zero p)) (qSub_zero_right _)
  exact qAdd_congr hsub (qEq_refl c0)

/-- Theorem 4 (C27): Constant of integration `c` cancels identically in definite integrals:
    `integral(f)(b, c) - integral(f)(a, c) = F(b) - F(a)`. -/
theorem defIntegral_const_cancel (p : RatPoly) (a b c : RatQ) :
    qSub (indefIntegral p b c) (indefIntegral p a c) ≈q defIntegral p a b :=
  qSub_const_cancel (evalPoly (intPoly p) b) (evalPoly (intPoly p) a) c

/-- Theorem 5 (C27): Definite integral additivity `∫_a^m f + ∫_m^b f = ∫_a^b f`. -/
theorem defIntegral_additivity (p : RatPoly) (a m b : RatQ) :
    qAdd (defIntegral p a m) (defIntegral p m b) ≈q defIntegral p a b :=
  qSub_telescoping (evalPoly (intPoly p) a) (evalPoly (intPoly p) m) (evalPoly (intPoly p) b)

/-- Theorem 6 (C27): Definite integral antisymmetry `∫_b^a f = -∫_a^b f`. -/
theorem defIntegral_antisymm (p : RatPoly) (a b : RatQ) :
    defIntegral p b a ≈q qNeg (defIntegral p a b) :=
  qSub_antisymm (evalPoly (intPoly p) b) (evalPoly (intPoly p) a)

/-- Theorem 7 (C27): Zero-width definite integral vanishes `∫_a^a f = 0`. -/
theorem defIntegral_self_zero (p : RatPoly) (a : RatQ) :
    defIntegral p a a ≈q qZero :=
  qSub_self (evalPoly (intPoly p) a)

/-- Theorem 8 (C27): Single-term Fundamental Theorem of Calculus for every degree `d : Nat`. -/
theorem ftc_term (t : RatTerm) (x : RatQ) :
    evalTerm (diffTerm (intTerm t)) x ≈q evalTerm t x := by
  simp only [intTerm, diffTerm, evalTerm]
  exact qMul_congr (qDivSucc_mul_cancel t.coeff t.deg) (qEq_refl _)

/-- Theorem 9 (C27): Degree-unbounded FTC on `intPoly`: `d/dx (F(x)) = f(x)`. -/
theorem ftc_poly (p : RatPoly) (x : RatQ) :
    evalPoly (diffPoly (intPoly p)) x ≈q evalPoly p x := by
  induction p with
  | nil => exact qEq_refl qZero
  | cons t ts ih =>
      simp only [intPoly, diffPoly, List.map_cons, evalPoly]
      exact qAdd_congr (ftc_term t x) ih

/-- Theorem 10 (C27): Derivative of any constant of integration `c` is zero. -/
theorem diff_const_zero (c x : RatQ) :
    evalPoly (diffPoly [⟨c, 0⟩]) x ≈q qZero := by
  simp only [diffPoly, List.map_cons, List.map_nil, diffTerm, evalPoly, evalTerm]
  exact qEq_trans (qAdd_zero_right _) (qMul_zero_left _)

/-- Theorem 11 (C27): Fundamental Theorem of Calculus for `integral(f)(x, c) = F(x) + c`:
    `d/dx (F(x) + c) = f(x)` for EVERY polynomial `p`, point `x`, and constant `c`. -/
theorem ftc_indef_poly (p : RatPoly) (x c : RatQ) :
    evalPoly (diffPoly (indefIntegralPoly p c)) x ≈q evalPoly p x := by
  unfold indefIntegralPoly diffPoly
  rw [List.map_append]
  have h1 := evalPoly_append (List.map diffTerm (intPoly p)) (List.map diffTerm [⟨c, 0⟩]) x
  have h2 : evalPoly (List.map diffTerm (intPoly p)) x ≈q evalPoly p x := ftc_poly p x
  have h3 : evalPoly (List.map diffTerm [⟨c, 0⟩]) x ≈q qZero := diff_const_zero c x
  exact qEq_trans h1 (qEq_trans (qAdd_congr h2 h3) (qAdd_zero_right _))

/-- Theorem 12 (C27): Linearity of polynomial integration `∫ (α*p + β*q) = α*∫p + β*∫q`. -/
theorem intPoly_scale (α : RatQ) (p : RatPoly) (x : RatQ) :
    evalPoly (intPoly (polyScale α p)) x ≈q qMul α (evalPoly (intPoly p) x) := by
  induction p with
  | nil =>
      simp only [polyScale, intPoly, List.map_nil, evalPoly]
      exact qEq_symm (qMul_zero_right α)
  | cons t ts ih =>
      simp only [polyScale, intPoly, List.map_cons, evalPoly, evalTerm, intTerm]
      have hterm : qMul (qDivSucc (qMul α t.coeff) t.deg) (qPow x (t.deg + 1)) ≈q
                   qMul α (qMul (qDivSucc t.coeff t.deg) (qPow x (t.deg + 1))) := by
        unfold qEq qMul qDivSucc
        dsimp only
        rw [Int.mul_assoc α.num t.coeff.num, Int.mul_assoc α.den t.coeff.den,
            Int.mul_assoc α.den (t.coeff.den * ((t.deg : Int) + 1))]
      exact qEq_trans (qAdd_congr hterm ih) (qEq_symm (qMul_add_distrib_left _ _ _))

theorem intPoly_linearity (α β : RatQ) (p q : RatPoly) (x : RatQ) :
    evalPoly (intPoly (polyAdd (polyScale α p) (polyScale β q))) x ≈q
      qAdd (qMul α (evalPoly (intPoly p) x)) (qMul β (evalPoly (intPoly q) x)) := by
  unfold polyAdd intPoly
  rw [List.map_append]
  have h1 := evalPoly_append (List.map intTerm (polyScale α p)) (List.map intTerm (polyScale β q)) x
  exact qEq_trans h1 (qAdd_congr (intPoly_scale α p x) (intPoly_scale β q x))

/-! ## 3. BigInt-Safe Integer Polynomial Emission & `i64` Overflow Refutation -/

/-- Integer polynomial monomial `coeff * x^deg` with arbitrary-precision `Int` coefficient. -/
structure IntTerm where
  coeff : Int
  deg : Nat
  deriving DecidableEq, Repr

abbrev IntPoly := List IntTerm

/-- Embed an `IntPoly` into `RatPoly`. -/
def embedIntPoly (p : IntPoly) : RatPoly :=
  p.map fun t => ⟨qOfInt t.coeff, t.deg⟩

/-- Evaluate an `IntPoly` directly in arbitrary-precision BigInt `Int`. -/
def evalIntPoly : IntPoly → Int → Int
  | [], _ => 0
  | t :: ts, x => t.coeff * (x ^ t.deg) + evalIntPoly ts x

theorem embedIntPoly_eval (p : IntPoly) (x : Int) :
    evalPoly (embedIntPoly p) (qOfInt x) ≈q qOfInt (evalIntPoly p x) := by
  induction p with
  | nil => exact qEq_refl qZero
  | cons t ts ih =>
      simp only [embedIntPoly, List.map_cons, evalPoly, evalTerm, evalIntPoly]
      have ht : qMul (qOfInt t.coeff) (qPow (qOfInt x) t.deg) ≈q qOfInt (t.coeff * x ^ t.deg) :=
        qEq_trans (qMul_congr (qEq_refl _) (qEq_symm (qOfInt_pow x t.deg)))
          (qEq_symm (qOfInt_mul t.coeff (x ^ t.deg)))
      exact qEq_trans (qAdd_congr ht ih) (qEq_symm (qOfInt_add _ _))

/-- Positive least common multiple of `(t.deg + 1)` across all terms of `p`,
    mirroring `d_lcm` in `emit_sym_int_integral` (`lower_ad_sym_emit.zed`). -/
def polyAntiderivLcm : IntPoly → Nat
  | [] => 1
  | t :: ts => Nat.lcm (t.deg + 1) (polyAntiderivLcm ts)

theorem polyAntiderivLcm_pos (p : IntPoly) : 0 < polyAntiderivLcm p := by
  induction p with
  | nil => simp [polyAntiderivLcm]
  | cons t ts ih =>
      simp only [polyAntiderivLcm]
      have h1 : 0 < t.deg + 1 := Nat.succ_pos t.deg
      have hmul : 0 < (t.deg + 1) * polyAntiderivLcm ts := Nat.mul_pos h1 ih
      have hg : 0 < Nat.gcd (t.deg + 1) (polyAntiderivLcm ts) :=
        Nat.gcd_pos_of_pos_left _ h1
      unfold Nat.lcm
      have hdvd : Nat.gcd (t.deg + 1) (polyAntiderivLcm ts) ∣ (t.deg + 1) * polyAntiderivLcm ts :=
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right _ _)
      have hle : Nat.gcd (t.deg + 1) (polyAntiderivLcm ts) ≤ (t.deg + 1) * polyAntiderivLcm ts :=
        Nat.le_of_dvd hmul hdvd
      exact Nat.div_pos hle hg

theorem polyAntiderivLcm_dvd (p : IntPoly) :
    ∀ t ∈ p, (t.deg + 1) ∣ polyAntiderivLcm p := by
  induction p with
  | nil => intro t ht; cases ht
  | cons u us ih =>
      intro t ht
      simp only [List.mem_cons] at ht
      simp only [polyAntiderivLcm]
      rcases ht with rfl | hmem
      · exact Nat.dvd_lcm_left (t.deg + 1) (polyAntiderivLcm us)
      · exact Nat.dvd_trans (ih t hmem) (Nat.dvd_lcm_right (u.deg + 1) (polyAntiderivLcm us))

/-- BigInt-safe scaled polynomial antiderivative evaluator `L * F(x)`, mirroring
    `emit_scaled_poly_at` in `lower_ad_sym_emit.zed` with unbounded `Int` arithmetic. -/
def evalScaledBigInt (p : IntPoly) (L : Nat) (x : Int) : Int :=
  match p with
  | [] => 0
  | t :: ts =>
      let scale : Int := t.coeff * ((L / (t.deg + 1) : Nat) : Int)
      scale * (x ^ (t.deg + 1)) + evalScaledBigInt ts L x

/-- Theorem 13 (BigInt Scaling Soundness): Whenever `0 < L` and `(t.deg + 1) ∣ L` for
    every term `t ∈ p`, BigInt `evalScaledBigInt p L x` equals `L * F(x)` identically. -/
theorem evalScaledBigInt_exact (p : IntPoly) (L : Nat) (x : Int)
    (hL : 0 < L) (hdvd : ∀ t ∈ p, (t.deg + 1) ∣ L) :
    qOfInt (evalScaledBigInt p L x) ≈q
      qMul (qOfInt (L : Int)) (evalPoly (intPoly (embedIntPoly p)) (qOfInt x)) := by
  induction p with
  | nil =>
      simp only [evalScaledBigInt, embedIntPoly, intPoly, List.map_nil, evalPoly]
      exact qEq_symm (qMul_zero_right _)
  | cons t ts ih =>
      have ht_dvd : (t.deg + 1) ∣ L := hdvd t (List.mem_cons_self ..)
      have hts_dvd : ∀ u ∈ ts, (u.deg + 1) ∣ L := fun u hu => hdvd u (List.mem_cons_of_mem _ hu)
      have ih' := ih hts_dvd
      simp only [evalScaledBigInt, embedIntPoly, intPoly, List.map_cons, evalPoly, evalTerm, intTerm]
      have hcoeff : qOfInt (t.coeff * ((L / (t.deg + 1) : Nat) : Int)) ≈q
                    qMul (qOfInt (L : Int)) (qDivSucc (qOfInt t.coeff) t.deg) :=
        qScaled_coeff_eq t.coeff t.deg L hL ht_dvd
      have hpow : qOfInt (x ^ (t.deg + 1)) ≈q qPow (qOfInt x) (t.deg + 1) :=
        qOfInt_pow x (t.deg + 1)
      have hterm : qOfInt (t.coeff * ((L / (t.deg + 1) : Nat) : Int) * x ^ (t.deg + 1)) ≈q
                   qMul (qOfInt (L : Int))
                     (qMul (qDivSucc (qOfInt t.coeff) t.deg) (qPow (qOfInt x) (t.deg + 1))) := by
        have h1 := qOfInt_mul (t.coeff * ((L / (t.deg + 1) : Nat) : Int)) (x ^ (t.deg + 1))
        have h2 := qMul_congr hcoeff hpow
        exact qEq_trans h1 (qEq_trans h2 (qMul_assoc _ _ _))
      have hsum := qEq_trans (qOfInt_add _ _) (qAdd_congr hterm ih')
      exact qEq_trans hsum (qEq_symm (qMul_add_distrib_left _ _ _))

/-- Exact BigInt definite integral emitter: computes `num = L*F(b) - L*F(a)` in BigInt
    and succeeds (`some (num / L)`) ONLY if `L` divides `num` exactly (`num % L == 0`). -/
def emitBigIntDefIntegral (p : IntPoly) (a b : Int) : Option Int :=
  let L := polyAntiderivLcm p
  let num := evalScaledBigInt p L b - evalScaledBigInt p L a
  if num % (L : Int) = 0 then
    some (num / (L : Int))
  else
    none

/-- Exact BigInt indefinite integral emitter `integral(f)(x, c) = F(x) + c`:
    succeeds (`some (num / L + c)`) ONLY if `L` divides `L*F(x)` exactly. -/
def emitBigIntIndefIntegral (p : IntPoly) (x c : Int) : Option Int :=
  let L := polyAntiderivLcm p
  let num := evalScaledBigInt p L x
  if num % (L : Int) = 0 then
    some (num / (L : Int) + c)
  else
    none

/-- Helper: if `num % L = 0` with `0 < L` and `qOfInt num ≈q qMul (qOfInt L) r`,
    then `qOfInt (num / L) ≈q r`. -/
theorem qOfInt_exact_div_of_scaled {num : Int} {L : Nat} {r : RatQ}
    (hL : 0 < L) (hmod : num % (L : Int) = 0)
    (hscaled : qOfInt num ≈q qMul (qOfInt (L : Int)) r) :
    qOfInt (num / (L : Int)) ≈q r := by
  have hmul : (L : Int) * (num / (L : Int)) = num := by
    have h := Int.mul_ediv_add_emod num (L : Int)
    omega
  unfold qEq qOfInt qMul at hscaled
  unfold qEq qOfInt
  dsimp only at hscaled ⊢
  simp only [Int.one_mul, Int.mul_one] at hscaled ⊢
  have hL0 : (L : Int) ≠ 0 := by omega
  have heq : (L : Int) * ((num / (L : Int)) * r.den) = (L : Int) * r.num := by
    calc (L : Int) * ((num / (L : Int)) * r.den)
        = ((L : Int) * (num / (L : Int))) * r.den := by rw [Int.mul_assoc]
      _ = num * r.den := by rw [hmul]
      _ = (L : Int) * r.num := hscaled
  exact Int.eq_of_mul_eq_mul_left hL0 heq

/-- Theorem 14 (BigInt Definite Integral Emission Soundness): Whenever
    `emitBigIntDefIntegral p a b = some res`, `res` equals the exact rational
    definite integral `∫_a^b p(t) dt` with zero overflow and zero truncation error. -/
theorem emitBigIntDefIntegral_sound (p : IntPoly) (a b res : Int)
    (hok : emitBigIntDefIntegral p a b = some res) :
    qOfInt res ≈q defIntegral (embedIntPoly p) (qOfInt a) (qOfInt b) := by
  unfold emitBigIntDefIntegral at hok
  dsimp only at hok
  split at hok
  · rename_i hmod
    injection hok with hres
    subst hres
    let L := polyAntiderivLcm p
    have hL : 0 < L := polyAntiderivLcm_pos p
    have hdvd := polyAntiderivLcm_dvd p
    have hb := evalScaledBigInt_exact p L b hL hdvd
    have ha := evalScaledBigInt_exact p L a hL hdvd
    have hdiff : qOfInt (evalScaledBigInt p L b - evalScaledBigInt p L a) ≈q
                 qMul (qOfInt (L : Int)) (defIntegral (embedIntPoly p) (qOfInt a) (qOfInt b)) := by
      unfold defIntegral
      have h1 := qEq_trans (qOfInt_sub _ _) (qSub_congr hb ha)
      have h2 : qSub (qMul (qOfInt (L : Int)) (evalPoly (intPoly (embedIntPoly p)) (qOfInt b)))
                     (qMul (qOfInt (L : Int)) (evalPoly (intPoly (embedIntPoly p)) (qOfInt a))) ≈q
                qMul (qOfInt (L : Int))
                     (qSub (evalPoly (intPoly (embedIntPoly p)) (qOfInt b))
                           (evalPoly (intPoly (embedIntPoly p)) (qOfInt a))) := by
        have hs1 := qSub_eq_add_neg
          (qMul (qOfInt (L : Int)) (evalPoly (intPoly (embedIntPoly p)) (qOfInt b)))
          (qMul (qOfInt (L : Int)) (evalPoly (intPoly (embedIntPoly p)) (qOfInt a)))
        have hs2 := qSub_eq_add_neg
          (evalPoly (intPoly (embedIntPoly p)) (qOfInt b))
          (evalPoly (intPoly (embedIntPoly p)) (qOfInt a))
        have hneg : qNeg (qMul (qOfInt (L : Int)) (evalPoly (intPoly (embedIntPoly p)) (qOfInt a))) ≈q
                    qMul (qOfInt (L : Int)) (qNeg (evalPoly (intPoly (embedIntPoly p)) (qOfInt a))) :=
          qEq_symm (qNeg_mul_right _ _)
        exact qEq_trans hs1
          (qEq_trans (qAdd_congr (qEq_refl _) hneg)
            (qEq_trans (qEq_symm (qMul_add_distrib_left _ _ _))
              (qMul_congr (qEq_refl _) (qEq_symm hs2))))
      exact qEq_trans h1 h2
    exact qOfInt_exact_div_of_scaled hL hmod hdiff
  · cases hok

/-- Theorem 15 (BigInt Indefinite Integral Emission Soundness): Whenever
    `emitBigIntIndefIntegral p x c = some res`, `res = F(x) + c` exactly. -/
theorem emitBigIntIndefIntegral_sound (p : IntPoly) (x c res : Int)
    (hok : emitBigIntIndefIntegral p x c = some res) :
    qOfInt res ≈q indefIntegral (embedIntPoly p) (qOfInt x) (qOfInt c) := by
  unfold emitBigIntIndefIntegral at hok
  dsimp only at hok
  split at hok
  · rename_i hmod
    injection hok with hres
    subst hres
    let L := polyAntiderivLcm p
    have hL : 0 < L := polyAntiderivLcm_pos p
    have hdvd := polyAntiderivLcm_dvd p
    have hx := evalScaledBigInt_exact p L x hL hdvd
    have hdiv := qOfInt_exact_div_of_scaled hL hmod hx
    unfold indefIntegral
    exact qEq_trans (qOfInt_add _ _) (qAdd_congr hdiv (qEq_refl _))
  · cases hok

/-- Fixed-width signed 64-bit two's-complement wrap (`[-2^63, 2^63 - 1]`). -/
def I64_MOD : Int := 18446744073709551616
def I64_HALF : Int := 9223372036854775808

def wrapI64 (n : Int) : Int :=
  ((n + I64_HALF) % I64_MOD) - I64_HALF

/-- Fixed-width `i64` exponentiation with wrapping multiplication. -/
def powI64 (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => wrapI64 (wrapI64 x * powI64 x k)

/-- Fixed-width `i64` scaled polynomial evaluator modeling unguarded `IR_MUL`/`IR_ADD`. -/
def evalScaledI64 (p : IntPoly) (L : Nat) (x : Int) : Int :=
  match p with
  | [] => 0
  | t :: ts =>
      let scale : Int := wrapI64 (t.coeff * ((L / (t.deg + 1) : Nat) : Int))
      let term : Int := wrapI64 (scale * powI64 x (t.deg + 1))
      wrapI64 (term + evalScaledI64 ts L x)

/-- Fixed-width `i64` definite integral emitter with wrapping `IR_SUB` and `IR_DIV`. -/
def emitI64DefIntegral (p : IntPoly) (a b : Int) : Int :=
  let L := polyAntiderivLcm p
  let diff := wrapI64 (evalScaledI64 p L b - evalScaledI64 p L a)
  diff / (L : Int)

/-- Counterexample 1 (`i64` Overflow on High-Degree `11 * x^10` at `x = 100`):
    Exact antiderivative of `11 * x^10` is `x^11`. On `[0, 100]`, exact BigInt emission
    returns `some 10000000000000000000000` (`10^22`), whereas fixed-width `i64` wraps
    modulo `2^64` and returns a corrupted signed 64-bit integer. -/
theorem counterexample_i64_overflow_11x10 :
    let p : IntPoly := [⟨11, 10⟩]
    emitBigIntDefIntegral p 0 100 = some 10000000000000000000000 ∧
    emitI64DefIntegral p 0 100 ≠ 10000000000000000000000 := by
  decide

/-- Counterexample 2 (`i64` Intermediate `d_lcm` Scaling Overflow):
    For `p(x) = x^2 + x^4 + x^6` (`d_lcm = lcm(3, 5, 7) = 105`), on `[0, 105]`,
    the true definite integral `105^3/3 + 105^5/5 + 105^7/7 = 20102561515200` fits easily
    inside `i64` (`< 9.22 * 10^18`), YET the intermediate scaled value `105 * F(105)`
    still overflows `i64`? Let's test `b = 525` where `F(525)` fits in `i64` (`< 2^63`)
    while `105 * F(525) > 2^63 - 1`: BigInt returns the exact answer while `i64` wraps! -/
theorem counterexample_i64_intermediate_lcm_overflow :
    let p : IntPoly := [⟨1, 2⟩, ⟨1, 4⟩, ⟨1, 6⟩]
    let exactAns : Int := 525^3 / 3 + 525^5 / 5 + 525^7 / 7
    exactAns < I64_HALF ∧
    emitBigIntDefIntegral p 0 525 = some exactAns ∧
    emitI64DefIntegral p 0 525 ≠ exactAns := by
  decide

/-! ## 4. Exact Integer-Carrier `#noClosedForm` Check for Fractional Coefficients -/

/-- Insert a single integer monomial into a normalized `IntPoly` by combining like degrees,
    mirroring `p_add1` in `zed/selfhost/stage1_driver/lower_ad_sym_int.zed`. -/
def insertIntTerm (t : IntTerm) : IntPoly → IntPoly
  | [] => if t.coeff = 0 then [] else [t]
  | u :: us =>
      if u.deg = t.deg then
        let c := u.coeff + t.coeff
        if c = 0 then us else ⟨c, u.deg⟩ :: us
      else
        u :: insertIntTerm t us

/-- Normalize an `IntPoly` by combining all like-degree terms and dropping zero terms. -/
def normalizeIntPoly : IntPoly → IntPoly
  | [] => []
  | t :: ts => insertIntTerm t (normalizeIntPoly ts)

theorem evalIntPoly_insertIntTerm (t : IntTerm) (p : IntPoly) (x : Int) :
    evalIntPoly (insertIntTerm t p) x = t.coeff * (x ^ t.deg) + evalIntPoly p x := by
  induction p with
  | nil =>
      simp only [insertIntTerm]
      split
      · rename_i hz
        simp [evalIntPoly, hz]
      · simp [evalIntPoly]
  | cons u us ih =>
      simp only [insertIntTerm]
      split
      · rename_i hdeg
        split
        · rename_i hsum
          simp only [evalIntPoly, hdeg]
          have h0 : (u.coeff + t.coeff) * x ^ t.deg = 0 := by rw [hsum, Int.zero_mul]
          rw [Int.add_mul] at h0
          omega
        · simp only [evalIntPoly, hdeg, Int.add_mul]
          omega
      · simp only [evalIntPoly, ih]
        omega

/-- Theorem 16 (Like-Term Normalization Soundness): Combining like-degree terms
    preserves exact polynomial evaluation at every integer `x`. -/
theorem evalIntPoly_normalize (p : IntPoly) (x : Int) :
    evalIntPoly (normalizeIntPoly p) x = evalIntPoly p x := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
      simp only [normalizeIntPoly, evalIntPoly, evalIntPoly_insertIntTerm, ih]

/-- Exact integer-carrier admissibility predicate: every normalized monomial `c * x^d`
    must satisfy `(d + 1) ∣ c`, i.e. `c % (d + 1) = 0`. -/
def termIntCarrierOk (t : IntTerm) : Bool :=
  decide (t.coeff % ((t.deg + 1 : Nat) : Int) = 0)

def polyIntCarrierOk (p : IntPoly) : Bool :=
  (normalizeIntPoly p).all termIntCarrierOk

/-- Result of exact integer-carrier symbolic integration. -/
inductive IntCarrierResult where
  | ok (antideriv : IntPoly)
  | noClosedForm
  deriving DecidableEq, Repr

/-- Exact integer-carrier antiderivative term `(c / (d + 1)) * x^(d + 1)`. -/
def intTermExactInt (t : IntTerm) : IntTerm :=
  ⟨t.coeff / ((t.deg + 1 : Nat) : Int), t.deg + 1⟩

/-- Compile-time exact integer-carrier symbolic integrator:
    normalizes `p`, checks `(d + 1) ∣ c` for every term, and either emits an exact
    `IntPoly` antiderivative `F ∈ Z[x]` or fails closed with `.noClosedForm`. -/
def compileIntCarrierAntideriv (p : IntPoly) : IntCarrierResult :=
  let np := normalizeIntPoly p
  if np.all termIntCarrierOk then
    .ok (np.map intTermExactInt)
  else
    .noClosedForm

theorem evalIntPoly_intTermExactInt_eq (p : IntPoly) (x : Int)
    (hok : p.all termIntCarrierOk = true) :
    qOfInt (evalIntPoly (p.map intTermExactInt) x) ≈q
      evalPoly (intPoly (embedIntPoly p)) (qOfInt x) := by
  induction p with
  | nil => exact qEq_refl qZero
  | cons t ts ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hok
      rcases hok with ⟨ht, hts⟩
      have ih' := ih hts
      simp only [List.map_cons, evalIntPoly, embedIntPoly, intPoly, evalPoly, evalTerm, intTerm,
                 intTermExactInt]
      have hmod : t.coeff % ((t.deg + 1 : Nat) : Int) = 0 := by
        unfold termIntCarrierOk at ht
        exact of_decide_eq_true ht
      have hmul : ((t.deg + 1 : Nat) : Int) * (t.coeff / ((t.deg + 1 : Nat) : Int)) = t.coeff := by
        have h := Int.mul_ediv_add_emod t.coeff ((t.deg + 1 : Nat) : Int)
        omega
      have hcoeff : qOfInt (t.coeff / ((t.deg + 1 : Nat) : Int)) ≈q
                    qDivSucc (qOfInt t.coeff) t.deg := by
        unfold qEq qOfInt qDivSucc
        dsimp only
        simp only [Int.one_mul, Int.mul_one]
        have hd : ((t.deg + 1 : Nat) : Int) = (t.deg : Int) + 1 := by omega
        rw [← hd, Int.mul_comm]
        exact hmul
      have hterm : qOfInt ((t.coeff / ((t.deg + 1 : Nat) : Int)) * x ^ (t.deg + 1)) ≈q
                   qMul (qDivSucc (qOfInt t.coeff) t.deg) (qPow (qOfInt x) (t.deg + 1)) :=
        qEq_trans (qOfInt_mul _ _) (qMul_congr hcoeff (qOfInt_pow x (t.deg + 1)))
      exact qEq_trans (qOfInt_add _ _) (qAdd_congr hterm ih')

theorem evalIntPoly_map_intTermExactInt_zero (p : IntPoly) :
    evalIntPoly (p.map intTermExactInt) 0 = 0 := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.map_cons, evalIntPoly, intTermExactInt, Int.pow_succ, Int.mul_zero, ih]
      omega

theorem ftc_intCarrier_poly (p : IntPoly) (x : RatQ)
    (hok : p.all termIntCarrierOk = true) :
    evalPoly (diffPoly (embedIntPoly (p.map intTermExactInt))) x ≈q
      evalPoly (embedIntPoly p) x := by
  induction p with
  | nil => exact qEq_refl qZero
  | cons t ts ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hok
      rcases hok with ⟨ht, hts⟩
      have ih' := ih hts
      simp only [List.map_cons, embedIntPoly, diffPoly, evalPoly, evalTerm, intTermExactInt, diffTerm]
      have hmod : t.coeff % ((t.deg + 1 : Nat) : Int) = 0 := by
        unfold termIntCarrierOk at ht
        exact of_decide_eq_true ht
      have hmul : ((t.deg + 1 : Nat) : Int) * (t.coeff / ((t.deg + 1 : Nat) : Int)) = t.coeff := by
        have h := Int.mul_ediv_add_emod t.coeff ((t.deg + 1 : Nat) : Int)
        omega
      have hc : qMul (qOfInt (t.coeff / ((t.deg + 1 : Nat) : Int))) (qOfNat (t.deg + 1)) ≈q
                qOfInt t.coeff := by
        unfold qEq qMul qOfInt qOfNat
        dsimp only
        simp only [Int.mul_one]
        rw [Int.mul_comm]
        exact hmul
      exact qAdd_congr (qMul_congr hc (qEq_refl _)) ih'

/-- Theorem 17 (Exact Integer-Carrier Integration Soundness):
    Whenever `compileIntCarrierAntideriv p = .ok F`:
    (1) `F(0) = 0`,
    (2) For EVERY `x, c : Int`, `F(x) + c` equals the exact rational indefinite integral
        `integral(normalizeIntPoly p)(x, c)` with zero rounding or truncation,
    (3) `F` satisfies the exact Fundamental Theorem of Calculus `d/dx F(x) = normalizeIntPoly p(x)`,
    (4) For EVERY `x : Int`, `evalIntPoly (normalizeIntPoly p) x = evalIntPoly p x`. -/
theorem compileIntCarrierAntideriv_sound (p F : IntPoly)
    (hok : compileIntCarrierAntideriv p = .ok F) :
    evalIntPoly F 0 = 0 ∧
    (∀ x c : Int,
      qOfInt (evalIntPoly F x + c) ≈q
        indefIntegral (embedIntPoly (normalizeIntPoly p)) (qOfInt x) (qOfInt c)) ∧
    (∀ x : RatQ,
      evalPoly (diffPoly (embedIntPoly F)) x ≈q
        evalPoly (embedIntPoly (normalizeIntPoly p)) x) ∧
    (∀ x : Int, evalIntPoly (normalizeIntPoly p) x = evalIntPoly p x) := by
  unfold compileIntCarrierAntideriv at hok
  dsimp only at hok
  split at hok
  · rename_i hall
    injection hok with hF
    subst hF
    refine ⟨evalIntPoly_map_intTermExactInt_zero _, ?_, ?_, evalIntPoly_normalize p⟩
    · intro x c
      unfold indefIntegral
      exact qEq_trans (qOfInt_add _ _) (qAdd_congr (evalIntPoly_intTermExactInt_eq _ x hall) (qEq_refl _))
    · intro x
      exact ftc_intCarrier_poly _ x hall
  · cases hok

/-- Theorem 18 (Fail-Closed Rejection of Fractional Coefficients):
    If ANY normalized monomial `t ∈ normalizeIntPoly p` has `(t.deg + 1) ∤ t.coeff`,
    then `compileIntCarrierAntideriv p = .noClosedForm`. -/
theorem compileIntCarrierAntideriv_rejects_fractional (p : IntPoly) (t : IntTerm)
    (hmem : t ∈ normalizeIntPoly p)
    (hfrac : t.coeff % ((t.deg + 1 : Nat) : Int) ≠ 0) :
    compileIntCarrierAntideriv p = .noClosedForm := by
  unfold compileIntCarrierAntideriv
  dsimp only
  have hfalse : (normalizeIntPoly p).all termIntCarrierOk = false := by
    cases h : (normalizeIntPoly p).all termIntCarrierOk
    · rfl
    · have ht := List.all_eq_true.mp h t hmem
      unfold termIntCarrierOk at ht
      have heq := of_decide_eq_true ht
      exact False.elim (hfrac heq)
  simp [hfalse]

/-- Buggy truncating-division integer integral emitter modeling `emit_sym_int_integral`
    (`lower_ad_sym_emit.zed` line 384) when `IR_DIV` is emitted without checking
    exact divisibility `diff_v % d_lcm = 0`. -/
def emitSymIntIntegralBuggyTrunc (p : IntPoly) (a b : Int) : Int :=
  let L := polyAntiderivLcm p
  (evalScaledBigInt p L b - evalScaledBigInt p L a) / (L : Int)

/-- Counterexample 3 (Fractional Integer Carrier `f(x) = x`):
    The exact antiderivative of `x` is `x^2 / 2 ∉ Z[x]`.
    - `compileIntCarrierAntideriv [⟨1, 1⟩] = .noClosedForm` (fail-closed!),
    - On `[0, 1]`, `emitBigIntDefIntegral` returns `none`,
    - Whereas buggy truncating `IR_DIV` returns `0`, which disagrees with the true
      definite integral `1/2` (`¬ (qOfInt 0 ≈q defIntegral ...)`). -/
theorem counterexample_fractional_int_carrier_x :
    let p : IntPoly := [⟨1, 1⟩]
    compileIntCarrierAntideriv p = .noClosedForm ∧
    emitBigIntDefIntegral p 0 1 = none ∧
    emitSymIntIntegralBuggyTrunc p 0 1 = 0 ∧
    ¬ (qOfInt (emitSymIntIntegralBuggyTrunc p 0 1) ≈q
       defIntegral (embedIntPoly p) (qOfInt 0) (qOfInt 1)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  unfold qEq emitSymIntIntegralBuggyTrunc defIntegral embedIntPoly intPoly
  decide

/-- Counterexample 4 (Fractional Integer Carrier `f(x) = x^2`):
    The exact antiderivative of `x^2` is `x^3 / 3 ∉ Z[x]`.
    - `compileIntCarrierAntideriv [⟨1, 2⟩] = .noClosedForm`,
    - On `[0, 1]`, `emitBigIntDefIntegral` returns `none`,
    - Whereas buggy truncating `IR_DIV` silently returns `0 ≠ 1/3`. -/
theorem counterexample_fractional_int_carrier_x2 :
    let p : IntPoly := [⟨1, 2⟩]
    compileIntCarrierAntideriv p = .noClosedForm ∧
    emitBigIntDefIntegral p 0 1 = none ∧
    emitSymIntIntegralBuggyTrunc p 0 1 = 0 ∧
    ¬ (qOfInt (emitSymIntIntegralBuggyTrunc p 0 1) ≈q
       defIntegral (embedIntPoly p) (qOfInt 0) (qOfInt 1)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  unfold qEq emitSymIntIntegralBuggyTrunc defIntegral embedIntPoly intPoly
  decide

/-- Positive Witness 1 (Combined Like-Degree Terms `x + x = 2*x`):
    Unnormalized `[⟨1, 1⟩, ⟨1, 1⟩]` has individual coefficients not divisible by `2`,
    but after like-term normalization to `[⟨2, 1⟩]`, `compileIntCarrierAntideriv`
    produces the exact integer polynomial `F(x) = x^2`. -/
theorem witness_combined_like_terms_2x :
    compileIntCarrierAntideriv [⟨1, 1⟩, ⟨1, 1⟩] = .ok [⟨1, 2⟩] := by
  decide

/-- Positive Witness 2 (Canonical C27 Benchmarks `5*x^4` and `11*x^10`):
    Both pass the integer-carrier gate with exact antiderivatives `x^5` and `x^11`. -/
theorem witness_canonical_5x4_and_11x10 :
    compileIntCarrierAntideriv [⟨5, 4⟩] = .ok [⟨1, 5⟩] ∧
    compileIntCarrierAntideriv [⟨11, 10⟩] = .ok [⟨1, 11⟩] := by
  decide

/-! ## 5. `log(|x|)` Signed-Domain Soundness for `1/x` and Linear Reciprocals `c / (a*x + b)` -/

/-- Symbolic elementary expression AST distinguishing raw `log(u)` (requires `u > 0`)
    from domain-safe `logAbs(u)` = `log(|u|)` (requires only `u ≠ 0`). -/
inductive ElemExpr where
  | eRat (q : RatQ)
  | eVar (v : String)
  | eNeg (u : ElemExpr)
  | eAdd (u v : ElemExpr)
  | eSub (u v : ElemExpr)
  | eMul (u v : ElemExpr)
  | eDiv (u v : ElemExpr)
  | eAbs (u : ElemExpr)
  | eLog (u : ElemExpr)
  | eLogAbs (u : ElemExpr)
  | eExp (u : ElemExpr)
  | eSin (u : ElemExpr)
  | eCos (u : ElemExpr)
  deriving DecidableEq, Repr

/-- Exact rational evaluation of the algebraic sub-language (linear/rational arguments). -/
def evalAlg : ElemExpr → (String → RatQ) → Option RatQ
  | .eRat q, _ => some q
  | .eVar v, env => some (env v)
  | .eNeg u, env => (evalAlg u env).map qNeg
  | .eAdd u v, env =>
      match evalAlg u env, evalAlg v env with
      | some a, some b => some (qAdd a b)
      | _, _ => none
  | .eSub u v, env =>
      match evalAlg u env, evalAlg v env with
      | some a, some b => some (qSub a b)
      | _, _ => none
  | .eMul u v, env =>
      match evalAlg u env, evalAlg v env with
      | some a, some b => some (qMul a b)
      | _, _ => none
  | .eDiv u v, env =>
      match evalAlg u env, evalAlg v env with
      | some a, some b => qDiv a b
      | _, _ => none
  | .eAbs u, env => (evalAlg u env).map qAbs
  | _, _ => none

/-- Exact real-domain validity predicate for elementary expressions at rational point `env`:
    - `eDiv u v`: requires `u, v` in domain and `evalAlg v ≠ 0`.
    - `eLog u`: requires `u` in domain and STRICTLY POSITIVE `evalAlg u > 0`!
    - `eLogAbs u` (`log(|u|)`): requires `u` in domain and NON-ZERO `evalAlg u ≠ 0`
      (valid on BOTH `u > 0` AND `u < 0`!).
    - `eExp`, `eSin`, `eCos`, `eAbs`: total on their argument's domain. -/
def elemInDomain : ElemExpr → (String → RatQ) → Bool
  | .eRat _, _ => true
  | .eVar _, _ => true
  | .eNeg u, env => elemInDomain u env
  | .eAdd u v, env => elemInDomain u env && elemInDomain v env
  | .eSub u v, env => elemInDomain u env && elemInDomain v env
  | .eMul u v, env => elemInDomain u env && elemInDomain v env
  | .eDiv u v, env =>
      elemInDomain u env && elemInDomain v env &&
      match evalAlg v env with
      | some b => qIsNonZero b
      | none => false
  | .eAbs u, env => elemInDomain u env
  | .eLog u, env =>
      elemInDomain u env &&
      match evalAlg u env with
      | some a => qIsPos a
      | none => false
  | .eLogAbs u, env =>
      elemInDomain u env &&
      match evalAlg u env with
      | some a => qIsNonZero a
      | none => false
  | .eExp u, env => elemInDomain u env
  | .eSin u, env => elemInDomain u env
  | .eCos u, env => elemInDomain u env

/-- Symbolic differentiation on `ElemExpr` with exact branch-unified rule:
    `d/dx log(|u|) = u' / u` (valid for both `u > 0` and `u < 0`, since
    on `u > 0`, `d/dx log(u) = u' / u`, and on `u < 0`, `d/dx log(-u) = (-u') / (-u) = u' / u`). -/
def elemDiff (e : ElemExpr) (var : String) : ElemExpr :=
  match e with
  | .eRat _ => .eRat qZero
  | .eVar v => if v = var then .eRat qOne else .eRat qZero
  | .eNeg u => .eNeg (elemDiff u var)
  | .eAdd u v => .eAdd (elemDiff u var) (elemDiff v var)
  | .eSub u v => .eSub (elemDiff u var) (elemDiff v var)
  | .eMul (.eRat c) v => .eMul (.eRat c) (elemDiff v var)
  | .eMul u v => .eAdd (.eMul (elemDiff u var) v) (.eMul u (elemDiff v var))
  | .eDiv u v =>
      .eDiv (.eSub (.eMul (elemDiff u var) v) (.eMul u (elemDiff v var))) (.eMul v v)
  | .eAbs u => .eDiv (.eMul u (elemDiff u var)) (.eAbs u)
  | .eLog u => .eDiv (elemDiff u var) u
  | .eLogAbs u => .eDiv (elemDiff u var) u
  | .eExp u => .eMul (.eExp u) (elemDiff u var)
  | .eSin u => .eMul (.eCos u) (elemDiff u var)
  | .eCos u => .eNeg (.eMul (.eSin u) (elemDiff u var))

/-- Signed-branch expansion of `log(|u|)` at a point where `u` has known nonzero sign:
    - If `u > 0`: expands to `log(u)`.
    - If `u < 0`: expands to `log(-u)`. -/
def signedBranchLog (u : ElemExpr) (isPositiveBranch : Bool) : ElemExpr :=
  if isPositiveBranch then .eLog u else .eLog (.eNeg u)

/-- Theorem 19 (Signed-Branch Domain Soundness of `log(|u|)`):
    For any algebraic subexpression `u` evaluating to `val ≠ 0`:
    - `log(|u|)` is in-domain (`elemInDomain (.eLogAbs u) env = true`),
    - If `val > 0`, the positive branch `log(u)` is in-domain,
    - If `val < 0`, the negative branch `log(-u)` is in-domain (`-val > 0`),
    - In BOTH branches, `d/dx (signedBranchLog u b)` evaluates to the EXACT same
      rational derivative `u' / u` as `d/dx (log(|u|))`! -/
theorem logAbs_domain_iff_nonzero (u : ElemExpr) (env : String → RatQ) (val : RatQ)
    (hdom : elemInDomain u env = true)
    (heval : evalAlg u env = some val) :
    elemInDomain (.eLogAbs u) env = true ↔ val.num ≠ 0 := by
  simp [elemInDomain, hdom, heval, qIsNonZero]

theorem logAbs_signed_branch_in_domain (u : ElemExpr) (env : String → RatQ) (val : RatQ)
    (hdom : elemInDomain u env = true)
    (heval : evalAlg u env = some val)
    (hne : val.num ≠ 0) :
    elemInDomain (.eLogAbs u) env = true ∧
    (0 < val.num → elemInDomain (signedBranchLog u true) env = true) ∧
    (val.num < 0 → elemInDomain (signedBranchLog u false) env = true) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [elemInDomain, hdom, heval, qIsNonZero, hne]
  · intro hpos
    simp [signedBranchLog, elemInDomain, hdom, heval, qIsPos, hpos]
  · intro hneg
    simp only [signedBranchLog, Bool.false_eq_true, ↓reduceIte, elemInDomain, hdom,
               Bool.true_and, evalAlg, heval, Option.map_some, qNeg, qIsPos, decide_eq_true_eq]
    omega

/-- Algebraic cancellation `(-du) / (-u) ≈q du / u` proving negative-branch derivative identity. -/
theorem qDiv_neg_neg {du u res1 res2 : RatQ}
    (h1 : qDiv (qNeg du) (qNeg u) = some res1)
    (h2 : qDiv du u = some res2) :
    res1 ≈q res2 := by
  unfold qDiv at h1 h2
  cases hi1 : qInv (qNeg u) with
  | none => rw [hi1] at h1; cases h1
  | some inv1 =>
      rw [hi1] at h1; injection h1 with h1; subst h1
      cases hi2 : qInv u with
      | none => rw [hi2] at h2; cases h2
      | some inv2 =>
          rw [hi2] at h2; injection h2 with h2; subst h2
          unfold qInv qNeg at hi1
          unfold qInv at hi2
          split at hi2
          · rename_i hpos
            have hneg : ¬ (0 < -u.num) := by omega
            have hlt : -u.num < 0 := by omega
            simp only [hneg, ↓reduceDIte, hlt] at hi1
            injection hi1 with hi1; subst hi1
            injection hi2 with hi2; subst hi2
            unfold qEq qMul qNeg
            simp [Int.neg_mul_neg]
          · split at hi2
            · rename_i hnpos hneg
              have hpos' : 0 < -u.num := by omega
              simp only [hpos', ↓reduceDIte] at hi1
              injection hi1 with hi1; subst hi1
              injection hi2 with hi2; subst hi2
              unfold qEq qMul qNeg
              simp [Int.mul_neg, Int.neg_mul]
            · cases hi2

/-- Theorem 20 (Negative-Branch Derivative Identity for `log(|u|)`):
    On the negative branch `u < 0`, differentiating `log(-u)` yields `(-u') / (-u)`,
    which is rationally identical (`≈q`) to `u' / u = elemDiff (.eLogAbs u) var`! -/
theorem logAbs_neg_branch_diff_equiv (u : ElemExpr) (var : String) (env : String → RatQ)
    (val duVal : RatQ)
    (hu : evalAlg u env = some val)
    (hdu : evalAlg (elemDiff u var) env = some duVal)
    (hne : val.num ≠ 0) :
    ∃ rNeg rAbs,
      evalAlg (elemDiff (signedBranchLog u false) var) env = some rNeg ∧
      evalAlg (elemDiff (.eLogAbs u) var) env = some rAbs ∧
      rNeg ≈q rAbs := by
  have hnegNe : (qNeg val).num ≠ 0 := by
    unfold qNeg; dsimp only; omega
  rcases qInv_some_of_ne_zero val hne with ⟨invU, hinvU⟩
  rcases qInv_some_of_ne_zero (qNeg val) hnegNe with ⟨invNegU, hinvNegU⟩
  have hdivAbs : qDiv duVal val = some (qMul duVal invU) := by
    unfold qDiv; rw [hinvU]
  have hdivNeg : qDiv (qNeg duVal) (qNeg val) = some (qMul (qNeg duVal) invNegU) := by
    unfold qDiv; rw [hinvNegU]
  refine ⟨qMul (qNeg duVal) invNegU, qMul duVal invU, ?_, ?_, qDiv_neg_neg hdivNeg hdivAbs⟩
  · simp [signedBranchLog, elemDiff, evalAlg, hu, hdu, hdivNeg]
  · simp [elemDiff, evalAlg, hu, hdu, hdivAbs]

/-- Linear expression `a * x + b`. -/
def linearExpr (a b : RatQ) (var : String) : ElemExpr :=
  .eAdd (.eMul (.eRat a) (.eVar var)) (.eRat b)

/-- Linear reciprocal integrand `c / (a * x + b)`. -/
def linearRecipIntegrand (c a b : RatQ) (var : String) : ElemExpr :=
  .eDiv (.eRat c) (linearExpr a b var)

/-- Sound closed-form antiderivative of `c / (a * x + b)` with constant of integration `C`:
    `(c / a) * log(|a * x + b|) + C` (returning `none` when `a = 0`). -/
def integrateLinearRecip (c a b C : RatQ) (var : String) : Option ElemExpr :=
  match qDiv c a with
  | none => none
  | some ca => some (.eAdd (.eMul (.eRat ca) (.eLogAbs (linearExpr a b var))) (.eRat C))

/-- Buggy raw-`log` antiderivative mirroring `lower_ad_sym_int.zed` line 198
    (`#sCall1("log", v)` without `abs`). -/
def integrateLinearRecipBuggyRawLog (c a b C : RatQ) (var : String) : Option ElemExpr :=
  match qDiv c a with
  | none => none
  | some ca => some (.eAdd (.eMul (.eRat ca) (.eLog (linearExpr a b var))) (.eRat C))

/-- Theorem 21 (Linear Reciprocal `log(|a*x + b|)` Domain & FTC Soundness):
    For any `c, a, b, C : RatQ` with `a ≠ 0`, and any `x` with `a * x + b ≠ 0`:
    1. `integrateLinearRecip c a b C var = some F`,
    2. `F` is in-domain at `x` (both when `a * x + b > 0` and when `a * x + b < 0`),
    3. `elemDiff F var` evaluates at `x` to the EXACT integrand `c / (a * x + b)`! -/
theorem integrateLinearRecip_sound (c a b C x : RatQ) (var : String)
    (ha : a.num ≠ 0)
    (hlin : (qAdd (qMul a x) b).num ≠ 0) :
    let env : String → RatQ := fun s => if s = var then x else qZero
    ∃ F dVal fVal,
      integrateLinearRecip c a b C var = some F ∧
      elemInDomain F env = true ∧
      evalAlg (elemDiff F var) env = some dVal ∧
      evalAlg (linearRecipIntegrand c a b var) env = some fVal ∧
      dVal ≈q fVal := by
  intro env
  rcases qInv_some_of_ne_zero a ha with ⟨invA, hinvA⟩
  have hdivCA : qDiv c a = some (qMul c invA) := by unfold qDiv; rw [hinvA]
  let ca := qMul c invA
  let F := ElemExpr.eAdd (.eMul (.eRat ca) (.eLogAbs (linearExpr a b var))) (.eRat C)
  have hF : integrateLinearRecip c a b C var = some F := by
    unfold integrateLinearRecip; rw [hdivCA]
  have hlinEval : evalAlg (linearExpr a b var) env = some (qAdd (qMul a x) b) := by
    simp [linearExpr, evalAlg, env]
  have hFdom : elemInDomain F env = true := by
    have hld : elemInDomain (linearExpr a b var) env = true := by
      simp [linearExpr, elemInDomain]
    simp [F, elemInDomain, hld, hlinEval, qIsNonZero, hlin]
  rcases qInv_some_of_ne_zero (qAdd (qMul a x) b) hlin with ⟨invL, hinvL⟩
  let duA := qAdd (qMul a qOne) qZero
  have hdivL : qDiv duA (qAdd (qMul a x) b) = some (qMul duA invL) := by
    unfold qDiv; rw [hinvL]
  have hdivF : qDiv c (qAdd (qMul a x) b) = some (qMul c invL) := by
    unfold qDiv; rw [hinvL]
  let dVal := qAdd (qMul ca (qMul duA invL)) qZero
  let fVal := qMul c invL
  have hduA_eq_a : duA ≈q a :=
    qEq_trans (qAdd_congr (qMul_one_right a) (qEq_refl qZero)) (qAdd_zero_right a)
  have hca_mul_a : qMul ca a ≈q c :=
    qEq_trans (qMul_assoc c invA a)
      (qEq_trans (qMul_congr (qEq_refl c) (qEq_trans (qMul_comm invA a) (qInv_mul_right hinvA)))
        (qMul_one_right c))
  have hdEqF : dVal ≈q fVal := by
    have h1 : dVal ≈q qMul ca (qMul duA invL) := qAdd_zero_right _
    have h2 : qMul ca (qMul duA invL) ≈q qMul ca (qMul a invL) :=
      qMul_congr (qEq_refl ca) (qMul_congr hduA_eq_a (qEq_refl invL))
    have h3 : qMul ca (qMul a invL) ≈q qMul (qMul ca a) invL :=
      qEq_symm (qMul_assoc ca a invL)
    have h4 : qMul (qMul ca a) invL ≈q qMul c invL :=
      qMul_congr hca_mul_a (qEq_refl invL)
    exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 h4))
  refine ⟨F, dVal, fVal, hF, hFdom, ?_, ?_, hdEqF⟩
  · simp [F, linearExpr, elemDiff, evalAlg, env, duA, dVal, hdivL]
  · simp [linearRecipIntegrand, linearExpr, evalAlg, env, fVal, hdivF]

/-- Checks whether the closed interval `[lo, hi]` contains or crosses the pole
    `a * x + b = 0` of `c / (a * x + b)`. Returns `true` iff either endpoint
    hits the pole (`v_lo = 0 ∨ v_hi = 0`) OR the endpoints have opposite signs
    (`v_lo * v_hi < 0`), i.e., `v_lo * v_hi ≤ 0`. -/
def intervalCrossesPole (a b lo hi : RatQ) : Bool :=
  let vLo := qAdd (qMul a lo) b
  let vHi := qAdd (qMul a hi) b
  decide (vLo.num * vHi.num ≤ 0)

/-- Result of definite integration of `c / (a * x + b)` on `[lo, hi]`. -/
inductive LogDefIntegralResult where
  | ok (coeff : RatQ) (ratioArg : RatQ)
  | poleSingularity
  deriving DecidableEq, Repr

/-- Domain-safe definite integrator for `∫_lo^hi c / (a * x + b) dx`:
    rejects `a = 0` or any interval crossing/touching the pole `a * x + b = 0`,
    and otherwise returns `(c / a) * log(|a*hi + b| / |a*lo + b|)` with
    strictly positive `ratioArg > 0`. -/
def defIntegrateLinearRecip (c a b lo hi : RatQ) : LogDefIntegralResult :=
  if intervalCrossesPole a b lo hi then
    .poleSingularity
  else
    let vLo := qAdd (qMul a lo) b
    let vHi := qAdd (qMul a hi) b
    match qDiv c a, qDiv (qAbs vHi) (qAbs vLo) with
    | some ca, some ratio => .ok ca ratio
    | _, _ => .poleSingularity

/-- Theorem 22 (Safe Definite Linear-Reciprocal Integral Positivity & Pole Rejection):
    1. Whenever `intervalCrossesPole a b lo hi = true`, `defIntegrateLinearRecip`
       fails closed with `.poleSingularity`.
    2. Whenever `defIntegrateLinearRecip c a b lo hi = .ok ca ratio`, BOTH endpoints
       are nonzero with the SAME sign, and `ratio` is STRICTLY POSITIVE (`0 < ratio.num`),
       so `log(ratio)` is guaranteed in-domain! -/
theorem defIntegrateLinearRecip_rejects_pole (c a b lo hi : RatQ)
    (hpole : intervalCrossesPole a b lo hi = true) :
    defIntegrateLinearRecip c a b lo hi = .poleSingularity := by
  simp [defIntegrateLinearRecip, hpole]

theorem defIntegrateLinearRecip_ratio_pos (c a b lo hi ca ratio : RatQ)
    (hok : defIntegrateLinearRecip c a b lo hi = .ok ca ratio) :
    0 < ratio.num ∧
    (qAdd (qMul a lo) b).num ≠ 0 ∧
    (qAdd (qMul a hi) b).num ≠ 0 := by
  unfold defIntegrateLinearRecip at hok
  split at hok
  · cases hok
  · rename_i hnoPole
    dsimp only at hok
    have hgt : 0 < (qAdd (qMul a lo) b).num * (qAdd (qMul a hi) b).num := by
      unfold intervalCrossesPole at hnoPole
      simp only [decide_eq_true_eq, Int.not_le] at hnoPole
      exact hnoPole
    have hloNe : (qAdd (qMul a lo) b).num ≠ 0 := by
      intro hz; rw [hz, Int.zero_mul] at hgt; omega
    have hhiNe : (qAdd (qMul a hi) b).num ≠ 0 := by
      intro hz; rw [hz, Int.mul_zero] at hgt; omega
    cases hca : qDiv c a with
    | none => rw [hca] at hok; cases hok
    | some ca' =>
        rw [hca] at hok
        cases hrat : qDiv (qAbs (qAdd (qMul a hi) b)) (qAbs (qAdd (qMul a lo) b)) with
        | none => rw [hrat] at hok; cases hok
        | some ratio' =>
            rw [hrat] at hok
            injection hok with _ hreq
            subst hreq
            refine ⟨?_, hloNe, hhiNe⟩
            unfold qDiv at hrat
            cases hinv : qInv (qAbs (qAdd (qMul a lo) b)) with
            | none => rw [hinv] at hrat; cases hrat
            | some inv =>
                rw [hinv] at hrat
                injection hrat with hr
                subst hr
                have habsLoPos : 0 < (qAbs (qAdd (qMul a lo) b)).num := by
                  unfold qAbs; dsimp only; split <;> omega
                have habsHiPos : 0 < (qAbs (qAdd (qMul a hi) b)).num := by
                  unfold qAbs; dsimp only; split <;> omega
                unfold qInv at hinv
                simp only [habsLoPos, ↓reduceDIte] at hinv
                injection hinv with hi; subst hi
                unfold qMul; dsimp only
                exact Int.mul_pos habsHiPos (qAbs (qAdd (qMul a lo) b)).den_pos

/-- Counterexample 5 (Raw `log(x)` Fails on Negative Domain `x = -2` for `1/x`):
    At `x = -2`:
    - The integrand `1/x` is in-domain (`-2 ≠ 0`),
    - Sound `log(|x|)` (`integrateLinearRecip 1 1 0 0 "x"`) IS in-domain (`|-2| = 2 > 0`),
    - Buggy raw `log(x)` (`integrateLinearRecipBuggyRawLog 1 1 0 0 "x"`) FAILS domain check! -/
theorem counterexample_raw_log_fails_negative_domain :
    let env : String → RatQ := fun s => if s = "x" then qOfInt (-2) else qZero
    let integrand := linearRecipIntegrand qOne qOne qZero "x"
    elemInDomain integrand env = true ∧
    (∃ Fsound, integrateLinearRecip qOne qOne qZero qZero "x" = some Fsound ∧
               elemInDomain Fsound env = true) ∧
    (∃ Fbuggy, integrateLinearRecipBuggyRawLog qOne qOne qZero qZero "x" = some Fbuggy ∧
               elemInDomain Fbuggy env = false) := by
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨.eAdd (.eMul (.eRat (qMul qOne ⟨1, 1, by omega⟩))
              (.eLogAbs (linearExpr qOne qZero "x"))) (.eRat qZero), by decide, by decide⟩
  · refine ⟨.eAdd (.eMul (.eRat (qMul qOne ⟨1, 1, by omega⟩))
              (.eLog (linearExpr qOne qZero "x"))) (.eRat qZero), by decide, by decide⟩

/-- Counterexample 6 (Definite Integral Across Pole `∫_{-1}^{1} (1/x) dx`):
    The interval `[-1, 1]` crosses the pole `x = 0`, so `intervalCrossesPole` triggers
    and `defIntegrateLinearRecip` fails closed with `.poleSingularity`, whereas naive
    endpoint subtraction on `|1| / |-1| = 1` would spuriously yield `log(1) = 0`. -/
theorem counterexample_definite_integral_crosses_pole :
    intervalCrossesPole qOne qZero (qOfInt (-1)) (qOfInt 1) = true ∧
    defIntegrateLinearRecip qOne qOne qZero (qOfInt (-1)) (qOfInt 1) = .poleSingularity ∧
    qAbs (qOfInt 1) = qAbs (qOfInt (-1)) := by
  decide

/-- Positive Witness 3 (Definite Integral on Negative Component `∫_{-4}^{-2} (1/x) dx`):
    Both endpoints lie in `(-∞, 0)`, so `intervalCrossesPole = false`, and
    `defIntegrateLinearRecip` succeeds with positive ratio `|-2| / |-4| = 1/2 > 0`. -/
theorem witness_logAbs_negative_component_definite :
    intervalCrossesPole qOne qZero (qOfInt (-4)) (qOfInt (-2)) = false ∧
    ∃ ca ratio,
      defIntegrateLinearRecip qOne qOne qZero (qOfInt (-4)) (qOfInt (-2)) = .ok ca ratio ∧
      ratio ≈q ⟨1, 2, by omega⟩ := by
  refine ⟨by decide, ?_⟩
  refine ⟨qMul qOne ⟨1, 1, by omega⟩,
          qMul (qAbs (qAdd (qMul qOne (qOfInt (-2))) qZero))
               ⟨(qAbs (qAdd (qMul qOne (qOfInt (-4))) qZero)).den,
                (qAbs (qAdd (qMul qOne (qOfInt (-4))) qZero)).num, by decide⟩,
          by decide, by unfold qEq; decide⟩


/-! ## 6. Flat-Arena `SymAst` DAG Memoization Equivalence & Exponential Blowup Refutation (C26) -/

/-- Symbolic expression node in the flat append-only `SymAst` arena, mirroring
    `SymNode` in `zed/selfhost/stage1_driver/lower_ad_sym_diff.zed`. -/
inductive DagNode where
  | sRat (q : RatQ)
  | sVar (v : String)
  | sNeg (u : Nat)
  | sAdd (u v : Nat)
  | sSub (u v : Nat)
  | sMul (u v : Nat)
  | sPow (u : Nat) (k : Nat)
  deriving DecidableEq, Repr

/-- Flat append-only symbolic DAG arena (`nodes[id]`). -/
structure SymDag where
  nodes : List DagNode
  deriving DecidableEq, Repr

/-- Safe node lookup defaulting to `0/1` on out-of-bounds, mirroring `sa_get`. -/
def dagGet (g : SymDag) (id : Nat) : DagNode :=
  g.nodes.getD id (.sRat qZero)

/-- Append-only node allocation, mirroring `sa_push`. -/
def dagPush (g : SymDag) (n : DagNode) : SymDag × Nat :=
  (⟨g.nodes ++ [n]⟩, g.nodes.length)

/-- Topological acyclicity predicate: all child indices of `n` are strictly `< bound`. -/
def nodeChildrenLt (n : DagNode) (bound : Nat) : Prop :=
  match n with
  | .sRat _ => True
  | .sVar _ => True
  | .sNeg u => u < bound
  | .sAdd u v => u < bound ∧ v < bound
  | .sSub u v => u < bound ∧ v < bound
  | .sMul u v => u < bound ∧ v < bound
  | .sPow u _ => u < bound

/-- Well-formedness of a flat-arena DAG: every node `i < len` only references children `< i`. -/
def DagWf (g : SymDag) : Prop :=
  ∀ i, i < g.nodes.length → nodeChildrenLt (dagGet g i) i

/-- Monotonic arena extension: `g2` preserves all existing node IDs of `g1`. -/
def DagExtends (g1 g2 : SymDag) : Prop :=
  g1.nodes.length ≤ g2.nodes.length ∧
  ∀ i, i < g1.nodes.length → dagGet g2 i = dagGet g1 i

theorem dagExtends_refl (g : SymDag) : DagExtends g g :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem dagExtends_trans {g1 g2 g3 : SymDag}
    (h12 : DagExtends g1 g2) (h23 : DagExtends g2 g3) :
    DagExtends g1 g3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun i hi => by
    rw [h23.2 i (Nat.lt_of_lt_of_le hi h12.1), h12.2 i hi]⟩

theorem dagGet_append_left (xs ys : List DagNode) (i : Nat) (hi : i < xs.length) :
    (⟨xs ++ ys⟩ : SymDag).nodes.getD i (.sRat qZero) = xs.getD i (.sRat qZero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem dagGet_append_self (xs : List DagNode) (n : DagNode) :
    (⟨xs ++ [n]⟩ : SymDag).nodes.getD xs.length (.sRat qZero) = n := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
             Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Theorem 23 (Append-Only Arena Monotonicity & Well-Formedness Preservation):
    Pushing a node `n` whose children are `< g.nodes.length` produces a strictly
    larger well-formed DAG extending `g`, with `dagGet g' id = n`. -/
theorem dagPush_props (g : SymDag) (n : DagNode)
    (hwf : DagWf g) (hch : nodeChildrenLt n g.nodes.length) :
    let res := dagPush g n
    DagWf res.1 ∧
    DagExtends g res.1 ∧
    res.2 = g.nodes.length ∧
    res.2 < res.1.nodes.length ∧
    dagGet res.1 res.2 = n := by
  dsimp only [dagPush]
  have hlen : (g.nodes ++ [n]).length = g.nodes.length + 1 := by simp
  refine ⟨?_, ?_, rfl, by simp [hlen], dagGet_append_self g.nodes n⟩
  · intro i hi
    rw [hlen] at hi
    by_cases hlt : i < g.nodes.length
    · unfold dagGet
      rw [dagGet_append_left g.nodes [n] i hlt]
      exact hwf i hlt
    · have heq : i = g.nodes.length := by omega
      subst heq
      unfold dagGet
      rw [dagGet_append_self g.nodes n]
      exact hch
  · refine ⟨by simp [hlen], fun i hi => ?_⟩
    unfold dagGet
    exact dagGet_append_left g.nodes [n] i hi

/-- Exact rational evaluation of a flat-arena `SymDag` node `id` (structurally
    terminating by well-founded recursion on `id`). -/
def evalDag (g : SymDag) (env : String → RatQ) (id : Nat) : RatQ :=
  match dagGet g id with
  | .sRat q => q
  | .sVar v => env v
  | .sNeg u => if _ : u < id then qNeg (evalDag g env u) else qZero
  | .sAdd u v =>
      if _ : u < id ∧ v < id then qAdd (evalDag g env u) (evalDag g env v) else qZero
  | .sSub u v =>
      if _ : u < id ∧ v < id then qSub (evalDag g env u) (evalDag g env v) else qZero
  | .sMul u v =>
      if _ : u < id ∧ v < id then qMul (evalDag g env u) (evalDag g env v) else qZero
  | .sPow u k =>
      if _ : u < id then qPow (evalDag g env u) k else qZero
termination_by id

/-- Exact mathematical symbolic derivative semantics of a flat-arena `SymDag` node `id`. -/
def exactDiffDag (g : SymDag) (env : String → RatQ) (var : String) (id : Nat) : RatQ :=
  match dagGet g id with
  | .sRat _ => qZero
  | .sVar v => if v = var then qOne else qZero
  | .sNeg u => if _ : u < id then qNeg (exactDiffDag g env var u) else qZero
  | .sAdd u v =>
      if _ : u < id ∧ v < id then
        qAdd (exactDiffDag g env var u) (exactDiffDag g env var v)
      else qZero
  | .sSub u v =>
      if _ : u < id ∧ v < id then
        qSub (exactDiffDag g env var u) (exactDiffDag g env var v)
      else qZero
  | .sMul u v =>
      if _ : u < id ∧ v < id then
        qAdd (qMul (exactDiffDag g env var u) (evalDag g env v))
             (qMul (evalDag g env u) (exactDiffDag g env var v))
      else qZero
  | .sPow u k =>
      if _ : u < id then
        match k with
        | 0 => qZero
        | k' + 1 =>
            qMul (qMul (qOfNat (k' + 1)) (qPow (evalDag g env u) k'))
                 (exactDiffDag g env var u)
      else qZero
termination_by id

/-- Theorem 24 (Arena Extension Preserves Evaluation):
    Appending new nodes to `g` never changes `evalDag` on any existing node `id < g.nodes.length`. -/
theorem dagExtends_preserves_eval {g1 g2 : SymDag} (hext : DagExtends g1 g2)
    (env : String → RatQ) :
    ∀ id, id < g1.nodes.length → evalDag g2 env id = evalDag g1 env id := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
      intro hid
      rw [evalDag.eq_def g2 env id, evalDag.eq_def g1 env id, hext.2 id hid]
      cases dagGet g1 id with
      | sRat _ => rfl
      | sVar _ => rfl
      | sNeg u =>
          dsimp only; split
          · rename_i hu
            rw [ih u hu (Nat.lt_trans hu hid)]
          · rfl
      | sAdd u v =>
          dsimp only; split
          · rename_i huv
            rw [ih u huv.1 (Nat.lt_trans huv.1 hid), ih v huv.2 (Nat.lt_trans huv.2 hid)]
          · rfl
      | sSub u v =>
          dsimp only; split
          · rename_i huv
            rw [ih u huv.1 (Nat.lt_trans huv.1 hid), ih v huv.2 (Nat.lt_trans huv.2 hid)]
          · rfl
      | sMul u v =>
          dsimp only; split
          · rename_i huv
            rw [ih u huv.1 (Nat.lt_trans huv.1 hid), ih v huv.2 (Nat.lt_trans huv.2 hid)]
          · rfl
      | sPow u k =>
          dsimp only; split
          · rename_i hu
            rw [ih u hu (Nat.lt_trans hu hid)]
          · rfl

/-- Theorem 25 (Arena Extension Preserves Exact Derivative Semantics):
    Appending new nodes to `g` never changes `exactDiffDag` on any existing node. -/
theorem dagExtends_preserves_exactDiff {g1 g2 : SymDag} (hext : DagExtends g1 g2)
    (env : String → RatQ) (var : String) :
    ∀ id, id < g1.nodes.length → exactDiffDag g2 env var id = exactDiffDag g1 env var id := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
      intro hid
      rw [exactDiffDag.eq_def g2 env var id, exactDiffDag.eq_def g1 env var id, hext.2 id hid]
      cases dagGet g1 id with
      | sRat _ => rfl
      | sVar _ => rfl
      | sNeg u =>
          dsimp only; split
          · rename_i hu
            rw [ih u hu (Nat.lt_trans hu hid)]
          · rfl
      | sAdd u v =>
          dsimp only; split
          · rename_i huv
            rw [ih u huv.1 (Nat.lt_trans huv.1 hid), ih v huv.2 (Nat.lt_trans huv.2 hid)]
          · rfl
      | sSub u v =>
          dsimp only; split
          · rename_i huv
            rw [ih u huv.1 (Nat.lt_trans huv.1 hid), ih v huv.2 (Nat.lt_trans huv.2 hid)]
          · rfl
      | sMul u v =>
          dsimp only; split
          · rename_i huv
            rw [ih u huv.1 (Nat.lt_trans huv.1 hid), ih v huv.2 (Nat.lt_trans huv.2 hid),
                dagExtends_preserves_eval hext env u (Nat.lt_trans huv.1 hid),
                dagExtends_preserves_eval hext env v (Nat.lt_trans huv.2 hid)]
          · rfl
      | sPow u k =>
          dsimp only; split
          · rename_i hu
            cases k with
            | zero => rfl
            | succ k' =>
                rw [ih u hu (Nat.lt_trans hu hid),
                    dagExtends_preserves_eval hext env u (Nat.lt_trans hu hid)]
          · rfl

/-- Unmemoized recursive `SymAst` differentiation mirroring `sym_diff_node` in
    `zed/selfhost/stage1_driver/lower_ad_sym_diff.zed`. -/
def diffDagUnmemo (g : SymDag) (id : Nat) (var : String) : SymDag × Nat :=
  match dagGet g id with
  | .sRat _ => dagPush g (.sRat qZero)
  | .sVar v => dagPush g (.sRat (if v = var then qOne else qZero))
  | .sNeg u =>
      if _ : u < id then
        let r1 := diffDagUnmemo g u var
        dagPush r1.1 (.sNeg r1.2)
      else dagPush g (.sRat qZero)
  | .sAdd u v =>
      if _ : u < id ∧ v < id then
        let r1 := diffDagUnmemo g u var
        let r2 := diffDagUnmemo r1.1 v var
        dagPush r2.1 (.sAdd r1.2 r2.2)
      else dagPush g (.sRat qZero)
  | .sSub u v =>
      if _ : u < id ∧ v < id then
        let r1 := diffDagUnmemo g u var
        let r2 := diffDagUnmemo r1.1 v var
        dagPush r2.1 (.sSub r1.2 r2.2)
      else dagPush g (.sRat qZero)
  | .sMul u v =>
      if _ : u < id ∧ v < id then
        let r1 := diffDagUnmemo g u var
        let r2 := diffDagUnmemo r1.1 v var
        let p1 := dagPush r2.1 (.sMul r1.2 v)
        let p2 := dagPush p1.1 (.sMul u r2.2)
        dagPush p2.1 (.sAdd p1.2 p2.2)
      else dagPush g (.sRat qZero)
  | .sPow u k =>
      if _ : u < id then
        match k with
        | 0 => dagPush g (.sRat qZero)
        | k' + 1 =>
            let r1 := diffDagUnmemo g u var
            let pc := dagPush r1.1 (.sRat (qOfNat (k' + 1)))
            let pp := dagPush pc.1 (.sPow u k')
            let pm := dagPush pp.1 (.sMul pc.2 pp.2)
            dagPush pm.1 (.sMul pm.2 r1.2)
      else dagPush g (.sRat qZero)
termination_by id

/-- Memo table lookup for `SymAst` DAG memoization. -/
def memoLookup : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, v) :: rest, key => if k = key then some v else memoLookup rest key

/-- Memoized `SymAst` DAG differentiation: caches `(id, did)` so every reachable
    DAG node is differentiated at most once, preventing exponential diamond blowup. -/
def diffDagMemo (g : SymDag) (memo : List (Nat × Nat)) (id : Nat) (var : String) :
    SymDag × List (Nat × Nat) × Nat :=
  match memoLookup memo id with
  | some cached => (g, memo, cached)
  | none =>
      let res : SymDag × List (Nat × Nat) × Nat :=
        match dagGet g id with
        | .sRat _ =>
            let p := dagPush g (.sRat qZero)
            (p.1, memo, p.2)
        | .sVar v =>
            let p := dagPush g (.sRat (if v = var then qOne else qZero))
            (p.1, memo, p.2)
        | .sNeg u =>
            if _ : u < id then
              let r1 := diffDagMemo g memo u var
              let p := dagPush r1.1 (.sNeg r1.2.2)
              (p.1, r1.2.1, p.2)
            else
              let p := dagPush g (.sRat qZero)
              (p.1, memo, p.2)
        | .sAdd u v =>
            if _ : u < id ∧ v < id then
              let r1 := diffDagMemo g memo u var
              let r2 := diffDagMemo r1.1 r1.2.1 v var
              let p := dagPush r2.1 (.sAdd r1.2.2 r2.2.2)
              (p.1, r2.2.1, p.2)
            else
              let p := dagPush g (.sRat qZero)
              (p.1, memo, p.2)
        | .sSub u v =>
            if _ : u < id ∧ v < id then
              let r1 := diffDagMemo g memo u var
              let r2 := diffDagMemo r1.1 r1.2.1 v var
              let p := dagPush r2.1 (.sSub r1.2.2 r2.2.2)
              (p.1, r2.2.1, p.2)
            else
              let p := dagPush g (.sRat qZero)
              (p.1, memo, p.2)
        | .sMul u v =>
            if _ : u < id ∧ v < id then
              let r1 := diffDagMemo g memo u var
              let r2 := diffDagMemo r1.1 r1.2.1 v var
              let p1 := dagPush r2.1 (.sMul r1.2.2 v)
              let p2 := dagPush p1.1 (.sMul u r2.2.2)
              let p3 := dagPush p2.1 (.sAdd p1.2 p2.2)
              (p3.1, r2.2.1, p3.2)
            else
              let p := dagPush g (.sRat qZero)
              (p.1, memo, p.2)
        | .sPow u k =>
            if _ : u < id then
              match k with
              | 0 =>
                  let p := dagPush g (.sRat qZero)
                  (p.1, memo, p.2)
              | k' + 1 =>
                  let r1 := diffDagMemo g memo u var
                  let pc := dagPush r1.1 (.sRat (qOfNat (k' + 1)))
                  let pp := dagPush pc.1 (.sPow u k')
                  let pm := dagPush pp.1 (.sMul pc.2 pp.2)
                  let pf := dagPush pm.1 (.sMul pm.2 r1.2.2)
                  (pf.1, r1.2.1, pf.2)
            else
              let p := dagPush g (.sRat qZero)
              (p.1, memo, p.2)
      (res.1, (id, res.2.2) :: res.2.1, res.2.2)
termination_by id

/-- Helper lemma: evaluating a newly pushed node at its returned ID. -/
theorem evalDag_push_sRat (g : SymDag) (q : RatQ) (env : String → RatQ) :
    evalDag (dagPush g (.sRat q)).1 env (dagPush g (.sRat q)).2 = q := by
  rw [evalDag.eq_def]
  dsimp only [dagPush]
  unfold dagGet
  rw [dagGet_append_self]

theorem evalDag_push_sNeg (g : SymDag) (u : Nat) (hu : u < g.nodes.length) (env : String → RatQ) :
    evalDag (dagPush g (.sNeg u)).1 env (dagPush g (.sNeg u)).2 = qNeg (evalDag g env u) := by
  rw [evalDag.eq_def]
  dsimp only [dagPush]
  have hget : dagGet ⟨g.nodes ++ [.sNeg u]⟩ g.nodes.length = .sNeg u := dagGet_append_self _ _
  rw [hget]
  simp only [hu, ↓reduceDIte]
  have hext : DagExtends g ⟨g.nodes ++ [.sNeg u]⟩ :=
    ⟨by simp, fun i hi => dagGet_append_left g.nodes [.sNeg u] i hi⟩
  rw [dagExtends_preserves_eval hext env u hu]

theorem evalDag_push_sAdd (g : SymDag) (u v : Nat)
    (hu : u < g.nodes.length) (hv : v < g.nodes.length) (env : String → RatQ) :
    evalDag (dagPush g (.sAdd u v)).1 env (dagPush g (.sAdd u v)).2 =
      qAdd (evalDag g env u) (evalDag g env v) := by
  rw [evalDag.eq_def]
  dsimp only [dagPush]
  have hget : dagGet ⟨g.nodes ++ [.sAdd u v]⟩ g.nodes.length = .sAdd u v := dagGet_append_self _ _
  rw [hget]
  have huv : u < g.nodes.length ∧ v < g.nodes.length := ⟨hu, hv⟩
  dsimp only; simp only [huv, and_self, ↓reduceDIte]
  have hext : DagExtends g ⟨g.nodes ++ [.sAdd u v]⟩ :=
    ⟨by simp, fun i hi => dagGet_append_left g.nodes [.sAdd u v] i hi⟩
  rw [dagExtends_preserves_eval hext env u hu, dagExtends_preserves_eval hext env v hv]

theorem evalDag_push_sSub (g : SymDag) (u v : Nat)
    (hu : u < g.nodes.length) (hv : v < g.nodes.length) (env : String → RatQ) :
    evalDag (dagPush g (.sSub u v)).1 env (dagPush g (.sSub u v)).2 =
      qSub (evalDag g env u) (evalDag g env v) := by
  rw [evalDag.eq_def]
  dsimp only [dagPush]
  have hget : dagGet ⟨g.nodes ++ [.sSub u v]⟩ g.nodes.length = .sSub u v := dagGet_append_self _ _
  rw [hget]
  have huv : u < g.nodes.length ∧ v < g.nodes.length := ⟨hu, hv⟩
  dsimp only; simp only [huv, and_self, ↓reduceDIte]
  have hext : DagExtends g ⟨g.nodes ++ [.sSub u v]⟩ :=
    ⟨by simp, fun i hi => dagGet_append_left g.nodes [.sSub u v] i hi⟩
  rw [dagExtends_preserves_eval hext env u hu, dagExtends_preserves_eval hext env v hv]

theorem evalDag_push_sMul (g : SymDag) (u v : Nat)
    (hu : u < g.nodes.length) (hv : v < g.nodes.length) (env : String → RatQ) :
    evalDag (dagPush g (.sMul u v)).1 env (dagPush g (.sMul u v)).2 =
      qMul (evalDag g env u) (evalDag g env v) := by
  rw [evalDag.eq_def]
  dsimp only [dagPush]
  have hget : dagGet ⟨g.nodes ++ [.sMul u v]⟩ g.nodes.length = .sMul u v := dagGet_append_self _ _
  rw [hget]
  have huv : u < g.nodes.length ∧ v < g.nodes.length := ⟨hu, hv⟩
  dsimp only; simp only [huv, and_self, ↓reduceDIte]
  have hext : DagExtends g ⟨g.nodes ++ [.sMul u v]⟩ :=
    ⟨by simp, fun i hi => dagGet_append_left g.nodes [.sMul u v] i hi⟩
  rw [dagExtends_preserves_eval hext env u hu, dagExtends_preserves_eval hext env v hv]

theorem evalDag_push_sPow (g : SymDag) (u k : Nat)
    (hu : u < g.nodes.length) (env : String → RatQ) :
    evalDag (dagPush g (.sPow u k)).1 env (dagPush g (.sPow u k)).2 =
      qPow (evalDag g env u) k := by
  rw [evalDag.eq_def]
  dsimp only [dagPush]
  have hget : dagGet ⟨g.nodes ++ [.sPow u k]⟩ g.nodes.length = .sPow u k := dagGet_append_self _ _
  rw [hget]
  simp only [hu, ↓reduceDIte]
  have hext : DagExtends g ⟨g.nodes ++ [.sPow u k]⟩ :=
    ⟨by simp, fun i hi => dagGet_append_left g.nodes [.sPow u k] i hi⟩
  rw [dagExtends_preserves_eval hext env u hu]

/-- Theorem 26 (Unmemoized `SymAst` DAG Differentiation Soundness):
    For every well-formed DAG `g` and node `id < g.nodes.length`, `diffDagUnmemo g id var`
    preserves `DagWf`, extends `g`, returns a valid node ID, and evaluates identically to
    `exactDiffDag g env var id`. -/
theorem diffDagUnmemo_sound (var : String) :
    ∀ id (g : SymDag), DagWf g → id < g.nodes.length →
      let res := diffDagUnmemo g id var
      DagWf res.1 ∧
      DagExtends g res.1 ∧
      res.2 < res.1.nodes.length ∧
      (∀ env, evalDag res.1 env res.2 = exactDiffDag g env var id) := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
      intro g hwf hid
      have hch : nodeChildrenLt (dagGet g id) id := hwf id hid
      rw [diffDagUnmemo.eq_def]
      cases hnode : dagGet g id with
      | sRat q =>
          have hp := dagPush_props g (.sRat qZero) hwf trivial
          refine ⟨hp.1, hp.2.1, hp.2.2.2.1, fun env => ?_⟩
          rw [evalDag_push_sRat, exactDiffDag.eq_def g env var id, hnode]
      | sVar v =>
          have hp := dagPush_props g (.sRat (if v = var then qOne else qZero)) hwf trivial
          refine ⟨hp.1, hp.2.1, hp.2.2.2.1, fun env => ?_⟩
          rw [evalDag_push_sRat, exactDiffDag.eq_def g env var id, hnode]
      | sNeg u =>
          rw [hnode] at hch
          have hu : u < id := hch
          simp only [hu, ↓reduceDIte]
          have h1 := ih u hu g hwf (Nat.lt_trans hu hid)
          rcases h1 with ⟨hwf1, hext1, hlt1, hev1⟩
          have hp := dagPush_props (diffDagUnmemo g u var).1 (.sNeg (diffDagUnmemo g u var).2) hwf1 hlt1
          refine ⟨hp.1, dagExtends_trans hext1 hp.2.1, hp.2.2.2.1, fun env => ?_⟩
          rw [evalDag_push_sNeg _ _ hlt1, hev1 env, exactDiffDag.eq_def g env var id, hnode]
          simp [hu]
      | sAdd u v =>
          rw [hnode] at hch
          have huv : u < id ∧ v < id := hch
          dsimp only; simp only [huv, and_self, ↓reduceDIte]
          have h1 := ih u huv.1 g hwf (Nat.lt_trans huv.1 hid)
          rcases h1 with ⟨hwf1, hext1, hlt1, hev1⟩
          have h2 := ih v huv.2 (diffDagUnmemo g u var).1 hwf1
            (Nat.lt_of_lt_of_le (Nat.lt_trans huv.2 hid) hext1.1)
          rcases h2 with ⟨hwf2, hext2, hlt2, hev2⟩
          have hlt1' : (diffDagUnmemo g u var).2 < (diffDagUnmemo (diffDagUnmemo g u var).1 v var).1.nodes.length :=
            Nat.lt_of_lt_of_le hlt1 hext2.1
          have hp := dagPush_props _ (.sAdd (diffDagUnmemo g u var).2 (diffDagUnmemo (diffDagUnmemo g u var).1 v var).2)
            hwf2 ⟨hlt1', hlt2⟩
          refine ⟨hp.1, dagExtends_trans (dagExtends_trans hext1 hext2) hp.2.1, hp.2.2.2.1, fun env => ?_⟩
          rw [evalDag_push_sAdd _ _ _ hlt1' hlt2, dagExtends_preserves_eval hext2 env _ hlt1,
              hev1 env, hev2 env, dagExtends_preserves_exactDiff hext1 env var v (Nat.lt_trans huv.2 hid),
              exactDiffDag.eq_def g env var id, hnode]
          simp [huv]
      | sSub u v =>
          rw [hnode] at hch
          have huv : u < id ∧ v < id := hch
          dsimp only; simp only [huv, and_self, ↓reduceDIte]
          have h1 := ih u huv.1 g hwf (Nat.lt_trans huv.1 hid)
          rcases h1 with ⟨hwf1, hext1, hlt1, hev1⟩
          have h2 := ih v huv.2 (diffDagUnmemo g u var).1 hwf1
            (Nat.lt_of_lt_of_le (Nat.lt_trans huv.2 hid) hext1.1)
          rcases h2 with ⟨hwf2, hext2, hlt2, hev2⟩
          have hlt1' : (diffDagUnmemo g u var).2 < (diffDagUnmemo (diffDagUnmemo g u var).1 v var).1.nodes.length :=
            Nat.lt_of_lt_of_le hlt1 hext2.1
          have hp := dagPush_props _ (.sSub (diffDagUnmemo g u var).2 (diffDagUnmemo (diffDagUnmemo g u var).1 v var).2)
            hwf2 ⟨hlt1', hlt2⟩
          refine ⟨hp.1, dagExtends_trans (dagExtends_trans hext1 hext2) hp.2.1, hp.2.2.2.1, fun env => ?_⟩
          rw [evalDag_push_sSub _ _ _ hlt1' hlt2, dagExtends_preserves_eval hext2 env _ hlt1,
              hev1 env, hev2 env, dagExtends_preserves_exactDiff hext1 env var v (Nat.lt_trans huv.2 hid),
              exactDiffDag.eq_def g env var id, hnode]
          simp [huv]
      | sMul u v =>
          rw [hnode] at hch
          have huv : u < id ∧ v < id := hch
          dsimp only; simp only [huv, and_self, ↓reduceDIte]
          have h1 := ih u huv.1 g hwf (Nat.lt_trans huv.1 hid)
          rcases h1 with ⟨hwf1, hext1, hlt1, hev1⟩
          have h2 := ih v huv.2 (diffDagUnmemo g u var).1 hwf1
            (Nat.lt_of_lt_of_le (Nat.lt_trans huv.2 hid) hext1.1)
          rcases h2 with ⟨hwf2, hext2, hlt2, hev2⟩
          have hext12 := dagExtends_trans hext1 hext2
          have hlt1' : (diffDagUnmemo g u var).2 < (diffDagUnmemo (diffDagUnmemo g u var).1 v var).1.nodes.length :=
            Nat.lt_of_lt_of_le hlt1 hext2.1
          have hv2 : v < (diffDagUnmemo (diffDagUnmemo g u var).1 v var).1.nodes.length :=
            Nat.lt_of_lt_of_le (Nat.lt_trans huv.2 hid) hext12.1
          have hp1 := dagPush_props _ (.sMul (diffDagUnmemo g u var).2 v) hwf2 ⟨hlt1', hv2⟩
          have hu3 : u < (dagPush (diffDagUnmemo (diffDagUnmemo g u var).1 v var).1 (.sMul (diffDagUnmemo g u var).2 v)).1.nodes.length :=
            Nat.lt_of_lt_of_le (Nat.lt_trans huv.1 hid) (dagExtends_trans hext12 hp1.2.1).1
          have hlt2' : (diffDagUnmemo (diffDagUnmemo g u var).1 v var).2 <
                       (dagPush (diffDagUnmemo (diffDagUnmemo g u var).1 v var).1 (.sMul (diffDagUnmemo g u var).2 v)).1.nodes.length :=
            Nat.lt_of_lt_of_le hlt2 hp1.2.1.1
          have hp2 := dagPush_props _ (.sMul u (diffDagUnmemo (diffDagUnmemo g u var).1 v var).2) hp1.1 ⟨hu3, hlt2'⟩
          have hp1_lt : (dagPush (diffDagUnmemo (diffDagUnmemo g u var).1 v var).1 (.sMul (diffDagUnmemo g u var).2 v)).2 <
                        (dagPush (dagPush (diffDagUnmemo (diffDagUnmemo g u var).1 v var).1 (.sMul (diffDagUnmemo g u var).2 v)).1
                          (.sMul u (diffDagUnmemo (diffDagUnmemo g u var).1 v var).2)).1.nodes.length :=
            Nat.lt_of_lt_of_le hp1.2.2.2.1 hp2.2.1.1
          have hp3 := dagPush_props _ (.sAdd _ _) hp2.1 ⟨hp1_lt, hp2.2.2.2.1⟩
          refine ⟨hp3.1, dagExtends_trans hext12 (dagExtends_trans hp1.2.1 (dagExtends_trans hp2.2.1 hp3.2.1)),
                  hp3.2.2.2.1, fun env => ?_⟩
          rw [evalDag_push_sAdd _ _ _ hp1_lt hp2.2.2.2.1,
              dagExtends_preserves_eval hp2.2.1 env _ hp1.2.2.2.1,
              evalDag_push_sMul _ _ _ hlt1' hv2,
              evalDag_push_sMul _ _ _ hu3 hlt2',
              dagExtends_preserves_eval hext2 env _ hlt1,
              dagExtends_preserves_eval hext12 env v (Nat.lt_trans huv.2 hid),
              dagExtends_preserves_eval (dagExtends_trans hext12 hp1.2.1) env u (Nat.lt_trans huv.1 hid),
              dagExtends_preserves_eval hp1.2.1 env _ hlt2,
              hev1 env, hev2 env,
              dagExtends_preserves_exactDiff hext1 env var v (Nat.lt_trans huv.2 hid),
              exactDiffDag.eq_def g env var id, hnode]
          simp [huv]
      | sPow u k =>
          rw [hnode] at hch
          have hu : u < id := hch
          simp only [hu, ↓reduceDIte]
          cases k with
          | zero =>
              have hp := dagPush_props g (.sRat qZero) hwf trivial
              refine ⟨hp.1, hp.2.1, hp.2.2.2.1, fun env => ?_⟩
              rw [evalDag_push_sRat, exactDiffDag.eq_def g env var id, hnode]
              simp [hu]
          | succ k' =>
              have h1 := ih u hu g hwf (Nat.lt_trans hu hid)
              rcases h1 with ⟨hwf1, hext1, hlt1, hev1⟩
              have hpc := dagPush_props _ (.sRat (qOfNat (k' + 1))) hwf1 trivial
              have hu_pc : u < _ := Nat.lt_of_lt_of_le (Nat.lt_trans hu hid) (dagExtends_trans hext1 hpc.2.1).1
              have hpp := dagPush_props _ (.sPow u k') hpc.1 hu_pc
              have hpc_lt : _ < _ := Nat.lt_of_lt_of_le hpc.2.2.2.1 hpp.2.1.1
              have hpm := dagPush_props _ (.sMul _ _) hpp.1 ⟨hpc_lt, hpp.2.2.2.1⟩
              have hlt1_pm : _ < _ :=
                Nat.lt_of_lt_of_le hlt1 (dagExtends_trans hpc.2.1 (dagExtends_trans hpp.2.1 hpm.2.1)).1
              have hpf := dagPush_props _ (.sMul _ _) hpm.1 ⟨hpm.2.2.2.1, hlt1_pm⟩
              refine ⟨hpf.1,
                      dagExtends_trans hext1 (dagExtends_trans hpc.2.1 (dagExtends_trans hpp.2.1 (dagExtends_trans hpm.2.1 hpf.2.1))),
                      hpf.2.2.2.1, fun env => ?_⟩
              rw [evalDag_push_sMul _ _ _ hpm.2.2.2.1 hlt1_pm,
                  evalDag_push_sMul _ _ _ hpc_lt hpp.2.2.2.1,
                  dagExtends_preserves_eval hpp.2.1 env _ hpc.2.2.2.1,
                  evalDag_push_sRat,
                  evalDag_push_sPow _ _ _ hu_pc,
                  dagExtends_preserves_eval (dagExtends_trans hext1 hpc.2.1) env u (Nat.lt_trans hu hid),
                  dagExtends_preserves_eval (dagExtends_trans hpc.2.1 (dagExtends_trans hpp.2.1 hpm.2.1)) env _ hlt1,
                  hev1 env, exactDiffDag.eq_def g env var id, hnode]
              simp [hu]

/-- Soundness invariant for the `SymAst` differentiation memo table:
    every cached `(k, dk)` points to valid nodes in `g` such that `evalDag g env dk = exactDiffDag g env var k`. -/
def MemoSound (g : SymDag) (var : String) (memo : List (Nat × Nat)) : Prop :=
  ∀ k dk, memoLookup memo k = some dk →
    k < g.nodes.length ∧
    dk < g.nodes.length ∧
    ∀ env, evalDag g env dk = exactDiffDag g env var k

theorem memoSound_empty (g : SymDag) (var : String) : MemoSound g var [] := by
  intro k dk h; cases h

theorem memoSound_extends {g1 g2 : SymDag} {var : String} {memo : List (Nat × Nat)}
    (hext : DagExtends g1 g2) (hm : MemoSound g1 var memo) :
    MemoSound g2 var memo := by
  intro k dk hlook
  rcases hm k dk hlook with ⟨hk, hdk, hev⟩
  refine ⟨Nat.lt_of_lt_of_le hk hext.1, Nat.lt_of_lt_of_le hdk hext.1, fun env => ?_⟩
  rw [dagExtends_preserves_eval hext env dk hdk,
      dagExtends_preserves_exactDiff hext env var k hk,
      hev env]

theorem memoSound_cons {g : SymDag} {var : String} {memo : List (Nat × Nat)} {id did : Nat}
    (hm : MemoSound g var memo)
    (hid : id < g.nodes.length) (hdid : did < g.nodes.length)
    (hev : ∀ env, evalDag g env did = exactDiffDag g env var id) :
    MemoSound g var ((id, did) :: memo) := by
  intro k dk hlook
  unfold memoLookup at hlook
  split at hlook
  · rename_i heq
    injection hlook with hdk
    subst heq; subst hdk
    exact ⟨hid, hdid, hev⟩
  · exact hm k dk hlook

/-- Theorem 27 (Memoized `SymAst` DAG Differentiation Soundness & Invariant Preservation):
    For every well-formed DAG `g`, sound memo table `memo`, and `id < g.nodes.length`,
    `diffDagMemo g memo id var` preserves `DagWf`, extends `g`, preserves `MemoSound`,
    and evaluates identically to `exactDiffDag g env var id`. -/
theorem diffDagMemo_sound (var : String) :
    ∀ id (g : SymDag) (memo : List (Nat × Nat)),
      DagWf g → MemoSound g var memo → id < g.nodes.length →
      let res := diffDagMemo g memo id var
      DagWf res.1 ∧
      DagExtends g res.1 ∧
      MemoSound res.1 var res.2.1 ∧
      res.2.2 < res.1.nodes.length ∧
      (∀ env, evalDag res.1 env res.2.2 = exactDiffDag g env var id) := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
      intro g memo hwf hm hid
      rw [diffDagMemo.eq_def]
      cases hlook : memoLookup memo id with
      | some cached =>
          rcases hm id cached hlook with ⟨_, hcLt, hcEv⟩
          exact ⟨hwf, dagExtends_refl g, hm, hcLt, hcEv⟩
      | none =>
          have hch : nodeChildrenLt (dagGet g id) id := hwf id hid
          dsimp only
          cases hnode : dagGet g id with
          | sRat q =>
              have hp := dagPush_props g (.sRat qZero) hwf trivial
              have hev : ∀ env, evalDag (dagPush g (.sRat qZero)).1 env (dagPush g (.sRat qZero)).2 =
                                exactDiffDag g env var id := fun env => by
                rw [evalDag_push_sRat, exactDiffDag.eq_def g env var id, hnode]
              have hm' := memoSound_cons (memoSound_extends hp.2.1 hm)
                (Nat.lt_of_lt_of_le hid hp.2.1.1) hp.2.2.2.1
                (fun env => by rw [dagExtends_preserves_exactDiff hp.2.1 env var id hid]; exact hev env)
              exact ⟨hp.1, hp.2.1, hm', hp.2.2.2.1, hev⟩
          | sVar v =>
              have hp := dagPush_props g (.sRat (if v = var then qOne else qZero)) hwf trivial
              have hev : ∀ env, evalDag (dagPush g (.sRat (if v = var then qOne else qZero))).1 env
                                  (dagPush g (.sRat (if v = var then qOne else qZero))).2 =
                                exactDiffDag g env var id := fun env => by
                rw [evalDag_push_sRat, exactDiffDag.eq_def g env var id, hnode]
              have hm' := memoSound_cons (memoSound_extends hp.2.1 hm)
                (Nat.lt_of_lt_of_le hid hp.2.1.1) hp.2.2.2.1
                (fun env => by rw [dagExtends_preserves_exactDiff hp.2.1 env var id hid]; exact hev env)
              exact ⟨hp.1, hp.2.1, hm', hp.2.2.2.1, hev⟩
          | sNeg u =>
              rw [hnode] at hch
              have hu : u < id := hch
              simp only [hu, ↓reduceDIte]
              have h1 := ih u hu g memo hwf hm (Nat.lt_trans hu hid)
              rcases h1 with ⟨hwf1, hext1, hm1, hlt1, hev1⟩
              have hp := dagPush_props (diffDagMemo g memo u var).1 (.sNeg (diffDagMemo g memo u var).2.2) hwf1 hlt1
              have hextAll := dagExtends_trans hext1 hp.2.1
              have hev : ∀ env, evalDag _ env _ = exactDiffDag g env var id := fun env => by
                rw [evalDag_push_sNeg _ _ hlt1, hev1 env, exactDiffDag.eq_def g env var id, hnode]; simp [hu]
              have hm' := memoSound_cons (memoSound_extends hp.2.1 hm1)
                (Nat.lt_of_lt_of_le hid hextAll.1) hp.2.2.2.1
                (fun env => by rw [dagExtends_preserves_exactDiff hextAll env var id hid]; exact hev env)
              exact ⟨hp.1, hextAll, hm', hp.2.2.2.1, hev⟩
          | sAdd u v =>
              rw [hnode] at hch
              have huv : u < id ∧ v < id := hch
              dsimp only; simp only [huv, and_self, ↓reduceDIte]
              have h1 := ih u huv.1 g memo hwf hm (Nat.lt_trans huv.1 hid)
              rcases h1 with ⟨hwf1, hext1, hm1, hlt1, hev1⟩
              have h2 := ih v huv.2 (diffDagMemo g memo u var).1 (diffDagMemo g memo u var).2.1 hwf1 hm1
                (Nat.lt_of_lt_of_le (Nat.lt_trans huv.2 hid) hext1.1)
              rcases h2 with ⟨hwf2, hext2, hm2, hlt2, hev2⟩
              have hlt1' : (diffDagMemo g memo u var).2.2 < _ := Nat.lt_of_lt_of_le hlt1 hext2.1
              have hp := dagPush_props _ (.sAdd (diffDagMemo g memo u var).2.2
                (diffDagMemo (diffDagMemo g memo u var).1 (diffDagMemo g memo u var).2.1 v var).2.2)
                hwf2 ⟨hlt1', hlt2⟩
              have hextAll := dagExtends_trans (dagExtends_trans hext1 hext2) hp.2.1
              have hev : ∀ env, evalDag _ env _ = exactDiffDag g env var id := fun env => by
                rw [evalDag_push_sAdd _ _ _ hlt1' hlt2,
                    dagExtends_preserves_eval hext2 env _ hlt1,
                    hev1 env, hev2 env,
                    dagExtends_preserves_exactDiff hext1 env var v (Nat.lt_trans huv.2 hid),
                    exactDiffDag.eq_def g env var id, hnode]
                simp [huv]
              have hm' := memoSound_cons (memoSound_extends hp.2.1 hm2)
                (Nat.lt_of_lt_of_le hid hextAll.1) hp.2.2.2.1
                (fun env => by rw [dagExtends_preserves_exactDiff hextAll env var id hid]; exact hev env)
              exact ⟨hp.1, hextAll, hm', hp.2.2.2.1, hev⟩
          | sSub u v =>
              rw [hnode] at hch
              have huv : u < id ∧ v < id := hch
              dsimp only; simp only [huv, and_self, ↓reduceDIte]
              have h1 := ih u huv.1 g memo hwf hm (Nat.lt_trans huv.1 hid)
              rcases h1 with ⟨hwf1, hext1, hm1, hlt1, hev1⟩
              have h2 := ih v huv.2 (diffDagMemo g memo u var).1 (diffDagMemo g memo u var).2.1 hwf1 hm1
                (Nat.lt_of_lt_of_le (Nat.lt_trans huv.2 hid) hext1.1)
              rcases h2 with ⟨hwf2, hext2, hm2, hlt2, hev2⟩
              have hlt1' : (diffDagMemo g memo u var).2.2 < _ := Nat.lt_of_lt_of_le hlt1 hext2.1
              have hp := dagPush_props _ (.sSub (diffDagMemo g memo u var).2.2
                (diffDagMemo (diffDagMemo g memo u var).1 (diffDagMemo g memo u var).2.1 v var).2.2)
                hwf2 ⟨hlt1', hlt2⟩
              have hextAll := dagExtends_trans (dagExtends_trans hext1 hext2) hp.2.1
              have hev : ∀ env, evalDag _ env _ = exactDiffDag g env var id := fun env => by
                rw [evalDag_push_sSub _ _ _ hlt1' hlt2,
                    dagExtends_preserves_eval hext2 env _ hlt1,
                    hev1 env, hev2 env,
                    dagExtends_preserves_exactDiff hext1 env var v (Nat.lt_trans huv.2 hid),
                    exactDiffDag.eq_def g env var id, hnode]
                simp [huv]
              have hm' := memoSound_cons (memoSound_extends hp.2.1 hm2)
                (Nat.lt_of_lt_of_le hid hextAll.1) hp.2.2.2.1
                (fun env => by rw [dagExtends_preserves_exactDiff hextAll env var id hid]; exact hev env)
              exact ⟨hp.1, hextAll, hm', hp.2.2.2.1, hev⟩
          | sMul u v =>
              rw [hnode] at hch
              have huv : u < id ∧ v < id := hch
              dsimp only; simp only [huv, and_self, ↓reduceDIte]
              have h1 := ih u huv.1 g memo hwf hm (Nat.lt_trans huv.1 hid)
              rcases h1 with ⟨hwf1, hext1, hm1, hlt1, hev1⟩
              have h2 := ih v huv.2 (diffDagMemo g memo u var).1 (diffDagMemo g memo u var).2.1 hwf1 hm1
                (Nat.lt_of_lt_of_le (Nat.lt_trans huv.2 hid) hext1.1)
              rcases h2 with ⟨hwf2, hext2, hm2, hlt2, hev2⟩
              have hext12 := dagExtends_trans hext1 hext2
              have hlt1' : (diffDagMemo g memo u var).2.2 < _ := Nat.lt_of_lt_of_le hlt1 hext2.1
              have hv2 : v < _ := Nat.lt_of_lt_of_le (Nat.lt_trans huv.2 hid) hext12.1
              have hp1 := dagPush_props _ (.sMul (diffDagMemo g memo u var).2.2 v) hwf2 ⟨hlt1', hv2⟩
              have hu3 : u < _ := Nat.lt_of_lt_of_le (Nat.lt_trans huv.1 hid) (dagExtends_trans hext12 hp1.2.1).1
              have hlt2' : _ < _ := Nat.lt_of_lt_of_le hlt2 hp1.2.1.1
              have hp2 := dagPush_props _ (.sMul u _) hp1.1 ⟨hu3, hlt2'⟩
              have hp1_lt : _ < _ := Nat.lt_of_lt_of_le hp1.2.2.2.1 hp2.2.1.1
              have hp3 := dagPush_props _ (.sAdd _ _) hp2.1 ⟨hp1_lt, hp2.2.2.2.1⟩
              have hextP := dagExtends_trans hp1.2.1 (dagExtends_trans hp2.2.1 hp3.2.1)
              have hextAll := dagExtends_trans hext12 hextP
              have hev : ∀ env, evalDag _ env _ = exactDiffDag g env var id := fun env => by
                rw [evalDag_push_sAdd _ _ _ hp1_lt hp2.2.2.2.1,
                    dagExtends_preserves_eval hp2.2.1 env _ hp1.2.2.2.1,
                    evalDag_push_sMul _ _ _ hlt1' hv2,
                    evalDag_push_sMul _ _ _ hu3 hlt2',
                    dagExtends_preserves_eval hext2 env _ hlt1,
                    dagExtends_preserves_eval hext12 env v (Nat.lt_trans huv.2 hid),
                    dagExtends_preserves_eval (dagExtends_trans hext12 hp1.2.1) env u (Nat.lt_trans huv.1 hid),
                    dagExtends_preserves_eval hp1.2.1 env _ hlt2,
                    hev1 env, hev2 env,
                    dagExtends_preserves_exactDiff hext1 env var v (Nat.lt_trans huv.2 hid),
                    exactDiffDag.eq_def g env var id, hnode]
                simp [huv]
              have hm' := memoSound_cons (memoSound_extends hextP hm2)
                (Nat.lt_of_lt_of_le hid hextAll.1) hp3.2.2.2.1
                (fun env => by rw [dagExtends_preserves_exactDiff hextAll env var id hid]; exact hev env)
              exact ⟨hp3.1, hextAll, hm', hp3.2.2.2.1, hev⟩
          | sPow u k =>
              rw [hnode] at hch
              have hu : u < id := hch
              simp only [hu, ↓reduceDIte]
              cases k with
              | zero =>
                  have hp := dagPush_props g (.sRat qZero) hwf trivial
                  have hev : ∀ env, evalDag (dagPush g (.sRat qZero)).1 env (dagPush g (.sRat qZero)).2 =
                                    exactDiffDag g env var id := fun env => by
                    rw [evalDag_push_sRat, exactDiffDag.eq_def g env var id, hnode]
                    simp [hu]
                  have hm' := memoSound_cons (memoSound_extends hp.2.1 hm)
                    (Nat.lt_of_lt_of_le hid hp.2.1.1) hp.2.2.2.1
                    (fun env => by rw [dagExtends_preserves_exactDiff hp.2.1 env var id hid]; exact hev env)
                  exact ⟨hp.1, hp.2.1, hm', hp.2.2.2.1, hev⟩
              | succ k' =>
                  have h1 := ih u hu g memo hwf hm (Nat.lt_trans hu hid)
                  rcases h1 with ⟨hwf1, hext1, hm1, hlt1, hev1⟩
                  have hpc := dagPush_props _ (.sRat (qOfNat (k' + 1))) hwf1 trivial
                  have hu_pc : u < _ := Nat.lt_of_lt_of_le (Nat.lt_trans hu hid) (dagExtends_trans hext1 hpc.2.1).1
                  have hpp := dagPush_props _ (.sPow u k') hpc.1 hu_pc
                  have hpc_lt : _ < _ := Nat.lt_of_lt_of_le hpc.2.2.2.1 hpp.2.1.1
                  have hpm := dagPush_props _ (.sMul _ _) hpp.1 ⟨hpc_lt, hpp.2.2.2.1⟩
                  have hlt1_pm : _ < _ :=
                    Nat.lt_of_lt_of_le hlt1 (dagExtends_trans hpc.2.1 (dagExtends_trans hpp.2.1 hpm.2.1)).1
                  have hpf := dagPush_props _ (.sMul _ _) hpm.1 ⟨hpm.2.2.2.1, hlt1_pm⟩
                  have hextP := dagExtends_trans hpc.2.1 (dagExtends_trans hpp.2.1 (dagExtends_trans hpm.2.1 hpf.2.1))
                  have hextAll := dagExtends_trans hext1 hextP
                  have hev : ∀ env, evalDag _ env _ = exactDiffDag g env var id := fun env => by
                    rw [evalDag_push_sMul _ _ _ hpm.2.2.2.1 hlt1_pm,
                        evalDag_push_sMul _ _ _ hpc_lt hpp.2.2.2.1,
                        dagExtends_preserves_eval hpp.2.1 env _ hpc.2.2.2.1,
                        evalDag_push_sRat,
                        evalDag_push_sPow _ _ _ hu_pc,
                        dagExtends_preserves_eval (dagExtends_trans hext1 hpc.2.1) env u (Nat.lt_trans hu hid),
                        dagExtends_preserves_eval (dagExtends_trans hpc.2.1 (dagExtends_trans hpp.2.1 hpm.2.1)) env _ hlt1,
                        hev1 env, exactDiffDag.eq_def g env var id, hnode]
                    simp [hu]
                  have hm' := memoSound_cons (memoSound_extends hextP hm1)
                    (Nat.lt_of_lt_of_le hid hextAll.1) hpf.2.2.2.1
                    (fun env => by rw [dagExtends_preserves_exactDiff hextAll env var id hid]; exact hev env)
                  exact ⟨hpf.1, hextAll, hm', hpf.2.2.2.1, hev⟩

/-- Theorem 28 (C26 DAG Memoization Semantic Equivalence):
    Starting from an empty memo table, memoized `diffDagMemo` and unmemoized `diffDagUnmemo`
    produce semantically IDENTICAL derivatives for every well-formed `SymAst` DAG, node ID,
    differentiation variable, and rational environment! -/
theorem diffDagMemo_equiv_unmemo (g : SymDag) (id : Nat) (var : String) (env : String → RatQ)
    (hwf : DagWf g) (hid : id < g.nodes.length) :
    let rm := diffDagMemo g [] id var
    let ru := diffDagUnmemo g id var
    evalDag rm.1 env rm.2.2 = evalDag ru.1 env ru.2 := by
  dsimp only
  have hm := (diffDagMemo_sound var id g [] hwf (memoSound_empty g var) hid).2.2.2.2 env
  have hu := (diffDagUnmemo_sound var id g hwf hid).2.2.2 env
  rw [hm, hu]

/-- Recursive visit counter for unmemoized `diffDagUnmemo`. -/
def unmemoVisits (g : SymDag) (id : Nat) : Nat :=
  match dagGet g id with
  | .sRat _ => 1
  | .sVar _ => 1
  | .sNeg u => if _ : u < id then 1 + unmemoVisits g u else 1
  | .sAdd u v => if _ : u < id ∧ v < id then 1 + unmemoVisits g u + unmemoVisits g v else 1
  | .sSub u v => if _ : u < id ∧ v < id then 1 + unmemoVisits g u + unmemoVisits g v else 1
  | .sMul u v => if _ : u < id ∧ v < id then 1 + unmemoVisits g u + unmemoVisits g v else 1
  | .sPow u k =>
      if _ : u < id then
        match k with
        | 0 => 1
        | _ + 1 => 1 + unmemoVisits g u
      else 1
termination_by id

/-- Construct a `k`-level shared diamond DAG (`k + 1` total nodes):
    node `0 = sVar "x"`, node `i + 1 = sAdd i i` (representing `2^k * x`). -/
def diamondDag : Nat → SymDag
  | 0 => ⟨[.sVar "x"]⟩
  | k + 1 => ⟨(diamondDag k).nodes ++ [.sAdd k k]⟩

theorem diamondDag_len (k : Nat) : (diamondDag k).nodes.length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [diamondDag, ih]

theorem diamondDag_extends (k : Nat) : DagExtends (diamondDag k) (diamondDag (k + 1)) := by
  refine ⟨by rw [diamondDag_len, diamondDag_len]; omega, fun i hi => ?_⟩
  change (⟨(diamondDag k).nodes ++ [.sAdd k k]⟩ : SymDag).nodes.getD i (.sRat qZero) =
         (diamondDag k).nodes.getD i (.sRat qZero)
  exact dagGet_append_left (diamondDag k).nodes [.sAdd k k] i hi

theorem diamondDag_wf (k : Nat) : DagWf (diamondDag k) := by
  induction k with
  | zero =>
      intro i hi
      simp only [diamondDag, List.length_singleton] at hi
      have h0 : i = 0 := by omega
      subst h0
      simp [diamondDag, dagGet, nodeChildrenLt]
  | succ k ih =>
      have hp := dagPush_props (diamondDag k) (.sAdd k k) ih
        (by rw [diamondDag_len]; exact ⟨by omega, by omega⟩)
      exact hp.1

theorem unmemoVisits_extends {g1 g2 : SymDag} (hext : DagExtends g1 g2) :
    ∀ id, id < g1.nodes.length → unmemoVisits g2 id = unmemoVisits g1 id := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
      intro hid
      rw [unmemoVisits.eq_def g2 id, unmemoVisits.eq_def g1 id, hext.2 id hid]
      cases dagGet g1 id with
      | sRat _ => rfl
      | sVar _ => rfl
      | sNeg u =>
          dsimp only; split
          · rename_i hu; rw [ih u hu (Nat.lt_trans hu hid)]
          · rfl
      | sAdd u v =>
          dsimp only; split
          · rename_i huv
            rw [ih u huv.1 (Nat.lt_trans huv.1 hid), ih v huv.2 (Nat.lt_trans huv.2 hid)]
          · rfl
      | sSub u v =>
          dsimp only; split
          · rename_i huv
            rw [ih u huv.1 (Nat.lt_trans huv.1 hid), ih v huv.2 (Nat.lt_trans huv.2 hid)]
          · rfl
      | sMul u v =>
          dsimp only; split
          · rename_i huv
            rw [ih u huv.1 (Nat.lt_trans huv.1 hid), ih v huv.2 (Nat.lt_trans huv.2 hid)]
          · rfl
      | sPow u k =>
          dsimp only; split
          · rename_i hu
            cases k with
            | zero => rfl
            | succ _ => rw [ih u hu (Nat.lt_trans hu hid)]
          · rfl

/-- Theorem 29 (Exponential Blowup of Unmemoized Differentiation on Diamond DAGs):
    On the `k`-level shared diamond DAG (`k + 1` nodes), unmemoized `diffDagUnmemo`
    performs exactly `2^(k + 1) - 1` recursive visits — exponential `Ω(2^k)`! -/
theorem diamondDag_unmemo_exponential (k : Nat) :
    unmemoVisits (diamondDag k) k = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero =>
      rw [unmemoVisits.eq_def]
      simp [diamondDag, dagGet]
  | succ k ih =>
      rw [unmemoVisits.eq_def]
      have hget : dagGet (diamondDag (k + 1)) (k + 1) = .sAdd k k := by
        unfold diamondDag dagGet
        have hlen := diamondDag_len k
        rw [← hlen]
        exact dagGet_append_self (diamondDag k).nodes (.sAdd k k)
      rw [hget]
      have hlt : k < k + 1 ∧ k < k + 1 := ⟨Nat.lt_succ_self k, Nat.lt_succ_self k⟩
      dsimp only; simp only [hlt, and_self, ↓reduceDIte]
      have hext := diamondDag_extends k
      have hklt : k < (diamondDag k).nodes.length := by rw [diamondDag_len]; omega
      rw [unmemoVisits_extends hext k hklt, ih]
      have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
      have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Helper: exact derivative of `diamondDag k` at root `k` w.r.t. `"x"` is `2^k`. -/
theorem diamondDag_exactDiff (k : Nat) (env : String → RatQ) :
    exactDiffDag (diamondDag k) env "x" k ≈q qOfInt ((2 ^ k : Nat) : Int) := by
  induction k with
  | zero =>
      rw [exactDiffDag.eq_def]
      simp [diamondDag, dagGet, qEq, qOne, qOfInt]
  | succ k ih =>
      rw [exactDiffDag.eq_def]
      have hget : dagGet (diamondDag (k + 1)) (k + 1) = .sAdd k k := by
        unfold diamondDag dagGet
        have hlen := diamondDag_len k
        rw [← hlen]
        exact dagGet_append_self (diamondDag k).nodes (.sAdd k k)
      rw [hget]
      have hlt : k < k + 1 ∧ k < k + 1 := ⟨Nat.lt_succ_self k, Nat.lt_succ_self k⟩
      dsimp only; simp only [hlt, and_self, ↓reduceDIte]
      have hext := diamondDag_extends k
      have hklt : k < (diamondDag k).nodes.length := by rw [diamondDag_len]; omega
      rw [dagExtends_preserves_exactDiff hext env "x" k hklt]
      have hsum := qAdd_congr ih ih
      refine qEq_trans hsum ?_
      have h2 : ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) := by
        have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
        omega
      rw [h2]
      exact qEq_symm (qOfInt_add _ _)

/-- Helper: memoized differentiation of `diamondDag k` hits cache on the second branch
    of every `.sAdd i i`, so its memo table grows by at most 1 entry per level (`≤ k + 1`). -/
theorem memoLookup_head (k v : Nat) (rest : List (Nat × Nat)) :
    memoLookup ((k, v) :: rest) k = some v := by
  simp [memoLookup]

theorem diffDagMemo_extends_lookup (var : String) :
    ∀ id (g : SymDag) (memo : List (Nat × Nat)),
      DagWf g → id < g.nodes.length →
      memoLookup (diffDagMemo g memo id var).2.1 id = some (diffDagMemo g memo id var).2.2 := by
  intro id g memo _ _
  rw [diffDagMemo.eq_def]
  cases hlook : memoLookup memo id with
  | some cached => exact hlook
  | none =>
      dsimp only
      exact memoLookup_head id _ _

theorem diamondDag_memo_len_eq (k : Nat) :
    ∀ (g : SymDag), DagWf g → DagExtends (diamondDag k) g →
      (diffDagMemo g [] k "x").2.1.length = k + 1 := by
  induction k with
  | zero =>
      intro g hwf hext
      rw [diffDagMemo.eq_def]
      have hget : dagGet g 0 = .sVar "x" := by
        rw [hext.2 0 (by rw [diamondDag_len]; omega)]
        simp [diamondDag, dagGet]
      simp [memoLookup, hget]
  | succ k ih =>
      intro g hwf hext
      rw [diffDagMemo.eq_def]
      have hget : dagGet g (k + 1) = .sAdd k k := by
        rw [hext.2 (k + 1) (by rw [diamondDag_len]; omega)]
        unfold diamondDag dagGet
        have hlen := diamondDag_len k
        rw [← hlen]
        exact dagGet_append_self (diamondDag k).nodes (.sAdd k k)
      simp only [memoLookup, hget]
      have hlt : k < k + 1 ∧ k < k + 1 := ⟨Nat.lt_succ_self k, Nat.lt_succ_self k⟩
      simp only [hlt, and_self, ↓reduceDIte]
      have hextK : DagExtends (diamondDag k) g := dagExtends_trans (diamondDag_extends k) hext
      have hkLt : k < g.nodes.length :=
        Nat.lt_of_lt_of_le (by rw [diamondDag_len]; omega) hextK.1
      have hhit : memoLookup (diffDagMemo g [] k "x").2.1 k =
                  some (diffDagMemo g [] k "x").2.2 :=
        diffDagMemo_extends_lookup "x" k g [] hwf hkLt
      have hsecond : diffDagMemo (diffDagMemo g [] k "x").1 (diffDagMemo g [] k "x").2.1 k "x" =
                     ((diffDagMemo g [] k "x").1, (diffDagMemo g [] k "x").2.1,
                      (diffDagMemo g [] k "x").2.2) := by
        rw [diffDagMemo.eq_def, hhit]
      rw [hsecond]
      dsimp only
      rw [List.length_cons, ih g hwf hextK]

/-- Theorem 30 (Linear Memoization Complexity on Diamond DAGs):
    For EVERY `k : Nat`, memoized `diffDagMemo` visits each of the `k + 1` nodes of
    `diamondDag k` EXACTLY ONCE (`memo.length = k + 1`), versus `2^(k + 1) - 1` visits
    for unmemoized `diffDagUnmemo`! -/
theorem diamondDag_memo_linear (k : Nat) :
    (diffDagMemo (diamondDag k) [] k "x").2.1.length = k + 1 :=
  diamondDag_memo_len_eq k (diamondDag k) (diamondDag_wf k) (dagExtends_refl _)

/-- Counterexample 7 (Exponential Diamond Blowup at `k = 20` vs. Linear Memoization):
    For `diamondDag 20` (only `21` nodes!):
    - Unmemoized `diffDagUnmemo` performs `2,097,151` recursive visits (`2^21 - 1`),
    - Memoized `diffDagMemo` finishes with a memo table of length `21` (1 visit per node),
      producing the exact derivative `2^20 = 1048576`! -/
theorem counterexample_diamond_dag_blowup_k20 :
    (diamondDag 20).nodes.length = 21 ∧
    unmemoVisits (diamondDag 20) 20 = 2097151 ∧
    (diffDagMemo (diamondDag 20) [] 20 "x").2.1.length = 21 ∧
    evalDag (diffDagMemo (diamondDag 20) [] 20 "x").1 (fun _ => qOne)
      (diffDagMemo (diamondDag 20) [] 20 "x").2.2 ≈q qOfInt 1048576 := by
  refine ⟨by rw [diamondDag_len],
          by rw [diamondDag_unmemo_exponential 20],
          by rw [diamondDag_memo_linear 20], ?_⟩
  have hm := (diffDagMemo_sound "x" 20 (diamondDag 20) [] (diamondDag_wf 20)
    (memoSound_empty _ _) (by rw [diamondDag_len]; omega)).2.2.2.2 (fun _ => qOne)
  rw [hm]
  exact diamondDag_exactDiff 20 (fun _ => qOne)

/-! ## 7. Master Combined Stage 1 C27 & C26 Soundness Theorem -/

/-- Theorem 30 (Master Stage 1 C27 & C26 Symbolic Integral, BigInt, `log(|x|)`, and DAG
    Memoization Soundness Theorem):
    Combines all five pillars in one machine-checked theorem:
    1. Indefinite antiderivative `integral(f)(x, c) = F(x) + c` satisfies FTC
       `d/dx (F(x) + c) = f(x)` and `c`-cancellation in definite integrals `F(b) - F(a)`.
    2. BigInt-safe scaled polynomial emission `emitBigIntDefIntegral` is exact
       with zero overflow for arbitrary-size inputs.
    3. Exact integer-carrier compilation `compileIntCarrierAntideriv` succeeds only
       when every normalized term has `(d + 1) ∣ c` and yields exact `Z[x]` antiderivatives.
    4. `log(|a*x + b|)` is domain-sound on both `a*x + b > 0` and `a*x + b < 0`,
       differentiates to `c / (a*x + b)`, and fails closed on pole-crossing intervals.
    5. Memoized `SymAst` DAG differentiation is semantically equivalent to unmemoized
       differentiation on every well-formed DAG while eliminating exponential diamond blowup. -/
theorem master_stage1_c27_c26_soundness
    (p : RatPoly) (x a b c : RatQ)
    (ip : IntPoly) (ia ib ires : Int) (hbi : emitBigIntDefIntegral ip ia ib = some ires)
    (g : SymDag) (id : Nat) (var : String) (env : String → RatQ)
    (hwf : DagWf g) (hid : id < g.nodes.length) :
    -- (1) Indefinite FTC and constant-of-integration cancellation
    (evalPoly (diffPoly (indefIntegralPoly p c)) x ≈q evalPoly p x ∧
     qSub (indefIntegral p b c) (indefIntegral p a c) ≈q defIntegral p a b) ∧
    -- (2) BigInt-safe definite integral exactness
    (qOfInt ires ≈q defIntegral (embedIntPoly ip) (qOfInt ia) (qOfInt ib)) ∧
    -- (3) Exact integer-carrier soundness
    (∀ F, compileIntCarrierAntideriv ip = .ok F →
      evalIntPoly F 0 = 0 ∧
      ∀ xi ci : Int,
        qOfInt (evalIntPoly F xi + ci) ≈q
          indefIntegral (embedIntPoly (normalizeIntPoly ip)) (qOfInt xi) (qOfInt ci)) ∧
    -- (4) `log(|a*x + b|)` domain & pole-rejection soundness
    (∀ lc la lb llo lhi,
      intervalCrossesPole la lb llo lhi = true →
      defIntegrateLinearRecip lc la lb llo lhi = .poleSingularity) ∧
    -- (5) `SymAst` DAG memoization semantic equivalence
    (evalDag (diffDagMemo g [] id var).1 env (diffDagMemo g [] id var).2.2 =
     evalDag (diffDagUnmemo g id var).1 env (diffDagUnmemo g id var).2) := by
  refine ⟨⟨ftc_indef_poly p x c, defIntegral_const_cancel p a b c⟩,
          emitBigIntDefIntegral_sound ip ia ib ires hbi,
          fun F hF => ⟨(compileIntCarrierAntideriv_sound ip F hF).1,
                       (compileIntCarrierAntideriv_sound ip F hF).2.1⟩,
          fun lc la lb llo lhi hp => defIntegrateLinearRecip_rejects_pole lc la lb llo lhi hp,
          diffDagMemo_equiv_unmemo g id var env hwf hid⟩

end ZedVerify.Stage1C27SymbolicIntegralBigIntSound
