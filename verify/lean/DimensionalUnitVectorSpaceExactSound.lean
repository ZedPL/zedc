/-!
# Physical Dimensional Units as a Rational Vector Space & Derivative Covariance Soundness

Formally proves in zero-trust pure Lean 4.36 (`Init` only, zero `sorry`/`axiom`/`native_decide`):
1. Exact rational field `Q` constructed as a quotient of `Int × Nat+` with decidable equality,
   field axioms, and injective ring embedding `Int ↪ Q`.
2. Integer dimensional exponent vectors `IntDimVec := BaseDim → Int` forming an Abelian group
   under multiplication/division (`mul`, `div`, `inv`, `one`) and a `ℤ`-module under `pow`.
3. Rational dimensional exponent vectors `RatDimVec := BaseDim → Q` forming an Abelian group
   under multiplication/division and a `ℚ`-vector space under rational exponentiation `pow`
   (including exact `sqrt` inverse laws), with injective homomorphism `IntDimVec ↪ RatDimVec`
   and linear independence of the 7 SI base dimensions.
4. Mismatched-addition impossibility: `dimMeter ≠ dimSecond`, dependent `Qty d` forbids adding
   mismatched dimensions, and the checked expression type-checker rejects `m + s` and every
   mismatched `add`/`sub` fail-closed (`none`).
5. Derivative covariance: `d(m)/d(s) = m * s⁻¹`, full structural soundness of symbolic
   differentiation (constants, variables, sums, differences, Product Rule, Quotient Rule,
   Rational Power Rule, nested derivatives), higher-order `n`-th derivative covariance,
   mixed-partial dimensional symmetry, Chain Rule covariance, Fundamental Theorem of Calculus
   integral-derivative dimensional duality, and covariant forward-mode dual numbers (`DimDual`).

Standalone zero-trust kernel proof; pure Lean 4 core + `Init` only.
-/

namespace ZedVerify.DimensionalUnitVectorSpaceExactSound

-- ============================================================================
-- Section 1: Exact Rational Field `Q` (Quotient of `Int × Nat+`)
-- ============================================================================

/-- Raw fraction representative `num / den` with strictly positive denominator. -/
structure RatRep where
  num : Int
  den : Nat
  denPos : 0 < den

/-- Cross-multiplication equivalence on fraction representatives. -/
def ratEquiv (a b : RatRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem ratEquiv_refl (a : RatRep) : ratEquiv a a := rfl

theorem ratEquiv_symm {a b : RatRep} (h : ratEquiv a b) : ratEquiv b a := h.symm

theorem int_natCast_ne_zero {n : Nat} (h : 0 < n) : (n : Int) ≠ 0 := by
  intro heq
  have hn : n = 0 := Int.ofNat.inj heq
  omega

theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp hsub with
  | inl hab => exact Int.sub_eq_zero.mp hab
  | inr hcz => exact absurd hcz hc

theorem ratEquiv_trans {a b c : RatRep} (hab : ratEquiv a b) (hbc : ratEquiv b c) :
    ratEquiv a c := by
  unfold ratEquiv at *
  have hb0 : (b.den : Int) ≠ 0 := int_natCast_ne_zero b.denPos
  apply int_mul_right_cancel hb0
  calc
    a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    _   = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
    _   = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    _   = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
    _   = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]

instance ratSetoid : Setoid RatRep where
  r := ratEquiv
  iseqv := ⟨ratEquiv_refl, ratEquiv_symm, ratEquiv_trans⟩

/-- Exact rational numbers as the quotient of `RatRep` by cross-multiplication equivalence. -/
def Q : Type := Quotient ratSetoid

namespace Q

/-- Construct a rational `n / d` for `0 < d`. -/
def mk (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  Quotient.mk ratSetoid ⟨n, d, hd⟩

/-- Embed an integer `z` into `Q` as `z / 1`. -/
def ofInt (z : Int) : Q := mk z 1 Nat.zero_lt_one

/-- Additive identity `0`. -/
def zero : Q := ofInt 0

/-- Multiplicative identity `1`. -/
def one : Q := ofInt 1

/-- Additive inverse `-1`. -/
def negOne : Q := ofInt (-1)

/-- Half `1 / 2`. -/
def half : Q := mk 1 2 (by decide)

theorem mk_eq {a b : RatRep} (h : ratEquiv a b) :
    Quotient.mk ratSetoid a = Quotient.mk ratSetoid b :=
  Quotient.sound h

theorem exact_equiv {a b : RatRep} (h : Quotient.mk ratSetoid a = Quotient.mk ratSetoid b) :
    ratEquiv a b :=
  Quotient.exact h

theorem eq_iff_equiv {a b : RatRep} :
    Quotient.mk ratSetoid a = Quotient.mk ratSetoid b ↔ ratEquiv a b :=
  ⟨exact_equiv, mk_eq⟩

private def addRep (a b : RatRep) : RatRep :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

private theorem addRep_resp {a1 a2 b1 b2 : RatRep}
    (ha : ratEquiv a1 a2) (hb : ratEquiv b1 b2) :
    ratEquiv (addRep a1 b1) (addRep a2 b2) := by
  unfold ratEquiv addRep at *
  have hcast1 : ((a1.den * b1.den : Nat) : Int) = (a1.den : Int) * (b1.den : Int) :=
    Int.natCast_mul a1.den b1.den
  have hcast2 : ((a2.den * b2.den : Nat) : Int) = (a2.den : Int) * (b2.den : Int) :=
    Int.natCast_mul a2.den b2.den
  rw [hcast1, hcast2]
  have t1 : (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
          = (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
    calc
      (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
      _   = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _   = (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have t2 : (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
          = (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
    calc
      (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
          = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _   = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _   = (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [Int.add_mul, Int.add_mul, t1, t2]

/-- Rational addition. -/
def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (addRep a b))
    (fun _ _ _ _ ha hb => mk_eq (addRep_resp ha hb))

private def negRep (a : RatRep) : RatRep :=
  ⟨-a.num, a.den, a.denPos⟩

private theorem negRep_resp {a b : RatRep} (h : ratEquiv a b) :
    ratEquiv (negRep a) (negRep b) := by
  unfold ratEquiv negRep at *
  rw [Int.neg_mul, Int.neg_mul, h]

/-- Rational negation. -/
def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (negRep a))
    (fun _ _ h => mk_eq (negRep_resp h))

/-- Rational subtraction `a - b = a + (-b)`. -/
def sub (a b : Q) : Q := add a (neg b)

private def mulRep (a b : RatRep) : RatRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

private theorem mulRep_resp {a1 a2 b1 b2 : RatRep}
    (ha : ratEquiv a1 a2) (hb : ratEquiv b1 b2) :
    ratEquiv (mulRep a1 b1) (mulRep a2 b2) := by
  unfold ratEquiv mulRep at *
  rw [Int.natCast_mul, Int.natCast_mul]
  calc
    a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
    _   = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _   = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]

/-- Rational multiplication. -/
def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (mulRep a b))
    (fun _ _ _ _ ha hb => mk_eq (mulRep_resp ha hb))

private def invRep (a : RatRep) : RatRep :=
  if h : a.num = 0 then
    ⟨0, 1, Nat.zero_lt_one⟩
  else if a.num < 0 then
    ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else
    ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

private theorem invRep_num_den_spec (a : RatRep) (h : a.num ≠ 0) :
    (invRep a).num * a.num = (a.den : Int) * ((invRep a).den : Int) := by
  unfold invRep
  simp only [h, ↓reduceDIte]
  by_cases hneg : a.num < 0
  · simp only [hneg, ↓reduceIte]
    have hnat : ((a.num.natAbs : Nat) : Int) = -a.num := by omega
    rw [hnat, Int.neg_mul, Int.mul_neg]
  · simp only [hneg, ↓reduceIte]
    have hnat : ((a.num.natAbs : Nat) : Int) = a.num := by omega
    rw [hnat]

private theorem invRep_resp {a b : RatRep} (hab : ratEquiv a b) :
    ratEquiv (invRep a) (invRep b) := by
  by_cases ha0 : a.num = 0
  · have hb0 : b.num = 0 := by
      unfold ratEquiv at hab
      rw [ha0, Int.zero_mul] at hab
      cases Int.mul_eq_zero.mp hab.symm with
      | inl h => exact h
      | inr h => exact absurd h (int_natCast_ne_zero a.denPos)
    unfold invRep
    simp only [ha0, hb0, ↓reduceDIte]
    exact ratEquiv_refl _
  · have hb0 : b.num ≠ 0 := by
      intro hbz
      unfold ratEquiv at hab
      rw [hbz, Int.zero_mul] at hab
      cases Int.mul_eq_zero.mp hab with
      | inl h => exact ha0 h
      | inr h => exact int_natCast_ne_zero b.denPos h
    have hsa := invRep_num_den_spec a ha0
    have hsb := invRep_num_den_spec b hb0
    unfold ratEquiv at *
    have hmul0 : a.num * b.num ≠ 0 := fun h => by
      cases Int.mul_eq_zero.mp h with
      | inl h1 => exact ha0 h1
      | inr h2 => exact hb0 h2
    apply int_mul_right_cancel hmul0
    calc
      (invRep a).num * ((invRep b).den : Int) * (a.num * b.num)
          = ((invRep a).num * a.num) * (((invRep b).den : Int) * b.num) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _   = ((a.den : Int) * ((invRep a).den : Int)) * (((invRep b).den : Int) * b.num) := by
            rw [hsa]
      _   = (b.num * (a.den : Int)) * (((invRep a).den : Int) * ((invRep b).den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _   = (a.num * (b.den : Int)) * (((invRep a).den : Int) * ((invRep b).den : Int)) := by
            rw [hab]
      _   = ((b.den : Int) * ((invRep b).den : Int)) * (((invRep a).den : Int) * a.num) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _   = ((invRep b).num * b.num) * (((invRep a).den : Int) * a.num) := by
            rw [← hsb]
      _   = (invRep b).num * ((invRep a).den : Int) * (a.num * b.num) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- Rational multiplicative inverse (totalized with `inv 0 = 0`). -/
def inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (invRep a))
    (fun _ _ h => mk_eq (invRep_resp h))

/-- Rational division `a / b = a * b⁻¹`. -/
def div (a b : Q) : Q := mul a (inv b)

/-- Boolean equality on `Q` via cross-multiplication. -/
def beq : Q → Q → Bool :=
  Quotient.lift₂ (fun a b => decide (a.num * (b.den : Int) = b.num * (a.den : Int)))
    (fun _ _ _ _ ha hb => by
      simp only [decide_eq_decide]
      exact ⟨fun h => ratEquiv_trans (ratEquiv_symm ha) (ratEquiv_trans h hb),
             fun h => ratEquiv_trans ha (ratEquiv_trans h (ratEquiv_symm hb))⟩)

theorem beq_eq_true_iff (a b : Q) : beq a b = true ↔ a = b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change decide (a.num * (b.den : Int) = b.num * (a.den : Int)) = true ↔ Quotient.mk ratSetoid a = Quotient.mk ratSetoid b
      rw [decide_eq_true_eq]
      exact eq_iff_equiv.symm

instance : DecidableEq Q := fun a b =>
  if h : beq a b = true then
    isTrue ((beq_eq_true_iff a b).mp h)
  else
    isFalse (fun heq => h ((beq_eq_true_iff a b).mpr heq))

-- Field axioms on `Q`

theorem add_comm (a b : Q) : add a b = add b a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      apply mk_eq
      unfold ratEquiv addRep
      rw [Int.natCast_mul, Int.natCast_mul, Int.add_comm (a.num * (b.den : Int))]
      simp only [Int.mul_comm]

theorem add_assoc (a b c : Q) : add (add a b) c = add a (add b c) := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      induction c using Quotient.ind with
      | _ c =>
        apply mk_eq
        unfold ratEquiv addRep
        simp only [Int.natCast_mul, Int.add_mul]
        have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))
                = a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
        have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))
                = b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
        have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))
                = c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
        rw [h1, h2, h3, Int.add_assoc]

theorem add_zero (a : Q) : add a zero = a := by
  induction a using Quotient.ind with
  | _ a =>
    apply mk_eq
    unfold ratEquiv addRep
    simp

theorem zero_add (a : Q) : add zero a = a := by
  rw [add_comm, add_zero]

theorem add_neg (a : Q) : add a (neg a) = zero := by
  induction a using Quotient.ind with
  | _ a =>
    apply mk_eq
    unfold ratEquiv addRep negRep
    simp only [Int.neg_mul, Int.add_right_neg, Int.zero_mul]

theorem neg_add (a : Q) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem sub_eq_add_neg (a b : Q) : sub a b = add a (neg b) := rfl

theorem sub_self (a : Q) : sub a a = zero := add_neg a

theorem neg_neg (a : Q) : neg (neg a) = a := by
  induction a using Quotient.ind with
  | _ a =>
    apply mk_eq
    unfold ratEquiv negRep
    rw [Int.neg_neg]

theorem neg_zero : neg zero = zero := by
  apply mk_eq
  unfold ratEquiv negRep
  decide

theorem mul_comm (a b : Q) : mul a b = mul b a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      apply mk_eq
      unfold ratEquiv mulRep
      simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm]

theorem mul_assoc (a b c : Q) : mul (mul a b) c = mul a (mul b c) := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      induction c using Quotient.ind with
      | _ c =>
        apply mk_eq
        unfold ratEquiv mulRep
        simp only [Int.natCast_mul, Int.mul_assoc]

theorem mul_one (a : Q) : mul a one = a := by
  induction a using Quotient.ind with
  | _ a =>
    apply mk_eq
    unfold ratEquiv mulRep
    simp

theorem one_mul (a : Q) : mul one a = a := by
  rw [mul_comm, mul_one]

theorem mul_zero (a : Q) : mul a zero = zero := by
  induction a using Quotient.ind with
  | _ a =>
    apply mk_eq
    unfold ratEquiv mulRep
    simp only [Int.mul_zero, Int.zero_mul]

theorem zero_mul (a : Q) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem left_distrib (a b c : Q) : mul a (add b c) = add (mul a b) (mul a c) := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      induction c using Quotient.ind with
      | _ c =>
        apply mk_eq
        unfold ratEquiv mulRep addRep
        simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
        have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
                = a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
        have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
                = a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
        rw [h1, h2]

theorem right_distrib (a b c : Q) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : Q) : mul (neg a) b = neg (mul a b) := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      apply mk_eq
      unfold ratEquiv mulRep negRep
      rw [Int.neg_mul]

theorem mul_neg (a b : Q) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_one_mul (a : Q) : mul negOne a = neg a := by
  induction a using Quotient.ind with
  | _ a =>
    apply mk_eq
    unfold ratEquiv mulRep negRep
    simp

theorem mul_inv_cancel {a : Q} (ha : a ≠ zero) : mul a (inv a) = one := by
  induction a using Quotient.ind with
  | _ a =>
    have hnum : a.num ≠ 0 := by
      intro h0
      apply ha
      apply mk_eq
      unfold ratEquiv
      simp only [h0, Int.zero_mul]
    apply mk_eq
    unfold ratEquiv mulRep
    have hspec := invRep_num_den_spec a hnum
    simp [Int.natCast_mul]
    rw [Int.mul_comm a.num (invRep a).num]
    exact hspec

theorem inv_mul_cancel {a : Q} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel ha]

theorem zero_ne_one : zero ≠ one := by
  intro h
  have heq := exact_equiv h
  unfold ratEquiv at heq
  simp at heq

theorem half_mul_two : mul half (ofInt 2) = one := by
  apply mk_eq
  unfold ratEquiv mulRep
  decide

theorem two_mul_half : mul (ofInt 2) half = one := by
  rw [mul_comm, half_mul_two]

-- Embedding homomorphism `Int ↪ Q`

theorem ofInt_injective {x y : Int} (h : ofInt x = ofInt y) : x = y := by
  have heq := exact_equiv h
  unfold ratEquiv at heq
  simpa using heq

theorem ofInt_add (x y : Int) : ofInt (x + y) = add (ofInt x) (ofInt y) := by
  apply mk_eq
  unfold ratEquiv addRep
  simp

theorem ofInt_neg (x : Int) : ofInt (-x) = neg (ofInt x) := by
  apply mk_eq
  unfold ratEquiv negRep
  simp

theorem ofInt_sub (x y : Int) : ofInt (x - y) = sub (ofInt x) (ofInt y) := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, sub_eq_add_neg]

theorem ofInt_mul (x y : Int) : ofInt (x * y) = mul (ofInt x) (ofInt y) := by
  apply mk_eq
  unfold ratEquiv mulRep
  simp

end Q

-- ============================================================================
-- Section 2: SI Base Dimensions, Integer Unit Group & Rational Vector Space
-- ============================================================================

/-- The 7 SI base physical dimensions. -/
inductive BaseDim where
  | length            -- meter (m)
  | time              -- second (s)
  | mass              -- kilogram (kg)
  | current           -- ampere (A)
  | temperature       -- kelvin (K)
  | amount            -- mole (mol)
  | luminousIntensity -- candela (cd)
  deriving Repr, DecidableEq

/-- Complete list of all 7 SI base dimensions. -/
def allBaseDims : List BaseDim :=
  [.length, .time, .mass, .current, .temperature, .amount, .luminousIntensity]

theorem mem_allBaseDims (b : BaseDim) : b ∈ allBaseDims := by
  cases b <;> simp [allBaseDims]

-- ----------------------------------------------------------------------------
-- Section 2A: Integer Dimensional Exponent Vectors (`IntDimVec := BaseDim → Int`)
-- ----------------------------------------------------------------------------

/-- Integer physical-unit exponent vector (free Abelian group on 7 SI generators). -/
abbrev IntDimVec := BaseDim → Int

namespace IntDimVec

/-- Dimensionless unit `1` (zero exponent vector). -/
def one : IntDimVec := fun _ => 0

/-- Basis unit vector `e_b` with exponent `1` at `b` and `0` elsewhere. -/
def base (b : BaseDim) : IntDimVec := fun x => if x = b then 1 else 0

/-- Product of units: exponents add pointwise. -/
def mul (u v : IntDimVec) : IntDimVec := fun b => u b + v b

/-- Reciprocal of a unit: exponents negate pointwise. -/
def inv (u : IntDimVec) : IntDimVec := fun b => -u b

/-- Quotient of units: exponents subtract pointwise. -/
def div (u v : IntDimVec) : IntDimVec := fun b => u b - v b

/-- Integer exponentiation `u^k`: exponents scale by `k`. -/
def pow (u : IntDimVec) (k : Int) : IntDimVec := fun b => k * u b

theorem mul_assoc (u v w : IntDimVec) : mul (mul u v) w = mul u (mul v w) := by
  funext b; exact Int.add_assoc (u b) (v b) (w b)

theorem mul_comm (u v : IntDimVec) : mul u v = mul v u := by
  funext b; exact Int.add_comm (u b) (v b)

theorem mul_one (u : IntDimVec) : mul u one = u := by
  funext b; exact Int.add_zero (u b)

theorem one_mul (u : IntDimVec) : mul one u = u := by
  funext b; exact Int.zero_add (u b)

theorem mul_inv (u : IntDimVec) : mul u (inv u) = one := by
  funext b; exact Int.add_right_neg (u b)

theorem inv_mul (u : IntDimVec) : mul (inv u) u = one := by
  funext b; exact Int.add_left_neg (u b)

theorem div_eq_mul_inv (u v : IntDimVec) : div u v = mul u (inv v) := by
  funext b; exact Int.sub_eq_add_neg

theorem div_self (u : IntDimVec) : div u u = one := by
  rw [div_eq_mul_inv, mul_inv]

theorem mul_div_cancel (u v : IntDimVec) : div (mul u v) v = u := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv, mul_one]

theorem div_mul_cancel (u v : IntDimVec) : mul (div u v) v = u := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul, mul_one]

theorem pow_one (u : IntDimVec) : pow u 1 = u := by
  funext b; exact Int.one_mul (u b)

theorem pow_zero (u : IntDimVec) : pow u 0 = one := by
  funext b; exact Int.zero_mul (u b)

theorem pow_add (u : IntDimVec) (j k : Int) : pow u (j + k) = mul (pow u j) (pow u k) := by
  funext b; exact Int.add_mul j k (u b)

theorem pow_mul (u : IntDimVec) (j k : Int) : pow (pow u k) j = pow u (j * k) := by
  funext b; exact (Int.mul_assoc j k (u b)).symm

theorem pow_mul_distrib (u v : IntDimVec) (k : Int) :
    pow (mul u v) k = mul (pow u k) (pow v k) := by
  funext b; exact Int.mul_add k (u b) (v b)

end IntDimVec

-- ----------------------------------------------------------------------------
-- Section 2B: Rational Dimensional Exponent Vectors (`RatDimVec := BaseDim → Q`)
-- ----------------------------------------------------------------------------

/-- Rational physical-unit exponent vector (`ℚ^7` vector space over SI base dimensions). -/
abbrev RatDimVec := BaseDim → Q

namespace RatDimVec

/-- Dimensionless unit `1` (zero vector in `ℚ^7`). -/
def one : RatDimVec := fun _ => Q.zero

/-- Basis unit vector `e_b` with exponent `1` at `b` and `0` elsewhere. -/
def base (b : BaseDim) : RatDimVec := fun x => if x = b then Q.one else Q.zero

/-- Product of units `u · v` (vector addition in `ℚ^7`). -/
def mul (u v : RatDimVec) : RatDimVec := fun b => Q.add (u b) (v b)

/-- Reciprocal of a unit `u⁻¹` (additive inverse in `ℚ^7`). -/
def inv (u : RatDimVec) : RatDimVec := fun b => Q.neg (u b)

/-- Quotient of units `u / v` (vector subtraction in `ℚ^7`). -/
def div (u v : RatDimVec) : RatDimVec := fun b => Q.sub (u b) (v b)

/-- Rational exponentiation `u^q` (scalar multiplication by `q ∈ ℚ` in `ℚ^7`). -/
def pow (u : RatDimVec) (q : Q) : RatDimVec := fun b => Q.mul q (u b)

/-- Exact square root of a dimensional unit `u^(1/2)`. -/
def sqrt (u : RatDimVec) : RatDimVec := pow u Q.half

/-- Decidable Boolean equality across all 7 SI base dimensions. -/
def beq (u v : RatDimVec) : Bool :=
  Q.beq (u .length) (v .length) &&
  Q.beq (u .time) (v .time) &&
  Q.beq (u .mass) (v .mass) &&
  Q.beq (u .current) (v .current) &&
  Q.beq (u .temperature) (v .temperature) &&
  Q.beq (u .amount) (v .amount) &&
  Q.beq (u .luminousIntensity) (v .luminousIntensity)

theorem beq_eq_true_iff (u v : RatDimVec) : beq u v = true ↔ u = v := by
  constructor
  · intro h
    unfold beq at h
    simp only [Bool.and_eq_true, Q.beq_eq_true_iff] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hl, ht⟩, hm⟩, hc⟩, hk⟩, ha⟩, hi⟩
    funext b
    cases b <;> assumption
  · intro h
    subst h
    simp [beq, Q.beq_eq_true_iff]

instance : DecidableEq RatDimVec := fun u v =>
  if h : beq u v = true then
    isTrue ((beq_eq_true_iff u v).mp h)
  else
    isFalse (fun heq => h ((beq_eq_true_iff u v).mpr heq))

-- Abelian group axioms on `RatDimVec` under `mul` / `div` / `inv` / `one`

theorem mul_assoc (u v w : RatDimVec) : mul (mul u v) w = mul u (mul v w) := by
  funext b; exact Q.add_assoc (u b) (v b) (w b)

theorem mul_comm (u v : RatDimVec) : mul u v = mul v u := by
  funext b; exact Q.add_comm (u b) (v b)

theorem mul_one (u : RatDimVec) : mul u one = u := by
  funext b; exact Q.add_zero (u b)

theorem one_mul (u : RatDimVec) : mul one u = u := by
  funext b; exact Q.zero_add (u b)

theorem mul_inv (u : RatDimVec) : mul u (inv u) = one := by
  funext b; exact Q.add_neg (u b)

theorem inv_mul (u : RatDimVec) : mul (inv u) u = one := by
  funext b; exact Q.neg_add (u b)

theorem inv_one : inv one = one := by
  funext _; exact Q.neg_zero

theorem div_eq_mul_inv (u v : RatDimVec) : div u v = mul u (inv v) := by
  funext b; rfl

theorem div_self (u : RatDimVec) : div u u = one := by
  rw [div_eq_mul_inv, mul_inv]

theorem mul_div_cancel (u v : RatDimVec) : div (mul u v) v = u := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv, mul_one]

theorem div_mul_cancel (u v : RatDimVec) : mul (div u v) v = u := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul, mul_one]

theorem inv_inv (u : RatDimVec) : inv (inv u) = u := by
  funext b; exact Q.neg_neg (u b)

theorem div_mul_eq_mul_div (u v w : RatDimVec) :
    mul (div u w) v = div (mul u v) w := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv w) v, ← mul_assoc]

theorem mul_div_eq_div_mul (u v w : RatDimVec) :
    mul u (div v w) = div (mul u v) w := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem div_div_eq_div_mul (u v w : RatDimVec) :
    div (div u v) w = div u (mul v w) := by
  funext b
  simp only [div, mul, Q.sub_eq_add_neg]
  have hneg : Q.neg (Q.add (v b) (w b)) = Q.add (Q.neg (v b)) (Q.neg (w b)) := by
    rw [← Q.neg_one_mul, Q.left_distrib, Q.neg_one_mul, Q.neg_one_mul]
  rw [hneg, Q.add_assoc]

theorem div_div_comm (u v w : RatDimVec) :
    div (div u v) w = div (div u w) v := by
  rw [div_div_eq_div_mul, mul_comm v w, ← div_div_eq_div_mul]

theorem quotient_rule_dim_identity (u v w : RatDimVec) :
    div (div (mul u v) w) (mul v v) = div (div u v) w := by
  rw [div_div_eq_div_mul, div_div_eq_div_mul]
  calc
    div (mul u v) (mul w (mul v v))
        = div (mul u v) (mul (mul w v) v) := by rw [mul_assoc]
    _   = div (div (mul u v) (mul w v)) v := (div_div_eq_div_mul _ _ _).symm
    _   = div (div (mul u v) v) (mul w v) := div_div_comm _ _ _
    _   = div u (mul w v) := by rw [mul_div_cancel]
    _   = div u (mul v w) := by rw [mul_comm w v]

-- Rational Vector Space (`ℚ`-module) scalar-action axioms on `RatDimVec`

theorem pow_one (u : RatDimVec) : pow u Q.one = u := by
  funext b; exact Q.one_mul (u b)

theorem pow_zero (u : RatDimVec) : pow u Q.zero = one := by
  funext b; exact Q.zero_mul (u b)

theorem pow_neg_one (u : RatDimVec) : pow u Q.negOne = inv u := by
  funext b; exact Q.neg_one_mul (u b)

theorem pow_mul_compat (u : RatDimVec) (p q : Q) :
    pow (pow u q) p = pow u (Q.mul p q) := by
  funext b; exact (Q.mul_assoc p q (u b)).symm

theorem pow_scalar_add (u : RatDimVec) (p q : Q) :
    pow u (Q.add p q) = mul (pow u p) (pow u q) := by
  funext b; exact Q.right_distrib p q (u b)

theorem pow_vec_mul (u v : RatDimVec) (q : Q) :
    pow (mul u v) q = mul (pow u q) (pow v q) := by
  funext b; exact Q.left_distrib q (u b) (v b)

theorem pow_one_vec (q : Q) : pow one q = one := by
  funext b; exact Q.mul_zero q

theorem pow_sub_one_mul (u : RatDimVec) (q : Q) :
    mul (pow u (Q.sub q Q.one)) u = pow u q := by
  calc
    mul (pow u (Q.sub q Q.one)) u
        = mul (pow u (Q.sub q Q.one)) (pow u Q.one) := by rw [pow_one]
    _   = pow u (Q.add (Q.sub q Q.one) Q.one) := (pow_scalar_add u _ _).symm
    _   = pow u q := by
          have hq : Q.add (Q.sub q Q.one) Q.one = q := by
            rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add, Q.add_zero]
          rw [hq]

theorem sqrt_sq (u : RatDimVec) : pow (sqrt u) (Q.ofInt 2) = u := by
  unfold sqrt
  rw [pow_mul_compat, Q.two_mul_half, pow_one]

theorem sq_sqrt (u : RatDimVec) : sqrt (pow u (Q.ofInt 2)) = u := by
  unfold sqrt
  rw [pow_mul_compat, Q.half_mul_two, pow_one]

-- Linear independence of the 7 SI base dimensions

/-- Linear combination `∏_b e_b^(c b)` in `RatDimVec`. -/
def linComb (c : BaseDim → Q) : RatDimVec :=
  mul (pow (base .length) (c .length))
    (mul (pow (base .time) (c .time))
      (mul (pow (base .mass) (c .mass))
        (mul (pow (base .current) (c .current))
          (mul (pow (base .temperature) (c .temperature))
            (mul (pow (base .amount) (c .amount))
              (pow (base .luminousIntensity) (c .luminousIntensity)))))))

theorem linComb_eq (c : BaseDim → Q) : linComb c = c := by
  funext b
  cases b <;>
    simp [linComb, mul, pow, base, Q.mul_one, Q.mul_zero, Q.add_zero, Q.zero_add]

/-- The 7 SI base dimensions are linearly independent over `ℚ`:
    if `∏_b e_b^(c b) = 1`, then `c b = 0` for every base dimension `b`. -/
theorem si_basis_linearly_independent (c : BaseDim → Q) (h : linComb c = one) :
    ∀ b : BaseDim, c b = Q.zero := by
  intro b
  have hc : c = one := by rw [← linComb_eq c]; exact h
  exact congrFun hc b

theorem base_injective {b1 b2 : BaseDim} (h : base b1 = base b2) : b1 = b2 := by
  have hb := congrFun h b1
  simp only [base, ↓reduceIte] at hb
  by_cases heq : b1 = b2
  · exact heq
  · simp only [heq, ↓reduceIte] at hb
    exact absurd hb.symm Q.zero_ne_one

theorem base_ne_of_ne {b1 b2 : BaseDim} (h : b1 ≠ b2) : base b1 ≠ base b2 :=
  fun heq => h (base_injective heq)

end RatDimVec

-- ----------------------------------------------------------------------------
-- Section 2C: Injective Homomorphism `IntDimVec ↪ RatDimVec`
-- ----------------------------------------------------------------------------

/-- Canonical embedding of integer unit exponent vectors into rational unit exponent vectors. -/
def embedIntDim (u : IntDimVec) : RatDimVec := fun b => Q.ofInt (u b)

theorem embedIntDim_injective {u v : IntDimVec} (h : embedIntDim u = embedIntDim v) : u = v := by
  funext b
  exact Q.ofInt_injective (congrFun h b)

theorem embedIntDim_one : embedIntDim IntDimVec.one = RatDimVec.one := by
  funext _; rfl

theorem embedIntDim_base (b : BaseDim) :
    embedIntDim (IntDimVec.base b) = RatDimVec.base b := by
  funext x
  by_cases hx : x = b <;> simp [embedIntDim, IntDimVec.base, RatDimVec.base, hx, Q.one, Q.zero]

theorem embedIntDim_mul (u v : IntDimVec) :
    embedIntDim (IntDimVec.mul u v) = RatDimVec.mul (embedIntDim u) (embedIntDim v) := by
  funext b; exact Q.ofInt_add (u b) (v b)

theorem embedIntDim_inv (u : IntDimVec) :
    embedIntDim (IntDimVec.inv u) = RatDimVec.inv (embedIntDim u) := by
  funext b; exact Q.ofInt_neg (u b)

theorem embedIntDim_div (u v : IntDimVec) :
    embedIntDim (IntDimVec.div u v) = RatDimVec.div (embedIntDim u) (embedIntDim v) := by
  funext b; exact Q.ofInt_sub (u b) (v b)

theorem embedIntDim_pow (u : IntDimVec) (k : Int) :
    embedIntDim (IntDimVec.pow u k) = RatDimVec.pow (embedIntDim u) (Q.ofInt k) := by
  funext b; exact Q.ofInt_mul k (u b)

-- ============================================================================
-- Section 3: Named SI Units, Dimension-Indexed Quantities & Mismatch Prevention
-- ============================================================================

/-- Dimensionless unit `1`. -/
def dimOne : RatDimVec := RatDimVec.one
/-- Meter (`m`). -/
def dimMeter : RatDimVec := RatDimVec.base .length
/-- Second (`s`). -/
def dimSecond : RatDimVec := RatDimVec.base .time
/-- Kilogram (`kg`). -/
def dimKilogram : RatDimVec := RatDimVec.base .mass
/-- Velocity (`m · s⁻¹`). -/
def dimVelocity : RatDimVec := RatDimVec.div dimMeter dimSecond
/-- Acceleration (`m · s⁻²`). -/
def dimAcceleration : RatDimVec := RatDimVec.div dimVelocity dimSecond
/-- Force (`kg · m · s⁻²`, Newton). -/
def dimForce : RatDimVec := RatDimVec.mul dimKilogram dimAcceleration
/-- Energy (`kg · m² · s⁻²`, Joule). -/
def dimEnergy : RatDimVec := RatDimVec.mul dimForce dimMeter
/-- Power (`kg · m² · s⁻³`, Watt). -/
def dimPower : RatDimVec := RatDimVec.div dimEnergy dimSecond

/-- `m ≠ s`: meter and second are distinct elements of `RatDimVec`. -/
theorem dimMeter_ne_dimSecond : dimMeter ≠ dimSecond :=
  RatDimVec.base_ne_of_ne (by decide)

/-- Dimension-indexed exact quantity `Qty d`: addition is only well-typed at identical `d`. -/
structure Qty (d : RatDimVec) where
  val : Q

namespace Qty

def add {d : RatDimVec} (x y : Qty d) : Qty d := ⟨Q.add x.val y.val⟩
def sub {d : RatDimVec} (x y : Qty d) : Qty d := ⟨Q.sub x.val y.val⟩
def mul {d1 d2 : RatDimVec} (x : Qty d1) (y : Qty d2) : Qty (RatDimVec.mul d1 d2) :=
  ⟨Q.mul x.val y.val⟩
def div {d1 d2 : RatDimVec} (x : Qty d1) (y : Qty d2) : Qty (RatDimVec.div d1 d2) :=
  ⟨Q.div x.val y.val⟩

/-- Static type-level impossibility: no equality witness can unify `Qty dimMeter` and `Qty dimSecond`. -/
theorem meter_second_unification_impossible : ¬ (dimMeter = dimSecond) :=
  dimMeter_ne_dimSecond

end Qty

-- ----------------------------------------------------------------------------
-- Section 3B: Dimensional Expression Language & Fail-Closed Type-Checker
-- ----------------------------------------------------------------------------

/-- Expression AST with physical-unit literals, variables, algebra, rational powers, and derivatives. -/
inductive DimExpr where
  | lit (v : Q) (d : RatDimVec)
  | var (name : String)
  | add (e1 e2 : DimExpr)
  | sub (e1 e2 : DimExpr)
  | mul (e1 e2 : DimExpr)
  | div (e1 e2 : DimExpr)
  | pow (e : DimExpr) (q : Q)
  | deriv (e : DimExpr) (x : String)

/-- Dimensional variable environment mapping variable names to rational unit vectors. -/
abbrev DimEnv := String → Option RatDimVec

/-- Total, fail-closed dimensional type-checker. -/
def typecheck (env : DimEnv) : DimExpr → Option RatDimVec
  | .lit _ d => some d
  | .var name => env name
  | .add e1 e2 =>
    match typecheck env e1, typecheck env e2 with
    | some d1, some d2 => if RatDimVec.beq d1 d2 then some d1 else none
    | _, _ => none
  | .sub e1 e2 =>
    match typecheck env e1, typecheck env e2 with
    | some d1, some d2 => if RatDimVec.beq d1 d2 then some d1 else none
    | _, _ => none
  | .mul e1 e2 =>
    match typecheck env e1, typecheck env e2 with
    | some d1, some d2 => some (RatDimVec.mul d1 d2)
    | _, _ => none
  | .div e1 e2 =>
    match typecheck env e1, typecheck env e2 with
    | some d1, some d2 => some (RatDimVec.div d1 d2)
    | _, _ => none
  | .pow e q =>
    match typecheck env e with
    | some d => some (RatDimVec.pow d q)
    | none => none
  | .deriv e x =>
    match typecheck env e, env x with
    | some de, some dx => some (RatDimVec.div de dx)
    | _, _ => none

theorem typecheck_add_iff (env : DimEnv) (e1 e2 : DimExpr) (d : RatDimVec) :
    typecheck env (.add e1 e2) = some d ↔
      typecheck env e1 = some d ∧ typecheck env e2 = some d := by
  constructor
  · intro h
    simp only [typecheck] at h
    cases h1 : typecheck env e1 with
    | none => rw [h1] at h; cases h
    | some d1 =>
      cases h2 : typecheck env e2 with
      | none => rw [h1, h2] at h; cases h
      | some d2 =>
        rw [h1, h2] at h
        dsimp only at h
        by_cases heq : RatDimVec.beq d1 d2 = true
        · simp only [heq, ↓reduceIte] at h
          have hd12 : d1 = d2 := (RatDimVec.beq_eq_true_iff d1 d2).mp heq
          have hd : d1 = d := Option.some.inj h
          subst hd; subst hd12
          exact ⟨rfl, rfl⟩
        · simp [heq] at h
  · rintro ⟨h1, h2⟩
    simp only [typecheck, h1, h2]
    have hbeq : RatDimVec.beq d d = true := (RatDimVec.beq_eq_true_iff d d).mpr rfl
    simp only [hbeq, ↓reduceIte]

theorem typecheck_sub_iff (env : DimEnv) (e1 e2 : DimExpr) (d : RatDimVec) :
    typecheck env (.sub e1 e2) = some d ↔
      typecheck env e1 = some d ∧ typecheck env e2 = some d := by
  constructor
  · intro h
    simp only [typecheck] at h
    cases h1 : typecheck env e1 with
    | none => rw [h1] at h; cases h
    | some d1 =>
      cases h2 : typecheck env e2 with
      | none => rw [h1, h2] at h; cases h
      | some d2 =>
        rw [h1, h2] at h
        dsimp only at h
        by_cases heq : RatDimVec.beq d1 d2 = true
        · simp only [heq, ↓reduceIte] at h
          have hd12 : d1 = d2 := (RatDimVec.beq_eq_true_iff d1 d2).mp heq
          have hd : d1 = d := Option.some.inj h
          subst hd; subst hd12
          exact ⟨rfl, rfl⟩
        · simp [heq] at h
  · rintro ⟨h1, h2⟩
    simp only [typecheck, h1, h2]
    have hbeq : RatDimVec.beq d d = true := (RatDimVec.beq_eq_true_iff d d).mpr rfl
    simp only [hbeq, ↓reduceIte]

/-- Any mismatched addition `e1 + e2` with `d1 ≠ d2` is rejected fail-closed (`none`). -/
theorem typecheck_add_mismatch_none (env : DimEnv) (e1 e2 : DimExpr) (d1 d2 : RatDimVec)
    (h1 : typecheck env e1 = some d1) (h2 : typecheck env e2 = some d2) (hne : d1 ≠ d2) :
    typecheck env (.add e1 e2) = none := by
  simp only [typecheck, h1, h2]
  have hbeq : RatDimVec.beq d1 d2 = false := Bool.eq_false_iff.mpr (fun ht => hne ((RatDimVec.beq_eq_true_iff d1 d2).mp ht))
  simp [hbeq]

/-- Any mismatched subtraction `e1 - e2` with `d1 ≠ d2` is rejected fail-closed (`none`). -/
theorem typecheck_sub_mismatch_none (env : DimEnv) (e1 e2 : DimExpr) (d1 d2 : RatDimVec)
    (h1 : typecheck env e1 = some d1) (h2 : typecheck env e2 = some d2) (hne : d1 ≠ d2) :
    typecheck env (.sub e1 e2) = none := by
  simp only [typecheck, h1, h2]
  have hbeq : RatDimVec.beq d1 d2 = false := Bool.eq_false_iff.mpr (fun ht => hne ((RatDimVec.beq_eq_true_iff d1 d2).mp ht))
  simp [hbeq]

/-- Concrete impossibility: `m + s` is ALWAYS rejected by `typecheck` for all values and environments. -/
theorem meter_add_second_rejected (env : DimEnv) (v1 v2 : Q) :
    typecheck env (.add (.lit v1 dimMeter) (.lit v2 dimSecond)) = none :=
  typecheck_add_mismatch_none env _ _ dimMeter dimSecond rfl rfl dimMeter_ne_dimSecond

/-- Concrete impossibility: `m - s` is ALWAYS rejected by `typecheck`. -/
theorem meter_sub_second_rejected (env : DimEnv) (v1 v2 : Q) :
    typecheck env (.sub (.lit v1 dimMeter) (.lit v2 dimSecond)) = none :=
  typecheck_sub_mismatch_none env _ _ dimMeter dimSecond rfl rfl dimMeter_ne_dimSecond

/-- General impossibility: adding any two distinct SI base dimensions is rejected. -/
theorem distinct_base_add_rejected (env : DimEnv) (v1 v2 : Q) (b1 b2 : BaseDim) (hne : b1 ≠ b2) :
    typecheck env (.add (.lit v1 (RatDimVec.base b1)) (.lit v2 (RatDimVec.base b2))) = none :=
  typecheck_add_mismatch_none env _ _ (RatDimVec.base b1) (RatDimVec.base b2) rfl rfl
    (RatDimVec.base_ne_of_ne hne)

-- ============================================================================
-- Section 4: Derivative Covariance, Symbolic Differentiation & Dual Numbers
-- ============================================================================

/-- Fundamental derivative covariance identity for meter w.r.t. second:
    `d(m)/d(s) = m · s⁻¹ = dimVelocity`. -/
theorem deriv_meter_wrt_second :
    RatDimVec.div dimMeter dimSecond = RatDimVec.mul dimMeter (RatDimVec.inv dimSecond) :=
  RatDimVec.div_eq_mul_inv dimMeter dimSecond

/-- Typechecker covariance for `d(m)/d(s)`:
    if `t : s` and `x : m`, then `d(x)/d(t) : m · s⁻¹`. -/
theorem typecheck_deriv_meter_wrt_second (env : DimEnv) (x t : String)
    (hx : env x = some dimMeter) (ht : env t = some dimSecond) :
    typecheck env (.deriv (.var x) t) = some (RatDimVec.mul dimMeter (RatDimVec.inv dimSecond)) := by
  simp only [typecheck, hx, ht, RatDimVec.div_eq_mul_inv]

/-- Symbolic differentiation `diffExpr env x e` applying exact calculus rules:
    - Constant rule: `d(c : d)/dx = 0 : (d / dx)`
    - Variable rule: `dx/dx = 1 : dimOne`, `dy/dx = 0 : (dy / dx)` for `y ≠ x`
    - Sum / Difference rules: `d(e1 ± e2)/dx = de1 ± de2`
    - Product (Leibniz) rule: `d(e1 · e2)/dx = de1 · e2 + e1 · de2`
    - Quotient rule: `d(e1 / e2)/dx = (de1 · e2 - e1 · de2) / (e2 · e2)`
    - Rational Power rule: `d(e^q)/dx = q · e^(q - 1) · de`
    - Nested derivative: `d(deriv e y)/dx = deriv (deriv e y) x` -/
def diffExpr (env : DimEnv) (x : String) : DimExpr → Option DimExpr
  | .lit _ d =>
    match env x with
    | some dx => some (.lit Q.zero (RatDimVec.div d dx))
    | none => none
  | .var y =>
    match env y, env x with
    | some dy, some dx =>
      if y = x then
        some (.lit Q.one dimOne)
      else
        some (.lit Q.zero (RatDimVec.div dy dx))
    | _, _ => none
  | .add e1 e2 =>
    match diffExpr env x e1, diffExpr env x e2 with
    | some de1, some de2 => some (.add de1 de2)
    | _, _ => none
  | .sub e1 e2 =>
    match diffExpr env x e1, diffExpr env x e2 with
    | some de1, some de2 => some (.sub de1 de2)
    | _, _ => none
  | .mul e1 e2 =>
    match diffExpr env x e1, diffExpr env x e2 with
    | some de1, some de2 => some (.add (.mul de1 e2) (.mul e1 de2))
    | _, _ => none
  | .div e1 e2 =>
    match diffExpr env x e1, diffExpr env x e2 with
    | some de1, some de2 =>
      some (.div (.sub (.mul de1 e2) (.mul e1 de2)) (.mul e2 e2))
    | _, _ => none
  | .pow e q =>
    match diffExpr env x e with
    | some de => some (.mul (.lit q dimOne) (.mul (.pow e (Q.sub q Q.one)) de))
    | none => none
  | .deriv e y =>
    match typecheck env e, env y, env x with
    | some _, some _, some _ => some (.deriv (.deriv e y) x)
    | _, _, _ => none

/-- **Main Symbolic Differentiation Covariance Theorem**:
    For every well-typed dimensional expression `e : de` and variable `x : dx`,
    symbolic differentiation `diffExpr env x e` succeeds with a well-typed expression `de_expr`
    whose dimension is identically `de / dx = de · dx⁻¹`. -/
theorem diffExpr_covariant_sound (env : DimEnv) (x : String) (dx : RatDimVec)
    (hx : env x = some dx) :
    ∀ (e : DimExpr) (de : RatDimVec),
      typecheck env e = some de →
      ∃ de_expr : DimExpr,
        diffExpr env x e = some de_expr ∧
        typecheck env de_expr = some (RatDimVec.div de dx) := by
  intro e
  induction e with
  | lit v d =>
    intro de htc
    simp only [typecheck, Option.some.injEq] at htc
    subst htc
    refine ⟨.lit Q.zero (RatDimVec.div d dx), ?_, ?_⟩
    · simp [diffExpr, hx]
    · simp [typecheck]
  | var y =>
    intro de htc
    simp only [typecheck] at htc
    by_cases hyx : y = x
    · subst hyx
      have hde : de = dx := Option.some.inj (htc.symm.trans hx)
      subst hde
      refine ⟨.lit Q.one dimOne, ?_, ?_⟩
      · simp [diffExpr, hx]
      · simp [typecheck, dimOne, RatDimVec.div_self]
    · refine ⟨.lit Q.zero (RatDimVec.div de dx), ?_, ?_⟩
      · simp [diffExpr, htc, hx, hyx]
      · simp [typecheck]
  | add e1 e2 ih1 ih2 =>
    intro de htc
    rcases (typecheck_add_iff env e1 e2 de).mp htc with ⟨htc1, htc2⟩
    rcases ih1 de htc1 with ⟨de1, hdiff1, htc_de1⟩
    rcases ih2 de htc2 with ⟨de2, hdiff2, htc_de2⟩
    refine ⟨.add de1 de2, ?_, ?_⟩
    · simp [diffExpr, hdiff1, hdiff2]
    · exact (typecheck_add_iff env de1 de2 (RatDimVec.div de dx)).mpr ⟨htc_de1, htc_de2⟩
  | sub e1 e2 ih1 ih2 =>
    intro de htc
    rcases (typecheck_sub_iff env e1 e2 de).mp htc with ⟨htc1, htc2⟩
    rcases ih1 de htc1 with ⟨de1, hdiff1, htc_de1⟩
    rcases ih2 de htc2 with ⟨de2, hdiff2, htc_de2⟩
    refine ⟨.sub de1 de2, ?_, ?_⟩
    · simp [diffExpr, hdiff1, hdiff2]
    · exact (typecheck_sub_iff env de1 de2 (RatDimVec.div de dx)).mpr ⟨htc_de1, htc_de2⟩
  | mul e1 e2 ih1 ih2 =>
    intro de htc
    simp only [typecheck] at htc
    cases h1 : typecheck env e1 with
    | none => rw [h1] at htc; cases htc
    | some d1 =>
      cases h2 : typecheck env e2 with
      | none => rw [h1, h2] at htc; cases htc
      | some d2 =>
        rw [h1, h2] at htc
        have hde : RatDimVec.mul d1 d2 = de := Option.some.inj htc
        subst hde
        rcases ih1 d1 h1 with ⟨de1, hdiff1, htc_de1⟩
        rcases ih2 d2 h2 with ⟨de2, hdiff2, htc_de2⟩
        refine ⟨.add (.mul de1 e2) (.mul e1 de2), ?_, ?_⟩
        · simp [diffExpr, hdiff1, hdiff2]
        · apply (typecheck_add_iff env _ _ _).mpr
          constructor
          · simp only [typecheck, htc_de1, h2]
            exact congrArg some (RatDimVec.div_mul_eq_mul_div d1 d2 dx)
          · simp only [typecheck, h1, htc_de2]
            exact congrArg some (RatDimVec.mul_div_eq_div_mul d1 d2 dx)
  | div e1 e2 ih1 ih2 =>
    intro de htc
    simp only [typecheck] at htc
    cases h1 : typecheck env e1 with
    | none => rw [h1] at htc; cases htc
    | some d1 =>
      cases h2 : typecheck env e2 with
      | none => rw [h1, h2] at htc; cases htc
      | some d2 =>
        rw [h1, h2] at htc
        have hde : RatDimVec.div d1 d2 = de := Option.some.inj htc
        subst hde
        rcases ih1 d1 h1 with ⟨de1, hdiff1, htc_de1⟩
        rcases ih2 d2 h2 with ⟨de2, hdiff2, htc_de2⟩
        refine ⟨.div (.sub (.mul de1 e2) (.mul e1 de2)) (.mul e2 e2), ?_, ?_⟩
        · simp [diffExpr, hdiff1, hdiff2]
        · have hnum : typecheck env (.sub (.mul de1 e2) (.mul e1 de2)) =
              some (RatDimVec.div (RatDimVec.mul d1 d2) dx) := by
            apply (typecheck_sub_iff env _ _ _).mpr
            constructor
            · simp only [typecheck, htc_de1, h2]
              exact congrArg some (RatDimVec.div_mul_eq_mul_div d1 d2 dx)
            · simp only [typecheck, h1, htc_de2]
              exact congrArg some (RatDimVec.mul_div_eq_div_mul d1 d2 dx)
          have hden : typecheck env (.mul e2 e2) = some (RatDimVec.mul d2 d2) := by
            simp only [typecheck, h2]
          unfold typecheck
          rw [hnum, hden]
          exact congrArg some (RatDimVec.quotient_rule_dim_identity d1 d2 dx)
  | pow e q ih =>
    intro de htc
    simp only [typecheck] at htc
    cases h1 : typecheck env e with
    | none => rw [h1] at htc; cases htc
    | some d =>
      rw [h1] at htc
      have hde : RatDimVec.pow d q = de := Option.some.inj htc
      subst hde
      rcases ih d h1 with ⟨de_e, hdiff, htc_de⟩
      refine ⟨.mul (.lit q dimOne) (.mul (.pow e (Q.sub q Q.one)) de_e), ?_, ?_⟩
      · simp [diffExpr, hdiff]
      · simp only [typecheck, h1, htc_de]
        apply congrArg some
        calc
          RatDimVec.mul dimOne (RatDimVec.mul (RatDimVec.pow d (Q.sub q Q.one)) (RatDimVec.div d dx))
              = RatDimVec.mul (RatDimVec.pow d (Q.sub q Q.one)) (RatDimVec.div d dx) :=
                RatDimVec.one_mul _
          _   = RatDimVec.div (RatDimVec.mul (RatDimVec.pow d (Q.sub q Q.one)) d) dx :=
                RatDimVec.mul_div_eq_div_mul _ _ _
          _   = RatDimVec.div (RatDimVec.pow d q) dx := by
                rw [RatDimVec.pow_sub_one_mul]
  | deriv e y _ =>
    intro de htc
    simp only [typecheck] at htc
    cases h1 : typecheck env e with
    | none => rw [h1] at htc; cases htc
    | some d =>
      cases hy : env y with
      | none => rw [h1, hy] at htc; cases htc
      | some dy =>
        rw [h1, hy] at htc
        have hde : RatDimVec.div d dy = de := Option.some.inj htc
        subst hde
        refine ⟨.deriv (.deriv e y) x, ?_, ?_⟩
        · simp [diffExpr, h1, hy, hx]
        · simp [typecheck, h1, hy, hx]

-- ----------------------------------------------------------------------------
-- Section 4B: Higher-Order Derivatives, Mixed Partials, Chain Rule & Integrals
-- ----------------------------------------------------------------------------

/-- Iterated `n`-th derivative dimension transformation `d ↦ d / dx` applied `n` times. -/
def iterDerivDim (de dx : RatDimVec) : Nat → RatDimVec
  | 0 => de
  | n + 1 => RatDimVec.div (iterDerivDim de dx n) dx

/-- Closed-form `n`-th derivative dimension `de / dx^n`. -/
def nthDerivDim (de dx : RatDimVec) (n : Nat) : RatDimVec :=
  RatDimVec.div de (RatDimVec.pow dx (Q.ofInt (Int.ofNat n)))

/-- Higher-order derivative covariance: `n`-fold differentiation multiplies by `dx^(-n)`. -/
theorem iterDerivDim_eq_nthDerivDim (de dx : RatDimVec) (n : Nat) :
    iterDerivDim de dx n = nthDerivDim de dx n := by
  induction n with
  | zero =>
    unfold iterDerivDim nthDerivDim
    have h0 : Q.ofInt (Int.ofNat 0) = Q.zero := rfl
    rw [h0, RatDimVec.pow_zero, RatDimVec.div_eq_mul_inv, RatDimVec.inv_one, RatDimVec.mul_one]
  | succ n ih =>
    change RatDimVec.div (iterDerivDim de dx n) dx = nthDerivDim de dx (n + 1)
    rw [ih]
    unfold nthDerivDim
    rw [RatDimVec.div_div_eq_div_mul]
    have hpow : RatDimVec.mul (RatDimVec.pow dx (Q.ofInt (Int.ofNat n))) dx
              = RatDimVec.pow dx (Q.ofInt (Int.ofNat (n + 1))) := by
      calc
        RatDimVec.mul (RatDimVec.pow dx (Q.ofInt (Int.ofNat n))) dx
            = RatDimVec.mul (RatDimVec.pow dx (Q.ofInt (Int.ofNat n))) (RatDimVec.pow dx Q.one) := by
              rw [RatDimVec.pow_one]
        _   = RatDimVec.pow dx (Q.add (Q.ofInt (Int.ofNat n)) Q.one) :=
              (RatDimVec.pow_scalar_add dx _ _).symm
        _   = RatDimVec.pow dx (Q.ofInt (Int.ofNat n + 1)) := by
              change RatDimVec.pow dx (Q.add (Q.ofInt (Int.ofNat n)) (Q.ofInt 1)) = _
              rw [← Q.ofInt_add]
        _   = RatDimVec.pow dx (Q.ofInt (Int.ofNat (n + 1))) := rfl
    rw [hpow]

/-- Mixed-partial dimensional symmetry (Schwarz): `∂²f/(∂x ∂y)` and `∂²f/(∂y ∂x)`
    have identical physical dimensions. -/
theorem mixed_partial_dim_comm (df dx dy : RatDimVec) :
    RatDimVec.div (RatDimVec.div df dy) dx = RatDimVec.div (RatDimVec.div df dx) dy :=
  RatDimVec.div_div_comm df dy dx

/-- Chain Rule dimensional covariance: `(df / du) · (du / dx) = df / dx`. -/
theorem chain_rule_dim_covariant (df du dx : RatDimVec) :
    RatDimVec.mul (RatDimVec.div df du) (RatDimVec.div du dx) = RatDimVec.div df dx := by
  calc
    RatDimVec.mul (RatDimVec.div df du) (RatDimVec.div du dx)
        = RatDimVec.div (RatDimVec.mul (RatDimVec.div df du) du) dx :=
          RatDimVec.mul_div_eq_div_mul _ _ _
    _   = RatDimVec.div df dx := by
          rw [RatDimVec.div_mul_cancel]

/-- Integral / antiderivative dimension transformation `∫ f dx` has dimension `df · dx`. -/
def integDim (df dx : RatDimVec) : RatDimVec := RatDimVec.mul df dx

/-- Fundamental Theorem of Calculus dimensional duality (part 1): `d(∫ f dx)/dx` has dim `df`. -/
theorem deriv_integ_dim_cancel (df dx : RatDimVec) :
    RatDimVec.div (integDim df dx) dx = df :=
  RatDimVec.mul_div_cancel df dx

/-- Fundamental Theorem of Calculus dimensional duality (part 2): `∫ (df/dx) dx` has dim `df`. -/
theorem integ_deriv_dim_cancel (df dx : RatDimVec) :
    integDim (RatDimVec.div df dx) dx = df :=
  RatDimVec.div_mul_cancel df dx

-- Concrete physics corollaries

theorem second_deriv_meter_is_acceleration :
    iterDerivDim dimMeter dimSecond 2 = dimAcceleration := rfl

theorem newton_second_law_dim :
    RatDimVec.mul dimKilogram (iterDerivDim dimMeter dimSecond 2) = dimForce := rfl

theorem kinetic_energy_dim :
    RatDimVec.mul dimKilogram (RatDimVec.pow dimVelocity (Q.ofInt 2)) = dimEnergy := by
  unfold dimEnergy dimForce dimAcceleration dimVelocity
  have hv2 : RatDimVec.pow (RatDimVec.div dimMeter dimSecond) (Q.ofInt 2)
           = RatDimVec.div (RatDimVec.mul dimMeter dimMeter) (RatDimVec.mul dimSecond dimSecond) := by
    have h2 : Q.ofInt 2 = Q.add Q.one Q.one := Q.ofInt_add 1 1
    rw [h2, RatDimVec.pow_scalar_add, RatDimVec.pow_one]
    rw [RatDimVec.div_mul_eq_mul_div, RatDimVec.mul_div_eq_div_mul, RatDimVec.div_div_eq_div_mul]
  rw [hv2]
  rw [RatDimVec.div_div_eq_div_mul, RatDimVec.mul_div_eq_div_mul,
      RatDimVec.mul_div_eq_div_mul, RatDimVec.div_mul_eq_mul_div,
      RatDimVec.mul_assoc]

theorem power_is_deriv_energy_wrt_time :
    RatDimVec.div dimEnergy dimSecond = dimPower := rfl

theorem sqrt_area_is_meter :
    RatDimVec.sqrt (RatDimVec.pow dimMeter (Q.ofInt 2)) = dimMeter :=
  RatDimVec.sq_sqrt dimMeter

-- ----------------------------------------------------------------------------
-- Section 4C: Covariant Forward-Mode Dual Numbers (`DimDual`)
-- ----------------------------------------------------------------------------

/-- Forward-mode dual number `(f, df/dx)` with exact primal dimension `df`
    and covariant tangent dimension `df / dx`. -/
structure DimDual (df dx : RatDimVec) where
  primal  : Qty df
  tangent : Qty (RatDimVec.div df dx)

namespace DimDual

/-- Dual addition (requires identical primal and independent-variable dimensions). -/
def add {df dx : RatDimVec} (a b : DimDual df dx) : DimDual df dx :=
  ⟨Qty.add a.primal b.primal, Qty.add a.tangent b.tangent⟩

/-- Dual multiplication (Leibniz product rule with covariant tangent dimension `(df · dg) / dx`). -/
def mul {df dg dx : RatDimVec} (a : DimDual df dx) (b : DimDual dg dx) :
    DimDual (RatDimVec.mul df dg) dx :=
  ⟨Qty.mul a.primal b.primal,
   ⟨Q.add (Q.mul a.tangent.val b.primal.val) (Q.mul a.primal.val b.tangent.val)⟩⟩

/-- Dual chain-rule composition: `f(u)` with `du/dx` yields covariant `DimDual df dx`. -/
def compose {df du dx : RatDimVec} (outer : DimDual df du) (inner : DimDual du dx) :
    DimDual df dx :=
  ⟨outer.primal, ⟨Q.mul outer.tangent.val inner.tangent.val⟩⟩

theorem mul_tangent_value {df dg dx : RatDimVec} (a : DimDual df dx) (b : DimDual dg dx) :
    (mul a b).tangent.val =
      Q.add (Q.mul a.tangent.val b.primal.val) (Q.mul a.primal.val b.tangent.val) := rfl

theorem compose_tangent_value {df du dx : RatDimVec}
    (outer : DimDual df du) (inner : DimDual du dx) :
    (compose outer inner).tangent.val = Q.mul outer.tangent.val inner.tangent.val := rfl

end DimDual

-- ============================================================================
-- Section 5: Master Soundness Theorem & Zero-Trust Axiom Audit
-- ============================================================================

/-- **Master Soundness Theorem**:
    Physical dimensional unit exponent vectors over `Int` and `Rat` form Abelian groups
    under multiplication/division and a `ℚ`-vector space under rational exponentiation
    with injective embedding `IntDimVec ↪ RatDimVec`, linearly independent SI base dimensions,
    fail-closed rejection of mismatched additions (`m + s` impossible), and exact derivative
    covariance (`d(m)/d(s) = m · s⁻¹`, symbolic differentiation soundness, higher-order
    covariance, mixed-partial symmetry, Chain Rule, and integral-derivative duality). -/
theorem dimensional_unit_vector_space_exact_master_sound :
    -- (1) Integer unit exponent Abelian group under mul/div/inv/one
    (∀ u v w : IntDimVec,
      IntDimVec.mul (IntDimVec.mul u v) w = IntDimVec.mul u (IntDimVec.mul v w) ∧
      IntDimVec.mul u v = IntDimVec.mul v u ∧
      IntDimVec.mul u IntDimVec.one = u ∧
      IntDimVec.mul u (IntDimVec.inv u) = IntDimVec.one ∧
      IntDimVec.div (IntDimVec.mul u v) v = u) ∧
    -- (2) Rational unit exponent Abelian group & ℚ-vector space under mul/div/pow/sqrt
    (∀ u v w : RatDimVec, ∀ p q : Q,
      RatDimVec.mul (RatDimVec.mul u v) w = RatDimVec.mul u (RatDimVec.mul v w) ∧
      RatDimVec.mul u v = RatDimVec.mul v u ∧
      RatDimVec.mul u RatDimVec.one = u ∧
      RatDimVec.mul u (RatDimVec.inv u) = RatDimVec.one ∧
      RatDimVec.div (RatDimVec.mul u v) v = u ∧
      RatDimVec.pow u Q.one = u ∧
      RatDimVec.pow (RatDimVec.pow u q) p = RatDimVec.pow u (Q.mul p q) ∧
      RatDimVec.pow u (Q.add p q) = RatDimVec.mul (RatDimVec.pow u p) (RatDimVec.pow u q) ∧
      RatDimVec.pow (RatDimVec.mul u v) q = RatDimVec.mul (RatDimVec.pow u q) (RatDimVec.pow v q) ∧
      RatDimVec.sqrt (RatDimVec.pow u (Q.ofInt 2)) = u) ∧
    -- (3) Injective embedding IntDimVec ↪ RatDimVec & SI linear independence
    ((∀ u v : IntDimVec, embedIntDim u = embedIntDim v → u = v) ∧
     (∀ c : BaseDim → Q, RatDimVec.linComb c = RatDimVec.one → ∀ b, c b = Q.zero)) ∧
    -- (4) Mismatched addition impossibility (m + s rejected, general mismatch rejected)
    (dimMeter ≠ dimSecond ∧
     (∀ env v1 v2, typecheck env (.add (.lit v1 dimMeter) (.lit v2 dimSecond)) = none) ∧
     (∀ env e1 e2 d1 d2,
       typecheck env e1 = some d1 → typecheck env e2 = some d2 → d1 ≠ d2 →
       typecheck env (.add e1 e2) = none)) ∧
    -- (5) Derivative covariance (d(m)/d(s) = m·s⁻¹, full symbolic diff, n-th deriv, Schwarz, Chain, FTC)
    (RatDimVec.div dimMeter dimSecond = RatDimVec.mul dimMeter (RatDimVec.inv dimSecond) ∧
     (∀ env x dx e de, env x = some dx → typecheck env e = some de →
       ∃ de_expr, diffExpr env x e = some de_expr ∧
         typecheck env de_expr = some (RatDimVec.div de dx)) ∧
     (∀ de dx n, iterDerivDim de dx n = nthDerivDim de dx n) ∧
     (∀ df dx dy, RatDimVec.div (RatDimVec.div df dy) dx = RatDimVec.div (RatDimVec.div df dx) dy) ∧
     (∀ df du dx, RatDimVec.mul (RatDimVec.div df du) (RatDimVec.div du dx) = RatDimVec.div df dx) ∧
     (∀ df dx, RatDimVec.div (integDim df dx) dx = df ∧ integDim (RatDimVec.div df dx) dx = df)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v w
    exact ⟨IntDimVec.mul_assoc u v w, IntDimVec.mul_comm u v,
           IntDimVec.mul_one u, IntDimVec.mul_inv u, IntDimVec.mul_div_cancel u v⟩
  · intro u v w p q
    exact ⟨RatDimVec.mul_assoc u v w, RatDimVec.mul_comm u v,
           RatDimVec.mul_one u, RatDimVec.mul_inv u, RatDimVec.mul_div_cancel u v,
           RatDimVec.pow_one u, RatDimVec.pow_mul_compat u p q,
           RatDimVec.pow_scalar_add u p q, RatDimVec.pow_vec_mul u v q,
           RatDimVec.sq_sqrt u⟩
  · exact ⟨fun _ _ h => embedIntDim_injective h, RatDimVec.si_basis_linearly_independent⟩
  · exact ⟨dimMeter_ne_dimSecond, meter_add_second_rejected, typecheck_add_mismatch_none⟩
  · exact ⟨deriv_meter_wrt_second,
           fun env x dx e de hx htc => diffExpr_covariant_sound env x dx hx e de htc,
           iterDerivDim_eq_nthDerivDim,
           mixed_partial_dim_comm,
           chain_rule_dim_covariant,
           fun df dx => ⟨deriv_integ_dim_cancel df dx, integ_deriv_dim_cancel df dx⟩⟩

end ZedVerify.DimensionalUnitVectorSpaceExactSound

#print axioms ZedVerify.DimensionalUnitVectorSpaceExactSound.dimensional_unit_vector_space_exact_master_sound
