/-
  Wave W83 (w83_lean_15_quat_oct_div_alg) — Formal Zero-Trust Lean 4.36.0 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/QuatOctNormedDivAlgebraSound.lean

  Complete zero-trust, zero-import (`Init` only; zero `sorry`, zero `admit`,
  zero custom axioms, zero `unsafe`, zero `implemented_by`, zero `partial`,
  zero `native_decide`) formal verification of Normed Division Algebras over
  exact commutative rings (`Lean.Grind.CommRing`), exact integers (`Int`),
  and exact rationals (`RatQ`):

    Part 1 — Exact Rational Field `RatQ` (`ℚ`) & Sum-of-Squares Foundations
      - Exact quotient construction of `ℚ` with verified `Lean.Grind.CommRing`
        and `Lean.Grind.Field` instances.
      - Nonnegativity of squares and 4-square / 8-square zero-cancellation
        theorems on both `Int` and `RatQ`.

    Part 2 — Quaternions `Quat R` (`ℍ(R)`, 4-Dimensional Associative Division Algebra)
      - Associativity (`Quat.mul_assoc`), distributivity, identity, conjugation
        anti-automorphism (`Quat.conj_mul`), and norm-conjugate identity.
      - Euler's 4-Square Norm Multiplicativity (`Quat.normSq_mul` and standalone
        8-variable polynomial theorem `euler_four_square_identity`).
      - Non-commutativity (`Quat.not_comm_of_two_ne_zero`, plus `Int` & `RatQ`
        witnesses `qi * qj ≠ qj * qi`).
      - Zero-divisor freedom over `Int` and `RatQ`, and exact two-sided
        multiplicative inverses over `RatQ` (`Quat.mul_inv_ratQ`, `Quat.inv_mul_ratQ`).

    Part 3 — Octonions `Oct R` (`𝕆(R)`, 8-Dimensional Alternative Division Algebra)
      - Cayley-Dickson doubling of `Quat R` with explicit 8-coordinate projection
        and unit basis `e0..e7`.
      - Conjugation anti-automorphism (`Oct.conj_mul`) and norm-conjugate identity.
      - Left alternativity (`x * (x * y) = (x * x) * y`), right alternativity
        (`(y * x) * x = y * (x * x)`), and flexibility (`(x * y) * x = x * (y * x)`).
      - Degen's 8-Square Norm Multiplicativity (`Oct.normSq_mul` and standalone
        16-variable polynomial theorem `degen_eight_square_identity`).
      - Non-associativity (`Oct.not_assoc_of_two_ne_zero`, plus `Int` & `RatQ`
        witnesses `(e1 * e2) * e4 ≠ e1 * (e2 * e4)`) and non-commutativity.
      - Zero-divisor freedom over `Int` and `RatQ`, exact two-sided multiplicative
        inverses over `RatQ`, and alternative inverse cancellation
        (`x⁻¹ * (x * y) = y`, `(y * x) * x⁻¹ = y`).

    Part 4 — Negative Control: 16-Dimensional Cayley-Dickson Sedenions `Sed` (`𝕊`)
      - Explicit nonzero zero-divisor witness `s1 * s2 = 0` demonstrating that
        norm multiplicativity and division-algebra structure fail at dimension 16.
      - Explicit non-alternativity witness `s * (s * t) ≠ (s * s) * t`.

    Part 5 — Master Soundness Theorem & Zero-Trust Axiom Audit
      - `quat_oct_normed_division_algebra_master_sound`
      - `#print axioms` verification.
-/

namespace ZedVerify.QuatOctNormedDivAlgebraSound

open Lean.Grind

-- ============================================================================
-- Part 1: Exact Rational Field `RatQ` (ℚ) & Sum-of-Squares Foundations
-- ============================================================================

private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Raw rational representative `num / den` with strictly positive denominator. -/
structure RatPre where
  num : Int
  den : Int
  den_pos : 0 < den

/-- Cross-multiplication equivalence on raw rationals. -/
def RatPre.equiv (a b : RatPre) : Prop :=
  a.num * b.den = b.num * a.den

theorem RatPre.equiv_refl (a : RatPre) : a.equiv a := rfl

theorem RatPre.equiv_symm {a b : RatPre} (h : a.equiv b) : b.equiv a := h.symm

theorem RatPre.equiv_trans {a b c : RatPre} (hab : a.equiv b) (hbc : b.equiv c) :
    a.equiv c := by
  unfold RatPre.equiv at *
  have hb : b.den ≠ 0 := by have := b.den_pos; omega
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by grind
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by grind
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by grind
  exact Int.eq_of_mul_eq_mul_right hb h1

instance ratSetoid : Setoid RatPre where
  r := RatPre.equiv
  iseqv := ⟨RatPre.equiv_refl, RatPre.equiv_symm, RatPre.equiv_trans⟩

/-- Exact rational numbers `ℚ` as a quotient of integer pairs with positive denominator. -/
def RatQ : Type := Quotient ratSetoid

namespace RatQ

def mk (n d : Int) (hd : 0 < d) : RatQ :=
  Quotient.mk ratSetoid ⟨n, d, hd⟩

def ofInt (n : Int) : RatQ :=
  mk n 1 (by omega)

def ofNat (n : Nat) : RatQ :=
  ofInt (Int.ofNat n)

instance : NatCast RatQ := ⟨ofNat⟩
instance : IntCast RatQ := ⟨ofInt⟩
instance (n : Nat) : OfNat RatQ n := ⟨ofNat n⟩

def addPre (a b : RatPre) : RatPre :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def negPre (a : RatPre) : RatPre :=
  ⟨-a.num, a.den, a.den_pos⟩

def mulPre (a b : RatPre) : RatPre :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def invPre (a : RatPre) : RatPre :=
  if h : 0 < a.num then
    ⟨a.den, a.num, h⟩
  else if h' : a.num < 0 then
    ⟨-a.den, -a.num, by omega⟩
  else
    ⟨0, 1, by omega⟩

theorem addPre_sound {a1 a2 b1 b2 : RatPre} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    addPre a1 b1 ≈ addPre a2 b2 := by
  change a1.num * a2.den = a2.num * a1.den at ha
  change b1.num * b2.den = b2.num * b1.den at hb
  change (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
         (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
  calc (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by grind
    _ = (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by
          rw [ha, hb]
    _ = (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by grind

theorem negPre_sound {a1 a2 : RatPre} (ha : a1 ≈ a2) :
    negPre a1 ≈ negPre a2 := by
  change a1.num * a2.den = a2.num * a1.den at ha
  change (-a1.num) * a2.den = (-a2.num) * a1.den
  grind

theorem mulPre_sound {a1 a2 b1 b2 : RatPre} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    mulPre a1 b1 ≈ mulPre a2 b2 := by
  change a1.num * a2.den = a2.num * a1.den at ha
  change b1.num * b2.den = b2.num * b1.den at hb
  change (a1.num * b1.num) * (a2.den * b2.den) =
         (a2.num * b2.num) * (a1.den * b1.den)
  calc (a1.num * b1.num) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by grind
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by grind

theorem invPre_sound {a1 a2 : RatPre} (ha : a1 ≈ a2) :
    invPre a1 ≈ invPre a2 := by
  change a1.num * a2.den = a2.num * a1.den at ha
  have hd1 : 0 < a1.den := a1.den_pos
  have hd2 : 0 < a2.den := a2.den_pos
  unfold invPre
  by_cases h1 : 0 < a1.num
  · have h2 : 0 < a2.num := by
      have hp : 0 < a2.num * a1.den := by rw [← ha]; exact Int.mul_pos h1 hd2
      by_cases hlt : 0 < a2.num
      · exact hlt
      · have hle : a2.num ≤ 0 := by omega
        have : a2.num * a1.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
    simp only [h1, h2, ↓reduceDIte]
    change a1.den * a2.num = a2.den * a1.num
    grind
  · by_cases h1' : a1.num < 0
    · have h2 : ¬ (0 < a2.num) := by
        intro hpos
        have hp : 0 < a1.num * a2.den := by rw [ha]; exact Int.mul_pos hpos hd1
        have hn : a1.num * a2.den < 0 := Int.mul_neg_of_neg_of_pos h1' hd2
        omega
      have h2' : a2.num < 0 := by
        have hn : a2.num * a1.den < 0 := by rw [← ha]; exact Int.mul_neg_of_neg_of_pos h1' hd2
        by_cases hlt : a2.num < 0
        · exact hlt
        · have hge : 0 ≤ a2.num := by omega
          have : 0 ≤ a2.num * a1.den := Int.mul_nonneg hge (by omega)
          omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      change (-a1.den) * (-a2.num) = (-a2.den) * (-a1.num)
      grind
    · have h1z : a1.num = 0 := by omega
      have h2z : a2.num = 0 := by
        have : a2.num * a1.den = 0 := by rw [← ha, h1z]; simp
        rcases Int.mul_eq_zero.mp this with h | h
        · exact h
        · omega
      have h2 : ¬ (0 < a2.num) := by omega
      have h2' : ¬ (a2.num < 0) := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      rfl

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (addPre a b))
    (fun _ _ _ _ ha hb => Quotient.sound (addPre_sound ha hb))

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (negPre a))
    (fun _ _ ha => Quotient.sound (negPre_sound ha))

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (mulPre a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mulPre_sound ha hb))

def inv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (invPre a))
    (fun _ _ ha => Quotient.sound (invPre_sound ha))

instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨fun a b => a + -b⟩
instance : Mul RatQ := ⟨mul⟩
instance : Inv RatQ := ⟨inv⟩
instance : Div RatQ := ⟨fun a b => a * b⁻¹⟩

def npow : RatQ → Nat → RatQ
  | _, 0 => 1
  | a, n + 1 => npow a n * a

def zpow (a : RatQ) : Int → RatQ
  | Int.ofNat n => npow a n
  | Int.negSucc n => (npow a (n + 1))⁻¹

instance : HPow RatQ Nat RatQ := ⟨npow⟩
instance : HPow RatQ Int RatQ := ⟨zpow⟩
instance : SMul Nat RatQ := ⟨fun n a => (n : RatQ) * a⟩
instance : SMul Int RatQ := ⟨fun i a => (i : RatQ) * a⟩

theorem add_zero (a : RatQ) : a + 0 = a := by
  induction a using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    change (x.num * 1 + 0 * x.den) * x.den = x.num * (x.den * 1)
    grind

theorem add_comm (a b : RatQ) : a + b = b + a := by
  induction a, b using Quotient.ind₂ with
  | _ x y =>
    apply Quotient.sound
    change (x.num * y.den + y.num * x.den) * (y.den * x.den) =
           (y.num * x.den + x.num * y.den) * (x.den * y.den)
    grind

theorem add_assoc (a b c : RatQ) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with
  | _ x =>
    induction b, c using Quotient.ind₂ with
    | _ y z =>
      apply Quotient.sound
      change ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) *
               (x.den * (y.den * z.den)) =
             (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) *
               (x.den * y.den * z.den)
      grind

theorem mul_assoc (a b c : RatQ) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with
  | _ x =>
    induction b, c using Quotient.ind₂ with
    | _ y z =>
      apply Quotient.sound
      change (x.num * y.num * z.num) * (x.den * (y.den * z.den)) =
             (x.num * (y.num * z.num)) * (x.den * y.den * z.den)
      grind

theorem mul_comm (a b : RatQ) : a * b = b * a := by
  induction a, b using Quotient.ind₂ with
  | _ x y =>
    apply Quotient.sound
    change (x.num * y.num) * (y.den * x.den) = (y.num * x.num) * (x.den * y.den)
    grind

theorem mul_one (a : RatQ) : a * 1 = a := by
  induction a using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    change (x.num * 1) * x.den = x.num * (x.den * 1)
    grind

theorem left_distrib (a b c : RatQ) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with
  | _ x =>
    induction b, c using Quotient.ind₂ with
    | _ y z =>
      apply Quotient.sound
      change (x.num * (y.num * z.den + z.num * y.den)) * (x.den * y.den * (x.den * z.den)) =
             (x.num * y.num * (x.den * z.den) + x.num * z.num * (x.den * y.den)) *
               (x.den * (y.den * z.den))
      grind

theorem zero_mul (a : RatQ) : 0 * a = 0 := by
  induction a using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    change (0 * x.num) * 1 = 0 * (1 * x.den)
    grind

theorem neg_add_cancel (a : RatQ) : -a + a = 0 := by
  induction a using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    change ((-x.num) * x.den + x.num * x.den) * 1 = 0 * (x.den * x.den)
    grind

theorem ofNat_succ_eq (n : Nat) : (OfNat.ofNat (n + 1) : RatQ) = OfNat.ofNat n + 1 := by
  apply Quotient.sound
  change ((n + 1 : Nat) : Int) * (1 * 1) = ((n : Int) * 1 + 1 * 1) * 1
  omega

theorem intCast_neg_eq (i : Int) : ((-i : Int) : RatQ) = -(i : RatQ) := by
  apply Quotient.sound
  change (-i) * 1 = (-i) * 1
  rfl

theorem neg_zsmul_eq (i : Int) (a : RatQ) : (-i) • a = -(i • a) := by
  induction a using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    change ((-i) * x.num) * (1 * x.den) = (-(i * x.num)) * (1 * x.den)
    grind

instance : Lean.Grind.CommRing RatQ where
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  left_distrib := left_distrib
  zero_mul := zero_mul
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := ofNat_succ_eq
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := neg_zsmul_eq
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := intCast_neg_eq

theorem zero_ne_one : (0 : RatQ) ≠ (1 : RatQ) := by
  intro h
  have h' : RatPre.equiv ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩ := Quotient.exact h
  change (0 : Int) * 1 = 1 * 1 at h'
  omega

theorem two_ne_zero : (2 : RatQ) ≠ (0 : RatQ) := by
  intro h
  have h' : RatPre.equiv ⟨2, 1, by omega⟩ ⟨0, 1, by omega⟩ := Quotient.exact h
  change (2 : Int) * 1 = 0 * 1 at h'
  omega

theorem inv_zero : (0 : RatQ)⁻¹ = 0 := by
  apply Quotient.sound
  change (invPre ⟨0, 1, by omega⟩).num * 1 = 0 * (invPre ⟨0, 1, by omega⟩).den
  decide

theorem mul_inv_cancel {a : RatQ} (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  induction a using Quotient.ind with
  | _ x =>
    have hnz : x.num ≠ 0 := by
      intro hz
      apply ha
      apply Quotient.sound
      change x.num * 1 = 0 * x.den
      rw [hz]
      simp
    apply Quotient.sound
    unfold mulPre invPre
    by_cases hpos : 0 < x.num
    · simp only [hpos, ↓reduceDIte]
      change (x.num * x.den) * 1 = 1 * (x.den * x.num)
      grind
    · have hneg : x.num < 0 := by omega
      simp only [hpos, hneg, ↓reduceDIte]
      change (x.num * (-x.den)) * 1 = 1 * (x.den * (-x.num))
      grind

theorem zpow_zero (a : RatQ) : a ^ (0 : Int) = 1 := rfl

theorem zpow_succ (a : RatQ) (n : Nat) : a ^ ((n : Int) + 1) = a ^ (n : Int) * a := by
  change npow a (n + 1) = npow a n * a
  rfl

theorem inv_one : (1 : RatQ)⁻¹ = 1 := by
  apply Quotient.sound
  change (invPre ⟨1, 1, by omega⟩).num * 1 = 1 * (invPre ⟨1, 1, by omega⟩).den
  decide

theorem inv_inv (a : RatQ) : (a⁻¹)⁻¹ = a := by
  induction a using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    unfold invPre
    have hd : 0 < x.den := x.den_pos
    by_cases hpos : 0 < x.num
    · simp only [hpos, hd, ↓reduceDIte]
      change x.num * x.den = x.num * x.den
      rfl
    · by_cases hneg : x.num < 0
      · have hnd1 : ¬ (0 < -x.den) := by omega
        have hnd2 : -x.den < 0 := by omega
        simp only [hpos, hneg, hnd1, hnd2, ↓reduceDIte]
        change (-(-x.num)) * x.den = x.num * (-(-x.den))
        grind
      · have hz : x.num = 0 := by omega
        have h0 : ¬ (0 < (0 : Int)) := by omega
        simp only [hpos, hneg, h0, ↓reduceDIte]
        change 0 * x.den = x.num * 1
        rw [hz]; simp

theorem zpow_neg (a : RatQ) (n : Int) : a ^ (-n) = (a ^ n)⁻¹ := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      change a ^ (0 : Int) = (a ^ (0 : Int))⁻¹
      rw [zpow_zero, inv_one]
    | succ m =>
      rfl
  | negSucc m =>
    change npow a (m + 1) = ((npow a (m + 1))⁻¹)⁻¹
    rw [inv_inv]

instance : Lean.Grind.Field RatQ where
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := zero_ne_one
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv_cancel
  zpow_zero := zpow_zero
  zpow_succ := zpow_succ
  zpow_neg := zpow_neg

/-- Nonnegativity predicate on `RatQ`: `num ≥ 0` (invariant under equivalence since `den > 0`). -/
def nonneg : RatQ → Prop :=
  Quotient.lift (fun a => 0 ≤ a.num) (by
    intro a b hab
    change a.num * b.den = b.num * a.den at hab
    have ha : 0 < a.den := a.den_pos
    have hb : 0 < b.den := b.den_pos
    apply propext
    constructor
    · intro h
      have hp : 0 ≤ b.num * a.den := by rw [← hab]; exact Int.mul_nonneg h (by omega)
      by_cases hlt : b.num < 0
      · have hneg : b.num * a.den < 0 := Int.mul_neg_of_neg_of_pos hlt ha
        omega
      · omega
    · intro h
      have hp : 0 ≤ a.num * b.den := by rw [hab]; exact Int.mul_nonneg h (by omega)
      by_cases hlt : a.num < 0
      · have hneg : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos hlt hb
        omega
      · omega)

theorem sq_nonneg (a : RatQ) : nonneg (a * a) := by
  induction a using Quotient.ind with
  | _ x =>
    change 0 ≤ x.num * x.num
    exact int_mul_self_nonneg x.num

theorem add_nonneg {a b : RatQ} (ha : nonneg a) (hb : nonneg b) : nonneg (a + b) := by
  induction a, b using Quotient.ind₂ with
  | _ x y =>
    change 0 ≤ x.num at ha
    change 0 ≤ y.num at hb
    change 0 ≤ x.num * y.den + y.num * x.den
    have h1 : 0 ≤ x.num * y.den := Int.mul_nonneg ha (by have := y.den_pos; omega)
    have h2 : 0 ≤ y.num * x.den := Int.mul_nonneg hb (by have := x.den_pos; omega)
    omega

theorem add_eq_zero_of_nonneg {a b : RatQ} (ha : nonneg a) (hb : nonneg b)
    (h : a + b = 0) : a = 0 ∧ b = 0 := by
  induction a, b using Quotient.ind₂ with
  | _ x y =>
    change 0 ≤ x.num at ha
    change 0 ≤ y.num at hb
    have hraw : RatPre.equiv (addPre x y) ⟨0, 1, by omega⟩ := Quotient.exact h
    change (x.num * y.den + y.num * x.den) * 1 = 0 * (x.den * y.den) at hraw
    have h1 : 0 ≤ x.num * y.den := Int.mul_nonneg ha (by have := y.den_pos; omega)
    have h2 : 0 ≤ y.num * x.den := Int.mul_nonneg hb (by have := x.den_pos; omega)
    have hz1 : x.num * y.den = 0 := by omega
    have hz2 : y.num * x.den = 0 := by omega
    have hx0 : x.num = 0 := by
      rcases Int.mul_eq_zero.mp hz1 with h0 | h0
      · exact h0
      · have := y.den_pos; omega
    have hy0 : y.num = 0 := by
      rcases Int.mul_eq_zero.mp hz2 with h0 | h0
      · exact h0
      · have := x.den_pos; omega
    constructor
    · apply Quotient.sound; change x.num * 1 = 0 * x.den; rw [hx0]; simp
    · apply Quotient.sound; change y.num * 1 = 0 * y.den; rw [hy0]; simp

theorem sq_eq_zero_iff (a : RatQ) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    induction a using Quotient.ind with
    | _ x =>
      have hraw : RatPre.equiv (mulPre x x) ⟨0, 1, by omega⟩ := Quotient.exact h
      change (x.num * x.num) * 1 = 0 * (x.den * x.den) at hraw
      have hmul : x.num * x.num = 0 := by omega
      have hx0 : x.num = 0 := by
        rcases Int.mul_eq_zero.mp hmul with h0 | h0 <;> exact h0
      apply Quotient.sound
      change x.num * 1 = 0 * x.den
      rw [hx0]; simp
  · intro h; rw [h]; grind

theorem mul_eq_zero_iff (a b : RatQ) : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (a⁻¹ * ·) h
      have h2 : a * a⁻¹ = 1 := mul_inv_cancel ha
      grind
  · rintro (rfl | rfl) <;> grind

theorem sum4_sq_eq_zero_iff (a b c d : RatQ) :
    a * a + b * b + c * c + d * d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro h
    have hnn_ab : nonneg (a * a + b * b) := add_nonneg (sq_nonneg a) (sq_nonneg b)
    have hnn_abc : nonneg (a * a + b * b + c * c) := add_nonneg hnn_ab (sq_nonneg c)
    have ⟨habc, hd⟩ := add_eq_zero_of_nonneg hnn_abc (sq_nonneg d) h
    have ⟨hab, hc⟩ := add_eq_zero_of_nonneg hnn_ab (sq_nonneg c) habc
    have ⟨ha, hb⟩ := add_eq_zero_of_nonneg (sq_nonneg a) (sq_nonneg b) hab
    exact ⟨(sq_eq_zero_iff a).mp ha, (sq_eq_zero_iff b).mp hb,
           (sq_eq_zero_iff c).mp hc, (sq_eq_zero_iff d).mp hd⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    grind

end RatQ

/-- Integer sum-of-4-squares zero-cancellation theorem. -/
theorem int_sum4_sq_eq_zero_iff (a b c d : Int) :
    a * a + b * b + c * c + d * d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro h
    have ha := int_mul_self_nonneg a
    have hb := int_mul_self_nonneg b
    have hc := int_mul_self_nonneg c
    have hd := int_mul_self_nonneg d
    have ha0 : a * a = 0 := by omega
    have hb0 : b * b = 0 := by omega
    have hc0 : c * c = 0 := by omega
    have hd0 : d * d = 0 := by omega
    exact ⟨(Int.mul_eq_zero.mp ha0).elim id id,
           (Int.mul_eq_zero.mp hb0).elim id id,
           (Int.mul_eq_zero.mp hc0).elim id id,
           (Int.mul_eq_zero.mp hd0).elim id id⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    omega

-- ============================================================================
-- Part 2: Quaternions `Quat R` (ℍ(R)) over any Commutative Ring `R`
-- ============================================================================

/-- Quaternion `r + i·I + j·J + k·K` over a commutative ring `R`. -/
@[ext]
structure Quat (R : Type u) where
  r : R
  i : R
  j : R
  k : R
deriving DecidableEq

namespace Quat

section CommRingSection
variable {R : Type u} [CommRing R]

def zero : Quat R := ⟨0, 0, 0, 0⟩
def one : Quat R := ⟨1, 0, 0, 0⟩
def ofScalar (s : R) : Quat R := ⟨s, 0, 0, 0⟩

def qi : Quat R := ⟨0, 1, 0, 0⟩
def qj : Quat R := ⟨0, 0, 1, 0⟩
def qk : Quat R := ⟨0, 0, 0, 1⟩

def add (p q : Quat R) : Quat R :=
  ⟨p.r + q.r, p.i + q.i, p.j + q.j, p.k + q.k⟩

def neg (p : Quat R) : Quat R :=
  ⟨-p.r, -p.i, -p.j, -p.k⟩

def sub (p q : Quat R) : Quat R :=
  ⟨p.r - q.r, p.i - q.i, p.j - q.j, p.k - q.k⟩

def smul (s : R) (p : Quat R) : Quat R :=
  ⟨s * p.r, s * p.i, s * p.j, s * p.k⟩

/-- Hamilton quaternion product. -/
def mul (p q : Quat R) : Quat R :=
  ⟨p.r * q.r - p.i * q.i - p.j * q.j - p.k * q.k,
   p.r * q.i + p.i * q.r + p.j * q.k - p.k * q.j,
   p.r * q.j - p.i * q.k + p.j * q.r + p.k * q.i,
   p.r * q.k + p.i * q.j - p.j * q.i + p.k * q.r⟩

/-- Quaternion conjugation: `conj (r, i, j, k) = (r, -i, -j, -k)`. -/
def conj (p : Quat R) : Quat R :=
  ⟨p.r, -p.i, -p.j, -p.k⟩

/-- Squared Euclidean norm `N(p) = r² + i² + j² + k²`. -/
def normSq (p : Quat R) : R :=
  p.r * p.r + p.i * p.i + p.j * p.j + p.k * p.k

instance : Zero (Quat R) := ⟨zero⟩
instance : One (Quat R) := ⟨one⟩
instance : Add (Quat R) := ⟨add⟩
instance : Neg (Quat R) := ⟨neg⟩
instance : Sub (Quat R) := ⟨sub⟩
instance : Mul (Quat R) := ⟨mul⟩

-- Componentwise projection lemmas (keeping scalar `R` ring operators intact for `grind`)
@[simp] theorem zero_r : (0 : Quat R).r = 0 := rfl
@[simp] theorem zero_i : (0 : Quat R).i = 0 := rfl
@[simp] theorem zero_j : (0 : Quat R).j = 0 := rfl
@[simp] theorem zero_k : (0 : Quat R).k = 0 := rfl
@[simp] theorem one_r : (1 : Quat R).r = 1 := rfl
@[simp] theorem one_i : (1 : Quat R).i = 0 := rfl
@[simp] theorem one_j : (1 : Quat R).j = 0 := rfl
@[simp] theorem one_k : (1 : Quat R).k = 0 := rfl
@[simp] theorem ofScalar_r (s : R) : (ofScalar s).r = s := rfl
@[simp] theorem ofScalar_i (s : R) : (ofScalar s).i = 0 := rfl
@[simp] theorem ofScalar_j (s : R) : (ofScalar s).j = 0 := rfl
@[simp] theorem ofScalar_k (s : R) : (ofScalar s).k = 0 := rfl
@[simp] theorem qi_r : (qi : Quat R).r = 0 := rfl
@[simp] theorem qi_i : (qi : Quat R).i = 1 := rfl
@[simp] theorem qi_j : (qi : Quat R).j = 0 := rfl
@[simp] theorem qi_k : (qi : Quat R).k = 0 := rfl
@[simp] theorem qj_r : (qj : Quat R).r = 0 := rfl
@[simp] theorem qj_i : (qj : Quat R).i = 0 := rfl
@[simp] theorem qj_j : (qj : Quat R).j = 1 := rfl
@[simp] theorem qj_k : (qj : Quat R).k = 0 := rfl
@[simp] theorem qk_r : (qk : Quat R).r = 0 := rfl
@[simp] theorem qk_i : (qk : Quat R).i = 0 := rfl
@[simp] theorem qk_j : (qk : Quat R).j = 0 := rfl
@[simp] theorem qk_k : (qk : Quat R).k = 1 := rfl
@[simp] theorem add_r (p q : Quat R) : (p + q).r = p.r + q.r := rfl
@[simp] theorem add_i (p q : Quat R) : (p + q).i = p.i + q.i := rfl
@[simp] theorem add_j (p q : Quat R) : (p + q).j = p.j + q.j := rfl
@[simp] theorem add_k (p q : Quat R) : (p + q).k = p.k + q.k := rfl
@[simp] theorem neg_r (p : Quat R) : (-p).r = -p.r := rfl
@[simp] theorem neg_i (p : Quat R) : (-p).i = -p.i := rfl
@[simp] theorem neg_j (p : Quat R) : (-p).j = -p.j := rfl
@[simp] theorem neg_k (p : Quat R) : (-p).k = -p.k := rfl
@[simp] theorem sub_r (p q : Quat R) : (p - q).r = p.r - q.r := rfl
@[simp] theorem sub_i (p q : Quat R) : (p - q).i = p.i - q.i := rfl
@[simp] theorem sub_j (p q : Quat R) : (p - q).j = p.j - q.j := rfl
@[simp] theorem sub_k (p q : Quat R) : (p - q).k = p.k - q.k := rfl
@[simp] theorem smul_r (s : R) (p : Quat R) : (smul s p).r = s * p.r := rfl
@[simp] theorem smul_i (s : R) (p : Quat R) : (smul s p).i = s * p.i := rfl
@[simp] theorem smul_j (s : R) (p : Quat R) : (smul s p).j = s * p.j := rfl
@[simp] theorem smul_k (s : R) (p : Quat R) : (smul s p).k = s * p.k := rfl
@[simp] theorem conj_r (p : Quat R) : p.conj.r = p.r := rfl
@[simp] theorem conj_i (p : Quat R) : p.conj.i = -p.i := rfl
@[simp] theorem conj_j (p : Quat R) : p.conj.j = -p.j := rfl
@[simp] theorem conj_k (p : Quat R) : p.conj.k = -p.k := rfl
@[simp] theorem mul_r (p q : Quat R) :
    (p * q).r = p.r * q.r - p.i * q.i - p.j * q.j - p.k * q.k := rfl
@[simp] theorem mul_i (p q : Quat R) :
    (p * q).i = p.r * q.i + p.i * q.r + p.j * q.k - p.k * q.j := rfl
@[simp] theorem mul_j (p q : Quat R) :
    (p * q).j = p.r * q.j - p.i * q.k + p.j * q.r + p.k * q.i := rfl
@[simp] theorem mul_k (p q : Quat R) :
    (p * q).k = p.r * q.k + p.i * q.j - p.j * q.i + p.k * q.r := rfl

-- Basic Hamilton unit identities
theorem qi_sq : (qi : Quat R) * qi = -(1 : Quat R) := by ext <;> simp <;> grind
theorem qj_sq : (qj : Quat R) * qj = -(1 : Quat R) := by ext <;> simp <;> grind
theorem qk_sq : (qk : Quat R) * qk = -(1 : Quat R) := by ext <;> simp <;> grind
theorem qi_mul_qj : (qi : Quat R) * qj = qk := by ext <;> simp <;> grind
theorem qj_mul_qi : (qj : Quat R) * qi = -qk := by ext <;> simp <;> grind
theorem qj_mul_qk : (qj : Quat R) * qk = qi := by ext <;> simp <;> grind
theorem qk_mul_qj : (qk : Quat R) * qj = -qi := by ext <;> simp <;> grind
theorem qk_mul_qi : (qk : Quat R) * qi = qj := by ext <;> simp <;> grind
theorem qi_mul_qk : (qi : Quat R) * qk = -qj := by ext <;> simp <;> grind
theorem qi_qj_qk : ((qi : Quat R) * qj) * qk = -(1 : Quat R) := by ext <;> simp <;> grind

-- Core ring / algebra laws
theorem one_mul (p : Quat R) : (1 : Quat R) * p = p := by ext <;> simp <;> grind
theorem mul_one (p : Quat R) : p * (1 : Quat R) = p := by ext <;> simp <;> grind
theorem zero_mul (p : Quat R) : (0 : Quat R) * p = 0 := by ext <;> simp <;> grind
theorem mul_zero (p : Quat R) : p * (0 : Quat R) = 0 := by ext <;> simp <;> grind
theorem left_distrib (p q r : Quat R) : p * (q + r) = p * q + p * r := by ext <;> simp <;> grind
theorem right_distrib (p q r : Quat R) : (p + q) * r = p * r + q * r := by ext <;> simp <;> grind

/-- Theorem 2.1: Quaternion multiplication is associative over any commutative ring `R`. -/
theorem mul_assoc (p q r : Quat R) : (p * q) * r = p * (q * r) := by
  ext <;> simp <;> grind

/-- Conjugation is an involution. -/
theorem conj_conj (p : Quat R) : p.conj.conj = p := by
  ext <;> simp <;> grind

/-- Conjugation is an anti-automorphism: `conj (p * q) = conj q * conj p`. -/
theorem conj_mul (p q : Quat R) : (p * q).conj = q.conj * p.conj := by
  ext <;> simp <;> grind

/-- Right norm-conjugate identity: `p * conj p = ofScalar (normSq p)`. -/
theorem mul_conj (p : Quat R) : p * p.conj = ofScalar p.normSq := by
  ext <;> simp [normSq] <;> grind

/-- Left norm-conjugate identity: `conj p * p = ofScalar (normSq p)`. -/
theorem conj_mul_self (p : Quat R) : p.conj * p = ofScalar p.normSq := by
  ext <;> simp [normSq] <;> grind

/-- Norm is invariant under conjugation. -/
theorem normSq_conj (p : Quat R) : p.conj.normSq = p.normSq := by
  simp [normSq]; grind

/-- Real part of a product is commutative: `(p * q).r = (q * p).r`. -/
theorem realPart_mul_comm (p q : Quat R) : (p * q).r = (q * p).r := by
  simp; grind

/-- Theorem 2.2 (Euler's 4-Square Norm Multiplicativity):
    `N(p * q) = N(p) * N(q)` over any commutative ring `R`. -/
theorem normSq_mul (p q : Quat R) : (p * q).normSq = p.normSq * q.normSq := by
  simp [normSq]; grind

/-- Theorem 2.3 (Quaternion Non-Commutativity):
    Over any commutative ring `R` with `2 ≠ 0`, `qi * qj ≠ qj * qi`. -/
theorem not_comm_of_two_ne_zero (h2 : (2 : R) ≠ 0) :
    (qi : Quat R) * qj ≠ qj * qi := by
  intro h
  have hk : ((qi : Quat R) * qj).k = ((qj : Quat R) * qi).k := congrArg Quat.k h
  have h1 : ((qi : Quat R) * qj).k = 1 := by simp; grind
  have hneg1 : ((qj : Quat R) * qi).k = -1 := by simp; grind
  have h1m1 : (1 : R) = -1 := h1.symm.trans (hk.trans hneg1)
  apply h2
  calc (2 : R) = 1 + 1 := by grind
    _ = 1 + -1 := by rw [← h1m1]
    _ = 0 := by grind

theorem exists_noncomm_of_two_ne_zero (h2 : (2 : R) ≠ 0) :
    ∃ p q : Quat R, p * q ≠ q * p :=
  ⟨qi, qj, not_comm_of_two_ne_zero h2⟩

theorem smul_mul_left (s : R) (p q : Quat R) : smul s p * q = smul s (p * q) := by
  ext <;> simp <;> grind

theorem smul_mul_right (s : R) (p q : Quat R) : p * smul s q = smul s (p * q) := by
  ext <;> simp <;> grind

theorem smul_ofScalar (s t : R) : smul s (ofScalar t) = ofScalar (s * t) := by
  ext <;> simp <;> grind

end CommRingSection

section FieldSection
variable {F : Type u} [Field F]

/-- Exact multiplicative inverse in `ℍ(F)`: `q⁻¹ = conj(q) / N(q)`. -/
def inv (q : Quat F) : Quat F :=
  smul q.normSq⁻¹ q.conj

theorem mul_inv_of_normSq_ne_zero {q : Quat F} (hn : q.normSq ≠ 0) :
    q * q.inv = 1 := by
  unfold inv
  rw [smul_mul_right, mul_conj, smul_ofScalar]
  have h1 : q.normSq * q.normSq⁻¹ = 1 := Field.mul_inv_cancel hn
  ext <;> simp <;> grind

theorem inv_mul_of_normSq_ne_zero {q : Quat F} (hn : q.normSq ≠ 0) :
    q.inv * q = 1 := by
  unfold inv
  rw [smul_mul_left, conj_mul_self, smul_ofScalar]
  have h1 : q.normSq * q.normSq⁻¹ = 1 := Field.mul_inv_cancel hn
  ext <;> simp <;> grind

end FieldSection

-- Concrete Integer & Rational Division Algebra Theorems
theorem not_comm_int : (qi : Quat Int) * qj ≠ qj * qi :=
  not_comm_of_two_ne_zero (by omega)

theorem not_comm_ratQ : (qi : Quat RatQ) * qj ≠ qj * qi :=
  not_comm_of_two_ne_zero RatQ.two_ne_zero

theorem normSq_eq_zero_iff_int (q : Quat Int) : q.normSq = 0 ↔ q = 0 := by
  unfold normSq
  rw [int_sum4_sq_eq_zero_iff]
  constructor
  · rintro ⟨hr, hi, hj, hk⟩
    ext <;> simp [hr, hi, hj, hk]
  · intro h
    subst h
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem no_zero_divisors_int (p q : Quat Int) (h : p * q = 0) : p = 0 ∨ q = 0 := by
  have hn : (p * q).normSq = 0 := by rw [h]; rfl
  rw [normSq_mul] at hn
  rcases Int.mul_eq_zero.mp hn with hp | hq
  · exact Or.inl ((normSq_eq_zero_iff_int p).mp hp)
  · exact Or.inr ((normSq_eq_zero_iff_int q).mp hq)

theorem normSq_nonneg_ratQ (q : Quat RatQ) : RatQ.nonneg q.normSq := by
  unfold normSq
  exact RatQ.add_nonneg
    (RatQ.add_nonneg (RatQ.add_nonneg (RatQ.sq_nonneg q.r) (RatQ.sq_nonneg q.i))
      (RatQ.sq_nonneg q.j))
    (RatQ.sq_nonneg q.k)

theorem normSq_eq_zero_iff_ratQ (q : Quat RatQ) : q.normSq = 0 ↔ q = 0 := by
  unfold normSq
  rw [RatQ.sum4_sq_eq_zero_iff]
  constructor
  · rintro ⟨hr, hi, hj, hk⟩
    ext <;> simp [hr, hi, hj, hk]
  · intro h
    subst h
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem no_zero_divisors_ratQ (p q : Quat RatQ) (h : p * q = 0) : p = 0 ∨ q = 0 := by
  have hn : (p * q).normSq = 0 := by
    rw [h]; exact (normSq_eq_zero_iff_ratQ 0).mpr rfl
  rw [normSq_mul] at hn
  rcases (RatQ.mul_eq_zero_iff p.normSq q.normSq).mp hn with hp | hq
  · exact Or.inl ((normSq_eq_zero_iff_ratQ p).mp hp)
  · exact Or.inr ((normSq_eq_zero_iff_ratQ q).mp hq)

/-- Theorem 2.4: Every nonzero rational quaternion has an exact two-sided inverse. -/
theorem mul_inv_ratQ {q : Quat RatQ} (hq : q ≠ 0) : q * q.inv = 1 :=
  mul_inv_of_normSq_ne_zero (fun hn => hq ((normSq_eq_zero_iff_ratQ q).mp hn))

theorem inv_mul_ratQ {q : Quat RatQ} (hq : q ≠ 0) : q.inv * q = 1 :=
  inv_mul_of_normSq_ne_zero (fun hn => hq ((normSq_eq_zero_iff_ratQ q).mp hn))

end Quat

/-- Standalone Euler 4-Square Polynomial Identity over any commutative ring `R`. -/
theorem euler_four_square_identity {R : Type u} [CommRing R]
    (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) * (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) +
    (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) * (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) +
    (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) * (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) +
    (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) * (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) =
    (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) *
    (b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3) :=
  Quat.normSq_mul ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩

-- ============================================================================
-- Part 3: Octonions `Oct R` (𝕆(R)) via Cayley-Dickson Doubling of `Quat R`
-- ============================================================================

/-- Octonion over a commutative ring `R` constructed via Cayley-Dickson doubling
    `𝕆(R) = ℍ(R) ⊕ ℍ(R)·ℓ`. -/
@[ext]
structure Oct (R : Type u) where
  lo : Quat R
  hi : Quat R
deriving DecidableEq

namespace Oct

section CommRingSection
variable {R : Type u} [CommRing R]

def of8 (x0 x1 x2 x3 x4 x5 x6 x7 : R) : Oct R :=
  ⟨⟨x0, x1, x2, x3⟩, ⟨x4, x5, x6, x7⟩⟩

def zero : Oct R := ⟨0, 0⟩
def one : Oct R := ⟨1, 0⟩
def ofScalar (s : R) : Oct R := ⟨Quat.ofScalar s, 0⟩

-- Standard 8 basis units `e0 .. e7`
def e0 : Oct R := of8 1 0 0 0 0 0 0 0
def e1 : Oct R := of8 0 1 0 0 0 0 0 0
def e2 : Oct R := of8 0 0 1 0 0 0 0 0
def e3 : Oct R := of8 0 0 0 1 0 0 0 0
def e4 : Oct R := of8 0 0 0 0 1 0 0 0
def e5 : Oct R := of8 0 0 0 0 0 1 0 0
def e6 : Oct R := of8 0 0 0 0 0 0 1 0
def e7 : Oct R := of8 0 0 0 0 0 0 0 1

def add (x y : Oct R) : Oct R :=
  ⟨x.lo + y.lo, x.hi + y.hi⟩

def neg (x : Oct R) : Oct R :=
  ⟨-x.lo, -x.hi⟩

def sub (x y : Oct R) : Oct R :=
  ⟨x.lo - y.lo, x.hi - y.hi⟩

def smul (s : R) (x : Oct R) : Oct R :=
  ⟨Quat.smul s x.lo, Quat.smul s x.hi⟩

/-- Cayley-Dickson octonion multiplication:
    `(a, b) * (c, d) = (a * c - conj d * b, d * a + b * conj c)`. -/
def mul (x y : Oct R) : Oct R :=
  ⟨x.lo * y.lo - y.hi.conj * x.hi, y.hi * x.lo + x.hi * y.lo.conj⟩

/-- Cayley-Dickson octonion conjugation: `conj (a, b) = (conj a, -b)`. -/
def conj (x : Oct R) : Oct R :=
  ⟨x.lo.conj, -x.hi⟩

/-- Squared Euclidean norm `N(x) = N(lo) + N(hi) = ∑_{i=0}^7 x_i²`. -/
def normSq (x : Oct R) : R :=
  x.lo.normSq + x.hi.normSq

instance : Zero (Oct R) := ⟨zero⟩
instance : One (Oct R) := ⟨one⟩
instance : Add (Oct R) := ⟨add⟩
instance : Neg (Oct R) := ⟨neg⟩
instance : Sub (Oct R) := ⟨sub⟩
instance : Mul (Oct R) := ⟨mul⟩

-- Projection simp lemmas keeping scalar `R` ring ops intact
@[simp] theorem zero_lo : (0 : Oct R).lo = 0 := rfl
@[simp] theorem zero_hi : (0 : Oct R).hi = 0 := rfl
@[simp] theorem one_lo : (1 : Oct R).lo = 1 := rfl
@[simp] theorem one_hi : (1 : Oct R).hi = 0 := rfl
@[simp] theorem ofScalar_lo (s : R) : (ofScalar s).lo = Quat.ofScalar s := rfl
@[simp] theorem ofScalar_hi (s : R) : (ofScalar s).hi = 0 := rfl
@[simp] theorem add_lo (x y : Oct R) : (x + y).lo = x.lo + y.lo := rfl
@[simp] theorem add_hi (x y : Oct R) : (x + y).hi = x.hi + y.hi := rfl
@[simp] theorem neg_lo (x : Oct R) : (-x).lo = -x.lo := rfl
@[simp] theorem neg_hi (x : Oct R) : (-x).hi = -x.hi := rfl
@[simp] theorem sub_lo (x y : Oct R) : (x - y).lo = x.lo - y.lo := rfl
@[simp] theorem sub_hi (x y : Oct R) : (x - y).hi = x.hi - y.hi := rfl
@[simp] theorem smul_lo (s : R) (x : Oct R) : (smul s x).lo = Quat.smul s x.lo := rfl
@[simp] theorem smul_hi (s : R) (x : Oct R) : (smul s x).hi = Quat.smul s x.hi := rfl
@[simp] theorem conj_lo (x : Oct R) : x.conj.lo = x.lo.conj := rfl
@[simp] theorem conj_hi (x : Oct R) : x.conj.hi = -x.hi := rfl
@[simp] theorem mul_lo (x y : Oct R) : (x * y).lo = x.lo * y.lo - y.hi.conj * x.hi := rfl
@[simp] theorem mul_hi (x y : Oct R) : (x * y).hi = y.hi * x.lo + x.hi * y.lo.conj := rfl

-- Core algebra laws
theorem one_mul (x : Oct R) : (1 : Oct R) * x = x := by
  ext <;> simp <;> grind

theorem mul_one (x : Oct R) : x * (1 : Oct R) = x := by
  ext <;> simp <;> grind

theorem zero_mul (x : Oct R) : (0 : Oct R) * x = 0 := by
  ext <;> simp <;> grind

theorem mul_zero (x : Oct R) : x * (0 : Oct R) = 0 := by
  ext <;> simp <;> grind

theorem left_distrib (x y z : Oct R) : x * (y + z) = x * y + x * z := by
  ext <;> simp <;> grind

theorem right_distrib (x y z : Oct R) : (x + y) * z = x * z + y * z := by
  ext <;> simp <;> grind

/-- Octonion conjugation is an involution. -/
theorem conj_conj (x : Oct R) : x.conj.conj = x := by
  ext <;> simp <;> grind

/-- Octonion conjugation is an anti-automorphism: `conj (x * y) = conj y * conj x`. -/
theorem conj_mul (x y : Oct R) : (x * y).conj = y.conj * x.conj := by
  ext <;> simp <;> grind

/-- Right norm-conjugate identity: `x * conj x = ofScalar (normSq x)`. -/
theorem mul_conj (x : Oct R) : x * x.conj = ofScalar x.normSq := by
  ext <;> simp [normSq, Quat.normSq] <;> grind

/-- Left norm-conjugate identity: `conj x * x = ofScalar (normSq x)`. -/
theorem conj_mul_self (x : Oct R) : x.conj * x = ofScalar x.normSq := by
  ext <;> simp [normSq, Quat.normSq] <;> grind

/-- Norm is invariant under conjugation. -/
theorem normSq_conj (x : Oct R) : x.conj.normSq = x.normSq := by
  simp [normSq, Quat.normSq]; grind

/-- Theorem 3.1 (Left Alternativity): `x * (x * y) = (x * x) * y` over any commutative ring `R`. -/
theorem left_alternative (x y : Oct R) : x * (x * y) = (x * x) * y := by
  ext <;> simp <;> grind

/-- Theorem 3.2 (Right Alternativity): `(y * x) * x = y * (x * x)` over any commutative ring `R`. -/
theorem right_alternative (x y : Oct R) : (y * x) * x = y * (x * x) := by
  ext <;> simp <;> grind

/-- Theorem 3.3 (Flexibility): `(x * y) * x = x * (y * x)` over any commutative ring `R`. -/
theorem flexible (x y : Oct R) : (x * y) * x = x * (y * x) := by
  ext <;> simp <;> grind

/-- Left conjugate-cancellation (alternative inverse identity):
    `conj x * (x * y) = smul (normSq x) y`. -/
theorem conj_mul_left_cancel (x y : Oct R) : x.conj * (x * y) = smul x.normSq y := by
  ext <;> simp [normSq, Quat.normSq] <;> grind

/-- Right conjugate-cancellation (alternative inverse identity):
    `(y * x) * conj x = smul (normSq x) y`. -/
theorem conj_mul_right_cancel (x y : Oct R) : (y * x) * x.conj = smul x.normSq y := by
  ext <;> simp [normSq, Quat.normSq] <;> grind

/-- Helper: cross-term expansion for Cayley-Dickson norm:
    `(u - v).normSq = u.normSq + v.normSq - 2 * (u * v.conj).r`. -/
private theorem quat_normSq_sub (u v : Quat R) :
    (u - v).normSq = u.normSq + v.normSq - 2 * (u * v.conj).r := by
  simp [Quat.normSq]; grind

private theorem quat_normSq_add (u v : Quat R) :
    (u + v).normSq = u.normSq + v.normSq + 2 * (u * v.conj).r := by
  simp [Quat.normSq]; grind

/-- Helper: trace identity for Cayley-Dickson cross terms:
    `((a * c) * (conj d * b).conj).r = ((d * a) * (b * conj c).conj).r`. -/
private theorem quat_cd_cross_cancel (a b c d : Quat R) :
    ((a * c) * (d.conj * b).conj).r = ((d * a) * (b * c.conj).conj).r := by
  have h1 : (a * c) * (d.conj * b).conj = a * (c * (b.conj * d)) := by
    rw [Quat.conj_mul, Quat.conj_conj, Quat.mul_assoc]
  have h2 : (d * a) * (b * c.conj).conj = d * (a * (c * b.conj)) := by
    rw [Quat.conj_mul, Quat.conj_conj, Quat.mul_assoc]
  rw [h1, h2]
  have h3 : (a * (c * (b.conj * d))).r = ((a * (c * b.conj)) * d).r := by
    rw [Quat.mul_assoc, Quat.mul_assoc]
  rw [h3, Quat.realPart_mul_comm]

/-- Theorem 3.4 (Degen's 8-Square Norm Multiplicativity):
    `N(x * y) = N(x) * N(y)` over any commutative ring `R`. -/
theorem normSq_mul (x y : Oct R) : (x * y).normSq = x.normSq * y.normSq := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change (a * c - d.conj * b).normSq + (d * a + b * c.conj).normSq =
         (a.normSq + b.normSq) * (c.normSq + d.normSq)
  rw [quat_normSq_sub, quat_normSq_add, quat_cd_cross_cancel]
  rw [Quat.normSq_mul a c, Quat.normSq_mul d.conj b, Quat.normSq_conj d,
      Quat.normSq_mul d a, Quat.normSq_mul b c.conj, Quat.normSq_conj c]
  grind

/-- Theorem 3.5 (Octonion Non-Commutativity):
    Over any commutative ring `R` with `2 ≠ 0`, `e1 * e2 ≠ e2 * e1`. -/
theorem not_comm_of_two_ne_zero (h2 : (2 : R) ≠ 0) :
    (e1 : Oct R) * e2 ≠ e2 * e1 := by
  intro h
  have hk : ((e1 : Oct R) * e2).lo.k = ((e2 : Oct R) * e1).lo.k := congrArg (fun x => x.lo.k) h
  have h1 : ((e1 : Oct R) * e2).lo.k = 1 := by simp [e1, e2, of8]; grind
  have hneg1 : ((e2 : Oct R) * e1).lo.k = -1 := by simp [e1, e2, of8]; grind
  have h1m1 : (1 : R) = -1 := h1.symm.trans (hk.trans hneg1)
  apply h2
  calc (2 : R) = 1 + 1 := by grind
    _ = 1 + -1 := by rw [← h1m1]
    _ = 0 := by grind

/-- Theorem 3.6 (Octonion Non-Associativity):
    Over any commutative ring `R` with `2 ≠ 0`, `(e1 * e2) * e4 ≠ e1 * (e2 * e4)`. -/
theorem not_assoc_of_two_ne_zero (h2 : (2 : R) ≠ 0) :
    ((e1 : Oct R) * e2) * e4 ≠ e1 * (e2 * e4) := by
  intro h
  have hk : (((e1 : Oct R) * e2) * e4).hi.k = ((e1 : Oct R) * (e2 * e4)).hi.k :=
    congrArg (fun x => x.hi.k) h
  have h1 : (((e1 : Oct R) * e2) * e4).hi.k = 1 := by simp [e1, e2, e4, of8]; grind
  have hneg1 : ((e1 : Oct R) * (e2 * e4)).hi.k = -1 := by simp [e1, e2, e4, of8]; grind
  have h1m1 : (1 : R) = -1 := h1.symm.trans (hk.trans hneg1)
  apply h2
  calc (2 : R) = 1 + 1 := by grind
    _ = 1 + -1 := by rw [← h1m1]
    _ = 0 := by grind

theorem exists_nonassoc_of_two_ne_zero (h2 : (2 : R) ≠ 0) :
    ∃ x y z : Oct R, (x * y) * z ≠ x * (y * z) :=
  ⟨e1, e2, e4, not_assoc_of_two_ne_zero h2⟩

theorem smul_mul_left (s : R) (x y : Oct R) : smul s x * y = smul s (x * y) := by
  ext <;> simp <;> grind

theorem smul_mul_right (s : R) (x y : Oct R) : x * smul s y = smul s (x * y) := by
  ext <;> simp <;> grind

theorem smul_ofScalar (s t : R) : smul s (ofScalar t) = ofScalar (s * t) := by
  ext <;> simp <;> grind

theorem smul_smul (s t : R) (x : Oct R) : smul s (smul t x) = smul (s * t) x := by
  ext <;> simp <;> grind

theorem one_smul (x : Oct R) : smul (1 : R) x = x := by
  ext <;> simp <;> grind

end CommRingSection

section FieldSection
variable {F : Type u} [Field F]

/-- Exact multiplicative inverse in `𝕆(F)`: `x⁻¹ = conj(x) / N(x)`. -/
def inv (x : Oct F) : Oct F :=
  smul x.normSq⁻¹ x.conj

theorem mul_inv_of_normSq_ne_zero {x : Oct F} (hn : x.normSq ≠ 0) :
    x * x.inv = 1 := by
  unfold inv
  rw [smul_mul_right, mul_conj, smul_ofScalar]
  have h1 : x.normSq * x.normSq⁻¹ = 1 := Field.mul_inv_cancel hn
  ext <;> simp <;> grind

theorem inv_mul_of_normSq_ne_zero {x : Oct F} (hn : x.normSq ≠ 0) :
    x.inv * x = 1 := by
  unfold inv
  rw [smul_mul_left, conj_mul_self, smul_ofScalar]
  have h1 : x.normSq * x.normSq⁻¹ = 1 := Field.mul_inv_cancel hn
  ext <;> simp <;> grind

/-- Alternative left-inverse cancellation: `x⁻¹ * (x * y) = y` whenever `N(x) ≠ 0`. -/
theorem inv_mul_cancel_left_of_normSq_ne_zero {x : Oct F} (hn : x.normSq ≠ 0) (y : Oct F) :
    x.inv * (x * y) = y := by
  unfold inv
  rw [smul_mul_left, conj_mul_left_cancel, smul_smul]
  have h1 : x.normSq⁻¹ * x.normSq = 1 := by
    have := Field.mul_inv_cancel hn; grind
  rw [h1, one_smul]

/-- Alternative right-inverse cancellation: `(y * x) * x⁻¹ = y` whenever `N(x) ≠ 0`. -/
theorem inv_mul_cancel_right_of_normSq_ne_zero {x : Oct F} (hn : x.normSq ≠ 0) (y : Oct F) :
    (y * x) * x.inv = y := by
  unfold inv
  rw [smul_mul_right, conj_mul_right_cancel, smul_smul]
  have h1 : x.normSq⁻¹ * x.normSq = 1 := by
    have := Field.mul_inv_cancel hn; grind
  rw [h1, one_smul]

end FieldSection

-- Concrete Integer & Rational Division Algebra Theorems
theorem not_assoc_int : ((e1 : Oct Int) * e2) * e4 ≠ e1 * (e2 * e4) :=
  not_assoc_of_two_ne_zero (by omega)

theorem not_assoc_ratQ : ((e1 : Oct RatQ) * e2) * e4 ≠ e1 * (e2 * e4) :=
  not_assoc_of_two_ne_zero RatQ.two_ne_zero

theorem not_comm_int : (e1 : Oct Int) * e2 ≠ e2 * e1 :=
  not_comm_of_two_ne_zero (by omega)

theorem not_comm_ratQ : (e1 : Oct RatQ) * e2 ≠ e2 * e1 :=
  not_comm_of_two_ne_zero RatQ.two_ne_zero

theorem normSq_eq_zero_iff_int (x : Oct Int) : x.normSq = 0 ↔ x = 0 := by
  unfold normSq
  have hlo : 0 ≤ x.lo.normSq := by
    unfold Quat.normSq
    have h1 := int_mul_self_nonneg x.lo.r
    have h2 := int_mul_self_nonneg x.lo.i
    have h3 := int_mul_self_nonneg x.lo.j
    have h4 := int_mul_self_nonneg x.lo.k
    omega
  have hhi : 0 ≤ x.hi.normSq := by
    unfold Quat.normSq
    have h1 := int_mul_self_nonneg x.hi.r
    have h2 := int_mul_self_nonneg x.hi.i
    have h3 := int_mul_self_nonneg x.hi.j
    have h4 := int_mul_self_nonneg x.hi.k
    omega
  constructor
  · intro h
    have hlo0 : x.lo = 0 := (Quat.normSq_eq_zero_iff_int x.lo).mp (by omega)
    have hhi0 : x.hi = 0 := (Quat.normSq_eq_zero_iff_int x.hi).mp (by omega)
    ext <;> simp [hlo0, hhi0]
  · intro h
    subst h
    rfl

theorem no_zero_divisors_int (x y : Oct Int) (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : (x * y).normSq = 0 := by rw [h]; rfl
  rw [normSq_mul] at hn
  rcases Int.mul_eq_zero.mp hn with hx | hy
  · exact Or.inl ((normSq_eq_zero_iff_int x).mp hx)
  · exact Or.inr ((normSq_eq_zero_iff_int y).mp hy)

theorem normSq_nonneg_ratQ (x : Oct RatQ) : RatQ.nonneg x.normSq :=
  RatQ.add_nonneg (Quat.normSq_nonneg_ratQ x.lo) (Quat.normSq_nonneg_ratQ x.hi)

theorem normSq_eq_zero_iff_ratQ (x : Oct RatQ) : x.normSq = 0 ↔ x = 0 := by
  unfold normSq
  constructor
  · intro h
    have ⟨hlo, hhi⟩ := RatQ.add_eq_zero_of_nonneg
      (Quat.normSq_nonneg_ratQ x.lo) (Quat.normSq_nonneg_ratQ x.hi) h
    have hlo0 : x.lo = 0 := (Quat.normSq_eq_zero_iff_ratQ x.lo).mp hlo
    have hhi0 : x.hi = 0 := (Quat.normSq_eq_zero_iff_ratQ x.hi).mp hhi
    ext <;> simp [hlo0, hhi0]
  · intro h
    subst h
    change Quat.normSq (0 : Quat RatQ) + Quat.normSq (0 : Quat RatQ) = 0
    unfold Quat.normSq
    simp
    grind

theorem no_zero_divisors_ratQ (x y : Oct RatQ) (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : (x * y).normSq = 0 := by
    rw [h]; exact (normSq_eq_zero_iff_ratQ 0).mpr rfl
  rw [normSq_mul] at hn
  rcases (RatQ.mul_eq_zero_iff x.normSq y.normSq).mp hn with hx | hy
  · exact Or.inl ((normSq_eq_zero_iff_ratQ x).mp hx)
  · exact Or.inr ((normSq_eq_zero_iff_ratQ y).mp hy)

/-- Theorem 3.7: Every nonzero rational octonion has an exact two-sided inverse
    and satisfies left/right alternative division cancellation. -/
theorem mul_inv_ratQ {x : Oct RatQ} (hx : x ≠ 0) : x * x.inv = 1 :=
  mul_inv_of_normSq_ne_zero (fun hn => hx ((normSq_eq_zero_iff_ratQ x).mp hn))

theorem inv_mul_ratQ {x : Oct RatQ} (hx : x ≠ 0) : x.inv * x = 1 :=
  inv_mul_of_normSq_ne_zero (fun hn => hx ((normSq_eq_zero_iff_ratQ x).mp hn))

theorem inv_mul_cancel_left_ratQ {x : Oct RatQ} (hx : x ≠ 0) (y : Oct RatQ) :
    x.inv * (x * y) = y :=
  inv_mul_cancel_left_of_normSq_ne_zero (fun hn => hx ((normSq_eq_zero_iff_ratQ x).mp hn)) y

theorem inv_mul_cancel_right_ratQ {x : Oct RatQ} (hx : x ≠ 0) (y : Oct RatQ) :
    (y * x) * x.inv = y :=
  inv_mul_cancel_right_of_normSq_ne_zero (fun hn => hx ((normSq_eq_zero_iff_ratQ x).mp hn)) y

end Oct

/-- Standalone Degen 8-Square Polynomial Identity over any commutative ring `R`. -/
theorem degen_eight_square_identity {R : Type u} [CommRing R]
    (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : R) :
    let p : Oct R := Oct.of8 a0 a1 a2 a3 a4 a5 a6 a7
    let q : Oct R := Oct.of8 b0 b1 b2 b3 b4 b5 b6 b7
    let pq := p * q
    (pq.lo.r * pq.lo.r + pq.lo.i * pq.lo.i + pq.lo.j * pq.lo.j + pq.lo.k * pq.lo.k) +
    (pq.hi.r * pq.hi.r + pq.hi.i * pq.hi.i + pq.hi.j * pq.hi.j + pq.hi.k * pq.hi.k) =
    ((a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) + (a4 * a4 + a5 * a5 + a6 * a6 + a7 * a7)) *
    ((b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3) + (b4 * b4 + b5 * b5 + b6 * b6 + b7 * b7)) :=
  Oct.normSq_mul (Oct.of8 a0 a1 a2 a3 a4 a5 a6 a7) (Oct.of8 b0 b1 b2 b3 b4 b5 b6 b7)

-- ============================================================================
-- Part 4: Negative Control — 16-Dimensional Cayley-Dickson Sedenions `Sed` (𝕊)
-- ============================================================================

/-- 16-dimensional Cayley-Dickson Sedenion `𝕊(R) = 𝕆(R) ⊕ 𝕆(R)·ℓ'`. -/
@[ext]
structure Sed (R : Type u) where
  lo : Oct R
  hi : Oct R
deriving DecidableEq

namespace Sed

section CommRingSection
variable {R : Type u} [CommRing R]

def zero : Sed R := ⟨0, 0⟩

def mul (x y : Sed R) : Sed R :=
  ⟨x.lo * y.lo - y.hi.conj * x.hi, y.hi * x.lo + x.hi * y.lo.conj⟩

def normSq (x : Sed R) : R :=
  x.lo.normSq + x.hi.normSq

instance : Zero (Sed R) := ⟨zero⟩
instance : Mul (Sed R) := ⟨mul⟩

end CommRingSection

/-- Explicit nonzero sedenion zero-divisor pair `(e3 + e10)` and `(e6 - e15)`. -/
def zdLeft : Sed Int := ⟨Oct.e3, Oct.e2⟩
def zdRight : Sed Int := ⟨Oct.e6, -Oct.e7⟩

/-- Negative Control 4.1: Sedenions have nonzero zero divisors (`zdLeft * zdRight = 0`),
    violating norm multiplicativity (`N(xy) = 0 ≠ 4 = N(x)N(y)`) and showing why
    Hurwitz's normed division algebra classification terminates at dimension 8 (`𝕆`). -/
theorem neg_sedenion_zero_divisor :
    zdLeft ≠ 0 ∧ zdRight ≠ 0 ∧ zdLeft * zdRight = 0 ∧
    (zdLeft * zdRight).normSq ≠ zdLeft.normSq * zdRight.normSq := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Negative Control 4.2: Sedenion multiplication is NOT alternative:
    `zdLeft * (zdLeft * zdRight) ≠ (zdLeft * zdLeft) * zdRight`. -/
theorem neg_sedenion_not_alternative :
    zdLeft * (zdLeft * zdRight) ≠ (zdLeft * zdLeft) * zdRight := by
  decide

end Sed

-- ============================================================================
-- Part 5: Master Soundness Theorem & Zero-Trust Axiom Audit
-- ============================================================================

/-- Master Soundness Theorem: Complete zero-trust formalization of Quaternions `ℍ`
    and Octonions `𝕆` as normed division algebras over exact commutative rings,
    exact integers `Int`, and exact rationals `RatQ`, together with the 16D sedenion
    Hurwitz boundary negative controls. -/
theorem quat_oct_normed_division_algebra_master_sound :
    -- (1) Quaternions: associative, non-commutative, Euler 4-square norm, RatQ division algebra
    (∀ (p q r : Quat RatQ), (p * q) * r = p * (q * r)) ∧
    (∃ p q : Quat RatQ, p * q ≠ q * p) ∧
    (∀ (p q : Quat RatQ), (p * q).normSq = p.normSq * q.normSq) ∧
    (∀ (p q : Quat Int), (p * q).normSq = p.normSq * q.normSq) ∧
    (∀ (q : Quat RatQ), q ≠ 0 → q * q.inv = 1 ∧ q.inv * q = 1) ∧
    (∀ (p q : Quat RatQ), p * q = 0 → p = 0 ∨ q = 0) ∧
    -- (2) Octonions: non-associative, alternative, Degen 8-square norm, RatQ division algebra
    (∃ x y z : Oct RatQ, (x * y) * z ≠ x * (y * z)) ∧
    (∀ (x y : Oct RatQ), x * (x * y) = (x * x) * y ∧ (y * x) * x = y * (x * x) ∧
      (x * y) * x = x * (y * x)) ∧
    (∀ (x y : Oct RatQ), (x * y).normSq = x.normSq * y.normSq) ∧
    (∀ (x y : Oct Int), (x * y).normSq = x.normSq * y.normSq) ∧
    (∀ (x : Oct RatQ), x ≠ 0 →
      x * x.inv = 1 ∧ x.inv * x = 1 ∧
      (∀ y : Oct RatQ, x.inv * (x * y) = y ∧ (y * x) * x.inv = y)) ∧
    (∀ (x y : Oct RatQ), x * y = 0 → x = 0 ∨ y = 0) ∧
    -- (3) Negative Control: 16D Sedenions fail zero-divisor freedom, norm multiplicativity, & alternativity
    (Sed.zdLeft ≠ 0 ∧ Sed.zdRight ≠ 0 ∧ Sed.zdLeft * Sed.zdRight = 0 ∧
      (Sed.zdLeft * Sed.zdRight).normSq ≠ Sed.zdLeft.normSq * Sed.zdRight.normSq ∧
      Sed.zdLeft * (Sed.zdLeft * Sed.zdRight) ≠ (Sed.zdLeft * Sed.zdLeft) * Sed.zdRight) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Quat.mul_assoc
  · exact Quat.exists_noncomm_of_two_ne_zero RatQ.two_ne_zero
  · exact Quat.normSq_mul
  · exact Quat.normSq_mul
  · intro q hq; exact ⟨Quat.mul_inv_ratQ hq, Quat.inv_mul_ratQ hq⟩
  · exact Quat.no_zero_divisors_ratQ
  · exact Oct.exists_nonassoc_of_two_ne_zero RatQ.two_ne_zero
  · intro x y; exact ⟨Oct.left_alternative x y, Oct.right_alternative x y, Oct.flexible x y⟩
  · exact Oct.normSq_mul
  · exact Oct.normSq_mul
  · intro x hx
    refine ⟨Oct.mul_inv_ratQ hx, Oct.inv_mul_ratQ hx, fun y => ?_⟩
    exact ⟨Oct.inv_mul_cancel_left_ratQ hx y, Oct.inv_mul_cancel_right_ratQ hx y⟩
  · exact Oct.no_zero_divisors_ratQ
  · exact ⟨Sed.neg_sedenion_zero_divisor.1,
           Sed.neg_sedenion_zero_divisor.2.1,
           Sed.neg_sedenion_zero_divisor.2.2.1,
           Sed.neg_sedenion_zero_divisor.2.2.2,
           Sed.neg_sedenion_not_alternative⟩

end ZedVerify.QuatOctNormedDivAlgebraSound

#print axioms ZedVerify.QuatOctNormedDivAlgebraSound.quat_oct_normed_division_algebra_master_sound
