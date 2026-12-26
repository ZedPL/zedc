/-
  Wave w87 — Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w87_lean_09_octonion_moufang`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OctonionMoufangAlternativeIdentitySound.lean

  Octonion 8D Cayley-Dickson Alternativity, Moufang Identities & Norm Multiplicativity
  `|xy| = |x||y|` Soundness:
    1. Generic Cayley-Dickson Doubling Tower (`CD α`, `StarRing α`) over any
       commutative ring `[Lean.Grind.CommRing R]`:
       uniformly constructs 2D Complex (`Complex R`), 4D Quaternions (`Quat R`),
       8D Octonions (`Oct R`), and 16D Sedenions (`Sedenion R`) from a single
       Cayley-Dickson multiplication `(a, b)(c, d) = (ac - d* b, da + b c*)`
       and conjugation `(a, b)* = (a*, -b)`.
    2. Level-1 (`Complex R`) & Level-2 (`Quat R`) Soundness:
       - `Complex R`: commutativity, associativity, conjugation involution &
         homomorphism, Brahmagupta-Fibonacci 2-square norm multiplicativity.
       - `Quat R`: full associativity, conjugation anti-involution `(xy)* = y* x*`,
         central scalar embedding, quadratic norm identity `x * x* = N(x) · 1`,
         Euler 4-square norm multiplicativity `N(xy) = N(x) N(y)`, and cyclic
         real-part symmetry `Re(xy) = Re(yx)` & `Re((xy)z) = Re(x(yz))`.
    3. Level-3 (`Oct R` — 8D Octonions) Core Algebra, Conjugation & Inner Product:
       - Explicit 8-component bridge (`Oct.mk8`, `c0..c7`, `Oct.ext8`).
       - Additive abelian group, distributivity, multiplicative identity, scalar
         linearity, conjugation involution & anti-multiplicativity `(xy)* = y* x*`.
       - Norm-squared `normSq x = ∑_{i=0}^7 c_i(x)^2`, quadratic identity
         `x * x - (2 * c0 x) • x + ofScalar (normSq x) = 0`, polarized inner
         product `dot x y`, anticommutator formula, and cyclic/associative
         real-part invariance `c0 (x * y) = c0 (y * x)` &
         `c0 ((x * y) * z) = c0 (x * (y * z))`.
    4. Octonion Alternativity & Full Associator Antisymmetry:
       - Left alternativity `x * (x * y) = (x * x) * y`,
         Right alternativity `(y * x) * x = y * (x * x)`,
         Flexible identity `(x * y) * x = x * (y * x)`.
       - Conjugate braiding / division-cancellation identities
         `x* * (x * y) = N(x) • y`, `x * (x* * y) = N(x) • y`,
         `(y * x) * x* = N(x) • y`, `(y * x*) * x = N(x) • y`.
       - Full antisymmetry & cyclic invariance of the associator
         `[x, y, z] = (x * y) * z - x * (y * z)`.
       - Pure-imaginary & orthogonality properties of the associator
         (`c0 [x, y, z] = 0`, `dot x [x, y, z] = 0`) and Teichmüller identity.
    5. All Four Moufang Identities Soundness:
       - Left Moufang (M1): `z * (x * (z * y)) = ((z * x) * z) * y`
       - Right Moufang (M2): `((x * z) * y) * z = x * (z * (y * z))`
       - Middle Moufang (M3): `(z * x) * (y * z) = (z * (x * y)) * z`
       - Symmetric Middle Moufang (M4): `(z * x) * (y * z) = z * ((x * y) * z)`
    6. Norm Multiplicativity (`|xy|^2 = |x|^2 |y|^2`), Degen's 8-Square Identity,
       Exact Division Inverse & Zero-Divisor Freedom:
       - Universal Cayley-Dickson norm multiplicativity `normSq (x * y) = normSq x * normSq y`.
       - Explicit 8-variable Degen 8-square polynomial identity over any `CommRing R`.
       - Exact multiplicative inverse soundness whenever `normSq x * invN = 1`.
       - Integral zero-divisor freedom over `Int`: `x * y = 0 → x = 0 ∨ y = 0`.
    7. Fano Plane Octonion Basis Table (`e0..e7 : Oct Int`):
       - Unit norms, imaginary squares `e_k^2 = -e0`, and all 7 associative
         Fano-plane quaternion triples.
    8. Master Soundness Theorem (`octonion_moufang_alternative_identity_master_soundness`).
    9. Five Concrete Negative-Control Counterexample / Refutation Theorems:
       (1) Octonion non-commutativity (`e1 * e2 ≠ e2 * e1`).
       (2) Octonion non-associativity (`(e1 * e2) * e4 ≠ e1 * (e2 * e4)`).
       (3) 16D Sedenion explicit zero divisors (`x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0`).
       (4) 16D Sedenion norm multiplicativity failure (`N(x * y) ≠ N(x) * N(y)`).
       (5) 16D Sedenion alternativity & Left Moufang failure (sharp Hurwitz 8D barrier).
   10. Kernel `#print axioms` audit.

  Zero external dependencies (pure Lean 4 `Init` only).
  Zero trust assumptions: zero `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `extern`, `partial`, `native_decide`.
  Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.OctonionMoufangAlternativeIdentitySound

open Lean.Grind

/-! ============================================================================
    SECTION 1: GENERIC CAYLEY-DICKSON DOUBLING TOWER (`CD α`)
    ============================================================================ -/

/-- Generic Cayley-Dickson doubled pair `(re, im)`. -/
structure CD (α : Type) where
  re : α
  im : α
deriving DecidableEq, Repr

/-- Minimal involutive ring operations supporting recursive Cayley-Dickson doubling. -/
class StarRing (α : Type) where
  zero : α
  one : α
  add : α → α → α
  sub : α → α → α
  neg : α → α
  mul : α → α → α
  conj : α → α

instance {R : Type} [CommRing R] : StarRing R where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  neg := (- ·)
  mul := (· * ·)
  conj := id

/-- Cayley-Dickson doubling step:
    `(a, b) * (c, d) = (a * c - conj d * b, d * a + b * conj c)`
    `conj (a, b) = (conj a, -b)`. -/
instance {α : Type} [StarRing α] : StarRing (CD α) where
  zero := ⟨StarRing.zero, StarRing.zero⟩
  one := ⟨StarRing.one, StarRing.zero⟩
  add x y := ⟨StarRing.add x.re y.re, StarRing.add x.im y.im⟩
  sub x y := ⟨StarRing.sub x.re y.re, StarRing.sub x.im y.im⟩
  neg x := ⟨StarRing.neg x.re, StarRing.neg x.im⟩
  mul x y :=
    ⟨StarRing.sub (StarRing.mul x.re y.re) (StarRing.mul (StarRing.conj y.im) x.im),
     StarRing.add (StarRing.mul y.im x.re) (StarRing.mul x.im (StarRing.conj y.re))⟩
  conj x := ⟨StarRing.conj x.re, StarRing.neg x.im⟩

/-- Level 1 (2D): Complex numbers `CD R`. -/
abbrev Complex (R : Type) := CD R

/-- Level 2 (4D): Hamilton Quaternions `CD (Complex R)`. -/
abbrev Quat (R : Type) := CD (Complex R)

/-- Level 3 (8D): Cayley-Graves Octonions `CD (Quat R)`. -/
abbrev Oct (R : Type) := CD (Quat R)

/-- Level 4 (16D): Sedenions `CD (Oct R)` (used for negative-control boundary refutations). -/
abbrev Sedenion (R : Type) := CD (Oct R)

/-- Notation wrappers for `CD α` so algebraic expressions read cleanly. -/
instance {α : Type} [StarRing α] : Zero (CD α) := ⟨StarRing.zero⟩
instance {α : Type} [StarRing α] : One (CD α) := ⟨StarRing.one⟩
instance {α : Type} [StarRing α] : Add (CD α) := ⟨StarRing.add⟩
instance {α : Type} [StarRing α] : Sub (CD α) := ⟨StarRing.sub⟩
instance {α : Type} [StarRing α] : Neg (CD α) := ⟨StarRing.neg⟩
instance {α : Type} [StarRing α] : Mul (CD α) := ⟨StarRing.mul⟩

/-- Conjugate alias for any `StarRing`. -/
@[inline] def star {α : Type} [StarRing α] (x : α) : α := StarRing.conj x

/-- Extensionality for Cayley-Dickson pairs. -/
@[ext] theorem CD.ext {α : Type} {x y : CD α} (hre : x.re = y.re) (him : x.im = y.im) :
    x = y := by
  cases x; cases y; cases hre; cases him; rfl

/-- Clean unfolding lemmas for `CD α` that preserve base-ring `CommRing R` operators intact. -/
theorem cd_zero_re {α : Type} [StarRing α] : (0 : CD α).re = StarRing.zero := rfl
theorem cd_zero_im {α : Type} [StarRing α] : (0 : CD α).im = StarRing.zero := rfl
theorem cd_one_re {α : Type} [StarRing α] : (1 : CD α).re = StarRing.one := rfl
theorem cd_one_im {α : Type} [StarRing α] : (1 : CD α).im = StarRing.zero := rfl
theorem cd_add_re {α : Type} [StarRing α] (x y : CD α) : (x + y).re = StarRing.add x.re y.re := rfl
theorem cd_add_im {α : Type} [StarRing α] (x y : CD α) : (x + y).im = StarRing.add x.im y.im := rfl
theorem cd_sub_re {α : Type} [StarRing α] (x y : CD α) : (x - y).re = StarRing.sub x.re y.re := rfl
theorem cd_sub_im {α : Type} [StarRing α] (x y : CD α) : (x - y).im = StarRing.sub x.im y.im := rfl
theorem cd_neg_re {α : Type} [StarRing α] (x : CD α) : (-x).re = StarRing.neg x.re := rfl
theorem cd_neg_im {α : Type} [StarRing α] (x : CD α) : (-x).im = StarRing.neg x.im := rfl
theorem cd_mul_re {α : Type} [StarRing α] (x y : CD α) :
    (x * y).re = StarRing.sub (StarRing.mul x.re y.re) (StarRing.mul (StarRing.conj y.im) x.im) := rfl
theorem cd_mul_im {α : Type} [StarRing α] (x y : CD α) :
    (x * y).im = StarRing.add (StarRing.mul y.im x.re) (StarRing.mul x.im (StarRing.conj y.re)) := rfl
theorem cd_star_re {α : Type} [StarRing α] (x : CD α) : (star x).re = StarRing.conj x.re := rfl
theorem cd_star_im {α : Type} [StarRing α] (x : CD α) : (star x).im = StarRing.neg x.im := rfl

theorem sr_cd_zero {α : Type} [StarRing α] :
    (StarRing.zero : CD α) = ⟨StarRing.zero, StarRing.zero⟩ := rfl
theorem sr_cd_one {α : Type} [StarRing α] :
    (StarRing.one : CD α) = ⟨StarRing.one, StarRing.zero⟩ := rfl
theorem sr_cd_add {α : Type} [StarRing α] (x y : CD α) :
    StarRing.add x y = ⟨StarRing.add x.re y.re, StarRing.add x.im y.im⟩ := rfl
theorem sr_cd_sub {α : Type} [StarRing α] (x y : CD α) :
    StarRing.sub x y = ⟨StarRing.sub x.re y.re, StarRing.sub x.im y.im⟩ := rfl
theorem sr_cd_neg {α : Type} [StarRing α] (x : CD α) :
    StarRing.neg x = ⟨StarRing.neg x.re, StarRing.neg x.im⟩ := rfl
theorem sr_cd_mul {α : Type} [StarRing α] (x y : CD α) :
    StarRing.mul x y =
      ⟨StarRing.sub (StarRing.mul x.re y.re) (StarRing.mul (StarRing.conj y.im) x.im),
       StarRing.add (StarRing.mul y.im x.re) (StarRing.mul x.im (StarRing.conj y.re))⟩ := rfl
theorem sr_cd_conj {α : Type} [StarRing α] (x : CD α) :
    StarRing.conj x = ⟨StarRing.conj x.re, StarRing.neg x.im⟩ := rfl

theorem sr_ring_zero {R : Type} [CommRing R] : (StarRing.zero : R) = 0 := rfl
theorem sr_ring_one {R : Type} [CommRing R] : (StarRing.one : R) = 1 := rfl
theorem sr_ring_add {R : Type} [CommRing R] (a b : R) : StarRing.add a b = a + b := rfl
theorem sr_ring_sub {R : Type} [CommRing R] (a b : R) : StarRing.sub a b = a - b := rfl
theorem sr_ring_neg {R : Type} [CommRing R] (a : R) : StarRing.neg a = -a := rfl
theorem sr_ring_mul {R : Type} [CommRing R] (a b : R) : StarRing.mul a b = a * b := rfl
theorem sr_ring_conj {R : Type} [CommRing R] (a : R) : StarRing.conj a = a := rfl

/-- Macro to normalize Cayley-Dickson component equations down to `CommRing R` polynomials. -/
macro "cd_simp" : tactic =>
  `(tactic| simp only [cd_zero_re, cd_zero_im, cd_one_re, cd_one_im,
    cd_add_re, cd_add_im, cd_sub_re, cd_sub_im, cd_neg_re, cd_neg_im,
    cd_mul_re, cd_mul_im, cd_star_re, cd_star_im,
    sr_cd_zero, sr_cd_one, sr_cd_add, sr_cd_sub, sr_cd_neg, sr_cd_mul, sr_cd_conj,
    sr_ring_zero, sr_ring_one, sr_ring_add, sr_ring_sub, sr_ring_neg, sr_ring_mul, sr_ring_conj])

/-! ============================================================================
    SECTION 2: LEVEL 1 (`Complex R`) & LEVEL 2 (`Quat R`) SOUNDNESS
    ============================================================================ -/

namespace Complex

/-- Scalar embedding `R → Complex R`. -/
def ofScalar {R : Type} [CommRing R] (r : R) : Complex R := ⟨r, 0⟩

/-- Squared Euclidean norm `a^2 + b^2` on `Complex R`. -/
def normSq {R : Type} [CommRing R] (z : Complex R) : R :=
  z.re * z.re + z.im * z.im

theorem mul_comm {R : Type} [CommRing R] (z w : Complex R) : z * w = w * z := by
  rcases z with ⟨z0, z1⟩; rcases w with ⟨w0, w1⟩
  apply CD.ext <;> cd_simp <;> grind

theorem mul_assoc {R : Type} [CommRing R] (u v w : Complex R) : (u * v) * w = u * (v * w) := by
  rcases u with ⟨u0, u1⟩; rcases v with ⟨v0, v1⟩; rcases w with ⟨w0, w1⟩
  apply CD.ext <;> cd_simp <;> grind

theorem conj_conj {R : Type} [CommRing R] (z : Complex R) : star (star z) = z := by
  rcases z with ⟨z0, z1⟩
  apply CD.ext <;> cd_simp <;> grind

theorem conj_mul {R : Type} [CommRing R] (z w : Complex R) :
    star (z * w) = star w * star z := by
  rcases z with ⟨z0, z1⟩; rcases w with ⟨w0, w1⟩
  apply CD.ext <;> cd_simp <;> grind

theorem mul_conj {R : Type} [CommRing R] (z : Complex R) :
    z * star z = ofScalar (normSq z) := by
  rcases z with ⟨z0, z1⟩
  apply CD.ext <;> simp only [ofScalar, normSq] <;> cd_simp <;> grind

/-- Brahmagupta-Fibonacci 2-square identity: `N(z * w) = N(z) * N(w)`. -/
theorem normSq_mul {R : Type} [CommRing R] (z w : Complex R) :
    normSq (z * w) = normSq z * normSq w := by
  rcases z with ⟨z0, z1⟩; rcases w with ⟨w0, w1⟩
  simp only [normSq]; cd_simp; grind

end Complex

namespace Quat

/-- Explicit 4-component constructor for `Quat R`. -/
def mk4 {R : Type} (a b c d : R) : Quat R := ⟨⟨a, b⟩, ⟨c, d⟩⟩

/-- Real scalar part `c0` of a quaternion. -/
def c0 {R : Type} (q : Quat R) : R := q.re.re

/-- Scalar embedding `R → Quat R`. -/
def ofScalar {R : Type} [CommRing R] (r : R) : Quat R := mk4 r 0 0 0

/-- Scalar multiplication `R → Quat R → Quat R`. -/
def smul {R : Type} [CommRing R] (r : R) (q : Quat R) : Quat R :=
  mk4 (r * q.re.re) (r * q.re.im) (r * q.im.re) (r * q.im.im)

/-- Squared Euclidean norm `a^2 + b^2 + c^2 + d^2` on `Quat R`. -/
def normSq {R : Type} [CommRing R] (q : Quat R) : R :=
  Complex.normSq q.re + Complex.normSq q.im

theorem add_assoc {R : Type} [CommRing R] (x y z : Quat R) : (x + y) + z = x + (y + z) := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  rcases z with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
  apply CD.ext <;> apply CD.ext <;> cd_simp <;> grind

theorem add_comm {R : Type} [CommRing R] (x y : Quat R) : x + y = y + x := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  apply CD.ext <;> apply CD.ext <;> cd_simp <;> grind

theorem mul_assoc {R : Type} [CommRing R] (x y z : Quat R) : (x * y) * z = x * (y * z) := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  rcases z with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
  apply CD.ext <;> apply CD.ext <;> cd_simp <;> grind

theorem left_distrib {R : Type} [CommRing R] (x y z : Quat R) :
    x * (y + z) = x * y + x * z := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  rcases z with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
  apply CD.ext <;> apply CD.ext <;> cd_simp <;> grind

theorem right_distrib {R : Type} [CommRing R] (x y z : Quat R) :
    (x + y) * z = x * z + y * z := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  rcases z with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
  apply CD.ext <;> apply CD.ext <;> cd_simp <;> grind

theorem left_sub_distrib {R : Type} [CommRing R] (x y z : Quat R) :
    x * (y - z) = x * y - x * z := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  rcases z with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
  apply CD.ext <;> apply CD.ext <;> cd_simp <;> grind

theorem right_sub_distrib {R : Type} [CommRing R] (x y z : Quat R) :
    (x - y) * z = x * z - y * z := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  rcases z with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
  apply CD.ext <;> apply CD.ext <;> cd_simp <;> grind

theorem conj_conj {R : Type} [CommRing R] (x : Quat R) : star (star x) = x := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  apply CD.ext <;> apply CD.ext <;> cd_simp <;> grind

theorem conj_add {R : Type} [CommRing R] (x y : Quat R) :
    star (x + y) = star x + star y := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  apply CD.ext <;> apply CD.ext <;> cd_simp <;> grind

theorem conj_sub {R : Type} [CommRing R] (x y : Quat R) :
    star (x - y) = star x - star y := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  apply CD.ext <;> apply CD.ext <;> cd_simp <;> grind

theorem conj_mul {R : Type} [CommRing R] (x y : Quat R) :
    star (x * y) = star y * star x := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  apply CD.ext <;> apply CD.ext <;> cd_simp <;> grind

theorem mul_conj {R : Type} [CommRing R] (x : Quat R) :
    x * star x = ofScalar (normSq x) := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  apply CD.ext <;> apply CD.ext <;> simp only [ofScalar, mk4, normSq, Complex.normSq] <;>
    cd_simp <;> grind

theorem conj_mul_self {R : Type} [CommRing R] (x : Quat R) :
    star x * x = ofScalar (normSq x) := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  apply CD.ext <;> apply CD.ext <;> simp only [ofScalar, mk4, normSq, Complex.normSq] <;>
    cd_simp <;> grind

theorem normSq_conj {R : Type} [CommRing R] (x : Quat R) : normSq (star x) = normSq x := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  simp only [normSq, Complex.normSq]; cd_simp; grind

/-- Euler's 4-square identity: `normSq (x * y) = normSq x * normSq y`. -/
theorem normSq_mul {R : Type} [CommRing R] (x y : Quat R) :
    normSq (x * y) = normSq x * normSq y := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  simp only [normSq, Complex.normSq]; cd_simp; grind

theorem normSq_add {R : Type} [CommRing R] (x y : Quat R) :
    normSq (x + y) = normSq x + normSq y + 2 * c0 (x * star y) := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  simp only [normSq, Complex.normSq, c0]; cd_simp; grind

theorem normSq_sub {R : Type} [CommRing R] (x y : Quat R) :
    normSq (x - y) = normSq x + normSq y - 2 * c0 (x * star y) := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  simp only [normSq, Complex.normSq, c0]; cd_simp; grind

theorem c0_add {R : Type} [CommRing R] (x y : Quat R) : c0 (x + y) = c0 x + c0 y := rfl
theorem c0_sub {R : Type} [CommRing R] (x y : Quat R) : c0 (x - y) = c0 x - c0 y := rfl

theorem c0_mul_comm {R : Type} [CommRing R] (x y : Quat R) : c0 (x * y) = c0 (y * x) := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  simp only [c0]; cd_simp; grind

theorem c0_mul_conj_symm {R : Type} [CommRing R] (x y : Quat R) :
    c0 (x * star y) = c0 (y * star x) := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  simp only [c0]; cd_simp; grind

end Quat

/-! ============================================================================
    SECTION 3: LEVEL 3 (`Oct R` — 8D OCTONIONS) CORE ALGEBRA & CONJUGATION
    ============================================================================ -/

namespace Oct

/-- Explicit 8-component constructor for `Oct R`. -/
def mk8 {R : Type} (x0 x1 x2 x3 x4 x5 x6 x7 : R) : Oct R :=
  ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩

/-- Coordinate projections `c0..c7 : Oct R → R`. -/
@[inline] def c0 {R : Type} (x : Oct R) : R := x.re.re.re
@[inline] def c1 {R : Type} (x : Oct R) : R := x.re.re.im
@[inline] def c2 {R : Type} (x : Oct R) : R := x.re.im.re
@[inline] def c3 {R : Type} (x : Oct R) : R := x.re.im.im
@[inline] def c4 {R : Type} (x : Oct R) : R := x.im.re.re
@[inline] def c5 {R : Type} (x : Oct R) : R := x.im.re.im
@[inline] def c6 {R : Type} (x : Oct R) : R := x.im.im.re
@[inline] def c7 {R : Type} (x : Oct R) : R := x.im.im.im

/-- 8-component extensionality for `Oct R`. -/
theorem ext8 {R : Type} {x y : Oct R}
    (h0 : c0 x = c0 y) (h1 : c1 x = c1 y) (h2 : c2 x = c2 y) (h3 : c3 x = c3 y)
    (h4 : c4 x = c4 y) (h5 : c5 x = c5 y) (h6 : c6 x = c6 y) (h7 : c7 x = c7 y) :
    x = y := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  simp only [c0, c1, c2, c3, c4, c5, c6, c7] at h0 h1 h2 h3 h4 h5 h6 h7
  subst h0 h1 h2 h3 h4 h5 h6 h7
  rfl

/-- Scalar embedding `R → Oct R`. -/
def ofScalar {R : Type} [CommRing R] (r : R) : Oct R := mk8 r 0 0 0 0 0 0 0

/-- Scalar multiplication `R → Oct R → Oct R`. -/
def smul {R : Type} [CommRing R] (r : R) (x : Oct R) : Oct R :=
  mk8 (r * c0 x) (r * c1 x) (r * c2 x) (r * c3 x)
      (r * c4 x) (r * c5 x) (r * c6 x) (r * c7 x)

/-- Squared Euclidean norm `∑_{i=0}^7 c_i(x)^2` on `Oct R`. -/
def normSq {R : Type} [CommRing R] (x : Oct R) : R :=
  Quat.normSq x.re + Quat.normSq x.im

/-- Standard 8D Euclidean inner product `∑_{i=0}^7 c_i(x) * c_i(y)`. -/
def dot {R : Type} [CommRing R] (x y : Oct R) : R :=
  c0 x * c0 y + c1 x * c1 y + c2 x * c2 y + c3 x * c3 y +
  c4 x * c4 y + c5 x * c5 y + c6 x * c6 y + c7 x * c7 y

/-- Associator `[x, y, z] = (x * y) * z - x * (y * z)`. -/
def assoc {R : Type} [CommRing R] (x y z : Oct R) : Oct R :=
  (x * y) * z - x * (y * z)

/-- Commutator `[x, y] = x * y - y * x`. -/
def comm {R : Type} [CommRing R] (x y : Oct R) : Oct R :=
  x * y - y * x

/-! ### Core Additive, Multiplicative, Scalar & Conjugation Laws -/

theorem add_assoc {R : Type} [CommRing R] (x y z : Oct R) : (x + y) + z = x + (y + z) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  rcases z with ⟨⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩, ⟨⟨z4, z5⟩, ⟨z6, z7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem add_comm {R : Type} [CommRing R] (x y : Oct R) : x + y = y + x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem add_zero {R : Type} [CommRing R] (x : Oct R) : x + 0 = x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem zero_add {R : Type} [CommRing R] (x : Oct R) : 0 + x = x := by
  rw [add_comm, add_zero]

theorem sub_self {R : Type} [CommRing R] (x : Oct R) : x - x = 0 := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem sub_zero {R : Type} [CommRing R] (x : Oct R) : x - 0 = x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem sub_eq_zero {R : Type} [CommRing R] {x y : Oct R} (h : x - y = 0) : x = y := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  have h0 := congrArg c0 h; have h1 := congrArg c1 h
  have h2 := congrArg c2 h; have h3 := congrArg c3 h
  have h4 := congrArg c4 h; have h5 := congrArg c5 h
  have h6 := congrArg c6 h; have h7 := congrArg c7 h
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, cd_sub_re, cd_sub_im, cd_zero_re, cd_zero_im,
    sr_cd_sub, sr_cd_zero, sr_ring_sub, sr_ring_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> grind

theorem sub_eq_add_neg {R : Type} [CommRing R] (x y : Oct R) : x - y = x + (-y) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem neg_neg {R : Type} [CommRing R] (x : Oct R) : -(-x) = x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem add_neg_cancel {R : Type} [CommRing R] (x : Oct R) : x + (-x) = 0 := by
  rw [← sub_eq_add_neg, sub_self]

theorem neg_add_cancel {R : Type} [CommRing R] (x : Oct R) : (-x) + x = 0 := by
  rw [add_comm, add_neg_cancel]

theorem zero_mul {R : Type} [CommRing R] (x : Oct R) : (0 : Oct R) * x = 0 := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem mul_zero {R : Type} [CommRing R] (x : Oct R) : x * (0 : Oct R) = 0 := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem one_mul {R : Type} [CommRing R] (x : Oct R) : (1 : Oct R) * x = x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem mul_one {R : Type} [CommRing R] (x : Oct R) : x * (1 : Oct R) = x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem left_distrib {R : Type} [CommRing R] (x y z : Oct R) :
    x * (y + z) = x * y + x * z := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  rcases z with ⟨⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩, ⟨⟨z4, z5⟩, ⟨z6, z7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem right_distrib {R : Type} [CommRing R] (x y z : Oct R) :
    (x + y) * z = x * z + y * z := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  rcases z with ⟨⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩, ⟨⟨z4, z5⟩, ⟨z6, z7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem neg_mul {R : Type} [CommRing R] (x y : Oct R) : (-x) * y = -(x * y) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem mul_neg {R : Type} [CommRing R] (x y : Oct R) : x * (-y) = -(x * y) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem left_sub_distrib {R : Type} [CommRing R] (x y z : Oct R) :
    x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem right_sub_distrib {R : Type} [CommRing R] (x y z : Oct R) :
    (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem ofScalar_mul {R : Type} [CommRing R] (r : R) (x : Oct R) :
    ofScalar r * x = smul r x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, ofScalar, smul, mk8] <;>
    cd_simp <;> grind

theorem mul_ofScalar {R : Type} [CommRing R] (x : Oct R) (r : R) :
    x * ofScalar r = smul r x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, ofScalar, smul, mk8] <;>
    cd_simp <;> grind

theorem smul_mul_left {R : Type} [CommRing R] (r : R) (x y : Oct R) :
    smul r x * y = smul r (x * y) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, smul, mk8] <;> cd_simp <;> grind

theorem smul_mul_right {R : Type} [CommRing R] (r : R) (x y : Oct R) :
    x * smul r y = smul r (x * y) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, smul, mk8] <;> cd_simp <;> grind

theorem smul_smul {R : Type} [CommRing R] (r s : R) (x : Oct R) :
    smul r (smul s x) = smul (r * s) x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, smul, mk8] <;> grind

theorem smul_one {R : Type} [CommRing R] (x : Oct R) : smul (1 : R) x = x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, smul, mk8] <;> grind

theorem smul_zero_scalar {R : Type} [CommRing R] (x : Oct R) : smul (0 : R) x = 0 := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, smul, mk8] <;> cd_simp <;> grind

theorem smul_sub {R : Type} [CommRing R] (r : R) (x y : Oct R) :
    smul r (x - y) = smul r x - smul r y := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, smul, mk8] <;> cd_simp <;> grind

theorem smul_add {R : Type} [CommRing R] (r : R) (x y : Oct R) :
    smul r (x + y) = smul r x + smul r y := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, smul, mk8] <;> cd_simp <;> grind

theorem ofScalar_zero {R : Type} [CommRing R] : ofScalar (0 : R) = 0 := rfl
theorem ofScalar_one {R : Type} [CommRing R] : ofScalar (1 : R) = 1 := rfl

/-- Conjugation is an involution: `(x*)* = x`. -/
theorem conj_conj {R : Type} [CommRing R] (x : Oct R) : star (star x) = x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

/-- Conjugation is additive: `(x + y)* = x* + y*`. -/
theorem conj_add {R : Type} [CommRing R] (x y : Oct R) :
    star (x + y) = star x + star y := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

/-- Conjugation is an anti-homomorphism: `(x * y)* = y* * x*`. -/
theorem conj_mul {R : Type} [CommRing R] (x y : Oct R) :
    star (x * y) = star y * star x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

/-- Trace identity: `x + x* = ofScalar (2 * c0 x)`. -/
theorem add_conj {R : Type} [CommRing R] (x : Oct R) :
    x + star x = ofScalar (2 * c0 x) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, ofScalar, mk8] <;> cd_simp <;> grind

/-- Norm identity: `x * x* = ofScalar (normSq x)`. -/
theorem mul_conj {R : Type} [CommRing R] (x : Oct R) :
    x * star x = ofScalar (normSq x) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, ofScalar, mk8, normSq,
    Quat.normSq, Complex.normSq] <;> cd_simp <;> grind

/-- Norm identity (reversed): `x* * x = ofScalar (normSq x)`. -/
theorem conj_mul_self {R : Type} [CommRing R] (x : Oct R) :
    star x * x = ofScalar (normSq x) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, ofScalar, mk8, normSq,
    Quat.normSq, Complex.normSq] <;> cd_simp <;> grind

/-- Characteristic quadratic equation (Cayley-Hamilton for octonions):
    `x * x = smul (2 * c0 x) x - ofScalar (normSq x)`. -/
theorem sq_eq_trace_sub_norm {R : Type} [CommRing R] (x : Oct R) :
    x * x = smul (2 * c0 x) x - ofScalar (normSq x) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, smul, ofScalar, mk8, normSq,
    Quat.normSq, Complex.normSq] <;> cd_simp <;> grind

theorem normSq_conj {R : Type} [CommRing R] (x : Oct R) : normSq (star x) = normSq x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  simp only [normSq, Quat.normSq, Complex.normSq]; cd_simp; grind

theorem normSq_neg {R : Type} [CommRing R] (x : Oct R) : normSq (-x) = normSq x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  simp only [normSq, Quat.normSq, Complex.normSq]; cd_simp; grind

theorem normSq_smul {R : Type} [CommRing R] (r : R) (x : Oct R) :
    normSq (smul r x) = r * r * normSq x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  simp only [normSq, Quat.normSq, Complex.normSq, smul, mk8, c0, c1, c2, c3, c4, c5, c6, c7]
  grind

/-- Polarized norm expansion: `normSq (x + y) = normSq x + 2 * dot x y + normSq y`. -/
theorem normSq_add {R : Type} [CommRing R] (x y : Oct R) :
    normSq (x + y) = normSq x + 2 * dot x y + normSq y := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  simp only [normSq, Quat.normSq, Complex.normSq, dot, c0, c1, c2, c3, c4, c5, c6, c7]
  cd_simp; grind

/-- Inner product equals real part of `x * conj y`. -/
theorem dot_eq_c0_mul_conj {R : Type} [CommRing R] (x y : Oct R) :
    dot x y = c0 (x * star y) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  simp only [dot, c0, c1, c2, c3, c4, c5, c6, c7]; cd_simp; grind

/-- Inner product equals real part of `conj x * y`. -/
theorem dot_eq_c0_conj_mul {R : Type} [CommRing R] (x y : Oct R) :
    dot x y = c0 (star x * y) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  simp only [dot, c0, c1, c2, c3, c4, c5, c6, c7]; cd_simp; grind

/-- Anticommutator formula in 8D octonions:
    `x * y + y * x = smul (2 * c0 x) y + smul (2 * c0 y) x - ofScalar (2 * dot x y)`. -/
theorem mul_add_mul_comm {R : Type} [CommRing R] (x y : Oct R) :
    x * y + y * x =
      smul (2 * c0 x) y + smul (2 * c0 y) x - ofScalar (2 * dot x y) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, smul, ofScalar, mk8, dot] <;>
    cd_simp <;> grind

/-- Real-part commutativity: `c0 (x * y) = c0 (y * x)`. -/
theorem c0_mul_comm {R : Type} [CommRing R] (x y : Oct R) :
    c0 (x * y) = c0 (y * x) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  simp only [c0]; cd_simp; grind

theorem c0_sub {R : Type} [CommRing R] (x y : Oct R) : c0 (x - y) = c0 x - c0 y := rfl

/-- Real-part associativity: `c0 ((x * y) * z) = c0 (x * (y * z))`
    (proved structurally via `Quat` pairs without 24-variable expansion). -/
theorem c0_mul_assoc {R : Type} [CommRing R] (x y z : Oct R) :
    c0 ((x * y) * z) = c0 (x * (y * z)) := by
  rcases x with ⟨a1, a2⟩
  rcases y with ⟨b1, b2⟩
  rcases z with ⟨c1, c2⟩
  have hL : c0 ((({ re := a1, im := a2 } : Oct R) * { re := b1, im := b2 }) *
      { re := c1, im := c2 }) =
      Quat.c0 (((a1 * b1) - (star b2 * a2)) * c1) -
      Quat.c0 (star c2 * (b2 * a1 + a2 * star b1)) := rfl
  have hR : c0 (({ re := a1, im := a2 } : Oct R) *
      ({ re := b1, im := b2 } * { re := c1, im := c2 })) =
      Quat.c0 (a1 * (b1 * c1 - star c2 * b2)) -
      Quat.c0 (star (c2 * b1 + b2 * star c1) * a2) := rfl
  rw [hL, hR]
  rw [Quat.right_sub_distrib, Quat.c0_sub, Quat.left_distrib, Quat.c0_add]
  rw [Quat.left_sub_distrib, Quat.c0_sub]
  rw [Quat.conj_add, Quat.conj_mul, Quat.conj_mul, Quat.conj_conj,
    Quat.right_distrib, Quat.c0_add]
  have t1 : Quat.c0 ((a1 * b1) * c1) = Quat.c0 (a1 * (b1 * c1)) := by
    rw [Quat.mul_assoc]
  have t2 : Quat.c0 ((star b2 * a2) * c1) = Quat.c0 ((c1 * star b2) * a2) := by
    rw [Quat.c0_mul_comm, ← Quat.mul_assoc]
  have t3 : Quat.c0 (star c2 * (b2 * a1)) = Quat.c0 (a1 * (star c2 * b2)) := by
    rw [← Quat.mul_assoc, Quat.c0_mul_comm]
  have t4 : Quat.c0 (star c2 * (a2 * star b1)) = Quat.c0 ((star b1 * star c2) * a2) := by
    rw [← Quat.mul_assoc, Quat.c0_mul_comm, ← Quat.mul_assoc]
  rw [t1, t2, t3, t4]
  grind

/-! ============================================================================
    SECTION 4: OCTONION ALTERNATIVITY & ASSOCIATOR ANTISYMMETRY SOUNDNESS
    ============================================================================ -/

/-- **Left Alternativity**: `x * (x * y) = (x * x) * y` for all `x, y : Oct R`. -/
theorem left_alternative {R : Type} [CommRing R] (x y : Oct R) :
    x * (x * y) = (x * x) * y := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

/-- **Right Alternativity**: `(y * x) * x = y * (x * x)` for all `x, y : Oct R`. -/
theorem right_alternative {R : Type} [CommRing R] (x y : Oct R) :
    (y * x) * x = y * (x * x) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

/-- Associator vanishes on repeated first two arguments: `[x, x, y] = 0`. -/
theorem assoc_self_left {R : Type} [CommRing R] (x y : Oct R) : assoc x x y = 0 := by
  unfold assoc
  rw [← left_alternative, sub_self]

/-- Associator vanishes on repeated last two arguments: `[y, x, x] = 0`. -/
theorem assoc_self_right {R : Type} [CommRing R] (x y : Oct R) : assoc y x x = 0 := by
  unfold assoc
  rw [right_alternative, sub_self]

/-- Trilinearity of the associator in each argument. -/
theorem assoc_add_left {R : Type} [CommRing R] (x1 x2 y z : Oct R) :
    assoc (x1 + x2) y z = assoc x1 y z + assoc x2 y z := by
  unfold assoc
  rw [right_distrib, right_distrib, right_distrib]
  rcases (x1 * y) * z with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
  rcases (x2 * y) * z with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  rcases x1 * (y * z) with ⟨⟨⟨c0_, c1_⟩, ⟨c2_, c3_⟩⟩, ⟨⟨c4_, c5_⟩, ⟨c6_, c7_⟩⟩⟩
  rcases x2 * (y * z) with ⟨⟨⟨d0, d1⟩, ⟨d2, d3⟩⟩, ⟨⟨d4, d5⟩, ⟨d6, d7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem assoc_add_mid {R : Type} [CommRing R] (x y1 y2 z : Oct R) :
    assoc x (y1 + y2) z = assoc x y1 z + assoc x y2 z := by
  unfold assoc
  rw [left_distrib, right_distrib, right_distrib, left_distrib]
  rcases (x * y1) * z with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
  rcases (x * y2) * z with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  rcases x * (y1 * z) with ⟨⟨⟨c0_, c1_⟩, ⟨c2_, c3_⟩⟩, ⟨⟨c4_, c5_⟩, ⟨c6_, c7_⟩⟩⟩
  rcases x * (y2 * z) with ⟨⟨⟨d0, d1⟩, ⟨d2, d3⟩⟩, ⟨⟨d4, d5⟩, ⟨d6, d7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem assoc_add_right {R : Type} [CommRing R] (x y z1 z2 : Oct R) :
    assoc x y (z1 + z2) = assoc x y z1 + assoc x y z2 := by
  unfold assoc
  rw [left_distrib, left_distrib, left_distrib]
  rcases (x * y) * z1 with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
  rcases (x * y) * z2 with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  rcases x * (y * z1) with ⟨⟨⟨c0_, c1_⟩, ⟨c2_, c3_⟩⟩, ⟨⟨c4_, c5_⟩, ⟨c6_, c7_⟩⟩⟩
  rcases x * (y * z2) with ⟨⟨⟨d0, d1⟩, ⟨d2, d3⟩⟩, ⟨⟨d4, d5⟩, ⟨d6, d7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

theorem assoc_smul_left {R : Type} [CommRing R] (r : R) (x y z : Oct R) :
    assoc (smul r x) y z = smul r (assoc x y z) := by
  unfold assoc
  rw [smul_mul_left, smul_mul_left, smul_mul_left, smul_sub]

theorem assoc_ofScalar_left {R : Type} [CommRing R] (r : R) (y z : Oct R) :
    assoc (ofScalar r) y z = 0 := by
  unfold assoc
  rw [ofScalar_mul, ofScalar_mul, smul_mul_left, sub_self]

theorem assoc_sub_left {R : Type} [CommRing R] (x1 x2 y z : Oct R) :
    assoc (x1 - x2) y z = assoc x1 y z - assoc x2 y z := by
  unfold assoc
  rw [right_sub_distrib, right_sub_distrib, right_sub_distrib]
  rcases (x1 * y) * z with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
  rcases (x2 * y) * z with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  rcases x1 * (y * z) with ⟨⟨⟨c0_, c1_⟩, ⟨c2_, c3_⟩⟩, ⟨⟨c4_, c5_⟩, ⟨c6_, c7_⟩⟩⟩
  rcases x2 * (y * z) with ⟨⟨⟨d0, d1⟩, ⟨d2, d3⟩⟩, ⟨⟨d4, d5⟩, ⟨d6, d7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

/-- Helper: `a + b = 0 → a = -b` in `Oct R`. -/
theorem eq_neg_of_add_eq_zero {R : Type} [CommRing R] {a b : Oct R} (h : a + b = 0) :
    a = -b := by
  apply sub_eq_zero
  rcases a with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
  rcases b with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  have h0 := congrArg c0 h; have h1 := congrArg c1 h
  have h2 := congrArg c2 h; have h3 := congrArg c3 h
  have h4 := congrArg c4 h; have h5 := congrArg c5 h
  have h6 := congrArg c6 h; have h7 := congrArg c7 h
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, cd_add_re, cd_add_im, cd_zero_re, cd_zero_im,
    sr_cd_add, sr_cd_zero, sr_ring_add, sr_ring_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

/-- **Associator Antisymmetry (1st ↔ 2nd)**: `[x, y, z] = -[y, x, z]`. -/
theorem assoc_swap_12 {R : Type} [CommRing R] (x y z : Oct R) :
    assoc x y z = -assoc y x z := by
  have h := assoc_self_left (x + y) z
  rw [assoc_add_left, assoc_add_mid, assoc_add_mid, assoc_self_left, assoc_self_left,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero h

/-- **Associator Antisymmetry (2nd ↔ 3rd)**: `[x, y, z] = -[x, z, y]`. -/
theorem assoc_swap_23 {R : Type} [CommRing R] (x y z : Oct R) :
    assoc x y z = -assoc x z y := by
  have h := assoc_self_right (y + z) x
  rw [assoc_add_mid, assoc_add_right, assoc_add_right, assoc_self_right, assoc_self_right,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero h

/-- **Associator Cyclic Invariance**: `[x, y, z] = [y, z, x]`. -/
theorem assoc_cyclic {R : Type} [CommRing R] (x y z : Oct R) :
    assoc x y z = assoc y z x := by
  rw [assoc_swap_12 x y z, assoc_swap_23 y x z, neg_neg]

/-- **Associator Antisymmetry (1st ↔ 3rd)**: `[x, y, z] = -[z, y, x]`. -/
theorem assoc_swap_13 {R : Type} [CommRing R] (x y z : Oct R) :
    assoc x y z = -assoc z y x := by
  rw [assoc_cyclic x y z, assoc_cyclic y z x, assoc_swap_23 z x y]

/-- **Flexible Identity**: `(x * y) * x = x * (y * x)` (equivalently `[x, y, x] = 0`). -/
theorem assoc_flexible {R : Type} [CommRing R] (x y : Oct R) : assoc x y x = 0 := by
  rw [assoc_cyclic, assoc_self_right]

theorem flexible {R : Type} [CommRing R] (x y : Oct R) : (x * y) * x = x * (y * x) :=
  sub_eq_zero (assoc_flexible x y)

/-- **Conjugate Braiding Identities** (division cancellation precursors):
    `x* * (x * y) = normSq x • y`, `x * (x* * y) = normSq x • y`,
    `(y * x) * x* = normSq x • y`, `(y * x*) * x = normSq x • y`. -/
theorem conj_mul_mul_left {R : Type} [CommRing R] (x y : Oct R) :
    star x * (x * y) = smul (normSq x) y := by
  have h1 : assoc (x + star x) x y = 0 := by
    rw [add_conj, assoc_ofScalar_left]
  rw [assoc_add_left, assoc_self_left, zero_add] at h1
  have h2 : (star x * x) * y = star x * (x * y) := sub_eq_zero h1
  rw [← h2, conj_mul_self, ofScalar_mul]

theorem mul_conj_mul_left {R : Type} [CommRing R] (x y : Oct R) :
    x * (star x * y) = smul (normSq x) y := by
  have h := conj_mul_mul_left (star x) y
  rw [conj_conj, normSq_conj] at h
  exact h

theorem mul_mul_conj_right {R : Type} [CommRing R] (x y : Oct R) :
    (y * x) * star x = smul (normSq x) y := by
  have h1 : assoc y x (x + star x) = 0 := by
    rw [assoc_cyclic, assoc_cyclic, add_conj, assoc_ofScalar_left]
  rw [assoc_add_right, assoc_self_right, zero_add] at h1
  have h2 : (y * x) * star x = y * (x * star x) := sub_eq_zero h1
  rw [h2, mul_conj, mul_ofScalar]

theorem mul_conj_mul_right {R : Type} [CommRing R] (x y : Oct R) :
    (y * star x) * x = smul (normSq x) y := by
  have h := mul_mul_conj_right (star x) y
  rw [conj_conj, normSq_conj] at h
  exact h

/-- Conjugating the first argument negates the associator: `[x*, y, z] = -[x, y, z]`. -/
theorem assoc_conj_left {R : Type} [CommRing R] (x y z : Oct R) :
    assoc (star x) y z = -assoc x y z := by
  have h : assoc (x + star x) y z = 0 := by
    rw [add_conj, assoc_ofScalar_left]
  rw [assoc_add_left] at h
  have h' : assoc (star x) y z + assoc x y z = 0 := by rw [add_comm]; exact h
  exact eq_neg_of_add_eq_zero h'

/-- The associator is purely imaginary: `c0 [x, y, z] = 0`. -/
theorem c0_assoc {R : Type} [CommRing R] (x y z : Oct R) :
    c0 (assoc x y z) = 0 := by
  unfold assoc
  rw [c0_sub, c0_mul_assoc]
  grind

/-- The associator is orthogonal to its first argument: `dot x [x, y, z] = 0`. -/
theorem dot_assoc_left {R : Type} [CommRing R] (x y z : Oct R) :
    dot x (assoc x y z) = 0 := by
  rw [dot_eq_c0_conj_mul]
  unfold assoc
  rw [left_sub_distrib, c0_sub]
  have h1 : c0 (star x * ((x * y) * z)) = normSq x * c0 (y * z) := by
    rw [← c0_mul_assoc, conj_mul_mul_left, smul_mul_left]
    rfl
  have h2 : c0 (star x * (x * (y * z))) = normSq x * c0 (y * z) := by
    rw [conj_mul_mul_left]
    rfl
  rw [h1, h2]
  grind

/-- **Teichmüller Identity** (universal in every non-associative ring):
    `[w*x, y, z] - [w, x*y, z] + [w, x, y*z] = w * [x, y, z] + [w, x, y] * z`. -/
theorem teichmuller {R : Type} [CommRing R] (w x y z : Oct R) :
    assoc (w * x) y z - assoc w (x * y) z + assoc w x (y * z) =
      w * assoc x y z + assoc w x y * z := by
  unfold assoc
  rw [left_sub_distrib, right_sub_distrib]
  rcases ((w * x) * y) * z with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
  rcases (w * x) * (y * z) with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  rcases (w * (x * y)) * z with ⟨⟨⟨c0_, c1_⟩, ⟨c2_, c3_⟩⟩, ⟨⟨c4_, c5_⟩, ⟨c6_, c7_⟩⟩⟩
  rcases w * ((x * y) * z) with ⟨⟨⟨d0, d1⟩, ⟨d2, d3⟩⟩, ⟨⟨d4, d5⟩, ⟨d6, d7⟩⟩⟩
  rcases w * (x * (y * z)) with ⟨⟨⟨e0, e1⟩, ⟨e2, e3⟩⟩, ⟨⟨e4, e5⟩, ⟨e6, e7⟩⟩⟩
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

/-! ============================================================================
    SECTION 5: ALL FOUR MOUFANG IDENTITIES SOUNDNESS
    ============================================================================ -/

/-- **Quadratic Associator Derivation Lemma**:
    `[w * w, y, z] = w * [w, y, z] + [w, y, z] * w`.
    Follows cleanly from the characteristic quadratic equation `w^2 = 2 c0(w) w - N(w) 1`
    together with `c0 [w, y, z] = 0` and `dot w [w, y, z] = 0`. -/
theorem assoc_sq_left {R : Type} [CommRing R] (w y z : Oct R) :
    assoc (w * w) y z = w * assoc w y z + assoc w y z * w := by
  rw [sq_eq_trace_sub_norm, assoc_sub_left, assoc_smul_left, assoc_ofScalar_left, sub_zero]
  rw [mul_add_mul_comm, c0_assoc, dot_assoc_left]
  have hz : (2 : R) * (0 : R) = 0 := by grind
  rw [hz, smul_zero_scalar, ofScalar_zero, add_zero, sub_zero]

/-- **Moufang Bridge Lemma 1**: `[w, w * y, z] = [w, y, z] * w`. -/
theorem assoc_mul_mid_left {R : Type} [CommRing R] (w y z : Oct R) :
    assoc w (w * y) z = assoc w y z * w := by
  have ht := teichmuller w w y z
  rw [assoc_self_left, assoc_self_left, zero_mul, add_zero, add_zero, assoc_sq_left] at ht
  have h0 := congrArg c0 ht; have h1 := congrArg c1 ht
  have h2 := congrArg c2 ht; have h3 := congrArg c3 ht
  have h4 := congrArg c4 ht; have h5 := congrArg c5 ht
  have h6 := congrArg c6 ht; have h7 := congrArg c7 ht
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, cd_add_re, cd_add_im, cd_sub_re, cd_sub_im,
    sr_cd_add, sr_cd_sub, sr_ring_add, sr_ring_sub] at h0 h1 h2 h3 h4 h5 h6 h7
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> grind

/-- **Moufang Bridge Lemma 2**: `[w, y, z * w] = w * [w, y, z]`. -/
theorem assoc_mul_right_right {R : Type} [CommRing R] (w y z : Oct R) :
    assoc w y (z * w) = w * assoc w y z := by
  have ht := teichmuller w y z w
  rw [assoc_flexible, assoc_cyclic y z w, assoc_cyclic z w y] at ht
  have hcyc : assoc (w * y) z w = assoc w (w * y) z := by
    rw [assoc_cyclic, assoc_cyclic]
  rw [hcyc, assoc_mul_mid_left, sub_zero] at ht
  have h0 := congrArg c0 ht; have h1 := congrArg c1 ht
  have h2 := congrArg c2 ht; have h3 := congrArg c3 ht
  have h4 := congrArg c4 ht; have h5 := congrArg c5 ht
  have h6 := congrArg c6 ht; have h7 := congrArg c7 ht
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, cd_add_re, cd_add_im,
    sr_cd_add, sr_ring_add] at h0 h1 h2 h3 h4 h5 h6 h7
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> grind

/-- **Left Moufang Identity (M1)**:
    `z * (x * (z * y)) = ((z * x) * z) * y` for all `x, y, z : Oct R`. -/
theorem left_moufang {R : Type} [CommRing R] (x y z : Oct R) :
    z * (x * (z * y)) = ((z * x) * z) * y := by
  symm
  apply sub_eq_zero
  have hdiff : ((z * x) * z) * y - z * (x * (z * y)) =
      assoc (z * x) z y + assoc z x (z * y) := by
    unfold assoc
    rcases ((z * x) * z) * y with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
    rcases (z * x) * (z * y) with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
    rcases z * (x * (z * y)) with ⟨⟨⟨c0_, c1_⟩, ⟨c2_, c3_⟩⟩, ⟨⟨c4_, c5_⟩, ⟨c6_, c7_⟩⟩⟩
    apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind
  rw [hdiff]
  have ht := teichmuller z x z y
  rw [assoc_flexible, zero_mul, add_zero] at ht
  have h1 : assoc z (x * z) y = -assoc z y (x * z) := assoc_swap_23 z (x * z) y
  have h2 : assoc z y (x * z) = z * assoc z y x := assoc_mul_right_right z y x
  have h3 : assoc z y x = -assoc z x y := assoc_swap_23 z y x
  have h4 : assoc x z y = -assoc z x y := assoc_swap_12 x z y
  rw [h1, h2, h3, h4, mul_neg, neg_neg] at ht
  have e0 := congrArg c0 ht; have e1 := congrArg c1 ht
  have e2 := congrArg c2 ht; have e3 := congrArg c3 ht
  have e4 := congrArg c4 ht; have e5 := congrArg c5 ht
  have e6 := congrArg c6 ht; have e7 := congrArg c7 ht
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, cd_add_re, cd_add_im, cd_sub_re, cd_sub_im,
    cd_neg_re, cd_neg_im, sr_cd_add, sr_cd_sub, sr_cd_neg,
    sr_ring_add, sr_ring_sub, sr_ring_neg] at e0 e1 e2 e3 e4 e5 e6 e7
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

/-- **Right Moufang Identity (M2)**:
    `((x * z) * y) * z = x * (z * (y * z))` for all `x, y, z : Oct R`. -/
theorem right_moufang {R : Type} [CommRing R] (x y z : Oct R) :
    ((x * z) * y) * z = x * (z * (y * z)) := by
  apply sub_eq_zero
  have hdiff : ((x * z) * y) * z - x * (z * (y * z)) =
      assoc (x * z) y z + assoc x z (y * z) := by
    unfold assoc
    rcases ((x * z) * y) * z with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
    rcases (x * z) * (y * z) with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
    rcases x * (z * (y * z)) with ⟨⟨⟨c0_, c1_⟩, ⟨c2_, c3_⟩⟩, ⟨⟨c4_, c5_⟩, ⟨c6_, c7_⟩⟩⟩
    apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind
  rw [hdiff]
  have ht := teichmuller x z y z
  rw [assoc_flexible, mul_zero, zero_add] at ht
  -- ht : [x*z, y, z] - [x, z*y, z] + [x, z, y*z] = [x, z, y] * z
  have h1 : assoc x (z * y) z = -assoc z (z * y) x := assoc_swap_13 x (z * y) z
  have h2 : assoc z (z * y) x = assoc z y x * z := assoc_mul_mid_left z y x
  have h3 : assoc z y x = assoc x z y := by
    rw [assoc_swap_13 z y x, assoc_swap_23 x y z, neg_neg]
  rw [h1, h2, h3] at ht
  -- ht : [x*z, y, z] - (-[x, z, y] * z) + [x, z, y*z] = [x, z, y] * z
  -- Wait: h1 gives `assoc x (z * y) z = -(assoc z (z * y) x) = -(assoc x z y * z)`!
  -- So LHS = [x*z, y, z] + [x, z, y]*z + [x, z, y*z] = [x, z, y]*z, hence sum = 0!
  have e0 := congrArg c0 ht; have e1 := congrArg c1 ht
  have e2 := congrArg c2 ht; have e3 := congrArg c3 ht
  have e4 := congrArg c4 ht; have e5 := congrArg c5 ht
  have e6 := congrArg c6 ht; have e7 := congrArg c7 ht
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, cd_add_re, cd_add_im, cd_sub_re, cd_sub_im,
    cd_neg_re, cd_neg_im, sr_cd_add, sr_cd_sub, sr_cd_neg,
    sr_ring_add, sr_ring_sub, sr_ring_neg] at e0 e1 e2 e3 e4 e5 e6 e7
  apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind

/-- **Middle Moufang Identity (M3)**:
    `(z * x) * (y * z) = (z * (x * y)) * z` for all `x, y, z : Oct R`. -/
theorem middle_moufang {R : Type} [CommRing R] (x y z : Oct R) :
    (z * x) * (y * z) = (z * (x * y)) * z := by
  apply sub_eq_zero
  have h1 : (z * x) * (y * z) - (z * (x * y)) * z =
      assoc z x y * z - assoc (z * x) y z := by
    unfold assoc
    rw [right_sub_distrib]
    rcases ((z * x) * y) * z with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
    rcases (z * x) * (y * z) with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
    rcases (z * (x * y)) * z with ⟨⟨⟨c0_, c1_⟩, ⟨c2_, c3_⟩⟩, ⟨⟨c4_, c5_⟩, ⟨c6_, c7_⟩⟩⟩
    apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7] <;> cd_simp <;> grind
  rw [h1]
  have h2 : assoc (z * x) y z = assoc z (z * x) y := by
    rw [assoc_cyclic, assoc_cyclic]
  rw [h2, assoc_mul_mid_left, sub_self]

/-- **Symmetric Middle Moufang Identity (M4)**:
    `(z * x) * (y * z) = z * ((x * y) * z)` for all `x, y, z : Oct R`. -/
theorem middle_moufang_symm {R : Type} [CommRing R] (x y z : Oct R) :
    (z * x) * (y * z) = z * ((x * y) * z) := by
  rw [middle_moufang, flexible]

/-! ============================================================================
    SECTION 6: NORM MULTIPLICATIVITY (`|xy|^2 = |x|^2 |y|^2`), DEGEN 8-SQUARE
    IDENTITY, EXACT INVERSE & ZERO-DIVISOR FREEDOM
    ============================================================================ -/

/-- **Octonion Norm Multiplicativity (Composition Algebra Law)**:
    `normSq (x * y) = normSq x * normSq y` over ANY commutative ring `R`.
    Proved structurally from `Quat.normSq_mul` and `Quat.c0_mul_comm`. -/
theorem normSq_mul {R : Type} [CommRing R] (x y : Oct R) :
    normSq (x * y) = normSq x * normSq y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  have hdef : normSq ({ re := a, im := b } * { re := c, im := d }) =
      Quat.normSq (a * c - star d * b) + Quat.normSq (d * a + b * star c) := rfl
  rw [hdef, Quat.normSq_sub, Quat.normSq_add]
  rw [Quat.normSq_mul, Quat.normSq_mul, Quat.normSq_mul, Quat.normSq_mul]
  rw [Quat.normSq_conj, Quat.normSq_conj]
  have hcross : Quat.c0 ((a * c) * star (star d * b)) =
      Quat.c0 ((d * a) * star (b * star c)) := by
    rw [Quat.conj_mul, Quat.conj_conj, Quat.conj_mul, Quat.conj_conj]
    rw [Quat.mul_assoc, Quat.c0_mul_comm (d * a) (c * star b)]
    rw [Quat.mul_assoc, Quat.c0_mul_comm a (c * (star b * d))]
    rw [Quat.mul_assoc, Quat.mul_assoc]
  rw [hcross]
  have hL : normSq ({ re := a, im := b } : Oct R) = Quat.normSq a + Quat.normSq b := rfl
  have hR : normSq ({ re := c, im := d } : Oct R) = Quat.normSq c + Quat.normSq d := rfl
  rw [hL, hR]
  grind

/-- **Degen's 8-Square Identity** (explicit 8-coordinate polynomial form over any `CommRing R`):
    the product of two sums of 8 squares is a sum of 8 squares given explicitly by the
    8 Cayley-Dickson octonion coordinates of `mk8 x0..x7 * mk8 y0..y7`. -/
theorem degen_eight_square_identity {R : Type} [CommRing R]
    (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : R) :
    let p := mk8 x0 x1 x2 x3 x4 x5 x6 x7 * mk8 y0 y1 y2 y3 y4 y5 y6 y7
    c0 p * c0 p + c1 p * c1 p + c2 p * c2 p + c3 p * c3 p +
    c4 p * c4 p + c5 p * c5 p + c6 p * c6 p + c7 p * c7 p =
    (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 + x6 * x6 + x7 * x7) *
    (y0 * y0 + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5 + y6 * y6 + y7 * y7) := by
  intro p
  have h := normSq_mul (mk8 x0 x1 x2 x3 x4 x5 x6 x7) (mk8 y0 y1 y2 y3 y4 y5 y6 y7)
  have hp : normSq p =
      c0 p * c0 p + c1 p * c1 p + c2 p * c2 p + c3 p * c3 p +
      c4 p * c4 p + c5 p * c5 p + c6 p * c6 p + c7 p * c7 p := by
    rcases p with ⟨⟨⟨p0, p1⟩, ⟨p2, p3⟩⟩, ⟨⟨p4, p5⟩, ⟨p6, p7⟩⟩⟩
    simp only [normSq, Quat.normSq, Complex.normSq, c0, c1, c2, c3, c4, c5, c6, c7]
    grind
  have hx : normSq (mk8 x0 x1 x2 x3 x4 x5 x6 x7) =
      x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 + x6 * x6 + x7 * x7 := by
    simp only [normSq, Quat.normSq, Complex.normSq, mk8]; grind
  have hy : normSq (mk8 y0 y1 y2 y3 y4 y5 y6 y7) =
      y0 * y0 + y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5 + y6 * y6 + y7 * y7 := by
    simp only [normSq, Quat.normSq, Complex.normSq, mk8]; grind
  rw [← hp, ← hx, ← hy]
  exact h

/-- **Exact Division / Multiplicative Inverse Soundness**:
    Whenever `normSq x` has a scalar inverse `invN` (`invN * normSq x = 1`),
    `xInv := smul invN (star x)` is a two-sided multiplicative inverse and cancels
    both left and right multiplication via alternativity. -/
theorem inverse_soundness {R : Type} [CommRing R] (x y : Oct R) (invN : R)
    (hinv : invN * normSq x = 1) :
    let xInv := smul invN (star x)
    x * xInv = 1 ∧
    xInv * x = 1 ∧
    xInv * (x * y) = y ∧
    (y * x) * xInv = y ∧
    normSq xInv = invN := by
  intro xInv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [xInv]
    rw [smul_mul_right, mul_conj]
    have h : smul invN (ofScalar (normSq x)) = ofScalar (invN * normSq x) := by
      apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, smul, ofScalar, mk8] <;> grind
    rw [h, hinv, ofScalar_one]
  · dsimp [xInv]
    rw [smul_mul_left, conj_mul_self]
    have h : smul invN (ofScalar (normSq x)) = ofScalar (invN * normSq x) := by
      apply ext8 <;> simp only [c0, c1, c2, c3, c4, c5, c6, c7, smul, ofScalar, mk8] <;> grind
    rw [h, hinv, ofScalar_one]
  · dsimp [xInv]
    rw [smul_mul_left, conj_mul_mul_left, smul_smul, hinv, smul_one]
  · dsimp [xInv]
    rw [smul_mul_right, mul_mul_conj_right, smul_smul, hinv, smul_one]
  · dsimp [xInv]
    rw [normSq_smul, normSq_conj]
    grind

/-- Helper: integer square is non-negative. -/
private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by grind
    rw [heq]
    exact Int.mul_nonneg h2 h2

private theorem int_sq_eq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact h1

/-- Over `Int`, `normSq x ≥ 0` and `normSq x = 0 ↔ x = 0` (positive-definiteness). -/
theorem normSq_nonneg_int (x : Oct Int) : 0 ≤ normSq x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  simp only [normSq, Quat.normSq, Complex.normSq]
  have h0 := int_sq_nonneg x0; have h1 := int_sq_nonneg x1
  have h2 := int_sq_nonneg x2; have h3 := int_sq_nonneg x3
  have h4 := int_sq_nonneg x4; have h5 := int_sq_nonneg x5
  have h6 := int_sq_nonneg x6; have h7 := int_sq_nonneg x7
  omega

theorem normSq_eq_zero_iff_int (x : Oct Int) : normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
    simp only [normSq, Quat.normSq, Complex.normSq] at h
    have h0 := int_sq_nonneg x0; have h1 := int_sq_nonneg x1
    have h2 := int_sq_nonneg x2; have h3 := int_sq_nonneg x3
    have h4 := int_sq_nonneg x4; have h5 := int_sq_nonneg x5
    have h6 := int_sq_nonneg x6; have h7 := int_sq_nonneg x7
    have z0 : x0 = 0 := int_sq_eq_zero (by omega)
    have z1 : x1 = 0 := int_sq_eq_zero (by omega)
    have z2 : x2 = 0 := int_sq_eq_zero (by omega)
    have z3 : x3 = 0 := int_sq_eq_zero (by omega)
    have z4 : x4 = 0 := int_sq_eq_zero (by omega)
    have z5 : x5 = 0 := int_sq_eq_zero (by omega)
    have z6 : x6 = 0 := int_sq_eq_zero (by omega)
    have z7 : x7 = 0 := int_sq_eq_zero (by omega)
    subst z0 z1 z2 z3 z4 z5 z6 z7
    rfl
  · intro h
    subst h
    rfl

/-- **Zero-Divisor Freedom for Integral Octonions**:
    For all `x, y : Oct Int`, `x * y = 0 → x = 0 ∨ y = 0`. -/
theorem no_zero_divisors_int (x y : Oct Int) (h : x * y = 0) :
    x = 0 ∨ y = 0 := by
  have hn : normSq x * normSq y = 0 := by
    rw [← normSq_mul, h]
    rfl
  rcases Int.mul_eq_zero.mp hn with hx | hy
  · exact Or.inl ((normSq_eq_zero_iff_int x).mp hx)
  · exact Or.inr ((normSq_eq_zero_iff_int y).mp hy)

/-! ============================================================================
    SECTION 7: FANO PLANE OCTONION BASIS TABLE (`e0..e7 : Oct Int`)
    ============================================================================ -/

def e0 : Oct Int := mk8 1 0 0 0 0 0 0 0
def e1 : Oct Int := mk8 0 1 0 0 0 0 0 0
def e2 : Oct Int := mk8 0 0 1 0 0 0 0 0
def e3 : Oct Int := mk8 0 0 0 1 0 0 0 0
def e4 : Oct Int := mk8 0 0 0 0 1 0 0 0
def e5 : Oct Int := mk8 0 0 0 0 0 1 0 0
def e6 : Oct Int := mk8 0 0 0 0 0 0 1 0
def e7 : Oct Int := mk8 0 0 0 0 0 0 0 1

/-- All 8 canonical basis units have unit norm (`normSq e_k = 1`). -/
theorem basis_unit_norms :
    normSq e0 = 1 ∧ normSq e1 = 1 ∧ normSq e2 = 1 ∧ normSq e3 = 1 ∧
    normSq e4 = 1 ∧ normSq e5 = 1 ∧ normSq e6 = 1 ∧ normSq e7 = 1 := by
  decide

/-- All 7 imaginary octonion units square to `-e0`. -/
theorem imag_basis_squares :
    e1 * e1 = -e0 ∧ e2 * e2 = -e0 ∧ e3 * e3 = -e0 ∧ e4 * e4 = -e0 ∧
    e5 * e5 = -e0 ∧ e6 * e6 = -e0 ∧ e7 * e7 = -e0 := by
  decide

/-- All 7 Fano-plane oriented quaternion triples in our Cayley-Dickson convention:
    `(1,2,3), (1,4,5), (2,4,6), (3,4,7), (1,7,6), (2,5,7), (3,6,5)`
    (each triple `(a, b, c)` satisfies `e_a * e_b = e_c`, `e_b * e_a = -e_c`,
     and `(e_a * e_b) * e_c = e_a * (e_b * e_c) = -e0`). -/
theorem fano_plane_triples_sound :
    (e1 * e2 = e3 ∧ e2 * e1 = -e3 ∧ (e1 * e2) * e3 = -e0 ∧ e1 * (e2 * e3) = -e0) ∧
    (e1 * e4 = e5 ∧ e4 * e1 = -e5 ∧ (e1 * e4) * e5 = -e0 ∧ e1 * (e4 * e5) = -e0) ∧
    (e2 * e4 = e6 ∧ e4 * e2 = -e6 ∧ (e2 * e4) * e6 = -e0 ∧ e2 * (e4 * e6) = -e0) ∧
    (e3 * e4 = e7 ∧ e4 * e3 = -e7 ∧ (e3 * e4) * e7 = -e0 ∧ e3 * (e4 * e7) = -e0) ∧
    (e1 * e7 = e6 ∧ e7 * e1 = -e6 ∧ (e1 * e7) * e6 = -e0 ∧ e1 * (e7 * e6) = -e0) ∧
    (e2 * e5 = e7 ∧ e5 * e2 = -e7 ∧ (e2 * e5) * e7 = -e0 ∧ e2 * (e5 * e7) = -e0) ∧
    (e3 * e6 = e5 ∧ e6 * e3 = -e5 ∧ (e3 * e6) * e5 = -e0 ∧ e3 * (e6 * e5) = -e0) := by
  repeat (first | constructor | rfl)

end Oct

/-! ============================================================================
    SECTION 8: MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- **Master Soundness Theorem (`octonion_moufang_alternative_identity_master_soundness`)**:
    Certifies for ANY commutative ring `R` (`[Lean.Grind.CommRing R]`):
      1. Conjugation involution & anti-homomorphism `(x * y)* = y* * x*`
      2. Left alternativity, right alternativity, and flexible identity
      3. Full associator antisymmetry & cyclic invariance
      4. All four Moufang identities (Left M1, Right M2, Middle M3, Symmetric Middle M4)
      5. Norm multiplicativity `normSq (x * y) = normSq x * normSq y` (`|xy|^2 = |x|^2 |y|^2`)
      6. Characteristic quadratic identity & exact two-sided inverse cancellation
      7. Integral zero-divisor freedom (`x * y = 0 → x = 0 ∨ y = 0`). -/
theorem octonion_moufang_alternative_identity_master_soundness
    {R : Type} [CommRing R] (x y z : Oct R) :
    (star (star x) = x ∧ star (x * y) = star y * star x) ∧
    (x * (x * y) = (x * x) * y ∧
     (y * x) * x = y * (x * x) ∧
     (x * y) * x = x * (y * x)) ∧
    (Oct.assoc x y z = -Oct.assoc y x z ∧
     Oct.assoc x y z = -Oct.assoc x z y ∧
     Oct.assoc x y z = Oct.assoc y z x) ∧
    (z * (x * (z * y)) = ((z * x) * z) * y ∧
     ((x * z) * y) * z = x * (z * (y * z)) ∧
     (z * x) * (y * z) = (z * (x * y)) * z ∧
     (z * x) * (y * z) = z * ((x * y) * z)) ∧
    (Oct.normSq (x * y) = Oct.normSq x * Oct.normSq y) ∧
    (x * x = Oct.smul (2 * Oct.c0 x) x - Oct.ofScalar (Oct.normSq x)) ∧
    (∀ (invN : R), invN * Oct.normSq x = 1 →
      let xInv := Oct.smul invN (star x)
      x * xInv = 1 ∧ xInv * x = 1 ∧ xInv * (x * y) = y ∧ (y * x) * xInv = y) ∧
    (∀ (a b : Oct Int), a * b = 0 → a = 0 ∨ b = 0) := by
  refine ⟨⟨Oct.conj_conj x, Oct.conj_mul x y⟩,
          ⟨Oct.left_alternative x y, Oct.right_alternative x y, Oct.flexible x y⟩,
          ⟨Oct.assoc_swap_12 x y z, Oct.assoc_swap_23 x y z, Oct.assoc_cyclic x y z⟩,
          ⟨Oct.left_moufang x y z, Oct.right_moufang x y z,
           Oct.middle_moufang x y z, Oct.middle_moufang_symm x y z⟩,
          Oct.normSq_mul x y,
          Oct.sq_eq_trace_sub_norm x,
          ?_,
          Oct.no_zero_divisors_int⟩
  intro invN hinv
  have h := Oct.inverse_soundness x y invN hinv
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ============================================================================
    SECTION 9: FIVE CONCRETE NEGATIVE-CONTROL REFUTATION THEOREMS
    ============================================================================ -/

/-- **Negative Control 1 (Octonion Non-Commutativity)**:
    `e1 * e2 ≠ e2 * e1` in `Oct Int` (`e3 ≠ -e3`), proving commutativity is lost
    above 2D `Complex`. -/
theorem neg_ctrl_1_octonion_noncommutative :
    ∃ x y : Oct Int, x * y ≠ y * x := by
  refine ⟨Oct.e1, Oct.e2, ?_⟩
  decide

/-- **Negative Control 2 (Octonion Non-Associativity)**:
    `(e1 * e2) * e4 ≠ e1 * (e2 * e4)` in `Oct Int`, proving full associativity is
    strictly lost at 8D even though alternativity and all Moufang identities hold. -/
theorem neg_ctrl_2_octonion_nonassociative :
    ∃ x y z : Oct Int, (x * y) * z ≠ x * (y * z) := by
  refine ⟨Oct.e1, Oct.e2, Oct.e4, ?_⟩
  decide

/-- Squared Euclidean norm on 16D Sedenions `Sedenion R = CD (Oct R)`. -/
def Sedenion.normSq {R : Type} [CommRing R] (s : Sedenion R) : R :=
  Oct.normSq s.re + Oct.normSq s.im

/-- Explicit 16D Sedenion zero-divisor witnesses:
    `sedX = (e3, e2)` and `sedY = (e6, -e7)` satisfy `sedX ≠ 0`, `sedY ≠ 0`,
    `normSq sedX = 2`, `normSq sedY = 2`, yet `sedX * sedY = 0`. -/
def sedX : Sedenion Int := ⟨Oct.e3, Oct.e2⟩
def sedY : Sedenion Int := ⟨Oct.e6, -Oct.e7⟩

/-- **Negative Control 3 (16D Sedenion Zero Divisors — Hurwitz 8D Barrier)**:
    One more Cayley-Dickson doubling (`Sedenion Int = CD (Oct Int)`) introduces
    explicit nonzero zero divisors `sedX * sedY = 0`. -/
theorem neg_ctrl_3_sedenion_zero_divisors :
    ∃ x y : Sedenion Int, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 := by
  refine ⟨sedX, sedY, ?_, ?_, ?_⟩ <;> decide

/-- **Negative Control 4 (16D Sedenion Norm Multiplicativity Failure)**:
    `Sedenion.normSq (sedX * sedY) = 0 ≠ 4 = Sedenion.normSq sedX * Sedenion.normSq sedY`,
    proving the composition law `|xy| = |x||y|` fails at 16D. -/
theorem neg_ctrl_4_sedenion_norm_multiplicativity_fails :
    ∃ x y : Sedenion Int,
      Sedenion.normSq (x * y) ≠ Sedenion.normSq x * Sedenion.normSq y := by
  refine ⟨sedX, sedY, ?_⟩
  decide

/-- **Negative Control 5 (16D Sedenion Alternativity & Left Moufang Failure)**:
    Explicit 16D sedenion counterexamples refute both Left Alternativity
    `x * (x * y) = (x * x) * y` and Left Moufang `z * (x * (z * y)) = ((z * x) * z) * y`,
    proving 8D octonions are the sharp Cayley-Dickson boundary for alternativity & Moufang. -/
theorem neg_ctrl_5_sedenion_alternativity_and_moufang_fail :
    (∃ x y : Sedenion Int, x * (x * y) ≠ (x * x) * y) ∧
    (∃ x y z : Sedenion Int, z * (x * (z * y)) ≠ ((z * x) * z) * y) := by
  constructor
  · refine ⟨sedX, sedY, ?_⟩
    decide
  · refine ⟨⟨Oct.e1, 0⟩, sedY, sedX, ?_⟩
    decide

/-! ============================================================================
    SECTION 10: ZERO-TRUST KERNEL AXIOM AUDIT
    ============================================================================ -/

#print axioms ZedVerify.OctonionMoufangAlternativeIdentitySound.octonion_moufang_alternative_identity_master_soundness
#print axioms ZedVerify.OctonionMoufangAlternativeIdentitySound.Oct.degen_eight_square_identity
#print axioms ZedVerify.OctonionMoufangAlternativeIdentitySound.Oct.fano_plane_triples_sound
#print axioms ZedVerify.OctonionMoufangAlternativeIdentitySound.neg_ctrl_1_octonion_noncommutative
#print axioms ZedVerify.OctonionMoufangAlternativeIdentitySound.neg_ctrl_2_octonion_nonassociative
#print axioms ZedVerify.OctonionMoufangAlternativeIdentitySound.neg_ctrl_3_sedenion_zero_divisors
#print axioms ZedVerify.OctonionMoufangAlternativeIdentitySound.neg_ctrl_4_sedenion_norm_multiplicativity_fails
#print axioms ZedVerify.OctonionMoufangAlternativeIdentitySound.neg_ctrl_5_sedenion_alternativity_and_moufang_fail

end ZedVerify.OctonionMoufangAlternativeIdentitySound
