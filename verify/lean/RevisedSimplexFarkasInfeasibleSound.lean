/-
  Wave 90 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w90_lean_11_n18_simplex_farkas`)
  Repository: ZedPL/zedc
  Module: verify/lean/RevisedSimplexFarkasInfeasibleSound.lean

  Revised Simplex Phase-I Feasibility & Farkas Dual Certificate Soundness
  (CLAUDE_AUDIT N18 — `zed/lib/math/simplex_revised.zed`,
  `zed/lib/math/simplex_revised_helpers.zed`):

  Formalizes and machine-proves in pure Lean 4.36 (`Init` only, zero Mathlib):
    1. Ordered Commutative Ring Algebra (`OrderedCommRing R`) instantiated for both
       exact integers (`Int`) and an exact constructed rational field (`RatQ`), so
       every soundness theorem holds over `ℤ`, `ℚ`, `ℝ`, and any ordered commutative
       ring/field.
    2. Finite Summation, Inner Product, and Matrix-Vector Algebra (`finSum`, `dot`,
       `matVec`, `matT`, `matMul`, `idMat`) including Fubini double-sum transposition
       (`finSum_comm`), adjoint identity (`dot_matVec_eq_dot_matTVec`), Kronecker
       sifting (`finSum_ite_eq`), and zero-sum nonnegativity extraction
       (`finSum_eq_zero_of_nonneg`).
    3. Farkas Infeasibility Certificate Soundness:
         - Standard equality form (`farkas_infeasibility_sound`,
           `farkas_neg_infeasibility_sound`, `farkas_cert_scaling`).
         - Mixed-sense LP (`#le`, `#eq`, `#ge`) matching `RevSense` and
           `rsimplex_dual_residual` (`mixed_farkas_infeasibility_sound`).
         - Row-sign canonicalization & dual unscaling matching `build_aug_model` and
           `dual[i] = pi[i] * row_sign[i]` (`row_sign_canonicalize_preserves_feasibility`,
           `row_sign_unscale_farkas_cert`).
    4. Revised Simplex Phase-I Soundness (CLAUDE_AUDIT N18):
         - BTRAN/FTRAN basis strong-duality identity (`btran_dot_rhs_eq_basic_obj`) and
           vanishing basic reduced costs (`basic_reduced_cost_zero`).
         - Phase-I weak duality (`phase1_weak_duality`) and lower-boundedness
           (`phase1_obj_nonneg`).
         - Main N18 Soundness Theorem (`phase1_positive_obj_implies_primal_infeasible`):
           Phase-I optimal basis with positive artificial objective `c_B^T x_B > 0`
           yields a valid Farkas dual certificate `pi = B^{-T} c_B` and proves
           `¬ ∃ x ≥ 0, A x = b`.
         - Scaled-inverse variant (`phase1_scaled_positive_obj_implies_primal_infeasible`)
           for exact division-free integer adjugate inverses `B_inv * B = d * I` (`d > 0`).
         - Exact rational field specialization (`phase1_positive_obj_implies_primal_infeasible_ratq`).
         - Phase-I zero-objective feasibility extraction (`phase1_zero_obj_extracts_feasible`)
           and feasibility converse (`primal_feasible_implies_phase1_opt_zero`).
    5. Phase-II Weak Duality, Strong Duality, Complementary Slackness (KKT) &
       Maximization Reduction (`lp_weak_duality_standard`, `lp_weak_duality_mixed`,
       `lp_strong_duality_optimal_mixed`, `lp_kkt_comp_slackness_implies_strong_duality`,
       `lp_max_reduction_sound`) matching `rsimplex_verify_certificate` and
       `rsimplex_solve_max`.
    6. Executable `Bool` Certificate Verifiers (`checkFarkasCertInt`,
       `checkMixedFarkasCertInt`, `checkPhase1InfeasibleInt`, `checkDualCertInt`)
       with machine-proved soundness bridges.
    7. Six Concrete Negative-Control Refutation Theorems (`¬ ...`) refuting buggy
       variants (premature Phase-I stop, `0 ≤ obj` instead of `0 < obj`, flipped
       `#le`/`#ge` dual signs, missing `flipSense` during row negation, and missing
       duality-gap check).
    8. Six Executable Kernel-Reduced `rfl`/`decide` Witnesses (including exact `Int`
       and non-unimodular `RatQ` Phase-I infeasibility certificates).
    9. Master Soundness Theorem (`revised_simplex_farkas_infeasible_master_soundness`)
       audited with `#print axioms`.

  Zero Mathlib. Zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, or
  `native_decide`. Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.RevisedSimplexFarkasInfeasibleSound

/-! ## Section 1: Ordered Commutative Ring & Exact Rational Field (`RatQ`) -/

/-- Minimal ordered commutative ring interface over Lean core `Init`.
    Instantiated below for `Int` and the exact rational field `RatQ`. -/
class OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  sub : R → R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  sub_eq_add_neg : ∀ a b : R, sub a b = add a (neg b)
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : R}, le a b → le b a → a = b
  add_le_add_left : ∀ {a b : R}, le a b → ∀ c : R, le (add c a) (add c b)
  mul_nonneg : ∀ {a b : R}, le zero a → le zero b → le zero (mul a b)
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ le a b ∧ ¬ le b a
  mul_pos : ∀ {a b : R}, lt zero a → lt zero b → lt zero (mul a b)

section RingLemmas

variable {R : Type} [OrderedCommRing R]

local notation "z0" => OrderedCommRing.zero (R := R)
local notation "o1" => OrderedCommRing.one (R := R)
local infixl:65 " ⊞ " => OrderedCommRing.add
local infixl:70 " ⊠ " => OrderedCommRing.mul
local prefix:75 "rneg " => OrderedCommRing.neg
local infixl:65 " ⊟ " => OrderedCommRing.sub
local infix:50 " ≼ " => OrderedCommRing.le
local infix:50 " ≺ " => OrderedCommRing.lt

theorem ring_add_zero (a : R) : a ⊞ z0 = a := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.zero_add]

theorem ring_mul_one (a : R) : a ⊠ o1 = a := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.one_mul]

theorem ring_right_distrib (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.left_distrib,
      OrderedCommRing.mul_comm c a, OrderedCommRing.mul_comm c b]

theorem ring_neg_add_cancel (a : R) : (rneg a) ⊞ a = z0 := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.add_neg_cancel]

theorem ring_add_left_cancel {a b c : R} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (rneg a) ⊞ (a ⊞ b) = (rneg a) ⊞ (a ⊞ c) := congrArg (fun x => (rneg a) ⊞ x) h
  rw [← OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc,
      ring_neg_add_cancel, OrderedCommRing.zero_add, OrderedCommRing.zero_add] at h1
  exact h1

theorem ring_mul_zero (a : R) : a ⊠ z0 = z0 := by
  apply ring_add_left_cancel (a := a ⊠ z0)
  rw [← OrderedCommRing.left_distrib, OrderedCommRing.zero_add, ring_add_zero]

theorem ring_zero_mul (a : R) : z0 ⊠ a = z0 := by
  rw [OrderedCommRing.mul_comm, ring_mul_zero]

theorem ring_neg_unique {a b : R} (h : a ⊞ b = z0) : b = rneg a := by
  apply ring_add_left_cancel (a := a)
  rw [h, OrderedCommRing.add_neg_cancel]

theorem ring_neg_zero : (rneg z0 : R) = z0 := by
  symm
  exact ring_neg_unique (OrderedCommRing.zero_add z0)

theorem ring_neg_neg (a : R) : rneg (rneg a) = a := by
  symm
  exact ring_neg_unique (ring_neg_add_cancel a)

theorem ring_neg_add (a b : R) : rneg (a ⊞ b) = (rneg a) ⊞ (rneg b) := by
  symm
  apply ring_neg_unique
  calc (a ⊞ b) ⊞ ((rneg a) ⊞ (rneg b))
      = a ⊞ (b ⊞ ((rneg a) ⊞ (rneg b))) := OrderedCommRing.add_assoc _ _ _
    _ = a ⊞ ((rneg a) ⊞ (b ⊞ (rneg b))) := by
        congr 1
        rw [← OrderedCommRing.add_assoc, OrderedCommRing.add_comm b (rneg a),
            OrderedCommRing.add_assoc]
    _ = a ⊞ ((rneg a) ⊞ z0) := by rw [OrderedCommRing.add_neg_cancel]
    _ = (a ⊞ (rneg a)) ⊞ z0 := by rw [← OrderedCommRing.add_assoc]
    _ = z0 := by rw [OrderedCommRing.add_neg_cancel, OrderedCommRing.zero_add]

theorem ring_mul_neg (a b : R) : a ⊠ (rneg b) = rneg (a ⊠ b) := by
  apply ring_neg_unique
  rw [← OrderedCommRing.left_distrib, OrderedCommRing.add_neg_cancel, ring_mul_zero]

theorem ring_neg_mul (a b : R) : (rneg a) ⊠ b = rneg (a ⊠ b) := by
  rw [OrderedCommRing.mul_comm, ring_mul_neg, OrderedCommRing.mul_comm]

theorem ring_neg_mul_neg (a b : R) : (rneg a) ⊠ (rneg b) = a ⊠ b := by
  rw [ring_neg_mul, ring_mul_neg, ring_neg_neg]

theorem ring_sub_self (a : R) : a ⊟ a = z0 := by
  rw [OrderedCommRing.sub_eq_add_neg, OrderedCommRing.add_neg_cancel]

theorem ring_sub_zero (a : R) : a ⊟ z0 = a := by
  rw [OrderedCommRing.sub_eq_add_neg, ring_neg_zero, ring_add_zero]

theorem ring_zero_sub (a : R) : z0 ⊟ a = rneg a := by
  rw [OrderedCommRing.sub_eq_add_neg, OrderedCommRing.zero_add]

theorem ring_mul_sub (a b c : R) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  rw [OrderedCommRing.sub_eq_add_neg, OrderedCommRing.sub_eq_add_neg,
      OrderedCommRing.left_distrib, ring_mul_neg]

theorem ring_sub_mul (a b c : R) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  rw [OrderedCommRing.sub_eq_add_neg, OrderedCommRing.sub_eq_add_neg,
      ring_right_distrib, ring_neg_mul]

theorem ring_add_le_add_right {a b : R} (h : a ≼ b) (c : R) : a ⊞ c ≼ b ⊞ c := by
  rw [OrderedCommRing.add_comm a c, OrderedCommRing.add_comm b c]
  exact OrderedCommRing.add_le_add_left h c

theorem ring_add_le_add {a b c d : R} (h1 : a ≼ b) (h2 : c ≼ d) : a ⊞ c ≼ b ⊞ d :=
  OrderedCommRing.le_trans (ring_add_le_add_right h1 c) (OrderedCommRing.add_le_add_left h2 b)

theorem ring_neg_le_neg {a b : R} (h : a ≼ b) : rneg b ≼ rneg a := by
  have h1 := OrderedCommRing.add_le_add_left h ((rneg a) ⊞ (rneg b))
  have hl : ((rneg a) ⊞ (rneg b)) ⊞ a = rneg b := by
    rw [OrderedCommRing.add_comm (rneg a) (rneg b), OrderedCommRing.add_assoc,
        ring_neg_add_cancel, ring_add_zero]
  have hr : ((rneg a) ⊞ (rneg b)) ⊞ b = rneg a := by
    rw [OrderedCommRing.add_assoc, ring_neg_add_cancel, ring_add_zero]
  rw [hl, hr] at h1
  exact h1

theorem ring_neg_nonneg_of_nonpos {a : R} (h : a ≼ z0) : z0 ≼ rneg a := by
  have h1 := ring_neg_le_neg h
  rw [ring_neg_zero] at h1
  exact h1

theorem ring_neg_nonpos_of_nonneg {a : R} (h : z0 ≼ a) : rneg a ≼ z0 := by
  have h1 := ring_neg_le_neg h
  rw [ring_neg_zero] at h1
  exact h1

theorem ring_nonpos_of_neg_nonneg {a : R} (h : z0 ≼ rneg a) : a ≼ z0 := by
  have h1 := ring_neg_le_neg h
  rw [ring_neg_neg, ring_neg_zero] at h1
  exact h1

theorem ring_sub_nonneg_of_le {a b : R} (h : a ≼ b) : z0 ≼ b ⊟ a := by
  rw [OrderedCommRing.sub_eq_add_neg]
  have h1 := ring_add_le_add_right h (rneg a)
  rw [OrderedCommRing.add_neg_cancel] at h1
  exact h1

theorem ring_le_of_sub_nonneg {a b : R} (h : z0 ≼ b ⊟ a) : a ≼ b := by
  rw [OrderedCommRing.sub_eq_add_neg] at h
  have h1 := ring_add_le_add_right h a
  rw [OrderedCommRing.zero_add, OrderedCommRing.add_assoc, ring_neg_add_cancel,
      ring_add_zero] at h1
  exact h1

theorem ring_mul_nonpos_of_nonpos_of_nonneg {a b : R} (ha : a ≼ z0) (hb : z0 ≼ b) :
    a ⊠ b ≼ z0 := by
  have h1 : z0 ≼ (rneg a) ⊠ b := OrderedCommRing.mul_nonneg (ring_neg_nonneg_of_nonpos ha) hb
  rw [ring_neg_mul] at h1
  exact ring_nonpos_of_neg_nonneg h1

theorem ring_mul_le_mul_of_nonneg_left {a b c : R} (hc : z0 ≼ c) (h : a ≼ b) :
    c ⊠ a ≼ c ⊠ b := by
  apply ring_le_of_sub_nonneg
  rw [← ring_mul_sub]
  exact OrderedCommRing.mul_nonneg hc (ring_sub_nonneg_of_le h)

theorem ring_mul_le_mul_of_nonpos_left {a b c : R} (hc : c ≼ z0) (h : a ≼ b) :
    c ⊠ b ≼ c ⊠ a := by
  apply ring_le_of_sub_nonneg
  rw [← ring_mul_sub]
  have hneg : z0 ≼ (rneg c) ⊠ (b ⊟ a) :=
    OrderedCommRing.mul_nonneg (ring_neg_nonneg_of_nonpos hc) (ring_sub_nonneg_of_le h)
  have heq : (rneg c) ⊠ (b ⊟ a) = c ⊠ (a ⊟ b) := by
    rw [ring_neg_mul, ring_mul_sub, OrderedCommRing.sub_eq_add_neg, ring_neg_add,
        ring_neg_neg, OrderedCommRing.add_comm, ← OrderedCommRing.sub_eq_add_neg,
        ← ring_mul_sub]
  rw [← heq]
  exact hneg

theorem ring_le_of_lt {a b : R} (h : a ≺ b) : a ≼ b :=
  ((OrderedCommRing.lt_iff_le_not_le a b).mp h).1

theorem ring_not_le_of_lt {a b : R} (h : a ≺ b) : ¬ (b ≼ a) :=
  ((OrderedCommRing.lt_iff_le_not_le a b).mp h).2

theorem ring_lt_of_lt_of_le {a b c : R} (h1 : a ≺ b) (h2 : b ≼ c) : a ≺ c := by
  rw [OrderedCommRing.lt_iff_le_not_le] at h1 ⊢
  exact ⟨OrderedCommRing.le_trans h1.1 h2, fun hca => h1.2 (OrderedCommRing.le_trans h2 hca)⟩

theorem ring_lt_of_le_of_lt {a b c : R} (h1 : a ≼ b) (h2 : b ≺ c) : a ≺ c := by
  rw [OrderedCommRing.lt_iff_le_not_le] at h2 ⊢
  exact ⟨OrderedCommRing.le_trans h1 h2.1, fun hca => h2.2 (OrderedCommRing.le_trans hca h1)⟩

theorem ring_lt_irrefl (a : R) : ¬ (a ≺ a) := fun h =>
  ring_not_le_of_lt h (OrderedCommRing.le_refl a)

theorem ring_not_lt_of_ge {a b : R} (h : b ≼ a) : ¬ (a ≺ b) := fun hlt =>
  ring_not_le_of_lt hlt h

theorem ring_neg_lt_zero_of_pos {a : R} (h : z0 ≺ a) : rneg a ≺ z0 := by
  rw [OrderedCommRing.lt_iff_le_not_le] at h ⊢
  refine ⟨ring_neg_nonpos_of_nonneg h.1, fun h0 => h.2 ?_⟩
  exact ring_nonpos_of_neg_nonneg h0

theorem ring_pos_of_neg_lt_zero {a : R} (h : rneg a ≺ z0) : z0 ≺ a := by
  rw [OrderedCommRing.lt_iff_le_not_le] at h ⊢
  have h1 := ring_neg_le_neg h.1
  rw [ring_neg_neg, ring_neg_zero] at h1
  refine ⟨h1, fun h0 => h.2 ?_⟩
  exact ring_neg_nonneg_of_nonpos h0

theorem ring_add_pos_of_nonneg_of_pos {a b : R} (ha : z0 ≼ a) (hb : z0 ≺ b) :
    z0 ≺ a ⊞ b := by
  have hle : b ≼ a ⊞ b := by
    have h1 := ring_add_le_add_right ha b
    rw [OrderedCommRing.zero_add] at h1
    exact h1
  exact ring_lt_of_lt_of_le hb hle

theorem ring_add_eq_zero_of_nonneg {a b : R} (ha : z0 ≼ a) (hb : z0 ≼ b)
    (hab : a ⊞ b = z0) : a = z0 ∧ b = z0 := by
  have ha0 : a ≼ z0 := by
    have h1 := OrderedCommRing.add_le_add_left hb a
    rw [ring_add_zero, hab] at h1
    exact h1
  have ha_eq : a = z0 := OrderedCommRing.le_antisymm ha0 ha
  rw [ha_eq, OrderedCommRing.zero_add] at hab
  exact ⟨ha_eq, hab⟩

theorem ring_eq_of_sub_eq_zero {a b : R} (h : a ⊟ b = z0) : a = b := by
  rw [OrderedCommRing.sub_eq_add_neg] at h
  have h1 : (rneg b) ⊞ a = (rneg b) ⊞ b := by
    rw [OrderedCommRing.add_comm (rneg b) a, h, ring_neg_add_cancel]
  exact ring_add_left_cancel h1

end RingLemmas

/-- Exact `Int` instance of `OrderedCommRing`. -/
instance instOrderedCommRingInt : OrderedCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  sub := (· - ·)
  le := (· ≤ ·)
  lt := (· < ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  add_le_add_left := fun h c => Int.add_le_add_left h c
  mul_nonneg := Int.mul_nonneg
  lt_iff_le_not_le := fun a b => by omega
  mul_pos := Int.mul_pos

/-- Raw exact rational representation `num / den` with strictly positive denominator. -/
structure RawRat where
  num : Int
  den : Int
  den_pos : 0 < den

/-- Cross-multiplication equivalence on `RawRat`. -/
def RawRat.equiv (a b : RawRat) : Prop :=
  a.num * b.den = b.num * a.den

theorem RawRat.equiv_refl (a : RawRat) : RawRat.equiv a a := rfl

theorem RawRat.equiv_symm {a b : RawRat} (h : RawRat.equiv a b) : RawRat.equiv b a := h.symm

theorem RawRat.equiv_trans {a b c : RawRat} (h1 : RawRat.equiv a b) (h2 : RawRat.equiv b c) :
    RawRat.equiv a c := by
  unfold RawRat.equiv at h1 h2 ⊢
  have hb : b.den ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance RawRat.setoid : Setoid RawRat where
  r := RawRat.equiv
  iseqv := ⟨RawRat.equiv_refl, RawRat.equiv_symm, RawRat.equiv_trans⟩

/-- Exact rational numbers `RatQ := Quotient RawRat.setoid`, forming a genuine ordered field
    with zero Mathlib imports. -/
def RatQ : Type := Quotient RawRat.setoid

/-- Construct a `RatQ` from numerator `num : Int` and strictly positive denominator `den : Int`. -/
def RatQ.mk (num den : Int) (h : 0 < den) : RatQ :=
  Quotient.mk RawRat.setoid ⟨num, den, h⟩

/-- Embed an integer `z : Int` into `RatQ`. -/
def RatQ.ofInt (z : Int) : RatQ := RatQ.mk z 1 (by decide)

def RawRat.add (a b : RawRat) : RawRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def RawRat.mul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def RawRat.neg (a : RawRat) : RawRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def RawRat.le (a b : RawRat) : Prop :=
  a.num * b.den ≤ b.num * a.den

def RawRat.lt (a b : RawRat) : Prop :=
  a.num * b.den < b.num * a.den

private theorem int_mul_le_cancel_pos {x y k : Int} (hk : 0 < k) (h : x * k ≤ y * k) : x ≤ y := by
  have h1 : 0 ≤ (y - x) * k := by
    rw [Int.sub_mul]
    omega
  by_cases hxy : x ≤ y
  · exact hxy
  · have hprod : (y - x) * k < 0 := by
      have : 0 < (-(y - x)) * k := Int.mul_pos (by omega) hk
      rw [Int.neg_mul] at this
      omega
    omega

theorem RawRat.add_resp {a1 a2 b1 b2 : RawRat}
    (ha : RawRat.equiv a1 a2) (hb : RawRat.equiv b1 b2) :
    RawRat.equiv (RawRat.add a1 b1) (RawRat.add a2 b2) := by
  unfold RawRat.equiv at ha hb ⊢
  unfold RawRat.add
  calc (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by
        rw [Int.add_mul]
        congr 1
        · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm b1.den (a2.den * b2.den),
              Int.mul_assoc a2.den b2.den b1.den, Int.mul_comm b2.den b1.den, ← Int.mul_assoc]
        · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm a1.den (a2.den * b2.den),
              Int.mul_comm a2.den b2.den, Int.mul_assoc b2.den a2.den a1.den,
              Int.mul_comm a2.den a1.den, ← Int.mul_assoc]
    _ = (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by
        rw [ha, hb]
    _ = (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by
        rw [Int.add_mul]
        congr 1
        · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm b2.den (a1.den * b1.den),
              Int.mul_assoc a1.den b1.den b2.den, ← Int.mul_assoc]
        · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm a2.den (a1.den * b1.den),
              Int.mul_comm a1.den b1.den, Int.mul_assoc b1.den a1.den a2.den, ← Int.mul_assoc]

theorem RawRat.mul_resp {a1 a2 b1 b2 : RawRat}
    (ha : RawRat.equiv a1 a2) (hb : RawRat.equiv b1 b2) :
    RawRat.equiv (RawRat.mul a1 b1) (RawRat.mul a2 b2) := by
  unfold RawRat.equiv at ha hb ⊢
  unfold RawRat.mul
  calc (a1.num * b1.num) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm b1.num (a2.den * b2.den),
            Int.mul_assoc a2.den b2.den b1.num, Int.mul_comm b2.den b1.num, ← Int.mul_assoc]
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm b2.num (a1.den * b1.den),
            Int.mul_assoc a1.den b1.den b2.num, Int.mul_comm b1.den b2.num, ← Int.mul_assoc]

theorem RawRat.neg_resp {a1 a2 : RawRat} (ha : RawRat.equiv a1 a2) :
    RawRat.equiv (RawRat.neg a1) (RawRat.neg a2) := by
  unfold RawRat.equiv at ha ⊢
  unfold RawRat.neg
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem RawRat.le_resp {a1 a2 b1 b2 : RawRat}
    (ha : RawRat.equiv a1 a2) (hb : RawRat.equiv b1 b2) :
    RawRat.le a1 b1 = RawRat.le a2 b2 := by
  apply propext
  unfold RawRat.equiv at ha hb
  unfold RawRat.le
  have hpos1 : 0 < a2.den * b2.den := Int.mul_pos a2.den_pos b2.den_pos
  have hpos2 : 0 < a1.den * b1.den := Int.mul_pos a1.den_pos b1.den_pos
  have hmul_eq_l : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
    calc (a1.num * b1.den) * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm b1.den (a2.den * b2.den),
              Int.mul_assoc a2.den b2.den b1.den, Int.mul_comm b2.den b1.den, ← Int.mul_assoc]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = (a2.num * b2.den) * (a1.den * b1.den) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm b2.den (a1.den * b1.den),
              Int.mul_assoc a1.den b1.den b2.den, ← Int.mul_assoc]
  have hmul_eq_r : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
    calc (b1.num * a1.den) * (a2.den * b2.den)
        = (b1.num * b2.den) * (a1.den * a2.den) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm a1.den (a2.den * b2.den),
              Int.mul_comm a2.den b2.den, Int.mul_assoc b2.den a2.den a1.den,
              Int.mul_comm a2.den a1.den, ← Int.mul_assoc]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = (b2.num * a2.den) * (a1.den * b1.den) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm a2.den (a1.den * b1.den),
              Int.mul_comm a1.den b1.den, Int.mul_assoc b1.den a1.den a2.den, ← Int.mul_assoc]
  constructor
  · intro h
    apply int_mul_le_cancel_pos hpos2
    rw [← hmul_eq_l, ← hmul_eq_r]
    have : 0 ≤ (b1.num * a1.den - a1.num * b1.den) * (a2.den * b2.den) :=
      Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at this
    omega
  · intro h
    apply int_mul_le_cancel_pos hpos1
    rw [hmul_eq_l, hmul_eq_r]
    have : 0 ≤ (b2.num * a2.den - a2.num * b2.den) * (a1.den * b1.den) :=
      Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at this
    omega

theorem RawRat.lt_resp {a1 a2 b1 b2 : RawRat}
    (ha : RawRat.equiv a1 a2) (hb : RawRat.equiv b1 b2) :
    RawRat.lt a1 b1 = RawRat.lt a2 b2 := by
  have hle1 := RawRat.le_resp ha hb
  have hle2 := RawRat.le_resp hb ha
  apply propext
  unfold RawRat.le at hle1 hle2
  unfold RawRat.lt
  constructor
  · intro h
    have h1 : a2.num * b2.den ≤ b2.num * a2.den := hle1 ▸ (by omega : a1.num * b1.den ≤ b1.num * a1.den)
    have h2 : ¬ (b2.num * a2.den ≤ a2.num * b2.den) := by
      rw [← hle2]; omega
    omega
  · intro h
    have h1 : a1.num * b1.den ≤ b1.num * a1.den := hle1.symm ▸ (by omega : a2.num * b2.den ≤ b2.num * a2.den)
    have h2 : ¬ (b1.num * a1.den ≤ a1.num * b1.den) := by
      rw [hle2]; omega
    omega

def RatQ.add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk RawRat.setoid (RawRat.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RawRat.add_resp ha hb))

def RatQ.mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk RawRat.setoid (RawRat.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RawRat.mul_resp ha hb))

def RatQ.neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk RawRat.setoid (RawRat.neg a))
    (fun _ _ ha => Quotient.sound (RawRat.neg_resp ha))

def RatQ.sub (a b : RatQ) : RatQ := RatQ.add a (RatQ.neg b)

def RatQ.le : RatQ → RatQ → Prop :=
  Quotient.lift₂ RawRat.le (fun _ _ _ _ ha hb => RawRat.le_resp ha hb)

def RatQ.lt : RatQ → RatQ → Prop :=
  Quotient.lift₂ RawRat.lt (fun _ _ _ _ ha hb => RawRat.lt_resp ha hb)

/-- Exact rational field instance `OrderedCommRing RatQ`. -/
instance instOrderedCommRingRatQ : OrderedCommRing RatQ where
  zero := RatQ.ofInt 0
  one := RatQ.ofInt 1
  add := RatQ.add
  mul := RatQ.mul
  neg := RatQ.neg
  sub := RatQ.sub
  le := RatQ.le
  lt := RatQ.lt
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    show (x.num * y.den + y.num * x.den) * (y.den * x.den) =
         (y.num * x.den + x.num * y.den) * (x.den * y.den)
    rw [Int.add_comm (x.num * y.den), Int.mul_comm y.den x.den]
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) * (x.den * (y.den * z.den)) =
         (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) * ((x.den * y.den) * z.den)
    rw [Int.mul_assoc x.den y.den z.den]
    congr 1
    rw [Int.add_mul, Int.add_mul, Int.mul_assoc x.num y.den z.den,
        Int.add_assoc]
    congr 1
    rw [Int.mul_assoc y.num x.den z.den, Int.mul_comm x.den z.den, ← Int.mul_assoc y.num z.den x.den]
    congr 1
    rw [Int.mul_comm x.den y.den, ← Int.mul_assoc z.num y.den x.den]
  zero_add := fun a => Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den)
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_neg_cancel := fun a => Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show (x.num * x.den + (-x.num) * x.den) * 1 = 0 * (x.den * x.den)
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    show (x.num * y.num) * (y.den * x.den) = (y.num * x.num) * (x.den * y.den)
    rw [Int.mul_comm x.num y.num, Int.mul_comm y.den x.den]
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show ((x.num * y.num) * z.num) * (x.den * (y.den * z.den)) =
         (x.num * (y.num * z.num)) * ((x.den * y.den) * z.den)
    rw [Int.mul_assoc x.num y.num z.num, Int.mul_assoc x.den y.den z.den]
  one_mul := fun a => Quotient.inductionOn a fun x => by
    apply Quotient.sound
    show (1 * x.num) * x.den = x.num * (1 * x.den)
    rw [Int.one_mul, Int.one_mul]
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    show (x.num * (y.num * z.den + z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
         ((x.num * y.num) * (x.den * z.den) + (x.num * z.num) * (x.den * y.den)) * (x.den * (y.den * z.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1
    · rw [← Int.mul_assoc x.num y.num z.den]
      rw [Int.mul_assoc (x.num * y.num) z.den ((x.den * y.den) * (x.den * z.den))]
      rw [Int.mul_assoc (x.num * y.num) (x.den * z.den) (x.den * (y.den * z.den))]
      congr 1
      calc z.den * ((x.den * y.den) * (x.den * z.den))
          = (x.den * z.den) * (z.den * (x.den * y.den)) := by
            rw [Int.mul_comm (x.den * y.den) (x.den * z.den),
                ← Int.mul_assoc, Int.mul_comm z.den (x.den * z.den), Int.mul_assoc]
        _ = (x.den * z.den) * (x.den * (y.den * z.den)) := by
            congr 1
            rw [Int.mul_comm z.den (x.den * y.den), Int.mul_assoc]
    · rw [← Int.mul_assoc x.num z.num y.den]
      rw [Int.mul_assoc (x.num * z.num) y.den ((x.den * y.den) * (x.den * z.den))]
      rw [Int.mul_assoc (x.num * z.num) (x.den * y.den) (x.den * (y.den * z.den))]
      congr 1
      calc y.den * ((x.den * y.den) * (x.den * z.den))
          = (x.den * y.den) * (y.den * (x.den * z.den)) := by
            rw [← Int.mul_assoc, Int.mul_comm y.den (x.den * y.den), Int.mul_assoc]
        _ = (x.den * y.den) * (x.den * (y.den * z.den)) := by
            congr 1
            rw [← Int.mul_assoc, Int.mul_comm y.den x.den, Int.mul_assoc]
  sub_eq_add_neg := fun _ _ => rfl
  le_refl := fun a => Quotient.inductionOn a fun x => Int.le_refl (x.num * x.den)
  le_trans := fun {a b c} => Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    show x.num * z.den ≤ z.num * x.den
    have h1' : x.num * y.den ≤ y.num * x.den := h1
    have h2' : y.num * z.den ≤ z.num * y.den := h2
    apply int_mul_le_cancel_pos y.den_pos
    have step1 : (x.num * z.den) * y.den ≤ (y.num * x.den) * z.den := by
      have : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den := by
        have hz : (0 : Int) ≤ z.den := by have := z.den_pos; omega
        have := Int.mul_nonneg (by omega : 0 ≤ y.num * x.den - x.num * y.den) hz
        rw [Int.sub_mul] at this; omega
      have heq : (x.num * z.den) * y.den = (x.num * y.den) * z.den := by
        rw [Int.mul_assoc, Int.mul_comm z.den y.den, ← Int.mul_assoc]
      rw [heq]; exact this
    have step2 : (y.num * x.den) * z.den ≤ (z.num * x.den) * y.den := by
      have : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den := by
        have hx : (0 : Int) ≤ x.den := by have := x.den_pos; omega
        have := Int.mul_nonneg (by omega : 0 ≤ z.num * y.den - y.num * z.den) hx
        rw [Int.sub_mul] at this; omega
      have heq1 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by
        rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
      have heq2 : (z.num * x.den) * y.den = (z.num * y.den) * x.den := by
        rw [Int.mul_assoc, Int.mul_comm x.den y.den, ← Int.mul_assoc]
      rw [heq1, heq2]; exact this
    exact Int.le_trans step1 step2
  le_antisymm := fun {a b} => Quotient.inductionOn₂ a b fun x y h1 h2 => by
    apply Quotient.sound
    show x.num * y.den = y.num * x.den
    have h1' : x.num * y.den ≤ y.num * x.den := h1
    have h2' : y.num * x.den ≤ x.num * y.den := h2
    omega
  add_le_add_left := fun {a b} h c => Quotient.inductionOn₃ a b c (fun x y z hxy => by
    show (z.num * x.den + x.num * z.den) * (z.den * y.den) ≤
         (z.num * y.den + y.num * z.den) * (z.den * x.den)
    have hxy' : x.num * y.den ≤ y.num * x.den := hxy
    have hpos : 0 ≤ z.den * z.den := Int.mul_nonneg (by have := z.den_pos; omega) (by have := z.den_pos; omega)
    have hdiff : 0 ≤ (y.num * x.den - x.num * y.den) * (z.den * z.den) :=
      Int.mul_nonneg (by omega) hpos
    rw [Int.sub_mul] at hdiff
    have heq_l : (z.num * x.den + x.num * z.den) * (z.den * y.den) =
        z.num * x.den * (z.den * y.den) + (x.num * y.den) * (z.den * z.den) := by
      rw [Int.add_mul]; congr 1
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm z.den (z.den * y.den),
          Int.mul_comm z.den y.den, Int.mul_assoc y.den z.den z.den, ← Int.mul_assoc]
    have heq_r : (z.num * y.den + y.num * z.den) * (z.den * x.den) =
        z.num * x.den * (z.den * y.den) + (y.num * x.den) * (z.den * z.den) := by
      rw [Int.add_mul]; congr 1
      · rw [Int.mul_assoc z.num y.den (z.den * x.den),
            Int.mul_assoc z.num x.den (z.den * y.den)]
        congr 1
        calc y.den * (z.den * x.den)
            = (y.den * z.den) * x.den := (Int.mul_assoc _ _ _).symm
          _ = x.den * (y.den * z.den) := Int.mul_comm _ _
          _ = x.den * (z.den * y.den) := by rw [Int.mul_comm y.den z.den]
      · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm z.den (z.den * x.den),
            Int.mul_comm z.den x.den, Int.mul_assoc x.den z.den z.den, ← Int.mul_assoc]
    rw [heq_l, heq_r]; omega) h
  mul_nonneg := fun {a b} => Quotient.inductionOn₂ a b fun x y hx hy => by
    show 0 * (x.den * y.den) ≤ (x.num * y.num) * 1
    have hx' : 0 * x.den ≤ x.num * 1 := hx
    have hy' : 0 * y.den ≤ y.num * 1 := hy
    rw [Int.zero_mul, Int.mul_one] at hx' hy' ⊢
    exact Int.mul_nonneg hx' hy'
  lt_iff_le_not_le := fun a b => Quotient.inductionOn₂ a b fun x y => by
    show x.num * y.den < y.num * x.den ↔
         x.num * y.den ≤ y.num * x.den ∧ ¬ (y.num * x.den ≤ x.num * y.den)
    omega
  mul_pos := fun {a b} => Quotient.inductionOn₂ a b fun x y hx hy => by
    show 0 * (x.den * y.den) < (x.num * y.num) * 1
    have hx' : 0 * x.den < x.num * 1 := hx
    have hy' : 0 * y.den < y.num * 1 := hy
    rw [Int.zero_mul, Int.mul_one] at hx' hy' ⊢
    exact Int.mul_pos hx' hy'

/-! ## Section 2: Finite Sums, Dot Products & Matrix-Vector Algebra -/

/-- Exact finite sum `∑_{i : Fin n} f i` over any `OrderedCommRing R`. -/
def finSum {R : Type} [OrderedCommRing R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => OrderedCommRing.zero
  | n + 1, f => OrderedCommRing.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Vector of length `n` over `R`. -/
abbrev Vec (R : Type) (n : Nat) := Fin n → R

/-- `m × n` matrix over `R`. -/
abbrev Mat (R : Type) (m n : Nat) := Fin m → Fin n → R

/-- Inner product `u^T v = ∑_{i} u_i * v_i`. -/
def dot {R : Type} [OrderedCommRing R] {n : Nat} (u v : Vec R n) : R :=
  finSum n (fun i => OrderedCommRing.mul (u i) (v i))

/-- Matrix-vector product `(A x)_i = ∑_j A_{i,j} x_j`. -/
def matVec {R : Type} [OrderedCommRing R] {m n : Nat} (A : Mat R m n) (x : Vec R n) : Vec R m :=
  fun i => dot (A i) x

/-- Matrix transpose `(A^T)_{j,i} = A_{i,j}`. -/
def matT {R : Type} {m n : Nat} (A : Mat R m n) : Mat R n m :=
  fun j i => A i j

/-- Matrix multiplication `(A B)_{i,j} = ∑_t A_{i,t} B_{t,j}`. -/
def matMul {R : Type} [OrderedCommRing R] {m k n : Nat}
    (A : Mat R m k) (B : Mat R k n) : Mat R m n :=
  fun i j => finSum k (fun t => OrderedCommRing.mul (A i t) (B t j))

/-- `m × m` identity matrix `I_m`. -/
def idMat {R : Type} [OrderedCommRing R] (m : Nat) : Mat R m m :=
  fun i j => if i = j then OrderedCommRing.one else OrderedCommRing.zero

/-- Scalar-scaled identity matrix `d * I_m` (for division-free adjugate inverses over `Int`). -/
def scaledIdMat {R : Type} [OrderedCommRing R] (m : Nat) (d : R) : Mat R m m :=
  fun i j => if i = j then d else OrderedCommRing.zero

section LinAlgLemmas

variable {R : Type} [OrderedCommRing R]

local notation "z0" => OrderedCommRing.zero (R := R)
local notation "o1" => OrderedCommRing.one (R := R)
local infixl:65 " ⊞ " => OrderedCommRing.add
local infixl:70 " ⊠ " => OrderedCommRing.mul
local prefix:75 "rneg " => OrderedCommRing.neg
local infixl:65 " ⊟ " => OrderedCommRing.sub
local infix:50 " ≼ " => OrderedCommRing.le
local infix:50 " ≺ " => OrderedCommRing.lt

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => z0) = z0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih, OrderedCommRing.zero_add]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum n (fun i => f i ⊞ g i) = finSum n f ⊞ finSum n g := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (OrderedCommRing.zero_add z0).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    calc (finSum k (fun i => f i.castSucc) ⊞ finSum k (fun i => g i.castSucc)) ⊞
          (f (Fin.last k) ⊞ g (Fin.last k))
        = finSum k (fun i => f i.castSucc) ⊞
            (finSum k (fun i => g i.castSucc) ⊞ (f (Fin.last k) ⊞ g (Fin.last k))) :=
          OrderedCommRing.add_assoc _ _ _
      _ = finSum k (fun i => f i.castSucc) ⊞
            (f (Fin.last k) ⊞ (finSum k (fun i => g i.castSucc) ⊞ g (Fin.last k))) := by
          congr 1
          rw [← OrderedCommRing.add_assoc,
              OrderedCommRing.add_comm (finSum k (fun i => g i.castSucc)) (f (Fin.last k)),
              OrderedCommRing.add_assoc]
      _ = (finSum k (fun i => f i.castSucc) ⊞ f (Fin.last k)) ⊞
            (finSum k (fun i => g i.castSucc) ⊞ g (Fin.last k)) :=
          (OrderedCommRing.add_assoc _ _ _).symm

theorem finSum_neg {n : Nat} (f : Fin n → R) :
    finSum n (fun i => rneg (f i)) = rneg (finSum n f) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact ring_neg_zero.symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), ← ring_neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → R) :
    finSum n (fun i => f i ⊟ g i) = finSum n f ⊟ finSum n g := by
  have h1 : finSum n (fun i => f i ⊟ g i) = finSum n (fun i => f i ⊞ (rneg (g i))) :=
    finSum_congr (fun i => OrderedCommRing.sub_eq_add_neg (f i) (g i))
  rw [h1, finSum_add, finSum_neg, ← OrderedCommRing.sub_eq_add_neg]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSum n (fun i => c ⊠ f i) = c ⊠ finSum n f := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (ring_mul_zero c).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), ← OrderedCommRing.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    finSum n (fun i => f i ⊠ c) = finSum n f ⊠ c := by
  have h1 : finSum n (fun i => f i ⊠ c) = finSum n (fun i => c ⊠ f i) :=
    finSum_congr (fun i => OrderedCommRing.mul_comm (f i) c)
  rw [h1, finSum_mul_left, OrderedCommRing.mul_comm]

theorem finSum_le_finSum {n : Nat} {f g : Fin n → R} (h : ∀ i, f i ≼ g i) :
    finSum n f ≼ finSum n g := by
  induction n with
  | zero => exact OrderedCommRing.le_refl z0
  | succ k ih =>
    simp only [finSum]
    exact ring_add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, z0 ≼ f i) :
    z0 ≼ finSum n f := by
  rw [← finSum_zero n]
  exact finSum_le_finSum h

theorem finSum_nonpos {n : Nat} {f : Fin n → R} (h : ∀ i, f i ≼ z0) :
    finSum n f ≼ z0 := by
  rw [← finSum_zero n]
  exact finSum_le_finSum h

/-- Fubini double-sum swap: `∑_i ∑_j F i j = ∑_j ∑_i F i j`. -/
theorem finSum_comm {m n : Nat} (F : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => F i j)) =
    finSum n (fun j => finSum m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => F i.castSucc j)]
    rw [← finSum_add]

/-- Kronecker delta sifting: `∑_i (if i = k then v else 0) = v`. -/
theorem finSum_ite_eq {n : Nat} (k : Fin n) (v : R) :
    finSum n (fun i => if i = k then v else z0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last m
    · subst hk
      have hcast : finSum m (fun i : Fin m => if i.castSucc = Fin.last m then v else z0) = z0 := by
        calc finSum m (fun i : Fin m => if i.castSucc = Fin.last m then v else z0)
            = finSum m (fun _ => z0) := by
              apply finSum_congr
              intro i
              have hne : i.castSucc ≠ Fin.last m := Fin.ne_of_lt i.isLt
              simp [hne]
          _ = z0 := finSum_zero m
      rw [hcast, OrderedCommRing.zero_add]
      simp
    · have hlt : k.val < m := by
        have := k.isLt
        have hne : k.val ≠ m := fun hval => hk (Fin.ext hval)
        omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      have hcast : finSum m (fun i : Fin m => if i.castSucc = k then v else z0) =
          finSum m (fun i : Fin m => if i = k' then v else z0) := by
        apply finSum_congr
        intro i
        have hiff : i.castSucc = k ↔ i = k' := by
          rw [hk_eq]
          constructor
          · intro h
            exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro h; rw [h]
        by_cases h : i = k'
        · subst h
          simp [hk_eq]
        · have h' : i.castSucc ≠ k := fun hc => h (hiff.mp hc)
          simp [h, h']
      have hne_last : Fin.last m ≠ k := Ne.symm hk
      rw [hcast, ih k']
      simp only [hne_last, ↓reduceIte]
      exact ring_add_zero v

/-- If every term is nonnegative and the finite sum is zero, every term is zero. -/
theorem finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → R}
    (hnn : ∀ i, z0 ≼ f i) (hsum : finSum n f = z0) : ∀ i, f i = z0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    simp only [finSum] at hsum
    have hnn_prev : z0 ≼ finSum k (fun i => f i.castSucc) :=
      finSum_nonneg (fun i => hnn i.castSucc)
    have hsplit := ring_add_eq_zero_of_nonneg hnn_prev (hnn (Fin.last k)) hsum
    have ih_res := ih (fun i => hnn i.castSucc) hsplit.1
    intro i
    by_cases hi : i = Fin.last k
    · rw [hi]; exact hsplit.2
    · have hlt : i.val < k := by
        have := i.isLt
        have hne : i.val ≠ k := fun hv => hi (Fin.ext hv)
        omega
      have heq : i = (⟨i.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
      rw [heq]
      exact ih_res ⟨i.val, hlt⟩

/-- Adjoint / Fubini identity: `y^T (A x) = (A^T y)^T x`. -/
theorem dot_matVec_eq_dot_matTVec {m n : Nat} (A : Mat R m n) (y : Vec R m) (x : Vec R n) :
    dot y (matVec A x) = dot (matVec (matT A) y) x := by
  unfold dot matVec matT
  calc finSum m (fun i => y i ⊠ finSum n (fun j => A i j ⊠ x j))
      = finSum m (fun i => finSum n (fun j => y i ⊠ (A i j ⊠ x j))) :=
        finSum_congr (fun i => (finSum_mul_left (y i) _).symm)
    _ = finSum n (fun j => finSum m (fun i => y i ⊠ (A i j ⊠ x j))) :=
        finSum_comm _
    _ = finSum n (fun j => finSum m (fun i => (A i j ⊠ y i) ⊠ x j)) :=
        finSum_congr (fun j => finSum_congr (fun i => by
          rw [← OrderedCommRing.mul_assoc, OrderedCommRing.mul_comm (y i) (A i j)]))
    _ = finSum n (fun j => (finSum m (fun i => A i j ⊠ y i)) ⊠ x j) :=
        finSum_congr (fun j => finSum_mul_right _ (x j))

theorem dot_comm {n : Nat} (u v : Vec R n) : dot u v = dot v u :=
  finSum_congr (fun i => OrderedCommRing.mul_comm (u i) (v i))

theorem dot_nonneg_of_nonneg {n : Nat} {u v : Vec R n}
    (hu : ∀ i, z0 ≼ u i) (hv : ∀ i, z0 ≼ v i) : z0 ≼ dot u v :=
  finSum_nonneg (fun i => OrderedCommRing.mul_nonneg (hu i) (hv i))

theorem dot_nonpos_of_nonpos_nonneg {n : Nat} {u v : Vec R n}
    (hu : ∀ i, u i ≼ z0) (hv : ∀ i, z0 ≼ v i) : dot u v ≼ z0 :=
  finSum_nonpos (fun i => ring_mul_nonpos_of_nonpos_of_nonneg (hu i) (hv i))

theorem matVec_matMul {m k n : Nat} (A : Mat R m k) (B : Mat R k n) (x : Vec R n) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext i
  unfold matVec matMul dot
  calc finSum n (fun j => (finSum k (fun t => A i t ⊠ B t j)) ⊠ x j)
      = finSum n (fun j => finSum k (fun t => (A i t ⊠ B t j) ⊠ x j)) :=
        finSum_congr (fun j => (finSum_mul_right _ (x j)).symm)
    _ = finSum k (fun t => finSum n (fun j => (A i t ⊠ B t j) ⊠ x j)) :=
        finSum_comm _
    _ = finSum k (fun t => finSum n (fun j => A i t ⊠ (B t j ⊠ x j))) :=
        finSum_congr (fun t => finSum_congr (fun j => OrderedCommRing.mul_assoc _ _ _))
    _ = finSum k (fun t => A i t ⊠ finSum n (fun j => B t j ⊠ x j)) :=
        finSum_congr (fun t => finSum_mul_left (A i t) _)

theorem matVec_scaledIdMat {m : Nat} (d : R) (x : Vec R m) :
    matVec (scaledIdMat m d) x = fun i => d ⊠ x i := by
  funext i
  unfold matVec scaledIdMat dot
  have h1 : finSum m (fun j => (if i = j then d else z0) ⊠ x j) =
      finSum m (fun j => if j = i then d ⊠ x i else z0) := by
    apply finSum_congr
    intro j
    by_cases hij : j = i
    · subst hij; simp
    · have hne : i ≠ j := Ne.symm hij
      simp [hij, hne, ring_zero_mul]
  rw [h1, finSum_ite_eq]

theorem matVec_idMat {m : Nat} (x : Vec R m) : matVec (idMat m) x = x := by
  have h := matVec_scaledIdMat (R := R) o1 x
  funext i
  have hi : matVec (idMat m) x i = o1 ⊠ x i := congrFun h i
  rw [hi, OrderedCommRing.one_mul]

end LinAlgLemmas

/-! ## Section 3: Farkas's Lemma (Standard & Mixed-Sense LP Infeasibility Soundness) -/

/-- Constraint sense matching `type RevSense = #le | #eq | #ge` in `simplex_revised.zed`. -/
inductive RevSense where
  | le
  | eq
  | ge
  deriving DecidableEq, Repr

/-- Flips constraint sense on row negation, matching `flip_sense` in `simplex_revised.zed`. -/
def flipSense : RevSense → RevSense
  | .le => .ge
  | .ge => .le
  | .eq => .eq

theorem flipSense_involutive (s : RevSense) : flipSense (flipSense s) = s := by
  cases s <;> rfl

section FarkasTheorems

variable {R : Type} [OrderedCommRing R]

local notation "z0" => OrderedCommRing.zero (R := R)
local notation "o1" => OrderedCommRing.one (R := R)
local infixl:65 " ⊞ " => OrderedCommRing.add
local infixl:70 " ⊠ " => OrderedCommRing.mul
local prefix:75 "rneg " => OrderedCommRing.neg
local infixl:65 " ⊟ " => OrderedCommRing.sub
local infix:50 " ≼ " => OrderedCommRing.le
local infix:50 " ≺ " => OrderedCommRing.lt

/-- Standard-form primal feasibility: `x ≥ 0` and `A x = b`. -/
def PrimalFeasible {m n : Nat} (A : Mat R m n) (b : Vec R m) (x : Vec R n) : Prop :=
  (∀ j, z0 ≼ x j) ∧ matVec A x = b

/-- Farkas infeasibility certificate (simplex-multiplier sign convention):
    `A^T y ≤ 0` and `y^T b > 0`. -/
def FarkasCert {m n : Nat} (A : Mat R m n) (b : Vec R m) (y : Vec R m) : Prop :=
  (∀ j, matVec (matT A) y j ≼ z0) ∧ z0 ≺ dot y b

/-- Negated-sign Farkas certificate (`A^T y ≥ 0` and `y^T b < 0`). -/
def FarkasCertNeg {m n : Nat} (A : Mat R m n) (b : Vec R m) (y : Vec R m) : Prop :=
  (∀ j, z0 ≼ matVec (matT A) y j) ∧ dot y b ≺ z0

/-- **Theorem (Farkas Infeasibility Certificate Soundness — Standard Form)**:
    If `y` satisfies `A^T y ≤ 0` and `y^T b > 0`, then `A x = b, x ≥ 0` has NO solution. -/
theorem farkas_infeasibility_sound {m n : Nat} (A : Mat R m n) (b : Vec R m) (y : Vec R m)
    (hcert : FarkasCert A b y) : ¬ ∃ x : Vec R n, PrimalFeasible A b x := by
  rintro ⟨x, hx_nonneg, hx_eq⟩
  have h1 : dot y b = dot (matVec (matT A) y) x := by
    rw [← hx_eq, dot_matVec_eq_dot_matTVec]
  have hnonpos : dot (matVec (matT A) y) x ≼ z0 :=
    dot_nonpos_of_nonpos_nonneg hcert.1 hx_nonneg
  rw [← h1] at hnonpos
  exact ring_not_le_of_lt hcert.2 hnonpos

/-- Negated-sign Farkas soundness (`A^T y ≥ 0` and `y^T b < 0` implies primal infeasibility). -/
theorem farkas_neg_infeasibility_sound {m n : Nat} (A : Mat R m n) (b : Vec R m) (y : Vec R m)
    (hcert : FarkasCertNeg A b y) : ¬ ∃ x : Vec R n, PrimalFeasible A b x := by
  apply farkas_infeasibility_sound A b (fun i => rneg (y i))
  constructor
  · intro j
    have h1 : matVec (matT A) (fun i => rneg (y i)) j = rneg (matVec (matT A) y j) := by
      unfold matVec matT dot
      calc finSum m (fun i => A i j ⊠ (rneg (y i)))
          = finSum m (fun i => rneg (A i j ⊠ y i)) :=
            finSum_congr (fun i => ring_mul_neg (A i j) (y i))
        _ = rneg (finSum m (fun i => A i j ⊠ y i)) := finSum_neg _
    rw [h1]
    exact ring_neg_nonpos_of_nonneg (hcert.1 j)
  · have h2 : dot (fun i => rneg (y i)) b = rneg (dot y b) := by
      unfold dot
      calc finSum m (fun i => (rneg (y i)) ⊠ b i)
          = finSum m (fun i => rneg (y i ⊠ b i)) :=
            finSum_congr (fun i => ring_neg_mul (y i) (b i))
        _ = rneg (finSum m (fun i => y i ⊠ b i)) := finSum_neg _
    rw [h2]
    apply ring_pos_of_neg_lt_zero
    rw [ring_neg_neg]
    exact hcert.2

/-- Positive scaling invariance of Farkas certificates: if `k > 0`, `k * y` is also a certificate. -/
theorem farkas_cert_scaling {m n : Nat} (A : Mat R m n) (b : Vec R m) (y : Vec R m) (k : R)
    (hk : z0 ≺ k) (hcert : FarkasCert A b y) :
    FarkasCert A b (fun i => k ⊠ y i) := by
  constructor
  · intro j
    have h1 : matVec (matT A) (fun i => k ⊠ y i) j = k ⊠ matVec (matT A) y j := by
      unfold matVec matT dot
      calc finSum m (fun i => A i j ⊠ (k ⊠ y i))
          = finSum m (fun i => k ⊠ (A i j ⊠ y i)) :=
            finSum_congr (fun i => by
              rw [← OrderedCommRing.mul_assoc, OrderedCommRing.mul_comm (A i j) k,
                  OrderedCommRing.mul_assoc])
        _ = k ⊠ finSum m (fun i => A i j ⊠ y i) := finSum_mul_left k _
    rw [h1, OrderedCommRing.mul_comm]
    exact ring_mul_nonpos_of_nonpos_of_nonneg (hcert.1 j) (ring_le_of_lt hk)
  · have h2 : dot (fun i => k ⊠ y i) b = k ⊠ dot y b := by
      unfold dot
      calc finSum m (fun i => (k ⊠ y i) ⊠ b i)
          = finSum m (fun i => k ⊠ (y i ⊠ b i)) :=
            finSum_congr (fun i => OrderedCommRing.mul_assoc k (y i) (b i))
        _ = k ⊠ finSum m (fun i => y i ⊠ b i) := finSum_mul_left k _
    rw [h2]
    exact OrderedCommRing.mul_pos hk hcert.2

/-- Row satisfaction predicate for mixed-sense constraints `A x {≤, =, ≥} b`. -/
def RowSatisfied (s : RevSense) (ax bi : R) : Prop :=
  match s with
  | .le => ax ≼ bi
  | .eq => ax = bi
  | .ge => bi ≼ ax

/-- Mixed-sense primal feasibility matching `rsimplex_primal_residual` in `simplex_revised.zed`. -/
def MixedFeasible {m n : Nat} (A : Mat R m n) (b : Vec R m) (senses : Fin m → RevSense)
    (x : Vec R n) : Prop :=
  (∀ j, z0 ≼ x j) ∧ ∀ i, RowSatisfied (senses i) (matVec A x i) (b i)

/-- Dual sign constraint matching `rsimplex_dual_residual` (`#le -> y ≤ 0`, `#ge -> y ≥ 0`, `#eq -> free`). -/
def DualSignOk (s : RevSense) (yi : R) : Prop :=
  match s with
  | .le => yi ≼ z0
  | .eq => True
  | .ge => z0 ≼ yi

/-- Mixed-sense Farkas infeasibility certificate: dual signs match `senses`, `A^T y ≤ 0`, `y^T b > 0`. -/
def MixedFarkasCert {m n : Nat} (A : Mat R m n) (b : Vec R m) (senses : Fin m → RevSense)
    (y : Vec R m) : Prop :=
  (∀ i, DualSignOk (senses i) (y i)) ∧ (∀ j, matVec (matT A) y j ≼ z0) ∧ z0 ≺ dot y b

/-- Key row-wise inequality: whenever `RowSatisfied s ax bi` and `DualSignOk s yi`,
    we have `yi * bi ≤ yi * ax`. -/
theorem dual_sign_row_mul_le {s : RevSense} {ax bi yi : R}
    (hrow : RowSatisfied s ax bi) (hsgn : DualSignOk s yi) :
    yi ⊠ bi ≼ yi ⊠ ax := by
  cases s with
  | le => exact ring_mul_le_mul_of_nonpos_left hsgn hrow
  | eq => rw [hrow]; exact OrderedCommRing.le_refl _
  | ge => exact ring_mul_le_mul_of_nonneg_left hsgn hrow

/-- **Theorem (Mixed-Sense Farkas Infeasibility Soundness)**:
    A mixed-sense Farkas certificate (`y_i ≤ 0` for `#le`, `y_i ≥ 0` for `#ge`, free for `#eq`,
    `A^T y ≤ 0`, `y^T b > 0`) proves `¬ ∃ x ≥ 0, A x {≤, =, ≥} b`. -/
theorem mixed_farkas_infeasibility_sound {m n : Nat} (A : Mat R m n) (b : Vec R m)
    (senses : Fin m → RevSense) (y : Vec R m) (hcert : MixedFarkasCert A b senses y) :
    ¬ ∃ x : Vec R n, MixedFeasible A b senses x := by
  rintro ⟨x, hx_nn, hx_rows⟩
  have h1 : dot y b ≼ dot y (matVec A x) :=
    finSum_le_finSum (fun i => dual_sign_row_mul_le (hx_rows i) (hcert.1 i))
  rw [dot_matVec_eq_dot_matTVec] at h1
  have h2 : dot (matVec (matT A) y) x ≼ z0 :=
    dot_nonpos_of_nonpos_nonneg hcert.2.1 hx_nn
  have h3 : dot y b ≼ z0 := OrderedCommRing.le_trans h1 h2
  exact ring_not_le_of_lt hcert.2.2 h3

/-- Row-scaled matrix matching `build_aug_model` in `simplex_revised.zed` (`A'[i,j] = A[i,j] * s_i`). -/
def scaleRowsMat {m n : Nat} (A : Mat R m n) (rowSign : Vec R m) : Mat R m n :=
  fun i j => A i j ⊠ rowSign i

/-- Row-scaled RHS (`b'[i] = b[i] * s_i`). -/
def scaleRowsVec {m : Nat} (b rowSign : Vec R m) : Vec R m :=
  fun i => b i ⊠ rowSign i

/-- Canonicalized senses (`flipSense` when `rowSign i < 0`). -/
def canonicalSenses {m : Nat} (senses : Fin m → RevSense) (negMask : Fin m → Bool) :
    Fin m → RevSense :=
  fun i => if negMask i then flipSense (senses i) else senses i

/-- Row-sign scaling predicate matching `row_sign` in `build_aug_model`:
    `negMask i = true` iff `rowSign i < 0`, else `0 < rowSign i`. -/
def ValidRowSigns {m : Nat} (rowSign : Vec R m) (negMask : Fin m → Bool) : Prop :=
  ∀ i, if negMask i then rowSign i ≺ z0 else z0 ≺ rowSign i

/-- **Theorem (Row-Sign Canonicalization Preserves Primal Feasibility)**:
    Scaling each row `i` by `rowSign i ≠ 0` and flipping `#le ↔ #ge` whenever `rowSign i < 0`
    preserves `MixedFeasible` (forward direction). -/
theorem row_sign_canonicalize_preserves_feasibility {m n : Nat}
    (A : Mat R m n) (b : Vec R m) (senses : Fin m → RevSense)
    (rowSign : Vec R m) (negMask : Fin m → Bool)
    (hvalid : ValidRowSigns rowSign negMask)
    {x : Vec R n} (hfeas : MixedFeasible A b senses x) :
    MixedFeasible (scaleRowsMat A rowSign) (scaleRowsVec b rowSign)
      (canonicalSenses senses negMask) x := by
  refine ⟨hfeas.1, fun i => ?_⟩
  have hmv : matVec (scaleRowsMat A rowSign) x i = rowSign i ⊠ matVec A x i := by
    unfold matVec scaleRowsMat dot
    calc finSum n (fun j => (A i j ⊠ rowSign i) ⊠ x j)
        = finSum n (fun j => rowSign i ⊠ (A i j ⊠ x j)) :=
          finSum_congr (fun j => by
            rw [OrderedCommRing.mul_comm (A i j) (rowSign i), OrderedCommRing.mul_assoc])
      _ = rowSign i ⊠ finSum n (fun j => A i j ⊠ x j) := finSum_mul_left (rowSign i) _
  have hbi : scaleRowsVec b rowSign i = rowSign i ⊠ b i :=
    OrderedCommRing.mul_comm (b i) (rowSign i)
  rw [hmv, hbi]
  have hs := hvalid i
  have hr := hfeas.2 i
  unfold canonicalSenses
  cases hmask : negMask i
  · simp only [hmask, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    have hnn : z0 ≼ rowSign i := ring_le_of_lt hs
    cases hsense : senses i <;> rw [hsense] at hr
    · exact ring_mul_le_mul_of_nonneg_left hnn hr
    · show rowSign i ⊠ matVec A x i = rowSign i ⊠ b i
      rw [hr]
    · exact ring_mul_le_mul_of_nonneg_left hnn hr
  · simp only [hmask, ↓reduceIte] at hs ⊢
    have hnp : rowSign i ≼ z0 := ring_le_of_lt hs
    cases hsense : senses i <;> rw [hsense] at hr
    · exact ring_mul_le_mul_of_nonpos_left hnp hr
    · show rowSign i ⊠ matVec A x i = rowSign i ⊠ b i
      rw [hr]
    · exact ring_mul_le_mul_of_nonpos_left hnp hr

/-- **Theorem (Dual Unscaling of Farkas Certificate)**:
    Matching `dual[i] = pi[i] * row_sign[i]` in `simplex_revised.zed`:
    if `pi` is a mixed-sense Farkas certificate for the canonicalized system,
    then `y[i] = pi[i] * rowSign[i]` is a valid `MixedFarkasCert` for the original system! -/
theorem row_sign_unscale_farkas_cert {m n : Nat}
    (A : Mat R m n) (b : Vec R m) (senses : Fin m → RevSense)
    (rowSign : Vec R m) (negMask : Fin m → Bool)
    (hvalid : ValidRowSigns rowSign negMask)
    (pi : Vec R m)
    (hcert : MixedFarkasCert (scaleRowsMat A rowSign) (scaleRowsVec b rowSign)
      (canonicalSenses senses negMask) pi) :
    MixedFarkasCert A b senses (fun i => pi i ⊠ rowSign i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hs := hvalid i
    have hp := hcert.1 i
    unfold canonicalSenses at hp
    cases hmask : negMask i
    · simp only [hmask, Bool.false_eq_true, ↓reduceIte] at hs hp
      have hnn : z0 ≼ rowSign i := ring_le_of_lt hs
      cases hsense : senses i
      · rw [hsense] at hp
        exact ring_mul_nonpos_of_nonpos_of_nonneg hp hnn
      · trivial
      · rw [hsense] at hp
        exact OrderedCommRing.mul_nonneg hp hnn
    · simp only [hmask, ↓reduceIte] at hs hp
      have hnp : rowSign i ≼ z0 := ring_le_of_lt hs
      cases hsense : senses i
      · rw [hsense] at hp
        show pi i ⊠ rowSign i ≼ z0
        rw [OrderedCommRing.mul_comm]
        exact ring_mul_nonpos_of_nonpos_of_nonneg hnp hp
      · trivial
      · rw [hsense] at hp
        show z0 ≼ pi i ⊠ rowSign i
        have h1 := OrderedCommRing.mul_nonneg (ring_neg_nonneg_of_nonpos hp)
          (ring_neg_nonneg_of_nonpos hnp)
        rw [ring_neg_mul_neg] at h1
        exact h1
  · intro j
    have heq : matVec (matT A) (fun i => pi i ⊠ rowSign i) j =
        matVec (matT (scaleRowsMat A rowSign)) pi j := by
      unfold matVec matT scaleRowsMat dot
      apply finSum_congr
      intro i
      dsimp only
      rw [OrderedCommRing.mul_assoc, OrderedCommRing.mul_comm (pi i) (rowSign i),
          ← OrderedCommRing.mul_assoc]
    rw [heq]
    exact hcert.2.1 j
  · have heq : dot (fun i => pi i ⊠ rowSign i) b = dot pi (scaleRowsVec b rowSign) := by
      unfold dot scaleRowsVec
      apply finSum_congr
      intro i
      dsimp only
      rw [OrderedCommRing.mul_assoc, OrderedCommRing.mul_comm (rowSign i) (b i)]
    rw [heq]
    exact hcert.2.2

end FarkasTheorems

/-! ## Section 4: Revised Simplex Phase-I Feasibility & Farkas Soundness (CLAUDE_AUDIT N18) -/

section RevisedSimplexPhaseI

variable {R : Type} [OrderedCommRing R]

local notation "z0" => OrderedCommRing.zero (R := R)
local notation "o1" => OrderedCommRing.one (R := R)
local infixl:65 " ⊞ " => OrderedCommRing.add
local infixl:70 " ⊠ " => OrderedCommRing.mul
local prefix:75 "rneg " => OrderedCommRing.neg
local infixl:65 " ⊟ " => OrderedCommRing.sub
local infix:50 " ≼ " => OrderedCommRing.le
local infix:50 " ≺ " => OrderedCommRing.lt

/-- Phase-I cost vector `c_p1`: `0` on real columns `j < nReal`, `1` on artificial columns `j ≥ nReal`.
    Matches `c_p1 = for j in 0..<total_cols { if j >= n_real { 1.0 } else { 0.0 } }` in
    `simplex_revised.zed`. -/
def phase1Cost (nReal nArt : Nat) : Vec R (nReal + nArt) :=
  fun j => if j.val < nReal then z0 else o1

/-- Real submatrix `A_real` extracted from the first `nReal` columns of `A_aug`. -/
def realSubMat {m nReal nArt : Nat} (A_aug : Mat R m (nReal + nArt)) : Mat R m nReal :=
  fun i j => A_aug i (Fin.castAdd nArt j)

/-- Basis submatrix `B` whose `k`-th column is column `B_idx k` of `A_aug`. -/
def basisMat {m total : Nat} (A_aug : Mat R m total) (B_idx : Fin m → Fin total) : Mat R m m :=
  fun i k => A_aug i (B_idx k)

/-- Basic cost vector `c_B[k] = c[B_idx[k]]`. -/
def basicCost {m total : Nat} (c : Vec R total) (B_idx : Fin m → Fin total) : Vec R m :=
  fun k => c (B_idx k)

/-- BTRAN simplex multipliers `pi = (B^{-1})^T c_B` (i.e. `pi^T = c_B^T B^{-1}`),
    matching `btran` in `simplex_revised_helpers.zed`. -/
def btran {m : Nat} (B_inv : Mat R m m) (c_B : Vec R m) : Vec R m :=
  matVec (matT B_inv) c_B

/-- Basic primal vector `x_B = B^{-1} b`, matching `mat_vec_mul(b_inv, m, b_canon)`. -/
def basicPrimal {m : Nat} (B_inv : Mat R m m) (b : Vec R m) : Vec R m :=
  matVec B_inv b

/-- Reduced cost `r_j = c_j - pi^T A_aug[:, j]`, matching `col_reduced_cost` in
    `simplex_revised_helpers.zed`. -/
def reducedCost {m total : Nat} (A_aug : Mat R m total) (c : Vec R total)
    (pi : Vec R m) (j : Fin total) : R :=
  c j ⊟ matVec (matT A_aug) pi j

/-- Phase-I artificial objective `c_B^T x_B = ∑_{i : B_idx[i] ≥ nReal} x_B[i]`,
    matching `phase1_violation` when `x_B ≥ 0`. -/
def phase1Obj {m nReal nArt : Nat} (B_idx : Fin m → Fin (nReal + nArt)) (xb : Vec R m) : R :=
  dot (basicCost (phase1Cost (R := R) nReal nArt) B_idx) xb

/-- **Theorem (BTRAN-RHS Strong Duality Identity)**:
    Unconditionally for ANY `B_inv`, `c_B`, `b`,
    `pi^T b = (B_inv^T c_B)^T b = c_B^T (B_inv b) = c_B^T x_B`. -/
theorem btran_dot_rhs_eq_basic_obj {m : Nat} (B_inv : Mat R m m) (c_B b : Vec R m) :
    dot (btran B_inv c_B) b = dot c_B (basicPrimal B_inv b) := by
  unfold btran basicPrimal
  rw [← dot_matVec_eq_dot_matTVec]

/-- **Theorem (Vanishing Basic Reduced Costs)**:
    When `B_inv` is a left inverse of `B = basisMat A_aug B_idx` (`B_inv * B = I_m`),
    every basic column `B_idx k` has exact reduced cost `0`. -/
theorem basic_reduced_cost_zero {m total : Nat} (A_aug : Mat R m total)
    (c : Vec R total) (B_idx : Fin m → Fin total) (B_inv : Mat R m m)
    (hinv : matMul B_inv (basisMat A_aug B_idx) = idMat m) (k : Fin m) :
    reducedCost A_aug c (btran B_inv (basicCost c B_idx)) (B_idx k) = z0 := by
  unfold reducedCost btran
  have hcol : matVec (matT A_aug) (matVec (matT B_inv) (basicCost c B_idx)) (B_idx k) =
      c (B_idx k) := by
    have h1 : matVec (matT A_aug) (matVec (matT B_inv) (basicCost c B_idx)) (B_idx k) =
        dot (basicCost c B_idx) (fun r => matMul B_inv (basisMat A_aug B_idx) r k) := by
      unfold matVec matT matMul basisMat dot
      calc finSum m (fun i => A_aug i (B_idx k) ⊠ finSum m (fun r => B_inv r i ⊠ basicCost c B_idx r))
          = finSum m (fun i => finSum m (fun r => A_aug i (B_idx k) ⊠ (B_inv r i ⊠ basicCost c B_idx r))) :=
            finSum_congr (fun i => (finSum_mul_left _ _).symm)
        _ = finSum m (fun r => finSum m (fun i => A_aug i (B_idx k) ⊠ (B_inv r i ⊠ basicCost c B_idx r))) :=
            finSum_comm _
        _ = finSum m (fun r => finSum m (fun i => basicCost c B_idx r ⊠ (B_inv r i ⊠ A_aug i (B_idx k)))) :=
            finSum_congr (fun r => finSum_congr (fun i => by
              rw [OrderedCommRing.mul_comm (B_inv r i) (basicCost c B_idx r),
                  ← OrderedCommRing.mul_assoc,
                  OrderedCommRing.mul_comm (A_aug i (B_idx k)) (basicCost c B_idx r),
                  OrderedCommRing.mul_assoc,
                  OrderedCommRing.mul_comm (A_aug i (B_idx k)) (B_inv r i)]))
        _ = finSum m (fun r => basicCost c B_idx r ⊠ finSum m (fun i => B_inv r i ⊠ A_aug i (B_idx k))) :=
            finSum_congr (fun r => finSum_mul_left _ _)
    rw [h1, hinv]
    unfold dot idMat basicCost
    have h2 : finSum m (fun r => c (B_idx r) ⊠ (if r = k then o1 else z0)) =
        finSum m (fun r => if r = k then c (B_idx k) else z0) := by
      apply finSum_congr
      intro r
      by_cases hrk : r = k
      · subst hrk; simp [ring_mul_one]
      · simp [hrk, ring_mul_zero]
    rw [h2, finSum_ite_eq]
  rw [hcol, ring_sub_self]

/-- **Theorem (Phase-I Weak Duality)**:
    For any Phase-I dual-feasible multipliers `pi` (`∀ j, 0 ≤ r_j`) and any Phase-I
    primal-feasible `x_aug ≥ 0, A_aug x_aug = b`, `pi^T b ≤ c_p1^T x_aug`. -/
theorem phase1_weak_duality {m nReal nArt : Nat}
    (A_aug : Mat R m (nReal + nArt)) (b : Vec R m)
    (pi : Vec R m) (x_aug : Vec R (nReal + nArt))
    (hdual : ∀ j, z0 ≼ reducedCost A_aug (phase1Cost nReal nArt) pi j)
    (hfeas : PrimalFeasible A_aug b x_aug) :
    dot pi b ≼ dot (phase1Cost nReal nArt) x_aug := by
  rw [← hfeas.2, dot_matVec_eq_dot_matTVec]
  apply finSum_le_finSum
  intro j
  have hr : matVec (matT A_aug) pi j ≼ phase1Cost (R := R) nReal nArt j :=
    ring_le_of_sub_nonneg (hdual j)
  rw [OrderedCommRing.mul_comm _ (x_aug j), OrderedCommRing.mul_comm _ (x_aug j)]
  exact ring_mul_le_mul_of_nonneg_left (hfeas.1 j) hr

/-- **Theorem (Phase-I Objective Nonnegativity / Boundedness Below by 0)**:
    Every Phase-I feasible solution `x_aug ≥ 0` has artificial objective `≥ 0`. -/
theorem phase1_obj_nonneg {nReal nArt : Nat} (x_aug : Vec R (nReal + nArt))
    (hnn : ∀ j, z0 ≼ x_aug j) (h01 : z0 ≼ (o1 : R)) :
    z0 ≼ dot (phase1Cost (R := R) nReal nArt) x_aug := by
  apply dot_nonneg_of_nonneg _ hnn
  intro j
  unfold phase1Cost
  by_cases hj : j.val < nReal
  · simp [hj]; exact OrderedCommRing.le_refl z0
  · simp [hj]; exact h01

/-- **Theorem (Phase-I Optimal Basis Extracts a Valid Farkas Certificate)**:
    If Phase-I terminates at a basis `(B_idx, B_inv)` where all real columns have
    nonnegative reduced cost `r_j ≥ 0` (`j < nReal`) and `phase1Obj > 0`, then
    `pi = btran B_inv c_B` is a valid `FarkasCert (realSubMat A_aug) b pi`. -/
theorem phase1_optimal_farkas_cert {m nReal nArt : Nat}
    (A_aug : Mat R m (nReal + nArt)) (b : Vec R m)
    (B_idx : Fin m → Fin (nReal + nArt)) (B_inv : Mat R m m)
    (hopt_real : ∀ j : Fin nReal,
      z0 ≼ reducedCost A_aug (phase1Cost nReal nArt)
        (btran B_inv (basicCost (phase1Cost nReal nArt) B_idx)) (Fin.castAdd nArt j))
    (hpos : z0 ≺ phase1Obj (R := R) B_idx (basicPrimal B_inv b)) :
    FarkasCert (realSubMat A_aug) b
      (btran B_inv (basicCost (phase1Cost nReal nArt) B_idx)) := by
  constructor
  · intro j
    have hr := hopt_real j
    unfold reducedCost phase1Cost at hr
    have hlt : (Fin.castAdd nArt j).val < nReal := j.isLt
    simp only [hlt, ↓reduceIte] at hr
    have hle : matVec (matT A_aug) (btran B_inv (basicCost (phase1Cost nReal nArt) B_idx))
        (Fin.castAdd nArt j) ≼ z0 := ring_le_of_sub_nonneg hr
    exact hle
  · rw [btran_dot_rhs_eq_basic_obj]
    exact hpos

/-- **MAIN THEOREM (CLAUDE_AUDIT N18 — Revised Simplex Phase-I Infeasibility Soundness)**:
    If Phase-I terminates with dual-optimal real reduced costs (`r_j ≥ 0` for all `j < nReal`)
    and strictly positive artificial objective `phase1Obj > 0`, then the primal system
    `A_real x = b, x ≥ 0` is **provably infeasible** (`¬ ∃ x ≥ 0, A_real x = b`). -/
theorem phase1_positive_obj_implies_primal_infeasible {m nReal nArt : Nat}
    (A_aug : Mat R m (nReal + nArt)) (b : Vec R m)
    (B_idx : Fin m → Fin (nReal + nArt)) (B_inv : Mat R m m)
    (hopt_real : ∀ j : Fin nReal,
      z0 ≼ reducedCost A_aug (phase1Cost nReal nArt)
        (btran B_inv (basicCost (phase1Cost nReal nArt) B_idx)) (Fin.castAdd nArt j))
    (hpos : z0 ≺ phase1Obj (R := R) B_idx (basicPrimal B_inv b)) :
    ¬ ∃ x : Vec R nReal, PrimalFeasible (realSubMat A_aug) b x :=
  farkas_infeasibility_sound (realSubMat A_aug) b _
    (phase1_optimal_farkas_cert A_aug b B_idx B_inv hopt_real hpos)

/-- **Scaled-Inverse Phase-I Infeasibility Soundness (Division-Free Adjugate Form)**:
    When `B_inv_scaled * B = d * I_m` with `d > 0` (e.g., exact integer adjugate over `Int`),
    nonnegative real reduced costs for `pi_scaled = btran B_inv_scaled c_B` and positive
    scaled artificial objective `phase1Obj B_idx (B_inv_scaled * b) > 0` directly prove
    `¬ ∃ x ≥ 0, A_real x = b` without any division! -/
theorem phase1_scaled_positive_obj_implies_primal_infeasible {m nReal nArt : Nat}
    (A_aug : Mat R m (nReal + nArt)) (b : Vec R m)
    (B_idx : Fin m → Fin (nReal + nArt)) (B_inv_scaled : Mat R m m)
    (hopt_real : ∀ j : Fin nReal,
      matVec (matT A_aug) (btran B_inv_scaled (basicCost (phase1Cost nReal nArt) B_idx))
        (Fin.castAdd nArt j) ≼ z0)
    (hpos : z0 ≺ phase1Obj (R := R) B_idx (basicPrimal B_inv_scaled b)) :
    ¬ ∃ x : Vec R nReal, PrimalFeasible (realSubMat A_aug) b x := by
  apply farkas_infeasibility_sound (realSubMat A_aug) b
    (btran B_inv_scaled (basicCost (phase1Cost nReal nArt) B_idx))
  refine ⟨hopt_real, ?_⟩
  rw [btran_dot_rhs_eq_basic_obj]
  exact hpos

/-- **Theorem (Phase-I Feasibility Converse)**:
    If the primal system `A_real x = b, x ≥ 0` IS feasible, then for ANY Phase-I
    dual-optimal basis (`r_j ≥ 0` for real columns) with `xb ≥ 0` and `0 ≤ 1`,
    the Phase-I artificial objective MUST be `0`. -/
theorem primal_feasible_implies_phase1_opt_zero {m nReal nArt : Nat}
    (A_aug : Mat R m (nReal + nArt)) (b : Vec R m)
    (B_idx : Fin m → Fin (nReal + nArt)) (B_inv : Mat R m m)
    (h01 : z0 ≼ (o1 : R))
    (hxb_nn : ∀ i, z0 ≼ basicPrimal B_inv b i)
    (hopt_real : ∀ j : Fin nReal,
      z0 ≼ reducedCost A_aug (phase1Cost nReal nArt)
        (btran B_inv (basicCost (phase1Cost nReal nArt) B_idx)) (Fin.castAdd nArt j))
    (hfeas : ∃ x : Vec R nReal, PrimalFeasible (realSubMat A_aug) b x) :
    phase1Obj (R := R) B_idx (basicPrimal B_inv b) = z0 := by
  have hobj_nn : z0 ≼ phase1Obj (R := R) B_idx (basicPrimal B_inv b) := by
    apply dot_nonneg_of_nonneg _ hxb_nn
    intro i
    unfold basicCost phase1Cost
    by_cases hi : (B_idx i).val < nReal
    · simp [hi]; exact OrderedCommRing.le_refl z0
    · simp [hi]; exact h01
  rcases hfeas with ⟨x, hx_nn, hx_eq⟩
  have hpi_le : dot (btran B_inv (basicCost (phase1Cost nReal nArt) B_idx)) b ≼ z0 := by
    rw [← hx_eq, dot_matVec_eq_dot_matTVec]
    apply dot_nonpos_of_nonpos_nonneg _ hx_nn
    intro j
    have hr := hopt_real j
    unfold reducedCost phase1Cost at hr
    have hlt : (Fin.castAdd nArt j).val < nReal := j.isLt
    simp only [hlt, ↓reduceIte] at hr
    exact ring_le_of_sub_nonneg hr
  rw [btran_dot_rhs_eq_basic_obj] at hpi_le
  exact OrderedCommRing.le_antisymm hpi_le hobj_nn

/-- Extract real primal solution `x_real` from a Phase-I basic solution `(B_idx, xb)`
    by summing `xb[i]` over basis rows mapped to real column `j`. -/
def extractRealPrimal {m nReal nArt : Nat}
    (B_idx : Fin m → Fin (nReal + nArt)) (xb : Vec R m) : Vec R nReal :=
  fun j => finSum m (fun i => if B_idx i = Fin.castAdd nArt j then xb i else z0)

/-- **Theorem (Phase-I Zero-Objective Feasibility Soundness)**:
    If `B * xb = b`, `xb ≥ 0`, `0 ≤ 1`, and `phase1Obj B_idx xb = 0`, then:
    (1) Every basic artificial variable is strictly `0`;
    (2) The extracted real vector `x_real = extractRealPrimal B_idx xb` satisfies
        `PrimalFeasible (realSubMat A_aug) b x_real` (`x_real ≥ 0` and `A_real x_real = b`)! -/
theorem phase1_zero_obj_extracts_feasible {m nReal nArt : Nat}
    (A_aug : Mat R m (nReal + nArt)) (b : Vec R m)
    (B_idx : Fin m → Fin (nReal + nArt)) (xb : Vec R m)
    (h01 : z0 ≼ (o1 : R))
    (hxb_nn : ∀ i, z0 ≼ xb i)
    (hbasic_eq : matVec (basisMat A_aug B_idx) xb = b)
    (hzero : phase1Obj (R := R) B_idx xb = z0) :
    (∀ i, ¬ (B_idx i).val < nReal → xb i = z0) ∧
    PrimalFeasible (realSubMat A_aug) b (extractRealPrimal B_idx xb) := by
  have hterm_nn : ∀ i, z0 ≼ basicCost (phase1Cost (R := R) nReal nArt) B_idx i ⊠ xb i := by
    intro i
    apply OrderedCommRing.mul_nonneg _ (hxb_nn i)
    unfold basicCost phase1Cost
    by_cases hi : (B_idx i).val < nReal
    · simp [hi]; exact OrderedCommRing.le_refl z0
    · simp [hi]; exact h01
  have hterm_zero := finSum_eq_zero_of_nonneg hterm_nn hzero
  have hart_zero : ∀ i, ¬ (B_idx i).val < nReal → xb i = z0 := by
    intro i hge
    have hi := hterm_zero i
    unfold basicCost phase1Cost at hi
    simp only [hge, ↓reduceIte, OrderedCommRing.one_mul] at hi
    exact hi
  refine ⟨hart_zero, ?_, ?_⟩
  · intro j
    apply finSum_nonneg
    intro i
    by_cases h : B_idx i = Fin.castAdd nArt j
    · simp [h, hxb_nn i]
    · simp [h]; exact OrderedCommRing.le_refl z0
  · funext row
    have hrow := congrFun hbasic_eq row
    rw [← hrow]
    unfold matVec realSubMat extractRealPrimal basisMat dot
    calc finSum nReal (fun j =>
            A_aug row (Fin.castAdd nArt j) ⊠
              finSum m (fun i => if B_idx i = Fin.castAdd nArt j then xb i else z0))
        = finSum nReal (fun j =>
            finSum m (fun i =>
              A_aug row (Fin.castAdd nArt j) ⊠
                (if B_idx i = Fin.castAdd nArt j then xb i else z0))) :=
          finSum_congr (fun j => (finSum_mul_left _ _).symm)
      _ = finSum m (fun i =>
            finSum nReal (fun j =>
              A_aug row (Fin.castAdd nArt j) ⊠
                (if B_idx i = Fin.castAdd nArt j then xb i else z0))) :=
          finSum_comm _
      _ = finSum m (fun i => A_aug row (B_idx i) ⊠ xb i) := by
          apply finSum_congr
          intro i
          by_cases hi : (B_idx i).val < nReal
          · let j0 : Fin nReal := ⟨(B_idx i).val, hi⟩
            have hbi : B_idx i = Fin.castAdd nArt j0 := Fin.ext rfl
            have hsum_eq : finSum nReal (fun j =>
                A_aug row (Fin.castAdd nArt j) ⊠
                  (if B_idx i = Fin.castAdd nArt j then xb i else z0)) =
                finSum nReal (fun j => if j = j0 then A_aug row (B_idx i) ⊠ xb i else z0) := by
              apply finSum_congr
              intro j
              by_cases hjj : j = j0
              · subst hjj
                simp [hbi]
              · have hne : B_idx i ≠ Fin.castAdd nArt j := by
                  rw [hbi]
                  intro heq
                  exact hjj (Fin.ext (congrArg Fin.val heq).symm)
                simp [hjj, hne, ring_mul_zero]
            rw [hsum_eq, finSum_ite_eq]
          · have hxbi : xb i = z0 := hart_zero i hi
            rw [hxbi, ring_mul_zero]
            calc finSum nReal (fun j =>
                    A_aug row (Fin.castAdd nArt j) ⊠
                      (if B_idx i = Fin.castAdd nArt j then z0 else z0))
                = finSum nReal (fun _ => z0) := by
                  apply finSum_congr
                  intro j
                  by_cases h : B_idx i = Fin.castAdd nArt j <;> simp [h, ring_mul_zero]
              _ = z0 := finSum_zero nReal

end RevisedSimplexPhaseI

/-- **Exact Rational Field Specialization (`RatQ`)**:
    Over the exact rational field `RatQ`, Phase-I optimality with positive artificial objective
    proves `¬ ∃ x : Vec RatQ nReal, PrimalFeasible (realSubMat A_aug) b x`. -/
theorem phase1_positive_obj_implies_primal_infeasible_ratq {m nReal nArt : Nat}
    (A_aug : Mat RatQ m (nReal + nArt)) (b : Vec RatQ m)
    (B_idx : Fin m → Fin (nReal + nArt)) (B_inv : Mat RatQ m m)
    (hopt_real : ∀ j : Fin nReal,
      OrderedCommRing.le OrderedCommRing.zero
        (reducedCost A_aug (phase1Cost nReal nArt)
          (btran B_inv (basicCost (phase1Cost nReal nArt) B_idx)) (Fin.castAdd nArt j)))
    (hpos : OrderedCommRing.lt OrderedCommRing.zero
      (phase1Obj (R := RatQ) B_idx (basicPrimal B_inv b))) :
    ¬ ∃ x : Vec RatQ nReal, PrimalFeasible (realSubMat A_aug) b x :=
  phase1_positive_obj_implies_primal_infeasible A_aug b B_idx B_inv hopt_real hpos

/-! ## Section 5: Phase-II Weak Duality, Strong Duality, KKT & Maximization Soundness -/

section PhaseIIDuality

variable {R : Type} [OrderedCommRing R]

local notation "z0" => OrderedCommRing.zero (R := R)
local notation "o1" => OrderedCommRing.one (R := R)
local infixl:65 " ⊞ " => OrderedCommRing.add
local infixl:70 " ⊠ " => OrderedCommRing.mul
local prefix:75 "rneg " => OrderedCommRing.neg
local infixl:65 " ⊟ " => OrderedCommRing.sub
local infix:50 " ≼ " => OrderedCommRing.le
local infix:50 " ≺ " => OrderedCommRing.lt

/-- Dual feasibility for minimization LP `min c^T x` s.t. `A x {≤, =, ≥} b, x ≥ 0`,
    matching `rsimplex_dual_residual` in `simplex_revised.zed`. -/
def MixedDualFeasible {m n : Nat} (A : Mat R m n) (c : Vec R n)
    (senses : Fin m → RevSense) (y : Vec R m) : Prop :=
  (∀ i, DualSignOk (senses i) (y i)) ∧ ∀ j, matVec (matT A) y j ≼ c j

/-- **Theorem (Standard-Form LP Weak Duality)**:
    For any primal feasible `x` (`A x = b, x ≥ 0`) and dual feasible `y` (`A^T y ≤ c`),
    `y^T b ≤ c^T x`. -/
theorem lp_weak_duality_standard {m n : Nat} (A : Mat R m n) (b : Vec R m) (c : Vec R n)
    (x : Vec R n) (y : Vec R m)
    (hprimal : PrimalFeasible A b x)
    (hdual : ∀ j, matVec (matT A) y j ≼ c j) :
    dot y b ≼ dot c x := by
  rw [← hprimal.2, dot_matVec_eq_dot_matTVec]
  apply finSum_le_finSum
  intro j
  rw [OrderedCommRing.mul_comm _ (x j), OrderedCommRing.mul_comm _ (x j)]
  exact ring_mul_le_mul_of_nonneg_left (hprimal.1 j) (hdual j)

/-- **Theorem (Mixed-Sense LP Weak Duality)**:
    For any `MixedFeasible A b senses x` and `MixedDualFeasible A c senses y`,
    `y^T b ≤ c^T x`. -/
theorem lp_weak_duality_mixed {m n : Nat} (A : Mat R m n) (b : Vec R m) (c : Vec R n)
    (senses : Fin m → RevSense) (x : Vec R n) (y : Vec R m)
    (hprimal : MixedFeasible A b senses x)
    (hdual : MixedDualFeasible A c senses y) :
    dot y b ≼ dot c x := by
  have h1 : dot y b ≼ dot y (matVec A x) :=
    finSum_le_finSum (fun i => dual_sign_row_mul_le (hprimal.2 i) (hdual.1 i))
  rw [dot_matVec_eq_dot_matTVec] at h1
  have h2 : dot (matVec (matT A) y) x ≼ dot c x := by
    apply finSum_le_finSum
    intro j
    rw [OrderedCommRing.mul_comm _ (x j), OrderedCommRing.mul_comm _ (x j)]
    exact ring_mul_le_mul_of_nonneg_left (hprimal.1 j) (hdual.2 j)
  exact OrderedCommRing.le_trans h1 h2

/-- **Theorem (Strong Duality / Zero Duality Gap Implies Global Primal & Dual Optimality)**:
    Matching `DualCertificate` in `simplex_revised.zed`: if `x` is primal feasible, `y` is
    dual feasible, and `c^T x = y^T b`, then `x` globally minimizes `c^T x'` and `y` globally
    maximizes `y'^T b`. -/
theorem lp_strong_duality_optimal_mixed {m n : Nat} (A : Mat R m n) (b : Vec R m) (c : Vec R n)
    (senses : Fin m → RevSense) (x : Vec R n) (y : Vec R m)
    (hprimal : MixedFeasible A b senses x)
    (hdual : MixedDualFeasible A c senses y)
    (hgap : dot c x = dot y b) :
    (∀ x', MixedFeasible A b senses x' → dot c x ≼ dot c x') ∧
    (∀ y', MixedDualFeasible A c senses y' → dot y' b ≼ dot y b) := by
  constructor
  · intro x' hx'
    rw [hgap]
    exact lp_weak_duality_mixed A b c senses x' y hx' hdual
  · intro y' hy'
    rw [← hgap]
    exact lp_weak_duality_mixed A b c senses x y' hprimal hy'

/-- Exact complementary slackness conditions matching `rsimplex_comp_slackness` in
    `simplex_revised.zed`. -/
def CompSlackness {m n : Nat} (A : Mat R m n) (b : Vec R m) (c : Vec R n)
    (x : Vec R n) (y : Vec R m) : Prop :=
  (∀ i, y i ⊠ (b i ⊟ matVec A x i) = z0) ∧
  (∀ j, x j ⊠ (c j ⊟ matVec (matT A) y j) = z0)

/-- **Theorem (KKT Complementary Slackness Implies Zero Duality Gap & Global Optimality)**:
    Primal feasibility + dual feasibility + complementary slackness implies `c^T x = y^T b`
    and global optimality of both `x` and `y`. -/
theorem lp_kkt_comp_slackness_implies_strong_duality {m n : Nat}
    (A : Mat R m n) (b : Vec R m) (c : Vec R n) (senses : Fin m → RevSense)
    (x : Vec R n) (y : Vec R m)
    (hprimal : MixedFeasible A b senses x)
    (hdual : MixedDualFeasible A c senses y)
    (hcs : CompSlackness A b c x y) :
    dot c x = dot y b ∧
    (∀ x', MixedFeasible A b senses x' → dot c x ≼ dot c x') := by
  have hrow_eq : dot y b = dot y (matVec A x) := by
    apply ring_eq_of_sub_eq_zero
    unfold dot
    rw [← finSum_sub]
    calc finSum m (fun i => (y i ⊠ b i) ⊟ (y i ⊠ matVec A x i))
        = finSum m (fun i => y i ⊠ (b i ⊟ matVec A x i)) :=
          finSum_congr (fun i => (ring_mul_sub _ _ _).symm)
      _ = finSum m (fun _ => z0) := finSum_congr hcs.1
      _ = z0 := finSum_zero m
  have hcol_eq : dot c x = dot (matVec (matT A) y) x := by
    apply ring_eq_of_sub_eq_zero
    unfold dot
    rw [← finSum_sub]
    calc finSum n (fun j => (c j ⊠ x j) ⊟ (matVec (matT A) y j ⊠ x j))
        = finSum n (fun j => x j ⊠ (c j ⊟ matVec (matT A) y j)) :=
          finSum_congr (fun j => by
            rw [← ring_sub_mul, OrderedCommRing.mul_comm])
      _ = finSum n (fun _ => z0) := finSum_congr hcs.2
      _ = z0 := finSum_zero n
  have hgap : dot c x = dot y b := by
    rw [hcol_eq, ← dot_matVec_eq_dot_matTVec, ← hrow_eq]
  exact ⟨hgap, (lp_strong_duality_optimal_mixed A b c senses x y hprimal hdual hgap).1⟩

/-- **Theorem (Maximization Reduction Soundness)**:
    Matching `rsimplex_solve_max` in `simplex_revised.zed`: an optimal solution `x` to
    `min (-c)^T x` globally maximizes `c^T x` over the same feasible region. -/
theorem lp_max_reduction_sound {m n : Nat} (A : Mat R m n) (b : Vec R m) (c : Vec R n)
    (senses : Fin m → RevSense) (x : Vec R n)
    (hmin : ∀ x', MixedFeasible A b senses x' →
      dot (fun j => rneg (c j)) x ≼ dot (fun j => rneg (c j)) x') :
    ∀ x', MixedFeasible A b senses x' → dot c x' ≼ dot c x := by
  intro x' hx'
  have h := hmin x' hx'
  have hneg : ∀ v : Vec R n, dot (fun j => rneg (c j)) v = rneg (dot c v) := by
    intro v
    unfold dot
    calc finSum n (fun j => (rneg (c j)) ⊠ v j)
        = finSum n (fun j => rneg (c j ⊠ v j)) := finSum_congr (fun j => ring_neg_mul _ _)
      _ = rneg (finSum n (fun j => c j ⊠ v j)) := finSum_neg _
  rw [hneg x, hneg x'] at h
  have h2 := ring_neg_le_neg h
  rw [ring_neg_neg, ring_neg_neg] at h2
  exact h2

end PhaseIIDuality

/-! ## Section 6: Executable `Bool` Certificate Checkers & Soundness Bridges -/

/-- Decidable `forall` over `Fin n`. -/
def finAll : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => finAll n (fun i => p i.castSucc) && p (Fin.last n)

theorem finAll_eq_true_iff {n : Nat} {p : Fin n → Bool} :
    finAll n p = true ↔ ∀ i, p i = true := by
  induction n with
  | zero =>
    simp [finAll]
  | succ k ih =>
    simp only [finAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = Fin.last k
      · rw [hi]; exact h2
      · have hlt : i.val < k := by
          have := i.isLt
          have hne : i.val ≠ k := fun hv => hi (Fin.ext hv)
          omega
        have heq : i = (⟨i.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
        rw [heq]
        exact h1 ⟨i.val, hlt⟩
    · intro h
      exact ⟨fun i => h i.castSucc, h (Fin.last k)⟩

/-- Executable `Int` Farkas certificate checker for standard equality form `A x = b, x ≥ 0`. -/
def checkFarkasCertInt (m n : Nat) (A : Mat Int m n) (b : Vec Int m) (y : Vec Int m) : Bool :=
  finAll n (fun j => decide (matVec (matT A) y j ≤ 0)) &&
  decide (0 < dot y b)

/-- Soundness bridge: `checkFarkasCertInt = true` proves `¬ ∃ x ≥ 0, A x = b`. -/
theorem checkFarkasCertInt_sound {m n : Nat} (A : Mat Int m n) (b : Vec Int m) (y : Vec Int m)
    (hok : checkFarkasCertInt m n A b y = true) :
    ¬ ∃ x : Vec Int n, PrimalFeasible A b x := by
  unfold checkFarkasCertInt at hok
  simp only [Bool.and_eq_true, finAll_eq_true_iff, decide_eq_true_eq] at hok
  exact farkas_infeasibility_sound A b y ⟨hok.1, hok.2⟩

/-- Executable `Int` dual-sign checker for a single mixed-sense row. -/
def checkDualSignInt (s : RevSense) (yi : Int) : Bool :=
  match s with
  | .le => decide (yi ≤ 0)
  | .eq => true
  | .ge => decide (0 ≤ yi)

/-- Executable `Int` row-satisfaction checker for a single mixed-sense row. -/
def checkRowSatInt (s : RevSense) (ax bi : Int) : Bool :=
  match s with
  | .le => decide (ax ≤ bi)
  | .eq => decide (ax = bi)
  | .ge => decide (bi ≤ ax)

/-- Executable `Int` mixed-sense Farkas certificate checker. -/
def checkMixedFarkasCertInt (m n : Nat) (A : Mat Int m n) (b : Vec Int m)
    (senses : Fin m → RevSense) (y : Vec Int m) : Bool :=
  finAll m (fun i => checkDualSignInt (senses i) (y i)) &&
  finAll n (fun j => decide (matVec (matT A) y j ≤ 0)) &&
  decide (0 < dot y b)

/-- Soundness bridge: `checkMixedFarkasCertInt = true` proves `¬ ∃ x ≥ 0, A x {≤,=,≥} b`. -/
theorem checkMixedFarkasCertInt_sound {m n : Nat} (A : Mat Int m n) (b : Vec Int m)
    (senses : Fin m → RevSense) (y : Vec Int m)
    (hok : checkMixedFarkasCertInt m n A b senses y = true) :
    ¬ ∃ x : Vec Int n, MixedFeasible A b senses x := by
  unfold checkMixedFarkasCertInt at hok
  simp only [Bool.and_eq_true, finAll_eq_true_iff, decide_eq_true_eq] at hok
  apply mixed_farkas_infeasibility_sound A b senses y
  refine ⟨fun i => ?_, hok.1.2, hok.2⟩
  have hi := hok.1.1 i
  unfold DualSignOk
  cases hs : senses i <;> rw [hs] at hi
  · change y i ≤ 0; simpa [checkDualSignInt] using hi
  · trivial
  · change 0 ≤ y i; simpa [checkDualSignInt] using hi

/-- Executable `Int` Phase-I infeasibility basis checker:
    computes `pi = btran B_inv c_B`, `xb = basicPrimal B_inv b`, verifies all real reduced
    costs are `≥ 0`, and verifies `phase1Obj B_idx xb > 0`. -/
def checkPhase1InfeasibleInt (m nReal nArt : Nat)
    (A_aug : Mat Int m (nReal + nArt)) (b : Vec Int m)
    (B_idx : Fin m → Fin (nReal + nArt)) (B_inv : Mat Int m m) : Bool :=
  let c_p1 := phase1Cost (R := Int) nReal nArt
  let pi := btran B_inv (basicCost c_p1 B_idx)
  let xb := basicPrimal B_inv b
  finAll nReal (fun j => decide (0 ≤ reducedCost A_aug c_p1 pi (Fin.castAdd nArt j))) &&
  decide (0 < phase1Obj (R := Int) B_idx xb)

/-- Soundness bridge: `checkPhase1InfeasibleInt = true` proves `¬ ∃ x ≥ 0, A_real x = b`. -/
theorem checkPhase1InfeasibleInt_sound {m nReal nArt : Nat}
    (A_aug : Mat Int m (nReal + nArt)) (b : Vec Int m)
    (B_idx : Fin m → Fin (nReal + nArt)) (B_inv : Mat Int m m)
    (hok : checkPhase1InfeasibleInt m nReal nArt A_aug b B_idx B_inv = true) :
    ¬ ∃ x : Vec Int nReal, PrimalFeasible (realSubMat A_aug) b x := by
  unfold checkPhase1InfeasibleInt at hok
  simp only [Bool.and_eq_true, finAll_eq_true_iff, decide_eq_true_eq] at hok
  exact phase1_positive_obj_implies_primal_infeasible A_aug b B_idx B_inv hok.1 hok.2

/-- Executable `Int` KKT / strong-duality `DualCertificate` checker matching
    `rsimplex_verify_certificate` in `simplex_revised.zed`. -/
def checkDualCertInt (m n : Nat) (A : Mat Int m n) (b : Vec Int m) (c : Vec Int n)
    (senses : Fin m → RevSense) (x : Vec Int n) (y : Vec Int m) : Bool :=
  finAll n (fun j => decide (0 ≤ x j)) &&
  finAll m (fun i => checkRowSatInt (senses i) (matVec A x i) (b i)) &&
  finAll m (fun i => checkDualSignInt (senses i) (y i)) &&
  finAll n (fun j => decide (matVec (matT A) y j ≤ c j)) &&
  decide (dot c x = dot y b)

/-- Soundness bridge: `checkDualCertInt = true` proves global optimality of `x` and `y`. -/
theorem checkDualCertInt_sound {m n : Nat} (A : Mat Int m n) (b : Vec Int m) (c : Vec Int n)
    (senses : Fin m → RevSense) (x : Vec Int n) (y : Vec Int m)
    (hok : checkDualCertInt m n A b c senses x y = true) :
    MixedFeasible A b senses x ∧
    MixedDualFeasible A c senses y ∧
    (∀ x', MixedFeasible A b senses x' → dot c x ≤ dot c x') := by
  unfold checkDualCertInt at hok
  simp only [Bool.and_eq_true, finAll_eq_true_iff, decide_eq_true_eq] at hok
  have hprimal : MixedFeasible A b senses x := by
    refine ⟨hok.1.1.1.1, fun i => ?_⟩
    have hi := hok.1.1.1.2 i
    unfold RowSatisfied
    cases hs : senses i <;> rw [hs] at hi
    · change matVec A x i ≤ b i; simpa [checkRowSatInt] using hi
    · change matVec A x i = b i; simpa [checkRowSatInt] using hi
    · change b i ≤ matVec A x i; simpa [checkRowSatInt] using hi
  have hdual : MixedDualFeasible A c senses y := by
    refine ⟨fun i => ?_, hok.1.2⟩
    have hi := hok.1.1.2 i
    unfold DualSignOk
    cases hs : senses i <;> rw [hs] at hi
    · change y i ≤ 0; simpa [checkDualSignInt] using hi
    · trivial
    · change 0 ≤ y i; simpa [checkDualSignInt] using hi
  exact ⟨hprimal, hdual,
    (lp_strong_duality_optimal_mixed A b c senses x y hprimal hdual hok.2).1⟩

/-! ## Section 7: Six Concrete Negative-Control Refutation Theorems (`¬ ...`) -/

private theorem fin1_eq_zero (i : Fin 1) : i = ⟨0, by decide⟩ := by
  apply Fin.ext
  have := i.isLt
  omega

/-- **Negative Control 1 (Premature Phase-I Stop Without Real Reduced-Cost Optimality)**:
    If Phase-I stops early with `phase1Obj > 0` WITHOUT verifying `r_j ≥ 0` on all real
    columns, primal infeasibility does NOT follow!
    Counterexample: `x_0 + a_0 = 1` (`1 × 1` real + `1` artificial), initial basis `{a_0}`
    has `phase1Obj = 1 > 0`, yet `x_0 = 1` is primal feasible (`1 = 1, 1 ≥ 0`). -/
theorem neg_control_premature_phase1_stop_unsound :
    ¬ (∀ (m nReal nArt : Nat) (A_aug : Mat Int m (nReal + nArt)) (b : Vec Int m)
         (B_idx : Fin m → Fin (nReal + nArt)) (B_inv : Mat Int m m),
        0 < phase1Obj (R := Int) B_idx (basicPrimal B_inv b) →
        ¬ ∃ x : Vec Int nReal, PrimalFeasible (realSubMat A_aug) b x) := by
  intro hbug
  let A_aug : Mat Int 1 (1 + 1) := fun _ _ => 1
  let b : Vec Int 1 := fun _ => 1
  let B_idx : Fin 1 → Fin (1 + 1) := fun _ => ⟨1, by decide⟩
  let B_inv : Mat Int 1 1 := idMat 1
  have hpos : (0 : Int) < phase1Obj (R := Int) B_idx (basicPrimal B_inv b) := by decide
  have hnot := hbug 1 1 1 A_aug b B_idx B_inv hpos
  apply hnot
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro j; change (0 : Int) ≤ 1; decide
  · funext i
    rw [fin1_eq_zero i]
    decide

/-- **Negative Control 2 (Weakening `0 < phase1Obj` to `0 ≤ phase1Obj` Is Unsound)**:
    Treating `phase1Obj ≥ 0` (including `0`) as an infeasibility certificate falsely rejects
    feasible LPs! Counterexample: `x_0 = 0` (`1 × 1`), `pi = 0` has `r_0 = 0 ≥ 0` and
    `phase1Obj = 0 ≥ 0`, yet `x_0 = 0` is feasible. -/
theorem neg_control_zero_phase1_obj_not_infeasible :
    ¬ (∀ (m nReal nArt : Nat) (A_aug : Mat Int m (nReal + nArt)) (b : Vec Int m)
         (B_idx : Fin m → Fin (nReal + nArt)) (B_inv : Mat Int m m),
        (∀ j : Fin nReal,
          0 ≤ reducedCost A_aug (phase1Cost nReal nArt)
            (btran B_inv (basicCost (phase1Cost nReal nArt) B_idx)) (Fin.castAdd nArt j)) →
        0 ≤ phase1Obj (R := Int) B_idx (basicPrimal B_inv b) →
        ¬ ∃ x : Vec Int nReal, PrimalFeasible (realSubMat A_aug) b x) := by
  intro hbug
  let A_aug : Mat Int 1 (1 + 1) := fun _ _ => 1
  let b : Vec Int 1 := fun _ => 0
  let B_idx : Fin 1 → Fin (1 + 1) := fun _ => ⟨0, by decide⟩
  let B_inv : Mat Int 1 1 := idMat 1
  have hopt : ∀ j : Fin 1,
      0 ≤ reducedCost A_aug (phase1Cost 1 1)
        (btran B_inv (basicCost (phase1Cost 1 1) B_idx)) (Fin.castAdd 1 j) := by
    intro j
    rw [fin1_eq_zero j]
    decide
  have hnn : (0 : Int) ≤ phase1Obj (R := Int) B_idx (basicPrimal B_inv b) := by decide
  apply hbug 1 1 1 A_aug b B_idx B_inv hopt hnn
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro j; change (0 : Int) ≤ 0; decide
  · funext i
    rw [fin1_eq_zero i]
    decide

/-- **Negative Control 3 (Flipped `#le` Dual Sign `y_i ≥ 0` Instead of `y_i ≤ 0` Is Unsound)**:
    Allowing `y_i ≥ 0` on a `#le` constraint breaks `mixed_farkas_infeasibility_sound`.
    Counterexample: `-x_0 ≤ 1` (`x_0 ≥ 0`), `y = [1] ≥ 0` gives `A^T y = [-1] ≤ 0` and
    `y^T b = 1 > 0`, yet `x_0 = 0` is feasible (`0 ≤ 1`). -/
theorem neg_control_wrong_le_dual_sign_unsound :
    ¬ (∀ (m n : Nat) (A : Mat Int m n) (b : Vec Int m) (y : Vec Int m),
        (∀ i, 0 ≤ y i) →
        (∀ j, matVec (matT A) y j ≤ 0) →
        0 < dot y b →
        ¬ ∃ x : Vec Int n, MixedFeasible A b (fun _ => .le) x) := by
  intro hbug
  let A : Mat Int 1 1 := fun _ _ => -1
  let b : Vec Int 1 := fun _ => 1
  let y : Vec Int 1 := fun _ => 1
  have hy : ∀ i : Fin 1, (0 : Int) ≤ y i := fun _ => by decide
  have hAt : ∀ j : Fin 1, matVec (matT A) y j ≤ 0 := fun j => by
    rw [fin1_eq_zero j]; decide
  have hpos : (0 : Int) < dot y b := by decide
  apply hbug 1 1 A b y hy hAt hpos
  refine ⟨fun _ => 0, fun _ => by change (0 : Int) ≤ 0; decide, fun i => ?_⟩
  rw [fin1_eq_zero i]
  change matVec A (fun _ => 0) ⟨0, by decide⟩ ≤ 1
  decide

/-- **Negative Control 4 (Flipped `#ge` Dual Sign `y_i ≤ 0` Instead of `y_i ≥ 0` Is Unsound)**:
    Allowing `y_i ≤ 0` on a `#ge` constraint breaks `mixed_farkas_infeasibility_sound`.
    Counterexample: `x_0 ≥ -1` (`x_0 ≥ 0`), `y = [-1] ≤ 0` gives `A^T y = [-1] ≤ 0` and
    `y^T b = 1 > 0`, yet `x_0 = 0` is feasible (`0 ≥ -1`). -/
theorem neg_control_wrong_ge_dual_sign_unsound :
    ¬ (∀ (m n : Nat) (A : Mat Int m n) (b : Vec Int m) (y : Vec Int m),
        (∀ i, y i ≤ 0) →
        (∀ j, matVec (matT A) y j ≤ 0) →
        0 < dot y b →
        ¬ ∃ x : Vec Int n, MixedFeasible A b (fun _ => .ge) x) := by
  intro hbug
  let A : Mat Int 1 1 := fun _ _ => 1
  let b : Vec Int 1 := fun _ => -1
  let y : Vec Int 1 := fun _ => -1
  have hy : ∀ i : Fin 1, y i ≤ (0 : Int) := fun _ => by decide
  have hAt : ∀ j : Fin 1, matVec (matT A) y j ≤ 0 := fun j => by
    rw [fin1_eq_zero j]; decide
  have hpos : (0 : Int) < dot y b := by decide
  apply hbug 1 1 A b y hy hAt hpos
  refine ⟨fun _ => 0, fun _ => by change (0 : Int) ≤ 0; decide, fun i => ?_⟩
  rw [fin1_eq_zero i]
  change (-1 : Int) ≤ matVec A (fun _ => 0) ⟨0, by decide⟩
  decide

/-- **Negative Control 5 (Row Negation Without `flipSense` Breaks Feasibility Equivalence)**:
    If `build_aug_model` negates a row with `b_i < 0` WITHOUT flipping `#le ↔ #ge`, an
    infeasible LP (`x_0 ≤ -1`, `x_0 ≥ 0`) becomes feasible (`-x_0 ≤ 1`, satisfied by `x_0 = 0`). -/
theorem neg_control_row_negation_without_flip_sense_unsound :
    ¬ (∀ (m n : Nat) (A : Mat Int m n) (b : Vec Int m) (senses : Fin m → RevSense)
         (rowSign : Vec Int m) (x : Vec Int n),
        (∀ i, rowSign i < 0) →
        MixedFeasible (scaleRowsMat A rowSign) (scaleRowsVec b rowSign) senses x →
        MixedFeasible A b senses x) := by
  intro hbug
  let A : Mat Int 1 1 := fun _ _ => 1
  let b : Vec Int 1 := fun _ => -1
  let senses : Fin 1 → RevSense := fun _ => .le
  let rowSign : Vec Int 1 := fun _ => -1
  let x : Vec Int 1 := fun _ => 0
  have hneg : ∀ i : Fin 1, rowSign i < 0 := fun _ => by decide
  have hscaled : MixedFeasible (scaleRowsMat A rowSign) (scaleRowsVec b rowSign) senses x := by
    refine ⟨fun _ => by change (0 : Int) ≤ 0; decide, fun i => ?_⟩
    rw [fin1_eq_zero i]
    change matVec (scaleRowsMat A rowSign) x ⟨0, by decide⟩ ≤ scaleRowsVec b rowSign ⟨0, by decide⟩
    decide
  have horig := hbug 1 1 A b senses rowSign x hneg hscaled
  have hcontra : (0 : Int) ≤ -1 := horig.2 ⟨0, by decide⟩
  omega

/-- **Negative Control 6 (Omitting Zero-Duality-Gap Check Fails Optimality Soundness)**:
    Primal feasibility + dual feasibility alone do NOT imply `x` is optimal without
    checking `c^T x = y^T b` (duality gap = 0).
    Counterexample: `min x_0` s.t. `x_0 ≥ 1, x_0 ≥ 0`: `x = [5]` and `y = [1]` are both
    feasible, yet `x' = [1]` strictly improves the objective (`1 < 5`). -/
theorem neg_control_missing_duality_gap_unsound :
    ¬ (∀ (m n : Nat) (A : Mat Int m n) (b : Vec Int m) (c : Vec Int n)
         (senses : Fin m → RevSense) (x : Vec Int n) (y : Vec Int m),
        MixedFeasible A b senses x →
        MixedDualFeasible A c senses y →
        ∀ x', MixedFeasible A b senses x' → dot c x ≤ dot c x') := by
  intro hbug
  let A : Mat Int 1 1 := fun _ _ => 1
  let b : Vec Int 1 := fun _ => 1
  let c : Vec Int 1 := fun _ => 1
  let senses : Fin 1 → RevSense := fun _ => .ge
  let x : Vec Int 1 := fun _ => 5
  let y : Vec Int 1 := fun _ => 1
  let x' : Vec Int 1 := fun _ => 1
  have hp : MixedFeasible A b senses x := by
    refine ⟨fun _ => by change (0 : Int) ≤ 5; decide, fun i => ?_⟩
    rw [fin1_eq_zero i]
    change (1 : Int) ≤ matVec A x ⟨0, by decide⟩
    decide
  have hd : MixedDualFeasible A c senses y := by
    refine ⟨fun _ => by change (0 : Int) ≤ 1; decide, fun j => ?_⟩
    rw [fin1_eq_zero j]
    change matVec (matT A) y ⟨0, by decide⟩ ≤ 1
    decide
  have hp' : MixedFeasible A b senses x' := by
    refine ⟨fun _ => by change (0 : Int) ≤ 1; decide, fun i => ?_⟩
    rw [fin1_eq_zero i]
    change (1 : Int) ≤ matVec A x' ⟨0, by decide⟩
    decide
  have hopt := hbug 1 1 A b c senses x y hp hd x' hp'
  have h51 : (5 : Int) ≤ 1 := hopt
  omega

/-! ## Section 8: Six Executable Kernel-Reduced `rfl`/`decide` Witnesses -/

/-- Concrete 2×2 infeasible equality system: `x_0 + x_1 = 1` and `x_0 + x_1 = 2`, `x ≥ 0`. -/
def exInfeasA : Mat Int 2 2 := fun _ _ => 1
def exInfeasB : Vec Int 2 := fun i => if i.val = 0 then 1 else 2
def exInfeasY : Vec Int 2 := fun i => if i.val = 0 then -1 else 1

/-- Witness 1 (`rfl`): Executable Farkas certificate check succeeds on `exInfeasA, exInfeasB`. -/
theorem witness_farkas_infeasible_2x2_rfl :
    checkFarkasCertInt 2 2 exInfeasA exInfeasB exInfeasY = true :=
  rfl

/-- Concrete infeasibility corollary derived directly from Witness 1. -/
theorem witness_farkas_infeasible_2x2_no_solution :
    ¬ ∃ x : Vec Int 2, PrimalFeasible exInfeasA exInfeasB x :=
  checkFarkasCertInt_sound exInfeasA exInfeasB exInfeasY witness_farkas_infeasible_2x2_rfl

/-- Concrete Phase-I augmented matrix for `x_0 + x_1 = 1`, `x_0 + x_1 = 2` with 2 artificials:
    columns 0,1 are real (`[1,1]^T`), columns 2,3 are artificial (`I_2`).
    Optimal Phase-I basis: `B_idx = [0, 3]` (real `x_0` and artificial `a_1`),
    with `B = [[1, 0], [1, 1]]`, `B^{-1} = [[1, 0], [-1, 1]]`, `x_B = [1, 1]`,
    `pi = [-1, 1]`, real reduced costs `[0, 0] ≥ 0`, `phase1Obj = 1 > 0`. -/
def exPhase1AugA : Mat Int 2 (2 + 2) := fun i j =>
  if j.val < 2 then 1
  else if j.val - 2 = i.val then 1 else 0

def exPhase1Basis : Fin 2 → Fin (2 + 2) := fun k =>
  if k.val = 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩

def exPhase1BInv : Mat Int 2 2 := fun i j =>
  if i.val = 0 then (if j.val = 0 then 1 else 0)
  else (if j.val = 0 then -1 else 1)

/-- Witness 2 (`rfl`): Full Revised Simplex Phase-I optimal basis certifies infeasibility! -/
theorem witness_phase1_basis_infeasible_rfl :
    checkPhase1InfeasibleInt 2 2 2 exPhase1AugA exInfeasB exPhase1Basis exPhase1BInv = true :=
  rfl

/-- Witness 2 corollary: `B_inv * B = I_2` holds by `decide` and primal system is infeasible. -/
theorem witness_phase1_basis_inv_exact_decide :
    (∀ i j : Fin 2, matMul exPhase1BInv (basisMat exPhase1AugA exPhase1Basis) i j = idMat 2 i j) ∧
    (¬ ∃ x : Vec Int 2, PrimalFeasible (realSubMat exPhase1AugA) exInfeasB x) :=
  ⟨by decide,
   checkPhase1InfeasibleInt_sound exPhase1AugA exInfeasB exPhase1Basis exPhase1BInv
     witness_phase1_basis_infeasible_rfl⟩

/-- Concrete infeasible mixed-sense LP: `x_0 + x_1 ≤ 1` and `x_0 + x_1 ≥ 3`, `x ≥ 0`.
    Dual certificate `y = [-1, 1]` satisfies `y_0 ≤ 0` (`#le`), `y_1 ≥ 0` (`#ge`),
    `A^T y = [0, 0] ≤ 0`, `y^T b = 2 > 0`. -/
def exMixedB : Vec Int 2 := fun i => if i.val = 0 then 1 else 3
def exMixedSenses : Fin 2 → RevSense := fun i => if i.val = 0 then .le else .ge

/-- Witness 3 (`rfl`): Executable mixed-sense Farkas certificate check succeeds. -/
theorem witness_mixed_farkas_infeasible_rfl :
    checkMixedFarkasCertInt 2 2 exInfeasA exMixedB exMixedSenses exInfeasY = true :=
  rfl

/-- Concrete mixed-sense infeasibility corollary from Witness 3. -/
theorem witness_mixed_farkas_infeasible_no_solution :
    ¬ ∃ x : Vec Int 2, MixedFeasible exInfeasA exMixedB exMixedSenses x :=
  checkMixedFarkasCertInt_sound exInfeasA exMixedB exMixedSenses exInfeasY
    witness_mixed_farkas_infeasible_rfl

/-- Concrete optimal LP: `min 2 x_0 + 3 x_1` s.t. `x_0 + x_1 ≥ 4`, `x ≥ 0`.
    Optimal primal `x = [4, 0]`, optimal dual `y = [2]`, objective `8 = 8`. -/
def exOptA : Mat Int 1 2 := fun _ _ => 1
def exOptB : Vec Int 1 := fun _ => 4
def exOptC : Vec Int 2 := fun j => if j.val = 0 then 2 else 3
def exOptSenses : Fin 1 → RevSense := fun _ => .ge
def exOptX : Vec Int 2 := fun j => if j.val = 0 then 4 else 0
def exOptY : Vec Int 1 := fun _ => 2

/-- Witness 4 (`rfl`): Executable `DualCertificate` optimality check succeeds. -/
theorem witness_dual_cert_optimal_rfl :
    checkDualCertInt 1 2 exOptA exOptB exOptC exOptSenses exOptX exOptY = true :=
  rfl

/-- Witness 5 (`decide`): `flipSense` truth table across all `RevSense` constructors. -/
theorem witness_flip_sense_decide :
    flipSense .le = .ge ∧ flipSense .ge = .le ∧ flipSense .eq = .eq ∧
    flipSense (flipSense .le) = .le ∧ flipSense (flipSense .ge) = .ge := by
  decide

/-- Witness 6 (Exact Rational Field `RatQ` Non-Unimodular Phase-I Infeasibility):
    System `2 x_0 + 2 x_1 = 1`, `2 x_0 + 2 x_1 = 3` (`x ≥ 0`) over `RatQ`.
    Basis `B = [[2, 0], [2, 1]]` has determinant `2` and exact rational inverse
    `B^{-1} = [[1/2, 0], [-1, 1]]`, `x_B = [1/2, 2]`, `pi = [-1, 1]`,
    real reduced costs `[0, 0]`, `phase1Obj = 2 > 0`, proving NO rational solution exists! -/
def exRatAugA : Mat RatQ 2 (2 + 2) := fun i j =>
  if j.val < 2 then RatQ.ofInt 2
  else if j.val - 2 = i.val then RatQ.ofInt 1 else RatQ.ofInt 0

def exRatB : Vec RatQ 2 := fun i =>
  if i.val = 0 then RatQ.ofInt 1 else RatQ.ofInt 3

def exRatBInv : Mat RatQ 2 2 := fun i j =>
  if i.val = 0 then (if j.val = 0 then RatQ.mk 1 2 (by decide) else RatQ.ofInt 0)
  else (if j.val = 0 then RatQ.ofInt (-1) else RatQ.ofInt 1)

private theorem fin2_cases (j : Fin 2) : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ := by
  match j with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private theorem ratQ_add_mk (a b : RawRat) :
    RatQ.add (Quotient.mk RawRat.setoid a) (Quotient.mk RawRat.setoid b) =
    Quotient.mk RawRat.setoid (RawRat.add a b) := rfl

private theorem ratQ_mul_mk (a b : RawRat) :
    RatQ.mul (Quotient.mk RawRat.setoid a) (Quotient.mk RawRat.setoid b) =
    Quotient.mk RawRat.setoid (RawRat.mul a b) := rfl

private theorem ratQ_neg_mk (a : RawRat) :
    RatQ.neg (Quotient.mk RawRat.setoid a) =
    Quotient.mk RawRat.setoid (RawRat.neg a) := rfl

private theorem ratQ_le_mk (a b : RawRat) :
    RatQ.le (Quotient.mk RawRat.setoid a) (Quotient.mk RawRat.setoid b) =
    RawRat.le a b := rfl

private theorem ratQ_lt_mk (a b : RawRat) :
    RatQ.lt (Quotient.mk RawRat.setoid a) (Quotient.mk RawRat.setoid b) =
    RawRat.lt a b := rfl

private theorem fin4_val_3 : ((3 : Fin 4) : Nat) = 3 := rfl

theorem witness_ratq_non_unimodular_phase1_infeasible :
    ¬ ∃ x : Vec RatQ 2, PrimalFeasible (realSubMat exRatAugA) exRatB x := by
  apply phase1_positive_obj_implies_primal_infeasible_ratq exRatAugA exRatB exPhase1Basis exRatBInv
  · intro j
    rcases fin2_cases j with rfl | rfl
    · simp [OrderedCommRing.le, OrderedCommRing.zero, OrderedCommRing.one,
        OrderedCommRing.add, OrderedCommRing.mul, OrderedCommRing.sub,
        reducedCost, phase1Cost, btran, basicCost, matVec, matT, dot, finSum,
        exRatAugA, exPhase1Basis, exRatBInv, RatQ.ofInt, RatQ.mk, RatQ.sub,
        ratQ_add_mk, ratQ_mul_mk, ratQ_neg_mk, ratQ_le_mk,
        RawRat.add, RawRat.mul, RawRat.neg, RawRat.le, fin4_val_3]
    · simp [OrderedCommRing.le, OrderedCommRing.zero, OrderedCommRing.one,
        OrderedCommRing.add, OrderedCommRing.mul, OrderedCommRing.sub,
        reducedCost, phase1Cost, btran, basicCost, matVec, matT, dot, finSum,
        exRatAugA, exPhase1Basis, exRatBInv, RatQ.ofInt, RatQ.mk, RatQ.sub,
        ratQ_add_mk, ratQ_mul_mk, ratQ_neg_mk, ratQ_le_mk,
        RawRat.add, RawRat.mul, RawRat.neg, RawRat.le, fin4_val_3]
  · simp [OrderedCommRing.lt, OrderedCommRing.zero, OrderedCommRing.one,
      OrderedCommRing.add, OrderedCommRing.mul,
      phase1Obj, phase1Cost, basicCost, basicPrimal, matVec, dot, finSum,
      exRatB, exPhase1Basis, exRatBInv, RatQ.ofInt, RatQ.mk,
      ratQ_add_mk, ratQ_mul_mk, ratQ_lt_mk,
      RawRat.add, RawRat.mul, RawRat.lt, fin4_val_3]

/-! ## Section 9: Master Soundness Theorem & Zero-Trust Axiom Audit -/

/-- **Master Soundness Theorem (`revised_simplex_farkas_infeasible_master_soundness`)**:
    Unifies:
    1. Standard-form Farkas certificate infeasibility soundness over any `OrderedCommRing R`;
    2. Mixed-sense (`#le`, `#eq`, `#ge`) Farkas certificate infeasibility soundness;
    3. CLAUDE_AUDIT N18 Revised Simplex Phase-I positive-objective infeasibility soundness;
    4. Phase-I zero-objective primal feasibility extraction;
    5. Phase-II KKT complementary slackness & strong duality global optimality;
    6. Executable `Int` Phase-I & Farkas verifier soundness bridges. -/
theorem revised_simplex_farkas_infeasible_master_soundness :
    (∀ {R : Type} [OrderedCommRing R] {m n : Nat} (A : Mat R m n) (b : Vec R m) (y : Vec R m),
      FarkasCert A b y → ¬ ∃ x : Vec R n, PrimalFeasible A b x) ∧
    (∀ {R : Type} [OrderedCommRing R] {m n : Nat} (A : Mat R m n) (b : Vec R m)
      (senses : Fin m → RevSense) (y : Vec R m),
      MixedFarkasCert A b senses y → ¬ ∃ x : Vec R n, MixedFeasible A b senses x) ∧
    (∀ {R : Type} [OrderedCommRing R] {m nReal nArt : Nat}
      (A_aug : Mat R m (nReal + nArt)) (b : Vec R m)
      (B_idx : Fin m → Fin (nReal + nArt)) (B_inv : Mat R m m),
      (∀ j : Fin nReal,
        OrderedCommRing.le OrderedCommRing.zero
          (reducedCost A_aug (phase1Cost nReal nArt)
            (btran B_inv (basicCost (phase1Cost nReal nArt) B_idx)) (Fin.castAdd nArt j))) →
      OrderedCommRing.lt OrderedCommRing.zero
        (phase1Obj (R := R) B_idx (basicPrimal B_inv b)) →
      ¬ ∃ x : Vec R nReal, PrimalFeasible (realSubMat A_aug) b x) ∧
    (∀ {R : Type} [OrderedCommRing R] {m nReal nArt : Nat}
      (A_aug : Mat R m (nReal + nArt)) (b : Vec R m)
      (B_idx : Fin m → Fin (nReal + nArt)) (xb : Vec R m),
      OrderedCommRing.le OrderedCommRing.zero (OrderedCommRing.one (R := R)) →
      (∀ i, OrderedCommRing.le OrderedCommRing.zero (xb i)) →
      matVec (basisMat A_aug B_idx) xb = b →
      phase1Obj (R := R) B_idx xb = OrderedCommRing.zero →
      PrimalFeasible (realSubMat A_aug) b (extractRealPrimal B_idx xb)) ∧
    (∀ {R : Type} [OrderedCommRing R] {m n : Nat} (A : Mat R m n) (b : Vec R m) (c : Vec R n)
      (senses : Fin m → RevSense) (x : Vec R n) (y : Vec R m),
      MixedFeasible A b senses x →
      MixedDualFeasible A c senses y →
      CompSlackness A b c x y →
      dot c x = dot y b ∧
      (∀ x', MixedFeasible A b senses x' → OrderedCommRing.le (dot c x) (dot c x'))) ∧
    (∀ {m nReal nArt : Nat} (A_aug : Mat Int m (nReal + nArt)) (b : Vec Int m)
      (B_idx : Fin m → Fin (nReal + nArt)) (B_inv : Mat Int m m),
      checkPhase1InfeasibleInt m nReal nArt A_aug b B_idx B_inv = true →
      ¬ ∃ x : Vec Int nReal, PrimalFeasible (realSubMat A_aug) b x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ m n A b y h; exact farkas_infeasibility_sound A b y h
  · intro R _ m n A b s y h; exact mixed_farkas_infeasibility_sound A b s y h
  · intro R _ m nR nA A b Bi Binv ho hp
    exact phase1_positive_obj_implies_primal_infeasible A b Bi Binv ho hp
  · intro R _ m nR nA A b Bi xb h01 hnn hbeq hz
    exact (phase1_zero_obj_extracts_feasible A b Bi xb h01 hnn hbeq hz).2
  · intro R _ m n A b c s x y hp hd hcs
    exact lp_kkt_comp_slackness_implies_strong_duality A b c s x y hp hd hcs
  · intro m nR nA A b Bi Binv hok
    exact checkPhase1InfeasibleInt_sound A b Bi Binv hok

end ZedVerify.RevisedSimplexFarkasInfeasibleSound

#print axioms ZedVerify.RevisedSimplexFarkasInfeasibleSound.farkas_infeasibility_sound
#print axioms ZedVerify.RevisedSimplexFarkasInfeasibleSound.mixed_farkas_infeasibility_sound
#print axioms ZedVerify.RevisedSimplexFarkasInfeasibleSound.row_sign_unscale_farkas_cert
#print axioms ZedVerify.RevisedSimplexFarkasInfeasibleSound.btran_dot_rhs_eq_basic_obj
#print axioms ZedVerify.RevisedSimplexFarkasInfeasibleSound.basic_reduced_cost_zero
#print axioms ZedVerify.RevisedSimplexFarkasInfeasibleSound.phase1_positive_obj_implies_primal_infeasible
#print axioms ZedVerify.RevisedSimplexFarkasInfeasibleSound.phase1_positive_obj_implies_primal_infeasible_ratq
#print axioms ZedVerify.RevisedSimplexFarkasInfeasibleSound.phase1_zero_obj_extracts_feasible
#print axioms ZedVerify.RevisedSimplexFarkasInfeasibleSound.primal_feasible_implies_phase1_opt_zero
#print axioms ZedVerify.RevisedSimplexFarkasInfeasibleSound.lp_kkt_comp_slackness_implies_strong_duality
#print axioms ZedVerify.RevisedSimplexFarkasInfeasibleSound.checkPhase1InfeasibleInt_sound
#print axioms ZedVerify.RevisedSimplexFarkasInfeasibleSound.revised_simplex_farkas_infeasible_master_soundness
