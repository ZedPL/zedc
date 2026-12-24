/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Automatic Differentiation (6-Point Richardson Hessian, JVP/VJP Adjoint Consistency)
  & Multi-Argument Atom-Argument Bubbling Perceus RC Balance
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Mirrors:
    - zed/selfhost/stage1_driver/lower_ad_sym.zed
    - zed/selfhost/stage1_driver/lower_num_alg.zed
    - zed/selfhost/stage1_driver/lower_call.zed
  Module: verify/lean/AdHessianAtomBubbleSound.lean

  Complete zero-trust, zero-import formal proofs covering three soundness pillars
  plus three explicit fail-closed negative-control counterexample theorems:

    Part 1 — 6-Point Richardson-Extrapolated Central Difference & Hessian Symmetry
      - Positive:
          * `richardson_eliminates_O_h2_and_O_h4`
          * `hessianRich6_symm`
          * `hessianRich6_exact_poly_deg_le_5`
          * `exactHessian_symm`
          * `hessianRich6_poly_deg_le_5_symm`
      - Negative Controls:
          * `neg_wrong_richardson_weight_fails_deg4`
          * `neg_asymmetric_stencil_breaks_hessian_symmetry`

    Part 2 — Forward/Reverse AD Adjoint Consistency `<JVP(f, x, v), u> = <v, VJP(f, x, u)>`
      - Positive:
          * `jvp_vjp_adjoint_consistent`
          * `jvp_vjp_scalar_adjoint_consistent`
          * `poly_jvp_vjp_adjoint_consistent`
          * `jvp_chain_rule`
          * `vjp_chain_rule`

    Part 3 — Multi-Argument Atom-Argument Bubbling Left-to-Right Short-Circuit &
             Perceus RC Balance
      - Positive:
          * `evalArgs_bubble_preserves_rc_balance`
          * `evalArgs_short_circuit_left_to_right`
          * `evalArgs_ok_then_callee_drop_rc_balanced`
      - Negative Control:
          * `neg_missing_rc_drop_arg0_when_arg1_bubbles`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/AdHessianAtomBubbleSound.lean
-/

namespace ZedVerify.AdHessianAtomBubbleSound

/-! ============================================================================
    Section 0: Exact Rational Field `Q` (Zero-Import Quotient Construction)
    ============================================================================ -/

/-- Raw fraction representation with strictly positive denominator. -/
structure RatRep where
  num : Int
  den : Int
  den_pos : 0 < den

/-- Cross-multiplication equivalence on raw fractions. -/
def RatRel (a b : RatRep) : Prop :=
  a.num * b.den = b.num * a.den

private theorem ratRel_refl (a : RatRep) : RatRel a a := rfl

private theorem ratRel_symm {a b : RatRep} (h : RatRel a b) : RatRel b a := h.symm

private theorem ratRel_trans {a b c : RatRep} (hab : RatRel a b) (hbc : RatRel b c) :
    RatRel a c := by
  unfold RatRel at *
  have hb : b.den ≠ 0 := by have := b.den_pos; omega
  have h1 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by grind
  exact Int.eq_of_mul_eq_mul_right hb h1

instance ratSetoid : Setoid RatRep where
  r := RatRel
  iseqv := ⟨ratRel_refl, ratRel_symm, ratRel_trans⟩

/-- Exact rational numbers constructed as a zero-import quotient. -/
def Q : Type := Quotient ratSetoid

namespace Q

/-- Lift a raw fraction into `Q`. -/
def mk (r : RatRep) : Q := Quotient.mk ratSetoid r

/-- Embed an integer `n` into `Q`. -/
def ofInt (n : Int) : Q := mk ⟨n, 1, by omega⟩

instance : NatCast Q := ⟨fun n => ofInt (Int.ofNat n)⟩
instance : IntCast Q := ⟨ofInt⟩
instance (n : Nat) : OfNat Q n := ⟨ofInt (Int.ofNat n)⟩

theorem eq_iff {a b : RatRep} : mk a = mk b ↔ RatRel a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := ratSetoid) h⟩

theorem ofInt_inj {a b : Int} : ofInt a = ofInt b ↔ a = b := by
  unfold ofInt
  rw [eq_iff]
  unfold RatRel
  simp

theorem ofInt_ne_zero {n : Int} (h : n ≠ 0) : ofInt n ≠ 0 := by
  intro heq
  exact h (ofInt_inj.mp heq)

private def addRep (a b : RatRep) : RatRep :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

private def negRep (a : RatRep) : RatRep :=
  ⟨-a.num, a.den, a.den_pos⟩

private def mulRep (a b : RatRep) : RatRep :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

private def invRep (a : RatRep) : RatRep :=
  if hpos : 0 < a.num then ⟨a.den, a.num, hpos⟩
  else if hneg : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

private theorem addRep_wd {a1 a2 b1 b2 : RatRep} (ha : RatRel a1 a2) (hb : RatRel b1 b2) :
    RatRel (addRep a1 b1) (addRep a2 b2) := by
  unfold RatRel addRep at *
  grind

private theorem negRep_wd {a1 a2 : RatRep} (ha : RatRel a1 a2) :
    RatRel (negRep a1) (negRep a2) := by
  unfold RatRel negRep at *
  grind

private theorem mulRep_wd {a1 a2 b1 b2 : RatRep} (ha : RatRel a1 a2) (hb : RatRel b1 b2) :
    RatRel (mulRep a1 b1) (mulRep a2 b2) := by
  unfold RatRel mulRep at *
  grind

private theorem invRep_wd {a1 a2 : RatRep} (ha : RatRel a1 a2) :
    RatRel (invRep a1) (invRep a2) := by
  unfold RatRel invRep at *
  have hd1 := a1.den_pos
  have hd2 := a2.den_pos
  by_cases h1p : 0 < a1.num
  · have h2p : 0 < a2.num := by
      have hpos : 0 < a1.num * a2.den := Int.mul_pos h1p hd2
      have hpos2 : 0 < a2.num * a1.den := by omega
      by_cases h2le : a2.num ≤ 0
      · have : a2.num * a1.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h2le (by omega)
        omega
      · omega
    simp only [h1p, h2p, ↓reduceDIte]
    grind
  · by_cases h1n : a1.num < 0
    · have h2p : ¬ 0 < a2.num := by
        intro hp
        have : 0 < a2.num * a1.den := Int.mul_pos hp hd1
        have : a1.num * a2.den < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        omega
      have h2n : a2.num < 0 := by
        by_cases hge : 0 ≤ a2.num
        · have : 0 ≤ a2.num * a1.den := Int.mul_nonneg hge (by omega)
          have : a1.num * a2.den < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
          omega
        · omega
      simp only [h1p, h1n, h2p, h2n, ↓reduceDIte]
      grind
    · have h1z : a1.num = 0 := by omega
      have h2z : a2.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        have hne : a1.den ≠ 0 := by omega
        rcases Int.mul_eq_zero.mp ha.symm with h | h
        · exact h
        · exact absurd h hne
      simp [h1z, h2z]

/-- Addition on `Q`. -/
def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (addRep a b))
    (fun _ _ _ _ ha hb => eq_iff.mpr (addRep_wd ha hb))

/-- Negation on `Q`. -/
def neg : Q → Q :=
  Quotient.lift (fun a => mk (negRep a))
    (fun _ _ ha => eq_iff.mpr (negRep_wd ha))

/-- Subtraction on `Q`. -/
def sub (a b : Q) : Q := add a (neg b)

/-- Multiplication on `Q`. -/
def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (mulRep a b))
    (fun _ _ _ _ ha hb => eq_iff.mpr (mulRep_wd ha hb))

/-- Multiplicative inverse on `Q` (total, with `inv 0 = 0`). -/
def inv : Q → Q :=
  Quotient.lift (fun a => mk (invRep a))
    (fun _ _ ha => eq_iff.mpr (invRep_wd ha))

/-- Division on `Q`. -/
def div (a b : Q) : Q := mul a (inv b)

/-- Natural-number power on `Q`. -/
def pow (a : Q) : Nat → Q
  | 0 => 1
  | k + 1 => mul (pow a k) a

/-- Integer power on `Q`. -/
def zpow (a : Q) : Int → Q
  | Int.ofNat n => pow a n
  | Int.negSucc n => inv (pow a (n + 1))

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Inv Q := ⟨inv⟩
instance : Div Q := ⟨div⟩
instance : HPow Q Nat Q := ⟨pow⟩
instance : HPow Q Int Q := ⟨zpow⟩
instance : SMul Nat Q := ⟨fun n a => mul (ofInt (Int.ofNat n)) a⟩
instance : SMul Int Q := ⟨fun n a => mul (ofInt n) a⟩

theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  exact eq_iff.mpr (by unfold RatRel addRep; grind)

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  exact eq_iff.mpr (by unfold RatRel addRep; grind)

theorem add_zero (a : Q) : a + 0 = a := by
  induction a using Quotient.ind with | _ x =>
  exact eq_iff.mpr (by unfold RatRel addRep; grind)

theorem zero_add (a : Q) : 0 + a = a := by
  rw [add_comm, add_zero]

theorem neg_add_cancel (a : Q) : -a + a = 0 := by
  induction a using Quotient.ind with | _ x =>
  exact eq_iff.mpr (by unfold RatRel addRep negRep; grind)

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  exact eq_iff.mpr (by unfold RatRel mulRep; grind)

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  exact eq_iff.mpr (by unfold RatRel mulRep; grind)

theorem mul_one (a : Q) : a * 1 = a := by
  induction a using Quotient.ind with | _ x =>
  exact eq_iff.mpr (by unfold RatRel mulRep; grind)

theorem one_mul (a : Q) : 1 * a = a := by
  rw [mul_comm, mul_one]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  induction a using Quotient.ind with | _ x =>
  exact eq_iff.mpr (by unfold RatRel mulRep; grind)

theorem mul_zero (a : Q) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  exact eq_iff.mpr (by unfold RatRel addRep mulRep; grind)

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b :=
  eq_iff.mpr (by unfold RatRel addRep; grind)

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b :=
  eq_iff.mpr (by unfold RatRel mulRep; grind)

theorem ofInt_neg (a : Int) : ofInt (-a) = -(ofInt a) :=
  eq_iff.mpr (by unfold RatRel negRep; grind)

theorem pow_zero (a : Q) : a ^ 0 = 1 := rfl
theorem pow_succ (a : Q) (k : Nat) : a ^ (k + 1) = (a ^ k) * a := rfl

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * a.inv = 1 := by
  induction a using Quotient.ind with | _ x =>
  have hnz : x.num ≠ 0 := by
    intro hz
    apply ha
    exact eq_iff.mpr (by unfold RatRel; simp [hz])
  apply eq_iff.mpr
  unfold RatRel mulRep invRep
  by_cases hpos : 0 < x.num
  · simp only [hpos, ↓reduceDIte]; grind
  · have hneg : x.num < 0 := by omega
    simp only [hpos, hneg, ↓reduceDIte]; grind

theorem inv_mul_cancel {a : Q} (ha : a ≠ 0) : a.inv * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem inv_zero : inv 0 = 0 := rfl

theorem zero_ne_one : (0 : Q) ≠ 1 := fun h => by
  have : (0 : Int) = 1 := ofInt_inj.mp h
  omega

theorem mul_ne_zero {a b : Q} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have : a = 0 := by
    calc a = (a * b) * b.inv := by rw [mul_assoc, mul_inv_cancel hb, mul_one]
      _ = 0 * b.inv := by rw [hab]
      _ = 0 := zero_mul _
  exact ha this

/-- Equip `Q` with `Lean.Grind.CommRing` so `grind` decides rational ring identities. -/
instance : Lean.Grind.CommRing Q where
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  pow_zero := pow_zero
  pow_succ := pow_succ
  ofNat_succ := fun n => by
    change ofInt (Int.ofNat (n + 1)) = ofInt (Int.ofNat n) + ofInt 1
    rw [← ofInt_add]
    rfl
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun i a => by
    change mul (ofInt (-i)) a = neg (mul (ofInt i) a)
    induction a using Quotient.ind with | _ x =>
    exact eq_iff.mpr (by unfold RatRel mulRep negRep; grind)
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun i => ofInt_neg i
  mul_comm := mul_comm

theorem inv_inv (a : Q) : inv (inv a) = a := by
  induction a using Quotient.ind with | _ x =>
  apply eq_iff.mpr
  unfold RatRel invRep
  have hd := x.den_pos
  by_cases hpos : 0 < x.num
  · simp only [hpos, hd, ↓reduceDIte]
  · by_cases hneg : x.num < 0
    · have hnd : ¬ 0 < -x.den := by omega
      have hnd2 : -x.den < 0 := by omega
      simp only [hpos, hneg, hnd, hnd2, ↓reduceDIte]; grind
    · have hz : x.num = 0 := by omega
      simp [hz]

theorem inv_one : inv 1 = 1 := by
  apply eq_iff.mpr
  unfold RatRel invRep
  decide

/-- Equip `Q` with `Lean.Grind.Field` so `grind` also handles division and inverses. -/
instance : Lean.Grind.Field Q where
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := zero_ne_one
  mul_inv_cancel := fun ha => mul_inv_cancel ha
  inv_zero := inv_zero
  zpow_zero := fun _ => rfl
  zpow_succ := fun _ _ => rfl
  zpow_neg := fun a n => by
    cases n with
    | ofNat k =>
        cases k with
        | zero => exact inv_one.symm
        | succ m => rfl
    | negSucc m =>
        change pow a (m + 1) = inv (inv (pow a (m + 1)))
        exact (inv_inv _).symm

theorem div_mul_cancel (a : Q) {b : Q} (hb : b ≠ 0) : (a / b) * b = a := by grind
theorem mul_div_cancel (a : Q) {b : Q} (hb : b ≠ 0) : (a * b) / b = a := by grind
theorem div_add_div_same (a b c : Q) : a / c + b / c = (a + b) / c := by grind
theorem mul_div_assoc (a b c : Q) : a * (b / c) = (a * b) / c := by grind
theorem zero_div (a : Q) : (0 : Q) / a = 0 := by grind

end Q

/-! ============================================================================
    Part 1: 6-Point Richardson-Extrapolated Central Difference & Hessian Symmetry
    ============================================================================ -/

/-- 6-point Richardson-extrapolated central difference formula:
    `(270 * s1 - 27 * s2 + 2 * s3) / (45 * h^2)`. -/
def richardson6 (s1 s2 s3 h : Q) : Q :=
  (270 * s1 - 27 * s2 + 2 * s3) / (45 * (h * h))

/-- Core algebraic cancellation theorem:
    Over exact rationals `Q`, `(270 * s1 - 27 * s2 + 2 * s3) / (45 * h^2)`
    recovers `d2` identically while annihilating BOTH the `O(h^2)` (`k^4 h^4 e2`)
    and `O(h^4)` (`k^6 h^6 e4`) truncation error terms:
    - `k^2`: `270*(1/4) - 27*(4/4) + 2*(9/4) = 45`
    - `k^4`: `270*1 - 27*16 + 2*81 = 0`
    - `k^6`: `270*1 - 27*64 + 2*729 = 0`. -/
theorem richardson_eliminates_O_h2_and_O_h4
    (d2 e2 e4 h : Q) (hh : h ≠ 0) :
    let h2 := h * h
    let h4 := h2 * h2
    let h6 := h4 * h2
    let s1 := (1 / 4 : Q) * h2 * d2 + 1 * h4 * e2 + 1 * h6 * e4
    let s2 := (4 / 4 : Q) * h2 * d2 + 16 * h4 * e2 + 64 * h6 * e4
    let s3 := (9 / 4 : Q) * h2 * d2 + 81 * h4 * e2 + 729 * h6 * e4
    richardson6 s1 s2 s3 h = d2 := by
  intro h2 h4 h6 s1 s2 s3
  unfold richardson6
  have h4ne : (4 : Q) ≠ 0 := Q.ofInt_ne_zero (n := 4) (by omega)
  have h45ne : (45 : Q) ≠ 0 := Q.ofInt_ne_zero (n := 45) (by omega)
  grind

/-- Perturb coordinate `i` of `x` by `δ`. -/
def bump {n : Nat} (x : Fin n → Q) (i : Fin n) (δ : Q) : Fin n → Q :=
  fun m => if m = i then x m + δ else x m

/-- Perturb coordinate `i` by `δi` and coordinate `j` by `δj`. -/
def bump2 {n : Nat} (x : Fin n → Q) (i j : Fin n) (δi δj : Q) : Fin n → Q :=
  bump (bump x i δi) j δj

theorem bump2_comm {n : Nat} (x : Fin n → Q) (i j : Fin n) (δi δj : Q) :
    bump2 x i j δi δj = bump2 x j i δj δi := by
  funext m
  unfold bump2 bump
  by_cases hmi : m = i
  · by_cases hmj : m = j
    · subst hmi; subst hmj; simp; grind
    · subst hmi; simp [hmj]
  · by_cases hmj : m = j
    · subst hmj; simp [hmi]
    · simp [hmi, hmj]

/-- Unified 4-corner central difference stencil `S(f, x, i, j, δ)`.
    - When `i = j`, collapses to `f(x + 2δ e_i) + f(x - 2δ e_i) - 2 f(x)`.
    - When `i ≠ j`, evaluates the symmetric 4-corner mixed central difference. -/
def stencilS {n : Nat} (f : (Fin n → Q) → Q) (x : Fin n → Q) (i j : Fin n) (δ : Q) : Q :=
  f (bump2 x i j δ δ) - f (bump2 x i j δ (-δ)) - f (bump2 x i j (-δ) δ) + f (bump2 x i j (-δ) (-δ))

theorem stencilS_symm {n : Nat} (f : (Fin n → Q) → Q) (x : Fin n → Q) (i j : Fin n) (δ : Q) :
    stencilS f x i j δ = stencilS f x j i δ := by
  unfold stencilS
  rw [bump2_comm x i j δ δ, bump2_comm x i j δ (-δ),
      bump2_comm x i j (-δ) δ, bump2_comm x i j (-δ) (-δ)]
  grind

/-- 6-point Richardson-extrapolated Hessian entry `H_{ij}(f, x, h)`. -/
def hessianRich6 {n : Nat} (f : (Fin n → Q) → Q) (x : Fin n → Q) (i j : Fin n) (h : Q) : Q :=
  let s1 := stencilS f x i j (h / 4)
  let s2 := stencilS f x i j ((2 * h) / 4)
  let s3 := stencilS f x i j ((3 * h) / 4)
  richardson6 s1 s2 s3 h

/-- Unconditional Hessian symmetry for EVERY function `f : (Fin n → Q) → Q`: `H_ij = H_ji`. -/
theorem hessianRich6_symm {n : Nat} (f : (Fin n → Q) → Q) (x : Fin n → Q)
    (i j : Fin n) (h : Q) :
    hessianRich6 f x i j h = hessianRich6 f x j i h := by
  unfold hessianRich6
  rw [stencilS_symm f x i j (h / 4),
      stencilS_symm f x i j ((2 * h) / 4),
      stencilS_symm f x i j ((3 * h) / 4)]

theorem stencilS_add {n : Nat} (f g : (Fin n → Q) → Q) (x : Fin n → Q) (i j : Fin n) (δ : Q) :
    stencilS (fun y => f y + g y) x i j δ = stencilS f x i j δ + stencilS g x i j δ := by
  unfold stencilS; grind

theorem stencilS_zero {n : Nat} (x : Fin n → Q) (i j : Fin n) (δ : Q) :
    stencilS (fun _ => (0 : Q)) x i j δ = 0 := by
  unfold stencilS; grind

theorem hessianRich6_add {n : Nat} (f g : (Fin n → Q) → Q) (x : Fin n → Q) (i j : Fin n) (h : Q) :
    hessianRich6 (fun y => f y + g y) x i j h = hessianRich6 f x i j h + hessianRich6 g x i j h := by
  unfold hessianRich6 richardson6
  rw [stencilS_add, stencilS_add, stencilS_add]
  grind

theorem hessianRich6_zero {n : Nat} (x : Fin n → Q) (i j : Fin n) (h : Q) :
    hessianRich6 (fun _ => (0 : Q)) x i j h = 0 := by
  unfold hessianRich6 richardson6
  rw [stencilS_zero, stencilS_zero, stencilS_zero]
  grind

/-! ### Finite Sums and Products over `Fin k` -/

/-- Sum of `g : Fin k → Nat`. -/
def finSumNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, g => finSumNat (fun i => g i.castSucc) + g (Fin.last _)

/-- Sum of `g : Fin k → Q`. -/
def finSumQ : {k : Nat} → (Fin k → Q) → Q
  | 0, _ => 0
  | _ + 1, g => finSumQ (fun i => g i.castSucc) + g (Fin.last _)

/-- Product of `g : Fin k → Q`. -/
def finProdQ : {k : Nat} → (Fin k → Q) → Q
  | 0, _ => 1
  | _ + 1, g => finProdQ (fun i => g i.castSucc) * g (Fin.last _)

theorem finSumNat_ge_at : ∀ {k : Nat} (g : Fin k → Nat) (i : Fin k), g i ≤ finSumNat g
  | 0, _, i => Fin.elim0 i
  | _ + 1, g, i => by
      cases i using Fin.lastCases with
      | last => unfold finSumNat; omega
      | cast j =>
          unfold finSumNat
          have ih := finSumNat_ge_at (fun r => g r.castSucc) j
          omega

theorem finSumNat_ge_pair : ∀ {k : Nat} (g : Fin k → Nat) {i j : Fin k},
    i ≠ j → g i + g j ≤ finSumNat g
  | 0, _, i, _, _ => Fin.elim0 i
  | _ + 1, g, i, j, hij => by
      cases i using Fin.lastCases with
      | last =>
          cases j using Fin.lastCases with
          | last => exact absurd rfl hij
          | cast j' =>
              unfold finSumNat
              have h := finSumNat_ge_at (fun r => g r.castSucc) j'
              omega
      | cast i' =>
          cases j using Fin.lastCases with
          | last =>
              unfold finSumNat
              have h := finSumNat_ge_at (fun r => g r.castSucc) i'
              omega
          | cast j' =>
              unfold finSumNat
              have hne : i' ≠ j' := fun heq => hij (by rw [heq])
              have ih := finSumNat_ge_pair (fun r => g r.castSucc) hne
              omega

theorem finProdQ_factor_one : ∀ {k : Nat} (g : Fin k → Q) (i : Fin k),
    finProdQ g = g i * finProdQ (fun m => if m = i then 1 else g m)
  | 0, _, i => Fin.elim0 i
  | k + 1, g, i => by
      cases i using Fin.lastCases with
      | last =>
          unfold finProdQ
          simp only [↓reduceIte]
          have hsub : finProdQ (fun r : Fin k => if r.castSucc = Fin.last k then (1 : Q) else g r.castSucc) =
                      finProdQ (fun r : Fin k => g r.castSucc) := by
            apply congrArg finProdQ
            funext r
            have hne : r.castSucc ≠ Fin.last k := by intro h; have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
            simp [hne]
          rw [hsub]; grind
      | cast i' =>
          unfold finProdQ
          have hne : Fin.last k ≠ i'.castSucc := by intro h; have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
          simp only [hne, ↓reduceIte]
          have ih := finProdQ_factor_one (fun r => g r.castSucc) i'
          have hsub : finProdQ (fun r : Fin k => if r.castSucc = i'.castSucc then (1 : Q) else g r.castSucc) =
                      finProdQ (fun r : Fin k => if r = i' then (1 : Q) else g r.castSucc) := by
            apply congrArg finProdQ
            funext r
            by_cases hr : r = i'
            · subst hr; simp
            · have hrc : r.castSucc ≠ i'.castSucc := fun h => hr (Fin.castSucc_inj.mp h)
              simp [hr, hrc]
          rw [ih, hsub]; grind

theorem finProdQ_factor_two {k : Nat} (g : Fin k → Q) {i j : Fin k} (hij : i ≠ j) :
    finProdQ g = (g i * g j) * finProdQ (fun m => if m = i then 1 else if m = j then 1 else g m) := by
  rw [finProdQ_factor_one g i]
  rw [finProdQ_factor_one (fun m => if m = i then 1 else g m) j]
  have hji : j ≠ i := hij.symm
  simp only [hji, ↓reduceIte]
  have hsub : finProdQ (fun m => if m = j then (1 : Q) else if m = i then 1 else g m) =
              finProdQ (fun m => if m = i then (1 : Q) else if m = j then 1 else g m) := by
    apply congrArg finProdQ
    funext m
    by_cases hmi : m = i
    · subst hmi; simp [hij]
    · by_cases hmj : m = j
      · subst hmj; simp [hji]
      · simp [hmi, hmj]
  rw [hsub]; grind

/-! ### Multivariate Polynomials & Exact Symbolic Partial Derivatives -/

/-- A multivariate monomial `coeff * ∏_k x_k^(exps k)` in `n` variables. -/
structure Monomial (n : Nat) where
  coeff : Q
  exps : Fin n → Nat

/-- Total degree of a monomial. -/
def monoDeg {n : Nat} (m : Monomial n) : Nat :=
  finSumNat m.exps

/-- Evaluate a monomial at `x : Fin n → Q`. -/
def evalMono {n : Nat} (m : Monomial n) (x : Fin n → Q) : Q :=
  m.coeff * finProdQ (fun k => (x k) ^ (m.exps k))

/-- Exact symbolic partial derivative `∂/∂x_i` of a monomial. -/
def partialMono {n : Nat} (i : Fin n) (m : Monomial n) : Monomial n :=
  { coeff := ((m.exps i : Nat) : Q) * m.coeff
    exps := fun k => if k = i then m.exps i - 1 else m.exps k }

/-- A multivariate polynomial in `n` variables as a finite list of monomials. -/
abbrev MVPoly (n : Nat) := List (Monomial n)

/-- Degree bound `deg(p) ≤ d`. -/
def PolyDegLe {n : Nat} (d : Nat) (p : MVPoly n) : Prop :=
  ∀ m ∈ p, monoDeg m ≤ d

/-- Evaluate a multivariate polynomial at `x : Fin n → Q`. -/
def evalPoly {n : Nat} : MVPoly n → (Fin n → Q) → Q
  | [], _ => 0
  | m :: ms, x => evalMono m x + evalPoly ms x

/-- Exact symbolic partial derivative `∂p/∂x_i`. -/
def partialPoly {n : Nat} (i : Fin n) (p : MVPoly n) : MVPoly n :=
  p.map (partialMono i)

/-- Exact symbolic second partial derivative `∂_i ∂_j p(x)`. -/
def exactHessian {n : Nat} (p : MVPoly n) (x : Fin n → Q) (i j : Fin n) : Q :=
  evalPoly (partialPoly i (partialPoly j p)) x

/-- Symbolic mixed partial symmetry on a single monomial: `∂_i ∂_j m = ∂_j ∂_i m`. -/
theorem evalMono_partial_comm {n : Nat} (m : Monomial n) (x : Fin n → Q) (i j : Fin n) :
    evalMono (partialMono i (partialMono j m)) x =
    evalMono (partialMono j (partialMono i m)) x := by
  unfold evalMono partialMono
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    have hprod :
        finProdQ (fun k => (x k) ^ (if k = i then m.exps i - 1 else if k = j then m.exps j - 1 else m.exps k)) =
        finProdQ (fun k => (x k) ^ (if k = j then m.exps j - 1 else if k = i then m.exps i - 1 else m.exps k)) := by
      apply congrArg finProdQ
      funext k
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hji]
        · simp [hki, hkj]
    rw [hprod]; grind

/-- Exact symbolic Hessian symmetry for ALL multivariate polynomials of any degree. -/
theorem exactHessian_symm {n : Nat} (p : MVPoly n) (x : Fin n → Q) (i j : Fin n) :
    exactHessian p x i j = exactHessian p x j i := by
  unfold exactHessian partialPoly
  induction p with
  | nil => rfl
  | cons m ms ih =>
      simp only [List.map_cons, evalPoly]
      rw [evalMono_partial_comm m x i j, ih]

/-! ### Exactness of `hessianRich6` on ALL Degree-≤5 Multivariate Polynomials -/

/-- Exact 1D `t^4` error coefficient for `sym2Pow u t a`. -/
private def sym2E2 (u : Q) : Nat → Q
  | 4 => 2
  | 5 => 10 * u
  | _ => 0

/-- Exact 1D `δ^3` and `δ^5` error coefficients for `diffPow u δ a`. -/
private def diffC3 (u : Q) : Nat → Q
  | 3 => 2
  | 4 => 8 * u
  | 5 => 20 * (u * u)
  | _ => 0

private def diffC5 (k : Nat) : Q :=
  if k = 5 then 2 else 0

/-- Central symmetric 2nd difference on `u^a` with step `t`: `(u + t)^a + (u - t)^a - 2 * u^a`. -/
private def sym2Pow (u t : Q) (a : Nat) : Q :=
  (u + t) ^ a + (u - t) ^ a - 2 * (u ^ a)

/-- Central 1st difference on `u^a` with step `δ`: `(u + δ)^a - (u - δ)^a`. -/
private def diffPow (u δ : Q) (a : Nat) : Q :=
  (u + δ) ^ a - (u - δ) ^ a

/-- Exact `t`-polynomial expansion of `sym2Pow u t a` for all `a ≤ 5`. -/
private theorem sym2Pow_deg_le_5 (u t : Q) (a : Nat) (ha : a ≤ 5) :
    sym2Pow u t a =
      (((a * (a - 1) : Nat) : Q) * (u ^ (a - 2))) * (t * t) +
      sym2E2 u a * ((t * t) * (t * t)) := by
  unfold sym2Pow sym2E2
  match a with
  | 0 => simp [Q.pow_zero]; grind
  | 1 => simp [Q.pow_succ, Q.pow_zero]; grind
  | 2 => simp [Q.pow_succ, Q.pow_zero]; grind
  | 3 => simp [Q.pow_succ, Q.pow_zero]; grind
  | 4 => simp [Q.pow_succ, Q.pow_zero]; grind
  | 5 => simp [Q.pow_succ, Q.pow_zero]; grind
  | a + 6 => omega

/-- Exact `δ`-polynomial expansion of `diffPow u δ a` for all `a ≤ 5`. -/
private theorem diffPow_deg_le_5 (u δ : Q) (a : Nat) (ha : a ≤ 5) :
    diffPow u δ a =
      (2 * (((a : Nat) : Q) * (u ^ (a - 1)))) * δ +
      diffC3 u a * (δ * (δ * δ)) +
      diffC5 a * (δ * ((δ * δ) * (δ * δ))) := by
  unfold diffPow diffC3 diffC5
  match a with
  | 0 => simp [Q.pow_zero]; grind
  | 1 => simp [Q.pow_succ, Q.pow_zero]; grind
  | 2 => simp [Q.pow_succ, Q.pow_zero]; grind
  | 3 => simp [Q.pow_succ, Q.pow_zero]; grind
  | 4 => simp [Q.pow_succ, Q.pow_zero]; grind
  | 5 => simp [Q.pow_succ, Q.pow_zero]; grind
  | a + 6 => omega

/-- Exactness of `hessianRich6` on a single monomial `m` with `monoDeg m ≤ 5`. -/
theorem hessianRich6_exact_mono {n : Nat} (m : Monomial n) (hdeg : monoDeg m ≤ 5)
    (x : Fin n → Q) (i j : Fin n) (h : Q) (hh : h ≠ 0) :
    hessianRich6 (evalMono m) x i j h = evalMono (partialMono i (partialMono j m)) x := by
  have h4ne : (4 : Q) ≠ 0 := Q.ofInt_ne_zero (n := 4) (by omega)
  have h45ne : (45 : Q) ≠ 0 := Q.ofInt_ne_zero (n := 45) (by omega)
  by_cases hij : i = j
  · -- Diagonal case: `i = j`
    subst hij
    let a := m.exps i
    have ha : a ≤ 5 := Nat.le_trans (finSumNat_ge_at m.exps i) hdeg
    let restProd := finProdQ (fun k => if k = i then (1 : Q) else (x k) ^ (m.exps k))
    let C := m.coeff * restProd
    have hEval : ∀ δ1 δ2 : Q,
        evalMono m (bump2 x i i δ1 δ2) = C * ((x i + δ1 + δ2) ^ a) := by
      intro δ1 δ2
      unfold evalMono
      rw [finProdQ_factor_one _ i]
      have hbi : bump2 x i i δ1 δ2 i = x i + δ1 + δ2 := by unfold bump2 bump; simp
      have hrest : finProdQ (fun k => if k = i then (1 : Q) else (bump2 x i i δ1 δ2 k) ^ (m.exps k)) =
          restProd := by
        apply congrArg finProdQ; funext k
        by_cases hki : k = i
        · simp [hki]
        · unfold bump2 bump; simp [hki]
      rw [hbi, hrest]; grind
    have hSten : ∀ δ : Q, stencilS (evalMono m) x i i δ = C * sym2Pow (x i) (2 * δ) a := by
      intro δ
      unfold stencilS sym2Pow
      rw [hEval δ δ, hEval δ (-δ), hEval (-δ) δ, hEval (-δ) (-δ)]
      have hpp : x i + δ + δ = x i + 2 * δ := by grind
      have hpm : x i + δ + -δ = x i := by grind
      have hmp : x i + -δ + δ = x i := by grind
      have hmm : x i + -δ + -δ = x i - 2 * δ := by grind
      rw [hpp, hpm, hmp, hmm]; grind
    -- RHS exact symbolic second derivative `∂_i^2 m(x)`
    have hRHS : evalMono (partialMono i (partialMono i m)) x =
        C * (((a * (a - 1) : Nat) : Q) * (x i ^ (a - 2))) := by
      unfold evalMono partialMono
      simp only [↓reduceIte]
      rw [finProdQ_factor_one _ i]
      simp only [↓reduceIte]
      have hrest : finProdQ (fun k => if k = i then (1 : Q)
          else (x k) ^ (if k = i then m.exps i - 1 - 1 else if k = i then m.exps i - 1 else m.exps k)) = restProd := by
        apply congrArg finProdQ; funext k
        by_cases hki : k = i
        · simp [hki]
        · simp [hki]
      have hexp : a - 1 - 1 = a - 2 := by omega
      have hcoef : (((a - 1 : Nat) : Q)) * ((a : Nat) : Q) = (((a * (a - 1) : Nat) : Q)) := by
        change Q.ofInt (Int.ofNat (a - 1)) * Q.ofInt (Int.ofNat a) = Q.ofInt (Int.ofNat (a * (a - 1)))
        rw [← Q.ofInt_mul]
        congr 1
        have : Int.ofNat (a - 1) * Int.ofNat a = Int.ofNat ((a - 1) * a) := rfl
        rw [this, Nat.mul_comm]
      rw [hrest, hexp]
      calc ((((a - 1 : Nat) : Q)) * (((a : Nat) : Q) * m.coeff)) *
             ((x i) ^ (a - 2) * restProd)
          = ((((a - 1 : Nat) : Q)) * ((a : Nat) : Q)) *
            (m.coeff * restProd * (x i) ^ (a - 2)) := by grind
        _ = (((a * (a - 1) : Nat) : Q)) * (C * (x i) ^ (a - 2)) := by rw [hcoef]
        _ = C * (((a * (a - 1) : Nat) : Q) * (x i ^ (a - 2))) := by grind
    rw [hRHS]
    unfold hessianRich6
    rw [hSten (h / 4), hSten ((2 * h) / 4), hSten ((3 * h) / 4)]
    rw [sym2Pow_deg_le_5 (x i) (2 * (h / 4)) a ha,
        sym2Pow_deg_le_5 (x i) (2 * ((2 * h) / 4)) a ha,
        sym2Pow_deg_le_5 (x i) (2 * ((3 * h) / 4)) a ha]
    unfold richardson6
    grind
  · -- Off-diagonal case: `i ≠ j`
    let a := m.exps i
    let b := m.exps j
    have hab : a + b ≤ 5 := Nat.le_trans (finSumNat_ge_pair m.exps hij) hdeg
    have ha : a ≤ 5 := by omega
    have hb : b ≤ 5 := by omega
    let restProd := finProdQ (fun k => if k = i then (1 : Q) else if k = j then 1 else (x k) ^ (m.exps k))
    let C := m.coeff * restProd
    have hji : j ≠ i := Ne.symm hij
    have hEval : ∀ δ1 δ2 : Q,
        evalMono m (bump2 x i j δ1 δ2) = C * (((x i + δ1) ^ a) * ((x j + δ2) ^ b)) := by
      intro δ1 δ2
      unfold evalMono
      rw [finProdQ_factor_two _ hij]
      have hbi : bump2 x i j δ1 δ2 i = x i + δ1 := by unfold bump2 bump; simp [hij]
      have hbj : bump2 x i j δ1 δ2 j = x j + δ2 := by unfold bump2 bump; simp [hji]
      have hrest : finProdQ (fun k => if k = i then (1 : Q) else if k = j then 1
          else (bump2 x i j δ1 δ2 k) ^ (m.exps k)) = restProd := by
        apply congrArg finProdQ; funext k
        by_cases hki : k = i
        · simp [hki]
        · by_cases hkj : k = j
          · simp [hkj]
          · unfold bump2 bump; simp [hki, hkj]
      rw [hbi, hbj, hrest]; grind
    have hSten : ∀ δ : Q,
        stencilS (evalMono m) x i j δ = C * (diffPow (x i) δ a * diffPow (x j) δ b) := by
      intro δ
      unfold stencilS diffPow
      rw [hEval δ δ, hEval δ (-δ), hEval (-δ) δ, hEval (-δ) (-δ)]
      have hmi : x i + -δ = x i - δ := rfl
      have hmj : x j + -δ = x j - δ := rfl
      rw [hmi, hmj]; grind
    -- RHS exact symbolic mixed partial `∂_i ∂_j m(x)`
    have hRHS : evalMono (partialMono i (partialMono j m)) x =
        C * ((((a : Nat) : Q) * (x i ^ (a - 1))) *
             (((b : Nat) : Q) * (x j ^ (b - 1)))) := by
      unfold evalMono partialMono
      simp only [hij, ↓reduceIte]
      rw [finProdQ_factor_two _ hij]
      simp only [hji, ↓reduceIte]
      have hrest : finProdQ (fun k => if k = i then (1 : Q) else if k = j then 1
          else (x k) ^ (if k = i then a - 1 else if k = j then b - 1 else m.exps k)) = restProd := by
        apply congrArg finProdQ; funext k
        by_cases hki : k = i
        · simp [hki]
        · by_cases hkj : k = j
          · simp [hkj]
          · simp [hki, hkj]
      rw [hrest]; grind
    rw [hRHS]
    unfold hessianRich6
    rw [hSten (h / 4), hSten ((2 * h) / 4), hSten ((3 * h) / 4)]
    rw [diffPow_deg_le_5 (x i) (h / 4) a ha,
        diffPow_deg_le_5 (x j) (h / 4) b hb,
        diffPow_deg_le_5 (x i) ((2 * h) / 4) a ha,
        diffPow_deg_le_5 (x j) ((2 * h) / 4) b hb,
        diffPow_deg_le_5 (x i) ((3 * h) / 4) a ha,
        diffPow_deg_le_5 (x j) ((3 * h) / 4) b hb]
    -- Since `a + b ≤ 5`, the highest power of `δ` in `diffPow a * diffPow b` is at most `δ^6`
    -- (specifically, if `a = 5` then `b = 0` so `diffPow b = 0`; if `b = 5` then `a = 0` so `diffPow a = 0`;
    -- otherwise `diffC5 a = 0` and `diffC5 b = 0`, leaving only `δ^2, δ^4, δ^6` terms!).
    unfold richardson6
    by_cases ha5 : a = 5
    · have hb0 : b = 0 := by omega
      simp only [ha5, hb0, diffC3, diffC5]
      grind
    · by_cases hb5 : b = 5
      · have ha0 : a = 0 := by omega
        simp only [ha0, hb5, diffC3, diffC5]
        grind
      · have hc5a : diffC5 a = 0 := by simp [diffC5, ha5]
        have hc5b : diffC5 b = 0 := by simp [diffC5, hb5]
        rw [hc5a, hc5b]
        grind

/-- Main Pillar 1 Theorem:
    For ALL `n : Nat`, ALL multivariate polynomials `p : MVPoly n` of total degree `≤ 5`,
    ALL evaluation points `x : Fin n → Q`, ALL coordinate pairs `(i, j)`, and ALL `h ≠ 0`,
    the 6-point Richardson-extrapolated central difference `hessianRich6` recovers the
    EXACT second partial derivative `exactHessian p x i j`. -/
theorem hessianRich6_exact_poly_deg_le_5 {n : Nat} (p : MVPoly n) (hdeg : PolyDegLe 5 p)
    (x : Fin n → Q) (i j : Fin n) (h : Q) (hh : h ≠ 0) :
    hessianRich6 (evalPoly p) x i j h = exactHessian p x i j := by
  induction p with
  | nil =>
      unfold exactHessian partialPoly evalPoly
      exact hessianRich6_zero x i j h
  | cons m ms ih =>
      have hm : monoDeg m ≤ 5 := hdeg m (List.Mem.head _)
      have hms : PolyDegLe 5 ms := fun m' hm' => hdeg m' (List.Mem.tail _ hm')
      have hstep : evalPoly (m :: ms) = fun y => evalMono m y + evalPoly ms y := rfl
      rw [hstep, hessianRich6_add]
      rw [hessianRich6_exact_mono m hm x i j h hh, ih hms]
      rfl

/-- Exact Hessian symmetry for ALL degree-≤5 multivariate polynomials:
    `H_ij(p, x, h) = H_ji(p, x, h) = ∂_j ∂_i p(x)`. -/
theorem hessianRich6_poly_deg_le_5_symm {n : Nat} (p : MVPoly n) (hdeg : PolyDegLe 5 p)
    (x : Fin n → Q) (i j : Fin n) (h : Q) (hh : h ≠ 0) :
    hessianRich6 (evalPoly p) x i j h = hessianRich6 (evalPoly p) x j i h ∧
    hessianRich6 (evalPoly p) x i j h = exactHessian p x j i := by
  refine ⟨hessianRich6_symm (evalPoly p) x i j h, ?_⟩
  rw [hessianRich6_exact_poly_deg_le_5 p hdeg x i j h hh, exactHessian_symm]

/-! ============================================================================
    Part 2: Adjoint Consistency `<JVP(f, x, v), u> = <v, VJP(f, x, u)>`
    ============================================================================ -/

theorem finSumQ_add : ∀ {k : Nat} (f g : Fin k → Q),
    finSumQ (fun i => f i + g i) = finSumQ f + finSumQ g
  | 0, _, _ => by unfold finSumQ; grind
  | _ + 1, f, g => by
      unfold finSumQ
      rw [finSumQ_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
      grind

theorem finSumQ_mul_left : ∀ {k : Nat} (c : Q) (f : Fin k → Q),
    finSumQ (fun i => c * f i) = c * finSumQ f
  | 0, _, _ => by unfold finSumQ; grind
  | _ + 1, c, f => by
      unfold finSumQ
      rw [finSumQ_mul_left c (fun i => f i.castSucc)]
      grind

theorem finSumQ_mul_right : ∀ {k : Nat} (f : Fin k → Q) (c : Q),
    finSumQ (fun i => f i * c) = finSumQ f * c
  | 0, _, _ => by unfold finSumQ; grind
  | _ + 1, f, c => by
      unfold finSumQ
      rw [finSumQ_mul_right (fun i => f i.castSucc) c]
      grind

theorem finSumQ_zero : ∀ {k : Nat}, finSumQ (fun _ : Fin k => (0 : Q)) = 0
  | 0 => rfl
  | _ + 1 => by
      unfold finSumQ
      rw [finSumQ_zero, Q.add_zero]

/-- Fubini swap of finite double sums over `Fin m × Fin n`. -/
theorem finSumQ_swap : ∀ {m n : Nat} (A : Fin m → Fin n → Q),
    finSumQ (fun r => finSumQ (fun c => A r c)) =
    finSumQ (fun c => finSumQ (fun r => A r c))
  | 0, _, _ => (finSumQ_zero).symm
  | _ + 1, _, A => by
      change finSumQ (fun r => finSumQ (fun c => A r.castSucc c)) +
             finSumQ (fun c => A (Fin.last _) c) =
             finSumQ (fun c => finSumQ (fun r => A r.castSucc c) + A (Fin.last _) c)
      rw [finSumQ_swap (fun r c => A r.castSucc c), ← finSumQ_add]

/-- Standard Euclidean inner product `<a, b> = ∑_i a_i * b_i` over `Q`. -/
def dot {k : Nat} (a b : Fin k → Q) : Q :=
  finSumQ (fun i => a i * b i)

/-- Forward-mode Jacobian-vector product `JVP(J, v)_r = ∑_c J_{r,c} * v_c`. -/
def jvp {m n : Nat} (J : Fin m → Fin n → Q) (v : Fin n → Q) : Fin m → Q :=
  fun r => finSumQ (fun c => J r c * v c)

/-- Reverse-mode vector-Jacobian product `VJP(J, u)_c = ∑_r u_r * J_{r,c}`. -/
def vjp {m n : Nat} (J : Fin m → Fin n → Q) (u : Fin m → Q) : Fin n → Q :=
  fun c => finSumQ (fun r => u r * J r c)

/-- Matrix multiplication `(A * B)_{r,k} = ∑_j A_{r,j} * B_{j,k}`. -/
def matMul {p m n : Nat} (A : Fin p → Fin m → Q) (B : Fin m → Fin n → Q) :
    Fin p → Fin n → Q :=
  fun r k => finSumQ (fun j => A r j * B j k)

/-- Main Pillar 2 Theorem (General `m × n` Adjoint Consistency):
    For every Jacobian `J : Fin m → Fin n → Q`, tangent `v : Fin n → Q`, and
    cotangent `u : Fin m → Q`, `<JVP(J, v), u> = <v, VJP(J, u)>`. -/
theorem jvp_vjp_adjoint_consistent {m n : Nat}
    (J : Fin m → Fin n → Q) (v : Fin n → Q) (u : Fin m → Q) :
    dot (jvp J v) u = dot v (vjp J u) := by
  unfold dot jvp vjp
  have hL : finSumQ (fun r => finSumQ (fun c => J r c * v c) * u r) =
            finSumQ (fun r => finSumQ (fun c => (J r c * v c) * u r)) := by
    apply congrArg finSumQ; funext r
    rw [← finSumQ_mul_right]
  have hR : finSumQ (fun c => v c * finSumQ (fun r => u r * J r c)) =
            finSumQ (fun c => finSumQ (fun r => v c * (u r * J r c))) := by
    apply congrArg finSumQ; funext c
    rw [← finSumQ_mul_left]
  rw [hL, hR, finSumQ_swap]
  apply congrArg finSumQ; funext c
  apply congrArg finSumQ; funext r
  grind

/-- Scalar-output (`m = 1`) specialization matching `s1_ad_jvp_n`, `s1_ad_vjp_n`, and
    `try_lower_ad_rat3` in `lower_num_alg.zed`:
    `(∑_i g_i * v_i) * u = ∑_i v_i * (g_i * u)`. -/
theorem jvp_vjp_scalar_adjoint_consistent {n : Nat}
    (grad v : Fin n → Q) (u : Q) :
    dot grad v * u = dot v (fun i => grad i * u) := by
  unfold dot
  rw [← finSumQ_mul_right]
  apply congrArg finSumQ
  funext i
  grind

/-- Exact symbolic Jacobian of a vector-valued multivariate polynomial `F : Fin m → MVPoly n`. -/
def polyJacobian {m n : Nat} (F : Fin m → MVPoly n) (x : Fin n → Q) : Fin m → Fin n → Q :=
  fun r c => evalPoly (partialPoly c (F r)) x

/-- Adjoint consistency instantiated directly on any vector-valued multivariate polynomial `F`. -/
theorem poly_jvp_vjp_adjoint_consistent {m n : Nat}
    (F : Fin m → MVPoly n) (x : Fin n → Q) (v : Fin n → Q) (u : Fin m → Q) :
    dot (jvp (polyJacobian F x) v) u = dot v (vjp (polyJacobian F x) u) :=
  jvp_vjp_adjoint_consistent (polyJacobian F x) v u

/-- Forward-mode chain rule: `JVP(J2 · J1, v) = JVP(J2, JVP(J1, v))`. -/
theorem jvp_chain_rule {p m n : Nat}
    (J2 : Fin p → Fin m → Q) (J1 : Fin m → Fin n → Q) (v : Fin n → Q) :
    jvp (matMul J2 J1) v = jvp J2 (jvp J1 v) := by
  funext r
  unfold jvp matMul
  have hL : finSumQ (fun k => finSumQ (fun j => J2 r j * J1 j k) * v k) =
            finSumQ (fun k => finSumQ (fun j => (J2 r j * J1 j k) * v k)) := by
    apply congrArg finSumQ; funext k; rw [← finSumQ_mul_right]
  have hR : finSumQ (fun j => J2 r j * finSumQ (fun k => J1 j k * v k)) =
            finSumQ (fun j => finSumQ (fun k => J2 r j * (J1 j k * v k))) := by
    apply congrArg finSumQ; funext j; rw [← finSumQ_mul_left]
  rw [hL, hR, finSumQ_swap]
  apply congrArg finSumQ; funext j
  apply congrArg finSumQ; funext k
  grind

/-- Reverse-mode chain rule: `VJP(J2 · J1, u) = VJP(J1, VJP(J2, u))`. -/
theorem vjp_chain_rule {p m n : Nat}
    (J2 : Fin p → Fin m → Q) (J1 : Fin m → Fin n → Q) (u : Fin p → Q) :
    vjp (matMul J2 J1) u = vjp J1 (vjp J2 u) := by
  funext k
  unfold vjp matMul
  have hL : finSumQ (fun r => u r * finSumQ (fun j => J2 r j * J1 j k)) =
            finSumQ (fun r => finSumQ (fun j => u r * (J2 r j * J1 j k))) := by
    apply congrArg finSumQ; funext r; rw [← finSumQ_mul_left]
  have hR : finSumQ (fun j => finSumQ (fun r => u r * J2 r j) * J1 j k) =
            finSumQ (fun j => finSumQ (fun r => (u r * J2 r j) * J1 j k)) := by
    apply congrArg finSumQ; funext j; rw [← finSumQ_mul_right]
  rw [hL, hR, finSumQ_swap]
  apply congrArg finSumQ; funext j
  apply congrArg finSumQ; funext r
  grind

/-! ============================================================================
    Part 3: Multi-Argument Atom-Argument Bubbling & Perceus RC Balance
    ============================================================================ -/

/-- Perceus reference-count heap mapping heap pointer IDs to live reference counts. -/
abbrev Heap := Nat → Nat

/-- Increment reference count (`dup` / fresh allocation yielding an owned RC handle). -/
def rcInc (h : Heap) (p : Nat) : Heap :=
  fun q => if q = p then h q + 1 else h q

/-- Decrement reference count (`drop` of an owned RC handle). -/
def rcDec (h : Heap) (p : Nat) : Heap :=
  fun q => if q = p then h q - 1 else h q

/-- Drop a list of owned RC pointers in order. -/
def dropAll (h : Heap) (ptrs : List Nat) : Heap :=
  ptrs.foldl rcDec h

theorem rcDec_rcInc (h : Heap) (p : Nat) : rcDec (rcInc h p) p = h := by
  funext q
  unfold rcDec rcInc
  by_cases hqp : q = p
  · simp [hqp]
  · simp [hqp]

theorem dropAll_rcInc_cancel (h : Heap) (ptrs : List Nat) (p : Nat) :
    dropAll (rcInc h p) (p :: ptrs) = dropAll h ptrs := by
  unfold dropAll
  simp only [List.foldl_cons, rcDec_rcInc]

theorem rcDec_comm (h : Heap) (p q : Nat) :
    rcDec (rcDec h p) q = rcDec (rcDec h q) p := by
  funext r
  unfold rcDec
  split <;> split <;> omega

theorem dropAll_append (h : Heap) (xs ys : List Nat) :
    dropAll h (xs ++ ys) = dropAll (dropAll h xs) ys := by
  unfold dropAll
  exact List.foldl_append

theorem dropAll_reverse (h : Heap) : ∀ ptrs : List Nat,
    dropAll h ptrs.reverse = dropAll h ptrs
  | [] => rfl
  | p :: ps => by
      rw [List.reverse_cons, dropAll_append, dropAll_reverse h ps]
      unfold dropAll
      simp only [List.foldl_cons, List.foldl_nil]
      -- Push `rcDec _ p` past `foldl rcDec h ps`
      have hpush : ∀ (h0 : Heap) (qs : List Nat),
          rcDec (qs.foldl rcDec h0) p = qs.foldl rcDec (rcDec h0 p) := by
        intro h0 qs
        induction qs generalizing h0 with
        | nil => rfl
        | cons q qs ih =>
            simp only [List.foldl_cons]
            rw [ih (rcDec h0 q), rcDec_comm]
      exact hpush h ps

/-- Evaluated argument value: either an unboxed scalar or an owned Perceus RC handle. -/
inductive ArgVal where
  | scalar (v : Int)
  | rc (ptr : Nat)
  deriving DecidableEq, Repr

/-- Outcome of evaluating a single call argument expression. -/
inductive ArgOutcome where
  | ok (v : ArgVal)
  | bubble (atomTag : Nat)
  deriving DecidableEq, Repr

/-- Result of left-to-right multi-argument call evaluation with atom bubbling. -/
inductive CallEvalOutcome where
  | argsOk (vals : List ArgVal)
  | bubbled (atomTag : Nat) (bubbleIdx : Nat)
  deriving DecidableEq, Repr

/-- Extract all owned RC pointer handles from an evaluated argument list. -/
def rcPtrsOf : List ArgVal → List Nat
  | [] => []
  | .scalar _ :: rest => rcPtrsOf rest
  | .rc p :: rest => p :: rcPtrsOf rest

/-- Left-to-right short-circuit argument evaluator with Perceus cleanup on failure-atom bubble:
    when arg `k` evaluates to `.bubble tag`, every previously evaluated owned RC handle in
    `ownedAcc` (from args `0 .. k-1`) is dropped before returning `.bubbled tag k`. -/
def evalArgsLoop (h : Heap) (idx : Nat) (ownedAcc : List Nat) (valsAcc : List ArgVal) :
    List ArgOutcome → Heap × CallEvalOutcome
  | [] => (h, .argsOk valsAcc.reverse)
  | .ok (.scalar v) :: rest =>
      evalArgsLoop h (idx + 1) ownedAcc (.scalar v :: valsAcc) rest
  | .ok (.rc ptr) :: rest =>
      evalArgsLoop (rcInc h ptr) (idx + 1) (ptr :: ownedAcc) (.rc ptr :: valsAcc) rest
  | .bubble tag :: _ =>
      (dropAll h ownedAcc, .bubbled tag idx)

/-- Top-level multi-argument call evaluation entry point. -/
def evalArgs (h : Heap) (args : List ArgOutcome) : Heap × CallEvalOutcome :=
  evalArgsLoop h 0 [] [] args

private theorem evalArgsLoop_bubble_rc_balanced
    (h : Heap) (idx : Nat) (ownedAcc : List Nat) (valsAcc : List ArgVal)
    (args : List ArgOutcome) (tag k : Nat)
    (hb : (evalArgsLoop h idx ownedAcc valsAcc args).2 = .bubbled tag k) :
    (evalArgsLoop h idx ownedAcc valsAcc args).1 = dropAll h ownedAcc := by
  induction args generalizing h idx ownedAcc valsAcc with
  | nil =>
      simp only [evalArgsLoop] at hb
      cases hb
  | cons a rest ih =>
      cases a with
      | ok v =>
          cases v with
          | scalar n =>
              simp only [evalArgsLoop] at hb ⊢
              exact ih h (idx + 1) ownedAcc (.scalar n :: valsAcc) hb
          | rc ptr =>
              simp only [evalArgsLoop] at hb ⊢
              rw [ih (rcInc h ptr) (idx + 1) (ptr :: ownedAcc) (.rc ptr :: valsAcc) hb]
              exact dropAll_rcInc_cancel h ownedAcc ptr
      | bubble t =>
          simp only [evalArgsLoop]

/-- Main Pillar 3 Theorem (Perceus RC Balance on Atom Bubbling):
    Whenever ANY argument `k` evaluates to a failure atom `.bubble tag`, the
    left-to-right bubbling cleanup drops every previously evaluated RC handle
    and restores the heap to exact pointwise equality with `h0` (zero RC leaks,
    zero double-frees). -/
theorem evalArgs_bubble_preserves_rc_balance
    (h0 : Heap) (args : List ArgOutcome) (tag k : Nat)
    (hb : (evalArgs h0 args).2 = .bubbled tag k) :
    (evalArgs h0 args).1 = h0 := by
  unfold evalArgs at hb ⊢
  rw [evalArgsLoop_bubble_rc_balanced h0 0 [] [] args tag k hb]
  rfl

private theorem evalArgsLoop_short_circuit
    (h : Heap) (idx : Nat) (ownedAcc : List Nat) (valsAcc : List ArgVal)
    (prefixOk : List ArgVal) (tag : Nat) (suffix : List ArgOutcome) :
    evalArgsLoop h idx ownedAcc valsAcc (prefixOk.map ArgOutcome.ok ++ (.bubble tag :: suffix)) =
    (dropAll h ownedAcc, .bubbled tag (idx + prefixOk.length)) := by
  induction prefixOk generalizing h idx ownedAcc valsAcc with
  | nil =>
      simp only [List.map_nil, List.nil_append, evalArgsLoop, List.length_nil, Nat.add_zero]
  | cons v rest ih =>
      cases v with
      | scalar n =>
          simp only [List.map_cons, List.cons_append, evalArgsLoop, List.length_cons]
          rw [ih h (idx + 1) ownedAcc (.scalar n :: valsAcc)]
          have : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
          rw [this]
      | rc ptr =>
          simp only [List.map_cons, List.cons_append, evalArgsLoop, List.length_cons]
          rw [ih (rcInc h ptr) (idx + 1) (ptr :: ownedAcc) (.rc ptr :: valsAcc),
              dropAll_rcInc_cancel]
          have : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
          rw [this]

/-- Left-to-right short-circuit theorem:
    When `prefixOk` all succeed and the next argument is `.bubble tag`, evaluation
    short-circuits immediately at index `prefixOk.length`, NEVER evaluates `suffix`
    (even if `suffix` allocates RC objects or bubbles a different atom), and
    restores the exact initial heap `h0`. -/
theorem evalArgs_short_circuit_left_to_right
    (h0 : Heap) (prefixOk : List ArgVal) (tag : Nat) (suffix : List ArgOutcome) :
    evalArgs h0 (prefixOk.map ArgOutcome.ok ++ (.bubble tag :: suffix)) =
    (h0, .bubbled tag prefixOk.length) := by
  unfold evalArgs
  rw [evalArgsLoop_short_circuit h0 0 [] [] prefixOk tag suffix]
  simp [dropAll]

private theorem rcPtrsOf_reverse (vs : List ArgVal) :
    rcPtrsOf vs.reverse = (rcPtrsOf vs).reverse := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
      cases v with
      | scalar n =>
          simp only [List.reverse_cons, rcPtrsOf]
          have hApp : ∀ xs ys : List ArgVal, rcPtrsOf (xs ++ ys) = rcPtrsOf xs ++ rcPtrsOf ys := by
            intro xs ys
            induction xs with
            | nil => rfl
            | cons x xs' ihx =>
                cases x with
                | scalar _ => simp [rcPtrsOf, ihx]
                | rc _ => simp [rcPtrsOf, ihx]
          rw [hApp, ih]; simp [rcPtrsOf]
      | rc p =>
          simp only [List.reverse_cons, rcPtrsOf]
          have hApp : ∀ xs ys : List ArgVal, rcPtrsOf (xs ++ ys) = rcPtrsOf xs ++ rcPtrsOf ys := by
            intro xs ys
            induction xs with
            | nil => rfl
            | cons x xs' ihx =>
                cases x with
                | scalar _ => simp [rcPtrsOf, ihx]
                | rc _ => simp [rcPtrsOf, ihx]
          rw [hApp, ih]; simp [rcPtrsOf]

private theorem evalArgsLoop_ok_rc_balanced
    (h : Heap) (idx : Nat) (ownedAcc : List Nat) (valsAcc : List ArgVal)
    (args : List ArgOutcome) (vals : List ArgVal)
    (hmatch : ownedAcc = rcPtrsOf valsAcc)
    (hok : (evalArgsLoop h idx ownedAcc valsAcc args).2 = .argsOk vals) :
    dropAll (evalArgsLoop h idx ownedAcc valsAcc args).1 (rcPtrsOf vals) = dropAll h ownedAcc := by
  induction args generalizing h idx ownedAcc valsAcc with
  | nil =>
      simp only [evalArgsLoop] at hok ⊢
      injection hok with hvals
      subst hvals
      rw [rcPtrsOf_reverse, dropAll_reverse, hmatch]
  | cons a rest ih =>
      cases a with
      | ok v =>
          cases v with
          | scalar n =>
              simp only [evalArgsLoop] at hok ⊢
              exact ih h (idx + 1) ownedAcc (.scalar n :: valsAcc) hmatch hok
          | rc ptr =>
              simp only [evalArgsLoop] at hok ⊢
              have hm' : ptr :: ownedAcc = rcPtrsOf (.rc ptr :: valsAcc) := by
                simp [rcPtrsOf, hmatch]
              rw [ih (rcInc h ptr) (idx + 1) (ptr :: ownedAcc) (.rc ptr :: valsAcc) hm' hok]
              exact dropAll_rcInc_cancel h ownedAcc ptr
      | bubble t =>
          simp only [evalArgsLoop] at hok
          cases hok

/-- Full call-lifecycle RC balance when all arguments succeed:
    when the callee consumes/drops all owned RC handles in `vals`, the heap returns to `h0`. -/
theorem evalArgs_ok_then_callee_drop_rc_balanced
    (h0 : Heap) (args : List ArgOutcome) (vals : List ArgVal)
    (hok : (evalArgs h0 args).2 = .argsOk vals) :
    dropAll (evalArgs h0 args).1 (rcPtrsOf vals) = h0 := by
  unfold evalArgs at hok ⊢
  rw [evalArgsLoop_ok_rc_balanced h0 0 [] [] args vals rfl hok]
  rfl

/-! ============================================================================
    Part 4: Three Fail-Closed Negative Controls
    ============================================================================ -/

/-- Negative Control 1 (Buggy bubbling without RC cleanup):
    Forgetting to drop previously evaluated RC arguments on `.bubble`. -/
def evalArgsLoopBuggyNoDrop (h : Heap) (idx : Nat) (valsAcc : List ArgVal) :
    List ArgOutcome → Heap × CallEvalOutcome
  | [] => (h, .argsOk valsAcc.reverse)
  | .ok (.scalar v) :: rest =>
      evalArgsLoopBuggyNoDrop h (idx + 1) (.scalar v :: valsAcc) rest
  | .ok (.rc ptr) :: rest =>
      evalArgsLoopBuggyNoDrop (rcInc h ptr) (idx + 1) (.rc ptr :: valsAcc) rest
  | .bubble tag :: _ =>
      -- BUG: omits `dropAll h ownedAcc`!
      (h, .bubbled tag idx)

def evalArgsBuggyNoDrop (h : Heap) (args : List ArgOutcome) : Heap × CallEvalOutcome :=
  evalArgsLoopBuggyNoDrop h 0 [] args

/-- Negative Control 1 Theorem:
    Missing RC drop on `arg0` when `arg1` bubbles leaks `+1` RC on `arg0` (`h_final 42 = 1 ≠ 0`),
    violating Perceus RC balance (`h_final ≠ h0`). -/
theorem neg_missing_rc_drop_arg0_when_arg1_bubbles :
    let h0 : Heap := fun _ => 0
    let args : List ArgOutcome := [.ok (.rc 42), .bubble 7]
    (evalArgsBuggyNoDrop h0 args).2 = .bubbled 7 1 ∧
    (evalArgsBuggyNoDrop h0 args).1 42 = 1 ∧
    (evalArgsBuggyNoDrop h0 args).1 ≠ h0 := by
  refine ⟨rfl, rfl, ?_⟩
  intro heq
  have h42 := congrFun heq 42
  simp [evalArgsBuggyNoDrop, evalArgsLoopBuggyNoDrop, rcInc] at h42

/-- Negative Control 2 (Corrupted Richardson weight):
    Using weight `+3` instead of `+2` on `S3` fails to cancel the `O(h^2)` error term. -/
def richardsonWrongWeight (s1 s2 s3 h : Q) : Q :=
  (270 * s1 - 27 * s2 + 3 * s3) / (45 * (h * h))

def hessianWrongWeight {n : Nat} (f : (Fin n → Q) → Q) (x : Fin n → Q)
    (i j : Fin n) (h : Q) : Q :=
  let s1 := stencilS f x i j (h / 4)
  let s2 := stencilS f x i j ((2 * h) / 4)
  let s3 := stencilS f x i j ((3 * h) / 4)
  richardsonWrongWeight s1 s2 s3 h

private theorem finProdQ_one (g : Fin 1 → Q) : finProdQ g = g ⟨0, Nat.zero_lt_succ 0⟩ := by
  change (1 : Q) * g ⟨0, Nat.zero_lt_succ 0⟩ = g ⟨0, Nat.zero_lt_succ 0⟩
  exact Q.one_mul _

private theorem finProdQ_two (g : Fin 2 → Q) :
    finProdQ g = g ⟨0, Nat.zero_lt_succ 1⟩ * g ⟨1, Nat.lt_succ_self 1⟩ := by
  change ((1 : Q) * g ⟨0, Nat.zero_lt_succ 1⟩) * g ⟨1, Nat.lt_succ_self 1⟩ =
         g ⟨0, Nat.zero_lt_succ 1⟩ * g ⟨1, Nat.lt_succ_self 1⟩
  rw [Q.one_mul]

/-- Negative Control 2 Theorem:
    On the degree-4 polynomial `p(x) = x^4` at `x = 0, h = 4`, the exact 2nd derivative is `0`,
    but the wrong Richardson weight `+3*S3` yields `2592 / 720 ≠ 0`. -/
theorem neg_wrong_richardson_weight_fails_deg4 :
    let p : MVPoly 1 := [{ coeff := 1, exps := fun _ => 4 }]
    let x : Fin 1 → Q := fun _ => 0
    let i0 : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
    let h : Q := 4
    PolyDegLe 5 p ∧
    h ≠ 0 ∧
    hessianWrongWeight (evalPoly p) x i0 i0 h ≠
      exactHessian p x i0 i0 := by
  refine ⟨?_, Q.ofInt_ne_zero (n := 4) (by omega), ?_⟩
  · intro m hm
    cases hm with
    | head =>
        change finSumNat (fun _ : Fin 1 => 4) ≤ 5
        decide
    | tail _ hnil => cases hnil
  · intro heq
    have h4ne : (4 : Q) ≠ 0 := Q.ofInt_ne_zero (n := 4) (by omega)
    have h45ne : (45 : Q) ≠ 0 := Q.ofInt_ne_zero (n := 45) (by omega)
    let i0 : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
    have hEval : ∀ y : Fin 1 → Q,
        evalPoly [{ coeff := 1, exps := fun _ => 4 }] y = (y i0) ^ 4 := by
      intro y
      change (1 : Q) * finProdQ (fun k => (y k) ^ 4) + 0 = (y i0) ^ 4
      rw [finProdQ_one]
      grind
    have hRHS : exactHessian [{ coeff := 1, exps := fun _ => 4 }] (fun _ => 0) i0 i0 = 0 := by
      change ((((3 : Nat) : Q) * (((4 : Nat) : Q) * 1)) *
        finProdQ (fun k : Fin 1 => (0 : Q) ^ (if k = i0 then 2 else if k = i0 then 3 else 4)) + 0) = 0
      rw [finProdQ_one]
      have h0 : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = i0 := rfl
      simp only [h0, ↓reduceIte]
      grind
    have hLHS : hessianWrongWeight (evalPoly [{ coeff := 1, exps := fun _ => 4 }]) (fun _ => 0)
        i0 i0 4 = (2592 : Q) / 720 := by
      unfold hessianWrongWeight richardsonWrongWeight stencilS
      simp only [hEval]
      have hb : ∀ d1 d2 : Q, bump2 (fun _ : Fin 1 => (0 : Q)) i0 i0 d1 d2 i0 = d1 + d2 := by
        intro d1 d2; unfold bump2 bump; simp only [↓reduceIte]; grind
      simp only [hb, Q.pow_succ, Q.pow_zero]
      grind
    rw [hLHS, hRHS] at heq
    have h720ne : (720 : Q) ≠ 0 := Q.ofInt_ne_zero (n := 720) (by omega)
    have h2592 : (2592 : Q) = 0 := by
      calc (2592 : Q) = ((2592 : Q) / 720) * 720 := (Q.div_mul_cancel 2592 h720ne).symm
        _ = 0 * 720 := by rw [heq]
        _ = 0 := Q.zero_mul 720
    exact Q.ofInt_ne_zero (n := 2592) (by omega) h2592

/-- Negative Control 3 (Naive asymmetric finite-difference stencil):
    Forward difference in `i`, backward difference in `j`. -/
def hessianAsym {n : Nat} (f : (Fin n → Q) → Q) (x : Fin n → Q) (i j : Fin n) (h : Q) : Q :=
  (f (bump x i h) - f (bump2 x i j h (-h)) - f x + f (bump x j (-h))) / (h * h)

/-- Negative Control 3 Theorem:
    On the degree-3 polynomial `p(x_0, x_1) = x_0^2 * x_1` at `x = (0, 0), h = 1`,
    the naive asymmetric stencil breaks Hessian symmetry (`H_01 = 1 ≠ -1 = H_10`),
    whereas `hessianRich6` recovers exact symmetry (`H_01 = H_10 = 0`). -/
theorem neg_asymmetric_stencil_breaks_hessian_symmetry :
    let p : MVPoly 2 := [{ coeff := 1, exps := fun k => if k.val = 0 then 2 else 1 }]
    let x : Fin 2 → Q := fun _ => 0
    let i0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
    let i1 : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
    PolyDegLe 5 p ∧
    hessianAsym (evalPoly p) x i0 i1 1 ≠ hessianAsym (evalPoly p) x i1 i0 1 := by
  refine ⟨?_, ?_⟩
  · intro m hm
    cases hm with
    | head =>
        change finSumNat (fun k : Fin 2 => if k.val = 0 then 2 else 1) ≤ 5
        decide
    | tail _ hnil => cases hnil
  · intro heq
    let i0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
    let i1 : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
    have hEval : ∀ y : Fin 2 → Q,
        evalPoly [{ coeff := 1, exps := fun k => if k.val = 0 then 2 else 1 }] y =
        ((y i0) ^ 2) * ((y i1) ^ 1) := by
      intro y
      change (1 : Q) * finProdQ (fun k : Fin 2 => (y k) ^ (if k.val = 0 then 2 else 1)) + 0 = _
      rw [finProdQ_two]
      simp only [↓reduceIte]
      have h10 : ¬ ((1 : Nat) = 0) := by omega
      simp only [h10, ↓reduceIte]
      grind
    have h01 : hessianAsym (evalPoly [{ coeff := 1, exps := fun k => if k.val = 0 then 2 else 1 }])
        (fun _ => 0) i0 i1 1 = 1 := by
      unfold hessianAsym
      simp only [hEval]
      have hne : i0 ≠ i1 := by decide
      have hne' : i1 ≠ i0 := by decide
      unfold bump2 bump
      simp only [hne, hne', ↓reduceIte, Q.pow_succ, Q.pow_zero]
      grind
    have h10 : hessianAsym (evalPoly [{ coeff := 1, exps := fun k => if k.val = 0 then 2 else 1 }])
        (fun _ => 0) i1 i0 1 = -1 := by
      unfold hessianAsym
      simp only [hEval]
      have hne : i0 ≠ i1 := by decide
      have hne' : i1 ≠ i0 := by decide
      unfold bump2 bump
      simp only [hne, hne', ↓reduceIte, Q.pow_succ, Q.pow_zero]
      grind
    rw [h01, h10] at heq
    have h2 : (2 : Q) = 0 := by grind
    exact Q.ofInt_ne_zero (n := 2) (by omega) h2

/-! ============================================================================
    Part 5: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.richardson_eliminates_O_h2_and_O_h4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.richardson_eliminates_O_h2_and_O_h4

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.hessianRich6_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.hessianRich6_symm

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.hessianRich6_exact_poly_deg_le_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.hessianRich6_exact_poly_deg_le_5

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.exactHessian_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.exactHessian_symm

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.hessianRich6_poly_deg_le_5_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.hessianRich6_poly_deg_le_5_symm

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.jvp_vjp_adjoint_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.jvp_vjp_adjoint_consistent

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.jvp_vjp_scalar_adjoint_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.jvp_vjp_scalar_adjoint_consistent

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.poly_jvp_vjp_adjoint_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.poly_jvp_vjp_adjoint_consistent

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.jvp_chain_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.jvp_chain_rule

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.vjp_chain_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.vjp_chain_rule

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.evalArgs_bubble_preserves_rc_balance' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.evalArgs_bubble_preserves_rc_balance

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.evalArgs_short_circuit_left_to_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.evalArgs_short_circuit_left_to_right

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.evalArgs_ok_then_callee_drop_rc_balanced' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.evalArgs_ok_then_callee_drop_rc_balanced

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.neg_missing_rc_drop_arg0_when_arg1_bubbles' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.neg_missing_rc_drop_arg0_when_arg1_bubbles

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.neg_wrong_richardson_weight_fails_deg4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.neg_wrong_richardson_weight_fails_deg4

/--
info: 'ZedVerify.AdHessianAtomBubbleSound.neg_asymmetric_stencil_breaks_hessian_symmetry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdHessianAtomBubbleSound.neg_asymmetric_stencil_breaks_hessian_symmetry

end ZedVerify.AdHessianAtomBubbleSound
