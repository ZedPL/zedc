/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Fast-Math Newton-Raphson Reciprocal (`rcp`) and Inverse Square Root (`rsqrt`)
  Exact Rational Algebraic Error Recurrences, Minimax/Quadratic Seed Error Certificates,
  Exact Power-of-2 Range-Reduction Invariance, Certified Tier Convergence Bounds
  (`T1 <= 5e-4`, `T2 <= 5e-7`, `T3 <= 5e-11`), and Audit #21 F-06 Pre-Fix Counterexamples.

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FastMathNrTierErrorSound.lean
  Mirrors:
    - `zed/backend/approx_quant/fast_math.zed`
        (`fast_math_cert_rel_err`, `fast_math_steps_for`, `approx_admit_kernel`,
         `fast_rcp_nr`, `fast_rsqrt_nr`)
    - Audit #21 Finding F-06 (`21_hdl_mlir_dist_audit.md`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `native_decide`,
  zero `unsafe`, zero warnings):

    Part 1 — Exact Rational Arithmetic (`Q`) & Ordered-Field Congruence Algebra
    Part 2 — Certified Fast-Math Tier Policy Model (`T1 <= 5e-4`, `T2 <= 5e-7`, `T3 <= 5e-11`,
             `steps = tier + 1` vs. pre-fix `steps = tier`)
    Part 3 — Newton-Raphson Reciprocal `x_{k+1} = x_k * (2 - a * x_k)`:
             Exact Error Recurrence `e_{k+1} = e_k^2`, Closed Form `e_k = e_0^(2^k)`,
             Minimax Linear Seed `48/17 - 32/17 * m` (`|e_0| <= 1/17` on `[1/2, 1]`),
             Power-of-2 Scaling Invariance, Certified T1/T2/T3 Bounds (`steps = 2, 3, 4`),
             and Audit #21 F-06 Counterexamples (`steps = 1, 2, 3` Violate T1/T2/T3)
    Part 4 — Newton-Raphson Inverse Square Root `y_{k+1} = y_k * (3 - a * y_k^2) / 2`:
             Exact Error Recurrence `e_{k+1} = e_k^2 * (3 - e_k) / 2`, Monotonicity &
             Quadratic Envelope `0 <= e_{k+1} <= (3/2) * e_k^2`, Bernstein-Certified
             Quadratic Seed `2.59 - 2.66*m + 1.06*m^2` (`|e_0| <= 1/10` on `m in [1/4, 1]`),
             Even-Power Scaling Invariance, Certified T1/T2/T3 Bounds (`steps = 2, 3, 4`),
             and Audit #21 F-06 Counterexamples (`steps = 1, 2, 3` Violate T1/T2/T3)
    Part 5 — Unified Fast-Math NR Tier Soundness Theorem & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/FastMathNrTierErrorSound.lean
-/

namespace ZedVerify.FastMathNrTierErrorSound

/-! ============================================================================
    Part 1: Exact Rational Arithmetic (`Q`) & Ordered-Field Algebra
    ============================================================================ -/

/-- Exact unreduced rational number `num / den` with strictly positive denominator. -/
structure Q where
  num : Int
  den : Int
  den_pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩
def ofFrac (n d : Int) (hd : 0 < d) : Q := ⟨n, d, hd⟩

def zero : Q := ofInt 0
def one : Q := ofInt 1
def two : Q := ofInt 2
def three : Q := ofInt 3

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def div2 (a : Q) : Q :=
  ⟨a.num, 2 * a.den, by have := a.den_pos; omega⟩

def inv (a : Q) (hne : a.num ≠ 0) : Q :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else ⟨-a.den, -a.num, by omega⟩

def div (a b : Q) (hne : b.num ≠ 0) : Q :=
  a.mul (b.inv hne)

def sq (a : Q) : Q := a.mul a

def pow (a : Q) : Nat → Q
  | 0 => one
  | n + 1 => a.mul (a.pow n)

def abs (a : Q) : Q :=
  if a.num < 0 then a.neg else a

/-- Semantic equality of rationals (`a.num * b.den = b.num * a.den`). -/
def Eq (a b : Q) : Prop := a.num * b.den = b.num * a.den

/-- Semantic non-strict order (`a.num * b.den <= b.num * a.den`). -/
def Le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den

/-- Semantic strict order (`a.num * b.den < b.num * a.den`). -/
def Lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

infix:50 " ≈ " => Q.Eq
infix:50 " ≤q " => Q.Le
infix:50 " <q " => Q.Lt
infixl:65 " +q " => Q.add
infixl:65 " -q " => Q.sub
infixl:70 " *q " => Q.mul
prefix:75 "-q" => Q.neg

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := by grind
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

private theorem int_mul_cancel_pos {x y d : Int} (hd : 0 < d) (h : x * d = y * d) : x = y := by
  have h0 : (x - y) * d = 0 := by grind
  rcases Int.mul_eq_zero.mp h0 with hxy | hd0
  · omega
  · omega

private theorem int_le_of_mul_pos {x y d : Int} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y := by
  if hxy : x ≤ y then exact hxy
  else
    have hgt : y < x := by omega
    have hmul : y * d < x * d := Int.mul_lt_mul_of_pos_right hgt hd
    omega

private theorem int_lt_of_mul_pos {x y d : Int} (hd : 0 < d) (h : x * d < y * d) : x < y := by
  if hxy : x < y then exact hxy
  else
    have hle : y ≤ x := by omega
    have hmul : y * d ≤ x * d := Int.mul_le_mul_of_nonneg_right hle (by omega)
    omega

theorem eq_refl (a : Q) : a ≈ a := rfl

theorem eq_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem eq_trans {a b c : Q} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  unfold Eq at *
  apply int_mul_cancel_pos b.den_pos
  grind

theorem add_congr {a1 a2 b1 b2 : Q} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    (a1 +q b1) ≈ (a2 +q b2) := by
  unfold Eq add at *; dsimp at *; grind

theorem sub_congr {a1 a2 b1 b2 : Q} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    (a1 -q b1) ≈ (a2 -q b2) := by
  unfold Eq sub at *; dsimp at *; grind

theorem mul_congr {a1 a2 b1 b2 : Q} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    (a1 *q b1) ≈ (a2 *q b2) := by
  unfold Eq mul at *; dsimp at *; grind

theorem div2_congr {a b : Q} (h : a ≈ b) : a.div2 ≈ b.div2 := by
  unfold Eq div2 at *; dsimp at *; grind

theorem pow_congr {a b : Q} (h : a ≈ b) : ∀ n : Nat, a.pow n ≈ b.pow n
  | 0 => eq_refl one
  | n + 1 => mul_congr h (pow_congr h n)

theorem mul_one_left (a : Q) : one *q a ≈ a := by
  unfold Eq mul one ofInt; dsimp; grind

theorem mul_one_right (a : Q) : a *q one ≈ a := by
  unfold Eq mul one ofInt; dsimp; grind

theorem mul_assoc (a b c : Q) : (a *q b) *q c ≈ a *q (b *q c) := by
  unfold Eq mul; dsimp; grind

theorem pow_add (a : Q) : ∀ m n : Nat, a.pow (m + n) ≈ a.pow m *q a.pow n
  | 0, n => by
    have h0 : a.pow (0 + n) = a.pow n := by simp
    rw [h0]
    exact eq_symm (mul_one_left (a.pow n))
  | m + 1, n => by
    have ih := pow_add a m n
    have h1 : a.pow (m + 1 + n) = a *q a.pow (m + n) := by
      have : m + 1 + n = (m + n) + 1 := by omega
      rw [this]; rfl
    rw [h1]
    have h2 : a *q a.pow (m + n) ≈ a *q (a.pow m *q a.pow n) :=
      mul_congr (eq_refl a) ih
    have h3 : a *q (a.pow m *q a.pow n) ≈ (a *q a.pow m) *q a.pow n :=
      eq_symm (mul_assoc a (a.pow m) (a.pow n))
    exact eq_trans h2 h3

theorem le_refl (a : Q) : a ≤q a := Int.le_refl _

theorem le_of_eq {a b : Q} (h : a ≈ b) : a ≤q b := by
  unfold Eq Le at *; omega

theorem le_trans {a b c : Q} (hab : a ≤q b) (hbc : b ≤q c) : a ≤q c := by
  unfold Le at *
  apply int_le_of_mul_pos b.den_pos
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (by have := c.den_pos; omega)
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (by have := a.den_pos; omega)
  have eq1 : b.num * a.den * c.den = b.num * c.den * a.den := by grind
  have eq2 : a.num * c.den * b.den = a.num * b.den * c.den := by grind
  have eq3 : c.num * a.den * b.den = c.num * b.den * a.den := by grind
  omega

theorem le_of_eq_left {a1 a2 b : Q} (heq : a1 ≈ a2) (hle : a2 ≤q b) : a1 ≤q b :=
  le_trans (le_of_eq heq) hle

theorem le_of_eq_right {a b1 b2 : Q} (hle : a ≤q b1) (heq : b1 ≈ b2) : a ≤q b2 :=
  le_trans hle (le_of_eq heq)

theorem lt_of_lt_of_le {a b c : Q} (hab : a <q b) (hbc : b ≤q c) : a <q c := by
  unfold Lt Le at *
  apply int_lt_of_mul_pos b.den_pos
  have h1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Int.mul_lt_mul_of_pos_right hab c.den_pos
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (by have := a.den_pos; omega)
  have eq1 : b.num * a.den * c.den = b.num * c.den * a.den := by grind
  have eq2 : a.num * c.den * b.den = a.num * b.den * c.den := by grind
  have eq3 : c.num * a.den * b.den = c.num * b.den * a.den := by grind
  omega

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤q b) (hbc : b <q c) : a <q c := by
  unfold Lt Le at *
  apply int_lt_of_mul_pos b.den_pos
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (by have := c.den_pos; omega)
  have h2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Int.mul_lt_mul_of_pos_right hbc a.den_pos
  have eq1 : b.num * a.den * c.den = b.num * c.den * a.den := by grind
  have eq2 : a.num * c.den * b.den = a.num * b.den * c.den := by grind
  have eq3 : c.num * a.den * b.den = c.num * b.den * a.den := by grind
  omega

theorem lt_of_eq_right {a b1 b2 : Q} (hlt : a <q b1) (heq : b1 ≈ b2) : a <q b2 :=
  lt_of_lt_of_le hlt (le_of_eq heq)

theorem lt_of_eq_left {a1 a2 b : Q} (heq : a1 ≈ a2) (hlt : a2 <q b) : a1 <q b :=
  lt_of_le_of_lt (le_of_eq heq) hlt

theorem lt_trans {a b c : Q} (hab : a <q b) (hbc : b <q c) : a <q c :=
  lt_of_lt_of_le hab (by unfold Lt Le at *; omega)

theorem zero_le_iff (a : Q) : zero ≤q a ↔ 0 ≤ a.num := by
  unfold Le zero ofInt; dsimp; omega

theorem nonneg_of_sq (a : Q) : zero ≤q (a *q a) := by
  rw [zero_le_iff]
  unfold mul; dsimp
  exact int_sq_nonneg a.num

theorem add_nonneg {a b : Q} (ha : zero ≤q a) (hb : zero ≤q b) : zero ≤q (a +q b) := by
  rw [zero_le_iff] at ha hb ⊢
  unfold add; dsimp
  have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha (by have := b.den_pos; omega)
  have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg hb (by have := a.den_pos; omega)
  omega

theorem mul_nonneg {a b : Q} (ha : zero ≤q a) (hb : zero ≤q b) : zero ≤q (a *q b) := by
  rw [zero_le_iff] at ha hb ⊢
  unfold mul; dsimp
  exact Int.mul_nonneg ha hb

theorem div2_nonneg {a : Q} (ha : zero ≤q a) : zero ≤q a.div2 := by
  rw [zero_le_iff] at ha ⊢; exact ha

theorem div2_le_div2 {a b : Q} (h : a ≤q b) : a.div2 ≤q b.div2 := by
  unfold Le div2 at *; dsimp at *
  have e1 : a.num * (2 * b.den) = 2 * (a.num * b.den) := by grind
  have e2 : b.num * (2 * a.den) = 2 * (b.num * a.den) := by grind
  omega

theorem sub_nonneg_iff {a b : Q} : zero ≤q (b -q a) ↔ a ≤q b := by
  unfold Le zero ofInt sub; dsimp; omega

theorem abs_nonneg (a : Q) : zero ≤q a.abs := by
  unfold abs
  split
  · rw [zero_le_iff]; unfold neg; dsimp; omega
  · rw [zero_le_iff]; omega

theorem abs_eq_self_of_nonneg {a : Q} (ha : zero ≤q a) : a.abs ≈ a := by
  rw [zero_le_iff] at ha
  unfold abs
  split
  · omega
  · exact eq_refl a

theorem abs_le_iff {a b : Q} : a.abs ≤q b ↔ (-qb ≤q a ∧ a ≤q b) := by
  unfold abs
  split
  · rename_i hneg
    unfold Le neg; dsimp
    constructor
    · intro h
      have h1 : (-b.num) * a.den ≤ a.num * b.den := by grind
      have hpos : 0 < (-a.num) * b.den := Int.mul_pos (by omega) b.den_pos
      have h3 : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos hneg b.den_pos
      exact ⟨h1, by omega⟩
    · intro ⟨h1, _⟩; grind
  · rename_i hge
    unfold Le neg; dsimp
    constructor
    · intro h
      have hpos : 0 ≤ a.num := by omega
      have h2 : 0 ≤ a.num * b.den := Int.mul_nonneg hpos (by have := b.den_pos; omega)
      have h3 : 0 ≤ b.num * a.den := by omega
      exact ⟨by grind, h⟩
    · intro ⟨_, h2⟩; exact h2

theorem abs_le_of_nonneg_le {a b : Q} (h0 : zero ≤q a) (hab : a ≤q b) : a.abs ≤q b :=
  le_of_eq_left (abs_eq_self_of_nonneg h0) hab

theorem mul_le_mul_of_nonneg {a b c d : Q}
    (ha : zero ≤q a) (hc : zero ≤q c) (hab : a ≤q b) (hcd : c ≤q d) :
    (a *q c) ≤q (b *q d) := by
  rw [zero_le_iff] at ha hc
  unfold Le mul at *; dsimp at *
  have hb : 0 ≤ b.num := by
    have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha (by have := b.den_pos; omega)
    have h2 : 0 ≤ b.num * a.den := by omega
    if hbn : 0 ≤ b.num then exact hbn
    else
      have : b.num * a.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) a.den_pos
      omega
  have h1 : a.num * b.den * (c.num * d.den) ≤ b.num * a.den * (c.num * d.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc (by have := d.den_pos; omega))
  have h2 : b.num * a.den * (c.num * d.den) ≤ b.num * a.den * (d.num * c.den) :=
    Int.mul_le_mul_of_nonneg_left hcd (Int.mul_nonneg hb (by have := a.den_pos; omega))
  have e1 : (a.num * c.num) * (b.den * d.den) = a.num * b.den * (c.num * d.den) := by grind
  have e2 : (b.num * d.num) * (a.den * c.den) = b.num * a.den * (d.num * c.den) := by grind
  omega

theorem sq_le_sq_of_abs_le {a b : Q} (h : a.abs ≤q b) : (a *q a) ≤q (b *q b) := by
  have ha0 : zero ≤q a.abs := abs_nonneg a
  have hsq_eq : (a *q a) ≈ (a.abs *q a.abs) := by
    unfold abs
    split
    · unfold Eq mul neg; dsimp; grind
    · exact eq_refl _
  exact le_of_eq_left hsq_eq (mul_le_mul_of_nonneg ha0 ha0 h h)

theorem pow_nonneg {a : Q} (ha : zero ≤q a) : ∀ n : Nat, zero ≤q a.pow n
  | 0 => by rw [zero_le_iff]; unfold pow one ofInt; dsimp; omega
  | n + 1 => mul_nonneg ha (pow_nonneg ha n)

theorem pow_le_pow_of_nonneg {a b : Q} (ha : zero ≤q a) (hab : a ≤q b) :
    ∀ n : Nat, a.pow n ≤q b.pow n
  | 0 => le_refl one
  | n + 1 => mul_le_mul_of_nonneg ha (pow_nonneg ha n) hab (pow_le_pow_of_nonneg ha hab n)

theorem eq_mul_inv_cancel {a b p : Q} (hp : p.num ≠ 0) :
    ((a *q p) *q (b.div p hp)) ≈ (a *q b) := by
  unfold div inv
  split <;> (unfold Eq mul; dsimp; grind)

end Q

open Q

/-! ============================================================================
    Part 2: Certified Fast-Math Tier Policy Model (`fast_math.zed`)
    ============================================================================ -/

/-- Newton-Raphson fast-math kernels (`op_id = 1` for `rcp`, `op_id = 2` for `rsqrt`). -/
inductive NrOp where
  | rcp
  | rsqrt
  deriving DecidableEq

/-- Precision tiers mirroring `fast_math_cert_rel_err` (`1=Fast`, `2=RemezMid`, `3=RemezHigh`). -/
inductive Tier where
  | t1
  | t2
  | t3
  deriving DecidableEq

/-- Exact certified relative error bound per tier (`5e-4`, `5e-7`, `5e-11`). -/
def tierBound : Tier → Q
  | .t1 => Q.ofFrac 5 10000 (by omega)
  | .t2 => Q.ofFrac 5 10000000 (by omega)
  | .t3 => Q.ofFrac 5 100000000000 (by omega)

/-- Fixed step schedule in `fast_math_steps_for` (`steps = tier + 1` -> `2, 3, 4`). -/
def stepsForTier : Tier → Nat
  | .t1 => 2
  | .t2 => 3
  | .t3 => 4

/-- Pre-Audit #21 F-06 buggy step schedule (`steps = tier` -> `1, 2, 3`). -/
def buggyStepsForTier : Tier → Nat
  | .t1 => 1
  | .t2 => 2
  | .t3 => 3

/-- Tier bounds are strictly ordered: `T3 < T2 < T1`. -/
theorem tierBound_strict_order :
    tierBound .t3 <q tierBound .t2 ∧ tierBound .t2 <q tierBound .t1 := by
  constructor <;> (unfold tierBound Q.Lt Q.ofFrac; dsimp; omega)

/-! ============================================================================
    Part 3: Newton-Raphson Reciprocal (`rcp`)
    ============================================================================ -/

/-- One exact rational Newton-Raphson reciprocal step: `x_{k+1} = x_k * (2 - a * x_k)`. -/
def rcpStep (a x : Q) : Q :=
  x *q (Q.two -q (a *q x))

/-- `k` exact rational Newton-Raphson reciprocal iterations starting from `x0`. -/
def rcpIter (a x0 : Q) : Nat → Q
  | 0 => x0
  | k + 1 => rcpStep a (rcpIter a x0 k)

/-- Exact signed relative error `e(a, x) = 1 - a * x` for reciprocal approximation `x ≈ 1/a`. -/
def rcpErr (a x : Q) : Q :=
  Q.one -q (a *q x)

/-- Whenever `a * r ≈ 1` (exact reciprocal `r = 1/a`), `rcpErr a x` equals `(r - x) / r`. -/
theorem rcpErr_eq_relErr {a r x : Q} (hr : r.num ≠ 0) (hinv : a *q r ≈ Q.one) :
    rcpErr a x ≈ (r -q x).div r hr := by
  unfold Q.div Q.inv
  split <;> (unfold rcpErr Q.Eq Q.one Q.ofInt Q.sub Q.mul at *; dsimp at *; grind)

/-- **Exact Algebraic Error Recurrence for `rcp`**:
    `e_{k+1} = 1 - a * (x_k * (2 - a * x_k)) = (1 - a * x_k)^2 = e_k^2`. -/
theorem rcpStep_err_exact (a x : Q) :
    rcpErr a (rcpStep a x) ≈ (rcpErr a x) *q (rcpErr a x) := by
  unfold rcpErr rcpStep Q.Eq Q.one Q.two Q.ofInt Q.sub Q.mul; dsimp; grind

/-- **Closed-Form Quadratic Convergence for `rcp`**:
    After `k` NR iterations, `e_k = e_0^(2^k)`. -/
theorem rcpIter_err_closed_form (a x0 : Q) :
    ∀ k : Nat, rcpErr a (rcpIter a x0 k) ≈ (rcpErr a x0).pow (2 ^ k)
  | 0 => Q.eq_symm (Q.mul_one_right (rcpErr a x0))
  | k + 1 => by
    have ih := rcpIter_err_closed_form a x0 k
    have hstep := rcpStep_err_exact a (rcpIter a x0 k)
    have hmul : (rcpErr a (rcpIter a x0 k)) *q (rcpErr a (rcpIter a x0 k)) ≈
        (rcpErr a x0).pow (2 ^ k) *q (rcpErr a x0).pow (2 ^ k) :=
      Q.mul_congr ih ih
    have hpow : (rcpErr a x0).pow (2 ^ (k + 1)) ≈
        (rcpErr a x0).pow (2 ^ k) *q (rcpErr a x0).pow (2 ^ k) := by
      have hexp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
      rw [hexp]
      exact Q.pow_add (rcpErr a x0) (2 ^ k) (2 ^ k)
    exact Q.eq_trans (Q.eq_trans hstep hmul) (Q.eq_symm hpow)

/-- For every `k >= 1`, `rcp` relative error is non-negative (`e_k = e_{k-1}^2 >= 0`). -/
theorem rcpIter_err_nonneg (a x0 : Q) (k : Nat) :
    Q.zero ≤q rcpErr a (rcpIter a x0 (k + 1)) := by
  have hstep := rcpStep_err_exact a (rcpIter a x0 k)
  exact Q.le_of_eq_right (Q.nonneg_of_sq _) (Q.eq_symm hstep)

/-- Error envelope propagation: if `|e_0| <= B`, then `|e_1| = e_0^2 <= B^2`. -/
theorem rcpStep_err_bound {a x B : Q} (h : (rcpErr a x).abs ≤q B) :
    Q.zero ≤q rcpErr a (rcpStep a x) ∧ rcpErr a (rcpStep a x) ≤q (B *q B) := by
  have hstep := rcpStep_err_exact a x
  refine ⟨Q.le_of_eq_right (Q.nonneg_of_sq _) (Q.eq_symm hstep), ?_⟩
  exact Q.le_of_eq_left hstep (Q.sq_le_sq_of_abs_le h)

/-- Exact power-of-2 range-reduction invariance (`x = m * p`, `inv_x = inv_m / p`):
    scaling `m` by any nonzero `p` and dividing the reciprocal by `p` preserves relative error. -/
theorem rcp_scale_preserves_relErr (m inv_m p : Q) (hp : p.num ≠ 0) :
    rcpErr (m *q p) (inv_m.div p hp) ≈ rcpErr m inv_m := by
  unfold rcpErr
  exact Q.sub_congr (Q.eq_refl Q.one) (Q.eq_mul_inv_cancel hp)

/-- Exact minimax linear seed used by `fast_rcp_nr` on `m in [1/2, 1)`:
    `y0(m) = 48/17 - 32/17 * m` (`2.823529411764706 - 1.8823529411764706 * m`). -/
def rcpSeed (m : Q) : Q :=
  Q.ofFrac 48 17 (by omega) -q (Q.ofFrac 32 17 (by omega) *q m)

/-- Completing-the-square identity for the minimax linear seed error:
    `1 - m * (48/17 - 32/17 * m) = (32 * (m - 3/4)^2 - 1) / 17`. -/
theorem rcpSeed_err_identity (m : Q) :
    rcpErr m (rcpSeed m) ≈
      (Q.ofInt 32 *q ((m -q Q.ofFrac 3 4 (by omega)) *q (m -q Q.ofFrac 3 4 (by omega))) -q Q.one) *q
        Q.ofFrac 1 17 (by omega) := by
  unfold rcpErr rcpSeed Q.Eq Q.one Q.ofInt Q.ofFrac Q.sub Q.mul; dsimp; grind

/-- **Exact Minimax Seed Bound**: for ALL rational `m in [1/2, 1]`,
    `|rcpErr m (rcpSeed m)| <= 1/17`. -/
theorem rcpSeed_abs_err_le_one_seventeenth (m : Q)
    (hlo : Q.ofFrac 1 2 (by omega) ≤q m) (hhi : m ≤q Q.one) :
    (rcpErr m (rcpSeed m)).abs ≤q Q.ofFrac 1 17 (by omega) := by
  have hlo' : m.den ≤ 2 * m.num := by
    unfold Q.Le Q.ofFrac at hlo; dsimp at hlo; omega
  have hhi' : m.num ≤ m.den := by
    unfold Q.Le Q.one Q.ofInt at hhi; dsimp at hhi; omega
  have hden2 : 0 < 17 * m.den * m.den := by
    have hd := m.den_pos
    have hd2 := Int.mul_pos hd hd
    have : 17 * m.den * m.den = 17 * (m.den * m.den) := by grind
    omega
  have hEq : rcpErr m (rcpSeed m) ≈
      Q.ofFrac (17 * m.den * m.den - 48 * m.num * m.den + 32 * m.num * m.num)
        (17 * m.den * m.den) hden2 := by
    unfold rcpErr rcpSeed Q.Eq Q.one Q.ofInt Q.ofFrac Q.sub Q.mul; dsimp; grind
  have hlow_sq : 0 ≤ (4 * m.num - 3 * m.den) * (4 * m.num - 3 * m.den) := by
    cases Int.le_total 0 (4 * m.num - 3 * m.den) with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have : (-(4 * m.num - 3 * m.den)) * (-(4 * m.num - 3 * m.den)) =
          (4 * m.num - 3 * m.den) * (4 * m.num - 3 * m.den) := by grind
      rw [← this]; exact Int.mul_nonneg (by omega) (by omega)
  have hup_prod : 0 ≤ (2 * m.num - m.den) * (m.den - m.num) :=
    Int.mul_nonneg (by omega) (by omega)
  rw [Q.abs_le_iff]
  constructor
  · apply Q.le_of_eq_right _ (Q.eq_symm hEq)
    unfold Q.Le Q.neg Q.ofFrac; dsimp
    have hid : (17 * m.den * m.den - 48 * m.num * m.den + 32 * m.num * m.num) * 17 -
        (-1) * (17 * m.den * m.den) =
        34 * ((4 * m.num - 3 * m.den) * (4 * m.num - 3 * m.den)) := by grind
    omega
  · apply Q.le_of_eq_left hEq
    unfold Q.Le Q.ofFrac; dsimp
    have hid : 1 * (17 * m.den * m.den) -
        (17 * m.den * m.den - 48 * m.num * m.den + 32 * m.num * m.num) * 17 =
        272 * ((2 * m.num - m.den) * (m.den - m.num)) := by grind
    omega

/-- **Certified Tier 1 Bound for `rcp`** (`steps = 2`):
    any seed with `|e_0| <= 1/17` achieves `0 <= e_2 <= 5e-4`. -/
theorem rcp_tier1_bound_from_seed {a x0 : Q}
    (h0 : (rcpErr a x0).abs ≤q Q.ofFrac 1 17 (by omega)) :
    (rcpErr a (rcpIter a x0 (stepsForTier .t1))).abs ≤q tierBound .t1 := by
  have ⟨h1_0, h1_le⟩ := rcpStep_err_bound h0
  have h1_abs : (rcpErr a (rcpStep a x0)).abs ≤q Q.ofFrac 1 289 (by omega) :=
    Q.abs_le_of_nonneg_le h1_0 (Q.le_trans h1_le (by unfold Q.Le Q.mul Q.ofFrac; dsimp; omega))
  have ⟨h2_0, h2_le⟩ := rcpStep_err_bound h1_abs
  have h2_tier : (Q.ofFrac 1 289 (by omega) *q Q.ofFrac 1 289 (by omega)) ≤q tierBound .t1 := by
    unfold tierBound Q.Le Q.mul Q.ofFrac; dsimp; omega
  exact Q.abs_le_of_nonneg_le h2_0 (Q.le_trans h2_le h2_tier)

/-- **Certified Tier 2 Bound for `rcp`** (`steps = 3`):
    any seed with `|e_0| <= 1/17` achieves `0 <= e_3 <= 5e-7`. -/
theorem rcp_tier2_bound_from_seed {a x0 : Q}
    (h0 : (rcpErr a x0).abs ≤q Q.ofFrac 1 17 (by omega)) :
    (rcpErr a (rcpIter a x0 (stepsForTier .t2))).abs ≤q tierBound .t2 := by
  have ⟨h1_0, h1_le⟩ := rcpStep_err_bound h0
  have h1_abs : (rcpErr a (rcpStep a x0)).abs ≤q Q.ofFrac 1 289 (by omega) :=
    Q.abs_le_of_nonneg_le h1_0 (Q.le_trans h1_le (by unfold Q.Le Q.mul Q.ofFrac; dsimp; omega))
  have ⟨h2_0, h2_le⟩ := rcpStep_err_bound h1_abs
  have h2_abs : (rcpErr a (rcpIter a x0 2)).abs ≤q Q.ofFrac 1 83521 (by omega) :=
    Q.abs_le_of_nonneg_le h2_0 (Q.le_trans h2_le (by unfold Q.Le Q.mul Q.ofFrac; dsimp; omega))
  have ⟨h3_0, h3_le⟩ := rcpStep_err_bound h2_abs
  have h3_tier : (Q.ofFrac 1 83521 (by omega) *q Q.ofFrac 1 83521 (by omega)) ≤q tierBound .t2 := by
    unfold tierBound Q.Le Q.mul Q.ofFrac; dsimp; omega
  exact Q.abs_le_of_nonneg_le h3_0 (Q.le_trans h3_le h3_tier)

/-- **Certified Tier 3 Bound for `rcp`** (`steps = 4`):
    any seed with `|e_0| <= 1/17` achieves `0 <= e_4 <= 5e-11`. -/
theorem rcp_tier3_bound_from_seed {a x0 : Q}
    (h0 : (rcpErr a x0).abs ≤q Q.ofFrac 1 17 (by omega)) :
    (rcpErr a (rcpIter a x0 (stepsForTier .t3))).abs ≤q tierBound .t3 := by
  have ⟨h1_0, h1_le⟩ := rcpStep_err_bound h0
  have h1_abs : (rcpErr a (rcpStep a x0)).abs ≤q Q.ofFrac 1 289 (by omega) :=
    Q.abs_le_of_nonneg_le h1_0 (Q.le_trans h1_le (by unfold Q.Le Q.mul Q.ofFrac; dsimp; omega))
  have ⟨h2_0, h2_le⟩ := rcpStep_err_bound h1_abs
  have h2_abs : (rcpErr a (rcpIter a x0 2)).abs ≤q Q.ofFrac 1 83521 (by omega) :=
    Q.abs_le_of_nonneg_le h2_0 (Q.le_trans h2_le (by unfold Q.Le Q.mul Q.ofFrac; dsimp; omega))
  have ⟨h3_0, h3_le⟩ := rcpStep_err_bound h2_abs
  have h3_abs : (rcpErr a (rcpIter a x0 3)).abs ≤q Q.ofFrac 1 6975757441 (by omega) :=
    Q.abs_le_of_nonneg_le h3_0 (Q.le_trans h3_le (by unfold Q.Le Q.mul Q.ofFrac; dsimp; omega))
  have ⟨h4_0, h4_le⟩ := rcpStep_err_bound h3_abs
  have h4_tier :
      (Q.ofFrac 1 6975757441 (by omega) *q Q.ofFrac 1 6975757441 (by omega)) ≤q tierBound .t3 := by
    unfold tierBound Q.Le Q.mul Q.ofFrac; dsimp; omega
  exact Q.abs_le_of_nonneg_le h4_0 (Q.le_trans h4_le h4_tier)

/-- **End-to-End `fast_rcp_nr` Certification**:
    For ALL `m in [1/2, 1]` and every tier `t in {T1, T2, T3}`, `stepsForTier t` NR steps
    from `rcpSeed m` strictly meet `tierBound t`. -/
theorem rcp_all_tiers_certified (t : Tier) (m : Q)
    (hlo : Q.ofFrac 1 2 (by omega) ≤q m) (hhi : m ≤q Q.one) :
    (rcpErr m (rcpIter m (rcpSeed m) (stepsForTier t))).abs ≤q tierBound t := by
  have hseed := rcpSeed_abs_err_le_one_seventeenth m hlo hhi
  cases t with
  | t1 => exact rcp_tier1_bound_from_seed hseed
  | t2 => exact rcp_tier2_bound_from_seed hseed
  | t3 => exact rcp_tier3_bound_from_seed hseed

/-- **Audit #21 F-06 Counterexample (`rcp`, pre-fix `steps = tier`)**:
    At `m = 1/2`, `rcpSeed (1/2)` has exact error `e_0 = 1/17`, so `steps = 1, 2, 3`
    violate `T1 (5e-4)`, `T2 (5e-7)`, and `T3 (5e-11)` respectively (`1/289`, `1/83521`,
    `1/6975757441`). -/
theorem rcp_seed_err_at_half :
    rcpErr (Q.ofFrac 1 2 (by omega)) (rcpSeed (Q.ofFrac 1 2 (by omega))) ≈
      Q.ofFrac 1 17 (by omega) := rfl

theorem rcp_buggy_all_tiers_violated (t : Tier) :
    tierBound t <q
      rcpErr (Q.ofFrac 1 2 (by omega))
        (rcpIter (Q.ofFrac 1 2 (by omega)) (rcpSeed (Q.ofFrac 1 2 (by omega)))
          (buggyStepsForTier t)) := by
  have he0 := rcp_seed_err_at_half
  cases t with
  | t1 =>
    have h1 := Q.eq_trans (rcpIter_err_closed_form _ _ 1) (Q.pow_congr he0 2)
    have hlt : tierBound .t1 <q (Q.ofFrac 1 17 (by omega)).pow 2 := by
      dsimp [tierBound, Q.Lt, Q.pow, Q.one, Q.ofInt, Q.ofFrac, Q.mul]; omega
    exact Q.lt_of_eq_right hlt (Q.eq_symm h1)
  | t2 =>
    have h2 := Q.eq_trans (rcpIter_err_closed_form _ _ 2) (Q.pow_congr he0 4)
    have hlt : tierBound .t2 <q (Q.ofFrac 1 17 (by omega)).pow 4 := by
      dsimp [tierBound, Q.Lt, Q.pow, Q.one, Q.ofInt, Q.ofFrac, Q.mul]; omega
    exact Q.lt_of_eq_right hlt (Q.eq_symm h2)
  | t3 =>
    have h3 := Q.eq_trans (rcpIter_err_closed_form _ _ 3) (Q.pow_congr he0 8)
    have hlt : tierBound .t3 <q (Q.ofFrac 1 17 (by omega)).pow 8 := by
      dsimp [tierBound, Q.Lt, Q.pow, Q.one, Q.ofInt, Q.ofFrac, Q.mul]; omega
    exact Q.lt_of_eq_right hlt (Q.eq_symm h3)

/-! ============================================================================
    Part 4: Newton-Raphson Inverse Square Root (`rsqrt`)
    ============================================================================ -/

/-- One exact rational Newton-Raphson inverse square root step:
    `y_{k+1} = y_k * (3 - a * y_k^2) / 2`. -/
def rsqrtStep (a y : Q) : Q :=
  (y *q (Q.three -q (a *q (y *q y)))).div2

/-- `k` exact rational Newton-Raphson inverse square root iterations starting from `y0`. -/
def rsqrtIter (a y0 : Q) : Nat → Q
  | 0 => y0
  | k + 1 => rsqrtStep a (rsqrtIter a y0 k)

/-- Exact signed relative error `e(s, y) = 1 - s * y` for `y ≈ 1/s = 1/sqrt(a)` where `a = s^2`. -/
def rsqrtErr (s y : Q) : Q :=
  Q.one -q (s *q y)

/-- Exact algebraic error map for one `rsqrt` NR step: `f(e) = e^2 * (3 - e) / 2`. -/
def rsqrtErrStep (e : Q) : Q :=
  ((e *q e) *q (Q.three -q e)).div2

/-- Whenever `s * r ≈ 1` (exact inverse square root `r = 1/s`), `rsqrtErr s y = (r - y) / r`. -/
theorem rsqrtErr_eq_relErr {s r y : Q} (hr : r.num ≠ 0) (hinv : s *q r ≈ Q.one) :
    rsqrtErr s y ≈ (r -q y).div r hr := by
  unfold Q.div Q.inv
  split <;> (unfold rsqrtErr Q.Eq Q.one Q.ofInt Q.sub Q.mul at *; dsimp at *; grind)

/-- **Exact Algebraic Error Recurrence for `rsqrt`**:
    Whenever `a ≈ s * s`, one step `y_{k+1} = y_k * (3 - a * y_k^2) / 2` satisfies
    `e_{k+1} = e_k^2 * (3 - e_k) / 2`. -/
theorem rsqrtStep_err_exact {a s : Q} (ha : a ≈ s *q s) (y : Q) :
    rsqrtErr s (rsqrtStep a y) ≈ rsqrtErrStep (rsqrtErr s y) := by
  unfold rsqrtErr rsqrtStep rsqrtErrStep Q.Eq Q.one Q.three Q.ofInt Q.sub Q.mul Q.div2 at *
  dsimp at *
  grind

/-- Non-negativity: for any `e <= 3`, `0 <= e^2 * (3 - e) / 2`. -/
theorem rsqrtErrStep_nonneg {e : Q} (hle3 : e ≤q Q.three) :
    Q.zero ≤q rsqrtErrStep e := by
  unfold rsqrtErrStep
  apply Q.div2_nonneg
  exact Q.mul_nonneg (Q.nonneg_of_sq e) (Q.sub_nonneg_iff.mpr hle3)

/-- General step bound from `|e| <= B` (with `0 <= B <= 3`):
    `0 <= e_{k+1} <= B^2 * (3 + B) / 2`. -/
theorem rsqrtErrStep_le_of_abs_le {e B : Q}
    (habs : e.abs ≤q B) (hB3 : B ≤q Q.three) :
    Q.zero ≤q rsqrtErrStep e ∧
      rsqrtErrStep e ≤q ((B *q B) *q (Q.three +q B)).div2 := by
  have ⟨hnegB, hleB⟩ := Q.abs_le_iff.mp habs
  have hle3 : e ≤q Q.three := Q.le_trans hleB hB3
  refine ⟨rsqrtErrStep_nonneg hle3, ?_⟩
  unfold rsqrtErrStep
  apply Q.div2_le_div2
  have hsq_le : (e *q e) ≤q (B *q B) := Q.sq_le_sq_of_abs_le habs
  have h3e_le : (Q.three -q e) ≤q (Q.three +q B) := by
    unfold Q.Le Q.neg Q.three Q.ofInt Q.sub Q.add at *
    dsimp at *
    grind
  exact Q.mul_le_mul_of_nonneg (Q.nonneg_of_sq e) (Q.sub_nonneg_iff.mpr hle3) hsq_le h3e_le

/-- Tight quadratic envelope for non-negative errors `0 <= e <= B` (holds for all `k >= 1`):
    `0 <= e_{k+1} <= (3 * B^2) / 2`. -/
theorem rsqrtErrStep_le_three_halves_sq {e B : Q}
    (h0 : Q.zero ≤q e) (hB : e ≤q B) (hB3 : B ≤q Q.three) :
    Q.zero ≤q rsqrtErrStep e ∧
      rsqrtErrStep e ≤q ((B *q B) *q Q.three).div2 := by
  have hle3 : e ≤q Q.three := Q.le_trans hB hB3
  refine ⟨rsqrtErrStep_nonneg hle3, ?_⟩
  unfold rsqrtErrStep
  apply Q.div2_le_div2
  have hsq_le : (e *q e) ≤q (B *q B) := Q.mul_le_mul_of_nonneg h0 h0 hB hB
  have h3e_le : (Q.three -q e) ≤q Q.three := by
    rw [Q.zero_le_iff] at h0
    unfold Q.Le Q.three Q.ofInt Q.sub; dsimp
    have : 0 ≤ e.num := h0
    have : 0 < e.den := e.den_pos
    omega
  exact Q.mul_le_mul_of_nonneg (Q.nonneg_of_sq e) (Q.sub_nonneg_iff.mpr hle3) hsq_le h3e_le

/-- Monotonicity of `rsqrtErrStep` on `[0, 1]`:
    `0 <= a <= b <= 1 -> rsqrtErrStep a <= rsqrtErrStep b`. -/
theorem rsqrtErrStep_mono_unit {a b : Q}
    (ha0 : Q.zero ≤q a) (hab : a ≤q b) (hb1 : b ≤q Q.one) :
    rsqrtErrStep a ≤q rsqrtErrStep b := by
  unfold rsqrtErrStep
  apply Q.div2_le_div2
  rw [Q.zero_le_iff] at ha0
  unfold Q.Le Q.three Q.one Q.ofInt Q.sub Q.mul at *
  dsimp at *
  have hb1' : b.num ≤ b.den := by omega
  have hA0 : 0 ≤ a.num * b.den := Int.mul_nonneg ha0 (by have := b.den_pos; omega)
  have hAB : a.num * b.den ≤ b.num * a.den := hab
  have hBD : b.num * a.den ≤ a.den * b.den := by
    have : b.num * a.den ≤ b.den * a.den :=
      Int.mul_le_mul_of_nonneg_right hb1' (by have := a.den_pos; omega)
    grind
  have hD0 : 0 ≤ a.den * b.den :=
    Int.mul_nonneg (by have := a.den_pos; omega) (by have := b.den_pos; omega)
  have hBA : 0 ≤ b.num * a.den - a.num * b.den := by omega
  have hAA : (a.num * b.den) * (a.num * b.den) ≤ (a.den * b.den) * (a.num * b.den) :=
    Int.mul_le_mul_of_nonneg_right (by omega) hA0
  have hABm : (a.num * b.den) * (b.num * a.den) ≤ (a.den * b.den) * (b.num * a.den) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hBB : (b.num * a.den) * (b.num * a.den) ≤ (a.den * b.den) * (b.num * a.den) :=
    Int.mul_le_mul_of_nonneg_right hBD (by omega)
  have hDA : 0 ≤ (a.den * b.den) * (a.num * b.den) := Int.mul_nonneg hD0 hA0
  have hDB : 0 ≤ (a.den * b.den) * (b.num * a.den) := Int.mul_nonneg hD0 (by omega)
  have hdist : 3 * (a.den * b.den) * (a.num * b.den + b.num * a.den) =
      3 * ((a.den * b.den) * (a.num * b.den)) + 3 * ((a.den * b.den) * (b.num * a.den)) := by grind
  have hquad : 0 ≤ 3 * (a.den * b.den) * (a.num * b.den + b.num * a.den) -
      ((a.num * b.den) * (a.num * b.den) + (a.num * b.den) * (b.num * a.den) +
       (b.num * a.den) * (b.num * a.den)) := by omega
  have hprod : 0 ≤ (b.num * a.den - a.num * b.den) *
      (3 * (a.den * b.den) * (a.num * b.den + b.num * a.den) -
        ((a.num * b.den) * (a.num * b.den) + (a.num * b.den) * (b.num * a.den) +
         (b.num * a.den) * (b.num * a.den))) :=
    Int.mul_nonneg hBA hquad
  have hident :
      b.num * b.num * (3 * b.den - b.num * 1) * (a.den * a.den * (1 * a.den)) -
      a.num * a.num * (3 * a.den - a.num * 1) * (b.den * b.den * (1 * b.den)) =
      (b.num * a.den - a.num * b.den) *
        (3 * (a.den * b.den) * (a.num * b.den + b.num * a.den) -
          ((a.num * b.den) * (a.num * b.den) + (a.num * b.den) * (b.num * a.den) +
           (b.num * a.den) * (b.num * a.den))) := by grind
  omega

/-- Exact even-power range-reduction invariance (`x = m * p^2`, `sqrt(x) = s * p`,
    `inv_sq = inv_m / p`): scaling preserves relative error identically. -/
theorem rsqrt_scale_preserves_relErr (s inv_m p : Q) (hp : p.num ≠ 0) :
    rsqrtErr (s *q p) (inv_m.div p hp) ≈ rsqrtErr s inv_m := by
  unfold rsqrtErr
  exact Q.sub_congr (Q.eq_refl Q.one) (Q.eq_mul_inv_cancel hp)

/-- Exact quadratic seed used by `fast_rsqrt_nr` on `m in [1/4, 1)`:
    `y0(m) = 2.59 - 2.66 * m + 1.06 * m^2`. -/
def rsqrtSeed (m : Q) : Q :=
  (Q.ofFrac 259 100 (by omega) -q (Q.ofFrac 266 100 (by omega) *q m)) +q
    (Q.ofFrac 106 100 (by omega) *q (m *q m))

private theorem bernstein5_nonneg {c0 c1 c2 c3 c4 c5 u v : Int}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4) (hc5 : 0 ≤ c5)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ c0 * v * v * v * v * v
      + c1 * u * v * v * v * v
      + c2 * u * u * v * v * v
      + c3 * u * u * u * v * v
      + c4 * u * u * u * u * v
      + c5 * u * u * u * u * u := by
  have hu2 : 0 ≤ u * u := Int.mul_nonneg hu hu
  have hu3 : 0 ≤ u * u * u := Int.mul_nonneg hu2 hu
  have hu4 : 0 ≤ u * u * u * u := Int.mul_nonneg hu3 hu
  have hu5 : 0 ≤ u * u * u * u * u := Int.mul_nonneg hu4 hu
  have hv2 : 0 ≤ v * v := Int.mul_nonneg hv hv
  have hv3 : 0 ≤ v * v * v := Int.mul_nonneg hv2 hv
  have hv4 : 0 ≤ v * v * v * v := Int.mul_nonneg hv3 hv
  have hv5 : 0 ≤ v * v * v * v * v := Int.mul_nonneg hv4 hv
  have t0 : 0 ≤ c0 * v * v * v * v * v := by
    have : c0 * v * v * v * v * v = c0 * (v * v * v * v * v) := by grind
    rw [this]; exact Int.mul_nonneg hc0 hv5
  have t1 : 0 ≤ c1 * u * v * v * v * v := by
    have : c1 * u * v * v * v * v = c1 * u * (v * v * v * v) := by grind
    rw [this]; exact Int.mul_nonneg (Int.mul_nonneg hc1 hu) hv4
  have t2 : 0 ≤ c2 * u * u * v * v * v := by
    have : c2 * u * u * v * v * v = c2 * (u * u) * (v * v * v) := by grind
    rw [this]; exact Int.mul_nonneg (Int.mul_nonneg hc2 hu2) hv3
  have t3 : 0 ≤ c3 * u * u * u * v * v := by
    have : c3 * u * u * u * v * v = c3 * (u * u * u) * (v * v) := by grind
    rw [this]; exact Int.mul_nonneg (Int.mul_nonneg hc3 hu3) hv2
  have t4 : 0 ≤ c4 * u * u * u * u * v := by
    have : c4 * u * u * u * u * v = c4 * (u * u * u * u) * v := by grind
    rw [this]; exact Int.mul_nonneg (Int.mul_nonneg hc4 hu4) hv
  have t5 : 0 ≤ c5 * u * u * u * u * u := by
    have : c5 * u * u * u * u * u = c5 * (u * u * u * u * u) := by grind
    rw [this]; exact Int.mul_nonneg hc5 hu5
  omega

/-- Integer degree-5 polynomial `P_int(n, d) = 100*d^5 - 259*n*d^4 + 266*n^3*d^2 - 106*n^5`
    representing `100 * d^5 * rsqrtErr (n/d) (rsqrtSeed (n^2/d^2))`. -/
private def rsqrtSeedErrPoly (n d : Int) : Int :=
  100 * d * d * d * d * d
    - 259 * n * d * d * d * d
    + 266 * n * n * n * d * d
    - 106 * n * n * n * n * n

private theorem rsqrtSeedErrPoly_upper (n d : Int) (hlo : d ≤ 2 * n) (hhi : n ≤ d) :
    rsqrtSeedErrPoly n d ≤ 10 * d * d * d * d * d := by
  have hu : 0 ≤ 2 * n - d := by omega
  have hv : 0 ≤ 2 * d - 2 * n := by omega
  have hpos := bernstein5_nonneg (c0 := 153) (c1 := 1506) (c2 := 3428)
    (c3 := 2776) (c4 := 792) (c5 := 144)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hu hv
  have hid : 16 * (10 * d * d * d * d * d - rsqrtSeedErrPoly n d) =
      153 * (2 * d - 2 * n) * (2 * d - 2 * n) * (2 * d - 2 * n) * (2 * d - 2 * n) * (2 * d - 2 * n)
      + 1506 * (2 * n - d) * (2 * d - 2 * n) * (2 * d - 2 * n) * (2 * d - 2 * n) * (2 * d - 2 * n)
      + 3428 * (2 * n - d) * (2 * n - d) * (2 * d - 2 * n) * (2 * d - 2 * n) * (2 * d - 2 * n)
      + 2776 * (2 * n - d) * (2 * n - d) * (2 * n - d) * (2 * d - 2 * n) * (2 * d - 2 * n)
      + 792 * (2 * n - d) * (2 * n - d) * (2 * n - d) * (2 * n - d) * (2 * d - 2 * n)
      + 144 * (2 * n - d) * (2 * n - d) * (2 * n - d) * (2 * n - d) * (2 * n - d) := by
    unfold rsqrtSeedErrPoly; grind
  omega

private theorem rsqrtSeedErrPoly_lower (n d : Int) (hlo : d ≤ 2 * n) (hhi : n ≤ d) :
    -(10 * d * d * d * d * d) ≤ rsqrtSeedErrPoly n d := by
  by_cases hmid : 4 * n ≤ 3 * d
  · have hu : 0 ≤ 4 * n - 2 * d := by omega
    have hv : 0 ≤ 3 * d - 4 * n := by omega
    have hpos := bernstein5_nonneg (c0 := 5344) (c1 := 14864) (c2 := 14544)
      (c3 := 7896) (c4 := 4366) (c5 := 1441)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hu hv
    have hid : 512 * (rsqrtSeedErrPoly n d + 10 * d * d * d * d * d) =
        5344 * (3 * d - 4 * n) * (3 * d - 4 * n) * (3 * d - 4 * n) * (3 * d - 4 * n) * (3 * d - 4 * n)
        + 14864 * (4 * n - 2 * d) * (3 * d - 4 * n) * (3 * d - 4 * n) * (3 * d - 4 * n) * (3 * d - 4 * n)
        + 14544 * (4 * n - 2 * d) * (4 * n - 2 * d) * (3 * d - 4 * n) * (3 * d - 4 * n) * (3 * d - 4 * n)
        + 7896 * (4 * n - 2 * d) * (4 * n - 2 * d) * (4 * n - 2 * d) * (3 * d - 4 * n) * (3 * d - 4 * n)
        + 4366 * (4 * n - 2 * d) * (4 * n - 2 * d) * (4 * n - 2 * d) * (4 * n - 2 * d) * (3 * d - 4 * n)
        + 1441 * (4 * n - 2 * d) * (4 * n - 2 * d) * (4 * n - 2 * d) * (4 * n - 2 * d) * (4 * n - 2 * d) := by
      unfold rsqrtSeedErrPoly; grind
    omega
  · have hu : 0 ≤ 4 * n - 3 * d := by omega
    have hv : 0 ≤ 4 * d - 4 * n := by omega
    have hpos := bernstein5_nonneg (c0 := 1441) (c1 := 10044) (c2 := 30608)
      (c3 := 43328) (c4 := 27008) (c5 := 5632)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hu hv
    have hid : 512 * (rsqrtSeedErrPoly n d + 10 * d * d * d * d * d) =
        1441 * (4 * d - 4 * n) * (4 * d - 4 * n) * (4 * d - 4 * n) * (4 * d - 4 * n) * (4 * d - 4 * n)
        + 10044 * (4 * n - 3 * d) * (4 * d - 4 * n) * (4 * d - 4 * n) * (4 * d - 4 * n) * (4 * d - 4 * n)
        + 30608 * (4 * n - 3 * d) * (4 * n - 3 * d) * (4 * d - 4 * n) * (4 * d - 4 * n) * (4 * d - 4 * n)
        + 43328 * (4 * n - 3 * d) * (4 * n - 3 * d) * (4 * n - 3 * d) * (4 * d - 4 * n) * (4 * d - 4 * n)
        + 27008 * (4 * n - 3 * d) * (4 * n - 3 * d) * (4 * n - 3 * d) * (4 * n - 3 * d) * (4 * d - 4 * n)
        + 5632 * (4 * n - 3 * d) * (4 * n - 3 * d) * (4 * n - 3 * d) * (4 * n - 3 * d) * (4 * n - 3 * d) := by
      unfold rsqrtSeedErrPoly; grind
    omega

/-- **Exact Bernstein-Certified Quadratic Seed Bound**:
    For ALL rational `s in [1/2, 1]` (i.e., `m = s^2 in [1/4, 1]`),
    `|rsqrtErr s (rsqrtSeed (s * s))| <= 1/10`. -/
theorem rsqrtSeed_abs_err_le_one_tenth (s : Q)
    (hlo : Q.ofFrac 1 2 (by omega) ≤q s) (hhi : s ≤q Q.one) :
    (rsqrtErr s (rsqrtSeed (s *q s))).abs ≤q Q.ofFrac 1 10 (by omega) := by
  have hlo' : s.den ≤ 2 * s.num := by
    unfold Q.Le Q.ofFrac at hlo; dsimp at hlo; omega
  have hhi' : s.num ≤ s.den := by
    unfold Q.Le Q.one Q.ofInt at hhi; dsimp at hhi; omega
  have hPolyHi := rsqrtSeedErrPoly_upper s.num s.den hlo' hhi'
  have hPolyLo := rsqrtSeedErrPoly_lower s.num s.den hlo' hhi'
  have hscale : 100 * s.den * s.den * s.den * s.den * s.den =
      10 * (10 * s.den * s.den * s.den * s.den * s.den) := by grind
  have hEqPoly : rsqrtErr s (rsqrtSeed (s *q s)) ≈
      Q.ofFrac (rsqrtSeedErrPoly s.num s.den)
        (100 * s.den * s.den * s.den * s.den * s.den)
        (by
          have hd := s.den_pos
          have hd2 := Int.mul_pos hd hd
          have hd3 := Int.mul_pos hd2 hd
          have hd4 := Int.mul_pos hd3 hd
          have hd5 := Int.mul_pos hd4 hd
          have : 100 * s.den * s.den * s.den * s.den * s.den =
              100 * (s.den * s.den * s.den * s.den * s.den) := by grind
          omega) := by
    unfold rsqrtErr rsqrtSeed rsqrtSeedErrPoly Q.Eq Q.one Q.ofInt Q.ofFrac Q.add Q.sub Q.mul
    dsimp; grind
  rw [Q.abs_le_iff]
  constructor
  · apply Q.le_of_eq_right _ (Q.eq_symm hEqPoly)
    unfold Q.Le Q.neg Q.ofFrac; dsimp; omega
  · apply Q.le_of_eq_left hEqPoly
    unfold Q.Le Q.ofFrac; dsimp; omega

/-- Helper: one `rsqrtStep` bound when `|e| <= B <= 3`. -/
private theorem rsqrtStep_bound_abs {a s y B : Q}
    (ha : a ≈ s *q s) (habs : (rsqrtErr s y).abs ≤q B) (hB3 : B ≤q Q.three) :
    Q.zero ≤q rsqrtErr s (rsqrtStep a y) ∧
      rsqrtErr s (rsqrtStep a y) ≤q ((B *q B) *q (Q.three +q B)).div2 := by
  have heq := rsqrtStep_err_exact ha y
  have ⟨h0, hle⟩ := rsqrtErrStep_le_of_abs_le habs hB3
  exact ⟨Q.le_of_eq_right h0 (Q.eq_symm heq), Q.le_of_eq_left heq hle⟩

/-- Helper: one `rsqrtStep` bound when `0 <= e <= B <= 3`. -/
private theorem rsqrtStep_bound_nonneg {a s y B : Q}
    (ha : a ≈ s *q s) (h0 : Q.zero ≤q rsqrtErr s y) (hB : rsqrtErr s y ≤q B) (hB3 : B ≤q Q.three) :
    Q.zero ≤q rsqrtErr s (rsqrtStep a y) ∧
      rsqrtErr s (rsqrtStep a y) ≤q ((B *q B) *q Q.three).div2 := by
  have heq := rsqrtStep_err_exact ha y
  have ⟨h0', hle⟩ := rsqrtErrStep_le_three_halves_sq h0 hB hB3
  exact ⟨Q.le_of_eq_right h0' (Q.eq_symm heq), Q.le_of_eq_left heq hle⟩

/-- **Certified Tier 1 Bound for `rsqrt`** (`steps = 2`):
    any seed with `|e_0| <= 1/10` achieves `0 <= e_2 <= 5e-4`. -/
theorem rsqrt_tier1_bound_from_seed {a s y0 : Q}
    (ha : a ≈ s *q s) (h0 : (rsqrtErr s y0).abs ≤q Q.ofFrac 1 10 (by omega)) :
    (rsqrtErr s (rsqrtIter a y0 (stepsForTier .t1))).abs ≤q tierBound .t1 := by
  have ⟨h1_0, h1_le⟩ := rsqrtStep_bound_abs ha h0 (by unfold Q.Le Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have h1_c : rsqrtErr s (rsqrtIter a y0 1) ≤q Q.ofFrac 31 2000 (by omega) :=
    Q.le_trans h1_le (by unfold Q.Le Q.mul Q.add Q.div2 Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have ⟨h2_0, h2_le⟩ :=
    rsqrtStep_bound_nonneg ha h1_0 h1_c (by unfold Q.Le Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have h2_tier :
      ((Q.ofFrac 31 2000 (by omega) *q Q.ofFrac 31 2000 (by omega)) *q Q.three).div2 ≤q tierBound .t1 := by
    unfold tierBound Q.Le Q.mul Q.div2 Q.three Q.ofInt Q.ofFrac; dsimp; omega
  exact Q.abs_le_of_nonneg_le h2_0 (Q.le_trans h2_le h2_tier)

/-- **Certified Tier 2 Bound for `rsqrt`** (`steps = 3`):
    any seed with `|e_0| <= 1/10` achieves `0 <= e_3 <= 5e-7`. -/
theorem rsqrt_tier2_bound_from_seed {a s y0 : Q}
    (ha : a ≈ s *q s) (h0 : (rsqrtErr s y0).abs ≤q Q.ofFrac 1 10 (by omega)) :
    (rsqrtErr s (rsqrtIter a y0 (stepsForTier .t2))).abs ≤q tierBound .t2 := by
  have ⟨h1_0, h1_le⟩ := rsqrtStep_bound_abs ha h0 (by unfold Q.Le Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have h1_c : rsqrtErr s (rsqrtIter a y0 1) ≤q Q.ofFrac 31 2000 (by omega) :=
    Q.le_trans h1_le (by unfold Q.Le Q.mul Q.add Q.div2 Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have ⟨h2_0, h2_le⟩ :=
    rsqrtStep_bound_nonneg ha h1_0 h1_c (by unfold Q.Le Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have h2_c : rsqrtErr s (rsqrtIter a y0 2) ≤q Q.ofFrac 4 10000 (by omega) :=
    Q.le_trans h2_le (by unfold Q.Le Q.mul Q.div2 Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have ⟨h3_0, h3_le⟩ :=
    rsqrtStep_bound_nonneg ha h2_0 h2_c (by unfold Q.Le Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have h3_tier :
      ((Q.ofFrac 4 10000 (by omega) *q Q.ofFrac 4 10000 (by omega)) *q Q.three).div2 ≤q tierBound .t2 := by
    unfold tierBound Q.Le Q.mul Q.div2 Q.three Q.ofInt Q.ofFrac; dsimp; omega
  exact Q.abs_le_of_nonneg_le h3_0 (Q.le_trans h3_le h3_tier)

/-- **Certified Tier 3 Bound for `rsqrt`** (`steps = 4`):
    any seed with `|e_0| <= 1/10` achieves `0 <= e_4 <= 5e-11`. -/
theorem rsqrt_tier3_bound_from_seed {a s y0 : Q}
    (ha : a ≈ s *q s) (h0 : (rsqrtErr s y0).abs ≤q Q.ofFrac 1 10 (by omega)) :
    (rsqrtErr s (rsqrtIter a y0 (stepsForTier .t3))).abs ≤q tierBound .t3 := by
  have ⟨h1_0, h1_le⟩ := rsqrtStep_bound_abs ha h0 (by unfold Q.Le Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have h1_c : rsqrtErr s (rsqrtIter a y0 1) ≤q Q.ofFrac 31 2000 (by omega) :=
    Q.le_trans h1_le (by unfold Q.Le Q.mul Q.add Q.div2 Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have ⟨h2_0, h2_le⟩ :=
    rsqrtStep_bound_nonneg ha h1_0 h1_c (by unfold Q.Le Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have h2_c : rsqrtErr s (rsqrtIter a y0 2) ≤q Q.ofFrac 4 10000 (by omega) :=
    Q.le_trans h2_le (by unfold Q.Le Q.mul Q.div2 Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have ⟨h3_0, h3_le⟩ :=
    rsqrtStep_bound_nonneg ha h2_0 h2_c (by unfold Q.Le Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have h3_c : rsqrtErr s (rsqrtIter a y0 3) ≤q Q.ofFrac 5 10000000 (by omega) :=
    Q.le_trans h3_le (by unfold Q.Le Q.mul Q.div2 Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have ⟨h4_0, h4_le⟩ :=
    rsqrtStep_bound_nonneg ha h3_0 h3_c (by unfold Q.Le Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  have h4_tier :
      ((Q.ofFrac 5 10000000 (by omega) *q Q.ofFrac 5 10000000 (by omega)) *q Q.three).div2 ≤q
        tierBound .t3 := by
    unfold tierBound Q.Le Q.mul Q.div2 Q.three Q.ofInt Q.ofFrac; dsimp; omega
  exact Q.abs_le_of_nonneg_le h4_0 (Q.le_trans h4_le h4_tier)

/-- **End-to-End `fast_rsqrt_nr` Certification**:
    For ALL `s in [1/2, 1]` (i.e., `m = s^2 in [1/4, 1]`) and every tier `t in {T1, T2, T3}`,
    `stepsForTier t` NR steps from `rsqrtSeed (s * s)` strictly meet `tierBound t`. -/
theorem rsqrt_all_tiers_certified (t : Tier) (s : Q)
    (hlo : Q.ofFrac 1 2 (by omega) ≤q s) (hhi : s ≤q Q.one) :
    (rsqrtErr s (rsqrtIter (s *q s) (rsqrtSeed (s *q s)) (stepsForTier t))).abs ≤q tierBound t := by
  have hseed := rsqrtSeed_abs_err_le_one_tenth s hlo hhi
  have ha : s *q s ≈ s *q s := Q.eq_refl _
  cases t with
  | t1 => exact rsqrt_tier1_bound_from_seed ha hseed
  | t2 => exact rsqrt_tier2_bound_from_seed ha hseed
  | t3 => exact rsqrt_tier3_bound_from_seed ha hseed

/-- **Audit #21 F-06 Counterexample (`rsqrt`, pre-fix `steps = tier`)**:
    At `s = 7/10` (`m = 49/100`), `rsqrtSeed (49/100)` has `e_0 = -393871/5000000 ≈ -0.07877`,
    so `steps = 1, 2, 3` violate `T1 (5e-4)`, `T2 (5e-7)`, and `T3 (5e-11)` respectively
    (`e_1 > 9/1000`, `e_2 > 1/10000`, `e_3 > 1/10^8`). -/
theorem rsqrt_seed_err_at_seven_tenths :
    rsqrtErr (Q.ofFrac 7 10 (by omega))
      (rsqrtSeed (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))) ≈
      Q.ofFrac (-393871) 5000000 (by omega) := rfl

private theorem rsqrt_buggy_step1_lower :
    Q.ofFrac 9 1000 (by omega) ≤q
      rsqrtErr (Q.ofFrac 7 10 (by omega))
        (rsqrtIter (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))
          (rsqrtSeed (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))) 1) := by
  have he1 := rsqrtStep_err_exact (Q.eq_refl (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega)))
    (rsqrtSeed (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega)))
  have hcongr : rsqrtErrStep (rsqrtErr (Q.ofFrac 7 10 (by omega))
      (rsqrtSeed (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega)))) ≈
      rsqrtErrStep (Q.ofFrac (-393871) 5000000 (by omega)) := by
    unfold rsqrtErrStep
    have h := rsqrt_seed_err_at_seven_tenths
    exact Q.div2_congr (Q.mul_congr (Q.mul_congr h h) (Q.sub_congr (Q.eq_refl Q.three) h))
  have hval : Q.ofFrac 9 1000 (by omega) ≤q rsqrtErrStep (Q.ofFrac (-393871) 5000000 (by omega)) := by
    unfold rsqrtErrStep Q.Le Q.three Q.ofInt Q.ofFrac Q.sub Q.mul Q.div2; dsimp; omega
  exact Q.le_of_eq_right hval (Q.eq_symm (Q.eq_trans he1 hcongr))

private theorem rsqrt_buggy_step1_upper :
    rsqrtErr (Q.ofFrac 7 10 (by omega))
      (rsqrtIter (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))
        (rsqrtSeed (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))) 1) ≤q Q.one := by
  have hseed := rsqrtSeed_abs_err_le_one_tenth (Q.ofFrac 7 10 (by omega))
    (by unfold Q.Le Q.ofFrac; dsimp; omega)
    (by unfold Q.Le Q.one Q.ofInt Q.ofFrac; dsimp; omega)
  have ⟨_, h1_le⟩ := rsqrtStep_bound_abs (Q.eq_refl _) hseed
    (by unfold Q.Le Q.three Q.ofInt Q.ofFrac; dsimp; omega)
  exact Q.le_trans h1_le (by unfold Q.Le Q.mul Q.add Q.div2 Q.three Q.one Q.ofInt Q.ofFrac; dsimp; omega)

private theorem rsqrt_buggy_step2_lower :
    Q.ofFrac 1 10000 (by omega) ≤q
      rsqrtErr (Q.ofFrac 7 10 (by omega))
        (rsqrtIter (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))
          (rsqrtSeed (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))) 2) := by
  have he2 := rsqrtStep_err_exact (Q.eq_refl (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega)))
    (rsqrtIter (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))
      (rsqrtSeed (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))) 1)
  have hmono := rsqrtErrStep_mono_unit
    (by unfold Q.Le Q.zero Q.ofInt Q.ofFrac; dsimp; omega)
    rsqrt_buggy_step1_lower rsqrt_buggy_step1_upper
  have hval : Q.ofFrac 1 10000 (by omega) ≤q rsqrtErrStep (Q.ofFrac 9 1000 (by omega)) := by
    unfold rsqrtErrStep Q.Le Q.three Q.ofInt Q.ofFrac Q.sub Q.mul Q.div2; dsimp; omega
  exact Q.le_of_eq_right (Q.le_trans hval hmono) (Q.eq_symm he2)

private theorem rsqrt_buggy_step2_upper :
    rsqrtErr (Q.ofFrac 7 10 (by omega))
      (rsqrtIter (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))
        (rsqrtSeed (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))) 2) ≤q Q.one := by
  have hcert := rsqrt_all_tiers_certified .t1 (Q.ofFrac 7 10 (by omega))
    (by unfold Q.Le Q.ofFrac; dsimp; omega)
    (by unfold Q.Le Q.one Q.ofInt Q.ofFrac; dsimp; omega)
  have ⟨_, hle⟩ := Q.abs_le_iff.mp hcert
  exact Q.le_trans hle (by unfold tierBound Q.Le Q.one Q.ofInt Q.ofFrac; dsimp; omega)

private theorem rsqrt_buggy_step3_lower :
    Q.ofFrac 1 100000000 (by omega) ≤q
      rsqrtErr (Q.ofFrac 7 10 (by omega))
        (rsqrtIter (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))
          (rsqrtSeed (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))) 3) := by
  have he3 := rsqrtStep_err_exact (Q.eq_refl (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega)))
    (rsqrtIter (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))
      (rsqrtSeed (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))) 2)
  have hmono := rsqrtErrStep_mono_unit
    (by unfold Q.Le Q.zero Q.ofInt Q.ofFrac; dsimp; omega)
    rsqrt_buggy_step2_lower rsqrt_buggy_step2_upper
  have hval : Q.ofFrac 1 100000000 (by omega) ≤q rsqrtErrStep (Q.ofFrac 1 10000 (by omega)) := by
    unfold rsqrtErrStep Q.Le Q.three Q.ofInt Q.ofFrac Q.sub Q.mul Q.div2; dsimp; omega
  exact Q.le_of_eq_right (Q.le_trans hval hmono) (Q.eq_symm he3)

theorem rsqrt_buggy_all_tiers_violated (t : Tier) :
    tierBound t <q
      rsqrtErr (Q.ofFrac 7 10 (by omega))
        (rsqrtIter (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega))
          (rsqrtSeed (Q.ofFrac 7 10 (by omega) *q Q.ofFrac 7 10 (by omega)))
          (buggyStepsForTier t)) := by
  cases t with
  | t1 =>
    exact Q.lt_of_lt_of_le (by unfold tierBound Q.Lt Q.ofFrac; dsimp; omega) rsqrt_buggy_step1_lower
  | t2 =>
    exact Q.lt_of_lt_of_le (by unfold tierBound Q.Lt Q.ofFrac; dsimp; omega) rsqrt_buggy_step2_lower
  | t3 =>
    exact Q.lt_of_lt_of_le (by unfold tierBound Q.Lt Q.ofFrac; dsimp; omega) rsqrt_buggy_step3_lower

/-! ============================================================================
    Part 5: Unified Fast-Math NR Tier Soundness & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Unified relative error predicate for `(op, t)` on reduced input `u in [1/2, 1]`:
    - for `.rcp`: `u = m in [1/2, 1]`, evaluating `fast_rcp_nr(m, stepsForTier t)`
    - for `.rsqrt`: `u = s = sqrt(m) in [1/2, 1]`, evaluating `fast_rsqrt_nr(s^2, stepsForTier t)` -/
def fastMathNrRelErr (op : NrOp) (t : Tier) (u : Q) : Q :=
  match op with
  | .rcp => rcpErr u (rcpIter u (rcpSeed u) (stepsForTier t))
  | .rsqrt => rsqrtErr u (rsqrtIter (u *q u) (rsqrtSeed (u *q u)) (stepsForTier t))

/-- **Master Theorem (`fastMathNr_tier_sound`)**:
    For both Newton-Raphson fast-math kernels (`rcp`, `rsqrt`), all three precision tiers
    (`T1 <= 5e-4`, `T2 <= 5e-7`, `T3 <= 5e-11`), and every reduced rational input `u in [1/2, 1]`,
    executing `stepsForTier t` (`2, 3, 4`) iterations satisfies the certified tier bound. -/
theorem fastMathNr_tier_sound (op : NrOp) (t : Tier) (u : Q)
    (hlo : Q.ofFrac 1 2 (by omega) ≤q u) (hhi : u ≤q Q.one) :
    (fastMathNrRelErr op t u).abs ≤q tierBound t := by
  cases op with
  | rcp => exact rcp_all_tiers_certified t u hlo hhi
  | rsqrt => exact rsqrt_all_tiers_certified t u hlo hhi

/-- info: 'ZedVerify.FastMathNrTierErrorSound.rcpStep_err_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMathNrTierErrorSound.rcpStep_err_exact

/-- info: 'ZedVerify.FastMathNrTierErrorSound.rcpIter_err_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMathNrTierErrorSound.rcpIter_err_closed_form

/-- info: 'ZedVerify.FastMathNrTierErrorSound.rcpSeed_abs_err_le_one_seventeenth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMathNrTierErrorSound.rcpSeed_abs_err_le_one_seventeenth

/-- info: 'ZedVerify.FastMathNrTierErrorSound.rcp_all_tiers_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMathNrTierErrorSound.rcp_all_tiers_certified

/-- info: 'ZedVerify.FastMathNrTierErrorSound.rcp_buggy_all_tiers_violated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMathNrTierErrorSound.rcp_buggy_all_tiers_violated

/-- info: 'ZedVerify.FastMathNrTierErrorSound.rsqrtStep_err_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMathNrTierErrorSound.rsqrtStep_err_exact

/-- info: 'ZedVerify.FastMathNrTierErrorSound.rsqrtSeed_abs_err_le_one_tenth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMathNrTierErrorSound.rsqrtSeed_abs_err_le_one_tenth

/-- info: 'ZedVerify.FastMathNrTierErrorSound.rsqrt_all_tiers_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMathNrTierErrorSound.rsqrt_all_tiers_certified

/-- info: 'ZedVerify.FastMathNrTierErrorSound.rsqrt_buggy_all_tiers_violated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMathNrTierErrorSound.rsqrt_buggy_all_tiers_violated

/-- info: 'ZedVerify.FastMathNrTierErrorSound.fastMathNr_tier_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.FastMathNrTierErrorSound.fastMathNr_tier_sound

end ZedVerify.FastMathNrTierErrorSound
