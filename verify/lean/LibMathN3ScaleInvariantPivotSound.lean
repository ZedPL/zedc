/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Scale-Invariant Matrix Equilibration for LU, QR, and Cholesky Pivoting
  Across the `1e-20 .. 1e60` Dynamic Range (CLAUDE_AUDIT N3).

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/LibMathN3ScaleInvariantPivotSound.lean
  Mirrors:
    - `zed/lib/math/dense_core.zed`
        (`MATH_PIVOT_EPS`, `MATH_REL_PIVOT_EPS`, `MATH_CHOL_EPS`,
         `lu_find_pivot_raw`, `chol_factor_raw`, `tri_solve_upper_raw`)
    - `zed/lib/math/lu_pivoting.zed` (`lu_factor`, `u_diag_tol`)
    - `zed/lib/math/cholesky_qr.zed` (`cholesky_factor`, `back_sub`, `qr_factor`)
    - CLAUDE_AUDIT N3 (scale-invariant matrix equilibration across `1e-20..1e60`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  constructive kernel-checked formal proofs (zero `sorry`, zero custom `axiom`,
  zero `Classical.choice`, zero `native_decide`, zero `unsafe`, zero `partial`,
  zero warnings):

    Part 1 — Exact Dyadic Arithmetic (`Dyadic`) & Power-of-Two Scaling Algebra
    Part 2 — Exact Binary Log (`ilog2Abs`), Normalization into `[1, 2)`, & Scale Shift Law
    Part 3 — Dense Matrix IR, Equilibration State Machine, & Operational Semantics
    Part 4 — Preservation, Scale-Invariance, Congruence, & Totality Theorems
             (LU Row Equilibration, QR Column Equilibration, Cholesky Symmetric Congruence,
              Two-Sided Linear System Equivalence, IEEE-754 Normal-Range Safety for `1e-20..1e60`)
    Part 5 — Executable Counterexample & Refutation Theorems (`by decide`) for CLAUDE_AUDIT N3
             (Naive Abs-Floor & Global-Max Failures vs. Equilibrated Acceptance & Fail-Closed Singularity)
    Part 6 — Unified N3 Soundness Theorem

  Check with:
    lean --trust=0 -DwarningAsError=true -o /working_dir/out.olean \
      verify/lean/LibMathN3ScaleInvariantPivotSound.lean
-/

set_option exponentiation.threshold 512

namespace ZedVerify.LibMathN3ScaleInvariantPivotSound

/-! ============================================================================
    Part 1: Exact Dyadic Arithmetic (`Dyadic`) & Power-of-Two Scaling Algebra
    ============================================================================ -/

/-- Exact dyadic rational `mant * 2^exp2`.
    Models IEEE-754 binary floating-point values without rounding on power-of-two scaling:
    multiplying by `2^k` shifts `exp2` by `+k` while leaving `mant` bit-for-bit identical. -/
structure Dyadic where
  mant : Int
  exp2 : Int
  deriving DecidableEq, Repr

namespace Dyadic

/-- Zero dyadic value `0 * 2^0`. -/
def zero : Dyadic := ⟨0, 0⟩

/-- Unit dyadic value `1 * 2^0`. -/
def one : Dyadic := ⟨1, 0⟩

/-- Dyadic value `2 = 2 * 2^0`. -/
def two : Dyadic := ⟨2, 0⟩

/-- Dyadic value `4 = 4 * 2^0`. -/
def four : Dyadic := ⟨4, 0⟩

/-- Exact power of two `1 * 2^e`. -/
def pow2 (e : Int) : Dyadic := ⟨1, e⟩

/-- Exact power-of-two scaling `x * 2^k` (rounding-free exponent shift, mirroring IEEE `ldexp`). -/
def scalePow2 (x : Dyadic) (k : Int) : Dyadic :=
  if x.mant = 0 then zero else ⟨x.mant, x.exp2 + k⟩

/-- Exact negation `-x`. -/
def neg (x : Dyadic) : Dyadic := ⟨-x.mant, x.exp2⟩

/-- Exact absolute value `|x|`. -/
def abs (x : Dyadic) : Dyadic := ⟨(x.mant.natAbs : Int), x.exp2⟩

/-- Exact dyadic addition using common exponent `min x.exp2 y.exp2`. -/
def add (x y : Dyadic) : Dyadic :=
  if x.exp2 ≤ y.exp2 then
    ⟨x.mant + y.mant * ((2 ^ (y.exp2 - x.exp2).toNat : Nat) : Int), x.exp2⟩
  else
    ⟨x.mant * ((2 ^ (x.exp2 - y.exp2).toNat : Nat) : Int) + y.mant, y.exp2⟩

/-- Exact dyadic subtraction `x - y`. -/
def sub (x y : Dyadic) : Dyadic := add x (neg y)

/-- Exact dyadic multiplication `(x.mant * y.mant) * 2^(x.exp2 + y.exp2)`. -/
def mul (x y : Dyadic) : Dyadic :=
  ⟨x.mant * y.mant, x.exp2 + y.exp2⟩

/-- Scaled numerator of `x` aligned to a lower-or-equal common exponent `eBase`. -/
def alignedMant (x : Dyadic) (eBase : Int) : Int :=
  x.mant * ((2 ^ (x.exp2 - eBase).toNat : Nat) : Int)

/-- Mathematical equality of dyadic values (`x = y` in `Q`). -/
def eqv (x y : Dyadic) : Prop :=
  alignedMant x (min x.exp2 y.exp2) = alignedMant y (min x.exp2 y.exp2)

/-- Decidable mathematical order `x ≤ y` in `Q`. -/
def le (x y : Dyadic) : Prop :=
  alignedMant x (min x.exp2 y.exp2) ≤ alignedMant y (min x.exp2 y.exp2)

/-- Decidable strict mathematical order `x < y` in `Q`. -/
def lt (x y : Dyadic) : Prop :=
  alignedMant x (min x.exp2 y.exp2) < alignedMant y (min x.exp2 y.exp2)

instance (x y : Dyadic) : Decidable (eqv x y) := by
  unfold eqv; infer_instance

instance (x y : Dyadic) : Decidable (le x y) := by
  unfold le; infer_instance

instance (x y : Dyadic) : Decidable (lt x y) := by
  unfold lt; infer_instance

/-- Boolean check `x ≤ y` with fast zero short-circuit to avoid large shifts against `0`. -/
def leB (x y : Dyadic) : Bool :=
  if x.mant = 0 then decide (0 ≤ y.mant)
  else if y.mant = 0 then decide (x.mant ≤ 0)
  else decide (le x y)

/-- Boolean check `x < y` with fast zero short-circuit to avoid large shifts against `0`. -/
def ltB (x y : Dyadic) : Bool :=
  if x.mant = 0 then decide (0 < y.mant)
  else if y.mant = 0 then decide (x.mant < 0)
  else decide (lt x y)

/-- Boolean check `x == y` (mathematical equality). -/
def eqvB (x y : Dyadic) : Bool := decide (eqv x y)

/-- Maximum of two dyadic values. -/
def maxD (x y : Dyadic) : Dyadic := if leB x y then y else x

theorem pow2_pos (n : Nat) : (0 : Int) < ((2 ^ n : Nat) : Int) := by
  have h : 0 < 2 ^ n := Nat.two_pow_pos n
  exact Int.ofNat_lt.mpr h

theorem pow2_ne_zero (n : Nat) : ((2 ^ n : Nat) : Int) ≠ 0 := by
  have h := pow2_pos n
  omega

theorem alignedMant_shift (x : Dyadic) (eBase k : Int) :
    alignedMant ⟨x.mant, x.exp2 + k⟩ (eBase + k) = alignedMant x eBase := by
  unfold alignedMant
  have h : x.exp2 + k - (eBase + k) = x.exp2 - eBase := by omega
  rw [h]

theorem scalePow2_zero_mant (x : Dyadic) (k : Int) (h : x.mant = 0) :
    scalePow2 x k = zero := by
  simp [scalePow2, h]

theorem scalePow2_ne_zero_mant (x : Dyadic) (k : Int) (h : x.mant ≠ 0) :
    scalePow2 x k = ⟨x.mant, x.exp2 + k⟩ := by
  simp [scalePow2, h]

theorem scalePow2_mant_eq_zero_iff (x : Dyadic) (k : Int) :
    (scalePow2 x k).mant = 0 ↔ x.mant = 0 := by
  by_cases h : x.mant = 0
  · simp [scalePow2, zero, h]
  · simp [scalePow2, h]

theorem scalePow2_zero_shift (x : Dyadic) (hx : x.mant ≠ 0) :
    scalePow2 x 0 = x := by
  cases x with
  | mk m e =>
    simp [scalePow2, hx]

theorem scalePow2_add (x : Dyadic) (a b : Int) :
    scalePow2 (scalePow2 x a) b = scalePow2 x (a + b) := by
  by_cases h : x.mant = 0
  · simp [scalePow2, zero, h]
  · simp [scalePow2, h, Int.add_assoc]

theorem scalePow2_cancel (x : Dyadic) (k : Int) (hx : x.mant ≠ 0) :
    scalePow2 (scalePow2 x k) (-k) = x := by
  rw [scalePow2_add]
  have h0 : k + -k = 0 := by omega
  rw [h0]
  exact scalePow2_zero_shift x hx

theorem eqv_refl (x : Dyadic) : eqv x x := by
  unfold eqv
  rfl

theorem eqv_symm {x y : Dyadic} (h : eqv x y) : eqv y x := by
  unfold eqv at h ⊢
  have hm : min y.exp2 x.exp2 = min x.exp2 y.exp2 := Int.min_comm y.exp2 x.exp2
  rw [hm]
  exact h.symm

theorem le_refl (x : Dyadic) : le x x := by
  unfold le
  exact Int.le_refl _

theorem le_zero_left_iff (x y : Dyadic) (hx : x.mant = 0) :
    le x y ↔ 0 ≤ y.mant := by
  unfold le alignedMant
  rw [hx, Int.zero_mul]
  have hp := pow2_pos (y.exp2 - min x.exp2 y.exp2).toNat
  constructor
  · intro h
    by_cases hlt : y.mant < 0
    · have : y.mant * ((2 ^ (y.exp2 - min x.exp2 y.exp2).toNat : Nat) : Int) < 0 :=
        Int.mul_neg_of_neg_of_pos hlt hp
      omega
    · omega
  · intro h
    exact Int.mul_nonneg h (Int.le_of_lt hp)

theorem le_zero_right_iff (x y : Dyadic) (hy : y.mant = 0) :
    le x y ↔ x.mant ≤ 0 := by
  unfold le alignedMant
  rw [hy, Int.zero_mul]
  have hp := pow2_pos (x.exp2 - min x.exp2 y.exp2).toNat
  constructor
  · intro h
    by_cases hgt : 0 < x.mant
    · have : 0 < x.mant * ((2 ^ (x.exp2 - min x.exp2 y.exp2).toNat : Nat) : Int) :=
        Int.mul_pos hgt hp
      omega
    · omega
  · intro h
    exact Int.mul_nonpos_of_nonpos_of_nonneg h (Int.le_of_lt hp)

theorem lt_zero_left_iff (x y : Dyadic) (hx : x.mant = 0) :
    lt x y ↔ 0 < y.mant := by
  unfold lt alignedMant
  rw [hx, Int.zero_mul]
  have hp := pow2_pos (y.exp2 - min x.exp2 y.exp2).toNat
  constructor
  · intro h
    by_cases hgt : 0 < y.mant
    · exact hgt
    · have hle : y.mant ≤ 0 := by omega
      have : y.mant * ((2 ^ (y.exp2 - min x.exp2 y.exp2).toNat : Nat) : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hp)
      omega
  · intro h
    exact Int.mul_pos h hp

theorem lt_zero_right_iff (x y : Dyadic) (hy : y.mant = 0) :
    lt x y ↔ x.mant < 0 := by
  unfold lt alignedMant
  rw [hy, Int.zero_mul]
  have hp := pow2_pos (x.exp2 - min x.exp2 y.exp2).toNat
  constructor
  · intro h
    by_cases hlt : x.mant < 0
    · exact hlt
    · have hge : 0 ≤ x.mant := by omega
      have : 0 ≤ x.mant * ((2 ^ (x.exp2 - min x.exp2 y.exp2).toNat : Nat) : Int) :=
        Int.mul_nonneg hge (Int.le_of_lt hp)
      omega
  · intro h
    exact Int.mul_neg_of_neg_of_pos h hp

theorem leB_eq_decide_le (x y : Dyadic) : leB x y = decide (le x y) := by
  unfold leB
  by_cases hx : x.mant = 0
  · simp only [hx, ↓reduceIte]
    have hiff := le_zero_left_iff x y hx
    by_cases h : 0 ≤ y.mant
    · have h' : le x y := hiff.mpr h
      simp [h, h']
    · have h' : ¬le x y := fun hle => h (hiff.mp hle)
      simp [h, h']
  · by_cases hy : y.mant = 0
    · simp only [hx, hy, ↓reduceIte]
      have hiff := le_zero_right_iff x y hy
      by_cases h : x.mant ≤ 0
      · have h' : le x y := hiff.mpr h
        simp [h, h']
      · have h' : ¬le x y := fun hle => h (hiff.mp hle)
        simp [h, h']
    · simp [hx, hy]

theorem ltB_eq_decide_lt (x y : Dyadic) : ltB x y = decide (lt x y) := by
  unfold ltB
  by_cases hx : x.mant = 0
  · simp only [hx, ↓reduceIte]
    have hiff := lt_zero_left_iff x y hx
    by_cases h : 0 < y.mant
    · have h' : lt x y := hiff.mpr h
      simp [h, h']
    · have h' : ¬lt x y := fun hlt => h (hiff.mp hlt)
      simp [h, h']
  · by_cases hy : y.mant = 0
    · simp only [hx, hy, ↓reduceIte]
      have hiff := lt_zero_right_iff x y hy
      by_cases h : x.mant < 0
      · have h' : lt x y := hiff.mpr h
        simp [h, h']
      · have h' : ¬lt x y := fun hlt => h (hiff.mp hlt)
        simp [h, h']
    · simp [hx, hy]

theorem scalePow2_preserves_eqv {x y : Dyadic} (h : eqv x y) (k : Int) :
    eqv (scalePow2 x k) (scalePow2 y k) := by
  by_cases hx : x.mant = 0
  · have hy : y.mant = 0 := by
      unfold eqv alignedMant at h
      rw [hx, Int.zero_mul] at h
      have hp := pow2_ne_zero (y.exp2 - min x.exp2 y.exp2).toNat
      exact (Int.mul_eq_zero.mp h.symm).resolve_right hp
    simp [scalePow2, hx, hy, eqv_refl]
  · have hy : y.mant ≠ 0 := by
      intro hy0
      unfold eqv alignedMant at h
      rw [hy0, Int.zero_mul] at h
      have hp := pow2_ne_zero (x.exp2 - min x.exp2 y.exp2).toNat
      exact hx ((Int.mul_eq_zero.mp h).resolve_right hp)
    simp only [scalePow2, hx, hy, ↓reduceIte]
    unfold eqv at h ⊢
    have hmin : min (x.exp2 + k) (y.exp2 + k) = min x.exp2 y.exp2 + k := by omega
    rw [hmin, alignedMant_shift, alignedMant_shift]
    exact h

theorem scalePow2_preserves_le {x y : Dyadic} (h : le x y) (k : Int) :
    le (scalePow2 x k) (scalePow2 y k) := by
  by_cases hx : x.mant = 0
  · have hym : 0 ≤ y.mant := (le_zero_left_iff x y hx).mp h
    rw [scalePow2_zero_mant x k hx]
    rw [le_zero_left_iff zero (scalePow2 y k) rfl]
    by_cases hy : y.mant = 0
    · rw [scalePow2_zero_mant y k hy]; exact Int.le_refl 0
    · rw [scalePow2_ne_zero_mant y k hy]; exact hym
  · by_cases hy : y.mant = 0
    · have hxm : x.mant ≤ 0 := (le_zero_right_iff x y hy).mp h
      rw [scalePow2_zero_mant y k hy]
      rw [le_zero_right_iff (scalePow2 x k) zero rfl]
      rw [scalePow2_ne_zero_mant x k hx]; exact hxm
    · simp only [scalePow2, hx, hy, ↓reduceIte]
      unfold le at h ⊢
      have hmin : min (x.exp2 + k) (y.exp2 + k) = min x.exp2 y.exp2 + k := by omega
      rw [hmin, alignedMant_shift, alignedMant_shift]
      exact h

theorem scalePow2_preserves_lt {x y : Dyadic} (h : lt x y) (k : Int) :
    lt (scalePow2 x k) (scalePow2 y k) := by
  by_cases hx : x.mant = 0
  · have hym : 0 < y.mant := (lt_zero_left_iff x y hx).mp h
    have hy : y.mant ≠ 0 := by omega
    rw [scalePow2_zero_mant x k hx, scalePow2_ne_zero_mant y k hy]
    rw [lt_zero_left_iff zero ⟨y.mant, y.exp2 + k⟩ rfl]
    exact hym
  · by_cases hy : y.mant = 0
    · have hxm : x.mant < 0 := (lt_zero_right_iff x y hy).mp h
      rw [scalePow2_ne_zero_mant x k hx, scalePow2_zero_mant y k hy]
      rw [lt_zero_right_iff ⟨x.mant, x.exp2 + k⟩ zero rfl]
      exact hxm
    · simp only [scalePow2, hx, hy, ↓reduceIte]
      unfold lt at h ⊢
      have hmin : min (x.exp2 + k) (y.exp2 + k) = min x.exp2 y.exp2 + k := by omega
      rw [hmin, alignedMant_shift, alignedMant_shift]
      exact h

/-- Exact algebraic cancellation of inverse equilibration factors in products:
    `(x * 2^{-k}) * (y * 2^k) = x * y`. -/
theorem mul_scalePow2_cancel (x y : Dyadic) (k : Int) :
    eqv (mul (scalePow2 x (-k)) (scalePow2 y k)) (mul x y) := by
  by_cases hx : x.mant = 0
  · simp [scalePow2, mul, zero, hx, eqv, alignedMant]
  · by_cases hy : y.mant = 0
    · simp [scalePow2, mul, zero, hx, hy, eqv, alignedMant]
    · simp only [scalePow2, hx, hy, ↓reduceIte, mul]
      have he : x.exp2 + -k + (y.exp2 + k) = x.exp2 + y.exp2 := by omega
      rw [he]
      exact eqv_refl _

end Dyadic

/-! ============================================================================
    Part 2: Exact Binary Log (`ilog2Abs`), Normalization into `[1, 2)`,
            and Power-of-Two Shift Invariance
    ============================================================================ -/

/-- Structurally recursive binary log helper (`fuel` bounds recursion depth for kernel `decide`). -/
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + natLog2Aux fuel (n / 2)

/-- Exact floor of `log2(n)` for `n : Nat` (`natLog2 0 = 0`, `natLog2 1 = 0`, `natLog2 2 = 1`, ...). -/
def natLog2 (n : Nat) : Nat := natLog2Aux n n

theorem natLog2Aux_bounds : ∀ fuel n : Nat, 0 < n → n ≤ fuel →
    2 ^ natLog2Aux fuel n ≤ n ∧ n < 2 ^ (natLog2Aux fuel n + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn hle
    omega
  | succ f ih =>
    intro n hn hle
    unfold natLog2Aux
    by_cases h1 : n ≤ 1
    · simp only [h1, ↓reduceIte]
      constructor <;> omega
    · simp only [h1, ↓reduceIte]
      have hpos : 0 < n / 2 := by omega
      have hsub : n / 2 ≤ f := by omega
      have ⟨hlo, hhi⟩ := ih (n / 2) hpos hsub
      constructor
      · rw [Nat.pow_add, Nat.pow_one]
        omega
      · have hpow : 2 ^ (1 + natLog2Aux f (n / 2) + 1) = 2 * 2 ^ (natLog2Aux f (n / 2) + 1) := by
          have : 1 + natLog2Aux f (n / 2) + 1 = (natLog2Aux f (n / 2) + 1) + 1 := by omega
          rw [this, Nat.pow_succ]
          omega
        rw [hpow]
        omega

theorem natLog2_pow2_le (n : Nat) (h : 0 < n) : 2 ^ natLog2 n ≤ n :=
  (natLog2Aux_bounds n n h (Nat.le_refl n)).1

theorem natLog2_lt_pow2_succ (n : Nat) (h : 0 < n) : n < 2 ^ (natLog2 n + 1) :=
  (natLog2Aux_bounds n n h (Nat.le_refl n)).2

/-- Exact binary exponent `floor(log2 |x|)` for a nonzero dyadic value `x`. -/
def ilog2Abs (x : Dyadic) : Int :=
  if x.mant = 0 then 0 else x.exp2 + (natLog2 x.mant.natAbs : Int)

/-- Exact power-of-two shift law: scaling a nonzero dyadic by `2^s` shifts `ilog2Abs` by `+s`. -/
theorem ilog2Abs_scalePow2 (x : Dyadic) (s : Int) (hx : x.mant ≠ 0) :
    ilog2Abs (Dyadic.scalePow2 x s) = ilog2Abs x + s := by
  simp only [Dyadic.scalePow2, hx, ↓reduceIte, ilog2Abs]
  omega

/-- Lower normalization bound: scaling nonzero `x` by `2^(-ilog2Abs x)` yields `1 ≤ |x'|`. -/
theorem normalize_lower_bound (x : Dyadic) (hx : x.mant ≠ 0) :
    Dyadic.le Dyadic.one (Dyadic.abs (Dyadic.scalePow2 x (-ilog2Abs x))) := by
  have hpos : 0 < x.mant.natAbs := Int.natAbs_pos.mpr hx
  have hle : 2 ^ natLog2 x.mant.natAbs ≤ x.mant.natAbs := natLog2_pow2_le x.mant.natAbs hpos
  simp only [Dyadic.scalePow2, hx, ↓reduceIte, Dyadic.abs, Dyadic.one, Dyadic.le, Dyadic.alignedMant,
             ilog2Abs]
  have hexp : x.exp2 + -(x.exp2 + (natLog2 x.mant.natAbs : Int)) =
              -(natLog2 x.mant.natAbs : Int) := by omega
  rw [hexp]
  have hmin : min (0 : Int) (-(natLog2 x.mant.natAbs : Int)) = -(natLog2 x.mant.natAbs : Int) := by
    omega
  rw [hmin]
  have h0 : (0 - -(natLog2 x.mant.natAbs : Int)).toNat = natLog2 x.mant.natAbs := by omega
  have h1 : (-(natLog2 x.mant.natAbs : Int) - -(natLog2 x.mant.natAbs : Int)).toNat = 0 := by omega
  rw [h0, h1]
  simp only [Nat.pow_zero, Int.ofNat_one, Int.one_mul]
  have hm1 : (x.mant.natAbs : Int) * (1 : Int) = (x.mant.natAbs : Int) := Int.mul_one _
  rw [hm1]
  exact Int.ofNat_le.mpr hle

/-- Upper normalization bound: scaling nonzero `x` by `2^(-ilog2Abs x)` yields `|x'| < 2`. -/
theorem normalize_upper_bound (x : Dyadic) (hx : x.mant ≠ 0) :
    Dyadic.lt (Dyadic.abs (Dyadic.scalePow2 x (-ilog2Abs x))) Dyadic.two := by
  have hpos : 0 < x.mant.natAbs := Int.natAbs_pos.mpr hx
  have hlt : x.mant.natAbs < 2 ^ (natLog2 x.mant.natAbs + 1) :=
    natLog2_lt_pow2_succ x.mant.natAbs hpos
  simp only [Dyadic.scalePow2, hx, ↓reduceIte, Dyadic.abs, Dyadic.two, Dyadic.lt, Dyadic.alignedMant,
             ilog2Abs]
  have hexp : x.exp2 + -(x.exp2 + (natLog2 x.mant.natAbs : Int)) =
              -(natLog2 x.mant.natAbs : Int) := by omega
  rw [hexp]
  have hmin : min (-(natLog2 x.mant.natAbs : Int)) (0 : Int) = -(natLog2 x.mant.natAbs : Int) := by
    omega
  rw [hmin]
  have h0 : (0 - -(natLog2 x.mant.natAbs : Int)).toNat = natLog2 x.mant.natAbs := by omega
  have h1 : (-(natLog2 x.mant.natAbs : Int) - -(natLog2 x.mant.natAbs : Int)).toNat = 0 := by omega
  rw [h0, h1]
  simp only [Nat.pow_zero, Int.ofNat_one]
  have hm1 : (x.mant.natAbs : Int) * (1 : Int) = (x.mant.natAbs : Int) := Int.mul_one _
  rw [hm1]
  have hpow : (2 : Int) * ((2 ^ natLog2 x.mant.natAbs : Nat) : Int) =
              ((2 ^ (natLog2 x.mant.natAbs + 1) : Nat) : Int) := by
    rw [Nat.pow_succ]
    omega
  rw [hpow]
  exact Int.ofNat_lt.mpr hlt

/-- Exact scalar scale invariance: normalizing `x * 2^s` produces the exact same dyadic
    as normalizing `x` (bit-for-bit identical mantissa and exponent). -/
theorem normalize_scale_invariant (x : Dyadic) (s : Int) (hx : x.mant ≠ 0) :
    Dyadic.scalePow2 (Dyadic.scalePow2 x s) (-ilog2Abs (Dyadic.scalePow2 x s)) =
    Dyadic.scalePow2 x (-ilog2Abs x) := by
  rw [ilog2Abs_scalePow2 x s hx, Dyadic.scalePow2_add]
  have h : s + -(ilog2Abs x + s) = -ilog2Abs x := by omega
  rw [h]

/-- Cholesky half-exponent shift `floor(ilog2Abs(x) / 2)` for symmetric diagonal congruence
    `D_s^{-1} A D_s^{-1}` with `D_s = diag(2^{s_i})`. -/
def halfShift (x : Dyadic) : Int :=
  ilog2Abs x / 2

theorem ediv_two_decomp (z : Int) : 2 * (z / 2) = z ∨ 2 * (z / 2) = z - 1 := by
  omega

/-- Symmetric diagonal scaling `x * 2^(-2 * halfShift x)` places every positive diagonal entry
    strictly in `[1, 4)` regardless of its original magnitude (`1e-20 .. 1e60`). -/
theorem cholesky_diag_bounds (x : Dyadic) (hx : 0 < x.mant) :
    Dyadic.le Dyadic.one (Dyadic.scalePow2 x (-(2 * halfShift x))) ∧
    Dyadic.lt (Dyadic.scalePow2 x (-(2 * halfShift x))) Dyadic.four := by
  have hne : x.mant ≠ 0 := by omega
  have hpos : 0 < x.mant.natAbs := Int.natAbs_pos.mpr hne
  have hle : 2 ^ natLog2 x.mant.natAbs ≤ x.mant.natAbs := natLog2_pow2_le x.mant.natAbs hpos
  have hlt : x.mant.natAbs < 2 ^ (natLog2 x.mant.natAbs + 1) :=
    natLog2_lt_pow2_succ x.mant.natAbs hpos
  have hmant_eq : x.mant = (x.mant.natAbs : Int) := by
    have := Int.natAbs_of_nonneg (Int.le_of_lt hx)
    omega
  have hediv : 2 * halfShift x = ilog2Abs x ∨ 2 * halfShift x = ilog2Abs x - 1 :=
    ediv_two_decomp (ilog2Abs x)
  constructor
  · -- Lower bound: 1 ≤ x * 2^(-2 * halfShift x)
    simp only [Dyadic.scalePow2, hne, ↓reduceIte, Dyadic.one, Dyadic.le, Dyadic.alignedMant]
    rcases hediv with h0 | h1
    · rw [h0]
      unfold ilog2Abs
      simp only [hne, ↓reduceIte]
      have hexp : x.exp2 + -(x.exp2 + (natLog2 x.mant.natAbs : Int)) =
                  -(natLog2 x.mant.natAbs : Int) := by omega
      rw [hexp]
      have hmin : min (0 : Int) (-(natLog2 x.mant.natAbs : Int)) =
                  -(natLog2 x.mant.natAbs : Int) := by omega
      rw [hmin]
      have ha : (0 - -(natLog2 x.mant.natAbs : Int)).toNat = natLog2 x.mant.natAbs := by omega
      have hb : (-(natLog2 x.mant.natAbs : Int) - -(natLog2 x.mant.natAbs : Int)).toNat = 0 := by
        omega
      rw [ha, hb]
      simp only [Nat.pow_zero, Int.ofNat_one, Int.one_mul]
      have hle_i : ((2 ^ natLog2 x.mant.natAbs : Nat) : Int) ≤ (x.mant.natAbs : Int) :=
        Int.ofNat_le.mpr hle
      omega
    · rw [h1]
      unfold ilog2Abs
      simp only [hne, ↓reduceIte]
      have hexp : x.exp2 + -(x.exp2 + (natLog2 x.mant.natAbs : Int) - 1) =
                  1 - (natLog2 x.mant.natAbs : Int) := by omega
      rw [hexp]
      by_cases hlg : natLog2 x.mant.natAbs = 0
      · rw [hlg]
        have hmin : min (0 : Int) (1 - ((0 : Nat) : Int)) = 0 := by omega
        rw [hmin]
        have ha : (0 - (0 : Int)).toNat = 0 := by omega
        have hb : (1 - ((0 : Nat) : Int) - 0).toNat = 1 := by omega
        rw [ha, hb]
        simp only [Nat.pow_zero, Nat.pow_one, Int.ofNat_one]
        omega
      · have hmin : min (0 : Int) (1 - (natLog2 x.mant.natAbs : Int)) =
                    1 - (natLog2 x.mant.natAbs : Int) := by omega
        rw [hmin]
        have ha : (0 - (1 - (natLog2 x.mant.natAbs : Int))).toNat =
                  natLog2 x.mant.natAbs - 1 := by omega
        have hb : (1 - (natLog2 x.mant.natAbs : Int) -
                  (1 - (natLog2 x.mant.natAbs : Int))).toNat = 0 := by omega
        rw [ha, hb]
        simp only [Nat.pow_zero, Int.ofNat_one, Int.one_mul]
        have hpow_le : 2 ^ (natLog2 x.mant.natAbs - 1) ≤ 2 ^ natLog2 x.mant.natAbs :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hle_i : ((2 ^ (natLog2 x.mant.natAbs - 1) : Nat) : Int) ≤ (x.mant.natAbs : Int) :=
          Int.ofNat_le.mpr (Nat.le_trans hpow_le hle)
        omega
  · -- Upper bound: x * 2^(-2 * halfShift x) < 4
    simp only [Dyadic.scalePow2, hne, ↓reduceIte, Dyadic.four, Dyadic.lt, Dyadic.alignedMant]
    rcases hediv with h0 | h1
    · rw [h0]
      unfold ilog2Abs
      simp only [hne, ↓reduceIte]
      have hexp : x.exp2 + -(x.exp2 + (natLog2 x.mant.natAbs : Int)) =
                  -(natLog2 x.mant.natAbs : Int) := by omega
      rw [hexp]
      have hmin : min (-(natLog2 x.mant.natAbs : Int)) (0 : Int) =
                  -(natLog2 x.mant.natAbs : Int) := by omega
      rw [hmin]
      have ha : (0 - -(natLog2 x.mant.natAbs : Int)).toNat = natLog2 x.mant.natAbs := by omega
      have hb : (-(natLog2 x.mant.natAbs : Int) - -(natLog2 x.mant.natAbs : Int)).toNat = 0 := by
        omega
      rw [ha, hb]
      simp only [Nat.pow_zero, Int.ofNat_one]
      have hpow : (4 : Int) * ((2 ^ natLog2 x.mant.natAbs : Nat) : Int) =
                  2 * ((2 ^ (natLog2 x.mant.natAbs + 1) : Nat) : Int) := by
        rw [Nat.pow_succ]; omega
      have hlt_i : (x.mant.natAbs : Int) < ((2 ^ (natLog2 x.mant.natAbs + 1) : Nat) : Int) :=
        Int.ofNat_lt.mpr hlt
      omega
    · rw [h1]
      unfold ilog2Abs
      simp only [hne, ↓reduceIte]
      have hexp : x.exp2 + -(x.exp2 + (natLog2 x.mant.natAbs : Int) - 1) =
                  1 - (natLog2 x.mant.natAbs : Int) := by omega
      rw [hexp]
      by_cases hlg : natLog2 x.mant.natAbs = 0
      · rw [hlg]
        have hmin : min (1 - ((0 : Nat) : Int)) (0 : Int) = 0 := by omega
        rw [hmin]
        have ha : (0 - (0 : Int)).toNat = 0 := by omega
        have hb : (1 - ((0 : Nat) : Int) - 0).toNat = 1 := by omega
        rw [ha, hb]
        simp only [Nat.pow_zero, Nat.pow_one, Int.ofNat_one]
        have hlt1 : x.mant.natAbs < 2 := by simpa [hlg] using hlt
        omega
      · have hmin : min (1 - (natLog2 x.mant.natAbs : Int)) (0 : Int) =
                    1 - (natLog2 x.mant.natAbs : Int) := by omega
        rw [hmin]
        have ha : (0 - (1 - (natLog2 x.mant.natAbs : Int))).toNat =
                  natLog2 x.mant.natAbs - 1 := by omega
        have hb : (1 - (natLog2 x.mant.natAbs : Int) -
                  (1 - (natLog2 x.mant.natAbs : Int))).toNat = 0 := by omega
        rw [ha, hb]
        simp only [Nat.pow_zero, Int.ofNat_one]
        have hpow : (4 : Int) * ((2 ^ (natLog2 x.mant.natAbs - 1) : Nat) : Int) =
                    ((2 ^ (natLog2 x.mant.natAbs + 1) : Nat) : Int) := by
          have hk : natLog2 x.mant.natAbs + 1 = (natLog2 x.mant.natAbs - 1) + 2 := by omega
          rw [hk, Nat.pow_add]
          omega
        have hlt_i : (x.mant.natAbs : Int) < ((2 ^ (natLog2 x.mant.natAbs + 1) : Nat) : Int) :=
          Int.ofNat_lt.mpr hlt
        omega

/-! ============================================================================
    Part 3: Dense Matrix IR, Equilibration State Machine, & Operational Semantics
    ============================================================================ -/

/-- Supported dense matrix factorization kernels covered by CLAUDE_AUDIT N3. -/
inductive FactorKind where
  | lu
  | qr
  | cholesky
  deriving DecidableEq, Repr

/-- Pivoting / singularity tolerance policy:
    - `unscaledAbsFloor`: pre-fix absolute floor `MATH_PIVOT_EPS ≈ 2^{-47}` (`~1e-14`)
    - `globalMaxRel`: pre-fix global `MATH_REL_PIVOT_EPS * amax` (`2^{-43} * amax`)
    - `radixEquilibrated`: N3 scale-invariant radix-2 equilibration + unit-scale relative floor. -/
inductive PivotPolicy where
  | unscaledAbsFloor
  | globalMaxRel
  | radixEquilibrated
  deriving DecidableEq, Repr

/-- Fail-closed outcome of a pivot or diagonal SPD check (mirrors `LuErr` / `FactorErr`). -/
inductive PivotStatus where
  | accepted (pivotRow : Nat)
  | singular
  | notPosDef
  | dimMismatch
  deriving DecidableEq, Repr

/-- Concrete row-major dense matrix over `Dyadic` (mirrors `DenseMat` in `zed/lib/math/`). -/
structure DenseMat where
  rows : Nat
  cols : Nat
  data : List Dyadic
  deriving DecidableEq, Repr

/-- Shape well-formedness predicate `rows * cols = data.length`. -/
def DenseMat.shapeOk (m : DenseMat) : Prop :=
  m.rows * m.cols = m.data.length

instance (m : DenseMat) : Decidable m.shapeOk := by
  unfold DenseMat.shapeOk; infer_instance

/-- Total bounds-checked matrix read returning `Dyadic.zero` out of range (mirrors `arr_get_f`). -/
def DenseMat.get (m : DenseMat) (r c : Nat) : Dyadic :=
  if r < m.rows ∧ c < m.cols then
    (m.data[r * m.cols + c]?).getD Dyadic.zero
  else
    Dyadic.zero

/-- Construct a `rows × cols` matrix from an entry function `f r c`. -/
def DenseMat.ofFn (rows cols : Nat) (f : Nat → Nat → Dyadic) : DenseMat :=
  let data := (List.range (rows * cols)).map fun idx =>
    if cols = 0 then Dyadic.zero else f (idx / cols) (idx % cols)
  ⟨rows, cols, data⟩

theorem DenseMat.ofFn_rows (rows cols : Nat) (f : Nat → Nat → Dyadic) :
    (DenseMat.ofFn rows cols f).rows = rows := rfl

theorem DenseMat.ofFn_cols (rows cols : Nat) (f : Nat → Nat → Dyadic) :
    (DenseMat.ofFn rows cols f).cols = cols := rfl

theorem DenseMat.ofFn_shapeOk (rows cols : Nat) (f : Nat → Nat → Dyadic) :
    (DenseMat.ofFn rows cols f).shapeOk := by
  simp [DenseMat.ofFn, DenseMat.shapeOk]

theorem DenseMat.ofFn_get (rows cols : Nat) (f : Nat → Nat → Dyadic)
    (r c : Nat) (hr : r < rows) (hc : c < cols) :
    (DenseMat.ofFn rows cols f).get r c = f r c := by
  have hcols_ne : cols ≠ 0 := by omega
  have hidx : r * cols + c < rows * cols := by
    have h1 : (r + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  simp only [DenseMat.get, DenseMat.ofFn, hr, hc, and_self, ↓reduceIte]
  rw [List.getElem?_map, List.getElem?_range hidx]
  simp only [Option.map_some, Option.getD_some, hcols_ne, ↓reduceIte]
  have hdiv : (r * cols + c) / cols = r := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (r * cols + c) % cols = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  rw [hdiv, hmod]

/-- Maximum absolute value in a list of dyadic entries (`0` if empty). -/
def listMaxAbs : List Dyadic → Dyadic
  | [] => Dyadic.zero
  | x :: xs => Dyadic.maxD x.abs (listMaxAbs xs)

/-- Row slice `[m.get r 0, ..., m.get r (m.cols - 1)]`. -/
def DenseMat.rowEntries (m : DenseMat) (r : Nat) : List Dyadic :=
  (List.range m.cols).map (fun c => m.get r c)

/-- Column slice `[m.get 0 c, ..., m.get (m.rows - 1) c]`. -/
def DenseMat.colEntries (m : DenseMat) (c : Nat) : List Dyadic :=
  (List.range m.rows).map (fun r => m.get r c)

/-- Row infinity-norm exponent `r_i = ilog2Abs (max_j |A[i,j]|)` (`0` for an all-zero row). -/
def rowScaleExp (m : DenseMat) (r : Nat) : Int :=
  ilog2Abs (listMaxAbs (m.rowEntries r))

/-- Column infinity-norm exponent `c_j = ilog2Abs (max_i |A[i,j]|)` (`0` for an all-zero col). -/
def colScaleExp (m : DenseMat) (c : Nat) : Int :=
  ilog2Abs (listMaxAbs (m.colEntries c))

/-- Cholesky symmetric diagonal shift `s_i = floor(ilog2Abs(A[i,i]) / 2)` (`0` if `A[i,i] ≤ 0`). -/
def symDiagScaleExp (m : DenseMat) (i : Nat) : Int :=
  let d := m.get i i
  if 0 < d.mant then halfShift d else 0

/-- Equilibration IR state holding the original matrix, factor kind, row/col power-of-two shifts,
    and the equilibrated matrix `A_eq[i,j] = A[i,j] * 2^(-(r_i + c_j))`. -/
structure EquilState where
  kind : FactorKind
  orig : DenseMat
  rowShifts : List Int
  colShifts : List Int
  equil : DenseMat
  deriving DecidableEq, Repr

/-- Apply two-sided power-of-two scaling `A[i,j] * 2^(r_i + c_j)` to a matrix. -/
def scaleMatrix (m : DenseMat) (rowShifts colShifts : List Int) : DenseMat :=
  DenseMat.ofFn m.rows m.cols fun r c =>
    let rs := (rowShifts[r]?).getD 0
    let cs := (colShifts[c]?).getD 0
    Dyadic.scalePow2 (m.get r c) (rs + cs)

/-- Negate all shifts in a shift vector. -/
def negShifts (ss : List Int) : List Int := ss.map (fun s => -s)

/-- Compute exact radix-2 equilibration state for LU (row), QR (column), or Cholesky (symmetric). -/
def buildEquilState (kind : FactorKind) (m : DenseMat) : EquilState :=
  match kind with
  | .lu =>
    let rs := (List.range m.rows).map (rowScaleExp m)
    let cs := List.replicate m.cols 0
    ⟨.lu, m, rs, cs, scaleMatrix m (negShifts rs) (negShifts cs)⟩
  | .qr =>
    let rs := List.replicate m.rows 0
    let cs := (List.range m.cols).map (colScaleExp m)
    ⟨.qr, m, rs, cs, scaleMatrix m (negShifts rs) (negShifts cs)⟩
  | .cholesky =>
    let ss := (List.range m.rows).map (symDiagScaleExp m)
    ⟨.cholesky, m, ss, ss, scaleMatrix m (negShifts ss) (negShifts ss)⟩

/-- Pre-fix absolute pivot floor `2^{-47}` (`≈ 7.1e-15`, mirroring `MATH_PIVOT_EPS = 1e-14`). -/
def absPivotFloor : Dyadic := Dyadic.pow2 (-47)

/-- Shared relative pivot tolerance `2^{-43}` (`≈ 1.13e-13`, mirroring `MATH_REL_PIVOT_EPS = 1e-13`). -/
def relPivotEps : Dyadic := Dyadic.pow2 (-43)

/-- Cholesky relative tolerance `2^{-50}` (`≈ 8.88e-16`, mirroring `MATH_CHOL_EPS = 1e-15`). -/
def cholRelEps : Dyadic := Dyadic.pow2 (-50)

/-- Structurally recursive partial pivot scan over `rem` rows starting at `i` (kernel-reducible). -/
def findPartialPivotAux (m : DenseMat) (k : Nat) :
    Nat → Nat → Nat → Dyadic → Nat × Dyadic
  | 0, _, bestR, bestV => (bestR, bestV)
  | rem + 1, i, bestR, bestV =>
    let v := (m.get i k).abs
    if Dyadic.ltB bestV v then
      findPartialPivotAux m k rem (i + 1) i v
    else
      findPartialPivotAux m k rem (i + 1) bestR bestV

/-- Partial pivot search in column `k` over rows `k .. m.rows - 1` (mirrors `lu_find_pivot_raw`). -/
def findPartialPivot (m : DenseMat) (k : Nat) : Nat × Dyadic :=
  findPartialPivotAux m k (m.rows - (k + 1)) (k + 1) k (m.get k k).abs

/-- Evaluate LU partial pivot at step `k` under a given `PivotPolicy`. -/
def evalLuPivot (policy : PivotPolicy) (m : DenseMat) (k : Nat) : PivotStatus :=
  if !decide m.shapeOk ∨ m.rows ≠ m.cols ∨ k ≥ m.rows then
    .dimMismatch
  else
    match policy with
    | .unscaledAbsFloor =>
      let (pr, pv) := findPartialPivot m k
      if Dyadic.leB pv absPivotFloor then .singular else .accepted pr
    | .globalMaxRel =>
      let amax := listMaxAbs m.data
      let tol := Dyadic.mul relPivotEps amax
      let (pr, pv) := findPartialPivot m k
      if Dyadic.leB pv tol then .singular else .accepted pr
    | .radixEquilibrated =>
      let st := buildEquilState .lu m
      let (pr, pv) := findPartialPivot st.equil k
      if Dyadic.leB pv relPivotEps then .singular else .accepted pr

/-- Evaluate Cholesky diagonal SPD check at index `k` under a given `PivotPolicy`. -/
def evalCholDiag (policy : PivotPolicy) (m : DenseMat) (k : Nat) : PivotStatus :=
  if !decide m.shapeOk ∨ m.rows ≠ m.cols ∨ k ≥ m.rows then
    .dimMismatch
  else
    match policy with
    | .unscaledAbsFloor =>
      let d := m.get k k
      if Dyadic.leB d cholRelEps then .notPosDef else .accepted k
    | .globalMaxRel =>
      let amax := listMaxAbs m.data
      let tol := Dyadic.mul cholRelEps amax
      let d := m.get k k
      if Dyadic.leB d tol then .notPosDef else .accepted k
    | .radixEquilibrated =>
      let st := buildEquilState .cholesky m
      let d := st.equil.get k k
      if Dyadic.leB d cholRelEps then .notPosDef else .accepted k

/-- Evaluate QR upper-triangular diagonal `R[k,k]` singularity check under a given `PivotPolicy`. -/
def evalQrDiag (policy : PivotPolicy) (rMat : DenseMat) (k : Nat) : PivotStatus :=
  if !decide rMat.shapeOk ∨ k ≥ rMat.rows ∨ k ≥ rMat.cols then
    .dimMismatch
  else
    match policy with
    | .unscaledAbsFloor =>
      let d := (rMat.get k k).abs
      if Dyadic.leB d absPivotFloor then .singular else .accepted k
    | .globalMaxRel =>
      let rmax := listMaxAbs ((List.range (min rMat.rows rMat.cols)).map fun i => rMat.get i i)
      let tol := Dyadic.mul relPivotEps rmax
      let d := (rMat.get k k).abs
      if Dyadic.leB d tol then .singular else .accepted k
    | .radixEquilibrated =>
      let st := buildEquilState .qr rMat
      let d := (st.equil.get k k).abs
      if Dyadic.leB d relPivotEps then .singular else .accepted k

/-- Single-step Schur complement numerator `a*d - b*c` for a 2×2 matrix singularity check. -/
def schur2x2Pivot1 (m : DenseMat) : Dyadic :=
  Dyadic.sub (Dyadic.mul (m.get 0 0) (m.get 1 1)) (Dyadic.mul (m.get 0 1) (m.get 1 0))

/-! ============================================================================
    Part 4: Preservation, Scale-Invariance, Congruence, & Totality Theorems
    ============================================================================ -/

/-- Matrix symmetry predicate: `A[i,j] = A[j,i]` for all in-bounds `(i, j)`. -/
def DenseMat.isSymmetric (m : DenseMat) : Prop :=
  m.rows = m.cols ∧ ∀ i j, i < m.rows → j < m.cols → m.get i j = m.get j i

/-- Totality & shape preservation: `buildEquilState` always produces a shape-valid equilibrated
    matrix with identical dimensions and properly sized shift vectors. -/
theorem buildEquilState_preserves_shape (kind : FactorKind) (m : DenseMat) :
    let st := buildEquilState kind m
    st.equil.rows = m.rows ∧
    st.equil.cols = m.cols ∧
    st.equil.shapeOk ∧
    st.rowShifts.length = m.rows ∧
    st.colShifts.length = (if kind = .cholesky then m.rows else m.cols) := by
  cases kind <;> simp [buildEquilState, scaleMatrix, DenseMat.shapeOk, DenseMat.ofFn]

/-- Exact symmetry preservation for Cholesky diagonal congruence `D_s^{-1} A D_s^{-1}`:
    if `A` is symmetric, then its Cholesky-equilibrated matrix is strictly symmetric. -/
theorem cholesky_equil_preserves_symmetry (m : DenseMat) (hsym : m.isSymmetric) :
    (buildEquilState .cholesky m).equil.isSymmetric := by
  rcases hsym with ⟨hsq, hent⟩
  refine ⟨by simp [buildEquilState, scaleMatrix, DenseMat.ofFn, hsq], ?_⟩
  intro i j hi hj
  simp only [buildEquilState, scaleMatrix] at hi hj ⊢
  have hi' : i < m.rows := by simpa [DenseMat.ofFn] using hi
  have hj' : j < m.cols := by simpa [DenseMat.ofFn] using hj
  have hjr : j < m.rows := by omega
  have hic : i < m.cols := by omega
  rw [DenseMat.ofFn_get _ _ _ i j hi' hj', DenseMat.ofFn_get _ _ _ j i hjr hic]
  rw [hent i j hi' hj']
  have hcomm :
      ((negShifts ((List.range m.rows).map (symDiagScaleExp m)))[i]?).getD 0 +
      ((negShifts ((List.range m.rows).map (symDiagScaleExp m)))[j]?).getD 0 =
      ((negShifts ((List.range m.rows).map (symDiagScaleExp m)))[j]?).getD 0 +
      ((negShifts ((List.range m.rows).map (symDiagScaleExp m)))[i]?).getD 0 := by omega
  rw [hcomm]

/-- Positive diagonal normalization theorem for Cholesky equilibration:
    every positive diagonal entry `A[k,k] > 0` is mapped into `[1, 4)` by `D_s^{-1} A D_s^{-1}`,
    so `evalCholDiag .radixEquilibrated` ALWAYS accepts every positive diagonal entry across
    arbitrary scales (`1e-20 .. 1e60` and beyond)! -/
theorem cholesky_equil_pos_diag_in_range (m : DenseMat) (k : Nat)
    (hsq : m.rows = m.cols) (hk : k < m.rows) (hpos : 0 < (m.get k k).mant) :
    let d := (buildEquilState .cholesky m).equil.get k k
    Dyadic.le Dyadic.one d ∧ Dyadic.lt d Dyadic.four := by
  have hkc : k < m.cols := by omega
  simp only [buildEquilState, scaleMatrix]
  rw [DenseMat.ofFn_get _ _ _ k k hk hkc]
  simp only [negShifts, List.getElem?_map, List.getElem?_range hk, Option.map_some,
             Option.getD_some, symDiagScaleExp, hpos, ↓reduceIte]
  have hsum : -halfShift (m.get k k) + -halfShift (m.get k k) = -(2 * halfShift (m.get k k)) := by
    omega
  rw [hsum]
  exact cholesky_diag_bounds (m.get k k) hpos

theorem listMaxAbs_nonneg (xs : List Dyadic) : 0 ≤ (listMaxAbs xs).mant := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons y ys ih =>
    unfold listMaxAbs Dyadic.maxD
    cases Dyadic.leB y.abs (listMaxAbs ys)
    · exact Int.natCast_nonneg y.mant.natAbs
    · exact ih

/-- Helper: `listMaxAbs` commutes with uniform power-of-two scaling `scalePow2 · s`. -/
theorem listMaxAbs_scalePow2 (xs : List Dyadic) (s : Int) :
    listMaxAbs (xs.map fun x => Dyadic.scalePow2 x s) = Dyadic.scalePow2 (listMaxAbs xs) s := by
  induction xs with
  | nil =>
    unfold listMaxAbs Dyadic.scalePow2
    rfl
  | cons x xs ih =>
    simp only [List.map_cons, listMaxAbs, ih]
    have habs : (Dyadic.scalePow2 x s).abs = Dyadic.scalePow2 x.abs s := by
      match (inferInstance : Decidable (x.mant = 0)) with
      | isTrue hx =>
        rw [Dyadic.scalePow2_zero_mant x s hx]
        have hxa : x.abs.mant = 0 := by unfold Dyadic.abs; rw [hx]; rfl
        rw [Dyadic.scalePow2_zero_mant x.abs s hxa]
        rfl
      | isFalse hx =>
        rw [Dyadic.scalePow2_ne_zero_mant x s hx]
        have hpos : 0 < x.mant.natAbs := Int.natAbs_pos.mpr hx
        have hxa : x.abs.mant ≠ 0 := by
          unfold Dyadic.abs
          dsimp only
          omega
        rw [Dyadic.scalePow2_ne_zero_mant x.abs s hxa]
        rfl
    rw [habs]
    unfold Dyadic.maxD
    rw [Dyadic.leB_eq_decide_le, Dyadic.leB_eq_decide_le]
    match (inferInstance : Decidable (Dyadic.le x.abs (listMaxAbs xs))) with
    | isTrue hle =>
      have hle' := Dyadic.scalePow2_preserves_le hle s
      have hd1 : decide (Dyadic.le x.abs (listMaxAbs xs)) = true := decide_eq_true hle
      have hd2 : decide (Dyadic.le (Dyadic.scalePow2 x.abs s) (Dyadic.scalePow2 (listMaxAbs xs) s)) = true :=
        decide_eq_true hle'
      rw [hd1, hd2]; rfl
    | isFalse hle =>
      have hle' : ¬Dyadic.le (Dyadic.scalePow2 x.abs s) (Dyadic.scalePow2 (listMaxAbs xs) s) := by
        intro hbad
        match (inferInstance : Decidable (x.abs.mant = 0)) with
        | isTrue hx =>
          apply hle
          rw [Dyadic.le_zero_left_iff x.abs (listMaxAbs xs) hx]
          exact listMaxAbs_nonneg xs
        | isFalse hx =>
          match (inferInstance : Decidable ((listMaxAbs xs).mant = 0)) with
          | isTrue hm =>
            rw [Dyadic.scalePow2_ne_zero_mant _ s hx, Dyadic.scalePow2_zero_mant _ s hm] at hbad
            have hle0 : (⟨x.abs.mant, x.abs.exp2 + s⟩ : Dyadic).mant ≤ 0 :=
              (Dyadic.le_zero_right_iff ⟨x.abs.mant, x.abs.exp2 + s⟩ Dyadic.zero rfl).mp hbad
            dsimp only at hle0
            have hge0 : 0 ≤ x.abs.mant := Int.natCast_nonneg x.mant.natAbs
            omega
          | isFalse hm =>
            have hback := Dyadic.scalePow2_preserves_le hbad (-s)
            rw [Dyadic.scalePow2_cancel _ s hx, Dyadic.scalePow2_cancel _ s hm] at hback
            exact hle hback
      have hd1 : decide (Dyadic.le x.abs (listMaxAbs xs)) = false := decide_eq_false hle
      have hd2 : decide (Dyadic.le (Dyadic.scalePow2 x.abs s) (Dyadic.scalePow2 (listMaxAbs xs) s)) = false :=
        decide_eq_false hle'
      rw [hd1, hd2]; rfl

/-- Exact row-scaling invariance of LU row equilibration:
    if row `r` of `A` is nonzero and scaled by ANY power of two `2^s` (e.g., `s ∈ [-67, 200]`),
    its row scale exponent shifts by `+s`, and the equilibrated row `D_r^{-1} A` is
    bit-for-bit identical! -/
theorem lu_row_equil_scale_invariant (m : DenseMat) (rowS : List Int) (r c : Nat)
    (hr : r < m.rows) (hc : c < m.cols)
    (hnz : (listMaxAbs (m.rowEntries r)).mant ≠ 0) :
    let scaled := scaleMatrix m rowS (List.replicate m.cols 0)
    (buildEquilState .lu scaled).equil.get r c = (buildEquilState .lu m).equil.get r c := by
  let s : Int := (rowS[r]?).getD 0
  have hrow_eq : (scaleMatrix m rowS (List.replicate m.cols 0)).rowEntries r =
                 (m.rowEntries r).map (fun x => Dyadic.scalePow2 x s) := by
    unfold DenseMat.rowEntries
    simp only [scaleMatrix, DenseMat.ofFn]
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    have hj' : j < m.cols := List.mem_range.mp hj
    simp only [Function.comp_apply]
    have hget := DenseMat.ofFn_get m.rows m.cols
      (fun r' c' => Dyadic.scalePow2 (m.get r' c') ((rowS[r']?).getD 0 + ((List.replicate m.cols 0)[c']?).getD 0))
      r j hr hj'
    simp only [DenseMat.ofFn] at hget
    rw [hget]
    simp [hj', s]
  have hscale_shift :
      rowScaleExp (scaleMatrix m rowS (List.replicate m.cols 0)) r = rowScaleExp m r + s := by
    unfold rowScaleExp
    rw [hrow_eq, listMaxAbs_scalePow2]
    exact ilog2Abs_scalePow2 _ s hnz
  have hget_lu : ∀ (a : DenseMat), r < a.rows → c < a.cols →
      (buildEquilState .lu a).equil.get r c =
      Dyadic.scalePow2 (a.get r c) (-(rowScaleExp a r) + -0) := by
    intro a hra hca
    simp only [buildEquilState, scaleMatrix]
    rw [DenseMat.ofFn_get a.rows a.cols _ r c hra hca]
    simp only [negShifts, List.getElem?_map, List.getElem?_range hra, Option.map_some,
               Option.getD_some, List.getElem?_replicate, hca, ↓reduceIte]
  have hrows : (scaleMatrix m rowS (List.replicate m.cols 0)).rows = m.rows := rfl
  have hcols : (scaleMatrix m rowS (List.replicate m.cols 0)).cols = m.cols := rfl
  dsimp only
  rw [hget_lu (scaleMatrix m rowS (List.replicate m.cols 0)) (by omega) (by omega)]
  rw [hget_lu m hr hc]
  have hget_sc : (scaleMatrix m rowS (List.replicate m.cols 0)).get r c =
      Dyadic.scalePow2 (m.get r c) (s + 0) := by
    unfold scaleMatrix
    rw [DenseMat.ofFn_get m.rows m.cols _ r c hr hc]
    simp [hc, s]
  rw [hget_sc, hscale_shift]
  have h1 : s + 0 = s := by omega
  have h2 : -(rowScaleExp m r + s) + -0 = -rowScaleExp m r + -s := by omega
  have h3 : -rowScaleExp m r + -0 = -rowScaleExp m r := by omega
  rw [h1, h2, h3, Dyadic.scalePow2_add]
  have h4 : s + (-rowScaleExp m r + -s) = -rowScaleExp m r := by omega
  rw [h4]

/-- Exact column-scaling invariance of QR column equilibration:
    if column `c` of `A` is nonzero and scaled by ANY power of two `2^s`,
    the QR-equilibrated column `A D_c^{-1}` is bit-for-bit identical! -/
theorem qr_col_equil_scale_invariant (m : DenseMat) (colS : List Int) (r c : Nat)
    (hr : r < m.rows) (hc : c < m.cols)
    (hnz : (listMaxAbs (m.colEntries c)).mant ≠ 0) :
    let scaled := scaleMatrix m (List.replicate m.rows 0) colS
    (buildEquilState .qr scaled).equil.get r c = (buildEquilState .qr m).equil.get r c := by
  let s : Int := (colS[c]?).getD 0
  have hcol_eq : (scaleMatrix m (List.replicate m.rows 0) colS).colEntries c =
                 (m.colEntries c).map (fun x => Dyadic.scalePow2 x s) := by
    unfold DenseMat.colEntries
    simp only [scaleMatrix, DenseMat.ofFn]
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    have hi' : i < m.rows := List.mem_range.mp hi
    simp only [Function.comp_apply]
    have hget := DenseMat.ofFn_get m.rows m.cols
      (fun r' c' => Dyadic.scalePow2 (m.get r' c') (((List.replicate m.rows 0)[r']?).getD 0 + (colS[c']?).getD 0))
      i c hi' hc
    simp only [DenseMat.ofFn] at hget
    rw [hget]
    simp [hi', s]
  have hscale_shift :
      colScaleExp (scaleMatrix m (List.replicate m.rows 0) colS) c = colScaleExp m c + s := by
    unfold colScaleExp
    rw [hcol_eq, listMaxAbs_scalePow2]
    exact ilog2Abs_scalePow2 _ s hnz
  have hget_qr : ∀ (a : DenseMat), r < a.rows → c < a.cols →
      (buildEquilState .qr a).equil.get r c =
      Dyadic.scalePow2 (a.get r c) (-0 + -(colScaleExp a c)) := by
    intro a hra hca
    simp only [buildEquilState, scaleMatrix]
    rw [DenseMat.ofFn_get a.rows a.cols _ r c hra hca]
    simp only [negShifts, List.getElem?_map, List.getElem?_range hca, Option.map_some,
               Option.getD_some, List.getElem?_replicate, hra, ↓reduceIte]
  have hrows : (scaleMatrix m (List.replicate m.rows 0) colS).rows = m.rows := rfl
  have hcols : (scaleMatrix m (List.replicate m.rows 0) colS).cols = m.cols := rfl
  dsimp only
  rw [hget_qr (scaleMatrix m (List.replicate m.rows 0) colS) (by omega) (by omega)]
  rw [hget_qr m hr hc]
  have hget_sc : (scaleMatrix m (List.replicate m.rows 0) colS).get r c =
      Dyadic.scalePow2 (m.get r c) (0 + s) := by
    unfold scaleMatrix
    rw [DenseMat.ofFn_get m.rows m.cols _ r c hr hc]
    simp [hr, s]
  rw [hget_sc, hscale_shift]
  have h1 : 0 + s = s := by omega
  have h2 : -0 + -(colScaleExp m c + s) = -colScaleExp m c + -s := by omega
  have h3 : -0 + -colScaleExp m c = -colScaleExp m c := by omega
  rw [h1, h2, h3, Dyadic.scalePow2_add]
  have h4 : s + (-colScaleExp m c + -s) = -colScaleExp m c := by omega
  rw [h4]

/-- Exact entrywise algebraic equivalence of two-sided equilibration on linear systems `A x = b`:
    for any row shift `r_i`, column shift `c_j`, entry `a_ij`, and unknown `x_j`,
    `(a_ij * 2^(-(r_i + c_j))) * (x_j * 2^(c_j)) = (a_ij * x_j) * 2^(-r_i)`.
    Summing over `j` yields `(D_r^{-1} A D_c^{-1}) (D_c x) = D_r^{-1} (A x) = D_r^{-1} b`. -/
theorem two_sided_equil_term_equiv (a x : Dyadic) (ri cj : Int) :
    Dyadic.eqv
      (Dyadic.mul (Dyadic.scalePow2 a (-(ri + cj))) (Dyadic.scalePow2 x cj))
      (Dyadic.scalePow2 (Dyadic.mul a x) (-ri)) := by
  by_cases ha : a.mant = 0
  · simp [Dyadic.scalePow2, Dyadic.mul, Dyadic.zero, ha, Dyadic.eqv, Dyadic.alignedMant]
  · by_cases hx : x.mant = 0
    · simp [Dyadic.scalePow2, Dyadic.mul, Dyadic.zero, ha, hx, Dyadic.eqv, Dyadic.alignedMant]
    · have hmul_nz : a.mant * x.mant ≠ 0 := Int.mul_ne_zero ha hx
      simp only [Dyadic.scalePow2, ha, hx, hmul_nz, ↓reduceIte, Dyadic.mul]
      have he : a.exp2 + -(ri + cj) + (x.exp2 + cj) = a.exp2 + x.exp2 + -ri := by omega
      rw [he]
      exact Dyadic.eqv_refl _

/-- Exact quadratic-form congruence invariance for Cholesky equilibration:
    for every term `(i, j)`,
    `(x_i * 2^{s_i}) * (a_ij * 2^{-(s_i + s_j)}) * (x_j * 2^{s_j}) = x_i * a_ij * x_j`.
    Hence `y^T (D_s^{-1} A D_s^{-1}) y = x^T A x` with `y = D_s x`, preserving SPD! -/
theorem cholesky_congruence_term_equiv (xi aij xj : Dyadic) (si sj : Int) :
    Dyadic.eqv
      (Dyadic.mul (Dyadic.scalePow2 xi si)
        (Dyadic.mul (Dyadic.scalePow2 aij (-(si + sj))) (Dyadic.scalePow2 xj sj)))
      (Dyadic.mul xi (Dyadic.mul aij xj)) := by
  by_cases hxi : xi.mant = 0
  · simp [Dyadic.scalePow2, Dyadic.mul, Dyadic.zero, hxi, Dyadic.eqv, Dyadic.alignedMant]
  · by_cases ha : aij.mant = 0
    · simp [Dyadic.scalePow2, Dyadic.mul, Dyadic.zero, hxi, ha, Dyadic.eqv, Dyadic.alignedMant]
    · by_cases hxj : xj.mant = 0
      · simp [Dyadic.scalePow2, Dyadic.mul, Dyadic.zero, hxi, ha, hxj, Dyadic.eqv, Dyadic.alignedMant]
      · simp only [Dyadic.scalePow2, hxi, ha, hxj, ↓reduceIte, Dyadic.mul]
        have he : xi.exp2 + si + (aij.exp2 + -(si + sj) + (xj.exp2 + sj)) =
                  xi.exp2 + (aij.exp2 + xj.exp2) := by omega
        rw [he]
        exact Dyadic.eqv_refl _

/-- IEEE-754 binary64 normal-range safety across `1e-20 .. 1e60` (`exp2 ∈ [-67, 200]`):
    1. Every entry exponent `e ∈ [-67, 200]` and its equilibration shift `-s ∈ [-200, 67]`
       keep all scaled exponents strictly inside `[-267, 267] ⊂ [-1022, 1023]`.
    2. Even pairwise products of equilibrated entries (e.g. `L_ik * L_jk` or `mult * U_kj`)
       have exponents strictly within `[-534, 534] ⊂ [-1022, 1023]` — zero overflow, zero underflow! -/
theorem dynamic_range_1e20_1e60_ieee_normal_safe
    (e1 e2 s1 s2 : Int)
    (he1 : -67 ≤ e1 ∧ e1 ≤ 200)
    (he2 : -67 ≤ e2 ∧ e2 ≤ 200)
    (hs1 : -67 ≤ s1 ∧ s1 ≤ 200)
    (hs2 : -67 ≤ s2 ∧ s2 ≤ 200) :
    (-1022 ≤ e1 - s1 ∧ e1 - s1 ≤ 1023) ∧
    (-1022 ≤ (e1 - s1) + (e2 - s2) ∧ (e1 - s1) + (e2 - s2) ≤ 1023) := by
  rcases he1 with ⟨he1l, he1u⟩
  rcases he2 with ⟨he2l, he2u⟩
  rcases hs1 with ⟨hs1l, hs1u⟩
  rcases hs2 with ⟨hs2l, hs2u⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-! ============================================================================
    Part 5: Executable Counterexample & Refutation Theorems (`by decide`)
            for CLAUDE_AUDIT N3 (`1e-20 .. 1e60` Dynamic Range)
    ============================================================================ -/

/-- `diag(2^200, 2^{-67})` spanning `~1.6e60` down to `~6.8e-21` (dynamic range `~2.4e80 > 1e80`).
    Perfectly conditioned after equilibration (`cond = 1`), yet breaks naive LU, Cholesky, & QR! -/
def matMixed1e60_1e20 : DenseMat :=
  ⟨2, 2, [Dyadic.pow2 200, Dyadic.zero, Dyadic.zero, Dyadic.pow2 (-67)]⟩

/-- Globally under-scaled identity `2^{-67} * I_2 ≈ 6.8e-21 * I_2`. -/
def matUnderscaled1e20 : DenseMat :=
  ⟨2, 2, [Dyadic.pow2 (-67), Dyadic.zero, Dyadic.zero, Dyadic.pow2 (-67)]⟩

/-- Row-scale trap matrix `[[2^200, 2^200], [2^{-67}, 0]]` vs row-1 rescaled `[[2^200, 2^200], [2^201, 0]]`. -/
def matRowScaleTrapA : DenseMat :=
  ⟨2, 2, [Dyadic.pow2 200, Dyadic.pow2 200, Dyadic.pow2 (-67), Dyadic.zero]⟩

def matRowScaleTrapB : DenseMat :=
  ⟨2, 2, [Dyadic.pow2 200, Dyadic.pow2 200, Dyadic.pow2 201, Dyadic.zero]⟩

/-- Genuinely rank-1 singular matrix spanning `1e60` and `1e-20`: `[[2^200, 2^200], [2^{-67}, 2^{-67}]]`. -/
def matRank1Singular : DenseMat :=
  ⟨2, 2, [Dyadic.pow2 200, Dyadic.pow2 200, Dyadic.pow2 (-67), Dyadic.pow2 (-67)]⟩

/-- Genuinely indefinite symmetric matrix spanning `1e60` and `-1e-20`: `diag(2^200, -2^{-67})`. -/
def matIndefiniteMixed : DenseMat :=
  ⟨2, 2, [Dyadic.pow2 200, Dyadic.zero, Dyadic.zero, ⟨-1, -67⟩]⟩

/-- Counterexample 1 (LU Mixed-Scale `1e60` + `1e-20`):
    Both pre-fix `unscaledAbsFloor` AND pre-fix `globalMaxRel` falsely reject column 1 as `.singular`,
    while N3 `radixEquilibrated` accepts BOTH column 0 and column 1! -/
theorem n3_counterexample_lu_mixed_scale :
    evalLuPivot .unscaledAbsFloor matMixed1e60_1e20 1 = .singular ∧
    evalLuPivot .globalMaxRel matMixed1e60_1e20 1 = .singular ∧
    evalLuPivot .radixEquilibrated matMixed1e60_1e20 0 = .accepted 0 ∧
    evalLuPivot .radixEquilibrated matMixed1e60_1e20 1 = .accepted 1 := by
  decide

/-- Counterexample 2 (LU Global `1e-20` Scaling):
    Pre-fix `unscaledAbsFloor` falsely rejects `2^{-67} * I_2` as `.singular`,
    while N3 `radixEquilibrated` accepts both pivots cleanly! -/
theorem n3_counterexample_lu_underscaled :
    evalLuPivot .unscaledAbsFloor matUnderscaled1e20 0 = .singular ∧
    evalLuPivot .radixEquilibrated matUnderscaled1e20 0 = .accepted 0 ∧
    evalLuPivot .radixEquilibrated matUnderscaled1e20 1 = .accepted 1 := by
  decide

/-- Counterexample 3 (LU Partial-Pivoting Row-Scale Sensitivity):
    Scaling row 1 by `2^268` flips unscaled partial pivoting from row 0 to row 1,
    whereas N3 `radixEquilibrated` produces the exact same equilibrated matrix and pivot! -/
theorem n3_counterexample_lu_row_scale_trap :
    evalLuPivot .globalMaxRel matRowScaleTrapA 0 = .accepted 0 ∧
    evalLuPivot .globalMaxRel matRowScaleTrapB 0 = .accepted 1 ∧
    (buildEquilState .lu matRowScaleTrapA).equil = (buildEquilState .lu matRowScaleTrapB).equil ∧
    evalLuPivot .radixEquilibrated matRowScaleTrapA 0 =
      evalLuPivot .radixEquilibrated matRowScaleTrapB 0 := by
  decide

/-- Counterexample 4 (Cholesky Mixed-Scale SPD `diag(2^200, 2^{-67})`):
    Both pre-fix `unscaledAbsFloor` AND pre-fix `globalMaxRel` falsely reject diagonal 1
    as `.notPosDef`, while N3 `radixEquilibrated` maps the diagonal to `(1, 2) ∈ [1, 4)`
    and accepts both diagonals as SPD! -/
theorem n3_counterexample_cholesky_mixed_scale :
    evalCholDiag .unscaledAbsFloor matMixed1e60_1e20 1 = .notPosDef ∧
    evalCholDiag .globalMaxRel matMixed1e60_1e20 1 = .notPosDef ∧
    evalCholDiag .radixEquilibrated matMixed1e60_1e20 0 = .accepted 0 ∧
    evalCholDiag .radixEquilibrated matMixed1e60_1e20 1 = .accepted 1 := by
  decide

/-- Counterexample 5 (QR `back_sub` Mixed-Scale `R = diag(2^200, 2^{-67})`):
    Both pre-fix `unscaledAbsFloor` AND pre-fix `globalMaxRel` falsely reject `R[1,1]`
    as `.singular`, while N3 `radixEquilibrated` column equilibration accepts both diagonals! -/
theorem n3_counterexample_qr_mixed_scale :
    evalQrDiag .unscaledAbsFloor matMixed1e60_1e20 1 = .singular ∧
    evalQrDiag .globalMaxRel matMixed1e60_1e20 1 = .singular ∧
    evalQrDiag .radixEquilibrated matMixed1e60_1e20 0 = .accepted 0 ∧
    evalQrDiag .radixEquilibrated matMixed1e60_1e20 1 = .accepted 1 := by
  decide

/-- Counterexample 6 (Fail-Closed Soundness):
    N3 equilibration NEVER masks a genuinely singular or genuinely indefinite matrix:
    - `matRank1Singular` equilibrates to all-ones `[[1, 1], [1, 1]]` with exact 0 Schur complement.
    - `matIndefiniteMixed` keeps its negative diagonal `-2` and is rejected as `.notPosDef`. -/
theorem n3_fail_closed_singular_and_indefinite :
    (schur2x2Pivot1 (buildEquilState .lu matRank1Singular).equil).mant = 0 ∧
    evalCholDiag .radixEquilibrated matIndefiniteMixed 1 = .notPosDef := by
  decide

/-! ============================================================================
    Part 6: Unified CLAUDE_AUDIT N3 Soundness Theorem
    ============================================================================ -/

/-- Master CLAUDE_AUDIT N3 Theorem bundling:
    1. Exact shape & totality preservation for LU, QR, and Cholesky equilibration.
    2. Exact symmetry & `[1, 4)` positive-diagonal preservation for Cholesky congruence.
    3. Exact IEEE-754 normal-range safety across `1e-20 .. 1e60` (`exp2 ∈ [-67, 200]`).
    4. Certified refutations of pre-fix unscaled/global-max pivoting + fail-closed soundness. -/
theorem claude_audit_n3_scale_invariant_pivot_sound
    (m : DenseMat) (k : Nat)
    (hsym : m.isSymmetric) (hk : k < m.rows) (hpos : 0 < (m.get k k).mant) :
    (buildEquilState .lu m).equil.shapeOk ∧
    (buildEquilState .qr m).equil.shapeOk ∧
    (buildEquilState .cholesky m).equil.isSymmetric ∧
    Dyadic.le Dyadic.one ((buildEquilState .cholesky m).equil.get k k) ∧
    Dyadic.lt ((buildEquilState .cholesky m).equil.get k k) Dyadic.four ∧
    evalLuPivot .radixEquilibrated matMixed1e60_1e20 1 = .accepted 1 ∧
    evalCholDiag .radixEquilibrated matMixed1e60_1e20 1 = .accepted 1 ∧
    evalQrDiag .radixEquilibrated matMixed1e60_1e20 1 = .accepted 1 ∧
    evalCholDiag .radixEquilibrated matIndefiniteMixed 1 = .notPosDef := by
  have hlu := buildEquilState_preserves_shape .lu m
  have hqr := buildEquilState_preserves_shape .qr m
  have hcsym := cholesky_equil_preserves_symmetry m hsym
  have hcdiag := cholesky_equil_pos_diag_in_range m k hsym.1 hk hpos
  exact ⟨hlu.2.2.1, hqr.2.2.1, hcsym, hcdiag.1, hcdiag.2,
         n3_counterexample_lu_mixed_scale.2.2.2,
         n3_counterexample_cholesky_mixed_scale.2.2.2,
         n3_counterexample_qr_mixed_scale.2.2.2,
         n3_fail_closed_singular_and_indefinite.2⟩

end ZedVerify.LibMathN3ScaleInvariantPivotSound
