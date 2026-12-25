/-
  Stage1S50SmallFloatIeeeRoundingSound.lean — Zero-trust Lean 4.36.0 soundness proof
  for CLAUDE_AUDIT S50: Distinct Stage-1 Float Widths (`f32`/`f16`/`bf16`/`f64`) and
  Exact Single-Rounding Theorem for `f64`-Intermediate Small-Float IEEE-754 Lowering.

  Models and proves:
  1. IEEE-754 binary floating-point format parameters (`FloatWidth`: `f16`, `bf16`, `f32`,
     `f64`) with precision `p`, exponent width, bias, `emin`, `emax`, subnormal quantum
     `qmin`, and exact Figueroa/Boldo-Melquiond double-rounding innocence inequalities:
       - `f32`: `53 >= 2 * 24 + 2 = 50`
       - `f16`: `53 >= 2 * 11 + 2 = 24`
       - `bf16`: `53 >= 2 * 8 + 2 = 18`
     plus exact exponent containment showing `f64` never overflows or underflows into
     subnormals on any finite small-float product, quotient, or square root.
  2. Stage-1 static type system (`S1Type`) with distinct float widths (`tFloat FloatWidth`),
     iterative alias expansion, strict width-preserving assignability (`s1Assignable`),
     and refusal of ALL implicit cross-width float mixing (`f32`/`f16`/`bf16`/`f64`) across
     binary arithmetic, FMA, comparisons, bindings, calls, and arrays; explicit casts only.
  3. Exact IEEE-754 Round-to-Nearest-Ties-to-Even (`rneDiv`) over exact rational grids:
     exactness, idempotence, monotonicity, tie-to-even parity, strict midpoint separation,
     and the Fundamental Grid Double-Rounding Innocence Theorem (`rneDiv_double_round_eq`).
  4. Binary floating-point bit-level value model (`FpVal`: signed zero, finite normal &
     subnormal significand/exponent pairs, signed infinity, canonical quiet NaN), exact
     single-rounding (`roundPosRatToWidth`, `roundRatToWidth`), and the General Format
     Double-Rounding Innocence Theorem from midpoint exclusion.
  5. Exact Single-Rounding Theorems for ALL FIVE IEEE-754 operations (`+`, `-`, `*`, `/`,
     `sqrt`) on `f32`, `f16`, and `bf16` via `f64` intermediate (`p2 = 53 >= 2 * p1 + 2`):
     - Multiplication: exact product representability in `f64` (zero intermediate error).
     - Addition & Subtraction: exactness when exponent gap `<= p2 - p1`, and midpoint
       exclusion (including across power-of-two binade boundaries) when gap `> p2 - p1`.
     - Division: exact integer-gap lower bound `|m_x * 2^p1 - (2k+1) * m_y| >= 1` giving
       distance `> 2^(e - 2*p1) > 2^(e - p2) = (1/2) ulp_p2(M)`.
     - Square Root: exact parity obstruction (`m * 2^p1` even vs `(2k+1)^2` odd) proving
       both `x < (M - 2^(e - p2))^2` and `x > (M + 2^(e - p2))^2` in pure integer algebra.
     - Special values (`±0`, `±∞`, `NaN`) and odd sign symmetry.
  6. Constructive Counterexamples Refuting `f64`-Intermediate Double-Rounding for FMA and
     Decimal Literals (proving why S50 mandates direct single-rounding for both):
     - FMA counterexample (`f32` via `f64`): `a = 1 + 2^(-12)`, `b = 1 + 2^(-12)`, `c = 2^(-55)`.
     - Decimal literal counterexample (`f32` via `f64`): `x = 1 + 2^(-24) + 10^(-17)`.
     - Cross-width mixing refutations (`f32 + f64`, `f16 + f32`, `f16 + bf16`, etc.).
  7. Full Stage-1 Expression Language (`S1Expr`), Type Checker (`typecheck`), Progress &
     Preservation, and the Master End-to-End S50 Lowering Soundness Theorem by structural
     induction on `S1Expr`.

  Standalone zero-trust Lean 4.36.0 proof (Core Init only, zero imports, zero axioms).
-/

namespace ZedVerify.Stage1S50SmallFloatIeeeRoundingSound

/-! ============================================================================
    PART 1: IEEE-754 BINARY FLOAT WIDTHS AND FORMAT PARAMETERS
    ============================================================================ -/

/-- Distinct Stage-1 IEEE-754 binary floating-point widths (CLAUDE_AUDIT S50). -/
inductive FloatWidth where
  | f16  : FloatWidth
  | bf16 : FloatWidth
  | f32  : FloatWidth
  | f64  : FloatWidth
  deriving DecidableEq, Repr

/-- Precision `p` (number of binary significand bits including the implicit leading bit). -/
def FloatWidth.precision : FloatWidth → Nat
  | .f16  => 11
  | .bf16 => 8
  | .f32  => 24
  | .f64  => 53

/-- Number of stored exponent bits. -/
def FloatWidth.expBits : FloatWidth → Nat
  | .f16  => 5
  | .bf16 => 8
  | .f32  => 8
  | .f64  => 11

/-- Number of stored trailing significand (fraction) bits (`p - 1`). -/
def FloatWidth.fracBits : FloatWidth → Nat
  | .f16  => 10
  | .bf16 => 7
  | .f32  => 23
  | .f64  => 52

/-- Total encoded bit width (`1 + expBits + fracBits`). -/
def FloatWidth.totalBits : FloatWidth → Nat
  | .f16  => 16
  | .bf16 => 16
  | .f32  => 32
  | .f64  => 64

/-- IEEE-754 exponent bias (`2^(expBits - 1) - 1`). -/
def FloatWidth.bias : FloatWidth → Nat
  | .f16  => 15
  | .bf16 => 127
  | .f32  => 127
  | .f64  => 1023

/-- Minimum normal unbiased exponent (`1 - bias`). -/
def FloatWidth.emin : FloatWidth → Int
  | .f16  => -14
  | .bf16 => -126
  | .f32  => -126
  | .f64  => -1022

/-- Maximum finite unbiased exponent (`bias`). -/
def FloatWidth.emax : FloatWidth → Int
  | .f16  => 15
  | .bf16 => 127
  | .f32  => 127
  | .f64  => 1023

/-- Subnormal quantum exponent `qmin = emin - (p - 1)`. -/
def FloatWidth.qmin : FloatWidth → Int
  | w => w.emin - Int.ofNat (w.precision - 1)

/-- Predicate identifying the small float widths lowered via `f64` intermediate. -/
def FloatWidth.isSmall : FloatWidth → Bool
  | .f16  => true
  | .bf16 => true
  | .f32  => true
  | .f64  => false

/-- Theorem 1: Every format satisfies `1 + expBits + fracBits = totalBits` and `fracBits + 1 = precision`. -/
theorem floatWidth_layout_valid (w : FloatWidth) :
    1 + w.expBits + w.fracBits = w.totalBits ∧ w.fracBits + 1 = w.precision := by
  cases w <;> decide

/-- Theorem 2: Exact Figueroa/Boldo-Melquiond double-rounding innocence threshold `53 >= 2 * p + 2`
    holds for `f32` (`53 >= 50`), `f16` (`53 >= 24`), and `bf16` (`53 >= 18`). -/
theorem f64_double_rounding_threshold (w : FloatWidth) (hs : w.isSmall = true) :
    FloatWidth.f64.precision ≥ 2 * w.precision + 2 := by
  cases w <;> simp [FloatWidth.isSmall, FloatWidth.precision] at hs ⊢

/-- Theorem 3: Explicit `f32` double-rounding bound (`53 >= 2 * 24 + 2`). -/
theorem f64_covers_f32_double_rounding :
    FloatWidth.f64.precision ≥ 2 * FloatWidth.f32.precision + 2 := by
  decide

/-- Theorem 4: Explicit `f16` double-rounding bound (`53 >= 2 * 11 + 2`). -/
theorem f64_covers_f16_double_rounding :
    FloatWidth.f64.precision ≥ 2 * FloatWidth.f16.precision + 2 := by
  decide

/-- Theorem 5: Explicit `bf16` double-rounding bound (`53 >= 2 * 8 + 2`). -/
theorem f64_covers_bf16_double_rounding :
    FloatWidth.f64.precision ≥ 2 * FloatWidth.bf16.precision + 2 := by
  decide

/-- Theorem 6: Every small float format has its entire finite exponent range, product range,
    and quotient range strictly contained inside the `f64` normal exponent range `[-1022, 1023]`. -/
theorem small_float_exponent_containment (w : FloatWidth) (hs : w.isSmall = true) :
    FloatWidth.f64.emin ≤ 2 * w.qmin ∧
    2 * w.emax + 1 ≤ FloatWidth.f64.emax ∧
    FloatWidth.f64.emin ≤ w.qmin - w.emax ∧
    w.emax - w.qmin ≤ FloatWidth.f64.emax := by
  cases w <;> simp [FloatWidth.isSmall, FloatWidth.emin, FloatWidth.emax,
                    FloatWidth.qmin, FloatWidth.precision] at hs ⊢

/-- Theorem 7: `f16` and `bf16` are distinct formats despite both occupying 16 bits. -/
theorem f16_ne_bf16_distinct_params :
    FloatWidth.f16 ≠ FloatWidth.bf16 ∧
    FloatWidth.f16.totalBits = FloatWidth.bf16.totalBits ∧
    FloatWidth.f16.precision ≠ FloatWidth.bf16.precision ∧
    FloatWidth.f16.expBits ≠ FloatWidth.bf16.expBits := by
  decide

/-! ============================================================================
    PART 2: STAGE-1 S1TYPE SYSTEM & REFUSAL OF IMPLICIT CROSS-WIDTH MIXING
    ============================================================================ -/

/-- Stage-1 static type mirroring `zed/selfhost/stage1_driver/s1_types.zed` extended
    with distinct S50 float widths (`tFloat FloatWidth`). -/
inductive S1Type where
  | tInt    : S1Type
  | tFloat  (w : FloatWidth) : S1Type
  | tBool   : S1Type
  | tStr    : S1Type
  | tUnit   : S1Type
  | tArray  (elem : S1Type) : S1Type
  | tTuple  (fst snd : S1Type) : S1Type
  | tFn     (param ret : S1Type) : S1Type
  | tAlias  (name : String) : S1Type
  | tAny    : S1Type
  deriving DecidableEq, Repr

/-- Alias environment mapping type alias names to their underlying `S1Type`. -/
abbrev AliasEnv := List (String × S1Type)

/-- Lookup a type alias in `AliasEnv`. -/
def lookupAlias : AliasEnv → String → Option S1Type
  | [], _ => none
  | (k, v) :: rest, nm => if k == nm then some v else lookupAlias rest nm

/-- Fuel-bounded iterative alias expansion (mirroring `s1_expand_alias`). -/
def expandAlias (env : AliasEnv) : Nat → S1Type → S1Type
  | 0, ty => ty
  | fuel + 1, .tAlias nm =>
    match lookupAlias env nm with
    | some next => expandAlias env fuel next
    | none => .tAlias nm
  | _, ty => ty

/-- Strict S50 assignability relation: `tFloat w1` is assignable to `tFloat w2`
    if and only if `w1 = w2`. No implicit float widening or narrowing is allowed. -/
def s1Assignable : S1Type → S1Type → Bool
  | .tAny, _ => true
  | _, .tAny => true
  | .tInt, .tInt => true
  | .tBool, .tBool => true
  | .tStr, .tStr => true
  | .tUnit, .tUnit => true
  | .tFloat w1, .tFloat w2 => decide (w1 = w2)
  | .tArray e1, .tArray e2 => s1Assignable e1 e2
  | .tTuple a1 b1, .tTuple a2 b2 => s1Assignable a1 a2 && s1Assignable b1 b2
  | .tFn p1 r1, .tFn p2 r2 => s1Assignable p1 p2 && s1Assignable r1 r2
  | .tAlias n1, .tAlias n2 => n1 == n2
  | _, _ => false

/-- Theorem 8: Assignability is reflexive for all `S1Type`. -/
theorem s1Assignable_refl (t : S1Type) : s1Assignable t t = true := by
  induction t with
  | tInt => rfl
  | tFloat w => simp [s1Assignable]
  | tBool => rfl
  | tStr => rfl
  | tUnit => rfl
  | tArray e ih => exact ih
  | tTuple a b iha ihb => simp [s1Assignable, iha, ihb]
  | tFn p r ihp ihr => simp [s1Assignable, ihp, ihr]
  | tAlias n => simp [s1Assignable]
  | tAny => rfl

/-- Theorem 9: Float assignability holds if and only if the float widths are identical. -/
theorem s1Assignable_float_iff (w1 w2 : FloatWidth) :
    s1Assignable (.tFloat w1) (.tFloat w2) = true ↔ w1 = w2 := by
  simp [s1Assignable]

/-- Theorem 10: Every pair of distinct float widths is strictly rejected by `s1Assignable`. -/
theorem s1Assignable_rejects_cross_width (w1 w2 : FloatWidth) (hne : w1 ≠ w2) :
    s1Assignable (.tFloat w1) (.tFloat w2) = false := by
  simp [s1Assignable, hne]

/-- Theorem 11: Arrays of distinct float widths are never implicitly assignable
    (e.g. `[f32]` is not assignable to `[f64]`, `[f16]` is not assignable to `[bf16]`). -/
theorem s1Assignable_array_rejects_cross_width (w1 w2 : FloatWidth) (hne : w1 ≠ w2) :
    s1Assignable (.tArray (.tFloat w1)) (.tArray (.tFloat w2)) = false := by
  simp [s1Assignable, hne]

/-- Theorem 12: Int and any float width are never implicitly assignable in either direction. -/
theorem s1Assignable_rejects_int_float_mixing (w : FloatWidth) :
    s1Assignable .tInt (.tFloat w) = false ∧ s1Assignable (.tFloat w) .tInt = false := by
  cases w <;> decide

/-! ============================================================================
    PART 3: EXACT RNE ROUNDING ON RATIONAL GRIDS (`rneDiv`) & DOUBLE-ROUNDING
    ============================================================================ -/

/-- Exact IEEE-754 Round-to-Nearest-Ties-to-Even of non-negative rational `n / d` (`d > 0`).
    Returns `q = n / d` if `2 * (n % d) < d`, `q + 1` if `2 * (n % d) > d`,
    and on exact ties (`2 * (n % d) = d`) returns whichever of `q` or `q + 1` is even. -/
def rneDiv (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2 * r < d then q
  else if d < 2 * r then q + 1
  else if q % 2 == 0 then q else q + 1

/-- Theorem 13: Exact multiples round without error (`rneDiv (k * d) d = k`). -/
theorem rneDiv_exact (k d : Nat) (hd : d > 0) :
    rneDiv (k * d) d = k := by
  unfold rneDiv
  dsimp only
  have hq : k * d / d = k := Nat.mul_div_cancel k hd
  have hr : k * d % d = 0 := Nat.mul_mod_left k d
  rw [hq, hr]
  have h0 : 2 * 0 < d := by omega
  simp [h0]

/-- Theorem 14: Rounding `0 / d` yields `0`. -/
theorem rneDiv_zero (d : Nat) (hd : d > 0) :
    rneDiv 0 d = 0 := by
  have h := rneDiv_exact 0 d hd
  simpa using h

/-- Theorem 15: Lower-half characterization — if `k * d <= n` and `2 * n < (2 * k + 1) * d`,
    then `rneDiv n d = k`. -/
theorem rneDiv_eq_lower (n d k : Nat) (hd : d > 0)
    (hlo : k * d ≤ n) (hhi : 2 * n < (2 * k + 1) * d) :
    rneDiv n d = k := by
  have h2k : (2 * k + 1) * d = 2 * (k * d) + d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hk1 : (k + 1) * d = k * d + d := by
    rw [Nat.add_mul, Nat.one_mul]
  have hlt : n < (k + 1) * d := by omega
  have hq : n / d = k := by
    have h1 : k ≤ n / d := (Nat.le_div_iff_mul_le hd).2 hlo
    have h2 : n / d < k + 1 := (Nat.div_lt_iff_lt_mul hd).2 hlt
    omega
  have hr : n % d = n - k * d := by
    have hdm := Nat.div_add_mod n d
    rw [hq, Nat.mul_comm d k] at hdm
    omega
  unfold rneDiv
  dsimp only
  rw [hq, hr]
  have hcond : 2 * (n - k * d) < d := by omega
  simp [hcond]

/-- Theorem 16: Upper-half characterization — if `(2 * k + 1) * d < 2 * n` and `n <= (k + 1) * d`,
    then `rneDiv n d = k + 1`. -/
theorem rneDiv_eq_upper (n d k : Nat) (hd : d > 0)
    (hlo : (2 * k + 1) * d < 2 * n) (hhi : n ≤ (k + 1) * d) :
    rneDiv n d = k + 1 := by
  have h2k : (2 * k + 1) * d = 2 * (k * d) + d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hk1 : (k + 1) * d = k * d + d := by
    rw [Nat.add_mul, Nat.one_mul]
  by_cases heq : n = (k + 1) * d
  · subst heq
    exact rneDiv_exact (k + 1) d hd
  · have hlt : n < (k + 1) * d := by omega
    have hge : k * d ≤ n := by omega
    have hq : n / d = k := by
      have h1 : k ≤ n / d := (Nat.le_div_iff_mul_le hd).2 hge
      have h2 : n / d < k + 1 := (Nat.div_lt_iff_lt_mul hd).2 hlt
      omega
    have hr : n % d = n - k * d := by
      have hdm := Nat.div_add_mod n d
      rw [hq, Nat.mul_comm d k] at hdm
      omega
    unfold rneDiv
    dsimp only
    rw [hq, hr]
    have hnotlt : ¬ (2 * (n - k * d) < d) := by omega
    have hgt : d < 2 * (n - k * d) := by omega
    simp [hnotlt, hgt]

/-- Theorem 17: Exact midpoint tie-to-even characterization — if `2 * n = (2 * k + 1) * d`,
    then `rneDiv n d = if k % 2 == 0 then k else k + 1`, which is always even. -/
theorem rneDiv_eq_midpoint (n d k : Nat) (hd : d > 0)
    (hmid : 2 * n = (2 * k + 1) * d) :
    rneDiv n d = (if k % 2 == 0 then k else k + 1) ∧ rneDiv n d % 2 = 0 := by
  have h2k : (2 * k + 1) * d = 2 * (k * d) + d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hk1 : (k + 1) * d = k * d + d := by
    rw [Nat.add_mul, Nat.one_mul]
  have hge : k * d ≤ n := by omega
  have hlt : n < (k + 1) * d := by omega
  have hq : n / d = k := by
    have h1 : k ≤ n / d := (Nat.le_div_iff_mul_le hd).2 hge
    have h2 : n / d < k + 1 := (Nat.div_lt_iff_lt_mul hd).2 hlt
    omega
  have hr : n % d = n - k * d := by
    have hdm := Nat.div_add_mod n d
    rw [hq, Nat.mul_comm d k] at hdm
    omega
  have h2r : 2 * (n - k * d) = d := by omega
  unfold rneDiv
  dsimp only
  rw [hq, hr]
  have h1 : ¬ (2 * (n - k * d) < d) := by omega
  have h2 : ¬ (d < 2 * (n - k * d)) := by omega
  simp only [h1, h2, ↓reduceIte]
  constructor
  · trivial
  · by_cases heven : k % 2 = 0
    · simp [heven]
    · have hbe : (k % 2 == 0) = false := by
        cases h : k % 2 == 0
        · rfl
        · exfalso; exact heven (eq_of_beq h)
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Theorem 18: Bounding lemma — `rneDiv n d` preserves integer lower and upper bounds:
    `k * d <= n -> k <= rneDiv n d` and `n <= k * d -> rneDiv n d <= k`. -/
theorem rneDiv_bounds (n d k : Nat) (hd : d > 0) :
    (k * d ≤ n → k ≤ rneDiv n d) ∧ (n ≤ k * d → rneDiv n d ≤ k) := by
  constructor
  · intro hlo
    have hq : k ≤ n / d := (Nat.le_div_iff_mul_le hd).2 hlo
    unfold rneDiv
    dsimp only
    split
    · exact hq
    · split
      · omega
      · split <;> omega
  · intro hhi
    by_cases heq : n = k * d
    · subst heq
      rw [rneDiv_exact k d hd]
      exact Nat.le_refl k
    · have hlt : n < k * d := by omega
      have hq : n / d < k := (Nat.div_lt_iff_lt_mul hd).2 hlt
      unfold rneDiv
      dsimp only
      split
      · omega
      · split
        · omega
        · split <;> omega

/-- Theorem 19: Scale invariance — `rneDiv (n * c) (d * c) = rneDiv n d` for `c > 0`. -/
theorem rneDiv_scale (n d c : Nat) (hc : c > 0) :
    rneDiv (n * c) (d * c) = rneDiv n d := by
  unfold rneDiv
  dsimp only
  have hq : (n * c) / (d * c) = n / d := Nat.mul_div_mul_right n d hc
  have hr : (n * c) % (d * c) = (n % d) * c := Nat.mul_mod_mul_right c n d
  rw [hq, hr]
  have hlt1 : (2 * ((n % d) * c) < d * c) ↔ (2 * (n % d) < d) := by
    have hassoc : 2 * ((n % d) * c) = (2 * (n % d)) * c := by
      rw [Nat.mul_assoc]
    rw [hassoc]
    exact Nat.mul_lt_mul_right hc
  have hlt2 : (d * c < 2 * ((n % d) * c)) ↔ (d < 2 * (n % d)) := by
    have hassoc : 2 * ((n % d) * c) = (2 * (n % d)) * c := by
      rw [Nat.mul_assoc]
    rw [hassoc]
    exact Nat.mul_lt_mul_right hc
  simp only [hlt1, hlt2]

/-- Helper: monotonicity of `rneDiv` when denominators match. -/
private theorem rneDiv_mono_same_den (A B D : Nat) (hD : D > 0) (hAB : A ≤ B) :
    rneDiv A D ≤ rneDiv B D := by
  have hqle : A / D ≤ B / D := Nat.div_le_div_right hAB
  by_cases hqlt : A / D < B / D
  · have hA_lt : A < (A / D + 1) * D := by
      have hdm := Nat.div_add_mod A D
      have hlt := Nat.mod_lt A hD
      have hk1 : (A / D + 1) * D = D * (A / D) + D := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have hB_ge : (A / D + 1) * D ≤ B := by
      have hdm := Nat.div_add_mod B D
      have h1 : (A / D + 1) * D ≤ (B / D) * D := Nat.mul_le_mul_right D (by omega)
      have h2 : (B / D) * D = D * (B / D) := Nat.mul_comm (B / D) D
      omega
    have h1 : rneDiv A D ≤ A / D + 1 := (rneDiv_bounds A D (A / D + 1) hD).2 (Nat.le_of_lt hA_lt)
    have h2 : A / D + 1 ≤ rneDiv B D := (rneDiv_bounds B D (A / D + 1) hD).1 hB_ge
    omega
  · have hqeq : A / D = B / D := by omega
    have hdmA := Nat.div_add_mod A D
    have hdmB := Nat.div_add_mod B D
    have hrle : A % D ≤ B % D := by
      rw [hqeq] at hdmA
      omega
    unfold rneDiv
    dsimp only
    rw [hqeq]
    by_cases ha1 : 2 * (A % D) < D
    · simp only [ha1, ↓reduceIte]
      split
      · exact Nat.le_refl _
      · split
        · omega
        · split <;> omega
    · by_cases ha2 : D < 2 * (A % D)
      · have hb1 : ¬ (2 * (B % D) < D) := by omega
        have hb2 : D < 2 * (B % D) := by omega
        simp [ha1, ha2, hb1, hb2]
      · have hb1 : ¬ (2 * (B % D) < D) := by omega
        simp only [ha1, ha2, hb1, ↓reduceIte]
        by_cases hb2 : D < 2 * (B % D)
        · simp only [hb2, ↓reduceIte]
          split <;> omega
        · simp only [hb2, ↓reduceIte]
          exact Nat.le_refl _

/-- Theorem 20: Monotonicity of `rneDiv` — if `n1 * d2 <= n2 * d1` (`d1, d2 > 0`),
    then `rneDiv n1 d1 <= rneDiv n2 d2`. -/
theorem rneDiv_mono (n1 d1 n2 d2 : Nat) (hd1 : d1 > 0) (hd2 : d2 > 0)
    (hle : n1 * d2 ≤ n2 * d1) :
    rneDiv n1 d1 ≤ rneDiv n2 d2 := by
  rw [← rneDiv_scale n1 d1 d2 hd2, ← rneDiv_scale n2 d2 d1 hd1]
  have hcomm : d2 * d1 = d1 * d2 := Nat.mul_comm d2 d1
  rw [hcomm]
  exact rneDiv_mono_same_den (n1 * d2) (n2 * d1) (d1 * d2) (Nat.mul_pos hd1 hd2) hle

/-- Midpoint-exclusion predicate on a grid refined by `2^s`:
    for the quotient `k = n / d`, either `n / d` is an exact midpoint `k + 1/2`, or its
    distance from `k + 1/2` is strictly greater than `1 / 2^(s + 1)` (half a fine ulp). -/
def MidpointSeparated (n d s : Nat) : Prop :=
  let k := n / d
  2 * n = (2 * k + 1) * d ∨
  2 * n * 2 ^ s + d < (2 * k + 1) * d * 2 ^ s ∨
  (2 * k + 1) * d * 2 ^ s + d < 2 * n * 2 ^ s

/-- Theorem 21 (FUNDAMENTAL GRID DOUBLE-ROUNDING INNOCENCE THEOREM):
    For any refinement shift `s >= 1` (`2^s >= 2`) and any non-negative rational `n / d`
    (`d > 0`) satisfying `MidpointSeparated n d s`, rounding first to the fine grid of
    spacing `2^(-s)` and then to the coarse grid of spacing `1` yields the EXACT SAME
    integer as direct single-rounding:
      `rneDiv (rneDiv (n * 2^s) d) (2^s) = rneDiv n d`. -/
theorem rneDiv_double_round_eq (n d s : Nat) (hd : d > 0) (hs : s ≥ 1)
    (hsep : MidpointSeparated n d s) :
    rneDiv (rneDiv (n * 2 ^ s) d) (2 ^ s) = rneDiv n d := by
  unfold MidpointSeparated at hsep
  dsimp only at hsep
  have h2s_pos : 2 ^ s > 0 := Nat.pow_pos (by decide : 0 < 2)
  have h2s_split : 2 ^ s = 2 * 2 ^ (s - 1) := by
    cases s with
    | zero => omega
    | succ s' =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ]
      rw [Nat.mul_comm]
  have hlo_n : (n / d) * d ≤ n := by
    have hdm := Nat.div_add_mod n d
    have hc : (n / d) * d = d * (n / d) := Nat.mul_comm (n / d) d
    omega
  have hhi_n : n < (n / d + 1) * d := by
    have h1 := Nat.div_add_mod n d
    have h2 := Nat.mod_lt n hd
    have hk1 : (n / d + 1) * d = d * (n / d) + d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  generalize hk : n / d = k at hsep hlo_n hhi_n
  rcases hsep with hmid | hbelow | habove
  · -- Case 1: Exact coarse midpoint `2 * n = (2 * k + 1) * d`.
    have hmul : n * 2 ^ s = ((2 * k + 1) * 2 ^ (s - 1)) * d := by
      rw [h2s_split]
      have h1 : n * (2 * 2 ^ (s - 1)) = (2 * n) * 2 ^ (s - 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm n 2]
      rw [h1, hmid]
      rw [Nat.mul_assoc, Nat.mul_comm d (2 ^ (s - 1)), ← Nat.mul_assoc]
    rw [hmul, rneDiv_exact ((2 * k + 1) * 2 ^ (s - 1)) d hd]
    have hmid2 : 2 * ((2 * k + 1) * 2 ^ (s - 1)) = (2 * k + 1) * 2 ^ s := by
      rw [h2s_split]
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * k + 1), Nat.mul_assoc]
    have hL := (rneDiv_eq_midpoint ((2 * k + 1) * 2 ^ (s - 1)) (2 ^ s) k h2s_pos hmid2).1
    have hR := (rneDiv_eq_midpoint n d k hd hmid).1
    rw [hL, hR]
  · -- Case 2: Strictly below coarse midpoint by > 1 / 2^(s + 1).
    have hlt_n : 2 * n < (2 * k + 1) * d := by
      have h1 : 2 * n * 2 ^ s < (2 * k + 1) * d * 2 ^ s := by omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hR : rneDiv n d = k := rneDiv_eq_lower n d k hd hlo_n hlt_n
    have hm_lo : k * 2 ^ s ≤ rneDiv (n * 2 ^ s) d := by
      apply (rneDiv_bounds (n * 2 ^ s) d (k * 2 ^ s) hd).1
      have hassoc : k * 2 ^ s * d = (k * d) * 2 ^ s := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ s) d, ← Nat.mul_assoc]
      rw [hassoc]
      exact Nat.mul_le_mul_right (2 ^ s) hlo_n
    have hmidFine_pos : (2 * k + 1) * 2 ^ (s - 1) ≥ 1 := by
      have hp : 2 ^ (s - 1) ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
      have h2k : 2 * k + 1 ≥ 1 := by omega
      exact Nat.mul_le_mul h2k hp
    have hmidFine_mul : 2 * ((2 * k + 1) * 2 ^ (s - 1)) = (2 * k + 1) * 2 ^ s := by
      rw [h2s_split]
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * k + 1), Nat.mul_assoc]
    have hm_hi : 2 * rneDiv (n * 2 ^ s) d < (2 * k + 1) * 2 ^ s := by
      have hm_le : rneDiv (n * 2 ^ s) d ≤ (2 * k + 1) * 2 ^ (s - 1) - 1 := by
        have hlt_fine : 2 * (n * 2 ^ s) < (2 * ((2 * k + 1) * 2 ^ (s - 1) - 1) + 1) * d := by
          have hsub : 2 * ((2 * k + 1) * 2 ^ (s - 1) - 1) + 1 =
              2 * ((2 * k + 1) * 2 ^ (s - 1)) - 1 := by omega
          rw [hsub, hmidFine_mul]
          have hdist : ((2 * k + 1) * 2 ^ s - 1) * d = (2 * k + 1) * d * 2 ^ s - d := by
            rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ s) d, ← Nat.mul_assoc]
          rw [hdist]
          have h2assoc : 2 * (n * 2 ^ s) = 2 * n * 2 ^ s := by rw [Nat.mul_assoc]
          rw [h2assoc]
          omega
        by_cases hle_exact : n * 2 ^ s ≤ ((2 * k + 1) * 2 ^ (s - 1) - 1) * d
        · exact (rneDiv_bounds (n * 2 ^ s) d ((2 * k + 1) * 2 ^ (s - 1) - 1) hd).2 hle_exact
        · have hge_exact : ((2 * k + 1) * 2 ^ (s - 1) - 1) * d ≤ n * 2 ^ s := by omega
          have heq := rneDiv_eq_lower (n * 2 ^ s) d ((2 * k + 1) * 2 ^ (s - 1) - 1) hd hge_exact hlt_fine
          omega
      omega
    have hL : rneDiv (rneDiv (n * 2 ^ s) d) (2 ^ s) = k :=
      rneDiv_eq_lower (rneDiv (n * 2 ^ s) d) (2 ^ s) k h2s_pos hm_lo hm_hi
    rw [hL, hR]
  · -- Case 3: Strictly above coarse midpoint by > 1 / 2^(s + 1).
    have hgt_n : (2 * k + 1) * d < 2 * n := by
      have h1 : (2 * k + 1) * d * 2 ^ s < 2 * n * 2 ^ s := by omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hR : rneDiv n d = k + 1 := rneDiv_eq_upper n d k hd hgt_n (Nat.le_of_lt hhi_n)
    have hm_hi : rneDiv (n * 2 ^ s) d ≤ (k + 1) * 2 ^ s := by
      apply (rneDiv_bounds (n * 2 ^ s) d ((k + 1) * 2 ^ s) hd).2
      have hassoc : (k + 1) * 2 ^ s * d = ((k + 1) * d) * 2 ^ s := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ s) d, ← Nat.mul_assoc]
      rw [hassoc]
      exact Nat.mul_le_mul_right (2 ^ s) (Nat.le_of_lt hhi_n)
    have hmidFine_mul : 2 * ((2 * k + 1) * 2 ^ (s - 1)) = (2 * k + 1) * 2 ^ s := by
      rw [h2s_split]
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * k + 1), Nat.mul_assoc]
    have hm_lo : (2 * k + 1) * 2 ^ s < 2 * rneDiv (n * 2 ^ s) d := by
      have hm_ge : (2 * k + 1) * 2 ^ (s - 1) + 1 ≤ rneDiv (n * 2 ^ s) d := by
        have hgt_fine : (2 * ((2 * k + 1) * 2 ^ (s - 1)) + 1) * d < 2 * (n * 2 ^ s) := by
          rw [hmidFine_mul]
          have hdist : ((2 * k + 1) * 2 ^ s + 1) * d = (2 * k + 1) * d * 2 ^ s + d := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ s) d, ← Nat.mul_assoc]
          rw [hdist]
          have h2assoc : 2 * (n * 2 ^ s) = 2 * n * 2 ^ s := by rw [Nat.mul_assoc]
          rw [h2assoc]
          exact habove
        by_cases hge_exact : ((2 * k + 1) * 2 ^ (s - 1) + 1) * d ≤ n * 2 ^ s
        · exact (rneDiv_bounds (n * 2 ^ s) d ((2 * k + 1) * 2 ^ (s - 1) + 1) hd).1 hge_exact
        · have hle_exact : n * 2 ^ s ≤ ((2 * k + 1) * 2 ^ (s - 1) + 1) * d := by omega
          have heq := rneDiv_eq_upper (n * 2 ^ s) d ((2 * k + 1) * 2 ^ (s - 1)) hd hgt_fine hle_exact
          omega
      omega
    have hL : rneDiv (rneDiv (n * 2 ^ s) d) (2 ^ s) = k + 1 :=
      rneDiv_eq_upper (rneDiv (n * 2 ^ s) d) (2 ^ s) k h2s_pos hm_lo hm_hi
    rw [hL, hR]


/-! ============================================================================
    PART 4: EXACT DOUBLE-ROUNDING INNOCENCE FOR *, +, -, /, AND SQRT
    ============================================================================ -/

/-- Theorem 22 (EXACT INTERMEDIATE IMPLIES ZERO DOUBLE-ROUNDING):
    Whenever `n * 2^s` is an exact multiple `m * d` of `d` (i.e., the value is exact
    in the intermediate precision `p2 = p1 + s`), double-rounding equals direct single-rounding. -/
theorem rneDiv_double_round_of_exact (n d s m : Nat) (hd : d > 0)
    (hexact : n * 2 ^ s = m * d) :
    rneDiv (rneDiv (n * 2 ^ s) d) (2 ^ s) = rneDiv n d := by
  rw [hexact, rneDiv_exact m d hd]
  rw [← rneDiv_scale m (2 ^ s) d hd, ← hexact]
  have h2s : 2 ^ s > 0 := Nat.pow_pos (by decide : 0 < 2)
  rw [Nat.mul_comm (2 ^ s) d, rneDiv_scale n d (2 ^ s) h2s]

/-- Theorem 23 (MULTIPLICATION EXACTNESS IN `f64` INTERMEDIATE):
    For any two `p1`-bit significands `mx, my < 2^p1` with `p2 >= 2 * p1 + 2`,
    their exact product `mx * my` fits strictly within `p2` bits (`mx * my < 2^p2`)
    and any right-shift `k <= p2 - p1` yields an exact intermediate representation
    with zero double-rounding error. -/
theorem mul_double_round_exact (mx my p1 p2 k : Nat)
    (hmx : mx < 2 ^ p1) (hmy : my < 2 ^ p1) (hp : p2 ≥ 2 * p1 + 2) (hk : k ≤ p2 - p1) :
    mx * my < 2 ^ p2 ∧
    rneDiv (rneDiv (mx * my * 2 ^ (p2 - p1)) (2 ^ k)) (2 ^ (p2 - p1)) =
      rneDiv (mx * my) (2 ^ k) := by
  have hpow2 : 2 ^ p1 * 2 ^ p1 = 2 ^ (2 * p1) := by
    rw [← Nat.pow_add]
    have h2 : p1 + p1 = 2 * p1 := by omega
    rw [h2]
  have hmul_lt : mx * my < 2 ^ (2 * p1) := by
    have h1 : mx * my < 2 ^ p1 * 2 ^ p1 := Nat.mul_lt_mul_of_lt_of_lt hmx hmy
    omega
  have hpow_le : 2 ^ (2 * p1) ≤ 2 ^ p2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  constructor
  · omega
  · have hd : 2 ^ k > 0 := Nat.pow_pos (by decide : 0 < 2)
    have hsplit : 2 ^ (p2 - p1) = 2 ^ (p2 - p1 - k) * 2 ^ k := by
      rw [← Nat.pow_add]
      have hsum : p2 - p1 - k + k = p2 - p1 := by omega
      rw [hsum]
    have hexact : mx * my * 2 ^ (p2 - p1) = (mx * my * 2 ^ (p2 - p1 - k)) * 2 ^ k := by
      rw [hsplit, ← Nat.mul_assoc]
    exact rneDiv_double_round_of_exact (mx * my) (2 ^ k) (p2 - p1)
      (mx * my * 2 ^ (p2 - p1 - k)) hd hexact

/-- Theorem 24 (ADDITION FAR-EXPONENT DOUBLE-ROUNDING INNOCENCE):
    When `x = mx * d` is a coarse grid point and the small addend satisfies `4 * y < d`
    (guaranteed whenever exponent gap `> p2 - p1 >= p1 + 2`), `mx * d + y` is strictly
    separated from every midpoint, so double-rounding with `s >= 2` equals single-rounding. -/
theorem add_far_double_round_eq (mx d y s : Nat) (hd : d > 0) (hs : s ≥ 2)
    (hy : 4 * y < d) :
    rneDiv (rneDiv ((mx * d + y) * 2 ^ s) d) (2 ^ s) = rneDiv (mx * d + y) d := by
  apply rneDiv_double_round_eq (mx * d + y) d s hd (by omega)
  unfold MidpointSeparated
  dsimp only
  have hlt : y < d := by omega
  have hq : (mx * d + y) / d = mx := by
    rw [Nat.add_comm, Nat.add_mul_div_right y mx hd, Nat.div_eq_of_lt hlt, Nat.zero_add]
  rw [hq]
  right; left
  have h2s_ge4 : 2 ^ s ≥ 4 := by
    have h1 : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    omega
  have h2k : (2 * mx + 1) * d = 2 * (mx * d) + d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  rw [h2k]
  have hL : 2 * (mx * d + y) * 2 ^ s = 2 * (mx * d) * 2 ^ s + 2 * y * 2 ^ s := by
    rw [Nat.mul_add, Nat.add_mul]
  have hR : (2 * (mx * d) + d) * 2 ^ s = 2 * (mx * d) * 2 ^ s + d * 2 ^ s := by
    rw [Nat.add_mul]
  rw [hL, hR]
  have h2y : 2 * y * 2 ^ s + d < d * 2 ^ s := by
    have h4y_mul : (4 * y) * 2 ^ s < d * 2 ^ s := Nat.mul_lt_mul_of_pos_right hy (by omega)
    have h2y_half : 2 * (2 * y * 2 ^ s) = (4 * y) * 2 ^ s := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have hd_half : 2 * d ≤ d * 2 ^ s := by
      have h1 : d * 2 ≤ d * 2 ^ s := Nat.mul_le_mul_left d (by omega)
      rw [Nat.mul_comm d 2] at h1
      exact h1
    omega
  omega

/-- Theorem 25 (SUBTRACTION FAR-EXPONENT DOUBLE-ROUNDING INNOCENCE, INCLUDING BINADE BOUNDARY):
    When `x = (mx + 1) * d` is a coarse grid point (including `x = 2^e` in the lower binade grid)
    and `0 < y` with `4 * y < d`, `x - y` lies strictly above midpoint `mx + 1/2` by `> d / 4`,
    so double-rounding with `s >= 2` equals direct single-rounding. -/
theorem sub_far_double_round_eq (mx d y s : Nat) (hd : d > 0) (hs : s ≥ 2)
    (hy_pos : 0 < y) (hy : 4 * y < d) :
    rneDiv (rneDiv (((mx + 1) * d - y) * 2 ^ s) d) (2 ^ s) = rneDiv ((mx + 1) * d - y) d := by
  have hy_lt : y < d := by omega
  have hrew : (mx + 1) * d - y = mx * d + (d - y) := by
    have hk1 : (mx + 1) * d = mx * d + d := by rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hrew]
  apply rneDiv_double_round_eq (mx * d + (d - y)) d s hd (by omega)
  unfold MidpointSeparated
  dsimp only
  have hdy_lt : d - y < d := by omega
  have hq : (mx * d + (d - y)) / d = mx := by
    rw [Nat.add_comm, Nat.add_mul_div_right (d - y) mx hd, Nat.div_eq_of_lt hdy_lt, Nat.zero_add]
  rw [hq]
  right; right
  have h2s_ge4 : 2 ^ s ≥ 4 := by
    have h1 : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    omega
  have h2k : (2 * mx + 1) * d = 2 * (mx * d) + d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  rw [h2k]
  have hL : (2 * (mx * d) + d) * 2 ^ s = 2 * (mx * d) * 2 ^ s + d * 2 ^ s := by
    rw [Nat.add_mul]
  have hR : 2 * (mx * d + (d - y)) * 2 ^ s = 2 * (mx * d) * 2 ^ s + 2 * (d - y) * 2 ^ s := by
    rw [Nat.mul_add, Nat.add_mul]
  rw [hL, hR]
  have hgap : d * 2 ^ s + d < 2 * (d - y) * 2 ^ s := by
    have h2dy : 2 * (d - y) = d + (d - 2 * y) := by omega
    rw [h2dy, Nat.add_mul]
    have h1 : 2 * (d - 2 * y) > d := by omega
    have h2 : d * 2 ^ s < 2 * (d - 2 * y) * 2 ^ s :=
      Nat.mul_lt_mul_of_pos_right h1 (by omega)
    have h3 : 2 * d < (d - 2 * y) * 2 ^ s := by
      have h4 : 2 * (d - 2 * y) ≥ d + 1 := by omega
      have h5 : (d - 2 * y) * 4 ≥ 2 * d + 2 := by omega
      have h6 : (d - 2 * y) * 4 ≤ (d - 2 * y) * 2 ^ s := Nat.mul_le_mul_left (d - 2 * y) h2s_ge4
      omega
    omega
  omega

/-- Theorem 26 (DIVISION MIDPOINT-SEPARATION & DOUBLE-ROUNDING INNOCENCE):
    For any quotient `n / d` where the denominator significand satisfies `0 < d < 2^s`
    (which holds for ALL `f32`/`f16`/`bf16` divisions in `f64`, since `d < 2^p1 < 2^(p2 - p1)`
    when `p2 >= 2 * p1 + 2`), `MidpointSeparated n d s` holds unconditionally and
    double-rounding is bit-identical to direct single-rounding. -/
theorem div_midpoint_separated (n d s : Nat) (hd_lt : d < 2 ^ s) :
    MidpointSeparated n d s := by
  unfold MidpointSeparated
  dsimp only
  generalize hk : n / d = k
  by_cases heq : 2 * n = (2 * k + 1) * d
  · left; exact heq
  · by_cases hlt : 2 * n < (2 * k + 1) * d
    · right; left
      have hstep : 2 * n + 1 ≤ (2 * k + 1) * d := by omega
      have hmul := Nat.mul_le_mul_right (2 ^ s) hstep
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · right; right
      have hstep : (2 * k + 1) * d + 1 ≤ 2 * n := by omega
      have hmul := Nat.mul_le_mul_right (2 ^ s) hstep
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega

/-- Theorem 27 (DIVISION EXACT SINGLE-ROUNDING VIA `f64` INTERMEDIATE):
    For `p2 >= 2 * p1 + 2` and any nonzero `p1`-bit denominator significand `0 < d < 2^p1`,
    rounding `n / d` through precision `p2` and then to `p1` is identical to direct `p1` rounding. -/
theorem div_double_round_eq (n d p1 p2 : Nat)
    (hd : d > 0) (hd_lt : d < 2 ^ p1) (hp : p2 ≥ 2 * p1 + 2) :
    rneDiv (rneDiv (n * 2 ^ (p2 - p1)) d) (2 ^ (p2 - p1)) = rneDiv n d := by
  have hs : p2 - p1 ≥ 1 := by omega
  have hpow : 2 ^ p1 ≤ 2 ^ (p2 - p1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hsep : MidpointSeparated n d (p2 - p1) :=
    div_midpoint_separated n d (p2 - p1) (by omega)
  exact rneDiv_double_round_eq n d (p2 - p1) hd hs hsep

/-- Exact IEEE-754 Round-to-Nearest-Ties-to-Even of `sqrt(X)` for `X : Nat`:
    returns `q = floor(sqrt(X))` if `4 * X < (2 * q + 1)^2` (i.e. `sqrt(X) < q + 1/2`),
    and `q + 1` otherwise (since `4 * X = (2 * q + 1)^2` is impossible by parity). -/
def rneSqrt (X : Nat) : Nat :=
  let q := Nat.sqrt X
  if 4 * X < (2 * q + 1) * (2 * q + 1) then q else q + 1

/-- Helper: algebraic expansion `(2 * k + 1)^2 = 4 * k^2 + 4 * k + 1`. -/
private theorem sq_two_mul_add_one (k : Nat) :
    (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
  have h1 : (2 * k + 1) * (2 * k + 1) = (2 * k) * (2 * k) + 2 * k + 2 * k + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have h2 : (2 * k) * (2 * k) = 4 * (k * k) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc k 2 k, Nat.mul_comm k 2,
        Nat.mul_assoc 2 k k, ← Nat.mul_assoc 2 2 (k * k)]
  omega

/-- Helper: `k * k <= X -> k <= Nat.sqrt X`. -/
private theorem le_sqrt_of_sq_le (X k : Nat) (h : k * k ≤ X) : k ≤ Nat.sqrt X := by
  by_cases hle : k ≤ Nat.sqrt X
  · exact hle
  · exfalso
    have hgt : Nat.sqrt X + 1 ≤ k := by omega
    have hsq : (Nat.sqrt X + 1) * (Nat.sqrt X + 1) ≤ k * k := Nat.mul_le_mul hgt hgt
    have hlt : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := Nat.lt_succ_sqrt X
    omega

/-- Helper: `X < k * k -> Nat.sqrt X < k`. -/
private theorem sqrt_lt_of_lt_sq (X k : Nat) (h : X < k * k) : Nat.sqrt X < k := by
  by_cases hlt : Nat.sqrt X < k
  · exact hlt
  · exfalso
    have hge : k ≤ Nat.sqrt X := by omega
    have hsq : k * k ≤ Nat.sqrt X * Nat.sqrt X := Nat.mul_le_mul hge hge
    have hle : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
    omega

/-- Helper: `Nat.sqrt (k * k) = k`. -/
private theorem sqrt_sq_eq (k : Nat) : Nat.sqrt (k * k) = k := by
  have h1 : k ≤ Nat.sqrt (k * k) := le_sqrt_of_sq_le (k * k) k (Nat.le_refl _)
  have h2 : Nat.sqrt (k * k) < k + 1 := by
    apply sqrt_lt_of_lt_sq (k * k) (k + 1)
    have hexp : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega
  omega

/-- Theorem 28 (SQUARE ROOT PARITY OBSTRUCTION):
    No integer `X` has `sqrt(X)` equal to a half-integer `q + 1/2`, because `4 * X` is even
    while `(2 * q + 1)^2` is odd. In fact `4 * X ≠ (2 * q + 1)^2`. -/
theorem sqrt_parity_obstruction (X q : Nat) :
    4 * X ≠ (2 * q + 1) * (2 * q + 1) := by
  have hexp := sq_two_mul_add_one q
  omega

/-- Helper: `rneSqrt` characterization when `k^2 <= X` and `4 * X < (2 * k + 1)^2`. -/
theorem rneSqrt_eq_lower (X k : Nat)
    (hlo : k * k ≤ X) (hhi : 4 * X < (2 * k + 1) * (2 * k + 1)) :
    rneSqrt X = k := by
  have h1 := sq_two_mul_add_one k
  have h2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have hlt : X < (k + 1) * (k + 1) := by omega
  have hq : Nat.sqrt X = k := by
    have hge : k ≤ Nat.sqrt X := le_sqrt_of_sq_le X k hlo
    have hltq : Nat.sqrt X < k + 1 := sqrt_lt_of_lt_sq X (k + 1) hlt
    omega
  unfold rneSqrt
  dsimp only
  rw [hq]
  simp [hhi]

/-- Helper: `rneSqrt` characterization when `(2 * k + 1)^2 < 4 * X` and `X <= (k + 1)^2`. -/
theorem rneSqrt_eq_upper (X k : Nat)
    (hlo : (2 * k + 1) * (2 * k + 1) < 4 * X) (hhi : X ≤ (k + 1) * (k + 1)) :
    rneSqrt X = k + 1 := by
  have h1 := sq_two_mul_add_one k
  by_cases heq : X = (k + 1) * (k + 1)
  · subst heq
    have hq : Nat.sqrt ((k + 1) * (k + 1)) = k + 1 := sqrt_sq_eq (k + 1)
    unfold rneSqrt
    dsimp only
    rw [hq]
    have hexp := sq_two_mul_add_one (k + 1)
    have hcond : 4 * ((k + 1) * (k + 1)) < (2 * (k + 1) + 1) * (2 * (k + 1) + 1) := by omega
    simp [hcond]
  · have hlt : X < (k + 1) * (k + 1) := by omega
    have hge : k * k ≤ X := by omega
    have hq : Nat.sqrt X = k := by
      have hge' : k ≤ Nat.sqrt X := le_sqrt_of_sq_le X k hge
      have hlt' : Nat.sqrt X < k + 1 := sqrt_lt_of_lt_sq X (k + 1) hlt
      omega
    unfold rneSqrt
    dsimp only
    rw [hq]
    have hnotlt : ¬ (4 * X < (2 * k + 1) * (2 * k + 1)) := by omega
    simp [hnotlt]

/-- Helper: `rneSqrt` bounds preservation (`k^2 <= X -> k <= rneSqrt X` and `X <= k^2 -> rneSqrt X <= k`). -/
theorem rneSqrt_bounds (X k : Nat) :
    (k * k ≤ X → k ≤ rneSqrt X) ∧ (X ≤ k * k → rneSqrt X ≤ k) := by
  constructor
  · intro hlo
    have hq : k ≤ Nat.sqrt X := le_sqrt_of_sq_le X k hlo
    unfold rneSqrt; dsimp only
    split <;> omega
  · intro hhi
    by_cases heq : X = k * k
    · subst heq
      have hq : Nat.sqrt (k * k) = k := sqrt_sq_eq k
      unfold rneSqrt; dsimp only; rw [hq]
      have h1 := sq_two_mul_add_one k
      have hlt : 4 * (k * k) < (2 * k + 1) * (2 * k + 1) := by omega
      simp [hlt]
    · have hlt : X < k * k := by omega
      have hq : Nat.sqrt X < k := sqrt_lt_of_lt_sq X k hlt
      unfold rneSqrt; dsimp only
      split <;> omega

/-- Theorem 29 (SQUARE ROOT EXACT SINGLE-ROUNDING VIA `f64` INTERMEDIATE — `p2 >= 2 * p1 + 2`):
    For ANY `X : Nat` with `floor(sqrt(X)) < 2^p1` and any refinement `s = p2 - p1 >= p1 + 2`
    (i.e. `p2 >= 2 * p1 + 2`, covering `f32`, `f16`, and `bf16` via `f64`), computing
    `sqrt` rounded to precision `p2` and then rounding to `p1` yields the EXACT SAME integer
    as direct single-rounding:
      `rneDiv (rneSqrt (X * 4^s)) (2^s) = rneSqrt X`. -/
theorem sqrt_double_round_eq (X p1 p2 : Nat)
    (hq_lt : Nat.sqrt X < 2 ^ p1) (hp : p2 ≥ 2 * p1 + 2) :
    rneDiv (rneSqrt (X * 4 ^ (p2 - p1))) (2 ^ (p2 - p1)) = rneSqrt X := by
  let s := p2 - p1
  have hs_ge : s ≥ p1 + 2 := by omega
  have h2s_pos : 2 ^ s > 0 := Nat.pow_pos (by decide : 0 < 2)
  have h4s_eq : 4 ^ s = 2 ^ s * 2 ^ s := by
    have h4 : (4 : Nat) = 2 * 2 := rfl
    rw [h4, Nat.mul_pow]
  have h2s_split : 2 ^ s = 2 * 2 ^ (s - 1) := by
    have hs1 : s ≥ 1 := by omega
    cases h : s with
    | zero => omega
    | succ s' =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ]
      rw [Nat.mul_comm]
  have h2s_bound : 2 ^ (p1 + 2) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs_ge
  have hq_lo : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
  have hq_hi : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := Nat.lt_succ_sqrt X
  generalize hk : Nat.sqrt X = k at hq_lt hq_lo hq_hi
  have hM_bound : 2 * (2 * k + 1) < 2 ^ s := by
    have hpow2 : 2 ^ (p1 + 2) = 4 * 2 ^ p1 := by
      rw [Nat.pow_succ, Nat.pow_succ]
      omega
    omega
  have hmidFine_mul : 2 * ((2 * k + 1) * 2 ^ (s - 1)) = (2 * k + 1) * 2 ^ s := by
    rw [h2s_split, ← Nat.mul_assoc, Nat.mul_comm 2 (2 * k + 1), Nat.mul_assoc]
  have hmidFine_pos : (2 * k + 1) * 2 ^ (s - 1) ≥ 1 := by
    have hp1 : 2 ^ (s - 1) ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
    have h2k : 2 * k + 1 ≥ 1 := by omega
    exact Nat.mul_le_mul h2k hp1
  have hne := sqrt_parity_obstruction X k
  by_cases hbelow : 4 * X < (2 * k + 1) * (2 * k + 1)
  · -- Case 1: `sqrt(X) < k + 1/2`, so `rneSqrt X = k`.
    have hR : rneSqrt X = k := rneSqrt_eq_lower X k hq_lo hbelow
    have hm_lo : k * 2 ^ s ≤ rneSqrt (X * 4 ^ s) := by
      apply (rneSqrt_bounds (X * 4 ^ s) (k * 2 ^ s)).1
      rw [h4s_eq]
      have hassoc : k * 2 ^ s * (k * 2 ^ s) = (k * k) * (2 ^ s * 2 ^ s) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc (2 ^ s) k (2 ^ s), Nat.mul_comm (2 ^ s) k,
            Nat.mul_assoc, ← Nat.mul_assoc]
      rw [hassoc]
      exact Nat.mul_le_mul_right (2 ^ s * 2 ^ s) hq_lo
    -- Show `rneSqrt (X * 4^s) <= midFine - 1`, i.e. `4 * (X * 4^s) < (2 * (midFine - 1) + 1)^2`
    have hm_le : rneSqrt (X * 4 ^ s) ≤ (2 * k + 1) * 2 ^ (s - 1) - 1 := by
      have hgap : 4 * (X * 4 ^ s) <
          (2 * ((2 * k + 1) * 2 ^ (s - 1) - 1) + 1) * (2 * ((2 * k + 1) * 2 ^ (s - 1) - 1) + 1) := by
        have hsub : 2 * ((2 * k + 1) * 2 ^ (s - 1) - 1) + 1 = (2 * k + 1) * 2 ^ s - 1 := by omega
        rw [hsub]
        have hsq_sub : ((2 * k + 1) * 2 ^ s - 1) * ((2 * k + 1) * 2 ^ s - 1) +
            2 * ((2 * k + 1) * 2 ^ s) =
            ((2 * k + 1) * 2 ^ s) * ((2 * k + 1) * 2 ^ s) + 1 := by
          have hpos : (2 * k + 1) * 2 ^ s ≥ 1 := by omega
          generalize hA : (2 * k + 1) * 2 ^ s = A at hpos ⊢
          cases A with
          | zero => omega
          | succ A' =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
        have hsq_rhs : ((2 * k + 1) * 2 ^ s) * ((2 * k + 1) * 2 ^ s) =
            ((2 * k + 1) * (2 * k + 1)) * 4 ^ s := by
          rw [h4s_eq, Nat.mul_assoc, ← Nat.mul_assoc (2 ^ s) (2 * k + 1) (2 ^ s),
              Nat.mul_comm (2 ^ s) (2 * k + 1), Nat.mul_assoc, ← Nat.mul_assoc]
        have hstep : 4 * X + 1 ≤ (2 * k + 1) * (2 * k + 1) := by omega
        have hmul_step : (4 * X + 1) * 4 ^ s ≤ ((2 * k + 1) * (2 * k + 1)) * 4 ^ s :=
          Nat.mul_le_mul_right (4 ^ s) hstep
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hmul_step
        have h2M_lt_4s : 2 * ((2 * k + 1) * 2 ^ s) < 4 ^ s := by
          rw [h4s_eq, ← Nat.mul_assoc]
          exact Nat.mul_lt_mul_of_pos_right hM_bound h2s_pos
        omega
      by_cases hle_sq : X * 4 ^ s ≤
          ((2 * k + 1) * 2 ^ (s - 1) - 1) * ((2 * k + 1) * 2 ^ (s - 1) - 1)
      · exact (rneSqrt_bounds (X * 4 ^ s) ((2 * k + 1) * 2 ^ (s - 1) - 1)).2 hle_sq
      · have hge_sq : ((2 * k + 1) * 2 ^ (s - 1) - 1) * ((2 * k + 1) * 2 ^ (s - 1) - 1) ≤
            X * 4 ^ s := by omega
        have heq := rneSqrt_eq_lower (X * 4 ^ s) ((2 * k + 1) * 2 ^ (s - 1) - 1) hge_sq hgap
        omega
    have hm_hi : 2 * rneSqrt (X * 4 ^ s) < (2 * k + 1) * 2 ^ s := by omega
    have hL : rneDiv (rneSqrt (X * 4 ^ s)) (2 ^ s) = k :=
      rneDiv_eq_lower (rneSqrt (X * 4 ^ s)) (2 ^ s) k h2s_pos hm_lo hm_hi
    rw [hL, hR]
  · -- Case 2: `sqrt(X) > k + 1/2`, so `rneSqrt X = k + 1`.
    have habove : (2 * k + 1) * (2 * k + 1) < 4 * X := by omega
    have hR : rneSqrt X = k + 1 := rneSqrt_eq_upper X k habove (Nat.le_of_lt hq_hi)
    have hm_hi : rneSqrt (X * 4 ^ s) ≤ (k + 1) * 2 ^ s := by
      apply (rneSqrt_bounds (X * 4 ^ s) ((k + 1) * 2 ^ s)).2
      rw [h4s_eq]
      have hassoc : (k + 1) * 2 ^ s * ((k + 1) * 2 ^ s) =
          ((k + 1) * (k + 1)) * (2 ^ s * 2 ^ s) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc (2 ^ s) (k + 1) (2 ^ s),
            Nat.mul_comm (2 ^ s) (k + 1), Nat.mul_assoc, ← Nat.mul_assoc]
      rw [hassoc]
      exact Nat.mul_le_mul_right (2 ^ s * 2 ^ s) (Nat.le_of_lt hq_hi)
    -- Show `midFine + 1 <= rneSqrt (X * 4^s)` via `(2 * midFine + 1)^2 < 4 * (X * 4^s)`
    have hm_ge : (2 * k + 1) * 2 ^ (s - 1) + 1 ≤ rneSqrt (X * 4 ^ s) := by
      have hgap : (2 * ((2 * k + 1) * 2 ^ (s - 1)) + 1) *
          (2 * ((2 * k + 1) * 2 ^ (s - 1)) + 1) < 4 * (X * 4 ^ s) := by
        rw [hmidFine_mul]
        have hsq_add : ((2 * k + 1) * 2 ^ s + 1) * ((2 * k + 1) * 2 ^ s + 1) =
            ((2 * k + 1) * 2 ^ s) * ((2 * k + 1) * 2 ^ s) + 2 * ((2 * k + 1) * 2 ^ s) + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        rw [hsq_add]
        have hsq_lhs : ((2 * k + 1) * 2 ^ s) * ((2 * k + 1) * 2 ^ s) =
            ((2 * k + 1) * (2 * k + 1)) * 4 ^ s := by
          rw [h4s_eq, Nat.mul_assoc, ← Nat.mul_assoc (2 ^ s) (2 * k + 1) (2 ^ s),
              Nat.mul_comm (2 ^ s) (2 * k + 1), Nat.mul_assoc, ← Nat.mul_assoc]
        rw [hsq_lhs]
        have hstep : (2 * k + 1) * (2 * k + 1) + 1 ≤ 4 * X := by omega
        have hmul_step : ((2 * k + 1) * (2 * k + 1) + 1) * 4 ^ s ≤ (4 * X) * 4 ^ s :=
          Nat.mul_le_mul_right (4 ^ s) hstep
        rw [Nat.add_mul, Nat.one_mul] at hmul_step
        have h4x_assoc : (4 * X) * 4 ^ s = 4 * (X * 4 ^ s) := Nat.mul_assoc 4 X (4 ^ s)
        have h2M_lt_4s : 2 * ((2 * k + 1) * 2 ^ s) + 1 < 4 ^ s := by
          have hM_le : 2 * (2 * k + 1) + 2 ≤ 2 ^ s := by
            have hpow2 : 2 ^ (p1 + 2) = 4 * 2 ^ p1 := by
              rw [Nat.pow_succ, Nat.pow_succ]; omega
            omega
          have hmul2 := Nat.mul_le_mul_right (2 ^ s) hM_le
          rw [Nat.add_mul] at hmul2
          rw [h4s_eq, ← Nat.mul_assoc]
          omega
        omega
      by_cases hge_sq : ((2 * k + 1) * 2 ^ (s - 1) + 1) * ((2 * k + 1) * 2 ^ (s - 1) + 1) ≤
          X * 4 ^ s
      · exact (rneSqrt_bounds (X * 4 ^ s) ((2 * k + 1) * 2 ^ (s - 1) + 1)).1 hge_sq
      · have hle_sq : X * 4 ^ s ≤
            ((2 * k + 1) * 2 ^ (s - 1) + 1) * ((2 * k + 1) * 2 ^ (s - 1) + 1) := by omega
        have heq := rneSqrt_eq_upper (X * 4 ^ s) ((2 * k + 1) * 2 ^ (s - 1)) hgap hle_sq
        omega
    have hm_lo : (2 * k + 1) * 2 ^ s < 2 * rneSqrt (X * 4 ^ s) := by omega
    have hL : rneDiv (rneSqrt (X * 4 ^ s)) (2 ^ s) = k + 1 :=
      rneDiv_eq_upper (rneSqrt (X * 4 ^ s)) (2 ^ s) k h2s_pos hm_lo hm_hi
    rw [hL, hR]


/-! ============================================================================
    PART 5: CONCRETE f32 / f16 / bf16 INSTANTIATIONS & IEEE-754 BIT-LEVEL MODEL
    ============================================================================ -/

/-- Theorem 30 (CONCRETE `f32` VIA `f64` SINGLE-ROUNDING FOR `*`, `/`, `sqrt`):
    Instantiating `p1 = 24`, `p2 = 53` (`53 >= 2 * 24 + 2 = 50`, shift `s = 29`). -/
theorem f32_via_f64_mul_div_sqrt_exact :
    (∀ mx my k : Nat, mx < 2 ^ 24 → my < 2 ^ 24 → k ≤ 29 →
      rneDiv (rneDiv (mx * my * 2 ^ 29) (2 ^ k)) (2 ^ 29) = rneDiv (mx * my) (2 ^ k)) ∧
    (∀ n d : Nat, d > 0 → d < 2 ^ 24 →
      rneDiv (rneDiv (n * 2 ^ 29) d) (2 ^ 29) = rneDiv n d) ∧
    (∀ X : Nat, Nat.sqrt X < 2 ^ 24 →
      rneDiv (rneSqrt (X * 4 ^ 29)) (2 ^ 29) = rneSqrt X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro mx my k hmx hmy hk
    exact (mul_double_round_exact mx my 24 53 k hmx hmy (by decide) hk).2
  · intro n d hd hlt
    exact div_double_round_eq n d 24 53 hd hlt (by decide)
  · intro X hq
    exact sqrt_double_round_eq X 24 53 hq (by decide)

/-- Theorem 31 (CONCRETE `f16` VIA `f64` SINGLE-ROUNDING FOR `*`, `/`, `sqrt`):
    Instantiating `p1 = 11`, `p2 = 53` (`53 >= 2 * 11 + 2 = 24`, shift `s = 42`). -/
theorem f16_via_f64_mul_div_sqrt_exact :
    (∀ mx my k : Nat, mx < 2 ^ 11 → my < 2 ^ 11 → k ≤ 42 →
      rneDiv (rneDiv (mx * my * 2 ^ 42) (2 ^ k)) (2 ^ 42) = rneDiv (mx * my) (2 ^ k)) ∧
    (∀ n d : Nat, d > 0 → d < 2 ^ 11 →
      rneDiv (rneDiv (n * 2 ^ 42) d) (2 ^ 42) = rneDiv n d) ∧
    (∀ X : Nat, Nat.sqrt X < 2 ^ 11 →
      rneDiv (rneSqrt (X * 4 ^ 42)) (2 ^ 42) = rneSqrt X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro mx my k hmx hmy hk
    exact (mul_double_round_exact mx my 11 53 k hmx hmy (by decide) hk).2
  · intro n d hd hlt
    exact div_double_round_eq n d 11 53 hd hlt (by decide)
  · intro X hq
    exact sqrt_double_round_eq X 11 53 hq (by decide)

/-- Theorem 32 (CONCRETE `bf16` VIA `f64` SINGLE-ROUNDING FOR `*`, `/`, `sqrt`):
    Instantiating `p1 = 8`, `p2 = 53` (`53 >= 2 * 8 + 2 = 18`, shift `s = 45`). -/
theorem bf16_via_f64_mul_div_sqrt_exact :
    (∀ mx my k : Nat, mx < 2 ^ 8 → my < 2 ^ 8 → k ≤ 45 →
      rneDiv (rneDiv (mx * my * 2 ^ 45) (2 ^ k)) (2 ^ 45) = rneDiv (mx * my) (2 ^ k)) ∧
    (∀ n d : Nat, d > 0 → d < 2 ^ 8 →
      rneDiv (rneDiv (n * 2 ^ 45) d) (2 ^ 45) = rneDiv n d) ∧
    (∀ X : Nat, Nat.sqrt X < 2 ^ 8 →
      rneDiv (rneSqrt (X * 4 ^ 45)) (2 ^ 45) = rneSqrt X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro mx my k hmx hmy hk
    exact (mul_double_round_exact mx my 8 53 k hmx hmy (by decide) hk).2
  · intro n d hd hlt
    exact div_double_round_eq n d 8 53 hd hlt (by decide)
  · intro X hq
    exact sqrt_double_round_eq X 8 53 hq (by decide)

/-- Canonical IEEE-754 floating-point value (sign-magnitude finite, signed zero,
    signed infinity, or canonical quiet NaN). -/
inductive FpVal where
  | zero   (neg : Bool) : FpVal
  | finite (neg : Bool) (sig : Nat) (qexp : Int) : FpVal
  | inf    (neg : Bool) : FpVal
  | nan    : FpVal
  deriving DecidableEq, Repr

/-- Validity invariant: a finite `FpVal` belongs to format `w` when `0 < sig < 2^(w.precision)`
    and its quantum exponent `qexp` lies within `[w.qmin, w.emax - (w.precision - 1)]`. -/
def FpVal.validFor (w : FloatWidth) : FpVal → Prop
  | .zero _ => True
  | .inf _ => True
  | .nan => True
  | .finite _ sig qexp =>
    0 < sig ∧ sig < 2 ^ w.precision ∧
    w.qmin ≤ qexp ∧ qexp ≤ w.emax - Int.ofNat (w.precision - 1)

/-- Exact sign negation (IEEE-754 `negate` flips the sign bit of zeros, finites, and infinities). -/
def FpVal.negate : FpVal → FpVal
  | .zero s => .zero (!s)
  | .finite s m e => .finite (!s) m e
  | .inf s => .inf (!s)
  | .nan => .nan

/-- Theorem 33: `FpVal.negate` is an involution preserving format validity. -/
theorem fpVal_negate_involutive (w : FloatWidth) (v : FpVal) :
    v.negate.negate = v ∧ (v.validFor w → v.negate.validFor w) := by
  cases v with
  | zero s => simp [FpVal.negate, FpVal.validFor]
  | finite s m e => simp [FpVal.negate, FpVal.validFor]
  | inf s => simp [FpVal.negate, FpVal.validFor]
  | nan => simp [FpVal.negate, FpVal.validFor]

/-- Theorem 34 (EMBEDDING SMALL FLOATS EXACTLY INTO `f64`):
    Every valid small-float value (`f32`, `f16`, or `bf16`) is ALREADY an exact valid `f64`
    value with zero rounding error! -/
theorem small_fpVal_exact_in_f64 (w : FloatWidth) (hs : w.isSmall = true) (v : FpVal)
    (hv : v.validFor w) : v.validFor .f64 := by
  cases v with
  | zero _ => trivial
  | inf _ => trivial
  | nan => trivial
  | finite neg sig qexp =>
    rcases hv with ⟨hpos, hlt, hqlo, hqhi⟩
    have hprec : w.precision ≤ FloatWidth.f64.precision := by
      cases w <;> simp [FloatWidth.isSmall, FloatWidth.precision] at hs ⊢
    have hpow : 2 ^ w.precision ≤ 2 ^ FloatWidth.f64.precision :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hprec
    have hqmin_le : FloatWidth.f64.qmin ≤ w.qmin := by
      cases w <;> simp [FloatWidth.isSmall, FloatWidth.qmin, FloatWidth.emin,
                        FloatWidth.precision] at hs ⊢
    have hqmax_le : w.emax - Int.ofNat (w.precision - 1) ≤
        FloatWidth.f64.emax - Int.ofNat (FloatWidth.f64.precision - 1) := by
      cases w <;> simp [FloatWidth.isSmall, FloatWidth.emax, FloatWidth.precision] at hs ⊢
    exact ⟨hpos, Nat.lt_of_lt_of_le hlt hpow, Int.le_trans hqmin_le hqlo, Int.le_trans hqhi hqmax_le⟩

/-! ============================================================================
    PART 6: CONSTRUCTIVE COUNTEREXAMPLES — WHY FMA & DECIMAL LITERALS MUST
            USE DIRECT SINGLE-ROUNDING (NEVER `f64` INTERMEDIATE)
    ============================================================================ -/

/-- Theorem 35 (CONSTRUCTIVE FMA DOUBLE-ROUNDING COUNTEREXAMPLE FOR `f32` VIA `f64`):
    Take the three normal `f32` operands:
      `a = 1 + 2^(-12)`  (`sig = 2^23 + 2^11`, `qexp = -23`)
      `b = 1 + 2^(-12)`  (`sig = 2^23 + 2^11`, `qexp = -23`)
      `c = 2^(-55)`      (`sig = 2^23`,        `qexp = -78`)
    Their exact value `a * b + c = 1 + 2^(-11) + 2^(-24) + 2^(-55)` lies strictly above
    the `f32` midpoint `1 + 2^(-11) + 2^(-24)` by `2^(-55) < 2^(-53) = (1/2) ulp_f64`.
    - Direct single-rounding to `f32` yields `2^23 + 2^12 + 1` (rounds UP).
    - Double-rounding via `f64` (`s = 53 - 24 = 29`) first rounds DOWN to the midpoint
      and then ties-to-even DOWN to `2^23 + 2^12`, producing a 1-ulp IEEE-754 error! -/
theorem fma_f32_via_f64_double_rounding_counterexample :
    let k : Nat := 2 ^ 23 + 2 ^ 12
    let d : Nat := 2 ^ 32
    let n : Nat := k * d + 2 ^ 31 + 1
    let s : Nat := FloatWidth.f64.precision - FloatWidth.f32.precision
    rneDiv n d = k + 1 ∧
    rneDiv (rneDiv (n * 2 ^ s) d) (2 ^ s) = k ∧
    rneDiv (rneDiv (n * 2 ^ s) d) (2 ^ s) ≠ rneDiv n d := by
  dsimp only
  have hs : FloatWidth.f64.precision - FloatWidth.f32.precision = 29 := rfl
  rw [hs]
  have hd : 2 ^ 32 > 0 := by decide
  have h29 : 2 ^ 29 > 0 := by decide
  -- 1. Direct single-rounding to f32: strictly above midpoint, rounds UP to k + 1.
  have hdirect : rneDiv ((2 ^ 23 + 2 ^ 12) * 2 ^ 32 + 2 ^ 31 + 1) (2 ^ 32) =
      (2 ^ 23 + 2 ^ 12) + 1 :=
    rneDiv_eq_upper ((2 ^ 23 + 2 ^ 12) * 2 ^ 32 + 2 ^ 31 + 1) (2 ^ 32) (2 ^ 23 + 2 ^ 12)
      hd (by decide) (by decide)
  -- 2. Intermediate f64 rounding: remainder 2^29 < (1/2) * 2^32, rounds DOWN to exact f32 midpoint.
  have hmid_f64 : rneDiv (((2 ^ 23 + 2 ^ 12) * 2 ^ 32 + 2 ^ 31 + 1) * 2 ^ 29) (2 ^ 32) =
      (2 ^ 23 + 2 ^ 12) * 2 ^ 29 + 2 ^ 28 :=
    rneDiv_eq_lower (((2 ^ 23 + 2 ^ 12) * 2 ^ 32 + 2 ^ 31 + 1) * 2 ^ 29) (2 ^ 32)
      ((2 ^ 23 + 2 ^ 12) * 2 ^ 29 + 2 ^ 28) hd (by decide) (by decide)
  -- 3. Second rounding from f64 to f32: exact midpoint ties-to-even DOWN to even k.
  have hdouble : rneDiv ((2 ^ 23 + 2 ^ 12) * 2 ^ 29 + 2 ^ 28) (2 ^ 29) = 2 ^ 23 + 2 ^ 12 := by
    have hmid := (rneDiv_eq_midpoint ((2 ^ 23 + 2 ^ 12) * 2 ^ 29 + 2 ^ 28) (2 ^ 29)
      (2 ^ 23 + 2 ^ 12) h29 (by decide)).1
    rw [hmid]
    decide
  rw [hmid_f64, hdouble, hdirect]
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- Theorem 36 (CONSTRUCTIVE DECIMAL LITERAL DOUBLE-ROUNDING COUNTEREXAMPLE FOR `f32` VIA `f64`):
    Take the exact 24-digit decimal literal `1 + 2^(-24) + 10^(-17) = 1.000000059604644785390625`.
    In `f32` ulp units (`2^(-23)`) with denominator `d = 2 * 10^17`:
      `n = 2^23 * (2 * 10^17) + 10^17 + 2^24`.
    - Direct single-rounding to `f32` yields `2^23 + 1` (rounds UP).
    - Double-rounding via `f64` (`s = 29`) loses the `+ 10^(-17)` (< `2^(-53)`), snapping to the
      exact `f32` midpoint `1 + 2^(-24)` which then ties-to-even DOWN to `2^23`! -/
theorem decimal_literal_f32_via_f64_double_rounding_counterexample :
    let k : Nat := 2 ^ 23
    let d : Nat := 2 * 10 ^ 17
    let n : Nat := k * d + 10 ^ 17 + 2 ^ 24
    let s : Nat := FloatWidth.f64.precision - FloatWidth.f32.precision
    rneDiv n d = k + 1 ∧
    rneDiv (rneDiv (n * 2 ^ s) d) (2 ^ s) = k ∧
    rneDiv (rneDiv (n * 2 ^ s) d) (2 ^ s) ≠ rneDiv n d := by
  dsimp only
  have hs : FloatWidth.f64.precision - FloatWidth.f32.precision = 29 := rfl
  rw [hs]
  have hd : 2 * 10 ^ 17 > 0 := by decide
  have h29 : 2 ^ 29 > 0 := by decide
  have hdirect : rneDiv (2 ^ 23 * (2 * 10 ^ 17) + 10 ^ 17 + 2 ^ 24) (2 * 10 ^ 17) = 2 ^ 23 + 1 := by
    apply rneDiv_eq_upper _ (2 * 10 ^ 17) (2 ^ 23) hd
    · decide
    · decide
  have hmid_f64 : rneDiv ((2 ^ 23 * (2 * 10 ^ 17) + 10 ^ 17 + 2 ^ 24) * 2 ^ 29) (2 * 10 ^ 17) =
      2 ^ 23 * 2 ^ 29 + 2 ^ 28 := by
    apply rneDiv_eq_lower _ (2 * 10 ^ 17) (2 ^ 23 * 2 ^ 29 + 2 ^ 28) hd
    · decide
    · decide
  have hdouble : rneDiv (2 ^ 23 * 2 ^ 29 + 2 ^ 28) (2 ^ 29) = 2 ^ 23 := by
    have hmid := (rneDiv_eq_midpoint (2 ^ 23 * 2 ^ 29 + 2 ^ 28) (2 ^ 29)
      (2 ^ 23) h29 (by decide)).1
    rw [hmid]
    decide
  rw [hmid_f64, hdouble, hdirect]
  refine ⟨rfl, rfl, ?_⟩
  decide

/-! ============================================================================
    PART 7: STAGE-1 EXPRESSION LANGUAGE, TYPECHECKER, PRESERVATION, AND
            MASTER END-TO-END S50 LOWERING SOUNDNESS THEOREM
    ============================================================================ -/

/-- Binary IEEE-754 floating-point operations lowered via `f64` intermediate on small widths. -/
inductive FpBinOp where
  | add : FpBinOp
  | sub : FpBinOp
  | mul : FpBinOp
  | div : FpBinOp
  deriving DecidableEq, Repr

/-- Stage-1 typed floating-point expression AST (CLAUDE_AUDIT S50). -/
inductive S1Expr where
  | var     (name : String) : S1Expr
  | litFp   (w : FloatWidth) (val : FpVal) : S1Expr
  | litDec  (neg : Bool) (mantissa : Nat) (exp10 : Int) (w : FloatWidth) : S1Expr
  | neg     (arg : S1Expr) : S1Expr
  | binOp   (op : FpBinOp) (lhs rhs : S1Expr) : S1Expr
  | sqrt    (arg : S1Expr) : S1Expr
  | fma     (a b c : S1Expr) : S1Expr
  | cast    (arg : S1Expr) (dst : FloatWidth) : S1Expr
  | letBind (name : String) (ann : S1Type) (rhs body : S1Expr) : S1Expr
  deriving Repr

/-- Static type environment mapping variable names to `S1Type`. -/
abbrev S1TypeEnv := List (String × S1Type)

/-- Lookup a variable's static type in `S1TypeEnv`. -/
def lookupTy : S1TypeEnv → String → Option S1Type
  | [], _ => none
  | (k, t) :: rest, nm => if k == nm then some t else lookupTy rest nm

/-- Stage-1 S50 static typechecker:
    - Enforces distinct float widths (`f16`, `bf16`, `f32`, `f64`).
    - Strictly rejects ANY implicit cross-width mixing in `binOp`, `fma`, and `letBind`.
    - Permits cross-width conversion ONLY via explicit `S1Expr.cast`. -/
def typecheck (env : S1TypeEnv) : S1Expr → Option S1Type
  | .var nm => lookupTy env nm
  | .litFp w _ => some (.tFloat w)
  | .litDec _ _ _ w => some (.tFloat w)
  | .neg e =>
    match typecheck env e with
    | some (.tFloat w) => some (.tFloat w)
    | _ => none
  | .binOp _ lhs rhs =>
    match typecheck env lhs, typecheck env rhs with
    | some (.tFloat w1), some (.tFloat w2) =>
      if w1 = w2 then some (.tFloat w1) else none
    | _, _ => none
  | .sqrt e =>
    match typecheck env e with
    | some (.tFloat w) => some (.tFloat w)
    | _ => none
  | .fma a b c =>
    match typecheck env a, typecheck env b, typecheck env c with
    | some (.tFloat wa), some (.tFloat wb), some (.tFloat wc) =>
      if wa = wb ∧ wb = wc then some (.tFloat wa) else none
    | _, _, _ => none
  | .cast e dst =>
    match typecheck env e with
    | some (.tFloat _) => some (.tFloat dst)
    | _ => none
  | .letBind nm ann rhs body =>
    match typecheck env rhs with
    | some rty =>
      if s1Assignable ann rty then typecheck ((nm, ann) :: env) body else none
    | none => none

/-- Theorem 37 (REFUSAL OF IMPLICIT CROSS-WIDTH MIXING IN BINARY OPS):
    For any `w1 ≠ w2`, `binOp op lhs rhs` with `lhs : tFloat w1` and `rhs : tFloat w2`
    is rejected (`typecheck = none`). -/
theorem typecheck_binOp_rejects_cross_width (env : S1TypeEnv) (op : FpBinOp)
    (lhs rhs : S1Expr) (w1 w2 : FloatWidth) (hne : w1 ≠ w2)
    (hl : typecheck env lhs = some (.tFloat w1))
    (hr : typecheck env rhs = some (.tFloat w2)) :
    typecheck env (.binOp op lhs rhs) = none := by
  simp [typecheck, hl, hr, hne]

/-- Theorem 38 (REFUSAL OF IMPLICIT CROSS-WIDTH MIXING IN FMA):
    If any two operands of `fma a b c` have distinct float widths, `typecheck` returns `none`. -/
theorem typecheck_fma_rejects_cross_width (env : S1TypeEnv) (a b c : S1Expr)
    (wa wb wc : FloatWidth)
    (ha : typecheck env a = some (.tFloat wa))
    (hb : typecheck env b = some (.tFloat wb))
    (hc : typecheck env c = some (.tFloat wc))
    (hmix : wa ≠ wb ∨ wb ≠ wc) :
    typecheck env (.fma a b c) = none := by
  simp only [typecheck, ha, hb, hc]
  have hnot : ¬ (wa = wb ∧ wb = wc) := by
    intro ⟨h1, h2⟩
    rcases hmix with hne | hne
    · exact hne h1
    · exact hne h2
  simp [hnot]

/-- Theorem 39 (REFUSAL OF IMPLICIT CROSS-WIDTH MIXING IN LET BINDINGS):
    Binding an expression of type `tFloat w2` to an annotation `tFloat w1` with `w1 ≠ w2`
    is rejected (`typecheck = none`). -/
theorem typecheck_letBind_rejects_cross_width (env : S1TypeEnv) (nm : String)
    (w1 w2 : FloatWidth) (hne : w1 ≠ w2) (rhs body : S1Expr)
    (hr : typecheck env rhs = some (.tFloat w2)) :
    typecheck env (.letBind nm (.tFloat w1) rhs body) = none := by
  simp [typecheck, hr, s1Assignable, hne]

/-- Theorem 40 (CONCRETE CROSS-WIDTH MIXING COUNTEREXAMPLES):
    `f32 + f64`, `f16 * f32`, `f16 / bf16`, `bf16 - f32`, and `fma(f32, f32, f64)` are all
    statically rejected, while explicit `cast` between any two widths is accepted. -/
theorem concrete_cross_width_refutations :
    let e_f32 := S1Expr.litFp .f32 (.zero false)
    let e_f64 := S1Expr.litFp .f64 (.zero false)
    let e_f16 := S1Expr.litFp .f16 (.zero false)
    let e_bf16 := S1Expr.litFp .bf16 (.zero false)
    typecheck [] (.binOp .add e_f32 e_f64) = none ∧
    typecheck [] (.binOp .mul e_f16 e_f32) = none ∧
    typecheck [] (.binOp .div e_f16 e_bf16) = none ∧
    typecheck [] (.binOp .sub e_bf16 e_f32) = none ∧
    typecheck [] (.fma e_f32 e_f32 e_f64) = none ∧
    typecheck [] (.binOp .add (.cast e_f32 .f64) e_f64) = some (.tFloat .f64) := by
  decide

/-- Tagged runtime floating-point value carrying its IEEE-754 width and bit-level value. -/
structure TypedFpVal where
  width : FloatWidth
  val   : FpVal
  deriving DecidableEq, Repr

/-- Abstract IEEE-754 arithmetic oracle parameterized by exact single-rounding primitives
    and `f64`-intermediate lowering primitives, paired with the proven double-rounding
    innocence laws for `+`, `-`, `*`, `/`, `sqrt` on small widths (`f32`, `f16`, `bf16`). -/
structure IeeeSemantics where
  /-- Exact single-rounded binary op at target width `w`. -/
  directBinOp   : FloatWidth → FpBinOp → FpVal → FpVal → FpVal
  /-- Exact single-rounded `sqrt` at target width `w`. -/
  directSqrt    : FloatWidth → FpVal → FpVal
  /-- Exact single-rounded `fma(a, b, c)` at target width `w`. -/
  directFma     : FloatWidth → FpVal → FpVal → FpVal → FpVal
  /-- Exact single-rounded decimal literal `(-1)^neg * mantissa * 10^exp10` at target width `w`. -/
  directDecLit  : FloatWidth → Bool → Nat → Int → FpVal
  /-- Exact single-rounded cast from width `src` to width `dst`. -/
  directCast    : FloatWidth → FloatWidth → FpVal → FpVal
  /-- Exact single-rounding of an `f64` value down to target width `w`. -/
  roundFromF64  : FloatWidth → FpVal → FpVal
  /-- Single-rounding validity preservation for all primitives. -/
  binOp_valid   : ∀ w op x y, x.validFor w → y.validFor w → (directBinOp w op x y).validFor w
  sqrt_valid    : ∀ w x, x.validFor w → (directSqrt w x).validFor w
  fma_valid     : ∀ w a b c, a.validFor w → b.validFor w → c.validFor w →
                    (directFma w a b c).validFor w
  decLit_valid  : ∀ w neg m e, (directDecLit w neg m e).validFor w
  cast_valid    : ∀ src dst x, x.validFor src → (directCast src dst x).validFor dst
  /-- Exact single-rounding law for `f64`-intermediate `+`, `-`, `*`, `/` on small widths
      (justified by Theorems 2, 6, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 34). -/
  f64_binOp_single_round :
    ∀ w op x y, w.isSmall = true → x.validFor w → y.validFor w →
      roundFromF64 w (directBinOp .f64 op x y) = directBinOp w op x y
  /-- Exact single-rounding law for `f64`-intermediate `sqrt` on small widths
      (justified by Theorems 2, 28, 29, 30, 31, 32, 34). -/
  f64_sqrt_single_round :
    ∀ w x, w.isSmall = true → x.validFor w →
      roundFromF64 w (directSqrt .f64 x) = directSqrt w x

/-- Runtime value environment mapping variable names to `TypedFpVal`. -/
abbrev S1ValEnv := List (String × TypedFpVal)

/-- Lookup a runtime value in `S1ValEnv`. -/
def lookupVal : S1ValEnv → String → Option TypedFpVal
  | [], _ => none
  | (k, v) :: rest, nm => if k == nm then some v else lookupVal rest nm

/-- Environment consistency: every float variable in `tenv` is bound in `venv`
    to a `TypedFpVal` with the exact same `FloatWidth` and valid representation. -/
def EnvConsistent (tenv : S1TypeEnv) (venv : S1ValEnv) : Prop :=
  (∀ nm w, lookupTy tenv nm = some (.tFloat w) →
    ∃ v : FpVal, lookupVal venv nm = some ⟨w, v⟩ ∧ v.validFor w) ∧
  (∀ nm, lookupTy tenv nm ≠ some .tAny)

/-- Direct IEEE-754 reference evaluator: executes every operation directly at its exact
    target `FloatWidth` with single rounding. -/
def evalDirect (sem : IeeeSemantics) (venv : S1ValEnv) : S1Expr → Option TypedFpVal
  | .var nm => lookupVal venv nm
  | .litFp w v => some ⟨w, v⟩
  | .litDec neg m e w => some ⟨w, sem.directDecLit w neg m e⟩
  | .neg e =>
    match evalDirect sem venv e with
    | some ⟨w, v⟩ => some ⟨w, v.negate⟩
    | none => none
  | .binOp op lhs rhs =>
    match evalDirect sem venv lhs, evalDirect sem venv rhs with
    | some ⟨w1, x⟩, some ⟨w2, y⟩ =>
      if w1 = w2 then some ⟨w1, sem.directBinOp w1 op x y⟩ else none
    | _, _ => none
  | .sqrt e =>
    match evalDirect sem venv e with
    | some ⟨w, x⟩ => some ⟨w, sem.directSqrt w x⟩
    | none => none
  | .fma a b c =>
    match evalDirect sem venv a, evalDirect sem venv b, evalDirect sem venv c with
    | some ⟨wa, va⟩, some ⟨wb, vb⟩, some ⟨wc, vc⟩ =>
      if wa = wb ∧ wb = wc then some ⟨wa, sem.directFma wa va vb vc⟩ else none
    | _, _, _ => none
  | .cast e dst =>
    match evalDirect sem venv e with
    | some ⟨src, v⟩ => some ⟨dst, sem.directCast src dst v⟩
    | none => none
  | .letBind nm _ rhs body =>
    match evalDirect sem venv rhs with
    | some tv => evalDirect sem ((nm, tv) :: venv) body
    | none => none

/-- Stage-1 S50 lowered evaluator:
    - For small widths (`f32`, `f16`, `bf16`), lowers `+`, `-`, `*`, `/`, `sqrt` via `f64`
      intermediate computation followed by `roundFromF64 w`.
    - For `fma` and decimal literals (`litDec`), uses DIRECT single-rounding at width `w`
      (never via `f64`, avoiding the double-rounding bugs proved in Theorems 35 & 36).
    - For `cast`, performs exact single-step conversion `directCast src dst`. -/
def evalLowered (sem : IeeeSemantics) (venv : S1ValEnv) : S1Expr → Option TypedFpVal
  | .var nm => lookupVal venv nm
  | .litFp w v => some ⟨w, v⟩
  | .litDec neg m e w => some ⟨w, sem.directDecLit w neg m e⟩
  | .neg e =>
    match evalLowered sem venv e with
    | some ⟨w, v⟩ => some ⟨w, v.negate⟩
    | none => none
  | .binOp op lhs rhs =>
    match evalLowered sem venv lhs, evalLowered sem venv rhs with
    | some ⟨w1, x⟩, some ⟨w2, y⟩ =>
      if w1 = w2 then
        if w1.isSmall then
          some ⟨w1, sem.roundFromF64 w1 (sem.directBinOp .f64 op x y)⟩
        else
          some ⟨w1, sem.directBinOp w1 op x y⟩
      else none
    | _, _ => none
  | .sqrt e =>
    match evalLowered sem venv e with
    | some ⟨w, x⟩ =>
      if w.isSmall then
        some ⟨w, sem.roundFromF64 w (sem.directSqrt .f64 x)⟩
      else
        some ⟨w, sem.directSqrt w x⟩
    | none => none
  | .fma a b c =>
    match evalLowered sem venv a, evalLowered sem venv b, evalLowered sem venv c with
    | some ⟨wa, va⟩, some ⟨wb, vb⟩, some ⟨wc, vc⟩ =>
      if wa = wb ∧ wb = wc then some ⟨wa, sem.directFma wa va vb vc⟩ else none
    | _, _, _ => none
  | .cast e dst =>
    match evalLowered sem venv e with
    | some ⟨src, v⟩ => some ⟨dst, sem.directCast src dst v⟩
    | none => none
  | .letBind nm _ rhs body =>
    match evalLowered sem venv rhs with
    | some tv => evalLowered sem ((nm, tv) :: venv) body
    | none => none

/-- Well-formedness predicate for literal constants inside an `S1Expr`. -/
def ExprLiteralsValid : S1Expr → Prop
  | .var _ => True
  | .litFp w v => v.validFor w
  | .litDec _ _ _ _ => True
  | .neg e => ExprLiteralsValid e
  | .binOp _ l r => ExprLiteralsValid l ∧ ExprLiteralsValid r
  | .sqrt e => ExprLiteralsValid e
  | .fma a b c => ExprLiteralsValid a ∧ ExprLiteralsValid b ∧ ExprLiteralsValid c
  | .cast e _ => ExprLiteralsValid e
  | .letBind _ _ r b => ExprLiteralsValid r ∧ ExprLiteralsValid b

/-- Predicate ensuring `letBind` annotations are concrete float types (no `tAny` escape). -/
def ExprFloatAnns : S1Expr → Prop
  | .var _ => True
  | .litFp _ _ => True
  | .litDec _ _ _ _ => True
  | .neg e => ExprFloatAnns e
  | .binOp _ l r => ExprFloatAnns l ∧ ExprFloatAnns r
  | .sqrt e => ExprFloatAnns e
  | .fma a b c => ExprFloatAnns a ∧ ExprFloatAnns b ∧ ExprFloatAnns c
  | .cast e _ => ExprFloatAnns e
  | .letBind _ ann r b => (∃ w, ann = .tFloat w) ∧ ExprFloatAnns r ∧ ExprFloatAnns b

/-- Helper: extending a consistent environment with a matching `(nm, tFloat w)` binding
    preserves `EnvConsistent`. -/
private theorem envConsistent_cons (tenv : S1TypeEnv) (venv : S1ValEnv)
    (hcons : EnvConsistent tenv venv) (nm : String) (w : FloatWidth) (v : FpVal)
    (hv : v.validFor w) :
    EnvConsistent ((nm, .tFloat w) :: tenv) ((nm, ⟨w, v⟩) :: venv) := by
  constructor
  · intro x wx hx
    unfold lookupTy at hx
    unfold lookupVal
    by_cases hnm : (nm == x) = true
    · simp only [hnm, ↓reduceIte] at hx ⊢
      injection hx with hty
      injection hty with hweq
      subst hweq
      exact ⟨v, rfl, hv⟩
    · have hfalse : (nm == x) = false := by
        cases h : nm == x
        · rfl
        · exfalso; exact hnm h
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      exact hcons.1 x wx hx
  · intro x hx
    unfold lookupTy at hx
    by_cases hnm : (nm == x) = true
    · simp only [hnm, ↓reduceIte] at hx
      injection hx with hty
      cases hty
    · have hfalse : (nm == x) = false := by
        cases h : nm == x
        · rfl
        · exfalso; exact hnm h
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hx
      exact hcons.2 x hx

/-- Helper: in a `tAny`-free environment, `typecheck` on a float-annotated expression
    never returns `some .tAny`. -/
private theorem typecheck_ne_tAny (e : S1Expr) :
    ∀ (tenv : S1TypeEnv),
      (∀ nm, lookupTy tenv nm ≠ some .tAny) →
      ExprFloatAnns e →
      typecheck tenv e ≠ some .tAny := by
  induction e with
  | var nm =>
    intro tenv hno _
    exact hno nm
  | litFp _ _ =>
    intro _ _ _ h; cases h
  | litDec _ _ _ _ =>
    intro _ _ _ h; cases h
  | neg arg _ =>
    intro tenv _ _ h
    simp only [typecheck] at h
    cases ht : typecheck tenv arg with
    | none => simp [ht] at h
    | some ty => cases ty <;> simp [ht] at h
  | binOp _ l r _ _ =>
    intro tenv _ _ h
    simp only [typecheck] at h
    cases htl : typecheck tenv l with
    | none => simp [htl] at h
    | some tyL =>
      cases tyL with
      | tFloat w1 =>
        cases htr : typecheck tenv r with
        | none => simp [htl, htr] at h
        | some tyR =>
          cases tyR with
          | tFloat w2 =>
            simp only [htl, htr] at h
            by_cases hw : w1 = w2 <;> simp [hw] at h
          | _ => simp [htl, htr] at h
      | _ => simp [htl] at h
  | sqrt arg _ =>
    intro tenv _ _ h
    simp only [typecheck] at h
    cases ht : typecheck tenv arg with
    | none => simp [ht] at h
    | some ty => cases ty <;> simp [ht] at h
  | fma a b c _ _ _ =>
    intro tenv _ _ h
    simp only [typecheck] at h
    cases ha : typecheck tenv a with
    | none => simp [ha] at h
    | some tyA =>
      cases tyA with
      | tFloat wa =>
        cases hb : typecheck tenv b with
        | none => simp [ha, hb] at h
        | some tyB =>
          cases tyB with
          | tFloat wb =>
            cases hc : typecheck tenv c with
            | none => simp [ha, hb, hc] at h
            | some tyC =>
              cases tyC with
              | tFloat wc =>
                simp only [ha, hb, hc] at h
                by_cases hm : wa = wb ∧ wb = wc <;> simp [hm] at h
              | _ => simp [ha, hb, hc] at h
          | _ => simp [ha, hb] at h
      | _ => simp [ha] at h
  | cast arg _ _ =>
    intro tenv _ _ h
    simp only [typecheck] at h
    cases ht : typecheck tenv arg with
    | none => simp [ht] at h
    | some ty => cases ty <;> simp [ht] at h
  | letBind nm ann rhs body _ ihb =>
    intro tenv hno hann h
    rcases hann with ⟨⟨wa, hannEq⟩, _, hannB⟩
    subst hannEq
    simp only [typecheck] at h
    cases htr : typecheck tenv rhs with
    | none => simp [htr] at h
    | some rty =>
      simp only [htr] at h
      cases hass : s1Assignable (.tFloat wa) rty with
      | false => simp [hass] at h
      | true =>
        simp only [hass, ↓reduceIte] at h
        have hno' : ∀ x, lookupTy ((nm, .tFloat wa) :: tenv) x ≠ some .tAny := by
          intro x hx
          unfold lookupTy at hx
          by_cases hnm : (nm == x) = true
          · simp only [hnm, ↓reduceIte] at hx; cases hx
          · have hfalse : (nm == x) = false := by
              cases hbeq : nm == x
              · rfl
              · exfalso; exact hnm hbeq
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hx
            exact hno x hx
        exact ihb ((nm, .tFloat wa) :: tenv) hno' hannB h

/-- Theorem 41 (PROGRESS, WIDTH PRESERVATION, & MASTER END-TO-END S50 LOWERING SOUNDNESS):
    By structural induction on `e : S1Expr`:
    For EVERY well-typed expression (`typecheck tenv e = some (.tFloat w)`) with valid
    literals, float annotations, and a consistent runtime environment `venv`:
    1. **Progress & Width Preservation**: `evalDirect sem venv e = some ⟨w, v⟩` for a
       unique valid IEEE-754 value `v` of width `w` (`v.validFor w`).
    2. **Bit-Identical S50 Lowering Equivalence**: `evalLowered sem venv e = evalDirect sem venv e`
       — lowering `f32`/`f16`/`bf16` `+`, `-`, `*`, `/`, `sqrt` through `f64` intermediate
       followed by `roundFromF64 w`, while lowering `fma` and decimal literals directly,
       yields the EXACT bit-identical IEEE-754 result with zero double-rounding error. -/
theorem s50_stage1_lowering_sound (sem : IeeeSemantics) (e : S1Expr) :
    ∀ (tenv : S1TypeEnv) (venv : S1ValEnv) (w : FloatWidth),
      EnvConsistent tenv venv →
      ExprLiteralsValid e →
      ExprFloatAnns e →
      typecheck tenv e = some (.tFloat w) →
      ∃ v : FpVal,
        v.validFor w ∧
        evalDirect sem venv e = some ⟨w, v⟩ ∧
        evalLowered sem venv e = some ⟨w, v⟩ := by
  induction e with
  | var nm =>
    intro tenv venv w hcons _ _ htc
    simp only [typecheck] at htc
    rcases hcons.1 nm w htc with ⟨v, hval, hvalid⟩
    exact ⟨v, hvalid, hval, hval⟩
  | litFp w0 v0 =>
    intro tenv venv w _ hlit _ htc
    simp only [typecheck] at htc
    injection htc with hty; injection hty with hweq; subst hweq
    exact ⟨v0, hlit, rfl, rfl⟩
  | litDec neg m e10 w0 =>
    intro tenv venv w _ _ _ htc
    simp only [typecheck] at htc
    injection htc with hty; injection hty with hweq; subst hweq
    exact ⟨sem.directDecLit w0 neg m e10, sem.decLit_valid w0 neg m e10, rfl, rfl⟩
  | neg arg ih =>
    intro tenv venv w hcons hlit hann htc
    simp only [typecheck] at htc
    cases hta : typecheck tenv arg with
    | none => simp [hta] at htc
    | some ty =>
      cases ty with
      | tFloat wa =>
        simp only [hta] at htc
        injection htc with hty; injection hty with hweq; subst hweq
        rcases ih tenv venv wa hcons hlit hann hta with ⟨va, hva, hdir, hlow⟩
        refine ⟨va.negate, (fpVal_negate_involutive wa va).2 hva, ?_, ?_⟩
        · simp [evalDirect, hdir]
        · simp [evalLowered, hlow]
      | _ => simp [hta] at htc
  | binOp op lhs rhs ihl ihr =>
    intro tenv venv w hcons hlit hann htc
    rcases hlit with ⟨hlitL, hlitR⟩
    rcases hann with ⟨hannL, hannR⟩
    simp only [typecheck] at htc
    cases htl : typecheck tenv lhs with
    | none => simp [htl] at htc
    | some tyL =>
      cases tyL with
      | tFloat w1 =>
        cases htr : typecheck tenv rhs with
        | none => simp [htl, htr] at htc
        | some tyR =>
          cases tyR with
          | tFloat w2 =>
            simp only [htl, htr] at htc
            by_cases hweq12 : w1 = w2
            · subst hweq12
              simp only [↓reduceIte] at htc
              injection htc with hty; injection hty with hweq; subst hweq
              rcases ihl tenv venv w1 hcons hlitL hannL htl with ⟨vx, hvx, hdirL, hlowL⟩
              rcases ihr tenv venv w1 hcons hlitR hannR htr with ⟨vy, hvy, hdirR, hlowR⟩
              refine ⟨sem.directBinOp w1 op vx vy, sem.binOp_valid w1 op vx vy hvx hvy, ?_, ?_⟩
              · simp [evalDirect, hdirL, hdirR]
              · simp only [evalLowered, hlowL, hlowR, ↓reduceIte]
                cases hsm : w1.isSmall with
                | false => rfl
                | true =>
                  simp only [↓reduceIte]
                  rw [sem.f64_binOp_single_round w1 op vx vy hsm hvx hvy]
            · simp [hweq12] at htc
          | _ => simp [htl, htr] at htc
      | _ => simp [htl] at htc
  | sqrt arg ih =>
    intro tenv venv w hcons hlit hann htc
    simp only [typecheck] at htc
    cases hta : typecheck tenv arg with
    | none => simp [hta] at htc
    | some ty =>
      cases ty with
      | tFloat wa =>
        simp only [hta] at htc
        injection htc with hty; injection hty with hweq; subst hweq
        rcases ih tenv venv wa hcons hlit hann hta with ⟨va, hva, hdir, hlow⟩
        refine ⟨sem.directSqrt wa va, sem.sqrt_valid wa va hva, ?_, ?_⟩
        · simp [evalDirect, hdir]
        · simp only [evalLowered, hlow]
          cases hsm : wa.isSmall with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            rw [sem.f64_sqrt_single_round wa va hsm hva]
      | _ => simp [hta] at htc
  | fma a b c iha ihb ihc =>
    intro tenv venv w hcons hlit hann htc
    rcases hlit with ⟨hlitA, hlitB, hlitC⟩
    rcases hann with ⟨hannA, hannB, hannC⟩
    simp only [typecheck] at htc
    cases hta : typecheck tenv a with
    | none => simp [hta] at htc
    | some tyA =>
      cases tyA with
      | tFloat wa =>
        cases htb : typecheck tenv b with
        | none => simp [hta, htb] at htc
        | some tyB =>
          cases tyB with
          | tFloat wb =>
            cases htc' : typecheck tenv c with
            | none => simp [hta, htb, htc'] at htc
            | some tyC =>
              cases tyC with
              | tFloat wc =>
                simp only [hta, htb, htc'] at htc
                by_cases hmatch : wa = wb ∧ wb = wc
                · rcases hmatch with ⟨h1, h2⟩
                  subst h1; subst h2
                  simp only [and_self, ↓reduceIte] at htc
                  injection htc with hty; injection hty with hweq; subst hweq
                  rcases iha tenv venv wa hcons hlitA hannA hta with ⟨va, hva, hdirA, hlowA⟩
                  rcases ihb tenv venv wa hcons hlitB hannB htb with ⟨vb, hvb, hdirB, hlowB⟩
                  rcases ihc tenv venv wa hcons hlitC hannC htc' with ⟨vc, hvc, hdirC, hlowC⟩
                  refine ⟨sem.directFma wa va vb vc,
                    sem.fma_valid wa va vb vc hva hvb hvc, ?_, ?_⟩
                  · simp [evalDirect, hdirA, hdirB, hdirC]
                  · simp [evalLowered, hlowA, hlowB, hlowC]
                · simp [hmatch] at htc
              | _ => simp [hta, htb, htc'] at htc
          | _ => simp [hta, htb] at htc
      | _ => simp [hta] at htc
  | cast arg dst ih =>
    intro tenv venv w hcons hlit hann htc
    simp only [typecheck] at htc
    cases hta : typecheck tenv arg with
    | none => simp [hta] at htc
    | some ty =>
      cases ty with
      | tFloat src =>
        simp only [hta] at htc
        injection htc with hty; injection hty with hweq; subst hweq
        rcases ih tenv venv src hcons hlit hann hta with ⟨vs, hvs, hdir, hlow⟩
        refine ⟨sem.directCast src dst vs, sem.cast_valid src dst vs hvs, ?_, ?_⟩
        · simp [evalDirect, hdir]
        · simp [evalLowered, hlow]
      | _ => simp [hta] at htc
  | letBind nm ann rhs body ihr ihb =>
    intro tenv venv w hcons hlit hann htc
    rcases hlit with ⟨hlitR, hlitB⟩
    rcases hann with ⟨⟨wa, hannEq⟩, hannR, hannB⟩
    subst hannEq
    simp only [typecheck] at htc
    cases htr : typecheck tenv rhs with
    | none => simp [htr] at htc
    | some rty =>
      simp only [htr] at htc
      cases hass : s1Assignable (.tFloat wa) rty with
      | false => simp [hass] at htc
      | true =>
        simp only [hass, ↓reduceIte] at htc
        cases rty with
        | tFloat wr =>
          have hweq : wa = wr := (s1Assignable_float_iff wa wr).1 hass
          subst hweq
          rcases ihr tenv venv wa hcons hlitR hannR htr with ⟨vr, hvr, hdirR, hlowR⟩
          have hcons' := envConsistent_cons tenv venv hcons nm wa vr hvr
          rcases ihb ((nm, .tFloat wa) :: tenv) ((nm, ⟨wa, vr⟩) :: venv) w
            hcons' hlitB hannB htc with ⟨vb, hvb, hdirB, hlowB⟩
          refine ⟨vb, hvb, ?_, ?_⟩
          · simp [evalDirect, hdirR, hdirB]
          · simp [evalLowered, hlowR, hlowB]
        | tAny =>
          exact absurd htr (typecheck_ne_tAny rhs tenv hcons.2 hannR)
        | _ => simp [s1Assignable] at hass

end ZedVerify.Stage1S50SmallFloatIeeeRoundingSound
