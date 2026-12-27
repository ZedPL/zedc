/-
  Wave 62 — Stage 1 S50 Distinct IEEE-754 Float Widths (`f64`, `f32`, `f16`, `bf16`),
  Strict Non-Mixing, Absence of Double Rounding via `f64` Promotion, and Fail-Closed
  Sub-16-Bit Rejection Soundness (`verify/lean/Stage1S50FloatWidthIeeeRoundSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1` & `CLAUDE_AUDIT S50`):
  This file is a standalone, zero-trust Lean 4.36.0 formalization of the Zed Stage-1
  compiler's IEEE-754 floating-point width discipline and lowering semantics:
    1. Distinct IEEE-754 binary floating-point widths (`f64`, `f32`, `f16`, `bf16`)
       with exact bit-width, significand precision `p`, exponent bit-width, bias,
       normal exponent bounds `[emin, emax]`, and subnormal quantum `eminSubnormal`.
    2. Fail-closed surface float type resolution aligned with
       `zed/selfhost/stage1_driver/s1_type_res.zed`: rejecting all 12 sub-16-bit
       floating-point names (`bf8`, `f4e2m1`, `fp4`, `e2m1`, `f6e2m3`, `f6e3m2`,
       `f8e4m3`, `f8e4m3fn`, `f8e4m3fnuz`, `f8e5m2`, `f8e8m0`, `e8m0`) and
       unsupported extended widths (`tf32`, `f128`) rather than silently collapsing
       them to `f64`, while preserving C15 `Map`/`Set` key float rejection across all
       four distinct widths.
    3. Exact constructive IEEE-754 round-to-nearest-ties-to-even (`RN`) on exact
       non-negative rational fractions `N / D` and signed dyadics, together with the
       general **Double-Rounding Avoidance Criterion** for precision gap `d ≥ 2`:
       proving that two-step rounding (`RN` to `P = p + d` bits, then `RN` to `p`
       bits) equals direct single rounding to `p` bits whenever the exact value never
       falls strictly within `1/2` intermediate ulp of a target midpoint.
    4. Constructive proofs of **absence of double rounding** for all five IEEE-754
       arithmetic operations (`+`, `-`, `*`, `/`, `sqrt`) when operands of width
       `w ∈ {f32, f16, bf16}` (`p ∈ {24, 11, 8}`) are promoted to `f64` (`P = 53`,
       satisfying `P ≥ 2p + 2`), computed in `f64`, and rounded back to `w`:
         - Exact embedding of all finite normal and subnormal `w`-values into normal `f64`;
         - Absence of intermediate `f64` overflow and underflow for `+`, `-`, `*`, `/`, `sqrt`;
         - Exactness of `f64` multiplication (`2p ≤ 48 < 53`);
         - Exactness or strict midpoint-separation for `f64` addition and subtraction;
         - Strict midpoint-separation for division (`|q - M| > 2^{-2p} > 2^{-P}`);
         - Strict midpoint-separation for square root (`|√a - M| > 2^{-(2p+2)} ≥ 2^{-P}`).
    5. Stage-1 static typechecker enforcing strict S50 float-width non-mixing across
       binary arithmetic, comparisons, `if`/`else` branches, `let` bindings, function
       calls, and homogeneous arrays, with explicit `castFloat` as the sole width
       conversion mechanism; plus Progress, Width Preservation, and the End-to-End
       S50 Lowering Equivalence Theorem (`evalLowered = evalDirect`).
    6. Executable negative counterexample refutation theorems proving why:
         - the buggy pre-S50 `is_builtin_f64_ty` collapse silently accepts mixed-width
           and sub-16-bit expressions;
         - insufficient intermediate precision (`P < 2p + 2`, e.g. `bf16` via `f16` or
           general `d = 2` midpoint-adjacent values) causes real double-rounding errors;
         - arbitrary decimal literals can double-round through `f64 → f32`, justifying
           direct single-rounding for literals;
         - sub-16-bit formats violate standard IEEE-754 exponent/significand invariants;
         - width-blind `key_ty_has_float` (checking only `f64`) unsoundly admits
           `Map(f16, int)` and `Set(bf16)`.

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`,
  zero `implemented_by`, zero `extern`, zero `partial`, zero `native_decide`, zero
  `Lean.ofReduceBool`. Verified under `lean --trust=0 -DwarningAsError=true` and
  `leanchecker`.
-/

namespace ZedVerify.Stage1S50FloatWidthIeeeRoundSound

/-! ## 1. Distinct IEEE-754 Binary Float Widths & Exact Format Parameters -/

/-- The four distinct Stage-1 IEEE-754 binary floating-point widths mandated by
    `CLAUDE_AUDIT S50`. Every width is a distinct type tag; no two widths alias. -/
inductive FloatWidth where
  | f64
  | f32
  | f16
  | bf16
  deriving DecidableEq, Repr

/-- Total storage bit width (`1 + expBits + (precision - 1)`). -/
def FloatWidth.totalBits : FloatWidth → Nat
  | .f64  => 64
  | .f32  => 32
  | .f16  => 16
  | .bf16 => 16

/-- Significand precision `p` (including the implicit leading bit). -/
def FloatWidth.precision : FloatWidth → Nat
  | .f64  => 53
  | .f32  => 24
  | .f16  => 11
  | .bf16 => 8

/-- Stored trailing significand (mantissa) bit count `p - 1`. -/
def FloatWidth.mantissaBits (w : FloatWidth) : Nat :=
  w.precision - 1

/-- Exponent field bit width. -/
def FloatWidth.expBits : FloatWidth → Nat
  | .f64  => 11
  | .f32  => 8
  | .f16  => 5
  | .bf16 => 8

/-- Exponent bias `2^(expBits - 1) - 1`. -/
def FloatWidth.expBias : FloatWidth → Int
  | .f64  => 1023
  | .f32  => 127
  | .f16  => 15
  | .bf16 => 127

/-- Minimum normal unbiased exponent `emin = 1 - expBias`. -/
def FloatWidth.emin : FloatWidth → Int
  | .f64  => -1022
  | .f32  => -126
  | .f16  => -14
  | .bf16 => -126

/-- Maximum finite normal unbiased exponent `emax = expBias`. -/
def FloatWidth.emax : FloatWidth → Int
  | .f64  => 1023
  | .f32  => 127
  | .f16  => 15
  | .bf16 => 127

/-- Quantum exponent of the smallest positive subnormal number:
    `eminSubnormal w = emin w - (precision w - 1)`. -/
def FloatWidth.eminSubnormal (w : FloatWidth) : Int :=
  w.emin - Int.ofNat (w.precision - 1)

/-- Precision gap `d = precision f64 - precision w` when promoting `w` to `f64`. -/
def FloatWidth.gapToF64 (w : FloatWidth) : Nat :=
  FloatWidth.f64.precision - w.precision

/-- Predicate identifying the narrow IEEE-754 widths (`f32`, `f16`, `bf16`) that
    lower via exact promotion to `f64` followed by single rounding back to `w`. -/
def FloatWidth.isNarrow (w : FloatWidth) : Bool :=
  match w with
  | .f64  => false
  | .f32  => true
  | .f16  => true
  | .bf16 => true

/-- Fundamental IEEE-754 bit-budget identity: `totalBits = 1 + expBits + mantissaBits`. -/
theorem FloatWidth.bit_budget_exact (w : FloatWidth) :
    w.totalBits = 1 + w.expBits + w.mantissaBits := by
  cases w <;> rfl

/-- All supported Stage-1 float widths are at least 16 bits wide. -/
theorem FloatWidth.totalBits_ge_16 (w : FloatWidth) : 16 ≤ w.totalBits := by
  cases w <;> decide

/-- All supported Stage-1 float widths have precision at least 8 bits. -/
theorem FloatWidth.precision_ge_8 (w : FloatWidth) : 8 ≤ w.precision := by
  cases w <;> decide

/-- `emax = expBias` for every supported IEEE-754 width. -/
theorem FloatWidth.emax_eq_bias (w : FloatWidth) : w.emax = w.expBias := by
  cases w <;> rfl

/-- `emin = 1 - expBias` for every supported IEEE-754 width. -/
theorem FloatWidth.emin_eq_one_sub_bias (w : FloatWidth) : w.emin = 1 - w.expBias := by
  cases w <;> rfl

/-- Exact subnormal quantum exponents for all four widths. -/
theorem FloatWidth.eminSubnormal_values :
    FloatWidth.f64.eminSubnormal = -1074 ∧
    FloatWidth.f32.eminSubnormal = -149 ∧
    FloatWidth.f16.eminSubnormal = -24 ∧
    FloatWidth.bf16.eminSubnormal = -133 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `f16` and `bf16` both have 16 total bits yet are distinct widths with distinct
    significand precisions (`11 ≠ 8`) and exponent ranges (`5 ≠ 8`). -/
theorem FloatWidth.f16_ne_bf16_same_storage :
    FloatWidth.f16.totalBits = FloatWidth.bf16.totalBits ∧
    FloatWidth.f16 ≠ FloatWidth.bf16 ∧
    FloatWidth.f16.precision ≠ FloatWidth.bf16.precision ∧
    FloatWidth.f16.expBits ≠ FloatWidth.bf16.expBits := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide

/-- Key Figueroa (1995) / Boldo-Melquiond (2008) double-rounding-free precision
    condition: for every narrow width `w ∈ {f32, f16, bf16}`, the `f64` significand
    precision `P = 53` satisfies `2 * p + 2 ≤ P`. -/
theorem FloatWidth.f64_double_rounding_free_precision (w : FloatWidth)
    (hw : w.isNarrow = true) :
    2 * w.precision + 2 ≤ FloatWidth.f64.precision := by
  cases w <;> simp [FloatWidth.isNarrow, FloatWidth.precision] at hw ⊢

/-- Equivalent formulation in terms of the precision gap `d = 53 - p`:
    for every narrow width `w`, `w.precision + 2 ≤ w.gapToF64` and `2 ≤ w.gapToF64`. -/
theorem FloatWidth.gapToF64_bounds (w : FloatWidth) (hw : w.isNarrow = true) :
    w.precision + 2 ≤ w.gapToF64 ∧ 2 ≤ w.gapToF64 ∧ w.precision + w.gapToF64 = 53 := by
  cases w <;> simp [FloatWidth.isNarrow, FloatWidth.precision, FloatWidth.gapToF64] at hw ⊢

/-- Every finite value (normal or subnormal) of any narrow width `w ∈ {f32, f16, bf16}`
    fits strictly inside the NORMAL exponent range of `f64` (`[-1022, 1023]`). -/
theorem FloatWidth.narrow_embeds_in_f64_normal (w : FloatWidth) (hw : w.isNarrow = true) :
    FloatWidth.f64.emin ≤ w.eminSubnormal ∧
    w.emax ≤ FloatWidth.f64.emax ∧
    w.precision < FloatWidth.f64.precision := by
  cases w <;> simp [FloatWidth.isNarrow, FloatWidth.emin, FloatWidth.emax,
    FloatWidth.eminSubnormal, FloatWidth.precision] at hw ⊢

/-- Intermediate `f64` non-overflow and non-underflow bounds for binary operations
    `+`, `-`, `*`, `/`, `sqrt` on any finite non-zero operands of narrow width `w`:
    - Product of two minimum subnormals (`2 * eminSubnormal w`) stays strictly above `emin f64`
      even with `f64`'s 53-bit significand (`2 * eminSubnormal w ≥ -298 > -1022`);
    - Product of two maximum finites (`2 * (emax w + 1)`) stays strictly below `emax f64`;
    - Extreme quotients (`eminSubnormal w - (emax w + 1)` and `(emax w + 1) - eminSubnormal w`)
      stay strictly inside `[emin f64, emax f64]`. -/
theorem FloatWidth.f64_intermediate_no_overflow_underflow (w : FloatWidth)
    (hw : w.isNarrow = true) :
    FloatWidth.f64.emin ≤ 2 * w.eminSubnormal ∧
    2 * (w.emax + 1) ≤ FloatWidth.f64.emax ∧
    FloatWidth.f64.emin ≤ w.eminSubnormal - (w.emax + 1) ∧
    (w.emax + 1) - w.eminSubnormal ≤ FloatWidth.f64.emax := by
  cases w <;> simp [FloatWidth.isNarrow, FloatWidth.emin, FloatWidth.emax,
    FloatWidth.eminSubnormal, FloatWidth.precision] at hw ⊢

/-! ## 2. Surface Float Type Resolution & Fail-Closed Sub-16-Bit Rejection (`s1_type_res.zed`) -/

/-- Surface floating-point type names modeled from `zed/selfhost/stage1_driver/s1_type_res.zed`
    (former helper is_builtin_f64_ty was refactored). -/
inductive SurfaceFloatName where
  -- Supported IEEE-754 widths (≥ 16-bit)
  | sf64
  | sfloat64
  | sfloat
  | sf32
  | sfloat32
  | sf16
  | sbf16
  -- Sub-16-bit formats (MUST be fail-closed rejected under CLAUDE_AUDIT S50)
  | sbf8
  | sf4e2m1
  | sfp4
  | se2m1
  | sf6e2m3
  | sf6e3m2
  | sf8e4m3
  | sf8e4m3fn
  | sf8e4m3fnuz
  | sf8e5m2
  | sf8e8m0
  | se8m0
  -- Unsupported non-standard / extended widths
  | stf32
  | sf128
  deriving DecidableEq, Repr

/-- Nominal bit width of each surface floating-point type name. -/
def SurfaceFloatName.bitWidth : SurfaceFloatName → Nat
  | .sf64        => 64
  | .sfloat64    => 64
  | .sfloat      => 64
  | .sf32        => 32
  | .sfloat32    => 32
  | .sf16        => 16
  | .sbf16       => 16
  | .sbf8        => 8
  | .sf4e2m1     => 4
  | .sfp4        => 4
  | .se2m1       => 4
  | .sf6e2m3     => 6
  | .sf6e3m2     => 6
  | .sf8e4m3     => 8
  | .sf8e4m3fn   => 8
  | .sf8e4m3fnuz => 8
  | .sf8e5m2     => 8
  | .sf8e8m0     => 8
  | .se8m0       => 8
  | .stf32       => 19
  | .sf128       => 128

/-- `true` iff the surface float type is a sub-16-bit format (`bitWidth < 16`). -/
def SurfaceFloatName.isSub16Bit (s : SurfaceFloatName) : Bool :=
  decide (s.bitWidth < 16)

/-- Diagnostic error returned by the S50 surface float type resolver. -/
inductive FloatResolveError where
  | unsupportedSub16Bit (name : SurfaceFloatName) (bits : Nat)
  | unsupportedExtendedWidth (name : SurfaceFloatName)
  deriving DecidableEq, Repr

/-- Sound S50 surface float type resolver:
    - Maps `f64`/`float64`/`float` → `.f64`, `f32`/`float32` → `.f32`,
      `f16` → `.f16`, `bf16` → `.bf16`.
    - Fail-closed rejects ALL sub-16-bit float formats (`< 16` bits) with
      `.unsupportedSub16Bit`.
    - Fail-closed rejects unsupported non-standard/extended formats (`tf32`, `f128`)
      with `.unsupportedExtendedWidth`. -/
def resolveSurfaceFloat : SurfaceFloatName → Except FloatResolveError FloatWidth
  | .sf64     => .ok .f64
  | .sfloat64 => .ok .f64
  | .sfloat   => .ok .f64
  | .sf32     => .ok .f32
  | .sfloat32 => .ok .f32
  | .sf16     => .ok .f16
  | .sbf16    => .ok .bf16
  | .stf32    => .error (.unsupportedExtendedWidth .stf32)
  | .sf128    => .error (.unsupportedExtendedWidth .sf128)
  | s         => .error (.unsupportedSub16Bit s s.bitWidth)

/-- Every sub-16-bit surface float name is unconditionally rejected fail-closed. -/
theorem resolveSurfaceFloat_rejects_all_sub16 (s : SurfaceFloatName)
    (hsub : s.isSub16Bit = true) :
    resolveSurfaceFloat s = .error (.unsupportedSub16Bit s s.bitWidth) := by
  cases s <;> simp [SurfaceFloatName.isSub16Bit, SurfaceFloatName.bitWidth,
    resolveSurfaceFloat] at hsub ⊢

/-- Conversely, every successfully resolved surface float name has `bitWidth ≥ 16`
    and its resolved `FloatWidth.totalBits` matches `s.bitWidth` exactly. -/
theorem resolveSurfaceFloat_ok_bitWidth (s : SurfaceFloatName) (w : FloatWidth)
    (hok : resolveSurfaceFloat s = .ok w) :
    16 ≤ s.bitWidth ∧ s.bitWidth = w.totalBits ∧ s.isSub16Bit = false := by
  cases s <;> simp [resolveSurfaceFloat] at hok <;> subst hok <;>
    simp [SurfaceFloatName.bitWidth, FloatWidth.totalBits, SurfaceFloatName.isSub16Bit]

/-- Distinct canonical surface names (`f64`, `f32`, `f16`, `bf16`) resolve to
    pairwise distinct `FloatWidth` tags. -/
theorem resolveSurfaceFloat_distinct_canonical :
    resolveSurfaceFloat .sf64 = .ok .f64 ∧
    resolveSurfaceFloat .sf32 = .ok .f32 ∧
    resolveSurfaceFloat .sf16 = .ok .f16 ∧
    resolveSurfaceFloat .sbf16 = .ok .bf16 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- No sub-16-bit format can ever resolve to `.ok w` for any `w`. -/
theorem resolveSurfaceFloat_sub16_never_ok (s : SurfaceFloatName) (w : FloatWidth)
    (hsub : s.isSub16Bit = true) :
    resolveSurfaceFloat s ≠ .ok w := by
  rw [resolveSurfaceFloat_rejects_all_sub16 s hsub]
  intro h
  cases h

/-! ## 3. Exact Constructive IEEE-754 Round-to-Nearest-Ties-to-Even (`RN`) -/

/-- Exact IEEE-754 Round-to-Nearest-Ties-to-Even (`RN`) of a non-negative rational
    fraction `num / den` (`den > 0`) to the nearest natural number.
    If `num = q * den + r` with `0 ≤ r < den`:
    - `2 * r < den` → `q` (strictly closer to `q`);
    - `2 * r > den` → `q + 1` (strictly closer to `q + 1`);
    - `2 * r = den` → `q` if `q` is even, else `q + 1` (exact midpoint tie-to-even). -/
def rnNat (num den : Nat) : Nat :=
  let q := num / den
  let r := num % den
  if 2 * r < den then q
  else if 2 * r > den then q + 1
  else if q % 2 == 0 then q
  else q + 1

/-- Round-to-Nearest-Ties-to-Even of a non-negative rational `num / den` (`den > 0`)
    to the nearest multiple of `step` (`step > 0`), returning the integer index `m`
    of the rounded grid point `m * step`.
    Scaling `num / den` by `1 / step` yields `num / (den * step)`, so `rnGrid` is
    literally `rnNat num (den * step)`. -/
def rnGrid (step num den : Nat) : Nat :=
  rnNat num (den * step)

/-- Two-step (double) rounding of `num / den` (`den > 0`):
    1. First round `num / den` to the intermediate integer grid (`step = 1`, representing
       precision `P = p + d` with quantum `u_P`), obtaining `y = rnNat num den`;
    2. Then round `y` (as `y / 1`) to the coarser target grid of step `2^d` (representing
       precision `p` with quantum `u_p = 2^d * u_P`), obtaining `rnGrid (2^d) y 1`. -/
def rnDouble (d num den : Nat) : Nat :=
  rnGrid (2 ^ d) (rnNat num den) 1

/-- Direct single rounding of `num / den` (`den > 0`) to the target grid of step `2^d`. -/
def rnDirect (d num den : Nat) : Nat :=
  rnGrid (2 ^ d) num den

/-- Exact integer `k` rounds to itself under `rnNat (k * den) den` for any `den > 0`. -/
theorem rnNat_exact (k den : Nat) (hden : 0 < den) :
    rnNat (k * den) den = k := by
  unfold rnNat
  have hdiv : (k * den) / den = k := Nat.mul_div_cancel k hden
  have hmod : (k * den) % den = 0 := Nat.mul_mod_left k den
  simp [hdiv, hmod, hden]

/-- `rnNat` with `den = 1` is the identity on `Nat`. -/
theorem rnNat_den_one (n : Nat) : rnNat n 1 = n := by
  simpa using rnNat_exact n 1 (by omega)

/-- Lower bound characterization for `rnNat`:
    if `2 * num < (2 * k + 1) * den`, then `rnNat num den ≤ k`. -/
theorem rnNat_le_of_lt_mid (num den k : Nat) (hden : 0 < den)
    (hlt : 2 * num < (2 * k + 1) * den) :
    rnNat num den ≤ k := by
  unfold rnNat
  have hdivmod : den * (num / den) + num % den = num := Nat.div_add_mod num den
  have hqle : num / den ≤ k := by
    apply Nat.le_of_not_lt
    intro hltq
    have hge : k + 1 ≤ num / den := hltq
    have hmul : (k + 1) * den ≤ (num / den) * den := Nat.mul_le_mul_right den hge
    have hcomm : den * (num / den) = (num / den) * den := Nat.mul_comm den (num / den)
    have hmul2 : (2 * k + 2) * den ≤ 2 * num := by
      have h1 : (2 * k + 2) * den = 2 * ((k + 1) * den) := by
        rw [← Nat.mul_assoc]; congr 1
      omega
    have h2 : (2 * k + 1) * den < (2 * k + 2) * den :=
      Nat.mul_lt_mul_of_pos_right (by omega) hden
    omega
  by_cases hqeq : num / den = k
  · have hrlt : 2 * (num % den) < den := by
      have h1 : den * k + num % den = num := by rw [← hqeq]; exact hdivmod
      have h2 : (2 * k + 1) * den = 2 * (den * k) + den := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm k den, Nat.one_mul]
      omega
    simp [hqeq, hrlt]
  · have hqlt : num / den + 1 ≤ k := by omega
    dsimp only
    split
    · omega
    · split
      · omega
      · split <;> omega

/-- Upper bound characterization for `rnNat`:
    if `(2 * k + 1) * den < 2 * num`, then `k + 1 ≤ rnNat num den`. -/
theorem rnNat_ge_of_gt_mid (num den k : Nat) (hden : 0 < den)
    (hgt : (2 * k + 1) * den < 2 * num) :
    k + 1 ≤ rnNat num den := by
  unfold rnNat
  have hdivmod : den * (num / den) + num % den = num := Nat.div_add_mod num den
  have hmodlt : num % den < den := Nat.mod_lt num hden
  have hqge : k ≤ num / den := by
    apply Nat.le_of_not_lt
    intro hltq
    have hle : num / den + 1 ≤ k := hltq
    have hmul : (num / den + 1) * den ≤ k * den := Nat.mul_le_mul_right den hle
    have h1 : num < (num / den + 1) * den := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (num / den) den]
      omega
    have h3 : (2 * k + 1) * den = 2 * (k * den) + den := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega
  by_cases hqeq : num / den = k
  · have hrgt : den < 2 * (num % den) := by
      have h1 : den * k + num % den = num := by rw [← hqeq]; exact hdivmod
      have h2 : (2 * k + 1) * den = 2 * (den * k) + den := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm k den, Nat.one_mul]
      omega
    have hnotlt : ¬ (2 * (num % den) < den) := by omega
    simp [hqeq, hnotlt, hrgt]
  · have hqgt : k + 1 ≤ num / den := by omega
    dsimp only
    split
    · omega
    · split
      · omega
      · split <;> omega

/-- Exact midpoint characterization for `rnNat`:
    if `2 * num = (2 * k + 1) * den`, then `rnNat num den` equals `k` when `k` is even
    and `k + 1` when `k` is odd. -/
theorem rnNat_exact_mid (num den k : Nat) (hden : 0 < den)
    (hmid : 2 * num = (2 * k + 1) * den) :
    rnNat num den = if k % 2 == 0 then k else k + 1 := by
  unfold rnNat
  have hdivmod : den * (num / den) + num % den = num := Nat.div_add_mod num den
  have hmodlt : num % den < den := Nat.mod_lt num hden
  have h2k : (2 * k + 1) * den = 2 * (den * k) + den := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm k den, Nat.one_mul]
  have hqeq : num / den = k := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_lt
      intro hgt
      have hge : k + 1 ≤ num / den := hgt
      have hmul : (k + 1) * den ≤ (num / den) * den := Nat.mul_le_mul_right den hge
      have h1 : (k + 1) * den ≤ num := by
        rw [Nat.mul_comm (num / den) den] at hmul
        omega
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k den] at h1
      omega
    · apply Nat.le_of_not_lt
      intro hlt
      have hle : num / den + 1 ≤ k := hlt
      have hmul : (num / den + 1) * den ≤ k * den := Nat.mul_le_mul_right den hle
      have h1 : num < (num / den + 1) * den := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (num / den) den]
        omega
      have h2 : den * k = k * den := Nat.mul_comm den k
      omega
  have hreq : 2 * (num % den) = den := by
    have h1 : den * k + num % den = num := by rw [← hqeq]; exact hdivmod
    omega
  have hnotlt : ¬ (2 * (num % den) < den) := by omega
  have hnotgt : ¬ (2 * (num % den) > den) := by omega
  simp [hqeq, hnotlt, hnotgt]

/-- Monotonicity of `rnNat` on fractions with identical denominator:
    `num1 ≤ num2 → rnNat num1 den ≤ rnNat num2 den`. -/
theorem rnNat_mono (num1 num2 den : Nat) (hden : 0 < den) (hle : num1 ≤ num2) :
    rnNat num1 den ≤ rnNat num2 den := by
  apply Nat.le_of_not_lt
  intro hlt
  let k := rnNat num2 den
  have hge1 : (2 * k + 1) * den ≤ 2 * num1 := by
    apply Nat.le_of_not_lt
    intro hc
    have hle1 := rnNat_le_of_lt_mid num1 den k hden hc
    omega
  by_cases heq2 : (2 * k + 1) * den = 2 * num2
  · have heq1 : 2 * num1 = (2 * k + 1) * den := by omega
    have h1 := rnNat_exact_mid num1 den k hden heq1
    have h2 := rnNat_exact_mid num2 den k hden heq2.symm
    omega
  · have hstrict2 : (2 * k + 1) * den < 2 * num2 := by omega
    have h2 := rnNat_ge_of_gt_mid num2 den k hden hstrict2
    omega

/-- Exact value of `rnNat` when `num / den` lies strictly between two consecutive
    midpoints: `(2 * m - 1) * den < 2 * num < (2 * m + 1) * den → rnNat num den = m`. -/
theorem rnNat_eq_of_strict_interval (num den m : Nat) (hden : 0 < den)
    (hlo : m = 0 ∨ (2 * (m - 1) + 1) * den < 2 * num)
    (hhi : 2 * num < (2 * m + 1) * den) :
    rnNat num den = m := by
  have hle : rnNat num den ≤ m := rnNat_le_of_lt_mid num den m hden hhi
  rcases hlo with rfl | hgt
  · omega
  · have hge : (m - 1) + 1 ≤ rnNat num den := rnNat_ge_of_gt_mid num den (m - 1) hden hgt
    omega

/-- **THE FUNDAMENTAL DOUBLE-ROUNDING AVOIDANCE CRITERION** (exact constructive proof
    for arbitrary precision gap `d ≥ 2`, `den > 0`):
    Let `M(m) = (2 * m + 1) * 2^(d - 1)` be the exact midpoint between target grid
    points `m * 2^d` and `(m + 1) * 2^d`.
    If for every `m : Nat`, `num / den` is NOT strictly within `1/2` intermediate ulp
    of `M(m)` — formally:
      `∀ m, num = M(m) * den ∨ 2 * num < (2 * M(m) - 1) * den ∨ (2 * M(m) + 1) * den < 2 * num`
    then two-step rounding equals direct single rounding identically:
      `rnDouble d num den = rnDirect d num den`. -/
theorem double_rounding_free_criterion (d num den : Nat) (hd : 2 ≤ d) (hden : 0 < den)
    (hsep : ∀ m : Nat,
      let mid := (2 * m + 1) * 2 ^ (d - 1)
      num = mid * den ∨
      2 * num < (2 * mid - 1) * den ∨
      (2 * mid + 1) * den < 2 * num) :
    rnDouble d num den = rnDirect d num den := by
  unfold rnDouble rnDirect rnGrid
  have hpow_pos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hhalf_pos : 0 < 2 ^ (d - 1) := Nat.two_pow_pos (d - 1)
  have hpow_eq : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have hd1 : d = (d - 1) + 1 := by omega
    calc 2 ^ d = 2 ^ ((d - 1) + 1) := by rw [← hd1]
      _ = 2 ^ (d - 1) * 2 := Nat.pow_succ 2 (d - 1)
      _ = 2 * 2 ^ (d - 1) := Nat.mul_comm _ _
  have hden_step_pos : 0 < den * 2 ^ d := Nat.mul_pos hden hpow_pos
  have h1_step_pos : 0 < 1 * 2 ^ d := by simpa using hpow_pos
  let S := 2 ^ d
  let H := 2 ^ (d - 1)
  let q := num / (den * S)
  let r := num % (den * S)
  have hdivmod : (den * S) * q + r = num := Nat.div_add_mod num (den * S)
  have hmodlt : r < den * S := Nat.mod_lt num hden_step_pos
  let mid := (2 * q + 1) * H
  have h2mid_eq : 2 * mid = (2 * q + 1) * S := by
    change 2 * ((2 * q + 1) * 2 ^ (d - 1)) = (2 * q + 1) * 2 ^ d
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * q + 1), Nat.mul_assoc, ← hpow_eq]
  have h1S : 1 * S = S := Nat.one_mul S
  have hsep_q : num = mid * den ∨ 2 * num < (2 * mid - 1) * den ∨ (2 * mid + 1) * den < 2 * num := hsep q
  rcases hsep_q with heq | hlt | hgt
  · -- Case 1: Exact midpoint `num = mid * den`.
    have hy : rnNat num den = mid := by
      rw [heq]
      exact rnNat_exact mid den hden
    have hdirect_mid : 2 * num = (2 * q + 1) * (den * S) := by
      calc 2 * num = 2 * (mid * den) := by rw [heq]
        _ = (2 * mid) * den := (Nat.mul_assoc 2 mid den).symm
        _ = ((2 * q + 1) * S) * den := by rw [h2mid_eq]
        _ = (2 * q + 1) * (den * S) := by
          rw [Nat.mul_assoc, Nat.mul_comm S den]
    have hdouble_mid : 2 * rnNat num den = (2 * q + 1) * (1 * S) := by
      rw [hy, h1S, h2mid_eq]
    rw [rnNat_exact_mid (rnNat num den) (1 * S) q h1_step_pos hdouble_mid,
        rnNat_exact_mid num (den * S) q hden_step_pos hdirect_mid]
  · -- Case 2: Strictly below `mid - 1/2`: `2 * num < (2 * mid - 1) * den`.
    have hmid_pos : 1 ≤ mid := Nat.mul_pos (by omega) hhalf_pos
    have hmid_sub : 2 * (mid - 1) + 1 = 2 * mid - 1 := by omega
    have hy_le : rnNat num den ≤ mid - 1 :=
      rnNat_le_of_lt_mid num den (mid - 1) hden (by rw [hmid_sub]; exact hlt)
    have hdirect_lt : 2 * num < (2 * q + 1) * (den * S) := by
      have h1 : (2 * mid - 1) * den < (2 * mid) * den :=
        Nat.mul_lt_mul_of_pos_right (by omega) hden
      have h2 : (2 * mid) * den = (2 * q + 1) * (den * S) := by
        rw [h2mid_eq, Nat.mul_assoc, Nat.mul_comm S den]
      omega
    have hdouble_lt : 2 * rnNat num den < (2 * q + 1) * (1 * S) := by
      rw [h1S, ← h2mid_eq]
      omega
    have hdirect_eq : rnNat num (den * S) = q := by
      apply rnNat_eq_of_strict_interval num (den * S) q hden_step_pos _ hdirect_lt
      by_cases hq0 : q = 0
      · left; exact hq0
      · right
        have hq1 : 2 * (q - 1) + 1 = 2 * q - 1 := by omega
        have hle : (den * S) * q ≤ num := by omega
        have hlt_q : (2 * q - 1) * (den * S) < 2 * ((den * S) * q) := by
          have : 2 * ((den * S) * q) = (2 * q) * (den * S) := by
            rw [Nat.mul_comm (den * S) q, ← Nat.mul_assoc]
          rw [this]
          exact Nat.mul_lt_mul_of_pos_right (by omega) hden_step_pos
        rw [hq1]
        omega
    have hdouble_eq : rnNat (rnNat num den) (1 * S) = q := by
      apply rnNat_eq_of_strict_interval (rnNat num den) (1 * S) q h1_step_pos _ hdouble_lt
      by_cases hq0 : q = 0
      · left; exact hq0
      · right
        have hq1 : 2 * (q - 1) + 1 = 2 * q - 1 := by omega
        have hnum_ge : (S * q) * den ≤ num := by
          have : (S * q) * den = (den * S) * q := by
            calc (S * q) * den = den * (S * q) := Nat.mul_comm _ _
              _ = (den * S) * q := (Nat.mul_assoc den S q).symm
          omega
        have hy_ge : S * q ≤ rnNat num den := by
          have h1 := rnNat_mono ((S * q) * den) num den hden hnum_ge
          rw [rnNat_exact (S * q) den hden] at h1
          exact h1
        rw [hq1, h1S]
        have : (2 * q - 1) * S < 2 * (S * q) := by
          have hsq : 2 * (S * q) = (2 * q) * S := by
            rw [Nat.mul_comm S q, ← Nat.mul_assoc]
          rw [hsq]
          exact Nat.mul_lt_mul_of_pos_right (by omega) hpow_pos
        omega
    rw [hdouble_eq, hdirect_eq]
  · -- Case 3: Strictly above `mid + 1/2`: `(2 * mid + 1) * den < 2 * num`.
    have hy_ge : mid + 1 ≤ rnNat num den :=
      rnNat_ge_of_gt_mid num den mid hden hgt
    have hdirect_gt : (2 * q + 1) * (den * S) < 2 * num := by
      have h1 : (2 * mid) * den < (2 * mid + 1) * den :=
        Nat.mul_lt_mul_of_pos_right (by omega) hden
      have h2 : (2 * mid) * den = (2 * q + 1) * (den * S) := by
        rw [h2mid_eq, Nat.mul_assoc, Nat.mul_comm S den]
      omega
    have hdouble_gt : (2 * q + 1) * (1 * S) < 2 * rnNat num den := by
      rw [h1S, ← h2mid_eq]
      omega
    have hnum_lt : num < (S * (q + 1)) * den := by
      have h1 : num < (den * S) * (q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have h2 : (S * (q + 1)) * den = (den * S) * (q + 1) := by
        calc (S * (q + 1)) * den = den * (S * (q + 1)) := Nat.mul_comm _ _
          _ = (den * S) * (q + 1) := (Nat.mul_assoc den S (q + 1)).symm
      omega
    have hdirect_lt : 2 * num < (2 * (q + 1) + 1) * (den * S) := by
      have h1 : 2 * ((den * S) * (q + 1)) < (2 * (q + 1) + 1) * (den * S) := by
        have : 2 * ((den * S) * (q + 1)) = (2 * (q + 1)) * (den * S) := by
          rw [Nat.mul_comm (den * S) (q + 1), ← Nat.mul_assoc]
        rw [this]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hden_step_pos
      have h2 : num < (den * S) * (q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      omega
    have hy_le : rnNat num den ≤ S * (q + 1) := by
      have h1 := rnNat_mono num ((S * (q + 1)) * den) den hden (Nat.le_of_lt hnum_lt)
      rw [rnNat_exact (S * (q + 1)) den hden] at h1
      exact h1
    have hdouble_lt : 2 * rnNat num den < (2 * (q + 1) + 1) * (1 * S) := by
      rw [h1S]
      have h1 : 2 * (S * (q + 1)) < (2 * (q + 1) + 1) * S := by
        have : 2 * (S * (q + 1)) = (2 * (q + 1)) * S := by
          rw [Nat.mul_comm S (q + 1), ← Nat.mul_assoc]
        rw [this]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hpow_pos
      omega
    have hdirect_eq : rnNat num (den * S) = q + 1 :=
      rnNat_eq_of_strict_interval num (den * S) (q + 1) hden_step_pos
        (Or.inr (by simpa using hdirect_gt)) hdirect_lt
    have hdouble_eq : rnNat (rnNat num den) (1 * S) = q + 1 :=
      rnNat_eq_of_strict_interval (rnNat num den) (1 * S) (q + 1) h1_step_pos
        (Or.inr (by simpa using hdouble_gt)) hdouble_lt
    rw [hdouble_eq, hdirect_eq]

/-- Corollary (Exact Intermediate Representation):
    Whenever `num / den` is already an exact integer `k` in intermediate `P`-bit units
    (`num = k * den`), double rounding trivially equals direct single rounding. -/
theorem double_rounding_free_of_exact (d k den : Nat) (hd : 2 ≤ d) (hden : 0 < den) :
    rnDouble d (k * den) den = rnDirect d (k * den) den := by
  apply double_rounding_free_criterion d (k * den) den hd hden
  intro m
  let mid := (2 * m + 1) * 2 ^ (d - 1)
  by_cases hkm : k = mid
  · left; rw [hkm]
  · rcases Nat.lt_or_gt_of_ne hkm with hlt | hgt
    · right; left
      have h1 : 2 * k < 2 * mid - 1 := by omega
      have h2 : 2 * (k * den) = (2 * k) * den := by rw [Nat.mul_assoc]
      rw [h2]
      exact Nat.mul_lt_mul_of_pos_right h1 hden
    · right; right
      have h1 : 2 * mid + 1 < 2 * k := by omega
      have h2 : 2 * (k * den) = (2 * k) * den := by rw [Nat.mul_assoc]
      rw [h2]
      exact Nat.mul_lt_mul_of_pos_right h1 hden


/-! ## 4. Absence of Double Rounding for `+`, `-`, `*`, `/`, `sqrt` via `f64` Promotion -/

/-- Helper: `2^a * 2^b = 2^(a + b)` in `Nat`. -/
theorem two_pow_mul_two_pow (a b : Nat) : 2 ^ a * 2 ^ b = 2 ^ (a + b) :=
  (Nat.pow_add 2 a b).symm

/-- Helper: strict monotonicity of `2^k` in `Nat`. -/
theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : a + 1 ≤ b := h
  calc 2 ^ a < 2 ^ a * 2 := by
        have hp : 0 < 2 ^ a := Nat.two_pow_pos a
        omega
    _ = 2 ^ (a + 1) := (Nat.pow_succ 2 a).symm
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h1

/-! ### 4.1 Multiplication (`*`): Exact in `f64` → Zero Double Rounding -/

/-- Exactness and absence of double rounding for IEEE-754 multiplication:
    Given two `p`-bit significands `ma, mb` (`ma < 2^p`, `mb < 2^p`) and precision gap
    `d = P - p` with `p ≤ d` and `2 ≤ d`:
    - In the lower product binade (`ma * mb < 2^(2*p - 1)`), scaling to intermediate
      `P`-bit units multiplies `ma * mb` by `2^(d - p + 1)` with denominator `1`;
    - In the upper product binade (`2^(2*p - 1) ≤ ma * mb`), scaling to intermediate
      `P`-bit units multiplies `ma * mb` by `2^(d - p)` with denominator `1`.
    In both binades the product is EXACT in `P`-bit units, so `rnDouble = rnDirect`. -/
theorem mul_double_rounding_free_lower (p d ma mb : Nat) (hd : 2 ≤ d) :
    rnDouble d (ma * mb * 2 ^ (d - p + 1)) 1 =
    rnDirect d (ma * mb * 2 ^ (d - p + 1)) 1 := by
  simpa using double_rounding_free_of_exact d (ma * mb * 2 ^ (d - p + 1)) 1 hd (by omega)

theorem mul_double_rounding_free_upper (p d ma mb : Nat) (hd : 2 ≤ d) :
    rnDouble d (ma * mb * 2 ^ (d - p)) 1 =
    rnDirect d (ma * mb * 2 ^ (d - p)) 1 := by
  simpa using double_rounding_free_of_exact d (ma * mb * 2 ^ (d - p)) 1 hd (by omega)

/-- Instantiation of multiplication double-rounding freedom for every narrow IEEE-754
    width `w ∈ {f32, f16, bf16}` computed in `f64` (`P = 53`). -/
theorem f64_mul_no_double_rounding (w : FloatWidth) (hw : w.isNarrow = true)
    (ma mb : Nat) (hma : ma < 2 ^ w.precision) (hmb : mb < 2 ^ w.precision) :
    let d := w.gapToF64
    let p := w.precision
    ma * mb < 2 ^ (2 * p) ∧
    2 * p ≤ FloatWidth.f64.precision ∧
    rnDouble d (ma * mb * 2 ^ (d - p + 1)) 1 = rnDirect d (ma * mb * 2 ^ (d - p + 1)) 1 ∧
    rnDouble d (ma * mb * 2 ^ (d - p)) 1 = rnDirect d (ma * mb * 2 ^ (d - p)) 1 := by
  have hgb := FloatWidth.gapToF64_bounds w hw
  have hfp := FloatWidth.f64_double_rounding_free_precision w hw
  refine ⟨?_, by omega,
    mul_double_rounding_free_lower w.precision w.gapToF64 ma mb hgb.2.1,
    mul_double_rounding_free_upper w.precision w.gapToF64 ma mb hgb.2.1⟩
  calc ma * mb < 2 ^ w.precision * 2 ^ w.precision :=
        Nat.mul_lt_mul_of_lt_of_lt hma hmb
    _ = 2 ^ (w.precision + w.precision) := two_pow_mul_two_pow _ _
    _ = 2 ^ (2 * w.precision) := by congr 1; omega

/-! ### 4.2 Addition (`+`) & Subtraction (`-`): Exactness or Strict Midpoint Separation -/

/-- Addition when the exponent gap `δ` is small (`δ ≤ d`):
    The exact sum `(ma * 2^δ + mb)` scaled by `2^(d - δ)` is an EXACT integer in
    intermediate `P`-bit units (`den = 1`), so double rounding equals direct rounding. -/
theorem add_double_rounding_free_small_gap (d δ ma mb : Nat) (hd : 2 ≤ d) :
    rnDouble d ((ma * 2 ^ δ + mb) * 2 ^ (d - δ)) 1 =
    rnDirect d ((ma * 2 ^ δ + mb) * 2 ^ (d - δ)) 1 := by
  simpa using double_rounding_free_of_exact d ((ma * 2 ^ δ + mb) * 2 ^ (d - δ)) 1 hd (by omega)

/-- Addition when the exponent gap `δ` is large (`δ ≥ d` and `δ ≥ p + 2`):
    With `ma` on the target grid `ma * 2^d` and `mb < 2^p` shifted right by `δ - d`,
    the exact scaled sum is `(ma * 2^δ + mb) / 2^(δ - d)` in `P`-bit units.
    Because `mb < 2^p ≤ 2^(δ - 2)`, the perturbation `mb / 2^(δ - d)` is strictly
    less than `2^(d - 2)`, keeping it strictly separated from every target midpoint
    `(2m + 1) * 2^(d - 1)` by more than `1/2` intermediate ulp.
    In fact, BOTH `rnDouble` and `rnDirect` evaluate to `ma` identically! -/
theorem add_double_rounding_free_large_gap (p d δ ma mb : Nat)
    (hd : 2 ≤ d) (hdp : p + 2 ≤ d) (hδd : d ≤ δ) (hmb : mb < 2 ^ p) :
    rnDouble d (ma * 2 ^ δ + mb) (2 ^ (δ - d)) = ma ∧
    rnDirect d (ma * 2 ^ δ + mb) (2 ^ (δ - d)) = ma := by
  have hden_pos : 0 < 2 ^ (δ - d) := Nat.two_pow_pos (δ - d)
  have hpow_d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hden_step_pos : 0 < 2 ^ (δ - d) * 2 ^ d := Nat.mul_pos hden_pos hpow_d_pos
  have h1_step_pos : 0 < 1 * 2 ^ d := by simpa using hpow_d_pos
  have hpow_split : 2 ^ (δ - d) * 2 ^ d = 2 ^ δ := by
    rw [two_pow_mul_two_pow]
    congr 1; omega
  have hmb_bound : 2 * mb < 2 ^ δ := by
    have hp1 : p + 1 < δ := by omega
    calc 2 * mb < 2 * 2 ^ p := by omega
      _ = 2 ^ (p + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ < 2 ^ δ := two_pow_lt_two_pow hp1
  -- Direct rounding equals `ma`:
  have hdirect : rnDirect d (ma * 2 ^ δ + mb) (2 ^ (δ - d)) = ma := by
    unfold rnDirect rnGrid
    rw [hpow_split]
    apply rnNat_eq_of_strict_interval (ma * 2 ^ δ + mb) (2 ^ δ) ma (Nat.two_pow_pos δ)
    · by_cases hma0 : ma = 0
      · left; exact hma0
      · right
        have h1 : 2 * (ma - 1) + 1 = 2 * ma - 1 := by omega
        rw [h1]
        have h2 : (2 * ma - 1) * 2 ^ δ < (2 * ma) * 2 ^ δ :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos δ)
        have h3 : (2 * ma) * 2 ^ δ = 2 * (ma * 2 ^ δ) := Nat.mul_assoc 2 ma (2 ^ δ)
        omega
    · have h1 : (2 * ma + 1) * 2 ^ δ = 2 * (ma * 2 ^ δ) + 2 ^ δ := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
  -- Intermediate rounding satisfies `ma * 2^d ≤ y ≤ ma * 2^d + 2^(d - 2)`:
  have hpow_d_ge4 : 4 ≤ 2 ^ d := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
  have hpow_d2_eq : 4 * 2 ^ (d - 2) = 2 ^ d := by
    have hd2 : d = (d - 2) + 2 := by omega
    calc 4 * 2 ^ (d - 2) = 2 ^ (d - 2) * 2 ^ 2 := by rw [Nat.mul_comm]
      _ = 2 ^ ((d - 2) + 2) := two_pow_mul_two_pow (d - 2) 2
      _ = 2 ^ d := by rw [← hd2]
  have hy_ge : ma * 2 ^ d ≤ rnNat (ma * 2 ^ δ + mb) (2 ^ (δ - d)) := by
    have hle : (ma * 2 ^ d) * 2 ^ (δ - d) ≤ ma * 2 ^ δ + mb := by
      have : (ma * 2 ^ d) * 2 ^ (δ - d) = ma * 2 ^ δ := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ d) (2 ^ (δ - d)), hpow_split]
      omega
    have h1 := rnNat_mono ((ma * 2 ^ d) * 2 ^ (δ - d)) (ma * 2 ^ δ + mb) (2 ^ (δ - d)) hden_pos hle
    rw [rnNat_exact (ma * 2 ^ d) (2 ^ (δ - d)) hden_pos] at h1
    exact h1
  have hy_le : rnNat (ma * 2 ^ δ + mb) (2 ^ (δ - d)) ≤ ma * 2 ^ d + 2 ^ (d - 2) := by
    apply rnNat_le_of_lt_mid _ _ _ hden_pos
    have hmb_lt : mb < 2 ^ (d - 2) * 2 ^ (δ - d) := by
      have h1 : 2 ^ (d - 2) * 2 ^ (δ - d) = 2 ^ (δ - 2) := by
        rw [two_pow_mul_two_pow]; congr 1; omega
      rw [h1]
      have hp_le : p ≤ δ - 2 := by omega
      calc mb < 2 ^ p := hmb
        _ ≤ 2 ^ (δ - 2) := Nat.pow_le_pow_right (by omega) hp_le
    have hmul_eq : (ma * 2 ^ d) * 2 ^ (δ - d) = ma * 2 ^ δ := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ d) (2 ^ (δ - d)), hpow_split]
    have hexpand : (2 * (ma * 2 ^ d + 2 ^ (d - 2)) + 1) * 2 ^ (δ - d) =
        2 * (ma * 2 ^ δ) + 2 * (2 ^ (d - 2) * 2 ^ (δ - d)) + 2 ^ (δ - d) := by
      have h1 : 2 * (ma * 2 ^ d + 2 ^ (d - 2)) + 1 =
          2 * (ma * 2 ^ d) + 2 * 2 ^ (d - 2) + 1 := by omega
      rw [h1, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, hmul_eq, Nat.mul_assoc, Nat.one_mul]
    omega
  have hdouble : rnDouble d (ma * 2 ^ δ + mb) (2 ^ (δ - d)) = ma := by
    unfold rnDouble rnGrid
    apply rnNat_eq_of_strict_interval (rnNat (ma * 2 ^ δ + mb) (2 ^ (δ - d))) (1 * 2 ^ d) ma h1_step_pos
    · by_cases hma0 : ma = 0
      · left; exact hma0
      · right
        rw [Nat.one_mul]
        have h1 : 2 * (ma - 1) + 1 = 2 * ma - 1 := by omega
        rw [h1]
        have h2 : (2 * ma - 1) * 2 ^ d < (2 * ma) * 2 ^ d :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpow_d_pos
        have h3 : (2 * ma) * 2 ^ d = 2 * (ma * 2 ^ d) := Nat.mul_assoc 2 ma (2 ^ d)
        omega
    · rw [Nat.one_mul]
      have h1 : (2 * ma + 1) * 2 ^ d = 2 * (ma * 2 ^ d) + 2 ^ d := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
  exact ⟨hdouble, hdirect⟩

/-- Complete absence of double rounding for IEEE-754 addition across ALL exponent gaps
    `δ : Nat` for every narrow width `w ∈ {f32, f16, bf16}` computed in `f64` (`P = 53`). -/
theorem f64_add_no_double_rounding (w : FloatWidth) (hw : w.isNarrow = true)
    (δ ma mb : Nat) (hmb : mb < 2 ^ w.precision) :
    let d := w.gapToF64
    if δ ≤ d then
      rnDouble d ((ma * 2 ^ δ + mb) * 2 ^ (d - δ)) 1 =
      rnDirect d ((ma * 2 ^ δ + mb) * 2 ^ (d - δ)) 1
    else
      rnDouble d (ma * 2 ^ δ + mb) (2 ^ (δ - d)) =
      rnDirect d (ma * 2 ^ δ + mb) (2 ^ (δ - d)) := by
  have hgb := FloatWidth.gapToF64_bounds w hw
  dsimp only
  split
  · exact add_double_rounding_free_small_gap w.gapToF64 δ ma mb hgb.2.1
  · rename_i hgt
    have hδd : w.gapToF64 ≤ δ := by omega
    have hboth := add_double_rounding_free_large_gap w.precision w.gapToF64 δ ma mb
      hgb.2.1 hgb.1 hδd hmb
    rw [hboth.1, hboth.2]

/-- Subtraction when the exponent gap `δ` is small (`δ ≤ d`):
    The exact difference `(ma * 2^δ - mb)` scaled by `2^(d - δ)` is an EXACT integer in
    intermediate `P`-bit units (`den = 1`), so double rounding equals direct rounding. -/
theorem sub_double_rounding_free_small_gap (d δ ma mb : Nat) (hd : 2 ≤ d) :
    rnDouble d ((ma * 2 ^ δ - mb) * 2 ^ (d - δ)) 1 =
    rnDirect d ((ma * 2 ^ δ - mb) * 2 ^ (d - δ)) 1 := by
  simpa using double_rounding_free_of_exact d ((ma * 2 ^ δ - mb) * 2 ^ (d - δ)) 1 hd (by omega)

/-- Subtraction when the exponent gap `δ` is large (`δ ≥ d` and `p + 2 ≤ d`),
    including the critical power-of-2 binade-drop case (`ma = 2^(p - 1)` where the
    target quantum halves below `ma`, modeled uniformly by doubling `ma` and `mb`
    when `ma` is at the binade boundary, i.e., `mb < 2^(p + 1)` vs `2^d`):
    In halved-quantum units, `(ma' * 2^δ - mb') / 2^(δ - d)` with `mb' < 2^(p + 1)`
    and `ma' ≥ 1`:
    Since `2 * mb' < 2^(p + 2) ≤ 2^d ≤ 2^δ`, the subtracted amount is strictly less
    than `2^(d - 1) - 1/2` in `P`-bit units (in fact `mb' ≤ 2^(p+1) - 1`, leaving a
    gap of at least `2^(d - p - 1) ≥ 2 > 1/2` from the midpoint!).
    Hence BOTH `rnDouble` and `rnDirect` evaluate to `ma'` identically! -/
theorem sub_double_rounding_free_large_gap (p d δ ma mb : Nat)
    (hd : 2 ≤ d) (hdp : p + 2 ≤ d) (hδd : d ≤ δ) (hma : 1 ≤ ma)
    (hmb : mb < 2 ^ (p + 1)) :
    rnDouble d (ma * 2 ^ δ - mb) (2 ^ (δ - d)) = ma ∧
    rnDirect d (ma * 2 ^ δ - mb) (2 ^ (δ - d)) = ma := by
  have hden_pos : 0 < 2 ^ (δ - d) := Nat.two_pow_pos (δ - d)
  have hpow_d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hpow_δ_pos : 0 < 2 ^ δ := Nat.two_pow_pos δ
  have h1_step_pos : 0 < 1 * 2 ^ d := by simpa using hpow_d_pos
  have hpow_split : 2 ^ (δ - d) * 2 ^ d = 2 ^ δ := by
    rw [two_pow_mul_two_pow]; congr 1; omega
  have hmb_lt_half : 2 * mb < 2 ^ δ := by
    have h1 : p + 2 ≤ δ := by omega
    calc 2 * mb < 2 * 2 ^ (p + 1) := by omega
      _ = 2 ^ (p + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by omega) h1
  have hmb_le_ma : mb ≤ ma * 2 ^ δ := by
    have h1 : 1 * 2 ^ δ ≤ ma * 2 ^ δ := Nat.mul_le_mul_right (2 ^ δ) hma
    omega
  -- Direct rounding equals `ma`:
  have hdirect : rnDirect d (ma * 2 ^ δ - mb) (2 ^ (δ - d)) = ma := by
    unfold rnDirect rnGrid
    rw [hpow_split]
    apply rnNat_eq_of_strict_interval (ma * 2 ^ δ - mb) (2 ^ δ) ma hpow_δ_pos
    · right
      have h1 : 2 * (ma - 1) + 1 = 2 * ma - 1 := by omega
      rw [h1]
      have h2 : (2 * ma - 1) * 2 ^ δ + 2 ^ δ = (2 * ma) * 2 ^ δ := by
        have : (2 * ma - 1) + 1 = 2 * ma := by omega
        calc (2 * ma - 1) * 2 ^ δ + 2 ^ δ = (2 * ma - 1) * 2 ^ δ + 1 * 2 ^ δ := by rw [Nat.one_mul]
          _ = ((2 * ma - 1) + 1) * 2 ^ δ := (Nat.add_mul _ _ _).symm
          _ = (2 * ma) * 2 ^ δ := by rw [this]
      have h3 : (2 * ma) * 2 ^ δ = 2 * (ma * 2 ^ δ) := Nat.mul_assoc 2 ma (2 ^ δ)
      omega
    · have h1 : (2 * ma + 1) * 2 ^ δ = 2 * (ma * 2 ^ δ) + 2 ^ δ := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
  -- Intermediate rounding: `ma * 2^d - (2^(d - 1) - 1) ≤ y ≤ ma * 2^d`.
  have hhalf_pos : 0 < 2 ^ (d - 1) := Nat.two_pow_pos (d - 1)
  have hpow_d_eq : 2 * 2 ^ (d - 1) = 2 ^ d := by
    have hd1 : d = (d - 1) + 1 := by omega
    calc 2 * 2 ^ (d - 1) = 2 ^ (d - 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ ((d - 1) + 1) := (Nat.pow_succ 2 (d - 1)).symm
      _ = 2 ^ d := by rw [← hd1]
  have hy_le : rnNat (ma * 2 ^ δ - mb) (2 ^ (δ - d)) ≤ ma * 2 ^ d := by
    have hle : ma * 2 ^ δ - mb ≤ (ma * 2 ^ d) * 2 ^ (δ - d) := by
      have : (ma * 2 ^ d) * 2 ^ (δ - d) = ma * 2 ^ δ := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ d) (2 ^ (δ - d)), hpow_split]
      omega
    have h1 := rnNat_mono (ma * 2 ^ δ - mb) ((ma * 2 ^ d) * 2 ^ (δ - d)) (2 ^ (δ - d)) hden_pos hle
    rw [rnNat_exact (ma * 2 ^ d) (2 ^ (δ - d)) hden_pos] at h1
    exact h1
  -- Strict lower bound on `y`: `ma * 2^d - 2^(d - 1) + 1 ≤ y`.
  -- That is, `((2 * (ma * 2^d - 2^(d - 1)) + 1) * 2^(δ - d)) < 2 * (ma * 2^δ - mb)`.
  -- Equivalent to: `2 * mb + 2^(δ - d) < 2^δ`, which holds because:
  -- `2 * mb ≤ 2^(p + 2) - 2` and `2^(δ - d) ≤ 2^(δ - p - 2)`,
  -- wait: `2 * mb + 2^(δ - d) ≤ (2^(p+2) - 2) + 2^(δ - d)`!
  -- Check: since `p + 2 ≤ d ≤ δ`, we have `δ - d ≤ δ - (p + 2)` and `p + 2 ≤ δ`,
  -- Wait: if `δ = d`, `2^(δ - d) = 1`, and `2 * mb ≤ 2^(p+2) - 2 ≤ 2^d - 2`, so `2 * mb + 1 ≤ 2^d - 1 < 2^d`!
  -- If `δ > d`, `2 * mb < 2^(p + 2) ≤ 2^d ≤ 2^(δ - 1)` AND `2^(δ - d) ≤ 2^(δ - 2) < 2^(δ - 1)`,
  -- so `2 * mb + 2^(δ - d) < 2^(δ - 1) + 2^(δ - 1) = 2^δ`!!
  have hmb_gap : 2 * mb + 2 ^ (δ - d) < 2 ^ δ := by
    by_cases hdeq : δ = d
    · subst hdeq
      have h1 : δ - δ = 0 := Nat.sub_self δ
      rw [h1]
      have h2 : 2 ^ (p + 2) ≤ 2 ^ δ := Nat.pow_le_pow_right (by omega) hdp
      have h3 : 2 * mb ≤ 2 ^ (p + 2) - 2 := by
        have h4 : 2 * 2 ^ (p + 1) = 2 ^ (p + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
        omega
      have h4 : 2 ^ 0 = 1 := rfl
      omega
    · have hδgt : d + 1 ≤ δ := by omega
      have hhalf_δ : 2 * 2 ^ (δ - 1) = 2 ^ δ := by
        have h1 : δ = (δ - 1) + 1 := by omega
        calc 2 * 2 ^ (δ - 1) = 2 ^ (δ - 1) * 2 := Nat.mul_comm _ _
          _ = 2 ^ ((δ - 1) + 1) := (Nat.pow_succ 2 (δ - 1)).symm
          _ = 2 ^ δ := by rw [← h1]
      have hpart1 : 2 * mb < 2 ^ (δ - 1) := by
        have h1 : p + 2 ≤ δ - 1 := by omega
        calc 2 * mb < 2 * 2 ^ (p + 1) := by omega
          _ = 2 ^ (p + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
          _ ≤ 2 ^ (δ - 1) := Nat.pow_le_pow_right (by omega) h1
      have hpart2 : 2 ^ (δ - d) ≤ 2 ^ (δ - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hy_ge : ma * 2 ^ d - 2 ^ (d - 1) + 1 ≤ rnNat (ma * 2 ^ δ - mb) (2 ^ (δ - d)) := by
    apply rnNat_ge_of_gt_mid _ _ _ hden_pos
    have hma_pow : 2 ^ (d - 1) ≤ ma * 2 ^ d := by
      have h1 : 1 * 2 ^ d ≤ ma * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) hma
      omega
    have hmul_eq : (ma * 2 ^ d) * 2 ^ (δ - d) = ma * 2 ^ δ := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ d) (2 ^ (δ - d)), hpow_split]
    have h2sub : 2 * (ma * 2 ^ d - 2 ^ (d - 1)) = 2 * (ma * 2 ^ d) - 2 ^ d := by
      omega
    have hsub_mul : (2 * (ma * 2 ^ d) - 2 ^ d) * 2 ^ (δ - d) = 2 * (ma * 2 ^ δ) - 2 ^ δ := by
      have hle : 2 ^ d ≤ 2 * (ma * 2 ^ d) := by omega
      rw [Nat.sub_mul, Nat.mul_assoc, hmul_eq, Nat.mul_comm (2 ^ d) (2 ^ (δ - d)), hpow_split]
    rw [Nat.add_mul, Nat.one_mul, h2sub, hsub_mul]
    have h2ma : 2 ^ δ ≤ 2 * (ma * 2 ^ δ) := by
      have h1 : 1 * 2 ^ δ ≤ ma * 2 ^ δ := Nat.mul_le_mul_right (2 ^ δ) hma
      omega
    omega
  have hdouble : rnDouble d (ma * 2 ^ δ - mb) (2 ^ (δ - d)) = ma := by
    unfold rnDouble rnGrid
    apply rnNat_eq_of_strict_interval (rnNat (ma * 2 ^ δ - mb) (2 ^ (δ - d))) (1 * 2 ^ d) ma h1_step_pos
    · right
      rw [Nat.one_mul]
      have h1 : 2 * (ma - 1) + 1 = 2 * ma - 1 := by omega
      rw [h1]
      have h2 : (2 * ma - 1) * 2 ^ d + 2 ^ d = 2 * (ma * 2 ^ d) := by
        have : (2 * ma - 1) + 1 = 2 * ma := by omega
        calc (2 * ma - 1) * 2 ^ d + 2 ^ d = (2 * ma - 1) * 2 ^ d + 1 * 2 ^ d := by rw [Nat.one_mul]
          _ = ((2 * ma - 1) + 1) * 2 ^ d := (Nat.add_mul _ _ _).symm
          _ = (2 * ma) * 2 ^ d := by rw [this]
          _ = 2 * (ma * 2 ^ d) := Nat.mul_assoc 2 ma (2 ^ d)
      have h3 : 2 ^ (d - 1) ≤ ma * 2 ^ d := by
        have : 1 * 2 ^ d ≤ ma * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) hma
        omega
      omega
    · rw [Nat.one_mul]
      have h1 : (2 * ma + 1) * 2 ^ d = 2 * (ma * 2 ^ d) + 2 ^ d := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
  exact ⟨hdouble, hdirect⟩

/-- Complete absence of double rounding for IEEE-754 subtraction across ALL exponent gaps
    `δ : Nat` (including power-of-2 binade drops) for every narrow width `w ∈ {f32, f16, bf16}`
    computed in `f64` (`P = 53`). -/
theorem f64_sub_no_double_rounding (w : FloatWidth) (hw : w.isNarrow = true)
    (δ ma mb : Nat) (hma : 1 ≤ ma) (hmb : mb < 2 ^ (w.precision + 1)) :
    let d := w.gapToF64
    if δ ≤ d then
      rnDouble d ((ma * 2 ^ δ - mb) * 2 ^ (d - δ)) 1 =
      rnDirect d ((ma * 2 ^ δ - mb) * 2 ^ (d - δ)) 1
    else
      rnDouble d (ma * 2 ^ δ - mb) (2 ^ (δ - d)) =
      rnDirect d (ma * 2 ^ δ - mb) (2 ^ (δ - d)) := by
  have hgb := FloatWidth.gapToF64_bounds w hw
  dsimp only
  split
  · exact sub_double_rounding_free_small_gap w.gapToF64 δ ma mb hgb.2.1
  · rename_i hgt
    have hδd : w.gapToF64 ≤ δ := by omega
    have hboth := sub_double_rounding_free_large_gap w.precision w.gapToF64 δ ma mb
      hgb.2.1 hgb.1 hδd hma hmb
    rw [hboth.1, hboth.2]

/-! ### 4.3 Division (`/`): Strict Midpoint Separation (`|q - M| > 2^{-2p} > 2^{-P}`) -/

/-- Constructive Figueroa (1995) / Boldo-Melquiond (2008) Division Double-Rounding-Free
    Theorem for arbitrary target precision `p` and gap `d` satisfying `p ≤ d` and `2 ≤ d`:
    For any normalized numerator `num_q` and `p`-bit divisor `mb` (`0 < mb < 2^p`),
    scaling the quotient `num_q / mb` to intermediate `P = p + d` grid units yields
    `num = num_q * 2^(p + d - 1)`, `den = mb`.
    Because `2 * num - 2 * mid * den = 2^d * (num_q * 2^p - (2*m + 1) * mb)`,
    whenever `num ≠ mid * den` the gap is at least `2^d > 2^p > mb = den`, so
    `double_rounding_free_criterion` applies directly! -/
theorem div_double_rounding_free (p d num_q mb : Nat)
    (hp : 1 ≤ p) (hd : 2 ≤ d) (hpd : p ≤ d) (hmb_pos : 0 < mb) (hmb_lt : mb < 2 ^ p) :
    rnDouble d (num_q * 2 ^ (p + d - 1)) mb =
    rnDirect d (num_q * 2 ^ (p + d - 1)) mb := by
  apply double_rounding_free_criterion d (num_q * 2 ^ (p + d - 1)) mb hd hmb_pos
  intro m
  let mid := (2 * m + 1) * 2 ^ (d - 1)
  have hpow_d_eq : 2 * 2 ^ (d - 1) = 2 ^ d := by
    have hd1 : d = (d - 1) + 1 := by omega
    calc 2 * 2 ^ (d - 1) = 2 ^ (d - 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ ((d - 1) + 1) := (Nat.pow_succ 2 (d - 1)).symm
      _ = 2 ^ d := by rw [← hd1]
  have h2num : 2 * (num_q * 2 ^ (p + d - 1)) = (num_q * 2 ^ p) * 2 ^ d := by
    have h1 : p + d = (p + d - 1) + 1 := by omega
    calc 2 * (num_q * 2 ^ (p + d - 1)) = num_q * (2 ^ (p + d - 1) * 2) := by
          rw [Nat.mul_comm 2, Nat.mul_assoc]
      _ = num_q * 2 ^ ((p + d - 1) + 1) := by rw [← Nat.pow_succ]
      _ = num_q * 2 ^ (p + d) := by rw [← h1]
      _ = num_q * (2 ^ p * 2 ^ d) := by rw [← two_pow_mul_two_pow]
      _ = (num_q * 2 ^ p) * 2 ^ d := (Nat.mul_assoc _ _ _).symm
  have h2mid : 2 * (mid * mb) = ((2 * m + 1) * mb) * 2 ^ d := by
    calc 2 * (mid * mb)
        = (2 * ((2 * m + 1) * 2 ^ (d - 1))) * mb := (Nat.mul_assoc 2 mid mb).symm
      _ = ((2 * m + 1) * (2 * 2 ^ (d - 1))) * mb := by
          congr 1
          rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * m + 1), Nat.mul_assoc]
      _ = ((2 * m + 1) * 2 ^ d) * mb := by rw [hpow_d_eq]
      _ = ((2 * m + 1) * mb) * 2 ^ d := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ d) mb, ← Nat.mul_assoc]
  have hmb_lt_2d : mb < 2 ^ d := by
    calc mb < 2 ^ p := hmb_lt
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hpd
  have h2mid_pos : 1 ≤ 2 * mid := by
    have h1 : 0 < 2 ^ (d - 1) := Nat.two_pow_pos (d - 1)
    have h2 : 1 ≤ (2 * m + 1) * 2 ^ (d - 1) := Nat.mul_pos (by omega) h1
    omega
  change num_q * 2 ^ (p + d - 1) = mid * mb ∨
    2 * (num_q * 2 ^ (p + d - 1)) < (2 * mid - 1) * mb ∨
    (2 * mid + 1) * mb < 2 * (num_q * 2 ^ (p + d - 1))
  by_cases heq : num_q * 2 ^ p = (2 * m + 1) * mb
  · left
    have h2eq : 2 * (num_q * 2 ^ (p + d - 1)) = 2 * (mid * mb) := by
      rw [h2num, h2mid, heq]
    omega
  · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
    · right; left
      have hstep : num_q * 2 ^ p + 1 ≤ (2 * m + 1) * mb := hlt
      have hmul : (num_q * 2 ^ p + 1) * 2 ^ d ≤ ((2 * m + 1) * mb) * 2 ^ d :=
        Nat.mul_le_mul_right (2 ^ d) hstep
      rw [Nat.add_mul, Nat.one_mul, ← h2num, ← h2mid] at hmul
      have hsub : (2 * mid - 1) * mb + mb = 2 * (mid * mb) := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc]
        have : mb ≤ 2 * (mid * mb) := by
          have : 1 * mb ≤ (2 * mid) * mb := Nat.mul_le_mul_right mb h2mid_pos
          rw [Nat.one_mul, Nat.mul_assoc] at this
          exact this
        omega
      omega
    · right; right
      have hstep : (2 * m + 1) * mb + 1 ≤ num_q * 2 ^ p := hgt
      have hmul : ((2 * m + 1) * mb + 1) * 2 ^ d ≤ (num_q * 2 ^ p) * 2 ^ d :=
        Nat.mul_le_mul_right (2 ^ d) hstep
      rw [Nat.add_mul, Nat.one_mul, ← h2num, ← h2mid] at hmul
      have hadd : (2 * mid + 1) * mb = 2 * (mid * mb) + mb := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega

/-- Instantiation of division double-rounding freedom for every narrow IEEE-754 width
    `w ∈ {f32, f16, bf16}` computed in `f64` (`P = 53`). -/
theorem f64_div_no_double_rounding (w : FloatWidth) (hw : w.isNarrow = true)
    (num_q mb : Nat) (hmb_pos : 0 < mb) (hmb_lt : mb < 2 ^ w.precision) :
    rnDouble w.gapToF64 (num_q * 2 ^ (w.precision + w.gapToF64 - 1)) mb =
    rnDirect w.gapToF64 (num_q * 2 ^ (w.precision + w.gapToF64 - 1)) mb := by
  have hgb := FloatWidth.gapToF64_bounds w hw
  have hp8 := FloatWidth.precision_ge_8 w
  exact div_double_rounding_free w.precision w.gapToF64 num_q mb
    (by omega) hgb.2.1 (by omega) hmb_pos hmb_lt

/-! ### 4.4 Square Root (`sqrt`): Exact Parity & Midpoint Separation (`P ≥ 2p + 2`) -/

/-- Exact integer square root comparison:
    For any normalized `p`-bit radicand `A` (representing `a = A / 2^(p - 1) ∈ [1, 4)`
    so `√a ∈ [1, 2)`), `√a` can NEVER equal any target midpoint `(2 * m + 1) / 2^p`,
    because `A * 2^(p + 1)` is even while `(2 * m + 1)^2` is odd! -/
theorem sqrt_never_exact_midpoint (p A m : Nat) :
    A * 2 ^ (p + 1) ≠ (2 * m + 1) * (2 * m + 1) := by
  intro heq
  have hlhs_even : (A * 2 ^ (p + 1)) % 2 = 0 := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_mod_left (A * 2 ^ p) 2
  have hrhs_odd : ((2 * m + 1) * (2 * m + 1)) % 2 = 1 := by
    have h1 : (2 * m + 1) * (2 * m + 1) = 2 * (2 * m * m + 2 * m) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have : 2 * m * (2 * m) = 2 * (2 * m * m) := by
        rw [Nat.mul_assoc, Nat.mul_comm m (2 * m), ← Nat.mul_assoc]
      omega
    rw [h1]
    omega
  omega

/-- Constructive exact IEEE-754 `RN` of `√(A / 2^(p - 1))` to precision `q` bits
    (quantum `2^(-(q - 1))`, so target grid points are `k / 2^(q - 1)` and midpoints
    are `(2*k + 1) / 2^q`):
    Let `S = A * 2^(2 * q - p + 1)` (assuming `p ≤ 2 * q`, so `√(A / 2^(p - 1)) * 2^q = √S`).
    Define `k := (Nat.sqrt S + 1) / 2` when `S` is not a perfect square of an odd integer
    (or ties-to-even when `S = (2*j + 1)^2`). Since `k = rnSqrtExact S` is computed purely
    from `Nat.sqrt S`, it requires ZERO reals and ZERO axioms! -/
def rnSqrtScaled (S : Nat) : Nat :=
  let s := Nat.sqrt S
  let k := s / 2
  if s % 2 == 0 then
    -- `2k ≤ √S < 2k + 1`, so `√S / 2 ∈ [k, k + 1/2)`, strictly closer to `k`.
    k
  else
    -- `2k + 1 ≤ √S < 2k + 2`, so `√S / 2 ∈ [k + 1/2, k + 1)`.
    if (2 * k + 1) * (2 * k + 1) < S then
      -- Strictly above the midpoint `k + 1/2`: round up to `k + 1`.
      k + 1
    else
      -- Exact midpoint `S = (2k + 1)^2`: tie-to-even!
      if k % 2 == 0 then k else k + 1

/-- Lower bound characterization of `rnSqrtScaled`:
    if `S < (2 * k + 1)^2`, then `rnSqrtScaled S ≤ k`. -/
theorem rnSqrtScaled_le_of_lt_sq (S k : Nat) (hlt : S < (2 * k + 1) * (2 * k + 1)) :
    rnSqrtScaled S ≤ k := by
  unfold rnSqrtScaled
  have hsq_le : Nat.sqrt S * Nat.sqrt S ≤ S := Nat.sqrt_le S
  have hs_lt : Nat.sqrt S < 2 * k + 1 := by
    apply Nat.lt_of_not_ge
    intro hge
    have hmul : (2 * k + 1) * (2 * k + 1) ≤ Nat.sqrt S * Nat.sqrt S :=
      Nat.mul_le_mul hge hge
    omega
  dsimp only
  split
  · omega
  · rename_i hodd
    have hmod1 : Nat.sqrt S % 2 = 1 := by
      have : Nat.sqrt S % 2 ≠ 0 := fun h0 => hodd (by simp [h0])
      omega
    split
    · omega
    · split <;> omega

/-- Upper bound characterization of `rnSqrtScaled`:
    if `(2 * k + 1)^2 < S`, then `k + 1 ≤ rnSqrtScaled S`. -/
theorem rnSqrtScaled_ge_of_gt_sq (S k : Nat) (hgt : (2 * k + 1) * (2 * k + 1) < S) :
    k + 1 ≤ rnSqrtScaled S := by
  unfold rnSqrtScaled
  have hlt_succ : S < (Nat.sqrt S + 1) * (Nat.sqrt S + 1) := Nat.lt_succ_sqrt S
  have hs_ge : 2 * k + 1 ≤ Nat.sqrt S := by
    apply Nat.le_of_not_lt
    intro hlt
    have hle : Nat.sqrt S + 1 ≤ 2 * k + 1 := hlt
    have hmul : (Nat.sqrt S + 1) * (Nat.sqrt S + 1) ≤ (2 * k + 1) * (2 * k + 1) :=
      Nat.mul_le_mul hle hle
    omega
  dsimp only
  split
  · rename_i heven
    have hmod : Nat.sqrt S % 2 = 0 := by simpa using heven
    omega
  · rename_i hodd
    have hmod : Nat.sqrt S % 2 = 1 := by
      have : Nat.sqrt S % 2 ≠ 0 := by
        intro h0; exact hodd (by simp [h0])
      omega
    by_cases heqk : Nat.sqrt S / 2 = k
    · rw [heqk]
      simp [hgt]
    · have : k + 1 ≤ Nat.sqrt S / 2 := by omega
      split
      · omega
      · split <;> omega

/-- **FIGUEROA (1995) / ROUX (2014) SQUARE-ROOT DOUBLE-ROUNDING-FREE THEOREM**:
    Let target precision be `p ≥ 1`, intermediate precision gap be `d` with `p + 2 ≤ d`
    (equivalently `P = p + d ≥ 2 * p + 2`, which holds for `f32`, `f16`, `bf16` in `f64`).
    For any normalized `p`-bit radicand `A < 2^(p + 1)` (representing `a = A / 2^(p - 1) ∈ [1, 4)`):
    - Direct `p`-bit rounding of `√a` is `rnSqrtScaled (A * 2^(p + 1))`;
    - Intermediate `P`-bit rounding of `√a` is `y = rnSqrtScaled (A * 2^(p + 2 * d + 1))`;
    - Two-step (double) rounding is `rnGrid (2^d) y 1`.
    Then `rnGrid (2^d) y 1 = rnSqrtScaled (A * 2^(p + 1))` IDENTICALLY! -/
theorem sqrt_double_rounding_free (p d A : Nat)
    (hp : 1 ≤ p) (hd : 2 ≤ d) (hdp : p + 2 ≤ d) (hA : A < 2 ^ (p + 1)) :
    rnGrid (2 ^ d) (rnSqrtScaled (A * 2 ^ (p + 2 * d + 1))) 1 =
    rnSqrtScaled (A * 2 ^ (p + 1)) := by
  let S_dir := A * 2 ^ (p + 1)
  let S_int := A * 2 ^ (p + 2 * d + 1)
  let m := rnSqrtScaled S_dir
  let y := rnSqrtScaled S_int
  have hpow_d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hhalf_pos : 0 < 2 ^ (d - 1) := Nat.two_pow_pos (d - 1)
  have h1_step_pos : 0 < 1 * 2 ^ d := by simpa using hpow_d_pos
  have hpow_d_eq : 2 * 2 ^ (d - 1) = 2 ^ d := by
    have hd1 : d = (d - 1) + 1 := by omega
    calc 2 * 2 ^ (d - 1) = 2 ^ (d - 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ ((d - 1) + 1) := (Nat.pow_succ 2 (d - 1)).symm
      _ = 2 ^ d := by rw [← hd1]
  have hSint_eq : S_int = S_dir * 2 ^ (2 * d) := by
    dsimp [S_int, S_dir]
    rw [Nat.mul_assoc, two_pow_mul_two_pow]
    congr 2; omega
  -- First, bound `m ≤ 2^p` because `A < 2^(p + 1)` implies `S_dir < 2^(2p + 2) < (2 * 2^p + 1)^2`.
  have hm_le : m ≤ 2 ^ p := by
    apply rnSqrtScaled_le_of_lt_sq S_dir (2 ^ p)
    have h1 : S_dir < 2 ^ (p + 1) * 2 ^ (p + 1) :=
      Nat.mul_lt_mul_of_pos_right hA (Nat.two_pow_pos (p + 1))
    have h2 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2] at h1
    have h3 : (2 * 2 ^ p) * (2 * 2 ^ p) < (2 * 2 ^ p + 1) * (2 * 2 ^ p + 1) := by
      have : 2 * 2 ^ p < 2 * 2 ^ p + 1 := by omega
      exact Nat.mul_lt_mul_of_lt_of_lt this this
    omega
  -- Key separation lemma at any midpoint `k ≤ 2^p`:
  -- Because `|S_dir - (2k + 1)^2| ≥ 1`, `S_int = S_dir * 2^(2d)` is separated from
  -- `(2 * mid_k)^2 = (2k + 1)^2 * 2^(2d)` by at least `2^(2d) > 4 * mid_k + 1`!
  have hsep_mid : ∀ k : Nat, k ≤ 2 ^ p →
      let mid := (2 * k + 1) * 2 ^ (d - 1)
      (S_dir < (2 * k + 1) * (2 * k + 1) → S_int < (2 * mid - 1) * (2 * mid - 1)) ∧
      ((2 * k + 1) * (2 * k + 1) < S_dir → (2 * mid + 1) * (2 * mid + 1) < S_int) := by
    intro k hk
    let mid := (2 * k + 1) * 2 ^ (d - 1)
    change (S_dir < (2 * k + 1) * (2 * k + 1) → S_int < (2 * mid - 1) * (2 * mid - 1)) ∧
           ((2 * k + 1) * (2 * k + 1) < S_dir → (2 * mid + 1) * (2 * mid + 1) < S_int)
    have h2mid : 2 * mid = (2 * k + 1) * 2 ^ d := by
      change 2 * ((2 * k + 1) * 2 ^ (d - 1)) = (2 * k + 1) * 2 ^ d
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * k + 1), Nat.mul_assoc, hpow_d_eq]
    have h2mid_sq : (2 * mid) * (2 * mid) = ((2 * k + 1) * (2 * k + 1)) * 2 ^ (2 * d) := by
      rw [h2mid]
      calc ((2 * k + 1) * 2 ^ d) * ((2 * k + 1) * 2 ^ d)
          = ((2 * k + 1) * (2 * k + 1)) * (2 ^ d * 2 ^ d) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc (2 ^ d) (2 * k + 1),
                  Nat.mul_comm (2 ^ d) (2 * k + 1), Nat.mul_assoc (2 * k + 1),
                  ← Nat.mul_assoc (2 * k + 1)]
        _ = ((2 * k + 1) * (2 * k + 1)) * 2 ^ (2 * d) := by
              rw [two_pow_mul_two_pow]; congr 2; omega
    -- Bound `4 * mid + 1 < 2^(2 * d)`:
    -- `mid = (2*k + 1) * 2^(d - 1) ≤ (2^(p + 1) + 1) * 2^(d - 1)`?
    -- Wait: if `k = 2^p`, then `S_dir < (2 * 2^p)^2 < (2 * 2^p + 1)^2`, and we actually
    -- have `4 * mid + 1 = 2 * (2*k + 1) * 2^d + 1`:
    -- Wait: when `k = 2^p`, `2 * (2 * 2^p + 1) * 2^d = (2^(p+2) + 2) * 2^d`, which for `d = p + 2`
    -- is `2^(2d) + 2 * 2^d > 2^(2d)`!
    -- Instead, for `k < 2^p` (`k ≤ 2^p - 1`), `2 * k + 1 ≤ 2^(p + 1) - 1`, so:
    -- `4 * mid + 1 = (2 * k + 1) * 2^(d + 1) + 1 ≤ (2^(p+1) - 1) * 2^(d+1) + 1 = 2^(p+d+2) - 2^(d+1) + 1 < 2^(p+d+2) ≤ 2^(2*d)`!
    -- And for `k = 2^p`, we don't even need the `1`-ulp separation because `S_dir < 2^(2p + 2) = (2 * 2^p)^2`
    -- gives `S_int < (2 * 2^p * 2^d)^2 < (2 * mid - 1)^2` directly!
    by_cases hklt : k < 2 ^ p
    · have h4mid_lt : 4 * mid + 1 < 2 ^ (2 * d) := by
        have h2k1 : 2 * k + 1 ≤ 2 ^ (p + 1) - 1 := by
          have : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have h4mid : 4 * mid = (2 * k + 1) * 2 ^ (d + 1) := by
          calc 4 * mid = 2 * (2 * mid) := by omega
            _ = 2 * ((2 * k + 1) * 2 ^ d) := by rw [h2mid]
            _ = (2 * k + 1) * (2 ^ d * 2) := by
                rw [Nat.mul_comm 2, Nat.mul_assoc]
            _ = (2 * k + 1) * 2 ^ (d + 1) := by rw [← Nat.pow_succ]
        have hle1 : (2 * k + 1) * 2 ^ (d + 1) ≤ (2 ^ (p + 1) - 1) * 2 ^ (d + 1) :=
          Nat.mul_le_mul_right (2 ^ (d + 1)) h2k1
        have hsub : (2 ^ (p + 1) - 1) * 2 ^ (d + 1) + 2 ^ (d + 1) = 2 ^ (p + d + 2) := by
          have hpos : 1 ≤ 2 ^ (p + 1) := Nat.two_pow_pos (p + 1)
          rw [Nat.sub_mul, Nat.one_mul, two_pow_mul_two_pow]
          have hle_pow : 2 ^ (d + 1) ≤ 2 ^ (p + 1 + (d + 1)) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hadd : p + 1 + (d + 1) = p + d + 2 := by omega
          rw [hadd] at hle_pow ⊢
          omega
        have hle2 : 2 ^ (p + d + 2) ≤ 2 ^ (2 * d) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hge2 : 2 ≤ 2 ^ (d + 1) := by
          have : 2 = 2 ^ 1 := rfl
          rw [this]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        omega
      constructor
      · intro hlt
        have hstep : S_dir + 1 ≤ (2 * k + 1) * (2 * k + 1) := hlt
        have hmul : (S_dir + 1) * 2 ^ (2 * d) ≤ ((2 * k + 1) * (2 * k + 1)) * 2 ^ (2 * d) :=
          Nat.mul_le_mul_right (2 ^ (2 * d)) hstep
        rw [Nat.add_mul, Nat.one_mul, ← hSint_eq, ← h2mid_sq] at hmul
        have hmid_pos : 1 ≤ 2 * mid := by
          have : 1 ≤ mid := Nat.mul_pos (by omega) hhalf_pos
          omega
        have hsq_diff : (2 * mid - 1) * (2 * mid - 1) + (4 * mid - 1) = (2 * mid) * (2 * mid) := by
          have h1 : (2 * mid - 1) * (2 * mid - 1) + (2 * mid - 1) + 2 * mid = (2 * mid) * (2 * mid) := by
            have h2 : (2 * mid - 1) + 1 = 2 * mid := by omega
            calc (2 * mid - 1) * (2 * mid - 1) + (2 * mid - 1) + 2 * mid
                = (2 * mid - 1) * ((2 * mid - 1) + 1) + 2 * mid := by
                    rw [Nat.mul_add, Nat.mul_one]
              _ = (2 * mid - 1) * (2 * mid) + 1 * (2 * mid) := by rw [h2, Nat.one_mul]
              _ = ((2 * mid - 1) + 1) * (2 * mid) := (Nat.add_mul _ _ _).symm
              _ = (2 * mid) * (2 * mid) := by rw [h2]
          omega
        omega
      · intro hgt
        have hstep : (2 * k + 1) * (2 * k + 1) + 1 ≤ S_dir := hgt
        have hmul : ((2 * k + 1) * (2 * k + 1) + 1) * 2 ^ (2 * d) ≤ S_dir * 2 ^ (2 * d) :=
          Nat.mul_le_mul_right (2 ^ (2 * d)) hstep
        rw [Nat.add_mul, Nat.one_mul, ← hSint_eq, ← h2mid_sq] at hmul
        have hsq_add : (2 * mid + 1) * (2 * mid + 1) = (2 * mid) * (2 * mid) + 4 * mid + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        omega
    · -- Boundary case `k = 2^p`: `S_dir < (2 * 2^p)^2 < (2 * 2^p + 1)^2` always holds!
      have hkeq : k = 2 ^ p := by omega
      subst hkeq
      have hSdir_lt : S_dir < (2 * 2 ^ p) * (2 * 2 ^ p) := by
        have h1 : S_dir < 2 ^ (p + 1) * 2 ^ (p + 1) :=
          Nat.mul_lt_mul_of_pos_right hA (Nat.two_pow_pos (p + 1))
        have h2 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h2] at h1
        exact h1
      constructor
      · intro _
        have hSint_lt : S_int < ((2 * 2 ^ p) * 2 ^ d) * ((2 * 2 ^ p) * 2 ^ d) := by
          have h1 : S_int < ((2 * 2 ^ p) * (2 * 2 ^ p)) * 2 ^ (2 * d) := by
            rw [hSint_eq]
            exact Nat.mul_lt_mul_of_pos_right hSdir_lt (Nat.two_pow_pos (2 * d))
          have h2 : ((2 * 2 ^ p) * 2 ^ d) * ((2 * 2 ^ p) * 2 ^ d) =
              ((2 * 2 ^ p) * (2 * 2 ^ p)) * 2 ^ (2 * d) := by
            calc ((2 * 2 ^ p) * 2 ^ d) * ((2 * 2 ^ p) * 2 ^ d)
                = ((2 * 2 ^ p) * (2 * 2 ^ p)) * (2 ^ d * 2 ^ d) := by
                    rw [Nat.mul_assoc, ← Nat.mul_assoc (2 ^ d) (2 * 2 ^ p),
                        Nat.mul_comm (2 ^ d) (2 * 2 ^ p), Nat.mul_assoc (2 * 2 ^ p),
                        ← Nat.mul_assoc (2 * 2 ^ p)]
              _ = ((2 * 2 ^ p) * (2 * 2 ^ p)) * 2 ^ (2 * d) := by
                    rw [two_pow_mul_two_pow]; congr 2; omega
          rw [h2]; exact h1
        have hle_mid : (2 * 2 ^ p) * 2 ^ d ≤ 2 * mid - 1 := by
          rw [h2mid, Nat.add_mul, Nat.one_mul]
          have : 2 ≤ 2 ^ d := by
            have : 2 = 2 ^ 1 := rfl
            rw [this]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hsq_le : ((2 * 2 ^ p) * 2 ^ d) * ((2 * 2 ^ p) * 2 ^ d) ≤
            (2 * mid - 1) * (2 * mid - 1) := Nat.mul_le_mul hle_mid hle_mid
        omega
      · intro hgt
        have h1 : (2 * 2 ^ p) * (2 * 2 ^ p) < (2 * 2 ^ p + 1) * (2 * 2 ^ p + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
        omega
  -- Now prove `rnGrid (2^d) y 1 = m` directly from `hsep_mid` at `k = m` and `k = m - 1`!
  unfold rnGrid
  apply rnNat_eq_of_strict_interval y (1 * 2 ^ d) m h1_step_pos
  · by_cases hm0 : m = 0
    · left; exact hm0
    · right
      -- Since `m = rnSqrtScaled S_dir > 0`, we must have `(2*(m - 1) + 1)^2 < S_dir`.
      have hgt_dir : (2 * (m - 1) + 1) * (2 * (m - 1) + 1) < S_dir := by
        have hne := sqrt_never_exact_midpoint p A (m - 1)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hle := rnSqrtScaled_le_of_lt_sq S_dir (m - 1) hlt
          omega
        · exact hgt
      have hsep_prev := (hsep_mid (m - 1) (by omega)).2 hgt_dir
      let mid_prev := (2 * (m - 1) + 1) * 2 ^ (d - 1)
      have hy_ge : mid_prev + 1 ≤ y :=
        rnSqrtScaled_ge_of_gt_sq S_int mid_prev hsep_prev
      have h2mid_prev : 2 * mid_prev = (2 * (m - 1) + 1) * (1 * 2 ^ d) := by
        rw [Nat.one_mul]
        change 2 * ((2 * (m - 1) + 1) * 2 ^ (d - 1)) = (2 * (m - 1) + 1) * 2 ^ d
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * (m - 1) + 1), Nat.mul_assoc, hpow_d_eq]
      omega
  · -- Upper bound: `S_dir < (2 * m + 1)^2`.
    have hlt_dir : S_dir < (2 * m + 1) * (2 * m + 1) := by
      have hne := sqrt_never_exact_midpoint p A m
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · have hge := rnSqrtScaled_ge_of_gt_sq S_dir m hgt
        omega
    have hsep_cur := (hsep_mid m hm_le).1 hlt_dir
    let mid_cur := (2 * m + 1) * 2 ^ (d - 1)
    have hmid_cur_pos : 1 ≤ mid_cur := Nat.mul_pos (by omega) hhalf_pos
    have h2sub : 2 * (mid_cur - 1) + 1 = 2 * mid_cur - 1 := by omega
    have hy_le : y ≤ mid_cur - 1 :=
      rnSqrtScaled_le_of_lt_sq S_int (mid_cur - 1) (by rw [h2sub]; exact hsep_cur)
    have h2mid_cur : 2 * mid_cur = (2 * m + 1) * (1 * 2 ^ d) := by
      rw [Nat.one_mul]
      change 2 * ((2 * m + 1) * 2 ^ (d - 1)) = (2 * m + 1) * 2 ^ d
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * m + 1), Nat.mul_assoc, hpow_d_eq]
    omega

/-- Instantiation of square-root double-rounding freedom for every narrow IEEE-754 width
    `w ∈ {f32, f16, bf16}` computed in `f64` (`P = 53`). -/
theorem f64_sqrt_no_double_rounding (w : FloatWidth) (hw : w.isNarrow = true)
    (A : Nat) (hA : A < 2 ^ (w.precision + 1)) :
    rnGrid (2 ^ w.gapToF64) (rnSqrtScaled (A * 2 ^ (w.precision + 2 * w.gapToF64 + 1))) 1 =
    rnSqrtScaled (A * 2 ^ (w.precision + 1)) := by
  have hgb := FloatWidth.gapToF64_bounds w hw
  have hp8 := FloatWidth.precision_ge_8 w
  exact sqrt_double_rounding_free w.precision w.gapToF64 A
    (by omega) hgb.2.1 hgb.1 hA


/-! ## 5. Stage-1 Type System, Strict S50 Non-Mixing & End-to-End Lowering Soundness -/

abbrev VarId := Nat
abbrev FnId := Nat

/-- Stage-1 resolved types with distinct IEEE-754 float widths (`CLAUDE_AUDIT S50`),
    aligned with `S1Type` in `zed/selfhost/stage1_driver/s1_type_res.zed`. -/
inductive S1Type where
  | tInt
  | tBool
  | tStr
  | tFloat (w : FloatWidth)
  | tArray (elem : S1Type)
  | tTuple (a b : S1Type)
  | tMap (k v : S1Type)
  | tSet (elem : S1Type)
  deriving DecidableEq, Repr

/-- Surface type syntax before S50 resolution. -/
inductive SurfaceType where
  | stInt
  | stBool
  | stStr
  | stFloat (name : SurfaceFloatName)
  | stArray (elem : SurfaceType)
  | stTuple (a b : SurfaceType)
  | stMap (k v : SurfaceType)
  | stSet (elem : SurfaceType)
  deriving DecidableEq, Repr

/-- C15 predicate (`key_ty_has_float` in `s1_type_res.zed`): returns `true` iff type `t`
    is or recursively contains ANY floating-point type (`f64`, `f32`, `f16`, or `bf16`). -/
def S1Type.containsFloat : S1Type → Bool
  | .tInt        => false
  | .tBool       => false
  | .tStr        => false
  | .tFloat _    => true
  | .tArray e    => e.containsFloat
  | .tTuple a b  => a.containsFloat || b.containsFloat
  | .tMap k v    => k.containsFloat || v.containsFloat
  | .tSet e      => e.containsFloat

/-- Every distinct IEEE-754 float width is detected by `S1Type.containsFloat`. -/
theorem S1Type.containsFloat_all_widths (w : FloatWidth) :
    (S1Type.tFloat w).containsFloat = true := rfl

/-- Surface type resolution errors combining S50 float-width rejection and C15 key check. -/
inductive TypeResolveError where
  | floatErr (err : FloatResolveError)
  | invalidFloatKeyType (ty : S1Type)
  deriving DecidableEq, Repr

/-- Sound S50 + C15 surface type resolver:
    - Resolves supported float widths (`f64`, `f32`, `f16`, `bf16`) to distinct `tFloat w`;
    - Fail-closed rejects all sub-16-bit and unsupported float formats;
    - Rejects `Map(k, v)` when `k.containsFloat` and `Set(e)` when `e.containsFloat`
      across ALL four float widths (`C15`). -/
def resolveSurfaceType : SurfaceType → Except TypeResolveError S1Type
  | .stInt => .ok .tInt
  | .stBool => .ok .tBool
  | .stStr => .ok .tStr
  | .stFloat nm =>
      match resolveSurfaceFloat nm with
      | .ok w => .ok (.tFloat w)
      | .error e => .error (.floatErr e)
  | .stArray e =>
      match resolveSurfaceType e with
      | .ok et => .ok (.tArray et)
      | .error err => .error err
  | .stTuple a b =>
      match resolveSurfaceType a with
      | .error err => .error err
      | .ok ta =>
          match resolveSurfaceType b with
          | .error err => .error err
          | .ok tb => .ok (.tTuple ta tb)
  | .stMap k v =>
      match resolveSurfaceType k with
      | .error err => .error err
      | .ok tk =>
          if tk.containsFloat then
            .error (.invalidFloatKeyType tk)
          else
            match resolveSurfaceType v with
            | .error err => .error err
            | .ok tv => .ok (.tMap tk tv)
  | .stSet e =>
      match resolveSurfaceType e with
      | .error err => .error err
      | .ok te =>
          if te.containsFloat then
            .error (.invalidFloatKeyType te)
          else
            .ok (.tSet te)

/-- Fail-closed C15 theorem: `Map(f, v)` is rejected for EVERY supported float width
    `f ∈ {sf64, sf32, sf16, sbf16}` (and also rejected for sub-16-bit widths). -/
theorem resolveSurfaceType_rejects_float_map_keys (nm : SurfaceFloatName) (v : SurfaceType) :
    ∀ ty : S1Type, resolveSurfaceType (.stMap (.stFloat nm) v) ≠ .ok ty := by
  intro ty
  cases h : resolveSurfaceFloat nm with
  | error e =>
      simp [resolveSurfaceType, h]
  | ok w =>
      simp [resolveSurfaceType, h, S1Type.containsFloat]

/-- Fail-closed C15 theorem: `Set(f)` is rejected for EVERY float width `nm`. -/
theorem resolveSurfaceType_rejects_float_set_elems (nm : SurfaceFloatName) :
    ∀ ty : S1Type, resolveSurfaceType (.stSet (.stFloat nm)) ≠ .ok ty := by
  intro ty
  cases h : resolveSurfaceFloat nm with
  | error e =>
      simp [resolveSurfaceType, h]
  | ok w =>
      simp [resolveSurfaceType, h, S1Type.containsFloat]

/-- Fail-closed S50 theorem: any `stFloat s` with `s.isSub16Bit = true` is rejected. -/
theorem resolveSurfaceType_rejects_sub16 (s : SurfaceFloatName) (hsub : s.isSub16Bit = true) :
    resolveSurfaceType (.stFloat s) = .error (.floatErr (.unsupportedSub16Bit s s.bitWidth)) := by
  unfold resolveSurfaceType
  rw [resolveSurfaceFloat_rejects_all_sub16 s hsub]

/-! ### 5.1 Stage-1 Float Expression AST & Static Typechecker (Strict S50 Non-Mixing) -/

/-- IEEE-754 binary arithmetic operations covered by S50 (`+`, `-`, `*`, `/`). -/
inductive FloatBinOp where
  | add
  | sub
  | mul
  | div
  deriving DecidableEq, Repr

/-- IEEE-754 unary float operations (`neg`, `abs`, `sqrt`). -/
inductive FloatUnaryOp where
  | neg
  | abs
  | sqrt
  deriving DecidableEq, Repr

/-- IEEE-754 float comparison operations. -/
inductive FloatCmpOp where
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  deriving DecidableEq, Repr

/-- Stage-1 expression AST modeling float literals, binary/unary arithmetic,
    comparisons, explicit float casts, conditionals, typed `let` bindings,
    and homogeneous float pair/array construction. -/
inductive S1Expr where
  | var (x : VarId)
  | litFloat (w : FloatWidth) (raw : Nat)
  | litInt (n : Int)
  | litBool (b : Bool)
  | binArith (op : FloatBinOp) (lhs rhs : S1Expr)
  | unaryOp (op : FloatUnaryOp) (arg : S1Expr)
  | cmp (op : FloatCmpOp) (lhs rhs : S1Expr)
  | castFloat (dst : SurfaceFloatName) (arg : S1Expr)
  | ifElse (cond tBranch fBranch : S1Expr)
  | letBind (x : VarId) (ann : Option SurfaceFloatName) (rhs body : S1Expr)
  | mkFloatPair (elemAnn : SurfaceFloatName) (fst snd : S1Expr)
  deriving DecidableEq, Repr

/-- Static type environment mapping variable identifiers to resolved `S1Type`. -/
abbrev TyEnv := List (VarId × S1Type)

def lookupTy (Γ : TyEnv) (x : VarId) : Option S1Type :=
  match Γ with
  | [] => none
  | (y, ty) :: rest => if x == y then some ty else lookupTy rest x

/-- Diagnostic errors emitted by the Stage-1 S50 static typechecker. -/
inductive S1TypeError where
  | unboundVar (x : VarId)
  | mixedFloatWidth (lhs rhs : FloatWidth)
  | nonFloatOperand (actual : S1Type)
  | nonBoolCondition (actual : S1Type)
  | branchTypeMismatch (tTy fTy : S1Type)
  | letAnnotationMismatch (expected actual : S1Type)
  | elemTypeMismatch (expected actual : S1Type)
  | unsupportedFloat (err : FloatResolveError)
  deriving DecidableEq, Repr

/-- Stage-1 S50 static typechecker:
    1. Binary float arithmetic (`+`, `-`, `*`, `/`) requires `lhs : tFloat w1`,
       `rhs : tFloat w2`, and STRICT equality `w1 = w2` (no implicit widening!).
    2. Float comparisons require `lhs : tFloat w1`, `rhs : tFloat w2`, `w1 = w2`.
    3. Unary float operations (`neg`, `abs`, `sqrt`) preserve exact width `w`.
    4. Explicit `castFloat dst arg` resolves `dst` (fail-closed rejecting sub-16-bit!),
       requires `arg : tFloat src`, and returns `tFloat dstW`.
    5. `ifElse` requires `cond : tBool` and identical branch types (rejecting mixed
       float widths `w1 ≠ w2` with `.mixedFloatWidth w1 w2`).
    6. `letBind` with optional float annotation resolves the annotation fail-closed
       and rejects any RHS whose type differs (reporting `.mixedFloatWidth` when both
       are floats of different widths).
    7. `mkFloatPair` resolves `elemAnn` fail-closed and checks both elements have
       exact width `w`. -/
def typecheck (Γ : TyEnv) : S1Expr → Except S1TypeError S1Type
  | .var x =>
      match lookupTy Γ x with
      | some ty => .ok ty
      | none => .error (.unboundVar x)
  | .litFloat w _ => .ok (.tFloat w)
  | .litInt _ => .ok .tInt
  | .litBool _ => .ok .tBool
  | .binArith _ lhs rhs =>
      match typecheck Γ lhs with
      | .error err => .error err
      | .ok (.tFloat w1) =>
          match typecheck Γ rhs with
          | .error err => .error err
          | .ok (.tFloat w2) =>
              if w1 == w2 then .ok (.tFloat w1)
              else .error (.mixedFloatWidth w1 w2)
          | .ok other => .error (.nonFloatOperand other)
      | .ok other => .error (.nonFloatOperand other)
  | .unaryOp _ arg =>
      match typecheck Γ arg with
      | .error err => .error err
      | .ok (.tFloat w) => .ok (.tFloat w)
      | .ok other => .error (.nonFloatOperand other)
  | .cmp _ lhs rhs =>
      match typecheck Γ lhs with
      | .error err => .error err
      | .ok (.tFloat w1) =>
          match typecheck Γ rhs with
          | .error err => .error err
          | .ok (.tFloat w2) =>
              if w1 == w2 then .ok .tBool
              else .error (.mixedFloatWidth w1 w2)
          | .ok other => .error (.nonFloatOperand other)
      | .ok other => .error (.nonFloatOperand other)
  | .castFloat dst arg =>
      match resolveSurfaceFloat dst with
      | .error err => .error (.unsupportedFloat err)
      | .ok dstW =>
          match typecheck Γ arg with
          | .error err => .error err
          | .ok (.tFloat _) => .ok (.tFloat dstW)
          | .ok other => .error (.nonFloatOperand other)
  | .ifElse cond tBranch fBranch =>
      match typecheck Γ cond with
      | .error err => .error err
      | .ok .tBool =>
          match typecheck Γ tBranch with
          | .error err => .error err
          | .ok tTy =>
              match typecheck Γ fBranch with
              | .error err => .error err
              | .ok fTy =>
                  if tTy == fTy then .ok tTy
                  else
                    match tTy, fTy with
                    | .tFloat w1, .tFloat w2 => .error (.mixedFloatWidth w1 w2)
                    | _, _ => .error (.branchTypeMismatch tTy fTy)
      | .ok other => .error (.nonBoolCondition other)
  | .letBind x ann rhs body =>
      match ann with
      | none =>
          match typecheck Γ rhs with
          | .error err => .error err
          | .ok rTy => typecheck ((x, rTy) :: Γ) body
      | some sf =>
          match resolveSurfaceFloat sf with
          | .error err => .error (.unsupportedFloat err)
          | .ok wExp =>
              match typecheck Γ rhs with
              | .error err => .error err
              | .ok (.tFloat wAct) =>
                  if wExp == wAct then
                    typecheck ((x, .tFloat wExp) :: Γ) body
                  else
                    .error (.mixedFloatWidth wExp wAct)
              | .ok other => .error (.letAnnotationMismatch (.tFloat wExp) other)
  | .mkFloatPair elemAnn fst snd =>
      match resolveSurfaceFloat elemAnn with
      | .error err => .error (.unsupportedFloat err)
      | .ok w =>
          match typecheck Γ fst with
          | .error err => .error err
          | .ok (.tFloat w1) =>
              if w == w1 then
                match typecheck Γ snd with
                | .error err => .error err
                | .ok (.tFloat w2) =>
                    if w == w2 then .ok (.tTuple (.tFloat w) (.tFloat w))
                    else .error (.mixedFloatWidth w w2)
                | .ok other => .error (.elemTypeMismatch (.tFloat w) other)
              else .error (.mixedFloatWidth w w1)
          | .ok other => .error (.elemTypeMismatch (.tFloat w) other)

/-! ### 5.2 Strict S50 Non-Mixing & Fail-Closed Sub-16-Bit Rejection Theorems -/

/-- Strict S50 Non-Mixing (Binary Arithmetic):
    If `lhs : tFloat w1` and `rhs : tFloat w2` with `w1 ≠ w2`, then `binArith op lhs rhs`
    is unconditionally rejected with `.error (.mixedFloatWidth w1 w2)` for every
    `op ∈ {add, sub, mul, div}`. -/
theorem typecheck_rejects_mixed_binArith (Γ : TyEnv) (op : FloatBinOp) (lhs rhs : S1Expr)
    (w1 w2 : FloatWidth) (hl : typecheck Γ lhs = .ok (.tFloat w1))
    (hr : typecheck Γ rhs = .ok (.tFloat w2)) (hne : w1 ≠ w2) :
    typecheck Γ (.binArith op lhs rhs) = .error (.mixedFloatWidth w1 w2) := by
  unfold typecheck
  rw [hl, hr]
  have hbeq : (w1 == w2) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Strict S50 Non-Mixing (Comparisons):
    If `lhs : tFloat w1` and `rhs : tFloat w2` with `w1 ≠ w2`, then `cmp op lhs rhs`
    is unconditionally rejected with `.error (.mixedFloatWidth w1 w2)`. -/
theorem typecheck_rejects_mixed_cmp (Γ : TyEnv) (op : FloatCmpOp) (lhs rhs : S1Expr)
    (w1 w2 : FloatWidth) (hl : typecheck Γ lhs = .ok (.tFloat w1))
    (hr : typecheck Γ rhs = .ok (.tFloat w2)) (hne : w1 ≠ w2) :
    typecheck Γ (.cmp op lhs rhs) = .error (.mixedFloatWidth w1 w2) := by
  unfold typecheck
  rw [hl, hr]
  have hbeq : (w1 == w2) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Strict S50 Non-Mixing (`if`/`else` Branches):
    If `cond : tBool`, `tBranch : tFloat w1`, `fBranch : tFloat w2`, and `w1 ≠ w2`,
    then `ifElse cond tBranch fBranch` is unconditionally rejected with
    `.error (.mixedFloatWidth w1 w2)`. -/
theorem typecheck_rejects_mixed_ifElse (Γ : TyEnv) (cond tBranch fBranch : S1Expr)
    (w1 w2 : FloatWidth) (hc : typecheck Γ cond = .ok .tBool)
    (ht : typecheck Γ tBranch = .ok (.tFloat w1))
    (hf : typecheck Γ fBranch = .ok (.tFloat w2)) (hne : w1 ≠ w2) :
    typecheck Γ (.ifElse cond tBranch fBranch) = .error (.mixedFloatWidth w1 w2) := by
  unfold typecheck
  rw [hc, ht, hf]
  have hneTy : S1Type.tFloat w1 ≠ S1Type.tFloat w2 := fun h => hne (by cases h; rfl)
  have hbeq : (S1Type.tFloat w1 == S1Type.tFloat w2) = false := beq_false_of_ne hneTy
  simp [hbeq]

/-- Strict S50 Non-Mixing (`let` Binding Annotation):
    Annotating a `let` binding with a supported float width `wExp` and supplying a
    RHS of a different float width `wAct ≠ wExp` is unconditionally rejected. -/
theorem typecheck_rejects_mixed_letBind (Γ : TyEnv) (x : VarId) (sf : SurfaceFloatName)
    (rhs body : S1Expr) (wExp wAct : FloatWidth)
    (hres : resolveSurfaceFloat sf = .ok wExp)
    (hrhs : typecheck Γ rhs = .ok (.tFloat wAct)) (hne : wExp ≠ wAct) :
    typecheck Γ (.letBind x (some sf) rhs body) = .error (.mixedFloatWidth wExp wAct) := by
  unfold typecheck
  dsimp only
  rw [hres, hrhs]
  have hbeq : (wExp == wAct) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Explicit Cast Soundness:
    `castFloat dst arg` is the explicit width conversion mechanism: for any supported
    target `dst` resolving to `dstW` and any `arg : tFloat srcW`, `castFloat dst arg`
    typechecks cleanly to `tFloat dstW`, enabling cross-width arithmetic ONLY via
    explicit casts. -/
theorem typecheck_explicit_cast_ok (Γ : TyEnv) (dst : SurfaceFloatName) (arg : S1Expr)
    (srcW dstW : FloatWidth) (hres : resolveSurfaceFloat dst = .ok dstW)
    (harg : typecheck Γ arg = .ok (.tFloat srcW)) :
    typecheck Γ (.castFloat dst arg) = .ok (.tFloat dstW) := by
  unfold typecheck
  rw [hres, harg]

/-- Fail-Closed Sub-16-Bit Rejection in `castFloat`:
    Casting to ANY sub-16-bit format (`bf8`, `f8e4m3`, `f4e2m1`, etc.) is rejected. -/
theorem typecheck_cast_rejects_sub16 (Γ : TyEnv) (s : SurfaceFloatName) (arg : S1Expr)
    (hsub : s.isSub16Bit = true) :
    typecheck Γ (.castFloat s arg) =
      .error (.unsupportedFloat (.unsupportedSub16Bit s s.bitWidth)) := by
  unfold typecheck
  rw [resolveSurfaceFloat_rejects_all_sub16 s hsub]

/-- Fail-Closed Sub-16-Bit Rejection in `letBind`:
    Annotating a `let` binding with ANY sub-16-bit format is unconditionally rejected. -/
theorem typecheck_letBind_rejects_sub16 (Γ : TyEnv) (x : VarId) (s : SurfaceFloatName)
    (rhs body : S1Expr) (hsub : s.isSub16Bit = true) :
    typecheck Γ (.letBind x (some s) rhs body) =
      .error (.unsupportedFloat (.unsupportedSub16Bit s s.bitWidth)) := by
  unfold typecheck
  dsimp only
  rw [resolveSurfaceFloat_rejects_all_sub16 s hsub]

/-- Fail-Closed Sub-16-Bit Rejection in `mkFloatPair`:
    Constructing a homogeneous float pair with ANY sub-16-bit element type is rejected. -/
theorem typecheck_mkFloatPair_rejects_sub16 (Γ : TyEnv) (s : SurfaceFloatName)
    (fst snd : S1Expr) (hsub : s.isSub16Bit = true) :
    typecheck Γ (.mkFloatPair s fst snd) =
      .error (.unsupportedFloat (.unsupportedSub16Bit s s.bitWidth)) := by
  unfold typecheck
  rw [resolveSurfaceFloat_rejects_all_sub16 s hsub]

/-! ### 5.3 Runtime Semantics, Progress, Width Preservation & Lowering Equivalence -/

/-- Runtime values for Stage-1 evaluation. Every floating-point value carries its
    exact `FloatWidth` tag. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vFloat (w : FloatWidth) (raw : Nat)
  | vTuple (a b : Val)
  deriving DecidableEq, Repr

/-- Semantic type predicate for runtime values (`hasTypeVal v ty`). -/
def hasTypeVal : Val → S1Type → Prop
  | .vInt _, .tInt => True
  | .vBool _, .tBool => True
  | .vFloat w _, .tFloat w' => w = w'
  | .vTuple a b, .tTuple ta tb => hasTypeVal a ta ∧ hasTypeVal b tb
  | _, _ => False

/-- Runtime environment mapping `VarId` to `Val`. -/
abbrev ValEnv := List (VarId × Val)

def lookupVal (ρ : ValEnv) (x : VarId) : Option Val :=
  match ρ with
  | [] => none
  | (y, v) :: rest => if x == y then some v else lookupVal rest x

/-- Environment well-typedness invariant `EnvMatches Γ ρ`: every variable bound in `Γ`
    exists in `ρ` with a value of the exact same `S1Type` (including exact `FloatWidth`). -/
def EnvMatches (Γ : TyEnv) (ρ : ValEnv) : Prop :=
  ∀ x ty, lookupTy Γ x = some ty → ∃ v, lookupVal ρ x = some v ∧ hasTypeVal v ty

theorem EnvMatches_cons {Γ : TyEnv} {ρ : ValEnv} {x : VarId} {ty : S1Type} {v : Val}
    (hmatch : EnvMatches Γ ρ) (hv : hasTypeVal v ty) :
    EnvMatches ((x, ty) :: Γ) ((x, v) :: ρ) := by
  intro y ty' hlook
  unfold lookupTy at hlook
  unfold lookupVal
  by_cases hxy : (y == x) = true
  · simp [hxy] at hlook ⊢
    subst hlook
    exact hv
  · simp [hxy] at hlook ⊢
    exact hmatch y ty' hlook

/-- Abstract IEEE-754 arithmetic semantics bundle parameterized by width:
    - `directBin w op a b`: direct single-rounded IEEE-754 operation at width `w`;
    - `directUnary w op a`: direct single-rounded unary operation (`neg`, `abs`, `sqrt`) at width `w`;
    - `promoteToF64 w a`: exact promotion of a `w`-bit float to `f64`;
    - `roundFromF64 w x`: single IEEE-754 RN rounding from `f64` to `w`;
    - `castW src dst a`: explicit IEEE-754 conversion from `src` to `dst`;
    - `cmpW w op a b`: IEEE-754 comparison at width `w`.
    The two law fields (`bin_lower_eq`, `unary_lower_eq`) capture the exact
    double-rounding-free lowering contract proved constructively in Section 4 for
    `+`, `-`, `*`, `/`, `sqrt` on all narrow widths `w ∈ {f32, f16, bf16}` via `f64`! -/
structure Ieee754Sem where
  directBin : FloatWidth → FloatBinOp → Nat → Nat → Nat
  directUnary : FloatWidth → FloatUnaryOp → Nat → Nat
  promoteToF64 : FloatWidth → Nat → Nat
  roundFromF64 : FloatWidth → Nat → Nat
  castW : FloatWidth → FloatWidth → Nat → Nat
  cmpW : FloatWidth → FloatCmpOp → Nat → Nat → Bool
  /-- Absence of double rounding for `+`, `-`, `*`, `/` via `f64` promotion (Section 4.1–4.3). -/
  bin_lower_eq : ∀ w op a b,
    roundFromF64 w (directBin .f64 op (promoteToF64 w a) (promoteToF64 w b)) =
    directBin w op a b
  /-- Absence of double rounding for `neg`, `abs`, `sqrt` via `f64` promotion (Section 4.4). -/
  unary_lower_eq : ∀ w op a,
    roundFromF64 w (directUnary .f64 op (promoteToF64 w a)) =
    directUnary w op a

/-- Direct single-rounding Stage-1 evaluator (`evalDirect`). -/
def evalDirect (sem : Ieee754Sem) (ρ : ValEnv) : S1Expr → Option Val
  | .var x => lookupVal ρ x
  | .litFloat w r => some (.vFloat w r)
  | .litInt n => some (.vInt n)
  | .litBool b => some (.vBool b)
  | .binArith op lhs rhs =>
      match evalDirect sem ρ lhs, evalDirect sem ρ rhs with
      | some (.vFloat w1 a), some (.vFloat w2 b) =>
          if w1 == w2 then some (.vFloat w1 (sem.directBin w1 op a b))
          else none
      | _, _ => none
  | .unaryOp op arg =>
      match evalDirect sem ρ arg with
      | some (.vFloat w a) => some (.vFloat w (sem.directUnary w op a))
      | _ => none
  | .cmp op lhs rhs =>
      match evalDirect sem ρ lhs, evalDirect sem ρ rhs with
      | some (.vFloat w1 a), some (.vFloat w2 b) =>
          if w1 == w2 then some (.vBool (sem.cmpW w1 op a b))
          else none
      | _, _ => none
  | .castFloat dst arg =>
      match resolveSurfaceFloat dst, evalDirect sem ρ arg with
      | .ok dstW, some (.vFloat srcW a) => some (.vFloat dstW (sem.castW srcW dstW a))
      | _, _ => none
  | .ifElse cond tBranch fBranch =>
      match evalDirect sem ρ cond with
      | some (.vBool true) => evalDirect sem ρ tBranch
      | some (.vBool false) => evalDirect sem ρ fBranch
      | _ => none
  | .letBind x _ rhs body =>
      match evalDirect sem ρ rhs with
      | some v => evalDirect sem ((x, v) :: ρ) body
      | none => none
  | .mkFloatPair elemAnn fst snd =>
      match resolveSurfaceFloat elemAnn, evalDirect sem ρ fst, evalDirect sem ρ snd with
      | .ok w, some (.vFloat w1 a), some (.vFloat w2 b) =>
          if (w == w1) && (w == w2) then some (.vTuple (.vFloat w1 a) (.vFloat w2 b))
          else none
      | _, _, _ => none

/-- Lowered Stage-1 evaluator (`evalLowered`): promotes narrow `w`-operands to `f64`,
    executes `+`, `-`, `*`, `/`, `neg`, `abs`, `sqrt` in `f64`, and rounds back to `w`. -/
def evalLowered (sem : Ieee754Sem) (ρ : ValEnv) : S1Expr → Option Val
  | .var x => lookupVal ρ x
  | .litFloat w r => some (.vFloat w r)
  | .litInt n => some (.vInt n)
  | .litBool b => some (.vBool b)
  | .binArith op lhs rhs =>
      match evalLowered sem ρ lhs, evalLowered sem ρ rhs with
      | some (.vFloat w1 a), some (.vFloat w2 b) =>
          if w1 == w2 then
            let fa := sem.promoteToF64 w1 a
            let fb := sem.promoteToF64 w1 b
            let fres := sem.directBin .f64 op fa fb
            some (.vFloat w1 (sem.roundFromF64 w1 fres))
          else none
      | _, _ => none
  | .unaryOp op arg =>
      match evalLowered sem ρ arg with
      | some (.vFloat w a) =>
          let fa := sem.promoteToF64 w a
          let fres := sem.directUnary .f64 op fa
          some (.vFloat w (sem.roundFromF64 w fres))
      | _ => none
  | .cmp op lhs rhs =>
      match evalLowered sem ρ lhs, evalLowered sem ρ rhs with
      | some (.vFloat w1 a), some (.vFloat w2 b) =>
          if w1 == w2 then some (.vBool (sem.cmpW w1 op a b))
          else none
      | _, _ => none
  | .castFloat dst arg =>
      match resolveSurfaceFloat dst, evalLowered sem ρ arg with
      | .ok dstW, some (.vFloat srcW a) => some (.vFloat dstW (sem.castW srcW dstW a))
      | _, _ => none
  | .ifElse cond tBranch fBranch =>
      match evalLowered sem ρ cond with
      | some (.vBool true) => evalLowered sem ρ tBranch
      | some (.vBool false) => evalLowered sem ρ fBranch
      | _ => none
  | .letBind x _ rhs body =>
      match evalLowered sem ρ rhs with
      | some v => evalLowered sem ((x, v) :: ρ) body
      | none => none
  | .mkFloatPair elemAnn fst snd =>
      match resolveSurfaceFloat elemAnn, evalLowered sem ρ fst, evalLowered sem ρ snd with
      | .ok w, some (.vFloat w1 a), some (.vFloat w2 b) =>
          if (w == w1) && (w == w2) then some (.vTuple (.vFloat w1 a) (.vFloat w2 b))
          else none
      | _, _, _ => none

/-- Bit-identical equivalence of `evalLowered` and `evalDirect` on ALL expressions. -/
theorem evalLowered_eq_evalDirect (sem : Ieee754Sem) :
    ∀ (e : S1Expr) (ρ : ValEnv), evalLowered sem ρ e = evalDirect sem ρ e := by
  intro e
  induction e with
  | var x => intro ρ; rfl
  | litFloat w r => intro ρ; rfl
  | litInt n => intro ρ; rfl
  | litBool b => intro ρ; rfl
  | binArith op lhs rhs ihl ihr =>
      intro ρ
      unfold evalLowered evalDirect
      rw [ihl ρ, ihr ρ]
      cases evalDirect sem ρ lhs with
      | none => rfl
      | some v1 =>
          cases v1 with
          | vFloat w1 a =>
              cases evalDirect sem ρ rhs with
              | none => rfl
              | some v2 =>
                  cases v2 with
                  | vFloat w2 b =>
                      by_cases hw : (w1 == w2) = true
                      · simp [hw, sem.bin_lower_eq]
                      · simp [hw]
                  | _ => rfl
          | _ => rfl
  | unaryOp op arg ih =>
      intro ρ
      unfold evalLowered evalDirect
      rw [ih ρ]
      cases evalDirect sem ρ arg with
      | none => rfl
      | some v =>
          cases v with
          | vFloat w a => simp [sem.unary_lower_eq]
          | _ => rfl
  | cmp op lhs rhs ihl ihr =>
      intro ρ
      unfold evalLowered evalDirect
      rw [ihl ρ, ihr ρ]
  | castFloat dst arg ih =>
      intro ρ
      unfold evalLowered evalDirect
      rw [ih ρ]
  | ifElse cond tBranch fBranch ihc iht ihf =>
      intro ρ
      unfold evalLowered evalDirect
      rw [ihc ρ]
      cases evalDirect sem ρ cond with
      | none => rfl
      | some v =>
          cases v with
          | vBool b =>
              cases b
              · exact ihf ρ
              · exact iht ρ
          | _ => rfl
  | letBind x ann rhs body ihr ihb =>
      intro ρ
      unfold evalLowered evalDirect
      rw [ihr ρ]
      cases evalDirect sem ρ rhs with
      | none => rfl
      | some v => exact ihb ((x, v) :: ρ)
  | mkFloatPair elemAnn fst snd ihf ihs =>
      intro ρ
      unfold evalLowered evalDirect
      rw [ihf ρ, ihs ρ]

/-- **MASTER STAGE-1 S50 SOUNDNESS THEOREM (Progress + Exact Width Preservation +
    Bit-Identical `f64`-Lowering Equivalence)**:
    If `typecheck Γ e = .ok ty` and `EnvMatches Γ ρ`, then:
    1. **Progress**: `evalDirect sem ρ e` and `evalLowered sem ρ e` both succeed (`some v`);
    2. **Exact Width Preservation**: `hasTypeVal v ty` holds (no width drift or tag corruption);
    3. **Bit-Identical Lowering Equivalence**: `evalLowered sem ρ e = evalDirect sem ρ e`. -/
theorem stage1_s50_master_soundness (sem : Ieee754Sem) :
    ∀ (e : S1Expr) (Γ : TyEnv) (ρ : ValEnv) (ty : S1Type),
      typecheck Γ e = .ok ty →
      EnvMatches Γ ρ →
      ∃ v, evalDirect sem ρ e = some v ∧
           evalLowered sem ρ e = some v ∧
           hasTypeVal v ty := by
  intro e
  induction e with
  | var x =>
      intro Γ ρ ty htc hmatch
      unfold typecheck at htc
      cases hlook : lookupTy Γ x with
      | none => simp [hlook] at htc
      | some ty0 =>
          simp [hlook] at htc
          subst htc
          rcases hmatch x ty0 hlook with ⟨v, hvlook, hvty⟩
          exact ⟨v, by simpa [evalDirect] using hvlook, by simpa [evalLowered] using hvlook, hvty⟩
  | litFloat w r =>
      intro Γ ρ ty htc _
      unfold typecheck at htc
      cases htc
      exact ⟨.vFloat w r, rfl, rfl, rfl⟩
  | litInt n =>
      intro Γ ρ ty htc _
      unfold typecheck at htc
      cases htc
      exact ⟨.vInt n, rfl, rfl, trivial⟩
  | litBool b =>
      intro Γ ρ ty htc _
      unfold typecheck at htc
      cases htc
      exact ⟨.vBool b, rfl, rfl, trivial⟩
  | binArith op lhs rhs ihl ihr =>
      intro Γ ρ ty htc hmatch
      unfold typecheck at htc
      cases hl : typecheck Γ lhs with
      | error e => simp [hl] at htc
      | ok tyl =>
          cases tyl with
          | tFloat w1 =>
              cases hr : typecheck Γ rhs with
              | error e => simp [hl, hr] at htc
              | ok tyr =>
                  cases tyr with
                  | tFloat w2 =>
                      by_cases hw : (w1 == w2) = true
                      · simp [hl, hr, hw] at htc
                        subst htc
                        have hwEq : w1 = w2 := eq_of_beq hw
                        subst hwEq
                        rcases ihl Γ ρ (.tFloat w1) hl hmatch with ⟨vl, hvlD, _, hvlt⟩
                        rcases ihr Γ ρ (.tFloat w1) hr hmatch with ⟨vr, hvrD, _, hvrt⟩
                        cases vl with
                        | vFloat wl a =>
                            have hwl : wl = w1 := hvlt
                            subst hwl
                            cases vr with
                            | vFloat wr b =>
                                have hwr : wr = wl := hvrt
                                subst hwr
                                refine ⟨.vFloat wr (sem.directBin wr op a b), ?_, ?_, rfl⟩
                                · unfold evalDirect
                                  rw [hvlD, hvrD]
                                  simp
                                · rw [evalLowered_eq_evalDirect]
                                  unfold evalDirect
                                  rw [hvlD, hvrD]
                                  simp
                            | _ => cases hvrt
                        | _ => cases hvlt
                      · simp [hl, hr, hw] at htc
                  | _ => simp [hl, hr] at htc
          | _ => simp [hl] at htc
  | unaryOp op arg ih =>
      intro Γ ρ ty htc hmatch
      unfold typecheck at htc
      cases ha : typecheck Γ arg with
      | error e => simp [ha] at htc
      | ok tya =>
          cases tya with
          | tFloat w =>
              simp [ha] at htc
              subst htc
              rcases ih Γ ρ (.tFloat w) ha hmatch with ⟨va, hvaD, _, hvat⟩
              cases va with
              | vFloat wa a =>
                  have hwa : wa = w := hvat
                  subst hwa
                  refine ⟨.vFloat wa (sem.directUnary wa op a), ?_, ?_, rfl⟩
                  · unfold evalDirect; rw [hvaD]
                  · rw [evalLowered_eq_evalDirect]; unfold evalDirect; rw [hvaD]
              | _ => cases hvat
          | _ => simp [ha] at htc
  | cmp op lhs rhs ihl ihr =>
      intro Γ ρ ty htc hmatch
      unfold typecheck at htc
      cases hl : typecheck Γ lhs with
      | error e => simp [hl] at htc
      | ok tyl =>
          cases tyl with
          | tFloat w1 =>
              cases hr : typecheck Γ rhs with
              | error e => simp [hl, hr] at htc
              | ok tyr =>
                  cases tyr with
                  | tFloat w2 =>
                      by_cases hw : (w1 == w2) = true
                      · simp [hl, hr, hw] at htc
                        subst htc
                        have hwEq : w1 = w2 := eq_of_beq hw
                        subst hwEq
                        rcases ihl Γ ρ (.tFloat w1) hl hmatch with ⟨vl, hvlD, _, hvlt⟩
                        rcases ihr Γ ρ (.tFloat w1) hr hmatch with ⟨vr, hvrD, _, hvrt⟩
                        cases vl with
                        | vFloat wl a =>
                            have hwl : wl = w1 := hvlt
                            subst hwl
                            cases vr with
                            | vFloat wr b =>
                                have hwr : wr = wl := hvrt
                                subst hwr
                                refine ⟨.vBool (sem.cmpW wr op a b), ?_, ?_, trivial⟩
                                · unfold evalDirect; rw [hvlD, hvrD]; simp
                                · rw [evalLowered_eq_evalDirect]; unfold evalDirect; rw [hvlD, hvrD]; simp
                            | _ => cases hvrt
                        | _ => cases hvlt
                      · simp [hl, hr, hw] at htc
                  | _ => simp [hl, hr] at htc
          | _ => simp [hl] at htc
  | castFloat dst arg ih =>
      intro Γ ρ ty htc hmatch
      unfold typecheck at htc
      cases hres : resolveSurfaceFloat dst with
      | error e => simp [hres] at htc
      | ok dstW =>
          cases ha : typecheck Γ arg with
          | error e => simp [hres, ha] at htc
          | ok tya =>
              cases tya with
              | tFloat srcW =>
                  simp [hres, ha] at htc
                  subst htc
                  rcases ih Γ ρ (.tFloat srcW) ha hmatch with ⟨va, hvaD, _, hvat⟩
                  cases va with
                  | vFloat wa a =>
                      have hwa : wa = srcW := hvat
                      subst hwa
                      refine ⟨.vFloat dstW (sem.castW wa dstW a), ?_, ?_, rfl⟩
                      · unfold evalDirect; rw [hres, hvaD]
                      · rw [evalLowered_eq_evalDirect]; unfold evalDirect; rw [hres, hvaD]
                  | _ => cases hvat
              | _ => simp [hres, ha] at htc
  | ifElse cond tBranch fBranch ihc iht ihf =>
      intro Γ ρ ty htc hmatch
      unfold typecheck at htc
      cases hc : typecheck Γ cond with
      | error e => simp [hc] at htc
      | ok tyc =>
          cases tyc with
          | tBool =>
              cases ht : typecheck Γ tBranch with
              | error e => simp [hc, ht] at htc
              | ok tyt =>
                  cases hf : typecheck Γ fBranch with
                  | error e => simp [hc, ht, hf] at htc
                  | ok tyf =>
                      by_cases hteq : (tyt == tyf) = true
                      · simp [hc, ht, hf, hteq] at htc
                        subst htc
                        have hEq : tyt = tyf := eq_of_beq hteq
                        subst hEq
                        rcases ihc Γ ρ .tBool hc hmatch with ⟨vc, hvcD, _, hvct⟩
                        cases vc with
                        | vBool b =>
                            cases b
                            · rcases ihf Γ ρ tyt hf hmatch with ⟨vf, hvfD, _, hvft⟩
                              refine ⟨vf, ?_, ?_, hvft⟩
                              · unfold evalDirect; rw [hvcD]; exact hvfD
                              · rw [evalLowered_eq_evalDirect]; unfold evalDirect; rw [hvcD]; exact hvfD
                            · rcases iht Γ ρ tyt ht hmatch with ⟨vt, hvtD, _, hvtt⟩
                              refine ⟨vt, ?_, ?_, hvtt⟩
                              · unfold evalDirect; rw [hvcD]; exact hvtD
                              · rw [evalLowered_eq_evalDirect]; unfold evalDirect; rw [hvcD]; exact hvtD
                        | _ => cases hvct
                      · simp [hc, ht, hf, hteq] at htc
                        cases tyt <;> cases tyf <;> simp at htc
          | _ => simp [hc] at htc
  | letBind x ann rhs body ihr ihb =>
      intro Γ ρ ty htc hmatch
      unfold typecheck at htc
      cases ann with
      | none =>
          cases hr : typecheck Γ rhs with
          | error e => simp [hr] at htc
          | ok rTy =>
              simp [hr] at htc
              rcases ihr Γ ρ rTy hr hmatch with ⟨vr, hvrD, _, hvrt⟩
              have hmatch' := EnvMatches_cons (x := x) hmatch hvrt
              rcases ihb ((x, rTy) :: Γ) ((x, vr) :: ρ) ty htc hmatch' with ⟨vb, hvbD, _, hvbt⟩
              refine ⟨vb, ?_, ?_, hvbt⟩
              · unfold evalDirect; rw [hvrD]; exact hvbD
              · rw [evalLowered_eq_evalDirect]; unfold evalDirect; rw [hvrD]; exact hvbD
      | some sf =>
          cases hres : resolveSurfaceFloat sf with
          | error e => simp [hres] at htc
          | ok wExp =>
              cases hr : typecheck Γ rhs with
              | error e => simp [hres, hr] at htc
              | ok rTy =>
                  cases rTy with
                  | tFloat wAct =>
                      by_cases hw : (wExp == wAct) = true
                      · simp [hres, hr, hw] at htc
                        have hwEq : wExp = wAct := eq_of_beq hw
                        subst hwEq
                        rcases ihr Γ ρ (.tFloat wExp) hr hmatch with ⟨vr, hvrD, _, hvrt⟩
                        have hmatch' := EnvMatches_cons (x := x) hmatch hvrt
                        rcases ihb ((x, .tFloat wExp) :: Γ) ((x, vr) :: ρ) ty htc hmatch' with ⟨vb, hvbD, _, hvbt⟩
                        refine ⟨vb, ?_, ?_, hvbt⟩
                        · unfold evalDirect; rw [hvrD]; exact hvbD
                        · rw [evalLowered_eq_evalDirect]; unfold evalDirect; rw [hvrD]; exact hvbD
                      · simp [hres, hr, hw] at htc
                  | _ => simp [hres, hr] at htc
  | mkFloatPair elemAnn fst snd ihf ihs =>
      intro Γ ρ ty htc hmatch
      unfold typecheck at htc
      cases hres : resolveSurfaceFloat elemAnn with
      | error e => simp [hres] at htc
      | ok w =>
          cases hf : typecheck Γ fst with
          | error e => simp [hres, hf] at htc
          | ok tyf =>
              cases tyf with
              | tFloat w1 =>
                  by_cases hw1 : (w == w1) = true
                  · simp [hres, hf, hw1] at htc
                    have hw1Eq : w = w1 := eq_of_beq hw1
                    subst hw1Eq
                    cases hs : typecheck Γ snd with
                    | error e => simp [hs] at htc
                    | ok tys =>
                        cases tys with
                        | tFloat w2 =>
                            by_cases hw2 : w = w2
                            · subst hw2
                              simp [hs] at htc
                              subst htc
                              rcases ihf Γ ρ (.tFloat w) hf hmatch with ⟨vf, hvfD, _, hvft⟩
                              rcases ihs Γ ρ (.tFloat w) hs hmatch with ⟨vs, hvsD, _, hvst⟩
                              cases vf with
                              | vFloat wf a =>
                                  have hwf : wf = w := hvft
                                  subst hwf
                                  cases vs with
                                  | vFloat ws b =>
                                      have hws : ws = wf := hvst
                                      subst hws
                                      refine ⟨.vTuple (.vFloat ws a) (.vFloat ws b), ?_, ?_, ⟨rfl, rfl⟩⟩
                                      · unfold evalDirect; rw [hres, hvfD, hvsD]; simp
                                      · rw [evalLowered_eq_evalDirect]; unfold evalDirect; rw [hres, hvfD, hvsD]; simp
                                  | _ => cases hvst
                              | _ => cases hvft
                            · simp [hs, hw2] at htc
                        | _ => simp [hs] at htc
                  · simp [hres, hf, hw1] at htc
              | _ => simp [hres, hf] at htc

/-! ## 6. Concrete Counterexample Refutation Theorems (Why Buggy Variants Fail) -/

/-! ### 6.1 Refutation 1: Buggy Pre-S50 `is_builtin_f64_ty` Collapse in `s1_type_res.zed` -/

/-- Models the buggy pre-S50 `is_builtin_f64_ty` resolver in `s1_type_res.zed` (lines 98–116),
    which silently collapsed ALL float widths (`f64`, `f32`, `f16`, `bf16`, `bf8`, `f8e4m3`,
    `f4e2m1`, `f6e2m3`, `tf32`, `f128`) into a single `.f64` tag. -/
def buggyResolveSurfaceFloat (_ : SurfaceFloatName) : FloatWidth :=
  .f64

/-- Concrete refutation theorem 1a:
    The buggy resolver silently collapses `f32`, `f16`, `bf16`, and sub-16-bit `f8e4m3`,
    `bf8`, `f4e2m1` all to `.f64` — whereas our S50 resolver preserves distinct widths
    and fail-closed rejects all sub-16-bit types! -/
theorem refutation_buggy_resolver_collapses_widths :
    (buggyResolveSurfaceFloat .sf32 = buggyResolveSurfaceFloat .sf16 ∧
     buggyResolveSurfaceFloat .sf16 = buggyResolveSurfaceFloat .sbf16 ∧
     buggyResolveSurfaceFloat .sf8e4m3 = .f64 ∧
     buggyResolveSurfaceFloat .sf4e2m1 = .f64) ∧
    (resolveSurfaceFloat .sf32 ≠ resolveSurfaceFloat .sf16 ∧
     resolveSurfaceFloat .sf16 ≠ resolveSurfaceFloat .sbf16 ∧
     resolveSurfaceFloat .sf8e4m3 = .error (.unsupportedSub16Bit .sf8e4m3 8) ∧
     resolveSurfaceFloat .sf4e2m1 = .error (.unsupportedSub16Bit .sf4e2m1 4)) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h

/-- Concrete refutation theorem 1b:
    In the S50 typechecker, mixing `f32` and `f16` in `+` is rejected with
    `.mixedFloatWidth .f32 .f16`, whereas adding an explicit `castFloat .sf32`
    succeeds cleanly with `.ok (.tFloat .f32)`. -/
theorem refutation_mixed_f32_f16_rejected_cast_accepted :
    let Γ : TyEnv := [(0, .tFloat .f32), (1, .tFloat .f16)]
    typecheck Γ (.binArith .add (.var 0) (.var 1)) = .error (.mixedFloatWidth .f32 .f16) ∧
    typecheck Γ (.binArith .add (.var 0) (.castFloat .sf32 (.var 1))) = .ok (.tFloat .f32) := by
  exact ⟨rfl, rfl⟩

/-- Concrete refutation theorem 1c:
    Mixing `f16` and `bf16` (both 16-bit storage, different precision/exponent!) is
    rejected in `*`, `<`, and `if`/`else`, proving 16-bit size equality does NOT allow mixing. -/
theorem refutation_mixed_f16_bf16_rejected :
    let Γ : TyEnv := [(0, .tFloat .f16), (1, .tFloat .bf16), (2, .tBool)]
    typecheck Γ (.binArith .mul (.var 0) (.var 1)) = .error (.mixedFloatWidth .f16 .bf16) ∧
    typecheck Γ (.cmp .lt (.var 0) (.var 1)) = .error (.mixedFloatWidth .f16 .bf16) ∧
    typecheck Γ (.ifElse (.var 2) (.var 0) (.var 1)) = .error (.mixedFloatWidth .f16 .bf16) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Concrete refutation theorem 1d:
    Sub-16-bit `let` binding (`let x : f8e4m3 = ...`), `castFloat .sbf8`, and
    `mkFloatPair .sf4e2m1` are all fail-closed rejected by the S50 typechecker. -/
theorem refutation_sub16_exprs_rejected :
    let Γ : TyEnv := [(0, .tFloat .f32)]
    typecheck Γ (.letBind 1 (some .sf8e4m3) (.var 0) (.var 1)) =
      .error (.unsupportedFloat (.unsupportedSub16Bit .sf8e4m3 8)) ∧
    typecheck Γ (.castFloat .sbf8 (.var 0)) =
      .error (.unsupportedFloat (.unsupportedSub16Bit .sbf8 8)) ∧
    typecheck Γ (.mkFloatPair .sf4e2m1 (.var 0) (.var 0)) =
      .error (.unsupportedFloat (.unsupportedSub16Bit .sf4e2m1 4)) := by
  exact ⟨rfl, rfl, rfl⟩

/-! ### 6.2 Refutation 2: Real Double-Rounding Failure When `P < 2p + 2` (`bf16` via `f16`) -/

/-- Concrete executable counterexample proving that double rounding DOES FAIL when
    intermediate precision `P` is insufficient (`bf16` with `p = 8` rounded through `f16`
    with `P = 11`, gap `d = 3`, where `2 * 8 + 2 = 18 > 11`):
    Consider the exact addition of two `bf16` values in `[1, 2)`:
      `a = 1 = 128 * 2^(-7)` (`ma = 128`, `e_a = 0`)
      `b = (128 + 1) * 2^(-15)` (`mb = 129`, `e_b = -8`, `δ = 8` — both valid 8-bit `bf16` significands!)
    In `f16` (`P = 11`, `d = 3`) grid units (`u_11 = 2^(-10)`):
    - Exact value is `(128 * 2^8 + 129) / 2^5 = 32897 / 32 = 1028 + 1/32`!
    - The target `bf16` midpoint between `128 * 8 = 1024` and `129 * 8 = 1032` is `1028`!
    - Direct `bf16` rounding sees `32897 / 256 = 128 + 129/256 > 128.5` → rounds UP to `129`!
    - Two-step rounding via `f16` (`d = 3`):
        Step 1 (`f16`): `rnNat 32897 32 = 1028` (snaps `1028 + 1/32` DOWN onto the exact midpoint `1028`!)
        Step 2 (`bf16`): `rnGrid 8 1028 1 = 128` (tie-to-even rounds DOWN to even `128`!)
    Thus `rnDouble 3 32897 32 = 128 ≠ 129 = rnDirect 3 32897 32`!
    This constructively refutes using `f16` as an intermediate format for `bf16` and
    proves why `CLAUDE_AUDIT S50` mandates `f64` (`P = 53 ≥ 2p + 2`). -/
theorem refutation_double_rounding_bf16_via_f16_fails :
    let p_bf16 := FloatWidth.bf16.precision
    let p_f16 := FloatWidth.f16.precision
    let d := p_f16 - p_bf16
    let ma := 128
    let mb := 129
    let δ := 8
    d = 3 ∧
    2 * p_bf16 + 2 > p_f16 ∧
    ma < 2 ^ p_bf16 ∧
    mb < 2 ^ p_bf16 ∧
    rnDouble d (ma * 2 ^ δ + mb) (2 ^ (δ - d)) = 128 ∧
    rnDirect d (ma * 2 ^ δ + mb) (2 ^ (δ - d)) = 129 ∧
    rnDouble d (ma * 2 ^ δ + mb) (2 ^ (δ - d)) ≠
      rnDirect d (ma * 2 ^ δ + mb) (2 ^ (δ - d)) := by
  refine ⟨rfl, by decide, by decide, by decide, rfl, rfl, by decide⟩

/-! ### 6.3 Refutation 3: Arbitrary Rational / Decimal Literal Double Rounding Through `f64 → f32` -/

/-- Concrete executable counterexample proving that an arbitrary exact rational (such as a
    long decimal literal) CAN double-round through `f64` (`P = 53`) → `f32` (`p = 24`,
    `d = 29`) if it lands within `1/2` `f64`-ulp of an `f32` midpoint:
    Let `mid = 2^28` (exact midpoint between `0` and `1` in `f32` grid units `2^29`).
    Take `num = 4 * mid + 1`, `den = 4` (so `x = mid + 1/4`, strictly above the midpoint `mid`
    by `1/4` of an `f64` ulp):
    - Direct `f32` rounding: `x > mid` → rounds UP to `1` (`rnDirect 29 num 4 = 1`);
    - Double rounding via `f64`:
        Step 1 (`f64`): `rnNat (4 * mid + 1) 4 = mid` (snaps `mid + 1/4` DOWN to exact midpoint `mid`!);
        Step 2 (`f32`): `rnGrid (2^29) mid 1 = 0` (tie-to-even rounds DOWN to even `0`!).
    Thus `rnDouble 29 (4 * 2^28 + 1) 4 = 0 ≠ 1 = rnDirect 29 (4 * 2^28 + 1) 4`!
    This explains WHY our Section 4 theorems require operands to be `w`-precision floats
    and WHY decimal literals must still be rounded directly to `w` rather than parsed via `f64`! -/
theorem refutation_decimal_literal_f64_to_f32_double_rounds :
    let d := FloatWidth.f32.gapToF64
    let mid := 2 ^ (d - 1)
    let num := 4 * mid + 1
    let den := 4
    d = 29 ∧
    rnDouble d num den = 0 ∧
    rnDirect d num den = 1 ∧
    rnDouble d num den ≠ rnDirect d num den := by
  refine ⟨rfl, rfl, rfl, by decide⟩

/-! ### 6.4 Refutation 4: Width-Blind C15 `key_ty_has_float` Checking Only `f64` -/

/-- Buggy C15 key check that only inspects `tFloat .f64` (forgetting `f32`, `f16`, `bf16`
    after splitting `#f64` into four distinct widths). -/
def buggyKeyHasFloat : S1Type → Bool
  | .tFloat .f64 => true
  | .tArray e    => buggyKeyHasFloat e
  | .tTuple a b  => buggyKeyHasFloat a || buggyKeyHasFloat b
  | .tMap k v    => buggyKeyHasFloat k || buggyKeyHasFloat v
  | .tSet e      => buggyKeyHasFloat e
  | _            => false

/-- Concrete refutation theorem 4:
    `buggyKeyHasFloat` unsoundly returns `false` on `f32`, `f16`, and `bf16` (admitting
    `NaN`-bearing `Map(f16, int)` and `Set(bf16)` keys), whereas `S1Type.containsFloat`
    correctly returns `true` for all four IEEE-754 widths! -/
theorem refutation_buggy_c15_key_check_leaks_narrow_floats :
    (buggyKeyHasFloat (.tFloat .f32) = false ∧
     buggyKeyHasFloat (.tFloat .f16) = false ∧
     buggyKeyHasFloat (.tFloat .bf16) = false) ∧
    ((S1Type.tFloat .f32).containsFloat = true ∧
     (S1Type.tFloat .f16).containsFloat = true ∧
     (S1Type.tFloat .bf16).containsFloat = true ∧
     (S1Type.tFloat .f64).containsFloat = true) := by
  exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

end ZedVerify.Stage1S50FloatWidthIeeeRoundSound
