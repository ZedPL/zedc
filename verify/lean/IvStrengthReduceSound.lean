/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Low-ZIR Induction-Variable Strength Reduction (IV-SR) Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IvStrengthReduceSound.lean
  Mirrors: zed/selfhost/stage1_driver/ir_opt_iv_sr.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `opaque`,
  zero `partial`) covering:

    Part 1 — Wrapping-Safe 64-bit Ring Recurrences (`Int64` & `UInt64`)
      - Exact two's-complement / modular ring equivalence for all `k : Nat` without overflow guards:
        * `srAccI64_eq_direct`: `acc' = acc + step * stride` equals `base + (iv0 + k * step) * stride`
        * `srAccU64_eq_direct`: unsigned 64-bit modular recurrence exactness
        * `srMulI64_eq_direct`: `SK[#mul]` (`iv * stride`)
        * `srAddI64_eq_direct`: `SK[#add_iv]` (`base + iv`)
        * `srAccI64_unit_step`: unit-step fast path (`step = 1`, no multiply in increment)
        * `shl3_eq_mul8_i64`, `shl3_eq_mul8_u64`: `IR[#shl]` by 3 equals `* 8` in 64-bit wrapping arithmetic
        * `srShl3I64_eq_direct`, `srShl3U64_eq_direct`, `srShl3DerivedI64_eq_direct`: `SK[#shl]` on basic IV and chained derived candidate

    Part 2 — Non-Overflow Side Conditions (`nuw` / `nsw`) & Exact Mathematical Agreement
      - `NoUnsignedOverflow` (`nuw`) and endpoint sufficiency `nuw_from_endpoint`
      - `srAccU64_toNat_exact`: exact `Nat` value preservation for all `k ≤ N`
      - `affine_in_i64_range_of_endpoints`: convexity of affine sequences in `[-2^63, 2^63)`
      - `NoSignedOverflow` (`nsw`) from endpoint bounds and `srAccI64_toInt_exact`
      - `shl3_toInt_exact`: non-overflowing `x <<< 3` equals mathematical `x * 8`

    Part 3 — Wrapping-Safe Signed/Unsigned Bounds & LFTR Comparison Preservation
      - `u64_lftr_lt_iff`, `u64_lftr_le_iff`: unsigned exit/bounds comparison equivalence under `nuw` + `stride > 0`
      - `u64_slice_bounds_preserved`: pointer/offset stays within `[base, base + len * stride] ⊆ [0, bufEnd]`
      - `i64_lftr_pos_stride_lt_iff`: signed LFTR under `nsw` + `stride > 0`
      - `i64_lftr_neg_stride_lt_iff`: signed LFTR direction reversal under `nsw` + `stride < 0`
      - `i64_offset_single_cmp_bounds_iff`: single-compare unsigned bounds fold on strength-reduced byte offset

    Part 4 — Low-ZIR Loop Operational Semantics, Loop-Invariant Preservation & Bisimulation
      - Formal Low-ZIR loop model (`LoopState`, `BodyOp`, `SrKind`, `SrCandSpec`, `SrHygiene`)
      - `loop_inv_preserved_by_body`: loop-invariant base/stride/step values preserved across body execution
      - `SimRel`, `simRel_entry`, `simRel_step`, `low_zir_iv_sr_bisim_sound`: lockstep k-iteration simulation
      - Pass-level fail-closed guards: `cryptosafe_skip_preserves_ir`, `secret_inst_not_eligible`, `max_iv_cap_preserved`, `unique_mul_use_drop_sound`

    Part 5 — Explicit Fail-Closed Negative-Control Counterexamples (`¬ ...`)
      - `neg_non_invariant_stride_diverges`
      - `neg_non_invariant_base_diverges`
      - `neg_signed_overflow_breaks_math_eq`
      - `neg_unsigned_overflow_breaks_bounds_cmp`
      - `neg_signed_overflow_breaks_lftr_cmp`
      - `neg_zero_stride_breaks_lftr_cmp`
      - `neg_negative_stride_breaks_unflipped_lftr`
      - `neg_shl3_overflow_breaks_math_mul8`
      - `neg_non_unique_mul_use_breaks_drop`
      - `neg_cryptosafe_and_secret_rejected`

    Part 6 — Zero-Trust Axiom Audits (`#guard_msgs` + `#print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/IvStrengthReduceSound.lean
-/

namespace ZedVerify.IvStrengthReduceSound

/-! ============================================================================
    Part 1: Wrapping-Safe 64-bit Ring Recurrences (`Int64` & `UInt64`)
    ============================================================================ -/

/-- Direct induction variable value at iteration `k` in 64-bit signed wrapping arithmetic:
    `iv(k) = iv0 + k * step` (mod 2^64). -/
def ivValI64 (iv0 step : Int64) (k : Nat) : Int64 :=
  iv0 + Int64.ofNat k * step

/-- Direct fused affine expression `base + (iv0 + k * step) * stride` in `Int64`. -/
def directAffI64 (base iv0 step stride : Int64) (k : Nat) : Int64 :=
  base + ivValI64 iv0 step k * stride

/-- Strength-reduced accumulator recurrence in `Int64`:
    `acc(0) = base + iv0 * stride`, `acc(k + 1) = acc(k) + step * stride`. -/
def srAccI64 (base iv0 step stride : Int64) : Nat → Int64
  | 0     => base + iv0 * stride
  | k + 1 => srAccI64 base iv0 step stride k + step * stride

/-- Helper: `Int64` addition is associative (inherited from `BitVec 64`). -/
theorem int64_add_assoc (a b c : Int64) : (a + b) + c = a + (b + c) := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add]
  exact BitVec.add_assoc a.toBitVec b.toBitVec c.toBitVec

/-- Helper: `Int64` addition is commutative. -/
theorem int64_add_comm (a b : Int64) : a + b = b + a := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add]
  exact BitVec.add_comm a.toBitVec b.toBitVec

/-- Helper: `Int64` multiplication distributes over addition on the right. -/
theorem int64_add_mul (a b c : Int64) : (a + b) * c = a * c + b * c := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_mul, Int64.toBitVec_add]
  exact BitVec.add_mul

/-- Helper: `Int64` multiplication distributes over addition on the left. -/
theorem int64_mul_add (a b c : Int64) : a * (b + c) = a * b + a * c := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_mul, Int64.toBitVec_add]
  exact BitVec.mul_add

/-- Helper: `Int64` multiplication is associative. -/
theorem int64_mul_assoc (a b c : Int64) : (a * b) * c = a * (b * c) := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_mul]
  exact BitVec.mul_assoc a.toBitVec b.toBitVec c.toBitVec

/-- Helper: `Int64` multiplication is commutative. -/
theorem int64_mul_comm (a b : Int64) : a * b = b * a := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_mul]
  exact BitVec.mul_comm a.toBitVec b.toBitVec

/-- Helper: `Int64.ofNat (k + 1) = Int64.ofNat k + 1`. -/
theorem int64_ofNat_succ (k : Nat) : Int64.ofNat (k + 1) = Int64.ofNat k + 1 := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_ofNat, Int64.toBitVec_add]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, BitVec.toNat_add]

/-- Helper: `0 * x = 0` in `Int64`. -/
theorem int64_zero_mul (x : Int64) : (0 : Int64) * x = 0 := by
  apply Int64.toBitVec_inj.mp
  simp

/-- Helper: `x + 0 = x` in `Int64`. -/
theorem int64_add_zero (x : Int64) : x + 0 = x := by
  apply Int64.toBitVec_inj.mp
  simp

/-- Helper: `0 + x = x` in `Int64`. -/
theorem int64_zero_add (x : Int64) : 0 + x = x := by
  apply Int64.toBitVec_inj.mp
  simp

/-- Helper: `1 * x = x` in `Int64`. -/
theorem int64_one_mul (x : Int64) : (1 : Int64) * x = x := by
  apply Int64.toBitVec_inj.mp
  simp

/-- Helper: `x * 1 = x` in `Int64`. -/
theorem int64_mul_one (x : Int64) : x * (1 : Int64) = x := by
  apply Int64.toBitVec_inj.mp
  simp

/-- Inductive step for `ivValI64`: `iv(k + 1) = iv(k) + step` in wrapping `Int64`. -/
theorem ivValI64_succ (iv0 step : Int64) (k : Nat) :
    ivValI64 iv0 step (k + 1) = ivValI64 iv0 step k + step := by
  unfold ivValI64
  rw [int64_ofNat_succ, int64_add_mul, int64_one_mul, int64_add_assoc]

/-- **Core Wrapping-Safe Theorem (`SK[#aff]`, `Int64`)**:
    In 64-bit wrapping arithmetic, `acc(k)` equals `base + (iv0 + k * step) * stride`
    unconditionally for all `base, iv0, step, stride : Int64` and all `k : Nat`. -/
theorem srAccI64_eq_direct (base iv0 step stride : Int64) (k : Nat) :
    srAccI64 base iv0 step stride k = directAffI64 base iv0 step stride k := by
  induction k with
  | zero =>
    simp only [srAccI64, directAffI64, ivValI64]
    have h0 : Int64.ofNat 0 = (0 : Int64) := rfl
    rw [h0, int64_zero_mul, int64_add_zero]
  | succ n ih =>
    simp only [srAccI64, directAffI64] at ih ⊢
    rw [ih, ivValI64_succ, int64_add_mul, int64_add_assoc]

/-- **`SK[#mul]` Special Case (`base = 0`, `Int64`)**:
    `acc(0) = iv0 * stride`, `acc(k + 1) = acc(k) + step * stride` equals `iv(k) * stride`. -/
def srMulI64 (iv0 step stride : Int64) : Nat → Int64
  | 0     => iv0 * stride
  | k + 1 => srMulI64 iv0 step stride k + step * stride

theorem srMulI64_eq_direct (iv0 step stride : Int64) (k : Nat) :
    srMulI64 iv0 step stride k = ivValI64 iv0 step k * stride := by
  have h1 : ∀ n, srMulI64 iv0 step stride n = srAccI64 0 iv0 step stride n := by
    intro n
    induction n with
    | zero => simp [srMulI64, srAccI64]
    | succ m ihm => simp [srMulI64, srAccI64, ihm]
  rw [h1 k, srAccI64_eq_direct, directAffI64, int64_zero_add]

/-- **`SK[#add_iv]` Special Case (`stride = 1`, `Int64`)**:
    `acc(0) = base + iv0`, `acc(k + 1) = acc(k) + step` equals `base + iv(k)`. -/
def srAddI64 (base iv0 step : Int64) : Nat → Int64
  | 0     => base + iv0
  | k + 1 => srAddI64 base iv0 step k + step

theorem srAddI64_eq_direct (base iv0 step : Int64) (k : Nat) :
    srAddI64 base iv0 step k = base + ivValI64 iv0 step k := by
  have h1 : ∀ n, srAddI64 base iv0 step n = srAccI64 base iv0 step 1 n := by
    intro n
    induction n with
    | zero => simp [srAddI64, srAccI64]
    | succ m ihm => simp [srAddI64, srAccI64, ihm]
  rw [h1 k, srAccI64_eq_direct, directAffI64, int64_mul_one]

/-- **Unit-Step Fast Path (`ir_opt_iv_sr.zed` line 297)**:
    When `step = 1`, the recurrence increment `step * stride` simplifies directly to `stride`. -/
def srAccI64UnitStep (base iv0 stride : Int64) : Nat → Int64
  | 0     => base + iv0 * stride
  | k + 1 => srAccI64UnitStep base iv0 stride k + stride

theorem srAccI64_unit_step (base iv0 stride : Int64) (k : Nat) :
    srAccI64UnitStep base iv0 stride k = directAffI64 base iv0 1 stride k := by
  have h1 : ∀ n, srAccI64UnitStep base iv0 stride n = srAccI64 base iv0 1 stride n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ihm => simp [srAccI64UnitStep, srAccI64, ihm]
  rw [h1 k, srAccI64_eq_direct]

/-- Helper: left-shift by 3 in `Int64` equals multiplication by 8 modulo `2^64`. -/
theorem shl3_eq_mul8_i64 (x : Int64) : x <<< (3 : Int64) = x * (8 : Int64) := by
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have hsh : (x <<< (3 : Int64)).toBitVec.toNat = (x.toBitVec.toNat * 8) % 2 ^ 64 := by
    have h1 : (x <<< (3 : Int64)).toBitVec = x.toBitVec <<< (3 : Nat) := rfl
    rw [h1, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hmul : (x * (8 : Int64)).toBitVec.toNat = (x.toBitVec.toNat * 8) % 2 ^ 64 := by
    rw [Int64.toBitVec_mul, BitVec.toNat_mul]
    rfl
  rw [hsh, hmul]

/-- **`SK[#shl]` Recurrence on Basic IV (`ir_opt_iv_sr.zed` lines 262-271, 307-317)**:
    `acc(0) = iv0 <<< 3`, `acc(k + 1) = acc(k) + (step <<< 3)` equals `iv(k) <<< 3`. -/
def srShl3I64 (iv0 step : Int64) : Nat → Int64
  | 0     => iv0 <<< (3 : Int64)
  | k + 1 => srShl3I64 iv0 step k + (step <<< (3 : Int64))

theorem srShl3I64_eq_direct (iv0 step : Int64) (k : Nat) :
    srShl3I64 iv0 step k = ivValI64 iv0 step k <<< (3 : Int64) := by
  rw [shl3_eq_mul8_i64]
  have h1 : ∀ n, srShl3I64 iv0 step n = srMulI64 iv0 step 8 n := by
    intro n
    induction n with
    | zero => simp [srShl3I64, srMulI64, shl3_eq_mul8_i64]
    | succ m ihm => simp [srShl3I64, srMulI64, ihm, shl3_eq_mul8_i64]
  rw [h1 k, srMulI64_eq_direct]

/-- **`SK[#shl]` Chained on Derived Affine Candidate (`ir_opt_iv_sr.zed` line 313)**:
    If `x(k)` has recurrence `x(0) = x0, x(k+1) = x(k) + dx`, then
    `y(0) = x0 <<< 3, y(k+1) = y(k) + (dx <<< 3)` equals `x(k) <<< 3`. -/
theorem srShl3DerivedI64_eq_direct (base iv0 step stride : Int64) (k : Nat) :
    srShl3I64 (base + iv0 * stride) (step * stride) k =
      directAffI64 base iv0 step stride k <<< (3 : Int64) := by
  rw [← srAccI64_eq_direct]
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [srShl3I64, srAccI64, ih]
    rw [shl3_eq_mul8_i64, shl3_eq_mul8_i64, shl3_eq_mul8_i64, int64_add_mul]

/-! ### Unsigned 64-bit (`UInt64`) Modular Recurrences -/

/-- Direct induction variable value at iteration `k` in `UInt64`. -/
def ivValU64 (iv0 step : UInt64) (k : Nat) : UInt64 :=
  iv0 + UInt64.ofNat k * step

/-- Direct fused affine expression `base + (iv0 + k * step) * stride` in `UInt64`. -/
def directAffU64 (base iv0 step stride : UInt64) (k : Nat) : UInt64 :=
  base + ivValU64 iv0 step k * stride

/-- Strength-reduced accumulator recurrence in `UInt64`. -/
def srAccU64 (base iv0 step stride : UInt64) : Nat → UInt64
  | 0     => base + iv0 * stride
  | k + 1 => srAccU64 base iv0 step stride k + step * stride

theorem uint64_add_assoc (a b c : UInt64) : (a + b) + c = a + (b + c) := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add]
  exact BitVec.add_assoc a.toBitVec b.toBitVec c.toBitVec

theorem uint64_add_mul (a b c : UInt64) : (a + b) * c = a * c + b * c := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_mul, UInt64.toBitVec_add]
  exact BitVec.add_mul

theorem uint64_ofNat_succ (k : Nat) : UInt64.ofNat (k + 1) = UInt64.ofNat k + 1 := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_ofNat, UInt64.toBitVec_add]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, BitVec.toNat_add]

theorem uint64_zero_mul (x : UInt64) : (0 : UInt64) * x = 0 := by
  apply UInt64.toBitVec_inj.mp
  simp

theorem uint64_add_zero (x : UInt64) : x + 0 = x := by
  apply UInt64.toBitVec_inj.mp
  simp

theorem uint64_one_mul (x : UInt64) : (1 : UInt64) * x = x := by
  apply UInt64.toBitVec_inj.mp
  simp

theorem ivValU64_succ (iv0 step : UInt64) (k : Nat) :
    ivValU64 iv0 step (k + 1) = ivValU64 iv0 step k + step := by
  unfold ivValU64
  rw [uint64_ofNat_succ, uint64_add_mul, uint64_one_mul, uint64_add_assoc]

/-- **Core Wrapping-Safe Theorem (`UInt64`)**:
    Unsigned 64-bit pointer/offset recurrence is bit-exact for all `k : Nat`. -/
theorem srAccU64_eq_direct (base iv0 step stride : UInt64) (k : Nat) :
    srAccU64 base iv0 step stride k = directAffU64 base iv0 step stride k := by
  induction k with
  | zero =>
    simp only [srAccU64, directAffU64, ivValU64]
    have h0 : UInt64.ofNat 0 = (0 : UInt64) := rfl
    rw [h0, uint64_zero_mul, uint64_add_zero]
  | succ n ih =>
    simp only [srAccU64, directAffU64] at ih ⊢
    rw [ih, ivValU64_succ, uint64_add_mul, uint64_add_assoc]

theorem shl3_eq_mul8_u64 (x : UInt64) : x <<< (3 : UInt64) = x * (8 : UInt64) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have hsh : (x <<< (3 : UInt64)).toBitVec.toNat = (x.toBitVec.toNat * 8) % 2 ^ 64 := by
    have h1 : (x <<< (3 : UInt64)).toBitVec = x.toBitVec <<< (3 : Nat) := rfl
    rw [h1, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hmul : (x * (8 : UInt64)).toBitVec.toNat = (x.toBitVec.toNat * 8) % 2 ^ 64 := by
    rw [UInt64.toBitVec_mul, BitVec.toNat_mul]
    rfl
  rw [hsh, hmul]

def srShl3U64 (iv0 step : UInt64) : Nat → UInt64
  | 0     => iv0 <<< (3 : UInt64)
  | k + 1 => srShl3U64 iv0 step k + (step <<< (3 : UInt64))

theorem srShl3U64_eq_direct (iv0 step : UInt64) (k : Nat) :
    srShl3U64 iv0 step k = ivValU64 iv0 step k <<< (3 : UInt64) := by
  induction k with
  | zero =>
    simp only [srShl3U64, ivValU64]
    have h0 : UInt64.ofNat 0 = (0 : UInt64) := rfl
    rw [h0, uint64_zero_mul, uint64_add_zero]
  | succ n ih =>
    simp only [srShl3U64, ih]
    rw [ivValU64_succ, shl3_eq_mul8_u64, shl3_eq_mul8_u64, shl3_eq_mul8_u64, uint64_add_mul]

/-! ============================================================================
    Part 2: Non-Overflow Side Conditions (`nuw` / `nsw`) & Exact Math Agreement
    ============================================================================ -/

/-- Exact 64-bit unsigned range predicate (`[0, 2^64)`). -/
def InU64Range (x : Nat) : Prop := x < 2 ^ 64

/-- Exact 64-bit signed two's-complement range predicate (`[-2^63, 2^63)`). -/
def InI64Range (x : Int) : Prop := -(2 ^ 63 : Int) ≤ x ∧ x < (2 ^ 63 : Int)

/-- Unsigned non-overflow (`nuw`) side condition over iterations `0..=N`. -/
structure NoUnsignedOverflow (base iv0 step stride N : Nat) : Prop where
  iv_end_lt     : iv0 + N * step < 2 ^ 64
  step_mul_lt   : step * stride < 2 ^ 64
  aff_end_lt    : base + (iv0 + N * step) * stride < 2 ^ 64

/-- **Endpoint Sufficiency (`nuw_from_endpoint`)**:
    When `stride ≥ 1` and `N ≥ 1`, the single endpoint bound
    `base + (iv0 + N * step) * stride < 2^64` implies ALL intermediate `nuw` obligations. -/
theorem nuw_from_endpoint (base iv0 step stride N : Nat)
    (hstride : 1 ≤ stride) (hN : 1 ≤ N)
    (hend : base + (iv0 + N * step) * stride < 2 ^ 64) :
    NoUnsignedOverflow base iv0 step stride N where
  iv_end_lt := by
    have h1 : iv0 + N * step ≤ (iv0 + N * step) * stride := Nat.le_mul_of_pos_right _ hstride
    omega
  step_mul_lt := by
    have h1 : step ≤ N * step := Nat.le_mul_of_pos_left step hN
    have h2 : step ≤ iv0 + N * step := Nat.le_trans h1 (Nat.le_add_left _ _)
    have h3 : step * stride ≤ (iv0 + N * step) * stride := Nat.mul_le_mul_right stride h2
    omega
  aff_end_lt := hend

/-- Helper: `UInt64.ofNat` preserves exact `Nat` value when `< 2^64`. -/
theorem uint64_ofNat_toNat_exact (n : Nat) (hn : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  have h : (UInt64.ofNat n).toNat = n % 2 ^ 64 := rfl
  rw [h, Nat.mod_eq_of_lt hn]

/-- Helper: `UInt64` addition does not wrap when sum `< 2^64`. -/
theorem uint64_add_toNat_exact (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

/-- Helper: `UInt64` multiplication does not wrap when product `< 2^64`. -/
theorem uint64_mul_toNat_exact (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

/-- Helper: `UInt64.ofNat` ring homomorphism for `base + x * stride`. -/
theorem uint64_ofNat_aff_hom (base x stride : Nat) :
    UInt64.ofNat base + UInt64.ofNat x * UInt64.ofNat stride =
      UInt64.ofNat (base + x * stride) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp [UInt64.toBitVec_add, UInt64.toBitVec_mul, BitVec.toNat_add, BitVec.toNat_mul]

/-- **Unsigned Non-Overflow Value Preservation (`srAccU64_toNat_exact`)**:
    Under `NoUnsignedOverflow`, for every `k ≤ N`, the strength-reduced `UInt64`
    accumulator equals the exact mathematical `Nat` value `base + (iv0 + k * step) * stride`. -/
theorem srAccU64_toNat_exact (base iv0 step stride N : Nat)
    (hnuw : NoUnsignedOverflow base iv0 step stride N)
    (k : Nat) (hk : k ≤ N) :
    (srAccU64 (UInt64.ofNat base) (UInt64.ofNat iv0) (UInt64.ofNat step) (UInt64.ofNat stride) k).toNat =
      base + (iv0 + k * step) * stride := by
  rw [srAccU64_eq_direct, directAffU64, ivValU64]
  have hring :
      UInt64.ofNat base + (UInt64.ofNat iv0 + UInt64.ofNat k * UInt64.ofNat step) * UInt64.ofNat stride =
      UInt64.ofNat (base + (iv0 + k * step) * stride) := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp [UInt64.toBitVec_add, UInt64.toBitVec_mul, BitVec.toNat_add, BitVec.toNat_mul]
  rw [hring]
  have hle : k * step ≤ N * step := Nat.mul_le_mul_right step hk
  have hmul_le : (iv0 + k * step) * stride ≤ (iv0 + N * step) * stride :=
    Nat.mul_le_mul_right stride (Nat.add_le_add_left hle iv0)
  have hlt : base + (iv0 + k * step) * stride < 2 ^ 64 := by
    have := hnuw.aff_end_lt; omega
  exact uint64_ofNat_toNat_exact _ hlt

/-! ### Signed (`nsw`) Convexity & Exact `Int` Value Preservation -/

/-- **Affine Convexity in `[-2^63, 2^63)` (`affine_in_i64_range_of_endpoints`)**:
    For any `a d : Int` and `N : Nat`, if both endpoints `a` (at `k = 0`) and `a + N * d`
    (at `k = N`) lie in `InI64Range`, then `a + k * d` lies in `InI64Range` for ALL `k ≤ N`
    (holds for both positive and negative `d`). -/
theorem affine_in_i64_range_of_endpoints (a d : Int) (N : Nat)
    (h0 : InI64Range a) (hN : InI64Range (a + (N : Int) * d))
    (k : Nat) (hk : k ≤ N) :
    InI64Range (a + (k : Int) * d) := by
  have hk_nonneg : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  have hk_le_N : (k : Int) ≤ (N : Int) := Int.ofNat_le.mpr hk
  rcases h0 with ⟨h0_lo, h0_hi⟩
  rcases hN with ⟨hN_lo, hN_hi⟩
  by_cases hd : 0 ≤ d
  · have h1 : 0 ≤ (k : Int) * d := Int.mul_nonneg hk_nonneg hd
    have h2 : (k : Int) * d ≤ (N : Int) * d := Int.mul_le_mul_of_nonneg_right hk_le_N hd
    exact ⟨by omega, by omega⟩
  · have hd_neg : d ≤ 0 := by omega
    have h1 : (k : Int) * d ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hk_nonneg hd_neg
    have h2 : (N : Int) * d ≤ (k : Int) * d := Int.mul_le_mul_of_nonpos_right hk_le_N hd_neg
    exact ⟨by omega, by omega⟩

/-- Signed non-overflow (`nsw`) side condition over iterations `0..=N`. -/
structure NoSignedOverflow (base iv0 step stride : Int) (N : Nat) : Prop where
  base_ok       : InI64Range base
  iv0_ok        : InI64Range iv0
  step_ok       : InI64Range step
  stride_ok     : InI64Range stride
  step_mul_ok   : InI64Range (step * stride)
  iv_end_ok     : InI64Range (iv0 + (N : Int) * step)
  aff0_ok       : InI64Range (base + iv0 * stride)
  aff_end_ok    : InI64Range (base + (iv0 + (N : Int) * step) * stride)

/-- Helper: `Int64.ofInt` preserves exact `Int` value when in `[-2^63, 2^63)`. -/
theorem int64_ofInt_toInt_exact (x : Int) (hx : InI64Range x) :
    (Int64.ofInt x).toInt = x := by
  rcases hx with ⟨hlo, hhi⟩
  have h1 : (Int64.ofInt x).toInt = (BitVec.ofInt 64 x).toInt := rfl
  rw [h1, BitVec.toInt_ofInt]
  rw [Int.bmod_def]
  omega

/-- Helper: `Int64` addition does not wrap when mathematical sum is in `[-2^63, 2^63)`. -/
theorem int64_add_toInt_exact (a b : Int64) (h : InI64Range (a.toInt + b.toInt)) :
    (a + b).toInt = a.toInt + b.toInt := by
  rcases h with ⟨hlo, hhi⟩
  have h1 : (a + b).toInt = (a.toBitVec + b.toBitVec).toInt := rfl
  rw [h1, BitVec.toInt_add]
  have ha : a.toBitVec.toInt = a.toInt := rfl
  have hb : b.toBitVec.toInt = b.toInt := rfl
  rw [ha, hb, Int.bmod_def]
  omega

/-- Helper: `Int64` multiplication does not wrap when mathematical product is in `[-2^63, 2^63)`. -/
theorem int64_mul_toInt_exact (a b : Int64) (h : InI64Range (a.toInt * b.toInt)) :
    (a * b).toInt = a.toInt * b.toInt := by
  rcases h with ⟨hlo, hhi⟩
  have h1 : (a * b).toInt = (a.toBitVec * b.toBitVec).toInt := rfl
  rw [h1, BitVec.toInt_mul]
  have ha : a.toBitVec.toInt = a.toInt := rfl
  have hb : b.toBitVec.toInt = b.toInt := rfl
  rw [ha, hb, Int.bmod_def]
  omega

/-- Helper: `Int64.ofInt` ring homomorphism for `base + x * stride`. -/
theorem int64_ofInt_aff_hom (base x stride : Int) :
    Int64.ofInt base + Int64.ofInt x * Int64.ofInt stride =
      Int64.ofInt (base + x * stride) := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add, Int64.toBitVec_mul]
  have h1 : ∀ z : Int, (Int64.ofInt z).toBitVec = BitVec.ofInt 64 z := fun _ => rfl
  rw [h1, h1, h1, h1, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]

/-- **Signed Non-Overflow Value Preservation (`srAccI64_toInt_exact`)**:
    Under `NoSignedOverflow`, for every `k ≤ N`, the strength-reduced `Int64`
    accumulator equals the exact mathematical `Int` value `base + (iv0 + k * step) * stride`. -/
theorem srAccI64_toInt_exact (base iv0 step stride : Int) (N : Nat)
    (hnsw : NoSignedOverflow base iv0 step stride N)
    (k : Nat) (hk : k ≤ N) :
    (srAccI64 (Int64.ofInt base) (Int64.ofInt iv0) (Int64.ofInt step) (Int64.ofInt stride) k).toInt =
      base + (iv0 + (k : Int) * step) * stride := by
  have hs_eq : (Int64.ofInt step).toInt = step := int64_ofInt_toInt_exact step hnsw.step_ok
  have hd_eq : (Int64.ofInt stride).toInt = stride := int64_ofInt_toInt_exact stride hnsw.stride_ok
  have hsd_eq : (Int64.ofInt step * Int64.ofInt stride).toInt = step * stride := by
    rw [int64_mul_toInt_exact]
    · rw [hs_eq, hd_eq]
    · rw [hs_eq, hd_eq]; exact hnsw.step_mul_ok
  have hend_aff : InI64Range ((base + iv0 * stride) + (N : Int) * (step * stride)) := by
    have hring : (base + iv0 * stride) + (N : Int) * (step * stride) =
        base + (iv0 + (N : Int) * step) * stride := by
      rw [Int.add_mul, Int.mul_assoc, Int.add_assoc]
    rw [hring]
    exact hnsw.aff_end_ok
  have h0_exact : (Int64.ofInt base + Int64.ofInt iv0 * Int64.ofInt stride).toInt =
      base + iv0 * stride := by
    rw [int64_ofInt_aff_hom]
    exact int64_ofInt_toInt_exact (base + iv0 * stride) hnsw.aff0_ok
  induction k with
  | zero =>
    simp only [srAccI64, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
    exact h0_exact
  | succ m ih =>
    have ihm := ih (Nat.le_of_succ_le hk)
    simp only [srAccI64]
    have hsum_eq :
        base + (iv0 + (m : Int) * step) * stride + step * stride =
        base + (iv0 + ((m + 1 : Nat) : Int) * step) * stride := by
      have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.natCast_succ m
      rw [hcast]
      calc base + (iv0 + (m : Int) * step) * stride + step * stride
        _ = base + ((iv0 + (m : Int) * step) * stride + step * stride) := Int.add_assoc _ _ _
        _ = base + ((iv0 + (m : Int) * step) + step) * stride := by rw [← Int.add_mul]
        _ = base + (iv0 + ((m : Int) * step + step)) * stride := by rw [Int.add_assoc iv0]
        _ = base + (iv0 + ((m : Int) + 1) * step) * stride := by
          have h1 : ((m : Int) + 1) * step = (m : Int) * step + step := by rw [Int.add_mul, Int.one_mul]
          rw [h1]
    have hnext_ok : InI64Range (base + (iv0 + ((m + 1 : Nat) : Int) * step) * stride) := by
      have hconv := affine_in_i64_range_of_endpoints (base + iv0 * stride) (step * stride) N
        hnsw.aff0_ok hend_aff (m + 1) hk
      have hring : (base + iv0 * stride) + ((m + 1 : Nat) : Int) * (step * stride) =
          base + (iv0 + ((m + 1 : Nat) : Int) * step) * stride := by
        rw [Int.add_mul, Int.mul_assoc, Int.add_assoc]
      rwa [hring] at hconv
    rw [int64_add_toInt_exact, ihm, hsd_eq, hsum_eq]
    rw [ihm, hsd_eq, hsum_eq]
    exact hnext_ok

/-- **`shl 3` Exact Mathematical Agreement (`shl3_toInt_exact`)**:
    When `-2^60 ≤ x < 2^60`, `Int64.ofInt x <<< 3` equals exact `x * 8`. -/
theorem shl3_toInt_exact (x : Int) (hlo : -(2 ^ 60 : Int) ≤ x) (hhi : x < (2 ^ 60 : Int)) :
    (Int64.ofInt x <<< (3 : Int64)).toInt = x * 8 := by
  rw [shl3_eq_mul8_i64]
  have hx_ok : InI64Range x := ⟨by omega, by omega⟩
  have h8_eq : (8 : Int64).toInt = 8 := rfl
  have hx_eq : (Int64.ofInt x).toInt = x := int64_ofInt_toInt_exact x hx_ok
  rw [int64_mul_toInt_exact, hx_eq, h8_eq]
  rw [hx_eq, h8_eq]
  exact ⟨by omega, by omega⟩

/-! ============================================================================
    Part 3: Wrapping-Safe Signed/Unsigned Bounds & LFTR Comparison Preservation
    ============================================================================ -/

/-- **Unsigned LFTR (`<`)**:
    Under `stride > 0` and unsigned non-overflow for both `iv` and `limit`,
    `iv < limit ↔ base + iv * stride < base + limit * stride` in `UInt64`. -/
theorem u64_lftr_lt_iff (base iv limit stride : Nat)
    (hstride : 0 < stride)
    (hiv_lt : base + iv * stride < 2 ^ 64)
    (hlim_lt : base + limit * stride < 2 ^ 64) :
    (UInt64.ofNat iv < UInt64.ofNat limit) ↔
      (UInt64.ofNat base + UInt64.ofNat iv * UInt64.ofNat stride <
       UInt64.ofNat base + UInt64.ofNat limit * UInt64.ofNat stride) := by
  have hiv_u : iv < 2 ^ 64 := by
    have : iv ≤ iv * stride := Nat.le_mul_of_pos_right iv hstride; omega
  have hlim_u : limit < 2 ^ 64 := by
    have : limit ≤ limit * stride := Nat.le_mul_of_pos_right limit hstride; omega
  rw [uint64_ofNat_aff_hom, uint64_ofNat_aff_hom]
  rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt]
  rw [uint64_ofNat_toNat_exact iv hiv_u, uint64_ofNat_toNat_exact limit hlim_u,
      uint64_ofNat_toNat_exact _ hiv_lt, uint64_ofNat_toNat_exact _ hlim_lt]
  constructor
  · intro h
    have hmul : iv * stride < limit * stride := Nat.mul_lt_mul_of_pos_right h hstride
    omega
  · intro h
    have hmul : iv * stride < limit * stride := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul

/-- **Unsigned LFTR (`≤`)**:
    Inclusive unsigned exit/bounds comparison equivalence under `nuw` + `stride > 0`. -/
theorem u64_lftr_le_iff (base iv limit stride : Nat)
    (hstride : 0 < stride)
    (hiv_lt : base + iv * stride < 2 ^ 64)
    (hlim_lt : base + limit * stride < 2 ^ 64) :
    (UInt64.ofNat iv ≤ UInt64.ofNat limit) ↔
      (UInt64.ofNat base + UInt64.ofNat iv * UInt64.ofNat stride ≤
       UInt64.ofNat base + UInt64.ofNat limit * UInt64.ofNat stride) := by
  have hiv_u : iv < 2 ^ 64 := by
    have : iv ≤ iv * stride := Nat.le_mul_of_pos_right iv hstride; omega
  have hlim_u : limit < 2 ^ 64 := by
    have : limit ≤ limit * stride := Nat.le_mul_of_pos_right limit hstride; omega
  rw [uint64_ofNat_aff_hom, uint64_ofNat_aff_hom]
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]
  rw [uint64_ofNat_toNat_exact iv hiv_u, uint64_ofNat_toNat_exact limit hlim_u,
      uint64_ofNat_toNat_exact _ hiv_lt, uint64_ofNat_toNat_exact _ hlim_lt]
  constructor
  · intro h
    have hmul : iv * stride ≤ limit * stride := Nat.mul_le_mul_right stride h
    omega
  · intro h
    have hmul : iv * stride ≤ limit * stride := by omega
    exact Nat.le_of_mul_le_mul_right hmul hstride

/-- **Unsigned Pointer / Slice Bounds Preservation (`u64_slice_bounds_preserved`)**:
    For an in-bounds induction variable `iv_k < len` accessing an element of width `stride`
    inside a buffer `[base, base + len * stride]` with `base + len * stride ≤ bufEnd < 2^64`,
    the strength-reduced pointer `acc_k` satisfies `base ≤ acc_k` and `acc_k + stride ≤ bufEnd`
    with zero unsigned wraparound. -/
theorem u64_slice_bounds_preserved (base iv0 step stride len bufEnd N : Nat)
    (hnuw : NoUnsignedOverflow base iv0 step stride N)
    (hbuf : base + len * stride ≤ bufEnd)
    (hbuf_lt : bufEnd < 2 ^ 64)
    (k : Nat) (hk : k ≤ N)
    (hin : iv0 + k * step < len) :
    let acc := srAccU64 (UInt64.ofNat base) (UInt64.ofNat iv0) (UInt64.ofNat step) (UInt64.ofNat stride) k
    UInt64.ofNat base ≤ acc ∧ acc.toNat + stride ≤ bufEnd := by
  intro acc
  have hacc : acc.toNat = base + (iv0 + k * step) * stride :=
    srAccU64_toNat_exact base iv0 step stride N hnuw k hk
  have hbase_lt : base < 2 ^ 64 := by omega
  constructor
  · rw [UInt64.le_iff_toNat_le, uint64_ofNat_toNat_exact base hbase_lt, hacc]
    omega
  · rw [hacc]
    have hstep_le : (iv0 + k * step + 1) * stride ≤ len * stride :=
      Nat.mul_le_mul_right stride hin
    rw [Nat.add_mul, Nat.one_mul] at hstep_le
    omega

/-- **Signed LFTR with Positive Stride (`i64_lftr_pos_stride_lt_iff`)**:
    When `stride > 0` and both `iv`, `limit`, `base + iv * stride`, `base + limit * stride`
    are in `InI64Range`, `iv < limit ↔ base + iv * stride < base + limit * stride` in `Int64`. -/
theorem i64_lftr_pos_stride_lt_iff (base iv limit stride : Int)
    (hstride : 0 < stride)
    (hiv_ok : InI64Range iv) (hlim_ok : InI64Range limit)
    (haff_iv_ok : InI64Range (base + iv * stride))
    (haff_lim_ok : InI64Range (base + limit * stride)) :
    (Int64.ofInt iv < Int64.ofInt limit) ↔
      (Int64.ofInt base + Int64.ofInt iv * Int64.ofInt stride <
       Int64.ofInt base + Int64.ofInt limit * Int64.ofInt stride) := by
  rw [int64_ofInt_aff_hom, int64_ofInt_aff_hom]
  rw [Int64.lt_iff_toInt_lt, Int64.lt_iff_toInt_lt]
  rw [int64_ofInt_toInt_exact iv hiv_ok, int64_ofInt_toInt_exact limit hlim_ok,
      int64_ofInt_toInt_exact _ haff_iv_ok, int64_ofInt_toInt_exact _ haff_lim_ok]
  constructor
  · intro h
    have hmul : iv * stride < limit * stride := Int.mul_lt_mul_of_pos_right h hstride
    omega
  · intro h
    have hmul : iv * stride < limit * stride := by omega
    exact Int.lt_of_mul_lt_mul_right hmul (by omega)

/-- **Signed LFTR with Negative Stride (`i64_lftr_neg_stride_lt_iff`)**:
    When `stride < 0` and all values are in `InI64Range`, the comparison direction REVERSES:
    `iv < limit ↔ base + limit * stride < base + iv * stride` in `Int64`. -/
theorem i64_lftr_neg_stride_lt_iff (base iv limit stride : Int)
    (hstride : stride < 0)
    (hiv_ok : InI64Range iv) (hlim_ok : InI64Range limit)
    (haff_iv_ok : InI64Range (base + iv * stride))
    (haff_lim_ok : InI64Range (base + limit * stride)) :
    (Int64.ofInt iv < Int64.ofInt limit) ↔
      (Int64.ofInt base + Int64.ofInt limit * Int64.ofInt stride <
       Int64.ofInt base + Int64.ofInt iv * Int64.ofInt stride) := by
  rw [int64_ofInt_aff_hom, int64_ofInt_aff_hom]
  rw [Int64.lt_iff_toInt_lt, Int64.lt_iff_toInt_lt]
  rw [int64_ofInt_toInt_exact iv hiv_ok, int64_ofInt_toInt_exact limit hlim_ok,
      int64_ofInt_toInt_exact _ haff_iv_ok, int64_ofInt_toInt_exact _ haff_lim_ok]
  constructor
  · intro h
    have hmul : limit * stride < iv * stride := Int.mul_lt_mul_of_neg_right h hstride
    omega
  · intro h
    have hmul : limit * stride < iv * stride := by omega
    have h2 : iv * (-stride) < limit * (-stride) := by
      have ha : iv * (-stride) = -(iv * stride) := Int.mul_neg iv stride
      have hb : limit * (-stride) = -(limit * stride) := Int.mul_neg limit stride
      omega
    exact Int.lt_of_mul_lt_mul_right h2 (by omega)

/-- **Single-Compare Unsigned Bounds Fold on Strength-Reduced Offset**:
    When `stride > 0`, `0 ≤ len`, and both `iv * stride` and `len * stride` do not overflow `Int64`,
    the two-branch signed bounds check `0 ≤ iv ∧ iv < len` is equivalent to the single unsigned
    comparison `(iv * stride).toUInt64 < (len * stride).toUInt64`. -/
theorem i64_offset_single_cmp_bounds_iff (iv len stride : Int)
    (hstride : 0 < stride) (hlen : 0 ≤ len)
    (hiv_ok : InI64Range iv) (hlen_ok : InI64Range len)
    (hoff_ok : InI64Range (iv * stride)) (hlim_ok : InI64Range (len * stride)) :
    ((0 : Int64) ≤ Int64.ofInt iv ∧ Int64.ofInt iv < Int64.ofInt len) ↔
      ((Int64.ofInt (iv * stride)).toUInt64 < (Int64.ofInt (len * stride)).toUInt64) := by
  rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, UInt64.lt_iff_toNat_lt]
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [h0, int64_ofInt_toInt_exact iv hiv_ok, int64_ofInt_toInt_exact len hlen_ok]
  have h_off_int : (Int64.ofInt (iv * stride)).toInt = iv * stride :=
    int64_ofInt_toInt_exact (iv * stride) hoff_ok
  have h_lim_int : (Int64.ofInt (len * stride)).toInt = len * stride :=
    int64_ofInt_toInt_exact (len * stride) hlim_ok
  have h_toNat_iff : ∀ x : Int64,
      (0 ≤ x.toInt → x.toUInt64.toNat = x.toInt.toNat) ∧
      (x.toInt < 0 → 2 ^ 63 ≤ x.toUInt64.toNat) := by
    intro x
    have hi : x.toInt = x.toBitVec.toInt := rfl
    have hu : x.toUInt64.toNat = x.toBitVec.toNat := rfl
    have hlt := x.toBitVec.isLt
    rw [hi, hu, BitVec.toInt_eq_toNat_cond]
    constructor <;> (intro hx; split at hx <;> omega)
  have hlim_nonneg : 0 ≤ len * stride := Int.mul_nonneg hlen (by omega)
  have hlim_u : (Int64.ofInt (len * stride)).toUInt64.toNat = (len * stride).toNat := by
    have h := (h_toNat_iff (Int64.ofInt (len * stride))).1 (by rw [h_lim_int]; exact hlim_nonneg)
    rw [h, h_lim_int]
  have hlim_lt_half : (len * stride).toNat < 2 ^ 63 := by
    rcases hlim_ok with ⟨_, hhi⟩; omega
  rw [hlim_u]
  constructor
  · rintro ⟨hiv0, hiv_lt⟩
    have hoff_nonneg : 0 ≤ iv * stride := Int.mul_nonneg hiv0 (by omega)
    have hoff_u : (Int64.ofInt (iv * stride)).toUInt64.toNat = (iv * stride).toNat := by
      have h := (h_toNat_iff (Int64.ofInt (iv * stride))).1 (by rw [h_off_int]; exact hoff_nonneg)
      rw [h, h_off_int]
    rw [hoff_u]
    have hmul : iv * stride < len * stride := Int.mul_lt_mul_of_pos_right hiv_lt hstride
    omega
  · intro hlt
    by_cases hiv0 : 0 ≤ iv
    · have hoff_nonneg : 0 ≤ iv * stride := Int.mul_nonneg hiv0 (by omega)
      have hoff_u : (Int64.ofInt (iv * stride)).toUInt64.toNat = (iv * stride).toNat := by
        have h := (h_toNat_iff (Int64.ofInt (iv * stride))).1 (by rw [h_off_int]; exact hoff_nonneg)
        rw [h, h_off_int]
      rw [hoff_u] at hlt
      have hmul : iv * stride < len * stride := by omega
      exact ⟨hiv0, Int.lt_of_mul_lt_mul_right hmul (by omega)⟩
    · have hoff_neg : iv * stride < 0 := Int.mul_neg_of_neg_of_pos (by omega) hstride
      have hoff_ge : 2 ^ 63 ≤ (Int64.ofInt (iv * stride)).toUInt64.toNat :=
        (h_toNat_iff (Int64.ofInt (iv * stride))).2 (by rw [h_off_int]; exact hoff_neg)
      omega

/-! ============================================================================
    Part 4: Low-ZIR Loop Operational Semantics, Invariance & Bisimulation
    ============================================================================ -/

/-- SSA virtual register identifier in Low-ZIR. -/
abbrev RegId := Nat

/-- Register file mapping virtual registers to 64-bit values. -/
abbrev RegEnv := RegId → Int64

/-- Linear byte-addressed memory model. -/
abbrev Mem := Int64 → Int64

/-- Update a register file at `r` with value `v`. -/
def regSet (env : RegEnv) (r : RegId) (v : Int64) : RegEnv :=
  fun x => if x == r then v else env x

/-- Update memory at address `addr` with value `v`. -/
def memSet (m : Mem) (addr v : Int64) : Mem :=
  fun a => if a == addr then v else m a

/-- The 4 strength-reduction candidate kinds in `zed/selfhost/stage1_driver/ir_opt_iv_sr.zed`:
    - `mul`: `iv * stride` (`SK[#mul]`)
    - `aff`: `base + iv * stride` (`SK[#aff]`)
    - `addIv`: `base + iv` (`SK[#add_iv]`)
    - `shl3`: `iv <<< 3` (`SK[#shl]`, `#sh3 = 3`) -/
inductive SrKind where
  | mul
  | aff
  | addIv
  | shl3
  deriving DecidableEq, Repr

/-- Specification of a single IV-SR candidate in a Low-ZIR natural loop. -/
structure SrCandSpec where
  kind       : SrKind
  ivReg      : RegId   -- Basic IV `IR_BLOCK_PARAM` register
  strideReg  : RegId   -- Loop-invariant stride register (used by `mul`, `aff`)
  baseReg    : RegId   -- Loop-invariant base register (used by `aff`, `addIv`)
  targetReg  : RegId   -- Original computed register replaced by SR block param
  accReg     : RegId   -- Fresh `IR_BLOCK_PARAM` register introduced by IV-SR
  stepConst  : Int64   -- Constant non-zero step (`BasicIv.step_val`)
  isSecret   : Bool    -- `irf.secret[t] != 0`
  deriving DecidableEq, Repr

/-- Direct Low-ZIR evaluation of candidate `c` in register environment `env`. -/
def evalCandDirect (c : SrCandSpec) (env : RegEnv) : Int64 :=
  match c.kind with
  | .mul   => env c.ivReg * env c.strideReg
  | .aff   => env c.baseReg + env c.ivReg * env c.strideReg
  | .addIv => env c.baseReg + env c.ivReg
  | .shl3  => env c.ivReg <<< (3 : Int64)

/-- Preheader initial value emitted by `emit_pre` for candidate `c`. -/
def evalCandInit (c : SrCandSpec) (preEnv : RegEnv) : Int64 :=
  evalCandDirect c preEnv

/-- Preheader recurrence step emitted by `emit_pre` for candidate `c`
    (includes the `step == 1` fast path matching `ir_opt_iv_sr.zed` line 297). -/
def evalCandStep (c : SrCandSpec) (preEnv : RegEnv) : Int64 :=
  match c.kind with
  | .mul   => if c.stepConst == 1 then preEnv c.strideReg else preEnv c.strideReg * c.stepConst
  | .aff   => if c.stepConst == 1 then preEnv c.strideReg else preEnv c.strideReg * c.stepConst
  | .addIv => c.stepConst
  | .shl3  => c.stepConst <<< (3 : Int64)

/-- Low-ZIR loop body instruction subset (loads, stores, pure ALU, nop). -/
inductive BodyOp where
  | load  (dst addrReg : RegId)
  | store (addrReg valReg : RegId)
  | add   (dst lhs rhs : RegId)
  | nop
  deriving DecidableEq, Repr

/-- Register written (if any) by a `BodyOp`. -/
def BodyOp.writtenReg : BodyOp → Option RegId
  | .load dst _   => some dst
  | .store _ _    => none
  | .add dst _ _  => some dst
  | .nop          => none

/-- Predicate asserting `op` does not read register `r`. -/
def BodyOp.notReading (r : RegId) : BodyOp → Prop
  | .load _ a    => a ≠ r
  | .store a v   => a ≠ r ∧ v ≠ r
  | .add _ l rhs => l ≠ r ∧ rhs ≠ r
  | .nop         => True

/-- Rewrites every read of `oldR` to `newR` in a `BodyOp`. -/
def BodyOp.substRead (oldR newR : RegId) : BodyOp → BodyOp
  | .load dst a   => .load dst (if a == oldR then newR else a)
  | .store a v    => .store (if a == oldR then newR else a) (if v == oldR then newR else v)
  | .add dst l r  => .add dst (if l == oldR then newR else l) (if r == oldR then newR else r)
  | .nop          => .nop

/-- Operational state of a Low-ZIR loop at a program point. -/
structure LoopState where
  regs : RegEnv
  mem  : Mem

/-- Execute one `BodyOp` on a `LoopState`. -/
def stepBodyOp (st : LoopState) : BodyOp → LoopState
  | .load dst a  => { st with regs := regSet st.regs dst (st.mem (st.regs a)) }
  | .store a v   => { st with mem := memSet st.mem (st.regs a) (st.regs v) }
  | .add dst l r => { st with regs := regSet st.regs dst (st.regs l + st.regs r) }
  | .nop         => st

/-- Execute a sequence of body instructions. -/
def execBody (ops : List BodyOp) (st : LoopState) : LoopState :=
  ops.foldl stepBodyOp st

/-- **Loop-Invariance Predicate**: register `r` is never written by any op in `body`. -/
def LoopInvariant (body : List BodyOp) (r : RegId) : Prop :=
  ∀ op ∈ body, op.writtenReg ≠ some r

/-- **Fresh Accumulator Predicate**: `r` is neither read nor written by any op in `body`. -/
def FreshInBody (body : List BodyOp) (r : RegId) : Prop :=
  ∀ op ∈ body, op.notReading r ∧ op.writtenReg ≠ some r

/-- **Loop-Invariant Register Preservation (`loop_inv_preserved_by_body`)**:
    Any loop-invariant register retains its exact value across `execBody`. -/
theorem loop_inv_preserved_by_body (body : List BodyOp) (r : RegId)
    (hinv : LoopInvariant body r) (st : LoopState) :
    (execBody body st).regs r = st.regs r := by
  induction body generalizing st with
  | nil => rfl
  | cons op rest ih =>
    have hop : op.writtenReg ≠ some r := hinv op (by simp)
    have hrest : LoopInvariant rest r := fun o ho => hinv o (by simp [ho])
    simp only [execBody, List.foldl_cons]
    change (execBody rest (stepBodyOp st op)).regs r = st.regs r
    rw [ih hrest (stepBodyOp st op)]
    cases op with
    | load dst a =>
      simp only [BodyOp.writtenReg, ne_eq, Option.some.injEq] at hop
      simp only [stepBodyOp, regSet]
      have hne : (r == dst) = false := beq_false_of_ne (Ne.symm hop)
      simp [hne]
    | store a v => rfl
    | add dst l rhs =>
      simp only [BodyOp.writtenReg, ne_eq, Option.some.injEq] at hop
      simp only [stepBodyOp, regSet]
      have hne : (r == dst) = false := beq_false_of_ne (Ne.symm hop)
      simp [hne]
    | nop => rfl

/-- Well-formedness / hygiene preconditions for strength-reducing candidate `c` in `body`:
    - `ivReg`, `strideReg`, `baseReg`, `targetReg` are loop-invariant in `body`
    - `accReg` is fresh in `body` (neither read nor written)
    - `accReg` and `targetReg` are distinct from `ivReg`, `strideReg`, `baseReg` and each other -/
structure SrHygiene (c : SrCandSpec) (body : List BodyOp) : Prop where
  inv_iv       : LoopInvariant body c.ivReg
  inv_stride   : LoopInvariant body c.strideReg
  inv_base     : LoopInvariant body c.baseReg
  inv_target   : LoopInvariant body c.targetReg
  fresh_acc    : FreshInBody body c.accReg
  acc_ne_iv    : c.accReg ≠ c.ivReg
  acc_ne_str   : c.accReg ≠ c.strideReg
  acc_ne_base  : c.accReg ≠ c.baseReg
  acc_ne_tgt   : c.accReg ≠ c.targetReg
  tgt_ne_iv    : c.targetReg ≠ c.ivReg
  tgt_ne_str   : c.targetReg ≠ c.strideReg
  tgt_ne_base  : c.targetReg ≠ c.baseReg
  iv_ne_str    : c.ivReg ≠ c.strideReg
  iv_ne_base   : c.ivReg ≠ c.baseReg

/-- One iteration of the **original** Low-ZIR loop:
    1. Compute `targetReg := evalCandDirect c regs` inside loop body.
    2. Execute `body`.
    3. Latch update: `ivReg := ivReg + stepConst`. -/
def iterOrig (c : SrCandSpec) (body : List BodyOp) (st : LoopState) : LoopState :=
  let st1 : LoopState := { st with regs := regSet st.regs c.targetReg (evalCandDirect c st.regs) }
  let st2 : LoopState := execBody body st1
  { st2 with regs := regSet st2.regs c.ivReg (st2.regs c.ivReg + c.stepConst) }

/-- One iteration of the **strength-reduced** Low-ZIR loop (with preheader step `stepVal`):
    1. Execute `body.map (BodyOp.substRead c.targetReg c.accReg)` (no multiply/add/shl!).
    2. Latch update: `ivReg := ivReg + stepConst` and `accReg := accReg + stepVal`. -/
def iterSr (c : SrCandSpec) (stepVal : Int64) (body : List BodyOp) (st : LoopState) : LoopState :=
  let body' := body.map (BodyOp.substRead c.targetReg c.accReg)
  let st1 : LoopState := execBody body' st
  let r1 := regSet st1.regs c.ivReg (st1.regs c.ivReg + c.stepConst)
  let r2 := regSet r1 c.accReg (st1.regs c.accReg + stepVal)
  { st1 with regs := r2 }

/-- Execute `k` iterations of the original loop starting from preheader state `preSt`. -/
def execOrigLoop (c : SrCandSpec) (body : List BodyOp) (preSt : LoopState) : Nat → LoopState
  | 0     => preSt
  | k + 1 => iterOrig c body (execOrigLoop c body preSt k)

/-- Execute `k` iterations of the strength-reduced loop starting from preheader state `preSt`
    (initializing `accReg := evalCandInit c preSt.regs` on the `pre -> hdr` phi edge). -/
def execSrLoop (c : SrCandSpec) (body : List BodyOp) (preSt : LoopState) : Nat → LoopState
  | 0     => { preSt with regs := regSet preSt.regs c.accReg (evalCandInit c preSt.regs) }
  | k + 1 => iterSr c (evalCandStep c preSt.regs) body (execSrLoop c body preSt k)

/-- **Lockstep Simulation Relation (`SimRel`)** between original state `sO` and
    strength-reduced state `sR` relative to preheader environment `preEnv`:
    1. Identical memory.
    2. Identical registers everywhere except `targetReg` and `accReg`.
    3. Loop-invariant `strideReg` and `baseReg` still equal their preheader values.
    4. Strength-reduced accumulator `sR.regs c.accReg` equals `evalCandDirect c sO.regs`. -/
structure SimRel (c : SrCandSpec) (preEnv : RegEnv) (sO sR : LoopState) : Prop where
  mem_eq     : sO.mem = sR.mem
  regs_eq    : ∀ r, r ≠ c.targetReg → r ≠ c.accReg → sO.regs r = sR.regs r
  stride_inv : sO.regs c.strideReg = preEnv c.strideReg
  base_inv   : sO.regs c.baseReg = preEnv c.baseReg
  acc_eq     : sR.regs c.accReg = evalCandDirect c sO.regs

/-- Helper: `stepBodyOp` on original vs `substRead targetReg accReg` preserves agreement. -/
theorem stepBodyOp_bisim (c : SrCandSpec) (op : BodyOp) (sO sR : LoopState)
    (hmem : sO.mem = sR.mem)
    (hregs : ∀ r, r ≠ c.targetReg → r ≠ c.accReg → sO.regs r = sR.regs r)
    (htgt : sO.regs c.targetReg = sR.regs c.accReg)
    (hwt : op.writtenReg ≠ some c.targetReg)
    (hfresh_r : op.notReading c.accReg)
    (hfresh_w : op.writtenReg ≠ some c.accReg) :
    let sO' := stepBodyOp sO op
    let sR' := stepBodyOp sR (op.substRead c.targetReg c.accReg)
    sO'.mem = sR'.mem ∧
    (∀ r, r ≠ c.targetReg → r ≠ c.accReg → sO'.regs r = sR'.regs r) ∧
    sO'.regs c.targetReg = sR'.regs c.accReg := by
  have hread : ∀ r, r ≠ c.accReg →
      sO.regs r = sR.regs (if r == c.targetReg then c.accReg else r) := by
    intro r hr_acc
    by_cases hrt : r = c.targetReg
    · subst hrt; simp [htgt]
    · have hf : (r == c.targetReg) = false := beq_false_of_ne hrt
      simp [hf, hregs r hrt hr_acc]
  cases op with
  | load dst a =>
    simp only [BodyOp.notReading] at hfresh_r
    simp only [BodyOp.writtenReg, ne_eq, Option.some.injEq] at hwt hfresh_w
    simp only [stepBodyOp, BodyOp.substRead]
    have ha := hread a hfresh_r
    refine ⟨hmem, ?_, ?_⟩
    · intro r hrt hra
      simp only [regSet]
      by_cases hrd : r = dst
      · subst hrd; simp [hmem, ha]
      · have hf : (r == dst) = false := beq_false_of_ne hrd
        simp [hf, hregs r hrt hra]
    · simp only [regSet]
      have hf1 : (c.targetReg == dst) = false := beq_false_of_ne (Ne.symm hwt)
      have hf2 : (c.accReg == dst) = false := beq_false_of_ne (Ne.symm hfresh_w)
      simp [hf1, hf2, htgt]
  | store a v =>
    simp only [BodyOp.notReading] at hfresh_r
    simp only [stepBodyOp, BodyOp.substRead]
    have ha := hread a hfresh_r.1
    have hv := hread v hfresh_r.2
    refine ⟨?_, hregs, htgt⟩
    rw [hmem, ha, hv]
  | add dst l rhs =>
    simp only [BodyOp.notReading] at hfresh_r
    simp only [BodyOp.writtenReg, ne_eq, Option.some.injEq] at hwt hfresh_w
    simp only [stepBodyOp, BodyOp.substRead]
    have hl := hread l hfresh_r.1
    have hr := hread rhs hfresh_r.2
    refine ⟨hmem, ?_, ?_⟩
    · intro r hrt hra
      simp only [regSet]
      by_cases hrd : r = dst
      · subst hrd; simp [hl, hr]
      · have hf : (r == dst) = false := beq_false_of_ne hrd
        simp [hf, hregs r hrt hra]
    · simp only [regSet]
      have hf1 : (c.targetReg == dst) = false := beq_false_of_ne (Ne.symm hwt)
      have hf2 : (c.accReg == dst) = false := beq_false_of_ne (Ne.symm hfresh_w)
      simp [hf1, hf2, htgt]
  | nop =>
    exact ⟨hmem, hregs, htgt⟩

/-- Helper: `execBody` preserves bisimulation across a full list of `BodyOp`s. -/
theorem execBody_bisim (c : SrCandSpec) (body : List BodyOp) (sO sR : LoopState)
    (hmem : sO.mem = sR.mem)
    (hregs : ∀ r, r ≠ c.targetReg → r ≠ c.accReg → sO.regs r = sR.regs r)
    (htgt : sO.regs c.targetReg = sR.regs c.accReg)
    (hinv_t : LoopInvariant body c.targetReg)
    (hfresh : FreshInBody body c.accReg) :
    let sO' := execBody body sO
    let sR' := execBody (body.map (BodyOp.substRead c.targetReg c.accReg)) sR
    sO'.mem = sR'.mem ∧
    (∀ r, r ≠ c.targetReg → r ≠ c.accReg → sO'.regs r = sR'.regs r) ∧
    sO'.regs c.targetReg = sR'.regs c.accReg := by
  induction body generalizing sO sR with
  | nil => exact ⟨hmem, hregs, htgt⟩
  | cons op rest ih =>
    have hwt : op.writtenReg ≠ some c.targetReg := hinv_t op (by simp)
    have hfr := hfresh op (by simp)
    have hinv_rest : LoopInvariant rest c.targetReg := fun o ho => hinv_t o (by simp [ho])
    have hfresh_rest : FreshInBody rest c.accReg := fun o ho => hfresh o (by simp [ho])
    have hstep := stepBodyOp_bisim c op sO sR hmem hregs htgt hwt hfr.1 hfr.2
    simp only [List.map_cons, execBody, List.foldl_cons]
    exact ih (stepBodyOp sO op) (stepBodyOp sR (op.substRead c.targetReg c.accReg))
      hstep.1 hstep.2.1 hstep.2.2 hinv_rest hfresh_rest

/-- Helper: Algebraic recurrence step for all 4 `SrKind`s under loop-invariant `stride` and `base`. -/
theorem evalCandDirect_latch_step (c : SrCandSpec) (env preEnv : RegEnv)
    (hstr : env c.strideReg = preEnv c.strideReg)
    (hstr_ne : c.ivReg ≠ c.strideReg)
    (hbase_ne : c.ivReg ≠ c.baseReg) :
    evalCandDirect c (regSet env c.ivReg (env c.ivReg + c.stepConst)) =
      evalCandDirect c env + evalCandStep c preEnv := by
  have hget_iv : regSet env c.ivReg (env c.ivReg + c.stepConst) c.ivReg = env c.ivReg + c.stepConst := by
    simp [regSet]
  have hget_str : regSet env c.ivReg (env c.ivReg + c.stepConst) c.strideReg = env c.strideReg := by
    simp only [regSet]
    have hf : (c.strideReg == c.ivReg) = false := beq_false_of_ne (Ne.symm hstr_ne)
    simp [hf]
  have hget_base : regSet env c.ivReg (env c.ivReg + c.stepConst) c.baseReg = env c.baseReg := by
    simp only [regSet]
    have hf : (c.baseReg == c.ivReg) = false := beq_false_of_ne (Ne.symm hbase_ne)
    simp [hf]
  cases hk : c.kind with
  | mul =>
    simp only [evalCandDirect, evalCandStep, hk, hget_iv, hget_str]
    rw [int64_add_mul, hstr]
    by_cases hs1 : c.stepConst = 1
    · simp [hs1]
    · have hf : (c.stepConst == 1) = false := beq_false_of_ne hs1
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [int64_mul_comm (preEnv c.strideReg) c.stepConst]
  | aff =>
    simp only [evalCandDirect, evalCandStep, hk, hget_iv, hget_str, hget_base]
    rw [int64_add_mul, int64_add_assoc, hstr]
    by_cases hs1 : c.stepConst = 1
    · simp [hs1]
    · have hf : (c.stepConst == 1) = false := beq_false_of_ne hs1
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [int64_mul_comm (preEnv c.strideReg) c.stepConst]
  | addIv =>
    simp only [evalCandDirect, evalCandStep, hk, hget_iv, hget_base]
    rw [int64_add_assoc]
  | shl3 =>
    simp only [evalCandDirect, evalCandStep, hk, hget_iv]
    rw [shl3_eq_mul8_i64, shl3_eq_mul8_i64, shl3_eq_mul8_i64, int64_add_mul]

/-- **Base Case (`simRel_entry`)**: Preheader initialization establishes `SimRel` at `k = 0`. -/
theorem simRel_entry (c : SrCandSpec) (preSt : LoopState) :
    SimRel c preSt.regs (execOrigLoop c body preSt 0) (execSrLoop c body preSt 0) where
  mem_eq := rfl
  regs_eq := by
    intro r _ hra
    simp only [execOrigLoop, execSrLoop, regSet]
    have hf : (r == c.accReg) = false := beq_false_of_ne hra
    simp [hf]
  stride_inv := rfl
  base_inv := rfl
  acc_eq := by
    simp [execOrigLoop, execSrLoop, regSet, evalCandInit]

/-- **Inductive Step (`simRel_step`)**: Under `SrHygiene`, one loop iteration preserves `SimRel`. -/
theorem simRel_step (c : SrCandSpec) (body : List BodyOp) (preEnv : RegEnv) (sO sR : LoopState)
    (hhyg : SrHygiene c body)
    (hsim : SimRel c preEnv sO sR) :
    SimRel c preEnv (iterOrig c body sO) (iterSr c (evalCandStep c preEnv) body sR) := by
  let sO1 : LoopState := { sO with regs := regSet sO.regs c.targetReg (evalCandDirect c sO.regs) }
  have hregs1 : ∀ r, r ≠ c.targetReg → r ≠ c.accReg → sO1.regs r = sR.regs r := by
    intro r hrt hra
    simp only [sO1, regSet]
    have hf : (r == c.targetReg) = false := beq_false_of_ne hrt
    simp [hf, hsim.regs_eq r hrt hra]
  have htgt1 : sO1.regs c.targetReg = sR.regs c.accReg := by
    simp only [sO1, regSet, beq_self_eq_true, ↓reduceIte, hsim.acc_eq]
  have hbody := execBody_bisim c body sO1 sR hsim.mem_eq hregs1 htgt1 hhyg.inv_target hhyg.fresh_acc
  let sO2 := execBody body sO1
  let sR1 := execBody (body.map (BodyOp.substRead c.targetReg c.accReg)) sR
  -- Loop-invariant registers `ivReg`, `strideReg`, `baseReg` are preserved by `execBody` on `sO1`
  have hiv_sO2 : sO2.regs c.ivReg = sO.regs c.ivReg := by
    have h1 := loop_inv_preserved_by_body body c.ivReg hhyg.inv_iv sO1
    have h2 : sO1.regs c.ivReg = sO.regs c.ivReg := by
      simp only [sO1, regSet]
      have hf : (c.ivReg == c.targetReg) = false := beq_false_of_ne (Ne.symm hhyg.tgt_ne_iv)
      simp [hf]
    exact h1.trans h2
  have hstr_sO2 : sO2.regs c.strideReg = sO.regs c.strideReg := by
    have h1 := loop_inv_preserved_by_body body c.strideReg hhyg.inv_stride sO1
    have h2 : sO1.regs c.strideReg = sO.regs c.strideReg := by
      simp only [sO1, regSet]
      have hf : (c.strideReg == c.targetReg) = false := beq_false_of_ne (Ne.symm hhyg.tgt_ne_str)
      simp [hf]
    exact h1.trans h2
  have hbase_sO2 : sO2.regs c.baseReg = sO.regs c.baseReg := by
    have h1 := loop_inv_preserved_by_body body c.baseReg hhyg.inv_base sO1
    have h2 : sO1.regs c.baseReg = sO.regs c.baseReg := by
      simp only [sO1, regSet]
      have hf : (c.baseReg == c.targetReg) = false := beq_false_of_ne (Ne.symm hhyg.tgt_ne_base)
      simp [hf]
    exact h1.trans h2
  have hacc_sR1 : sR1.regs c.accReg = sR.regs c.accReg := by
    have hinv_acc' : LoopInvariant (body.map (BodyOp.substRead c.targetReg c.accReg)) c.accReg := by
      intro op hop
      rw [List.mem_map] at hop
      rcases hop with ⟨orig, horig, rfl⟩
      have hfw := (hhyg.fresh_acc orig horig).2
      cases orig <;> exact hfw
    exact loop_inv_preserved_by_body _ c.accReg hinv_acc' sR
  have hiv_eq : sO2.regs c.ivReg = sR1.regs c.ivReg :=
    hbody.2.1 c.ivReg (Ne.symm hhyg.tgt_ne_iv) (Ne.symm hhyg.acc_ne_iv)
  constructor
  · exact hbody.1
  · intro r hrt hra
    simp only [iterOrig, iterSr, regSet]
    have hfa : (r == c.accReg) = false := beq_false_of_ne hra
    simp only [hfa, Bool.false_eq_true, ↓reduceIte]
    by_cases hri : r = c.ivReg
    · subst hri
      simp only [beq_self_eq_true, ↓reduceIte]
      exact congrArg (· + c.stepConst) hiv_eq
    · have hfi : (r == c.ivReg) = false := beq_false_of_ne hri
      simp only [hfi, Bool.false_eq_true, ↓reduceIte]
      exact hbody.2.1 r hrt hra
  · simp only [iterOrig, regSet]
    have hf : (c.strideReg == c.ivReg) = false := beq_false_of_ne (Ne.symm hhyg.iv_ne_str)
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact hstr_sO2.trans hsim.stride_inv
  · simp only [iterOrig, regSet]
    have hf : (c.baseReg == c.ivReg) = false := beq_false_of_ne (Ne.symm hhyg.iv_ne_base)
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact hbase_sO2.trans hsim.base_inv
  · simp only [iterOrig, iterSr, regSet, beq_self_eq_true, ↓reduceIte]
    have hstr2 : sO2.regs c.strideReg = preEnv c.strideReg := hstr_sO2.trans hsim.stride_inv
    have hlatch := evalCandDirect_latch_step c sO2.regs preEnv hstr2 hhyg.iv_ne_str hhyg.iv_ne_base
    have heval_sO2 : evalCandDirect c sO2.regs = evalCandDirect c sO.regs := by
      cases hk : c.kind <;> simp only [evalCandDirect, hk, hiv_sO2, hstr_sO2, hbase_sO2]
    rw [hlatch, heval_sO2, hacc_sR1, hsim.acc_eq]

/-- **Main Low-ZIR End-to-End Bisimulation Soundness Theorem (`low_zir_iv_sr_bisim_sound`)**:
    For every iteration count `k : Nat`, under `SrHygiene`, the strength-reduced Low-ZIR loop
    produces identical memory and identical values in every live non-dropped register! -/
theorem low_zir_iv_sr_bisim_sound (c : SrCandSpec) (body : List BodyOp) (preSt : LoopState)
    (hhyg : SrHygiene c body) (k : Nat) :
    let sO := execOrigLoop c body preSt k
    let sR := execSrLoop c body preSt k
    sO.mem = sR.mem ∧ (∀ r, r ≠ c.targetReg → r ≠ c.accReg → sO.regs r = sR.regs r) := by
  have hsim : SimRel c preSt.regs (execOrigLoop c body preSt k) (execSrLoop c body preSt k) := by
    induction k with
    | zero => exact simRel_entry c preSt
    | succ n ih => exact simRel_step c body preSt.regs _ _ hhyg ih
  exact ⟨hsim.mem_eq, hsim.regs_eq⟩

/-! ### Pass-Level Fail-Closed Safety Guards (`ir_opt_iv_sr.zed`) -/

/-- Candidate eligibility predicate mirroring `ir_opt_iv_sr.zed` (`optimize_iv_sr_fn`, `collect_cands`):
    - Function must NOT be `@cryptosafe`
    - Instruction must NOT be secret-tainted (`isSecret = false`)
    - Active candidate count must be `< 4` (`SK[#max_iv] = 4`)
    - For fused `aff` (`base + iv * stride`), the inner `mul` must have unique use (`mulUseCount = 1`). -/
def isCandEligible (fnCryptosafe : Bool) (c : SrCandSpec) (curCount mulUseCount : Nat) : Bool :=
  (!fnCryptosafe) && (!c.isSecret) && decide (curCount < 4) &&
    (match c.kind with | .aff => decide (mulUseCount == 1) | _ => true)

/-- **Guard 1**: `@cryptosafe` functions never admit any SR candidate (`ir_opt_iv_sr.zed` line 438). -/
theorem cryptosafe_skip_preserves_ir (c : SrCandSpec) (curCount mulUseCount : Nat) :
    isCandEligible true c curCount mulUseCount = false := by
  simp [isCandEligible]

/-- **Guard 2**: Secret-tainted instructions (`secret != 0`) are never selected (`ir_opt_iv_sr.zed` line 235). -/
theorem secret_inst_not_eligible (fnCrypto : Bool) (c : SrCandSpec) (curCount mulUseCount : Nat)
    (hsec : c.isSecret = true) :
    isCandEligible fnCrypto c curCount mulUseCount = false := by
  simp [isCandEligible, hsec]

/-- **Guard 3**: Candidate count never exceeds `SK[#max_iv] = 4` (`ir_opt_iv_sr.zed` line 232). -/
theorem max_iv_cap_preserved (fnCrypto : Bool) (c : SrCandSpec) (curCount mulUseCount : Nat)
    (hcap : 4 ≤ curCount) :
    isCandEligible fnCrypto c curCount mulUseCount = false := by
  have hlt : ¬(curCount < 4) := by omega
  simp [isCandEligible, hlt]

/-- **Guard 4**: Fused `aff` (`base + iv * stride`) eligibility guarantees `mulUseCount = 1`,
    justifying dropping the inner `mul` instruction (`find_unique_add`, `ir_opt_iv_sr.zed` line 226). -/
theorem unique_mul_use_drop_sound (fnCrypto : Bool) (c : SrCandSpec) (curCount mulUseCount : Nat)
    (hk : c.kind = .aff)
    (helig : isCandEligible fnCrypto c curCount mulUseCount = true) :
    mulUseCount = 1 := by
  simp only [isCandEligible, hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at helig
  exact helig.2

/-! ============================================================================
    Part 5: Explicit Fail-Closed Negative-Control Counterexamples (`¬ ...`)
    ============================================================================ -/

/-- **Negative Control 1 (Non-Invariant Stride)**:
    If `stride` is mutated from `4` to `8` inside the loop body on iteration 1,
    the strength-reduced recurrence `acc' = acc + step * stride0` diverges from
    `base + (iv0 + 1 * step) * stride1`. -/
theorem neg_non_invariant_stride_diverges :
    ¬ (∀ (base iv0 step stride0 stride1 : Int64),
        srAccI64 base iv0 step stride0 1 = base + ivValI64 iv0 step 1 * stride1) := by
  intro h
  have hbad := h 0 0 1 4 8
  revert hbad
  decide

/-- **Negative Control 2 (Non-Invariant Base)**:
    If `base` is mutated from `100` to `200` inside the loop body on iteration 1,
    the strength-reduced recurrence diverges from `base1 + iv(1) * stride`. -/
theorem neg_non_invariant_base_diverges :
    ¬ (∀ (base0 base1 iv0 step stride : Int64),
        srAccI64 base0 iv0 step stride 1 = base1 + ivValI64 iv0 step 1 * stride) := by
  intro h
  have hbad := h 100 200 0 1 8
  revert hbad
  decide

/-- **Negative Control 3 (Signed Overflow Breaks Exact `Int` Equality)**:
    Without `NoSignedOverflow`, `Int64` wrapping causes `(srAccI64 ... 1).toInt` to
    disagree with the mathematical `Int` value `base + (iv0 + 1 * step) * stride`. -/
theorem neg_signed_overflow_breaks_math_eq :
    ¬ (∀ (base iv0 step stride : Int),
        (srAccI64 (Int64.ofInt base) (Int64.ofInt iv0) (Int64.ofInt step) (Int64.ofInt stride) 1).toInt =
          base + (iv0 + (1 : Int) * step) * stride) := by
  intro h
  have hbad := h (2 ^ 63 - 1) 0 1 1
  revert hbad
  decide

/-- **Negative Control 4 (Unsigned Overflow Breaks Bounds Comparison / LFTR)**:
    Without `nuw`, `iv < limit` does NOT imply `base + iv * stride < base + limit * stride`
    in `UInt64` (witness: `base = 2^64 - 8, iv = 0, limit = 1, stride = 8`). -/
theorem neg_unsigned_overflow_breaks_bounds_cmp :
    ¬ (∀ (base iv limit stride : Nat), 0 < stride →
        ((UInt64.ofNat iv < UInt64.ofNat limit) ↔
          (UInt64.ofNat base + UInt64.ofNat iv * UInt64.ofNat stride <
           UInt64.ofNat base + UInt64.ofNat limit * UInt64.ofNat stride))) := by
  intro h
  have hbad := (h (2 ^ 64 - 8) 0 1 8 (by decide)).mp (by decide)
  revert hbad
  decide

/-- **Negative Control 5 (Signed Overflow Breaks Signed LFTR)**:
    Without `nsw`, even with `stride = 8 > 0`, `iv < limit` does NOT imply
    `base + iv * stride < base + limit * stride` in `Int64`. -/
theorem neg_signed_overflow_breaks_lftr_cmp :
    ¬ (∀ (base iv limit stride : Int), 0 < stride →
        ((Int64.ofInt iv < Int64.ofInt limit) ↔
          (Int64.ofInt base + Int64.ofInt iv * Int64.ofInt stride <
           Int64.ofInt base + Int64.ofInt limit * Int64.ofInt stride))) := by
  intro h
  have hbad := (h (2 ^ 63 - 4) 0 1 8 (by decide)).mp (by decide)
  revert hbad
  decide

/-- **Negative Control 6 (Zero Stride Breaks LFTR)**:
    When `stride = 0`, `iv < limit` holds (`0 < 1`) but `base + iv * 0 < base + limit * 0` is false. -/
theorem neg_zero_stride_breaks_lftr_cmp :
    ¬ (∀ (base iv limit : Int),
        ((Int64.ofInt iv < Int64.ofInt limit) ↔
          (Int64.ofInt base + Int64.ofInt iv * (0 : Int64) <
           Int64.ofInt base + Int64.ofInt limit * (0 : Int64)))) := by
  intro h
  have hbad := (h 16 0 1).mp (by decide)
  revert hbad
  decide

/-- **Negative Control 7 (Negative Stride Breaks Unflipped LFTR)**:
    When `stride = -8 < 0`, keeping `<` instead of reversing to `>` fails (`0 < 1` yet `100 < 92` is false). -/
theorem neg_negative_stride_breaks_unflipped_lftr :
    ¬ (∀ (base iv limit stride : Int), stride ≠ 0 →
        ((Int64.ofInt iv < Int64.ofInt limit) ↔
          (Int64.ofInt base + Int64.ofInt iv * Int64.ofInt stride <
           Int64.ofInt base + Int64.ofInt limit * Int64.ofInt stride))) := by
  intro h
  have hbad := (h 100 0 1 (-8) (by decide)).mp (by decide)
  revert hbad
  decide

/-- **Negative Control 8 (`shl 3` Overflow Breaks Mathematical `x * 8`)**:
    Without `-2^60 ≤ x < 2^60`, `(Int64.ofInt x <<< 3).toInt` wraps negative at `x = 2^60`. -/
theorem neg_shl3_overflow_breaks_math_mul8 :
    ¬ (∀ (x : Int), InI64Range x → (Int64.ofInt x <<< (3 : Int64)).toInt = x * 8) := by
  intro h
  have hbad := h (2 ^ 60) ⟨by omega, by omega⟩
  revert hbad
  decide

/-- **Negative Control 9 (Non-Unique `mul` Use Prevents Fused Drop)**:
    An `aff` candidate whose inner `mul` has `mulUseCount = 2` is rejected by `isCandEligible`. -/
theorem neg_non_unique_mul_use_breaks_drop :
    let c : SrCandSpec :=
      { kind := .aff, ivReg := 0, strideReg := 1, baseReg := 2,
        targetReg := 3, accReg := 4, stepConst := 1, isSecret := false }
    isCandEligible false c 0 2 = false := by
  decide

/-- **Negative Control 10 (`@cryptosafe` & `secret` Rejected)**:
    Both `@cryptosafe` functions and secret-tainted instructions are rejected by `isCandEligible`. -/
theorem neg_cryptosafe_and_secret_rejected :
    let cPub : SrCandSpec :=
      { kind := .mul, ivReg := 0, strideReg := 1, baseReg := 2,
        targetReg := 3, accReg := 4, stepConst := 1, isSecret := false }
    let cSec : SrCandSpec := { cPub with isSecret := true }
    isCandEligible true cPub 0 1 = false ∧ isCandEligible false cSec 0 1 = false := by
  decide

/-! ============================================================================
    Part 6: Zero-Trust Axiom Audits
    ============================================================================ -/

/--
info: 'ZedVerify.IvStrengthReduceSound.srAccI64_eq_direct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReduceSound.srAccI64_eq_direct

/--
info: 'ZedVerify.IvStrengthReduceSound.srAccU64_eq_direct' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReduceSound.srAccU64_eq_direct

/--
info: 'ZedVerify.IvStrengthReduceSound.srAccU64_toNat_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReduceSound.srAccU64_toNat_exact

/--
info: 'ZedVerify.IvStrengthReduceSound.srAccI64_toInt_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReduceSound.srAccI64_toInt_exact

/--
info: 'ZedVerify.IvStrengthReduceSound.u64_slice_bounds_preserved' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReduceSound.u64_slice_bounds_preserved

/--
info: 'ZedVerify.IvStrengthReduceSound.i64_offset_single_cmp_bounds_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReduceSound.i64_offset_single_cmp_bounds_iff

/--
info: 'ZedVerify.IvStrengthReduceSound.low_zir_iv_sr_bisim_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReduceSound.low_zir_iv_sr_bisim_sound

/--
info: 'ZedVerify.IvStrengthReduceSound.neg_non_invariant_stride_diverges' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReduceSound.neg_non_invariant_stride_diverges

/--
info: 'ZedVerify.IvStrengthReduceSound.neg_signed_overflow_breaks_lftr_cmp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IvStrengthReduceSound.neg_signed_overflow_breaks_lftr_cmp

end ZedVerify.IvStrengthReduceSound
