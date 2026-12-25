/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  4-Lane SIMD Mandelbrot Escape-Time Loop Vectorization (`vcmppd` + `vmovmskpd`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Mandelbrot4LaneSimdSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) formally proving that 4-lane AVX2
  escape-time loop vectorization using `vcmppd` (ordered `<=`), sticky `vandpd`
  active-lane latching, `vmovmskpd` all-lanes-inactive termination, masked
  `vpsubq`/`vpaddq` iteration counters, and optional `vblendvpd` lane freezing
  is bit-for-bit equivalent to 4 independent scalar IEEE-754 executions:

    Part 1 — Exact IEEE-754 binary64 Bit-Pattern Model, 256-bit `Ymm`, & AVX2 Mask Ops
      - `ymm_ext`, `maskOfBool_msb`, `maskOfBool_and`
      - `vmovmskpd_getLsbD`, `vmovmskpd_eq_zero_iff`, `vmovmskpd_ne_zero_iff`
      - `vmovmskpd_all_ones_iff`, `vmovmskpd_maskVec_eq_zero_iff`
      - `vandpd_vcmppd_msb`, `vblendvpd_lane`
      - `vpsubq_maskOfBool_eq_inc`, `vpaddq_vandpd_one_eq_inc`
      - `vpsubq_eq_vpaddq_masked_one`

    Part 2 — General Escape-Time Kernel & Concrete Strict IEEE-754 Mandelbrot Kernel
      - `EscapeKernel`, `mandelbrotKernel`, `mandelbrotKernelAdd2`
      - `mandelbrotAvx2InBound`, `mandelbrotAvx2StepZr`, `mandelbrotAvx2StepZi`
      - `mandelbrotAvx2_inBound_lane`, `mandelbrotAvx2_stepZr_lane`, `mandelbrotAvx2_stepZi_lane`

    Part 3 — Operational Semantics, Main Soundness & Exact Termination Theorems
      - `scalarEscapeRun`, `scalarEscapeRun_iters_le_maxIter`, `scalarEscapeRun_escaped_iff_iters_lt`
      - `simd4Latched` (unfrozen-state sticky-mask AVX2 loop with `vcmppd` + `vandpd` + `vmovmskpd` + `vpsubq`)
      - `simd4Latched_iter_eq_four_scalar` (MAIN THEOREM 1: exact per-lane iteration count equivalence)
      - `simd4Latched_iters64_eq_four_scalar` (MAIN THEOREM 2: hardware `vpsubq` 64-bit counter equivalence)
      - `simd4Latched_escaped_eq_four_scalar` (MAIN THEOREM 3: exact per-lane escape flag equivalence)
      - `simd4Latched_steps_eq_max_scalar_iters` (MAIN THEOREM 4: exact loop body step count = max of 4 scalar iters)
      - `simd4Latched_checks_eq_min_maxIter` (MAIN THEOREM 5: exact `vcmppd`+`vmovmskpd` check count)
      - `simd4Frozen` (frozen-state AVX2 loop adding `vblendvpd` lane freezing)
      - `simd4Frozen_full_state_eq_four_scalar` (MAIN THEOREM 6: full bit-exact state equivalence including final `zr, zi`)
      - `mandelbrot4LaneLatched_eq_four_scalar`, `mandelbrot4LaneFrozen_eq_four_scalar`

    Part 4 — Scanline Vectorization with Scalar Epilogue (`N = 4*q + r` pixels)
      - `mandelbrotScanlineScalar`, `mandelbrotScanlineSimd4`
      - `mandelbrotScanlineSimd4_eq_scalar` (exact equivalence for arbitrary scanline width `N`)

    Part 5 — Exact Concrete IEEE-754 binary64 Evaluator & Negative Counterexample Theorems
      - `concreteIeeeAlu` (exact binary64 RNE normal/zero/Inf/NaN arithmetic + ordered/unordered compares)
      - `neg_ctrl_missing_active_latch_reentry_diverges` (omitting `vandpd` latch causes re-entry & overcount)
      - `neg_ctrl_vcmppd_gt_vs_le_nan_diverges` (ordered `>` instead of `<=` fails to escape on `NaN`)
      - `neg_ctrl_any_lane_early_exit_truncates` (exiting on `vmovmskpd != 0xF` truncates slower lanes)
      - `neg_ctrl_unfrozen_state_corrupts_final_z` (omitting `vblendvpd` corrupts smooth-coloring final `zr, zi`)
      - `neg_ctrl_unmasked_counter_overcounts` (unmasked counter increment overcounts early-escaping lanes)
      - `neg_ctrl_counter_overflow_wrap_breaks_nat_eq` (`maxIter < 2^64` side condition is necessary)
      - `neg_ctrl_fma_contraction_flips_mandelbrot_escape` (exact binary64 witness where FMA flips `r2 <= 4.0`)

    Part 6 — Executable Kernel-Checked Witnesses (`decide`) & Zero-Trust Axiom Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Mandelbrot4LaneSimdSound.lean
-/

namespace ZedVerify.Mandelbrot4LaneSimdSound

/-! ============================================================================
    Part 1: Exact IEEE-754 binary64 Bit-Pattern Model, 256-bit `Ymm`, & AVX2 Ops
    ============================================================================ -/

/-- Exact 64-bit IEEE-754 binary64 bit pattern (sign, exponent, significand,
    including `-0.0`, subnormals, `±∞`, and quiet/signaling NaN payloads). -/
abbrev F64Bits := BitVec 64

/-- 4-lane AVX2 lane index (`0, 1, 2, 3`). -/
abbrev Lane := Fin 4

/-- 256-bit AVX2 `ymm` register holding 4 exact 64-bit lanes. -/
abbrev Ymm := Lane → F64Bits

/-- 4-bit integer mask produced by `vmovmskpd`. -/
abbrev Mask4 := BitVec 4

/-- Canonical 64-bit all-ones lane mask (`0xFFFFFFFFFFFFFFFF`, `-1` in two's complement). -/
def allOnes64 : F64Bits := BitVec.allOnes 64

/-- Canonical 64-bit all-zeros lane mask (`0x0000000000000000`). -/
def allZeros64 : F64Bits := 0#64

/-- Canonical IEEE-754 binary64 constants. -/
def f64PosZero : F64Bits := 0x0000000000000000#64
def f64One     : F64Bits := 0x3FF0000000000000#64
def f64Two     : F64Bits := 0x4000000000000000#64
def f64Three   : F64Bits := 0x4008000000000000#64
def f64Four    : F64Bits := 0x4010000000000000#64
def f64Neg1p5  : F64Bits := 0xBFF8000000000000#64
def f64Neg3    : F64Bits := 0xC008000000000000#64
def f64PosInf  : F64Bits := 0x7FF0000000000000#64
def f64NegInf  : F64Bits := 0xFFF0000000000000#64
def f64QNaN    : F64Bits := 0x7FF8000000000000#64

/-- Convert a Boolean comparison result into a 64-bit AVX2 `vcmppd` lane mask. -/
def maskOfBool (b : Bool) : F64Bits :=
  if b then allOnes64 else allZeros64

/-- Predicate stating a 64-bit word is a canonical `vcmppd` mask (`allOnes64` or `allZeros64`). -/
def IsMaskWord (w : F64Bits) : Prop :=
  w = allOnes64 ∨ w = allZeros64

/-- Predicate stating every lane of a `Ymm` register is a canonical `vcmppd` mask. -/
def IsMaskVec (v : Ymm) : Prop :=
  ∀ k : Lane, IsMaskWord (v k)

/-- Abstract strict IEEE-754 binary64 scalar ALU (no FMA contraction). -/
structure F64Alu where
  fadd   : F64Bits → F64Bits → F64Bits
  fsub   : F64Bits → F64Bits → F64Bits
  fmul   : F64Bits → F64Bits → F64Bits
  /-- Ordered `<=` (`CMP_LE_OQ`): returns `false` if either operand is `NaN`. -/
  fcmpLE : F64Bits → F64Bits → Bool
  /-- Ordered `>` (`CMP_GT_OQ`): returns `false` if either operand is `NaN`. -/
  fcmpGT : F64Bits → F64Bits → Bool

/-- `vbroadcastsd`: broadcast one 64-bit scalar to all 4 lanes. -/
def vbroadcastsd (x : F64Bits) : Ymm := fun _ => x

/-- `vaddpd`: lane-wise strict IEEE-754 binary64 addition. -/
def vaddpd (alu : F64Alu) (a b : Ymm) : Ymm := fun k => alu.fadd (a k) (b k)

/-- `vsubpd`: lane-wise strict IEEE-754 binary64 subtraction. -/
def vsubpd (alu : F64Alu) (a b : Ymm) : Ymm := fun k => alu.fsub (a k) (b k)

/-- `vmulpd`: lane-wise strict IEEE-754 binary64 multiplication. -/
def vmulpd (alu : F64Alu) (a b : Ymm) : Ymm := fun k => alu.fmul (a k) (b k)

/-- `vcmppd` with `CMP_LE_OQ` (`imm8 = 0x12`): lane-wise ordered `<=` producing 64-bit masks. -/
def vcmppd_le_oq (alu : F64Alu) (a b : Ymm) : Ymm :=
  fun k => maskOfBool (alu.fcmpLE (a k) (b k))

/-- `vcmppd` with `CMP_GT_OQ` (`imm8 = 0x1E`): lane-wise ordered `>` producing 64-bit masks. -/
def vcmppd_gt_oq (alu : F64Alu) (a b : Ymm) : Ymm :=
  fun k => maskOfBool (alu.fcmpGT (a k) (b k))

/-- `vandpd`: 256-bit bitwise AND across all 4 64-bit lanes. -/
def vandpd (a b : Ymm) : Ymm := fun k => a k &&& b k

/-- `vblendvpd dst, src1, src2, mask`: lane-wise select `src2` if MSB of `mask` is 1, else `src1`. -/
def vblendvpd (src1 src2 mask : Ymm) : Ymm :=
  fun k => if (mask k).msb then src2 k else src1 k

/-- `vmovmskpd`: extract MSB (bit 63) of each of the 4 64-bit lanes into a 4-bit integer mask
    (bit `k` is `1` iff bit 63 of lane `k` is `1`). -/
def vmovmskpd (v : Ymm) : Mask4 :=
  BitVec.ofNat 4
    ((if (v 0).msb then 1 else 0) +
     (if (v 1).msb then 2 else 0) +
     (if (v 2).msb then 4 else 0) +
     (if (v 3).msb then 8 else 0))

/-- `vpsubq`: 4-lane 64-bit two's-complement integer subtraction (`iter - (-1) = iter + 1`). -/
def vpsubq (a b : Ymm) : Ymm := fun k => a k - b k

/-- `vpaddq`: 4-lane 64-bit two's-complement integer addition. -/
def vpaddq (a b : Ymm) : Ymm := fun k => a k + b k

/-- Pack 4 explicit 64-bit lane values into a `Ymm` register. -/
def ymmOf4 (v0 v1 v2 v3 : F64Bits) : Ymm
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3

theorem ymm_ext {a b : Ymm} (h : ∀ k : Lane, a k = b k) : a = b :=
  funext h

theorem allOnes64_msb : allOnes64.msb = true := by decide

theorem allZeros64_msb : allZeros64.msb = false := by decide

theorem maskOfBool_msb (b : Bool) : (maskOfBool b).msb = b := by
  cases b <;> decide

theorem maskOfBool_and (a b : Bool) :
    maskOfBool a &&& maskOfBool b = maskOfBool (a && b) := by
  cases a <;> cases b <;> decide

theorem isMaskWord_maskOfBool (b : Bool) : IsMaskWord (maskOfBool b) := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem isMaskWord_eq_maskOfBool {w : F64Bits} (hw : IsMaskWord w) :
    w = maskOfBool w.msb := by
  rcases hw with rfl | rfl <;> decide

theorem isMaskWord_and {a b : F64Bits} (ha : IsMaskWord a) (hb : IsMaskWord b) :
    IsMaskWord (a &&& b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)

theorem isMaskWord_and_msb {a b : F64Bits} (ha : IsMaskWord a) (hb : IsMaskWord b) :
    (a &&& b).msb = (a.msb && b.msb) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem isMaskVec_allOnes : IsMaskVec (vbroadcastsd allOnes64) :=
  fun _ => Or.inl rfl

theorem isMaskVec_vcmppd_le_oq (alu : F64Alu) (a b : Ymm) :
    IsMaskVec (vcmppd_le_oq alu a b) :=
  fun k => isMaskWord_maskOfBool (alu.fcmpLE (a k) (b k))

theorem isMaskVec_vandpd {a b : Ymm} (ha : IsMaskVec a) (hb : IsMaskVec b) :
    IsMaskVec (vandpd a b) :=
  fun k => isMaskWord_and (ha k) (hb k)

theorem vmovmskpd_getLsbD (v : Ymm) (k : Lane) :
    (vmovmskpd v).getLsbD k.val = (v k).msb := by
  rcases k with ⟨i, hi⟩
  unfold vmovmskpd
  cases h0 : (v 0).msb <;>
  cases h1 : (v 1).msb <;>
  cases h2 : (v 2).msb <;>
  cases h3 : (v 3).msb <;>
  (match i, hi with
   | 0, _ => change (BitVec.ofNat 4 _).getLsbD 0 = (v 0).msb; rw [h0]; decide
   | 1, _ => change (BitVec.ofNat 4 _).getLsbD 1 = (v 1).msb; rw [h1]; decide
   | 2, _ => change (BitVec.ofNat 4 _).getLsbD 2 = (v 2).msb; rw [h2]; decide
   | 3, _ => change (BitVec.ofNat 4 _).getLsbD 3 = (v 3).msb; rw [h3]; decide)

theorem vmovmskpd_eq_zero_iff (v : Ymm) :
    vmovmskpd v = 0#4 ↔ ∀ k : Lane, (v k).msb = false := by
  constructor
  · intro h k
    have hbit := congrArg (fun m => m.getLsbD k.val) h
    rw [vmovmskpd_getLsbD] at hbit
    simpa using hbit
  · intro h
    unfold vmovmskpd
    rw [h 0, h 1, h 2, h 3]
    decide

theorem vmovmskpd_ne_zero_iff (v : Ymm) :
    vmovmskpd v ≠ 0#4 ↔ ∃ k : Lane, (v k).msb = true := by
  constructor
  · intro hne
    by_cases h0 : (v ⟨0, by decide⟩).msb = true
    · exact ⟨⟨0, by decide⟩, h0⟩
    · by_cases h1 : (v ⟨1, by decide⟩).msb = true
      · exact ⟨⟨1, by decide⟩, h1⟩
      · by_cases h2 : (v ⟨2, by decide⟩).msb = true
        · exact ⟨⟨2, by decide⟩, h2⟩
        · by_cases h3 : (v ⟨3, by decide⟩).msb = true
          · exact ⟨⟨3, by decide⟩, h3⟩
          · exfalso
            apply hne
            rw [vmovmskpd_eq_zero_iff]
            intro ⟨i, hi⟩
            match i, hi with
            | 0, _ => exact Bool.eq_false_iff.mpr h0
            | 1, _ => exact Bool.eq_false_iff.mpr h1
            | 2, _ => exact Bool.eq_false_iff.mpr h2
            | 3, _ => exact Bool.eq_false_iff.mpr h3
  · rintro ⟨k, hk⟩ hzero
    have hfalse := (vmovmskpd_eq_zero_iff v).mp hzero k
    rw [hk] at hfalse
    cases hfalse

theorem vmovmskpd_all_ones_iff (v : Ymm) :
    vmovmskpd v = 15#4 ↔ ∀ k : Lane, (v k).msb = true := by
  constructor
  · intro h k
    have hbit := congrArg (fun m => m.getLsbD k.val) h
    rw [vmovmskpd_getLsbD] at hbit
    rcases k with ⟨i, hi⟩
    match i, hi with
    | 0, _ => simpa using hbit
    | 1, _ => simpa using hbit
    | 2, _ => simpa using hbit
    | 3, _ => simpa using hbit
  · intro h
    unfold vmovmskpd
    rw [h 0, h 1, h 2, h 3]
    decide

theorem vmovmskpd_maskVec_eq_zero_iff {v : Ymm} (hv : IsMaskVec v) :
    vmovmskpd v = 0#4 ↔ ∀ k : Lane, v k = allZeros64 := by
  rw [vmovmskpd_eq_zero_iff]
  constructor
  · intro h k
    rcases hv k with h1 | h0
    · have hm := h k
      rw [h1, allOnes64_msb] at hm
      cases hm
    · exact h0
  · intro h k
    rw [h k]
    exact allZeros64_msb

theorem vandpd_vcmppd_msb {active : Ymm} (ha : IsMaskVec active)
    (alu : F64Alu) (a b : Ymm) (k : Lane) :
    (vandpd active (vcmppd_le_oq alu a b) k).msb =
      ((active k).msb && alu.fcmpLE (a k) (b k)) := by
  have h1 := isMaskWord_and_msb (ha k) (isMaskWord_maskOfBool (alu.fcmpLE (a k) (b k)))
  simp [vandpd, vcmppd_le_oq, h1, maskOfBool_msb]

theorem vblendvpd_lane (src1 src2 mask : Ymm) (k : Lane) :
    vblendvpd src1 src2 mask k = if (mask k).msb then src2 k else src1 k := rfl

/-- Exact 64-bit two's-complement AVX2 counter increment: subtracting `allOnes64` (`-1`)
    adds `+1`, while subtracting `allZeros64` (`0`) leaves the counter unchanged. -/
theorem vpsubq_maskOfBool_eq_inc (cnt : F64Bits) (b : Bool) :
    cnt - maskOfBool b = if b then cnt + 1#64 else cnt := by
  cases b
  · simp [maskOfBool, allZeros64]
  · simp only [maskOfBool, allOnes64, ↓reduceIte]
    have hneg : -(BitVec.allOnes 64) = 1#64 := by decide
    rw [BitVec.sub_eq_add_neg, hneg]

/-- Equivalent `vpaddq` + `vandpd` masked `+1` increment identity. -/
theorem vpaddq_vandpd_one_eq_inc (cnt : F64Bits) (b : Bool) :
    cnt + (maskOfBool b &&& 1#64) = if b then cnt + 1#64 else cnt := by
  cases b
  · have hz : allZeros64 &&& 1#64 = 0#64 := by decide
    simp [maskOfBool, hz]
  · have ho : allOnes64 &&& 1#64 = 1#64 := by decide
    simp [maskOfBool, ho]

/-- For any canonical mask vector `m`, `vpsubq cnt m` and `vpaddq cnt (vandpd m 1)` are bit-identical. -/
theorem vpsubq_eq_vpaddq_masked_one (cnt m : Ymm) (hm : IsMaskVec m) :
    vpsubq cnt m = vpaddq cnt (vandpd m (vbroadcastsd 1#64)) := by
  apply ymm_ext
  intro k
  have hmk := isMaskWord_eq_maskOfBool (hm k)
  simp only [vpsubq, vpaddq, vandpd, vbroadcastsd]
  rw [hmk, vpsubq_maskOfBool_eq_inc, vpaddq_vandpd_one_eq_inc]

/-! ============================================================================
    Part 2: General Escape-Time Kernel & Concrete Strict Mandelbrot Kernel
    ============================================================================ -/

/-- A lane-independent escape-time recurrence kernel over exact binary64 bit patterns.
    Captures Mandelbrot (`2*zr*zi` or `zr*zi + zr*zi`), Julia sets, Burning Ship, etc. -/
structure EscapeKernel where
  /-- Escape predicate: `true` means still inside bailout radius (active); `false` means escaped. -/
  inBound : F64Bits → F64Bits → Bool
  /-- Next real coordinate given `(cr, ci, zr, zi)`. -/
  stepZr  : F64Bits → F64Bits → F64Bits → F64Bits → F64Bits
  /-- Next imaginary coordinate given `(cr, ci, zr, zi)`. -/
  stepZi  : F64Bits → F64Bits → F64Bits → F64Bits → F64Bits

/-- Standard strict IEEE-754 Mandelbrot kernel:
    - `inBound`: `(zr * zr) + (zi * zi) <= threshold` (ordered `<=`, so `NaN` escapes)
    - `stepZr`:  `(zr * zr - zi * zi) + cr`
    - `stepZi`:  `((2.0 * zr) * zi) + ci` -/
def mandelbrotKernel (alu : F64Alu) (threshold : F64Bits) : EscapeKernel where
  inBound zr zi := alu.fcmpLE (alu.fadd (alu.fmul zr zr) (alu.fmul zi zi)) threshold
  stepZr cr _ci zr zi := alu.fadd (alu.fsub (alu.fmul zr zr) (alu.fmul zi zi)) cr
  stepZi _cr ci zr zi := alu.fadd (alu.fmul (alu.fmul f64Two zr) zi) ci

/-- Alternative strict IEEE-754 Mandelbrot kernel using `(zr * zi) + (zr * zi) + ci`. -/
def mandelbrotKernelAdd2 (alu : F64Alu) (threshold : F64Bits) : EscapeKernel where
  inBound zr zi := alu.fcmpLE (alu.fadd (alu.fmul zr zr) (alu.fmul zi zi)) threshold
  stepZr cr _ci zr zi := alu.fadd (alu.fsub (alu.fmul zr zr) (alu.fmul zi zi)) cr
  stepZi _cr ci zr zi :=
    let p := alu.fmul zr zi
    alu.fadd (alu.fadd p p) ci

/-- Concrete AVX2 4-lane Mandelbrot `vcmppd` bailout test (`vcmplepd`). -/
def mandelbrotAvx2InBound (alu : F64Alu) (threshold : F64Bits) (zr zi : Ymm) : Ymm :=
  let zr2 := vmulpd alu zr zr
  let zi2 := vmulpd alu zi zi
  let r2  := vaddpd alu zr2 zi2
  vcmppd_le_oq alu r2 (vbroadcastsd threshold)

/-- Concrete AVX2 4-lane Mandelbrot `zr` update (`vmulpd`, `vsubpd`, `vaddpd`). -/
def mandelbrotAvx2StepZr (alu : F64Alu) (cr zr zi : Ymm) : Ymm :=
  let zr2 := vmulpd alu zr zr
  let zi2 := vmulpd alu zi zi
  vaddpd alu (vsubpd alu zr2 zi2) cr

/-- Concrete AVX2 4-lane Mandelbrot `zi` update (`vbroadcastsd 2.0`, `vmulpd`, `vaddpd`). -/
def mandelbrotAvx2StepZi (alu : F64Alu) (ci zr zi : Ymm) : Ymm :=
  let twoZr := vmulpd alu (vbroadcastsd f64Two) zr
  vaddpd alu (vmulpd alu twoZr zi) ci

theorem mandelbrotAvx2_inBound_lane (alu : F64Alu) (threshold : F64Bits)
    (zr zi : Ymm) (k : Lane) :
    mandelbrotAvx2InBound alu threshold zr zi k =
      maskOfBool ((mandelbrotKernel alu threshold).inBound (zr k) (zi k)) := rfl

theorem mandelbrotAvx2_stepZr_lane (alu : F64Alu) (cr ci zr zi : Ymm) (k : Lane) :
    mandelbrotAvx2StepZr alu cr zr zi k =
      (mandelbrotKernel alu f64Four).stepZr (cr k) (ci k) (zr k) (zi k) := rfl

theorem mandelbrotAvx2_stepZi_lane (alu : F64Alu) (cr ci zr zi : Ymm) (k : Lane) :
    mandelbrotAvx2StepZi alu ci zr zi k =
      (mandelbrotKernel alu f64Four).stepZi (cr k) (ci k) (zr k) (zi k) := rfl

/-! ============================================================================
    Part 3: Operational Semantics, Main Soundness & Exact Termination Theorems
    ============================================================================ -/

/-- Result of a single independent scalar escape-time execution. -/
structure ScalarOutcome where
  iters   : Nat
  finalZr : F64Bits
  finalZi : F64Bits
  escaped : Bool
  deriving DecidableEq, Repr

/-- Scalar escape-time loop with remaining iteration budget `n` and accumulator `acc`. -/
def scalarEscapeAux (K : EscapeKernel) (cr ci : F64Bits) :
    Nat → F64Bits → F64Bits → Nat → ScalarOutcome
  | 0, zr, zi, acc =>
      { iters := acc, finalZr := zr, finalZi := zi, escaped := false }
  | n + 1, zr, zi, acc =>
      if K.inBound zr zi then
        scalarEscapeAux K cr ci n (K.stepZr cr ci zr zi) (K.stepZi cr ci zr zi) (acc + 1)
      else
        { iters := acc, finalZr := zr, finalZi := zi, escaped := true }

/-- Top-level independent scalar escape-time run for up to `maxIter` iterations. -/
def scalarEscapeRun (K : EscapeKernel) (maxIter : Nat)
    (cr ci zr0 zi0 : F64Bits) : ScalarOutcome :=
  scalarEscapeAux K cr ci maxIter zr0 zi0 0

theorem scalarEscapeAux_acc (K : EscapeKernel) (cr ci : F64Bits) :
    ∀ (n : Nat) (zr zi : F64Bits) (acc : Nat),
      (scalarEscapeAux K cr ci n zr zi acc).iters =
        acc + (scalarEscapeAux K cr ci n zr zi 0).iters ∧
      (scalarEscapeAux K cr ci n zr zi acc).finalZr =
        (scalarEscapeAux K cr ci n zr zi 0).finalZr ∧
      (scalarEscapeAux K cr ci n zr zi acc).finalZi =
        (scalarEscapeAux K cr ci n zr zi 0).finalZi ∧
      (scalarEscapeAux K cr ci n zr zi acc).escaped =
        (scalarEscapeAux K cr ci n zr zi 0).escaped
  | 0, _, _, acc => by simp [scalarEscapeAux]
  | n + 1, zr, zi, acc => by
      simp only [scalarEscapeAux]
      split
      · have ih1 := scalarEscapeAux_acc K cr ci n (K.stepZr cr ci zr zi) (K.stepZi cr ci zr zi) (acc + 1)
        have ih2 := scalarEscapeAux_acc K cr ci n (K.stepZr cr ci zr zi) (K.stepZi cr ci zr zi) 1
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ih1.1, ih2.1]
          omega
        · rw [ih1.2.1, ih2.2.1]
        · rw [ih1.2.2.1, ih2.2.2.1]
        · rw [ih1.2.2.2, ih2.2.2.2]
      · simp

theorem scalarEscapeAux_iters_le (K : EscapeKernel) (cr ci : F64Bits) :
    ∀ (n : Nat) (zr zi : F64Bits),
      (scalarEscapeAux K cr ci n zr zi 0).iters ≤ n
  | 0, _, _ => by simp [scalarEscapeAux]
  | n + 1, zr, zi => by
      simp only [scalarEscapeAux]
      split
      · rw [(scalarEscapeAux_acc K cr ci n _ _ 1).1]
        have ih := scalarEscapeAux_iters_le K cr ci n (K.stepZr cr ci zr zi) (K.stepZi cr ci zr zi)
        omega
      · simp

theorem scalarEscapeRun_iters_le_maxIter (K : EscapeKernel) (maxIter : Nat)
    (cr ci zr0 zi0 : F64Bits) :
    (scalarEscapeRun K maxIter cr ci zr0 zi0).iters ≤ maxIter :=
  scalarEscapeAux_iters_le K cr ci maxIter zr0 zi0

theorem scalarEscapeAux_escaped_iff_iters_lt (K : EscapeKernel) (cr ci : F64Bits) :
    ∀ (n : Nat) (zr zi : F64Bits),
      (scalarEscapeAux K cr ci n zr zi 0).escaped = true ↔
        (scalarEscapeAux K cr ci n zr zi 0).iters < n
  | 0, _, _ => by simp [scalarEscapeAux]
  | n + 1, zr, zi => by
      simp only [scalarEscapeAux]
      split
      · have hacc := scalarEscapeAux_acc K cr ci n (K.stepZr cr ci zr zi) (K.stepZi cr ci zr zi) 1
        rw [hacc.1, hacc.2.2.2]
        have ih := scalarEscapeAux_escaped_iff_iters_lt K cr ci n
          (K.stepZr cr ci zr zi) (K.stepZi cr ci zr zi)
        constructor
        · intro h
          have hlt := ih.mp h
          omega
        · intro h
          exact ih.mpr (by omega)
      · simp

theorem scalarEscapeRun_escaped_iff_iters_lt (K : EscapeKernel) (maxIter : Nat)
    (cr ci zr0 zi0 : F64Bits) :
    (scalarEscapeRun K maxIter cr ci zr0 zi0).escaped = true ↔
      (scalarEscapeRun K maxIter cr ci zr0 zi0).iters < maxIter :=
  scalarEscapeAux_escaped_iff_iters_lt K cr ci maxIter zr0 zi0

/-- Maximum of a 4-lane `Nat` function. -/
def max4 (f : Lane → Nat) : Nat :=
  max (max (f 0) (f 1))
      (max (f 2) (f 3))

theorem max4_eq_zero_iff (f : Lane → Nat) :
    max4 f = 0 ↔ ∀ k : Lane, f k = 0 := by
  unfold max4
  constructor
  · intro h ⟨i, hi⟩
    match i, hi with
    | 0, _ => change f 0 = 0; omega
    | 1, _ => change f 1 = 0; omega
    | 2, _ => change f 2 = 0; omega
    | 3, _ => change f 3 = 0; omega
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    omega

theorem max4_succ_active (p : Lane → Bool) (a : Lane → Nat)
    (hex : ∃ k : Lane, p k = true) :
    max4 (fun k => if p k then a k + 1 else 0) =
      1 + max4 (fun k => if p k then a k else 0) := by
  unfold max4
  rcases hex with ⟨⟨idx, hidx⟩, hpk⟩
  cases hp0 : p 0 <;>
  cases hp1 : p 1 <;>
  cases hp2 : p 2 <;>
  cases hp3 : p 3
  · exfalso
    match idx, hidx with
    | 0, _ => change p 0 = true at hpk; rw [hp0] at hpk; cases hpk
    | 1, _ => change p 1 = true at hpk; rw [hp1] at hpk; cases hpk
    | 2, _ => change p 2 = true at hpk; rw [hp2] at hpk; cases hpk
    | 3, _ => change p 3 = true at hpk; rw [hp3] at hpk; cases hpk
  all_goals (simp only [hp0, hp1, hp2, hp3, Bool.false_eq_true, ↓reduceIte]; omega)

/-- Outcome of a 4-lane AVX2 escape-time loop execution. -/
structure Simd4Outcome where
  /-- Exact `Nat` per-lane iteration counts. -/
  iters   : Lane → Nat
  /-- Hardware 64-bit counter vector updated via `vpsubq` (`iter -= activeMask`). -/
  iters64 : Ymm
  /-- Final 4-lane `zr` register. -/
  finalZr : Ymm
  /-- Final 4-lane `zi` register. -/
  finalZi : Ymm
  /-- Final 4-lane active mask (`allOnes64` iff lane survived all `maxIter` steps). -/
  active  : Ymm
  /-- Total number of loop body iterations executed before `vmovmskpd == 0` or `maxIter`. -/
  steps   : Nat
  /-- Total number of `vcmppd` + `vmovmskpd` condition evaluations executed. -/
  checks  : Nat

/-- Variant A: Unfrozen-state latched 4-lane SIMD escape-time loop (`vcmppd` + `vandpd`
    + `vmovmskpd` early exit + `vpsubq` masked counter). -/
def simd4LatchedAux (K : EscapeKernel) (cr ci : Ymm) :
    Nat → Ymm → Ymm → Ymm → (Lane → Nat) → Ymm → Nat → Nat → Simd4Outcome
  | 0, zr, zi, active, iters, iters64, steps, checks =>
      { iters, iters64, finalZr := zr, finalZi := zi, active, steps, checks }
  | n + 1, zr, zi, active, iters, iters64, steps, checks =>
      let inBound : Ymm := fun k => maskOfBool (K.inBound (zr k) (zi k))
      let active' : Ymm := vandpd active inBound
      if vmovmskpd active' == 0#4 then
        { iters, iters64, finalZr := zr, finalZi := zi, active := active',
          steps, checks := checks + 1 }
      else
        let iters'   : Lane → Nat := fun k => if (active' k).msb then iters k + 1 else iters k
        let iters64' : Ymm := vpsubq iters64 active'
        let zr'      : Ymm := fun k => K.stepZr (cr k) (ci k) (zr k) (zi k)
        let zi'      : Ymm := fun k => K.stepZi (cr k) (ci k) (zr k) (zi k)
        simd4LatchedAux K cr ci n zr' zi' active' iters' iters64' (steps + 1) (checks + 1)

/-- Top-level Variant A 4-lane SIMD escape-time execution. -/
def simd4Latched (K : EscapeKernel) (maxIter : Nat) (cr ci zr0 zi0 : Ymm) : Simd4Outcome :=
  simd4LatchedAux K cr ci maxIter zr0 zi0
    (vbroadcastsd allOnes64) (fun _ => 0) (vbroadcastsd 0#64) 0 0

/-- Variant B: Frozen-state latched 4-lane SIMD escape-time loop (adds `vblendvpd`
    to freeze `(zr, zi)` of escaped lanes, preserving exact final state for smooth coloring). -/
def simd4FrozenAux (K : EscapeKernel) (cr ci : Ymm) :
    Nat → Ymm → Ymm → Ymm → (Lane → Nat) → Ymm → Nat → Nat → Simd4Outcome
  | 0, zr, zi, active, iters, iters64, steps, checks =>
      { iters, iters64, finalZr := zr, finalZi := zi, active, steps, checks }
  | n + 1, zr, zi, active, iters, iters64, steps, checks =>
      let inBound : Ymm := fun k => maskOfBool (K.inBound (zr k) (zi k))
      let active' : Ymm := vandpd active inBound
      if vmovmskpd active' == 0#4 then
        { iters, iters64, finalZr := zr, finalZi := zi, active := active',
          steps, checks := checks + 1 }
      else
        let iters'   : Lane → Nat := fun k => if (active' k).msb then iters k + 1 else iters k
        let iters64' : Ymm := vpsubq iters64 active'
        let zrStep   : Ymm := fun k => K.stepZr (cr k) (ci k) (zr k) (zi k)
        let ziStep   : Ymm := fun k => K.stepZi (cr k) (ci k) (zr k) (zi k)
        let zrNext   : Ymm := vblendvpd zr zrStep active'
        let ziNext   : Ymm := vblendvpd zi ziStep active'
        simd4FrozenAux K cr ci n zrNext ziNext active' iters' iters64' (steps + 1) (checks + 1)

/-- Top-level Variant B 4-lane SIMD escape-time execution with `vblendvpd` lane freezing. -/
def simd4Frozen (K : EscapeKernel) (maxIter : Nat) (cr ci zr0 zi0 : Ymm) : Simd4Outcome :=
  simd4FrozenAux K cr ci maxIter zr0 zi0
    (vbroadcastsd allOnes64) (fun _ => 0) (vbroadcastsd 0#64) 0 0

/-- Core lockstep invariant for Variant A (`simd4LatchedAux`):
    - Inactive lanes (`(active k).msb = false`) are permanently frozen in `iters`, `iters64`, and `active`.
    - Active lanes (`(active k).msb = true`) compute the exact same `iters`, `iters64`, and escape flag
      as `scalarEscapeAux`.
    - Total `steps` added equals `max4` of the remaining scalar iterations across active lanes.
    - Total `checks` added equals `min n (max4 rem + 1)`. -/
theorem simd4LatchedAux_sound (K : EscapeKernel) (cr ci : Ymm) :
    ∀ (n : Nat) (zr zi active : Ymm) (iters : Lane → Nat) (iters64 : Ymm)
      (steps checks : Nat),
      IsMaskVec active →
      (∀ k : Lane, iters64 k = BitVec.ofNat 64 (iters k)) →
      let res := simd4LatchedAux K cr ci n zr zi active iters iters64 steps checks
      let rem : Lane → Nat := fun k =>
        if (active k).msb then (scalarEscapeAux K (cr k) (ci k) n (zr k) (zi k) 0).iters else 0
      (IsMaskVec res.active) ∧
      (∀ k : Lane,
        res.iters k = iters k + rem k ∧
        res.iters64 k = BitVec.ofNat 64 (res.iters k) ∧
        (res.active k).msb =
          ((active k).msb && !(scalarEscapeAux K (cr k) (ci k) n (zr k) (zi k) 0).escaped)) ∧
      res.steps = steps + max4 rem ∧
      res.checks = checks + min n (max4 rem + 1)
  | 0, zr, zi, active, iters, iters64, steps, checks, hmask, h64 => by
      refine ⟨hmask, ?_, ?_, ?_⟩
      · intro k
        cases hact : (active k).msb <;> simp [simd4LatchedAux, scalarEscapeAux, hact, h64 k]
      · have hz : max4 (fun k => if (active k).msb then
            (scalarEscapeAux K (cr k) (ci k) 0 (zr k) (zi k) 0).iters else 0) = 0 := by
          rw [max4_eq_zero_iff]
          intro k
          cases (active k).msb <;> simp [scalarEscapeAux]
        simp [simd4LatchedAux, hz]
      · simp [simd4LatchedAux]
  | n + 1, zr, zi, active, iters, iters64, steps, checks, hmask, h64 => by
      dsimp only [simd4LatchedAux]
      let inBound : Ymm := fun k => maskOfBool (K.inBound (zr k) (zi k))
      let active' : Ymm := vandpd active inBound
      have hmaskIn : IsMaskVec inBound := fun k => isMaskWord_maskOfBool _
      have hmask' : IsMaskVec active' := isMaskVec_vandpd hmask hmaskIn
      have hmsb' : ∀ k : Lane, (active' k).msb = ((active k).msb && K.inBound (zr k) (zi k)) := by
        intro k
        have h1 := isMaskWord_and_msb (hmask k) (hmaskIn k)
        simp [active', vandpd, inBound, h1, maskOfBool_msb]
      split
      · rename_i hbeq
        have hzero : vmovmskpd active' = 0#4 := beq_iff_eq.mp hbeq
        have hallFalse : ∀ k : Lane, (active' k).msb = false :=
          (vmovmskpd_eq_zero_iff active').mp hzero
        have hremZero : ∀ k : Lane,
            (if (active k).msb then (scalarEscapeAux K (cr k) (ci k) (n + 1) (zr k) (zi k) 0).iters else 0) = 0 := by
          intro k
          have hf := hallFalse k
          rw [hmsb' k] at hf
          cases hact : (active k).msb
          · rfl
          · rw [hact, Bool.true_and] at hf
            simp [scalarEscapeAux, hf]
        have hmax0 : max4 (fun k =>
            if (active k).msb then (scalarEscapeAux K (cr k) (ci k) (n + 1) (zr k) (zi k) 0).iters else 0) = 0 :=
          (max4_eq_zero_iff _).mpr hremZero
        dsimp only
        refine ⟨hmask', ?_, ?_, ?_⟩
        · intro k
          refine ⟨?_, ?_, ?_⟩
          · rw [hremZero k]; omega
          · exact h64 k
          · have hf := hallFalse k
            change (active' k).msb = _
            rw [hf]
            rw [hmsb' k] at hf
            cases hact : (active k).msb
            · simp
            · rw [hact, Bool.true_and] at hf
              simp [scalarEscapeAux, hf]
        · rw [hmax0]; omega
        · rw [hmax0]; omega
      · rename_i hne_beq
        have hzero : vmovmskpd active' ≠ 0#4 := fun heq => hne_beq (beq_iff_eq.mpr heq)
        let iters' : Lane → Nat := fun k => if (active' k).msb then iters k + 1 else iters k
        let iters64' : Ymm := vpsubq iters64 active'
        let zr' : Ymm := fun k => K.stepZr (cr k) (ci k) (zr k) (zi k)
        let zi' : Ymm := fun k => K.stepZi (cr k) (ci k) (zr k) (zi k)
        have h64' : ∀ k : Lane, iters64' k = BitVec.ofNat 64 (iters' k) := by
          intro k
          have hmk := isMaskWord_eq_maskOfBool (hmask' k)
          dsimp only [iters64', vpsubq, iters']
          rw [hmk, vpsubq_maskOfBool_eq_inc, h64 k, maskOfBool_msb]
          cases (active' k).msb
          · rfl
          · simp [BitVec.ofNat_add]
        have ih := simd4LatchedAux_sound K cr ci n zr' zi' active' iters' iters64'
          (steps + 1) (checks + 1) hmask' h64'
        rcases ih with ⟨ihMask, ihLane, ihSteps, ihChecks⟩
        have hexActive : ∃ k : Lane, (active' k).msb = true :=
          (vmovmskpd_ne_zero_iff active').mp hzero
        have hremEq : ∀ k : Lane,
            (if (active k).msb then (scalarEscapeAux K (cr k) (ci k) (n + 1) (zr k) (zi k) 0).iters else 0) =
            (if (active' k).msb then (scalarEscapeAux K (cr k) (ci k) n (zr' k) (zi' k) 0).iters + 1 else 0) := by
          intro k
          rw [hmsb' k]
          cases hact : (active k).msb
          · simp
          · cases hib : K.inBound (zr k) (zi k)
            · simp [scalarEscapeAux, hib]
            · simp only [Bool.true_and, ↓reduceIte, scalarEscapeAux, hib]
              rw [(scalarEscapeAux_acc K (cr k) (ci k) n (zr' k) (zi' k) 1).1]
              omega
        have hmaxEq :
            max4 (fun k => if (active k).msb then (scalarEscapeAux K (cr k) (ci k) (n + 1) (zr k) (zi k) 0).iters else 0) =
            1 + max4 (fun k => if (active' k).msb then (scalarEscapeAux K (cr k) (ci k) n (zr' k) (zi' k) 0).iters else 0) := by
          have hfun : (fun k => if (active k).msb then (scalarEscapeAux K (cr k) (ci k) (n + 1) (zr k) (zi k) 0).iters else 0) =
              (fun k => if (active' k).msb then (scalarEscapeAux K (cr k) (ci k) n (zr' k) (zi' k) 0).iters + 1 else 0) :=
            funext hremEq
          rw [hfun]
          exact max4_succ_active (fun k => (active' k).msb)
            (fun k => (scalarEscapeAux K (cr k) (ci k) n (zr' k) (zi' k) 0).iters) hexActive
        refine ⟨ihMask, ?_, ?_, ?_⟩
        · intro k
          rcases ihLane k with ⟨hIt, hIt64, hAct⟩
          refine ⟨?_, hIt64, ?_⟩
          · rw [hIt, hremEq k]
            dsimp only [iters']
            cases (active' k).msb <;> simp <;> omega
          · rw [hAct, hmsb' k]
            cases hact : (active k).msb
            · simp
            · cases hib : K.inBound (zr k) (zi k)
              · simp [scalarEscapeAux, hib]
              · simp only [Bool.true_and, scalarEscapeAux, hib, ↓reduceIte]
                rw [(scalarEscapeAux_acc K (cr k) (ci k) n (zr' k) (zi' k) 1).2.2.2]
        · rw [ihSteps, hmaxEq]; omega
        · rw [ihChecks, hmaxEq]; omega

/-- MAIN THEOREM 1: 4-lane latched SIMD escape-time loop produces the exact same
    per-lane iteration count as 4 independent scalar runs. -/
theorem simd4Latched_iter_eq_four_scalar (K : EscapeKernel) (maxIter : Nat)
    (cr ci zr0 zi0 : Ymm) (k : Lane) :
    (simd4Latched K maxIter cr ci zr0 zi0).iters k =
      (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).iters := by
  have h := simd4LatchedAux_sound K cr ci maxIter zr0 zi0
    (vbroadcastsd allOnes64) (fun _ => 0) (vbroadcastsd 0#64) 0 0
    isMaskVec_allOnes (fun _ => rfl)
  have hk := (h.2.1 k).1
  simpa [simd4Latched, scalarEscapeRun, vbroadcastsd, allOnes64_msb] using hk

/-- MAIN THEOREM 2: The hardware 64-bit `vpsubq` counter vector equals `BitVec.ofNat 64`
    of each independent scalar run's iteration count (and exact `Nat` equality whenever `maxIter < 2^64`). -/
theorem simd4Latched_iters64_eq_four_scalar (K : EscapeKernel) (maxIter : Nat)
    (cr ci zr0 zi0 : Ymm) (k : Lane) :
    (simd4Latched K maxIter cr ci zr0 zi0).iters64 k =
      BitVec.ofNat 64 (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).iters := by
  have h := simd4LatchedAux_sound K cr ci maxIter zr0 zi0
    (vbroadcastsd allOnes64) (fun _ => 0) (vbroadcastsd 0#64) 0 0
    isMaskVec_allOnes (fun _ => rfl)
  have hk := (h.2.1 k).2.1
  change (simd4Latched K maxIter cr ci zr0 zi0).iters64 k =
    BitVec.ofNat 64 ((simd4Latched K maxIter cr ci zr0 zi0).iters k) at hk
  rw [hk, simd4Latched_iter_eq_four_scalar]

theorem simd4Latched_iters64_toNat_eq_scalar (K : EscapeKernel) (maxIter : Nat)
    (hbound : maxIter < 2 ^ 64) (cr ci zr0 zi0 : Ymm) (k : Lane) :
    ((simd4Latched K maxIter cr ci zr0 zi0).iters64 k).toNat =
      (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).iters := by
  rw [simd4Latched_iters64_eq_four_scalar, BitVec.toNat_ofNat]
  have hle := scalarEscapeRun_iters_le_maxIter K maxIter (cr k) (ci k) (zr0 k) (zi0 k)
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hbound)

/-- MAIN THEOREM 3: Exact per-lane escape flag equivalence (`active k` is inactive iff scalar escaped). -/
theorem simd4Latched_escaped_eq_four_scalar (K : EscapeKernel) (maxIter : Nat)
    (cr ci zr0 zi0 : Ymm) (k : Lane) :
    !((simd4Latched K maxIter cr ci zr0 zi0).active k).msb =
      (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).escaped := by
  have h := simd4LatchedAux_sound K cr ci maxIter zr0 zi0
    (vbroadcastsd allOnes64) (fun _ => 0) (vbroadcastsd 0#64) 0 0
    isMaskVec_allOnes (fun _ => rfl)
  have hk := (h.2.1 k).2.2
  change ((simd4Latched K maxIter cr ci zr0 zi0).active k).msb =
    ((vbroadcastsd allOnes64 k).msb && !(scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).escaped) at hk
  rw [hk]
  simp [vbroadcastsd, allOnes64_msb]

/-- MAIN THEOREM 4: Exact termination step-count equivalence — the SIMD loop executes
    exactly `max(iter_0, iter_1, iter_2, iter_3)` body iterations. -/
theorem simd4Latched_steps_eq_max_scalar_iters (K : EscapeKernel) (maxIter : Nat)
    (cr ci zr0 zi0 : Ymm) :
    (simd4Latched K maxIter cr ci zr0 zi0).steps =
      max4 (fun k => (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).iters) := by
  have h := simd4LatchedAux_sound K cr ci maxIter zr0 zi0
    (vbroadcastsd allOnes64) (fun _ => 0) (vbroadcastsd 0#64) 0 0
    isMaskVec_allOnes (fun _ => rfl)
  simpa [simd4Latched, scalarEscapeRun, vbroadcastsd, allOnes64_msb] using h.2.2.1

/-- MAIN THEOREM 5: Exact `vcmppd` + `vmovmskpd` check count equivalence —
    `min(maxIter, max(iter_0..3) + 1)` condition evaluations. -/
theorem simd4Latched_checks_eq_min_maxIter (K : EscapeKernel) (maxIter : Nat)
    (cr ci zr0 zi0 : Ymm) :
    (simd4Latched K maxIter cr ci zr0 zi0).checks =
      min maxIter (max4 (fun k => (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).iters) + 1) := by
  have h := simd4LatchedAux_sound K cr ci maxIter zr0 zi0
    (vbroadcastsd allOnes64) (fun _ => 0) (vbroadcastsd 0#64) 0 0
    isMaskVec_allOnes (fun _ => rfl)
  simpa [simd4Latched, scalarEscapeRun, vbroadcastsd, allOnes64_msb] using h.2.2.2

/-- Core lockstep invariant for Variant B (`simd4FrozenAux` with `vblendvpd` lane freezing):
    preserves ALL state including bit-for-bit final `(zr, zi)` for every lane! -/
theorem simd4FrozenAux_sound (K : EscapeKernel) (cr ci : Ymm) :
    ∀ (n : Nat) (zr zi active : Ymm) (iters : Lane → Nat) (iters64 : Ymm)
      (steps checks : Nat),
      IsMaskVec active →
      (∀ k : Lane, iters64 k = BitVec.ofNat 64 (iters k)) →
      let res := simd4FrozenAux K cr ci n zr zi active iters iters64 steps checks
      let rem : Lane → Nat := fun k =>
        if (active k).msb then (scalarEscapeAux K (cr k) (ci k) n (zr k) (zi k) 0).iters else 0
      (IsMaskVec res.active) ∧
      (∀ k : Lane,
        res.iters k = iters k + rem k ∧
        res.iters64 k = BitVec.ofNat 64 (res.iters k) ∧
        res.finalZr k = (if (active k).msb then (scalarEscapeAux K (cr k) (ci k) n (zr k) (zi k) 0).finalZr else zr k) ∧
        res.finalZi k = (if (active k).msb then (scalarEscapeAux K (cr k) (ci k) n (zr k) (zi k) 0).finalZi else zi k) ∧
        (res.active k).msb =
          ((active k).msb && !(scalarEscapeAux K (cr k) (ci k) n (zr k) (zi k) 0).escaped)) ∧
      res.steps = steps + max4 rem ∧
      res.checks = checks + min n (max4 rem + 1)
  | 0, zr, zi, active, iters, iters64, steps, checks, hmask, h64 => by
      refine ⟨hmask, ?_, ?_, ?_⟩
      · intro k
        cases hact : (active k).msb <;> simp [simd4FrozenAux, scalarEscapeAux, hact, h64 k]
      · have hz : max4 (fun k => if (active k).msb then
            (scalarEscapeAux K (cr k) (ci k) 0 (zr k) (zi k) 0).iters else 0) = 0 := by
          rw [max4_eq_zero_iff]
          intro k
          cases (active k).msb <;> simp [scalarEscapeAux]
        simp [simd4FrozenAux, hz]
      · simp [simd4FrozenAux]
  | n + 1, zr, zi, active, iters, iters64, steps, checks, hmask, h64 => by
      dsimp only [simd4FrozenAux]
      let inBound : Ymm := fun k => maskOfBool (K.inBound (zr k) (zi k))
      let active' : Ymm := vandpd active inBound
      have hmaskIn : IsMaskVec inBound := fun k => isMaskWord_maskOfBool _
      have hmask' : IsMaskVec active' := isMaskVec_vandpd hmask hmaskIn
      have hmsb' : ∀ k : Lane, (active' k).msb = ((active k).msb && K.inBound (zr k) (zi k)) := by
        intro k
        have h1 := isMaskWord_and_msb (hmask k) (hmaskIn k)
        simp [active', vandpd, inBound, h1, maskOfBool_msb]
      split
      · rename_i hbeq
        have hzero : vmovmskpd active' = 0#4 := beq_iff_eq.mp hbeq
        have hallFalse : ∀ k : Lane, (active' k).msb = false :=
          (vmovmskpd_eq_zero_iff active').mp hzero
        have hremZero : ∀ k : Lane,
            (if (active k).msb then (scalarEscapeAux K (cr k) (ci k) (n + 1) (zr k) (zi k) 0).iters else 0) = 0 := by
          intro k
          have hf := hallFalse k
          rw [hmsb' k] at hf
          cases hact : (active k).msb
          · rfl
          · rw [hact, Bool.true_and] at hf
            simp [scalarEscapeAux, hf]
        have hmax0 : max4 (fun k =>
            if (active k).msb then (scalarEscapeAux K (cr k) (ci k) (n + 1) (zr k) (zi k) 0).iters else 0) = 0 :=
          (max4_eq_zero_iff _).mpr hremZero
        dsimp only
        refine ⟨hmask', ?_, ?_, ?_⟩
        · intro k
          have hf := hallFalse k
          rw [hmsb' k] at hf
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hremZero k]; omega
          · exact h64 k
          · cases hact : (active k).msb
            · simp
            · rw [hact, Bool.true_and] at hf; simp [scalarEscapeAux, hf]
          · cases hact : (active k).msb
            · simp
            · rw [hact, Bool.true_and] at hf; simp [scalarEscapeAux, hf]
          · change (active' k).msb = _
            rw [hallFalse k]
            cases hact : (active k).msb
            · simp
            · rw [hact, Bool.true_and] at hf; simp [scalarEscapeAux, hf]
        · rw [hmax0]; omega
        · rw [hmax0]; omega
      · rename_i hne_beq
        have hzero : vmovmskpd active' ≠ 0#4 := fun heq => hne_beq (beq_iff_eq.mpr heq)
        let iters' : Lane → Nat := fun k => if (active' k).msb then iters k + 1 else iters k
        let iters64' : Ymm := vpsubq iters64 active'
        let zrStep : Ymm := fun k => K.stepZr (cr k) (ci k) (zr k) (zi k)
        let ziStep : Ymm := fun k => K.stepZi (cr k) (ci k) (zr k) (zi k)
        let zrNext : Ymm := vblendvpd zr zrStep active'
        let ziNext : Ymm := vblendvpd zi ziStep active'
        have h64' : ∀ k : Lane, iters64' k = BitVec.ofNat 64 (iters' k) := by
          intro k
          have hmk := isMaskWord_eq_maskOfBool (hmask' k)
          dsimp only [iters64', vpsubq, iters']
          rw [hmk, vpsubq_maskOfBool_eq_inc, h64 k, maskOfBool_msb]
          cases (active' k).msb
          · rfl
          · simp [BitVec.ofNat_add]
        have ih := simd4FrozenAux_sound K cr ci n zrNext ziNext active' iters' iters64'
          (steps + 1) (checks + 1) hmask' h64'
        rcases ih with ⟨ihMask, ihLane, ihSteps, ihChecks⟩
        have hexActive : ∃ k : Lane, (active' k).msb = true :=
          (vmovmskpd_ne_zero_iff active').mp hzero
        have hremEq : ∀ k : Lane,
            (if (active k).msb then (scalarEscapeAux K (cr k) (ci k) (n + 1) (zr k) (zi k) 0).iters else 0) =
            (if (active' k).msb then (scalarEscapeAux K (cr k) (ci k) n (zrNext k) (ziNext k) 0).iters + 1 else 0) := by
          intro k
          have hm := hmsb' k
          cases hact : (active k).msb
          · rw [hact, Bool.false_and] at hm; simp [hm]
          · cases hib : K.inBound (zr k) (zi k)
            · rw [hact, hib, Bool.and_false] at hm; simp [hm, scalarEscapeAux, hib]
            · rw [hact, hib, Bool.true_and] at hm
              have hzrn : zrNext k = zrStep k := by simp [zrNext, vblendvpd, hm]
              have hzin : ziNext k = ziStep k := by simp [ziNext, vblendvpd, hm]
              simp only [hm, ↓reduceIte, scalarEscapeAux, hib, hzrn, hzin, zrStep, ziStep]
              rw [(scalarEscapeAux_acc K (cr k) (ci k) n (K.stepZr (cr k) (ci k) (zr k) (zi k))
                (K.stepZi (cr k) (ci k) (zr k) (zi k)) 1).1]
              omega
        have hmaxEq :
            max4 (fun k => if (active k).msb then (scalarEscapeAux K (cr k) (ci k) (n + 1) (zr k) (zi k) 0).iters else 0) =
            1 + max4 (fun k => if (active' k).msb then (scalarEscapeAux K (cr k) (ci k) n (zrNext k) (ziNext k) 0).iters else 0) := by
          have hfun : (fun k => if (active k).msb then (scalarEscapeAux K (cr k) (ci k) (n + 1) (zr k) (zi k) 0).iters else 0) =
              (fun k => if (active' k).msb then (scalarEscapeAux K (cr k) (ci k) n (zrNext k) (ziNext k) 0).iters + 1 else 0) :=
            funext hremEq
          rw [hfun]
          exact max4_succ_active (fun k => (active' k).msb)
            (fun k => (scalarEscapeAux K (cr k) (ci k) n (zrNext k) (ziNext k) 0).iters) hexActive
        refine ⟨ihMask, ?_, ?_, ?_⟩
        · intro k
          rcases ihLane k with ⟨hIt, hIt64, hZr, hZi, hAct⟩
          have hm := hmsb' k
          refine ⟨?_, hIt64, ?_, ?_, ?_⟩
          · rw [hIt, hremEq k]
            dsimp only [iters']
            cases (active' k).msb <;> simp <;> omega
          · rw [hZr]
            cases hact : (active k).msb
            · rw [hact, Bool.false_and] at hm
              simp [hm, zrNext, vblendvpd]
            · cases hib : K.inBound (zr k) (zi k)
              · rw [hact, hib, Bool.and_false] at hm
                simp [hm, zrNext, vblendvpd, scalarEscapeAux, hib]
              · rw [hact, hib, Bool.true_and] at hm
                have hzrn : zrNext k = zrStep k := by simp [zrNext, vblendvpd, hm]
                have hzin : ziNext k = ziStep k := by simp [ziNext, vblendvpd, hm]
                simp only [hm, ↓reduceIte, scalarEscapeAux, hib, hzrn, hzin, zrStep, ziStep]
                rw [(scalarEscapeAux_acc K (cr k) (ci k) n _ _ 1).2.1]
          · rw [hZi]
            cases hact : (active k).msb
            · rw [hact, Bool.false_and] at hm
              simp [hm, ziNext, vblendvpd]
            · cases hib : K.inBound (zr k) (zi k)
              · rw [hact, hib, Bool.and_false] at hm
                simp [hm, ziNext, vblendvpd, scalarEscapeAux, hib]
              · rw [hact, hib, Bool.true_and] at hm
                have hzrn : zrNext k = zrStep k := by simp [zrNext, vblendvpd, hm]
                have hzin : ziNext k = ziStep k := by simp [ziNext, vblendvpd, hm]
                simp only [hm, ↓reduceIte, scalarEscapeAux, hib, hzrn, hzin, zrStep, ziStep]
                rw [(scalarEscapeAux_acc K (cr k) (ci k) n _ _ 1).2.2.1]
          · rw [hAct, hm]
            cases hact : (active k).msb
            · simp
            · cases hib : K.inBound (zr k) (zi k)
              · simp [scalarEscapeAux, hib]
              · have hzrn : zrNext k = zrStep k := by
                  simp [zrNext, vblendvpd, hm, hact, hib]
                have hzin : ziNext k = ziStep k := by
                  simp [ziNext, vblendvpd, hm, hact, hib]
                simp only [Bool.true_and, scalarEscapeAux, hib, ↓reduceIte, hzrn, hzin, zrStep, ziStep]
                rw [(scalarEscapeAux_acc K (cr k) (ci k) n _ _ 1).2.2.2]
        · rw [ihSteps, hmaxEq]; omega
        · rw [ihChecks, hmaxEq]; omega

/-- MAIN THEOREM 6: 4-lane frozen SIMD (`vcmppd` + `vandpd` + `vmovmskpd` + `vblendvpd` + `vpsubq`)
    is bit-for-bit identical in iteration counts, 64-bit counters, final `(zr, zi)`,
    escape flags, and termination counts to 4 independent scalar runs. -/
theorem simd4Frozen_full_state_eq_four_scalar (K : EscapeKernel) (maxIter : Nat)
    (cr ci zr0 zi0 : Ymm) :
    let res := simd4Frozen K maxIter cr ci zr0 zi0
    (∀ k : Lane,
      res.iters k = (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).iters ∧
      res.iters64 k = BitVec.ofNat 64 (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).iters ∧
      res.finalZr k = (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).finalZr ∧
      res.finalZi k = (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).finalZi ∧
      !(res.active k).msb = (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).escaped) ∧
    res.steps = max4 (fun k => (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).iters) ∧
    res.checks = min maxIter (max4 (fun k => (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).iters) + 1) := by
  have h := simd4FrozenAux_sound K cr ci maxIter zr0 zi0
    (vbroadcastsd allOnes64) (fun _ => 0) (vbroadcastsd 0#64) 0 0
    isMaskVec_allOnes (fun _ => rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rcases h.2.1 k with ⟨hIt, hIt64, hZr, hZi, hAct⟩
    have hIt' : (simd4Frozen K maxIter cr ci zr0 zi0).iters k =
        (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).iters := by
      simpa [simd4Frozen, scalarEscapeRun, vbroadcastsd, allOnes64_msb] using hIt
    have hIt64' : (simd4Frozen K maxIter cr ci zr0 zi0).iters64 k =
        BitVec.ofNat 64 ((simd4Frozen K maxIter cr ci zr0 zi0).iters k) := hIt64
    have hZr' : (simd4Frozen K maxIter cr ci zr0 zi0).finalZr k =
        (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).finalZr := by
      simpa [simd4Frozen, scalarEscapeRun, vbroadcastsd, allOnes64_msb] using hZr
    have hZi' : (simd4Frozen K maxIter cr ci zr0 zi0).finalZi k =
        (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).finalZi := by
      simpa [simd4Frozen, scalarEscapeRun, vbroadcastsd, allOnes64_msb] using hZi
    have hAct' : ((simd4Frozen K maxIter cr ci zr0 zi0).active k).msb =
        !(scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).escaped := by
      simpa [simd4Frozen, scalarEscapeRun, vbroadcastsd, allOnes64_msb] using hAct
    refine ⟨hIt', ?_, hZr', hZi', ?_⟩
    · rw [hIt64', hIt']
    · simp [hAct']
  · simpa [simd4Frozen, scalarEscapeRun, vbroadcastsd, allOnes64_msb] using h.2.2.1
  · simpa [simd4Frozen, scalarEscapeRun, vbroadcastsd, allOnes64_msb] using h.2.2.2

/-- Concrete Mandelbrot 4-lane latched specialization (`zr0 = 0, zi0 = 0, threshold = 4.0`). -/
def mandelbrotScalar (alu : F64Alu) (maxIter : Nat) (cr ci : F64Bits) : ScalarOutcome :=
  scalarEscapeRun (mandelbrotKernel alu f64Four) maxIter cr ci f64PosZero f64PosZero

def mandelbrot4LaneLatched (alu : F64Alu) (maxIter : Nat) (cr ci : Ymm) : Simd4Outcome :=
  simd4Latched (mandelbrotKernel alu f64Four) maxIter cr ci
    (vbroadcastsd f64PosZero) (vbroadcastsd f64PosZero)

def mandelbrot4LaneFrozen (alu : F64Alu) (maxIter : Nat) (cr ci : Ymm) : Simd4Outcome :=
  simd4Frozen (mandelbrotKernel alu f64Four) maxIter cr ci
    (vbroadcastsd f64PosZero) (vbroadcastsd f64PosZero)

theorem mandelbrot4LaneLatched_eq_four_scalar (alu : F64Alu) (maxIter : Nat)
    (cr ci : Ymm) (k : Lane) :
    (mandelbrot4LaneLatched alu maxIter cr ci).iters k =
      (mandelbrotScalar alu maxIter (cr k) (ci k)).iters ∧
    (mandelbrot4LaneLatched alu maxIter cr ci).iters64 k =
      BitVec.ofNat 64 (mandelbrotScalar alu maxIter (cr k) (ci k)).iters ∧
    !((mandelbrot4LaneLatched alu maxIter cr ci).active k).msb =
      (mandelbrotScalar alu maxIter (cr k) (ci k)).escaped := by
  exact ⟨simd4Latched_iter_eq_four_scalar _ _ _ _ _ _ k,
         simd4Latched_iters64_eq_four_scalar _ _ _ _ _ _ k,
         simd4Latched_escaped_eq_four_scalar _ _ _ _ _ _ k⟩

theorem mandelbrot4LaneFrozen_eq_four_scalar (alu : F64Alu) (maxIter : Nat)
    (cr ci : Ymm) (k : Lane) :
    (mandelbrot4LaneFrozen alu maxIter cr ci).iters k =
      (mandelbrotScalar alu maxIter (cr k) (ci k)).iters ∧
    (mandelbrot4LaneFrozen alu maxIter cr ci).finalZr k =
      (mandelbrotScalar alu maxIter (cr k) (ci k)).finalZr ∧
    (mandelbrot4LaneFrozen alu maxIter cr ci).finalZi k =
      (mandelbrotScalar alu maxIter (cr k) (ci k)).finalZi ∧
    !((mandelbrot4LaneFrozen alu maxIter cr ci).active k).msb =
      (mandelbrotScalar alu maxIter (cr k) (ci k)).escaped := by
  have h := (simd4Frozen_full_state_eq_four_scalar (mandelbrotKernel alu f64Four) maxIter
    cr ci (vbroadcastsd f64PosZero) (vbroadcastsd f64PosZero)).1 k
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ============================================================================
    Part 4: Scanline Vectorization with Scalar Epilogue (`N = 4*q + r` pixels)
    ============================================================================ -/

/-- Scalar scanline evaluation: computes escape iteration counts for pixels `[base, base + n)`. -/
def mandelbrotScanlineScalarAux (alu : F64Alu) (maxIter : Nat)
    (cr : Nat → F64Bits) (ci : F64Bits) : Nat → Nat → List Nat
  | _, 0 => []
  | base, n + 1 =>
      (mandelbrotScalar alu maxIter (cr base) ci).iters ::
        mandelbrotScanlineScalarAux alu maxIter cr ci (base + 1) n

/-- 4-lane SIMD scanline evaluation (`vbroadcastsd ci`, 4 pixels per SIMD call)
    followed by scalar epilogue for the remaining `< 4` pixels. -/
def mandelbrotScanlineSimd4Aux (alu : F64Alu) (maxIter : Nat)
    (cr : Nat → F64Bits) (ci : F64Bits) : Nat → Nat → List Nat
  | base, m + 4 =>
      let crVec : Ymm := fun k => cr (base + k.val)
      let res := mandelbrot4LaneLatched alu maxIter crVec (vbroadcastsd ci)
      [res.iters 0, res.iters 1, res.iters 2, res.iters 3] ++
        mandelbrotScanlineSimd4Aux alu maxIter cr ci (base + 4) m
  | base, n =>
      mandelbrotScanlineScalarAux alu maxIter cr ci base n

def mandelbrotScanlineScalar (alu : F64Alu) (maxIter : Nat)
    (cr : Nat → F64Bits) (ci : F64Bits) (n : Nat) : List Nat :=
  mandelbrotScanlineScalarAux alu maxIter cr ci 0 n

def mandelbrotScanlineSimd4 (alu : F64Alu) (maxIter : Nat)
    (cr : Nat → F64Bits) (ci : F64Bits) (n : Nat) : List Nat :=
  mandelbrotScanlineSimd4Aux alu maxIter cr ci 0 n

theorem mandelbrotScanlineSimd4Aux_eq_scalar (alu : F64Alu) (maxIter : Nat)
    (cr : Nat → F64Bits) (ci : F64Bits) :
    ∀ (n base : Nat),
      mandelbrotScanlineSimd4Aux alu maxIter cr ci base n =
        mandelbrotScanlineScalarAux alu maxIter cr ci base n
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | m + 4, base => by
      dsimp only [mandelbrotScanlineSimd4Aux]
      have h0 := (mandelbrot4LaneLatched_eq_four_scalar alu maxIter
        (fun k => cr (base + k.val)) (vbroadcastsd ci) 0).1
      have h1 := (mandelbrot4LaneLatched_eq_four_scalar alu maxIter
        (fun k => cr (base + k.val)) (vbroadcastsd ci) 1).1
      have h2 := (mandelbrot4LaneLatched_eq_four_scalar alu maxIter
        (fun k => cr (base + k.val)) (vbroadcastsd ci) 2).1
      have h3 := (mandelbrot4LaneLatched_eq_four_scalar alu maxIter
        (fun k => cr (base + k.val)) (vbroadcastsd ci) 3).1
      have hrec := mandelbrotScanlineSimd4Aux_eq_scalar alu maxIter cr ci m (base + 4)
      have hv3 : (3 : Lane).val = 3 := rfl
      simp only [vbroadcastsd, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Nat.add_zero] at h0 h1 h2 h3 ⊢
      rw [h0, h1, h2, h3, hrec]
      simp [mandelbrotScanlineScalarAux, Nat.add_assoc]

/-- MAIN THEOREM 7: Full scanline of arbitrary width `N = 4*q + r` computed with 4-lane
    AVX2 vectorization + scalar epilogue is bit-for-bit identical to `N` scalar runs. -/
theorem mandelbrotScanlineSimd4_eq_scalar (alu : F64Alu) (maxIter : Nat)
    (cr : Nat → F64Bits) (ci : F64Bits) (n : Nat) :
    mandelbrotScanlineSimd4 alu maxIter cr ci n =
      mandelbrotScanlineScalar alu maxIter cr ci n :=
  mandelbrotScanlineSimd4Aux_eq_scalar alu maxIter cr ci n 0

/-! ============================================================================
    Part 5: Concrete IEEE-754 binary64 Evaluator & Negative Counterexamples
    ============================================================================ -/

/-- Check whether a binary64 bit pattern is `NaN` (exponent all 1s, nonzero significand). -/
def isF64NaN (w : F64Bits) : Bool :=
  let exp := (w.toNat >>> 52) &&& 0x7FF
  let mant := w.toNat &&& ((1 <<< 52) - 1)
  exp == 0x7FF && mant != 0

/-- Check whether a binary64 bit pattern is `±∞`. -/
def isF64Inf (w : F64Bits) : Bool :=
  let exp := (w.toNat >>> 52) &&& 0x7FF
  let mant := w.toNat &&& ((1 <<< 52) - 1)
  exp == 0x7FF && mant == 0

/-- Check whether a binary64 bit pattern is `±0.0`. -/
def isF64Zero (w : F64Bits) : Bool :=
  (w.toNat &&& ((1 <<< 63) - 1)) == 0

/-- Sign bit (`true` = negative). -/
def f64Sign (w : F64Bits) : Bool := w.msb

/-- Round a strictly positive dyadic `num * 2^(-scale)` to nearest-even binary64. -/
def roundPosDyadicRNE (num : Nat) (scale : Nat) : F64Bits :=
  if num == 0 then
    f64PosZero
  else
    let k := Nat.log2 num
    let expUnbiased : Int := (k : Int) - (scale : Int)
    let expBiasedInt : Int := expUnbiased + 1023
    if expBiasedInt ≤ 0 then
      f64PosZero
    else if expBiasedInt ≥ 2047 then
      f64PosInf
    else
      let expBiased : Nat := expBiasedInt.toNat
      let (sig, expFinal) : Nat × Nat :=
        if k ≤ 52 then
          (num <<< (52 - k), expBiased)
        else
          let shift := k - 52
          let q := num >>> shift
          let r := num &&& ((1 <<< shift) - 1)
          let half := 1 <<< (shift - 1)
          let roundUp := (r > half) || (r == half && (q &&& 1 == 1))
          let q' := if roundUp then q + 1 else q
          if q' == (1 <<< 53) then
            (1 <<< 52, expBiased + 1)
          else
            (q', expBiased)
      if expFinal ≥ 2047 then
        f64PosInf
      else
        let mant := sig &&& ((1 <<< 52) - 1)
        BitVec.ofNat 64 ((expFinal <<< 52) ||| mant)

/-- Round a signed dyadic `num * 2^(-scale)` to nearest-even binary64. -/
def roundIntDyadicRNE (num : Int) (scale : Nat) : F64Bits :=
  if num == 0 then
    f64PosZero
  else if num > 0 then
    roundPosDyadicRNE num.natAbs scale
  else
    let mag := roundPosDyadicRNE num.natAbs scale
    mag ||| (1#64 <<< 63)

/-- Decode a finite binary64 value into `(signed_mantissa, shift)` representing `m * 2^(-shift)`. -/
def decodeFiniteF64 (w : F64Bits) : Int × Nat :=
  if isF64Zero w then
    (0, 0)
  else
    let exp := (w.toNat >>> 52) &&& 0x7FF
    let mant := w.toNat &&& ((1 <<< 52) - 1)
    let sig : Nat := (1 <<< 52) + mant
    let signedSig : Int := if f64Sign w then -(sig : Int) else (sig : Int)
    if exp ≥ 1075 then
      (signedSig * (Int.ofNat (1 <<< (exp - 1075))), 0)
    else
      (signedSig, 1075 - exp)

/-- Exact binary64 RNE addition handling `NaN`, `±∞`, `±0.0`, and normal numbers. -/
def ieeeFadd (a b : F64Bits) : F64Bits :=
  if isF64NaN a || isF64NaN b then
    f64QNaN
  else if isF64Inf a then
    if isF64Inf b && (f64Sign a != f64Sign b) then f64QNaN else a
  else if isF64Inf b then
    b
  else
    let (ma, sa) := decodeFiniteF64 a
    let (mb, sb) := decodeFiniteF64 b
    let s := max sa sb
    let ma' := ma * Int.ofNat (1 <<< (s - sa))
    let mb' := mb * Int.ofNat (1 <<< (s - sb))
    roundIntDyadicRNE (ma' + mb') s

/-- Exact binary64 negation (flips sign bit). -/
def ieeeNeg (a : F64Bits) : F64Bits := a ^^^ (1#64 <<< 63)

/-- Exact binary64 subtraction `a - b = a + (-b)`. -/
def ieeeFsub (a b : F64Bits) : F64Bits :=
  if isF64NaN a || isF64NaN b then f64QNaN else ieeeFadd a (ieeeNeg b)

/-- Exact binary64 RNE multiplication handling `NaN`, `±∞`, `±0.0`, and normal numbers. -/
def ieeeFmul (a b : F64Bits) : F64Bits :=
  if isF64NaN a || isF64NaN b then
    f64QNaN
  else if isF64Inf a || isF64Inf b then
    if isF64Zero a || isF64Zero b then f64QNaN
    else if f64Sign a != f64Sign b then f64NegInf else f64PosInf
  else
    let (ma, sa) := decodeFiniteF64 a
    let (mb, sb) := decodeFiniteF64 b
    roundIntDyadicRNE (ma * mb) (sa + sb)

/-- Exact binary64 single-rounding FMA `fma(a, b, c)`. -/
def ieeeFma (a b c : F64Bits) : F64Bits :=
  if isF64NaN a || isF64NaN b || isF64NaN c then
    f64QNaN
  else
    let (ma, sa) := decodeFiniteF64 a
    let (mb, sb) := decodeFiniteF64 b
    let (mc, sc) := decodeFiniteF64 c
    let sp := sa + sb
    let s := max sp sc
    let mp' := (ma * mb) * Int.ofNat (1 <<< (s - sp))
    let mc' := mc * Int.ofNat (1 <<< (s - sc))
    roundIntDyadicRNE (mp' + mc') s

/-- Exact IEEE-754 ordered `<=` (`CMP_LE_OQ`): returns `false` if either operand is `NaN`. -/
def ieeeFcmpLE (a b : F64Bits) : Bool :=
  if isF64NaN a || isF64NaN b then
    false
  else if isF64Zero a && isF64Zero b then
    true
  else if isF64Inf a then
    f64Sign a || (isF64Inf b && !f64Sign b)
  else if isF64Inf b then
    !f64Sign b
  else
    let (ma, sa) := decodeFiniteF64 a
    let (mb, sb) := decodeFiniteF64 b
    let s := max sa sb
    let ma' := ma * Int.ofNat (1 <<< (s - sa))
    let mb' := mb * Int.ofNat (1 <<< (s - sb))
    decide (ma' ≤ mb')

/-- Exact IEEE-754 ordered `>` (`CMP_GT_OQ`): returns `false` if either operand is `NaN`. -/
def ieeeFcmpGT (a b : F64Bits) : Bool :=
  if isF64NaN a || isF64NaN b then
    false
  else
    !ieeeFcmpLE a b

/-- Concrete kernel-executable IEEE-754 binary64 ALU. -/
def concreteIeeeAlu : F64Alu where
  fadd   := ieeeFadd
  fsub   := ieeeFsub
  fmul   := ieeeFmul
  fcmpLE := ieeeFcmpLE
  fcmpGT := ieeeFcmpGT

/-! ----------------------------------------------------------------------------
    Negative Counterexample 1: Missing `vandpd` active-lane latching allows
    an escaped lane to re-enter the bounded region and corrupt its iteration count.
    ---------------------------------------------------------------------------- -/

/-- Buggy SIMD loop that omits sticky `vandpd active inBound` latching and instead
    uses raw `inBound` directly for `vmovmskpd` and counter updates. -/
def simd4UnlatchedAux (K : EscapeKernel) (cr ci : Ymm) :
    Nat → Ymm → Ymm → (Lane → Nat) → Lane → Nat
  | 0, _, _, iters => iters
  | n + 1, zr, zi, iters =>
      let inBound : Ymm := fun k => maskOfBool (K.inBound (zr k) (zi k))
      if vmovmskpd inBound == 0#4 then
        iters
      else
        let iters' : Lane → Nat := fun k => if (inBound k).msb then iters k + 1 else iters k
        let zr' : Ymm := fun k => K.stepZr (cr k) (ci k) (zr k) (zi k)
        let zi' : Ymm := fun k => K.stepZi (cr k) (ci k) (zr k) (zi k)
        simd4UnlatchedAux K cr ci n zr' zi' iters'

def simd4Unlatched (K : EscapeKernel) (maxIter : Nat) (cr ci zr0 zi0 : Ymm) : Lane → Nat :=
  simd4UnlatchedAux K cr ci maxIter zr0 zi0 (fun _ => 0)

/-- NEGATIVE CONTROL 1: With threshold `2.0`, lane 0 (`c = -1.5 + 0i`) escapes at iter 1
    (`z1 = -1.5`, `r2 = 2.25 > 2.0`), then at iter 2 computes `z2 = (-1.5)^2 - 1.5 = 0.75`
    (`r2 = 0.5625 <= 2.0`) and RE-ENTERS while lane 1 (`c = 0`) is still active!
    Thus `simd4Unlatched` overcounts lane 0 (2 != 1), proving sticky `vandpd` latching is necessary. -/
theorem neg_ctrl_missing_active_latch_reentry_diverges :
    let K := mandelbrotKernel concreteIeeeAlu f64Two
    let cr := ymmOf4 f64Neg1p5 f64PosZero f64PosZero f64PosZero
    let ci := vbroadcastsd f64PosZero
    let z0 := vbroadcastsd f64PosZero
    simd4Unlatched K 3 cr ci z0 z0 ⟨0, by decide⟩ = 2 ∧
    (scalarEscapeRun K 3 (cr ⟨0, by decide⟩) (ci ⟨0, by decide⟩) f64PosZero f64PosZero).iters = 1 ∧
    simd4Unlatched K 3 cr ci z0 z0 ⟨0, by decide⟩ ≠
      (scalarEscapeRun K 3 (cr ⟨0, by decide⟩) (ci ⟨0, by decide⟩) f64PosZero f64PosZero).iters := by
  decide

theorem neg_ctrl_unlatched_not_sound :
    ¬ (∀ (K : EscapeKernel) (maxIter : Nat) (cr ci zr0 zi0 : Ymm) (k : Lane),
        simd4Unlatched K maxIter cr ci zr0 zi0 k =
          (scalarEscapeRun K maxIter (cr k) (ci k) (zr0 k) (zi0 k)).iters) := by
  intro h
  have h1 := h (mandelbrotKernel concreteIeeeAlu f64Two) 3
    (ymmOf4 f64Neg1p5 f64PosZero f64PosZero f64PosZero)
    (vbroadcastsd f64PosZero) (vbroadcastsd f64PosZero) (vbroadcastsd f64PosZero)
    ⟨0, by decide⟩
  exact neg_ctrl_missing_active_latch_reentry_diverges.2.2 h1

/-! ----------------------------------------------------------------------------
    Negative Counterexample 2: Using `vcmppd` ordered `>` (`CMP_GT_OQ`, break if `r2 > 4`)
    instead of ordered `<=` (`CMP_LE_OQ`, continue if `r2 <= 4`) diverges on `NaN`.
    ---------------------------------------------------------------------------- -/

/-- Buggy SIMD kernel using `!fcmpGT r2 4.0` (ordered `>`) instead of `fcmpLE r2 4.0`. -/
def mandelbrotKernelOrderedGt (alu : F64Alu) (threshold : F64Bits) : EscapeKernel where
  inBound zr zi := !alu.fcmpGT (alu.fadd (alu.fmul zr zr) (alu.fmul zi zi)) threshold
  stepZr cr _ci zr zi := alu.fadd (alu.fsub (alu.fmul zr zr) (alu.fmul zi zi)) cr
  stepZi _cr ci zr zi := alu.fadd (alu.fmul (alu.fmul f64Two zr) zi) ci

/-- NEGATIVE CONTROL 2: On a `NaN` lane (`zr0 = qNaN`), `fcmpLE NaN 4.0 = false` (escapes
    at iter 0), whereas `!fcmpGT NaN 4.0 = true` (fails to break and burns all `maxIter = 4`
    iterations), proving `CMP_LE_OQ` (not negated `CMP_GT_OQ`) is necessary for IEEE-754 soundness. -/
theorem neg_ctrl_vcmppd_gt_vs_le_nan_diverges :
    let cr := ymmOf4 f64PosZero f64PosZero f64PosZero f64PosZero
    let ci := vbroadcastsd f64PosZero
    let zr0 := ymmOf4 f64QNaN f64PosZero f64PosZero f64PosZero
    let zi0 := vbroadcastsd f64PosZero
    (simd4Latched (mandelbrotKernelOrderedGt concreteIeeeAlu f64Four) 4 cr ci zr0 zi0).iters ⟨0, by decide⟩ = 4 ∧
    (scalarEscapeRun (mandelbrotKernel concreteIeeeAlu f64Four) 4
      (cr ⟨0, by decide⟩) (ci ⟨0, by decide⟩) (zr0 ⟨0, by decide⟩) (zi0 ⟨0, by decide⟩)).iters = 0 ∧
    (simd4Latched (mandelbrotKernelOrderedGt concreteIeeeAlu f64Four) 4 cr ci zr0 zi0).iters ⟨0, by decide⟩ ≠
      (scalarEscapeRun (mandelbrotKernel concreteIeeeAlu f64Four) 4
        (cr ⟨0, by decide⟩) (ci ⟨0, by decide⟩) (zr0 ⟨0, by decide⟩) (zi0 ⟨0, by decide⟩)).iters := by
  decide

/-! ----------------------------------------------------------------------------
    Negative Counterexample 3: Early-exiting when ANY lane escapes (`vmovmskpd != 0xF`)
    instead of when ALL lanes have escaped (`vmovmskpd == 0`) truncates slower lanes.
    ---------------------------------------------------------------------------- -/

/-- Buggy SIMD loop that exits as soon as any lane becomes inactive (`vmovmskpd != 15#4`). -/
def simd4ExitOnAnyAux (K : EscapeKernel) (cr ci : Ymm) :
    Nat → Ymm → Ymm → Ymm → (Lane → Nat) → Lane → Nat
  | 0, _, _, _, iters => iters
  | n + 1, zr, zi, active, iters =>
      let inBound : Ymm := fun k => maskOfBool (K.inBound (zr k) (zi k))
      let active' : Ymm := vandpd active inBound
      if vmovmskpd active' != 15#4 then
        iters
      else
        let iters' : Lane → Nat := fun k => if (active' k).msb then iters k + 1 else iters k
        let zr' : Ymm := fun k => K.stepZr (cr k) (ci k) (zr k) (zi k)
        let zi' : Ymm := fun k => K.stepZi (cr k) (ci k) (zr k) (zi k)
        simd4ExitOnAnyAux K cr ci n zr' zi' active' iters'

def simd4ExitOnAny (K : EscapeKernel) (maxIter : Nat) (cr ci zr0 zi0 : Ymm) : Lane → Nat :=
  simd4ExitOnAnyAux K cr ci maxIter zr0 zi0 (vbroadcastsd allOnes64) (fun _ => 0)

/-- NEGATIVE CONTROL 3: Lane 0 (`c = 3.0`) escapes at iter 1, while lane 1 (`c = 0.0`)
    survives all 5 iterations. Exiting on `vmovmskpd != 0xF` truncates lane 1 to 1 != 5. -/
theorem neg_ctrl_any_lane_early_exit_truncates :
    let K := mandelbrotKernel concreteIeeeAlu f64Four
    let cr := ymmOf4 f64Three f64PosZero f64PosZero f64PosZero
    let ci := vbroadcastsd f64PosZero
    let z0 := vbroadcastsd f64PosZero
    simd4ExitOnAny K 5 cr ci z0 z0 ⟨1, by decide⟩ = 1 ∧
    (scalarEscapeRun K 5 (cr ⟨1, by decide⟩) (ci ⟨1, by decide⟩) f64PosZero f64PosZero).iters = 5 ∧
    simd4ExitOnAny K 5 cr ci z0 z0 ⟨1, by decide⟩ ≠
      (scalarEscapeRun K 5 (cr ⟨1, by decide⟩) (ci ⟨1, by decide⟩) f64PosZero f64PosZero).iters := by
  decide

/-! ----------------------------------------------------------------------------
    Negative Counterexample 4: Without `vblendvpd` lane freezing, final `(zr, zi)` of
    early-escaping lanes is corrupted (breaking smooth-coloring consumers).
    ---------------------------------------------------------------------------- -/

/-- NEGATIVE CONTROL 4: Lane 0 (`c = 3.0`) escapes at iter 1 with scalar `finalZr = 3.0`,
    while lane 1 (`c = 0.0`) runs to `maxIter = 3`. Variant A (`simd4Latched`, no `vblendvpd`)
    keeps stepping lane 0 so `finalZr 0 ≠ 3.0`, whereas Variant B (`simd4Frozen`, with `vblendvpd`)
    preserves `finalZr 0 = 3.0` bit-for-bit. -/
theorem neg_ctrl_unfrozen_state_corrupts_final_z :
    let cr := ymmOf4 f64Three f64PosZero f64PosZero f64PosZero
    let ci := vbroadcastsd f64PosZero
    (mandelbrotScalar concreteIeeeAlu 3 (cr ⟨0, by decide⟩) (ci ⟨0, by decide⟩)).finalZr = f64Three ∧
    (mandelbrot4LaneFrozen concreteIeeeAlu 3 cr ci).finalZr ⟨0, by decide⟩ = f64Three ∧
    (mandelbrot4LaneLatched concreteIeeeAlu 3 cr ci).finalZr ⟨0, by decide⟩ ≠
      (mandelbrotScalar concreteIeeeAlu 3 (cr ⟨0, by decide⟩) (ci ⟨0, by decide⟩)).finalZr := by
  decide

/-! ----------------------------------------------------------------------------
    Negative Counterexample 5: Unmasked counter increment overcounts early-escaping lanes.
    ---------------------------------------------------------------------------- -/

/-- Buggy SIMD loop that increments all 4 lane counters unconditionally while any lane is active. -/
def simd4UnmaskedCounterAux (K : EscapeKernel) (cr ci : Ymm) :
    Nat → Ymm → Ymm → Ymm → (Lane → Nat) → Lane → Nat
  | 0, _, _, _, iters => iters
  | n + 1, zr, zi, active, iters =>
      let inBound : Ymm := fun k => maskOfBool (K.inBound (zr k) (zi k))
      let active' : Ymm := vandpd active inBound
      if vmovmskpd active' == 0#4 then
        iters
      else
        let iters' : Lane → Nat := fun k => iters k + 1
        let zr' : Ymm := fun k => K.stepZr (cr k) (ci k) (zr k) (zi k)
        let zi' : Ymm := fun k => K.stepZi (cr k) (ci k) (zr k) (zi k)
        simd4UnmaskedCounterAux K cr ci n zr' zi' active' iters'

def simd4UnmaskedCounter (K : EscapeKernel) (maxIter : Nat) (cr ci zr0 zi0 : Ymm) : Lane → Nat :=
  simd4UnmaskedCounterAux K cr ci maxIter zr0 zi0 (vbroadcastsd allOnes64) (fun _ => 0)

/-- NEGATIVE CONTROL 5: Unmasked counter increment gives early-escaping lane 0 (`c = 3.0`)
    the slowest lane's count (`4 != 1`), proving masked `vpsubq`/`vpaddq` is necessary. -/
theorem neg_ctrl_unmasked_counter_overcounts :
    let K := mandelbrotKernel concreteIeeeAlu f64Four
    let cr := ymmOf4 f64Three f64PosZero f64PosZero f64PosZero
    let ci := vbroadcastsd f64PosZero
    let z0 := vbroadcastsd f64PosZero
    simd4UnmaskedCounter K 4 cr ci z0 z0 ⟨0, by decide⟩ = 4 ∧
    (scalarEscapeRun K 4 (cr ⟨0, by decide⟩) (ci ⟨0, by decide⟩) f64PosZero f64PosZero).iters = 1 ∧
    simd4UnmaskedCounter K 4 cr ci z0 z0 ⟨0, by decide⟩ ≠
      (scalarEscapeRun K 4 (cr ⟨0, by decide⟩) (ci ⟨0, by decide⟩) f64PosZero f64PosZero).iters := by
  decide

/-! ----------------------------------------------------------------------------
    Negative Counterexample 6: `maxIter < 2^64` side condition is necessary for
    64-bit `vpsubq` hardware counter `.toNat` equivalence.
    ---------------------------------------------------------------------------- -/

/-- NEGATIVE CONTROL 6: At `maxIter = 2^64`, `BitVec.ofNat 64 (2^64)` wraps to `0#64`,
    so `(iters64 k).toNat = 0 ≠ 2^64`, proving `maxIter < 2^64` is necessary for `.toNat` equality. -/
theorem neg_ctrl_counter_overflow_wrap_breaks_nat_eq :
    (BitVec.ofNat 64 (2 ^ 64)).toNat = 0 ∧
    (BitVec.ofNat 64 (2 ^ 64)).toNat ≠ 2 ^ 64 := by
  decide

/-! ----------------------------------------------------------------------------
    Negative Counterexample 7: FMA contraction flips the Mandelbrot `r2 <= 4.0`
    escape decision on an exact IEEE-754 binary64 boundary point!
    ---------------------------------------------------------------------------- -/

/-- Exact binary64 `zr = 2 - 2^-26 = 0x3FFFFFFFFC000000` (`exp = 1023`, `mant = 2^52 - 2^26`). -/
def f64FmaWitnessZr : F64Bits := 0x3FFFFFFFFC000000#64

/-- Exact binary64 `zi = 2^-12 + 2^-40 = 0x3F30000001000000` (`exp = 1011`, `mant = 2^24`). -/
def f64FmaWitnessZi : F64Bits := 0x3F30000001000000#64

/-- NEGATIVE CONTROL 7: On `(zr, zi) = (2 - 2^-26, 2^-12 + 2^-40)`:
    - Strict IEEE-754 `fadd (fmul zr zr) (fmul zi zi) = 4.0` -> `r2 <= 4.0` is `true` (bounded!).
    - FMA-contracted `fma zr zr (fmul zi zi) = 4.0 + 2^-50` -> `r2 <= 4.0` is `false` (ESCAPES!).
    Thus contracting `zr*zr + zi*zi` into `vfmadd213pd` breaks bit-exact Mandelbrot equivalence. -/
theorem neg_ctrl_fma_contraction_flips_mandelbrot_escape :
    let zr := f64FmaWitnessZr
    let zi := f64FmaWitnessZi
    let r2Strict := ieeeFadd (ieeeFmul zr zr) (ieeeFmul zi zi)
    let r2Fma    := ieeeFma zr zr (ieeeFmul zi zi)
    r2Strict = f64Four ∧
    r2Fma = 0x4010000000000001#64 ∧
    ieeeFcmpLE r2Strict f64Four = true ∧
    ieeeFcmpLE r2Fma f64Four = false ∧
    ieeeFcmpLE r2Strict f64Four ≠ ieeeFcmpLE r2Fma f64Four := by
  decide

/-! ============================================================================
    Part 6: Executable Kernel-Checked Witnesses (`decide`) & Zero-Trust Audits
    ============================================================================ -/

/-- Concrete heterogeneous 4-lane Mandelbrot witness:
    - Lane 0: `c = (3.0, 0.0)`  -> escapes at iter 1 (`z1 = 3.0`, `r2 = 9.0 > 4.0`)
    - Lane 1: `c = (1.0, 0.0)`  -> escapes at iter 3 (`z1 = 1.0`, `z2 = 2.0`, `z3 = 5.0`)
    - Lane 2: `c = (-3.0, 0.0)` -> escapes at iter 1 (`z1 = -3.0`, `r2 = 9.0 > 4.0`)
    - Lane 3: `c = (0.0, 0.0)`  -> bounded for all `maxIter = 4` iterations
    Verifies exact agreement of `iters`, `iters64`, `escaped`, `steps = 4`, `checks = 4`,
    and bit-for-bit `finalZr`/`finalZi` for `mandelbrot4LaneFrozen`. -/
theorem witness_mandelbrot4Lane_heterogeneous_exact :
    let cr := ymmOf4 f64Three f64One f64Neg3 f64PosZero
    let ci := vbroadcastsd f64PosZero
    let resL := mandelbrot4LaneLatched concreteIeeeAlu 4 cr ci
    let resF := mandelbrot4LaneFrozen concreteIeeeAlu 4 cr ci
    resL.iters ⟨0, by decide⟩ = 1 ∧
    resL.iters ⟨1, by decide⟩ = 3 ∧
    resL.iters ⟨2, by decide⟩ = 1 ∧
    resL.iters ⟨3, by decide⟩ = 4 ∧
    resL.iters64 ⟨0, by decide⟩ = 1#64 ∧
    resL.iters64 ⟨1, by decide⟩ = 3#64 ∧
    resL.iters64 ⟨2, by decide⟩ = 1#64 ∧
    resL.iters64 ⟨3, by decide⟩ = 4#64 ∧
    resL.steps = 4 ∧
    resL.checks = 4 ∧
    resF.finalZr ⟨0, by decide⟩ = f64Three ∧
    resF.finalZr ⟨2, by decide⟩ = f64Neg3 := by
  decide

/-- Concrete early-exit witness: all 4 lanes escape before `maxIter = 10`
    (max scalar iter = 3), so `vmovmskpd == 0` terminates at `steps = 3`, `checks = 4`! -/
theorem witness_mandelbrot4Lane_early_exit_exact :
    let cr := ymmOf4 f64Three f64One f64Neg3 f64Three
    let ci := vbroadcastsd f64PosZero
    let res := mandelbrot4LaneLatched concreteIeeeAlu 10 cr ci
    res.iters ⟨0, by decide⟩ = 1 ∧
    res.iters ⟨1, by decide⟩ = 3 ∧
    res.iters ⟨2, by decide⟩ = 1 ∧
    res.iters ⟨3, by decide⟩ = 1 ∧
    res.steps = 3 ∧
    res.checks = 4 := by
  decide

/-- Concrete 7-pixel scanline witness (`7 = 4*1 + 3`: 1 SIMD chunk + 3 scalar epilogue pixels). -/
theorem witness_scanline7_simd4_eq_scalar :
    let cr : Nat → F64Bits
      | 0 => f64Three
      | 1 => f64One
      | 2 => f64Neg3
      | 3 => f64PosZero
      | 4 => f64One
      | 5 => f64Three
      | _ => f64PosZero
    mandelbrotScanlineSimd4 concreteIeeeAlu 5 cr f64PosZero 7 =
      mandelbrotScanlineScalar concreteIeeeAlu 5 cr f64PosZero 7 ∧
    mandelbrotScanlineSimd4 concreteIeeeAlu 5 cr f64PosZero 7 = [1, 3, 1, 5, 3, 1, 5] := by
  decide

/-! ----------------------------------------------------------------------------
    Zero-Trust Axiom Audits (`#guard_msgs in #print axioms`)
    ---------------------------------------------------------------------------- -/

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.simd4Latched_iter_eq_four_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.simd4Latched_iter_eq_four_scalar

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.simd4Latched_iters64_eq_four_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.simd4Latched_iters64_eq_four_scalar

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.simd4Latched_iters64_toNat_eq_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.simd4Latched_iters64_toNat_eq_scalar

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.simd4Latched_escaped_eq_four_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.simd4Latched_escaped_eq_four_scalar

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.simd4Latched_steps_eq_max_scalar_iters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.simd4Latched_steps_eq_max_scalar_iters

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.simd4Latched_checks_eq_min_maxIter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.simd4Latched_checks_eq_min_maxIter

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.simd4Frozen_full_state_eq_four_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.simd4Frozen_full_state_eq_four_scalar

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.mandelbrot4LaneLatched_eq_four_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.mandelbrot4LaneLatched_eq_four_scalar

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.mandelbrot4LaneFrozen_eq_four_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.mandelbrot4LaneFrozen_eq_four_scalar

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.mandelbrotScanlineSimd4_eq_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.mandelbrotScanlineSimd4_eq_scalar

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_missing_active_latch_reentry_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_missing_active_latch_reentry_diverges

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_unlatched_not_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_unlatched_not_sound

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_vcmppd_gt_vs_le_nan_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_vcmppd_gt_vs_le_nan_diverges

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_any_lane_early_exit_truncates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_any_lane_early_exit_truncates

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_unfrozen_state_corrupts_final_z' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_unfrozen_state_corrupts_final_z

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_unmasked_counter_overcounts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_unmasked_counter_overcounts

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_counter_overflow_wrap_breaks_nat_eq' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_counter_overflow_wrap_breaks_nat_eq

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_fma_contraction_flips_mandelbrot_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.neg_ctrl_fma_contraction_flips_mandelbrot_escape

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.witness_mandelbrot4Lane_heterogeneous_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.witness_mandelbrot4Lane_heterogeneous_exact

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.witness_mandelbrot4Lane_early_exit_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.witness_mandelbrot4Lane_early_exit_exact

/-- info: 'ZedVerify.Mandelbrot4LaneSimdSound.witness_scanline7_simd4_eq_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Mandelbrot4LaneSimdSound.witness_scanline7_simd4_eq_scalar

end ZedVerify.Mandelbrot4LaneSimdSound
