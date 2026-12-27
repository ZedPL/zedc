/-
  Zero-Trust Lean 4 Formal Soundness Proofs:
  x86-64 FMA3 Fusion Gate Bit-Exact Soundness
  (Allowed Only Under Explicit `@approx` or Exact-Ring / Explicit `IR#fma`,
   Strictly Forbidden on Default IEEE-754 Floats, with Executable RNE
   Contraction & Non-Associativity Counterexamples)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/w92/X64Fma3ApproxGateBitExactSound.lean
  Mirrors:
    - `zed/backend/x64_full/avx512_swar.zed`
      (`lower_mul_add_pd`, `enc_vfmadd231pd_vex`, `enc_vfmadd231pd_evex`, `#fastMathRequired`)
    - `zed/backend/x64_full/be_fma_audit_test.zed` (`vfmadd213sd`, `zed_rt_fma_f64`) &
      `zed/backend/x64_full/lower_ops_direct.zed` (`IR[#fma]` lowering with AVX+FMA or fallback without FMA)
    - `zed/backend/x64_full/simd_avx2.zed` & `zed/backend/x64_full/simd_avx2_lower.zed`
      (`AVX2_OP[#vfmadd231pd]` gated strictly behind `@approx` / `IR[#fma]`, `vmulpd`+`vaddpd` default)
    - `zed/backend/x64/intrinsics.zed`
      (`x64_emit_ti_vfmadd213sd_fn`, `@cryptosafe` fail-closed rejection of FP FMA3)

  Standalone (zero imports beyond Lean 4 core `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/w92/X64Fma3ApproxGateBitExactSound.lean
-/

namespace ZedVerify.W92.X64Fma3ApproxGateBitExactSound

/-! ============================================================================
    Part 1: Concrete IEEE-754 Binary64 Bit-Level Representation & Exact Dyadics
    ============================================================================ -/

/-- Exact 64-bit IEEE-754 binary64 bit pattern. Equality is bit-for-bit `UInt64` equality. -/
abbrev F64Bits := UInt64

/-- Standard IEEE-754 binary64 bit-pattern constants. -/
def f64PosZero       : F64Bits := 0x0000000000000000
def f64NegZero       : F64Bits := 0x8000000000000000
def f64One           : F64Bits := 0x3FF0000000000000
def f64NegOne        : F64Bits := 0xBFF0000000000000
def f64Two           : F64Bits := 0x4000000000000000
def f64PosInf        : F64Bits := 0x7FF0000000000000
def f64NegInf        : F64Bits := 0xFFF0000000000000
def f64QNaN          : F64Bits := 0x7FF8000000000000

/-- Witness constants for single-rounding vs. double-rounding FMA3 contraction:
    `1 + 2^-52`, `1 - 2^-52`, and `-2^-104`. -/
def f64OnePlusEps    : F64Bits := 0x3FF0000000000001
def f64OneMinusEps   : F64Bits := 0x3FEFFFFFFFFFFFFE
def f64Neg2PowNeg104 : F64Bits := 0xB970000000000000

/-- Witness constants for IEEE-754 floating-point non-associativity:
    `2^53`, `2^53 + 2`, and `2^-54`. -/
def f64TwoPow53      : F64Bits := 0x4340000000000000
def f64TwoPow53Plus2 : F64Bits := 0x4340000000000001
def f64TwoPowNeg54   : F64Bits := 0x3C90000000000000

/-- Extract the IEEE-754 sign bit (`true` iff negative). -/
def f64SignBit (x : F64Bits) : Bool := (x >>> 63) == 1

/-- Extract the 11-bit biased exponent field `[62:52]`. -/
def f64ExpBits (x : F64Bits) : Nat := ((x >>> 52) &&& 0x7FF).toNat

/-- Extract the 52-bit trailing significand field `[51:0]`. -/
def f64FracBits (x : F64Bits) : Nat := (x &&& 0x000FFFFFFFFFFFFF).toNat

/-- IEEE-754 binary64 classification predicates. -/
def f64IsNaN (x : F64Bits) : Bool := f64ExpBits x == 0x7FF && f64FracBits x != 0
def f64IsInf (x : F64Bits) : Bool := f64ExpBits x == 0x7FF && f64FracBits x == 0
def f64IsZero (x : F64Bits) : Bool := f64ExpBits x == 0 && f64FracBits x == 0
def f64IsSubnormal (x : F64Bits) : Bool := f64ExpBits x == 0 && f64FracBits x != 0
def f64IsFinite (x : F64Bits) : Bool := f64ExpBits x != 0x7FF

/-- Exact dyadic rational `mant * 2^exp` with zero rounding error. -/
structure Dyadic where
  mant : Int
  exp  : Int
  deriving DecidableEq, Repr

/-- Exact dyadic zero. -/
def dZero : Dyadic := { mant := 0, exp := 0 }

/-- Exact dyadic multiplication `(m1 * 2^e1) * (m2 * 2^e2) = (m1 * m2) * 2^(e1 + e2)`. -/
def dMul (a b : Dyadic) : Dyadic :=
  if a.mant == 0 || b.mant == 0 then dZero
  else { mant := a.mant * b.mant, exp := a.exp + b.exp }

/-- Exact dyadic addition aligned to `min a.exp b.exp` (zero rounding). -/
def dAdd (a b : Dyadic) : Dyadic :=
  if a.mant == 0 then b
  else if b.mant == 0 then a
  else if a.exp ≤ b.exp then
    let sh : Nat := (b.exp - a.exp).toNat
    { mant := a.mant + b.mant * Int.ofNat (2 ^ sh), exp := a.exp }
  else
    let sh : Nat := (a.exp - b.exp).toNat
    { mant := a.mant * Int.ofNat (2 ^ sh) + b.mant, exp := b.exp }

/-- Exact dyadic subtraction `a - b`. -/
def dSub (a b : Dyadic) : Dyadic :=
  dAdd a { mant := -b.mant, exp := b.exp }

/-- Exact dyadic fused multiply-add `a * b + c` (no intermediate rounding). -/
def dFma (a b c : Dyadic) : Dyadic :=
  dAdd (dMul a b) c

/-- Decode a finite IEEE-754 binary64 bit pattern to its exact `Dyadic` real value. -/
def decodeF64 (x : F64Bits) : Dyadic :=
  let neg := f64SignBit x
  let exp := f64ExpBits x
  let frac := f64FracBits x
  if exp == 0 then
    if frac == 0 then dZero
    else
      let m : Int := if neg then -Int.ofNat frac else Int.ofNat frac
      { mant := m, exp := -1074 }
  else
    let sig : Nat := (1 <<< 52) + frac
    let m : Int := if neg then -Int.ofNat sig else Int.ofNat sig
    { mant := m, exp := Int.ofNat exp - 1075 }

/-- Pack IEEE-754 binary64 sign, 11-bit biased exponent, and 52-bit fraction. -/
def packF64 (neg : Bool) (biasedExp : Nat) (frac : Nat) : F64Bits :=
  let s : UInt64 := if neg then (1 : UInt64) <<< 63 else 0
  let e : UInt64 := (UInt64.ofNat biasedExp &&& 0x7FF) <<< 52
  let f : UInt64 := UInt64.ofNat frac &&& 0x000FFFFFFFFFFFFF
  s ||| e ||| f

/-- Exact IEEE-754 binary64 Round-to-Nearest-Ties-to-Even (RNE) rounding of an arbitrary
    exact `Dyadic` rational `d.mant * 2^d.exp`. -/
def roundDyadicToF64 (d : Dyadic) : F64Bits :=
  if d.mant == 0 then f64PosZero
  else
    let neg : Bool := decide (d.mant < 0)
    let mag : Nat := d.mant.natAbs
    let bitLen : Nat := Nat.log2 mag + 1
    let unbiasedExp : Int := d.exp + Int.ofNat bitLen - 1
    let targetExp : Int :=
      if unbiasedExp - 52 ≥ -1074 then unbiasedExp - 52 else -1074
    let diff : Int := targetExp - d.exp
    let q : Nat :=
      if diff ≤ 0 then
        mag <<< (-diff).toNat
      else
        let sh : Nat := diff.toNat
        let q0 : Nat := mag >>> sh
        let rem : Nat := mag &&& ((1 <<< sh) - 1)
        let half : Nat := 1 <<< (sh - 1)
        let roundUp : Bool := rem > half || (rem == half && (q0 &&& 1) == 1)
        if roundUp then q0 + 1 else q0
    if q == 0 then
      if neg then f64NegZero else f64PosZero
    else if targetExp == -1074 then
      if q < (1 <<< 52) then
        packF64 neg 0 q
      else
        packF64 neg 1 0
    else
      let carry : Bool := q ≥ (1 <<< 53)
      let biasedExpInt : Int :=
        if carry then unbiasedExp + 1024 else unbiasedExp + 1023
      if biasedExpInt ≥ 2047 then
        if neg then f64NegInf else f64PosInf
      else
        let frac : Nat := if carry then 0 else q - (1 <<< 52)
        packF64 neg biasedExpInt.toNat frac

/-- Executable IEEE-754 binary64 RNE addition on finite operands. -/
def ieeeRneAdd (a b : F64Bits) : F64Bits :=
  if f64IsNaN a || f64IsNaN b then f64QNaN
  else roundDyadicToF64 (dAdd (decodeF64 a) (decodeF64 b))

/-- Executable IEEE-754 binary64 RNE subtraction on finite operands. -/
def ieeeRneSub (a b : F64Bits) : F64Bits :=
  if f64IsNaN a || f64IsNaN b then f64QNaN
  else roundDyadicToF64 (dSub (decodeF64 a) (decodeF64 b))

/-- Executable IEEE-754 binary64 RNE multiplication on finite operands. -/
def ieeeRneMul (a b : F64Bits) : F64Bits :=
  if f64IsNaN a || f64IsNaN b then f64QNaN
  else roundDyadicToF64 (dMul (decodeF64 a) (decodeF64 b))

/-- Executable IEEE-754 binary64 single-rounding RNE FMA `RN(a * b + c)`. -/
def ieeeRneFma (a b c : F64Bits) : F64Bits :=
  if f64IsNaN a || f64IsNaN b || f64IsNaN c then f64QNaN
  else roundDyadicToF64 (dFma (decodeF64 a) (decodeF64 b) (decodeF64 c))

/-- Parametric IEEE-754 binary64 arithmetic oracle separating individually rounded
    non-contracting `add`/`sub`/`mul` from single-rounding `fma`. -/
structure IeeeF64Ops where
  add : F64Bits → F64Bits → F64Bits
  sub : F64Bits → F64Bits → F64Bits
  mul : F64Bits → F64Bits → F64Bits
  fma : F64Bits → F64Bits → F64Bits → F64Bits

/-- Concrete executable IEEE-754 binary64 RNE oracle backed by `roundDyadicToF64`. -/
def rneOps : IeeeF64Ops where
  add := ieeeRneAdd
  sub := ieeeRneSub
  mul := ieeeRneMul
  fma := ieeeRneFma

/-- Concrete round-trip verification of key IEEE-754 binary64 constants. -/
theorem roundDyadic_decode_one : roundDyadicToF64 (decodeF64 f64One) = f64One := by rfl
theorem roundDyadic_decode_negOne : roundDyadicToF64 (decodeF64 f64NegOne) = f64NegOne := by rfl
theorem roundDyadic_decode_onePlusEps :
    roundDyadicToF64 (decodeF64 f64OnePlusEps) = f64OnePlusEps := by rfl
theorem roundDyadic_decode_oneMinusEps :
    roundDyadicToF64 (decodeF64 f64OneMinusEps) = f64OneMinusEps := by rfl
theorem roundDyadic_decode_twoPow53 :
    roundDyadicToF64 (decodeF64 f64TwoPow53) = f64TwoPow53 := by rfl
theorem roundDyadic_decode_twoPow53Plus2 :
    roundDyadicToF64 (decodeF64 f64TwoPow53Plus2) = f64TwoPow53Plus2 := by rfl
theorem roundDyadic_decode_twoPowNeg54 :
    roundDyadicToF64 (decodeF64 f64TwoPowNeg54) = f64TwoPowNeg54 := by rfl

/-! ============================================================================
    Part 2: Exact-Ring Semantics (`Int`, `UInt64` Modular Ring, Exact `Dyadic`)
    ============================================================================ -/

/-- Exact ring multiply-add over mathematical integers `Int`: fused `fma` equals
    unfused `a * b + c` identically with zero rounding discrepancy. -/
def intFma (a b c : Int) : Int := a * b + c

theorem int_fma_eq_mul_add (a b c : Int) : intFma a b c = a * b + c := rfl

theorem int_add_assoc (a b c : Int) : (a + b) + c = a + (b + c) := Int.add_assoc a b c

/-- Exact modular ring `Z / 2^64 Z` (`UInt64`) multiply-accumulate:
    no intermediate rounding exists, so fusing `mul + add` is bit-exact for all 64-bit words. -/
def u64MulAdd (a b c : UInt64) : UInt64 := (a * b) + c
def u64Fma    (a b c : UInt64) : UInt64 := a * b + c

theorem u64_fma_bit_exact (a b c : UInt64) : u64Fma a b c = u64MulAdd a b c := rfl

theorem u64_add_assoc (a b c : UInt64) : (a + b) + c = a + (b + c) := UInt64.add_assoc a b c

/-- Exact `Dyadic` rational ring: `dFma a b c = dAdd (dMul a b) c` definitionally. -/
theorem dyadic_fma_exact (a b c : Dyadic) : dFma a b c = dAdd (dMul a b) c := rfl

/-! ============================================================================
    Part 3: x86-64 ISA Features, Compilation Policy, and FMA3 Fusion Gate
    ============================================================================ -/

/-- Host x86-64 ISA feature flags relevant to FMA3 / AVX / AVX2 / AVX-512 lowering.
    Mirrors `FEAT[#avx]`, `FEAT[#avx2]`, `FEAT[#fma]`, `FEAT[#avx512f]`, `FEAT[#avx512vl]`. -/
structure X64IsaFeatures where
  hasAvx      : Bool
  hasAvx2     : Bool
  hasFma3     : Bool
  hasAvx512f  : Bool
  hasAvx512vl : Bool
  deriving DecidableEq, Repr

/-- Scalar FMA3 (`vfmadd213sd`) requires both `AVX` and `FMA3`
    (mirrors `isa_tiers.zed`: `OP[#vfmadd213sd] -> bitOr(FEAT[#avx], FEAT[#fma])`). -/
def X64IsaFeatures.hasScalarFma3 (isa : X64IsaFeatures) : Bool :=
  isa.hasAvx && isa.hasFma3

/-- 256-bit AVX2 packed FMA3 (`vfmadd231pd` VEX) requires `AVX + AVX2 + FMA3`
    (mirrors `simd_avx2.zed`). -/
def X64IsaFeatures.hasVec256Fma3 (isa : X64IsaFeatures) : Bool :=
  isa.hasAvx && isa.hasAvx2 && isa.hasFma3

/-- 512-bit / 256-bit EVEX packed FMA3 (`vfmadd231pd` EVEX) requires `AVX-512F` + `AVX-512VL`. -/
def X64IsaFeatures.hasEvexFma3 (isa : X64IsaFeatures) : Bool :=
  isa.hasAvx512f && isa.hasAvx512vl

/-- Common x86-64 microarchitecture feature profiles. -/
def isaBaselineX64 : X64IsaFeatures :=
  { hasAvx := false, hasAvx2 := false, hasFma3 := false, hasAvx512f := false, hasAvx512vl := false }

def isaV3Avx2Fma3 : X64IsaFeatures :=
  { hasAvx := true, hasAvx2 := true, hasFma3 := true, hasAvx512f := false, hasAvx512vl := false }

def isaV4Avx512Fma3 : X64IsaFeatures :=
  { hasAvx := true, hasAvx2 := true, hasFma3 := true, hasAvx512f := true, hasAvx512vl := true }

def isaAvxNoFma3 : X64IsaFeatures :=
  { hasAvx := true, hasAvx2 := true, hasFma3 := false, hasAvx512f := false, hasAvx512vl := false }

def isaFma3NoAvx : X64IsaFeatures :=
  { hasAvx := false, hasAvx2 := false, hasFma3 := true, hasAvx512f := false, hasAvx512vl := false }

/-- Floating-point contraction mode for a function or scope. -/
inductive FloatMode where
  /-- Default strict IEEE-754 binary64 (`-ffp-contract=off`): no FMA contraction, no reassociation. -/
  | strictIeee
  /-- Explicit `@approx` opt-in permitting single-rounding FMA3 contraction. -/
  | approx
  deriving DecidableEq, Repr

/-- Security / constant-time compilation mode. -/
inductive SecurityMode where
  | normal
  /-- `@cryptosafe`: strictly forbids `@approx` floating-point fusion/contraction (fail-closed). -/
  | cryptosafe
  deriving DecidableEq, Repr

/-- Complete x86-64 FMA3 fusion gate policy. -/
structure FusionPolicy where
  isa       : X64IsaFeatures
  floatMode : FloatMode
  security  : SecurityMode
  deriving DecidableEq, Repr

/-- Origin of a multiply-add operation in Zed IR. -/
inductive MulAddOrigin where
  /-- Default floating-point `f64Mul` followed by `f64Add` (`a * b + c` in IEEE-754). -/
  | defaultFloatMulAdd
  /-- Explicit single-rounding `IR#fma(a, b, c)` intrinsic. -/
  | explicitIrFma
  /-- Exact-ring multiply-accumulate (`i64`/`u64` modular ring or exact ring). -/
  | exactRingMulAdd
  deriving DecidableEq, Repr

/-- Checked x86-64 FMA3 fusion gate decision. -/
inductive Fma3GateAction where
  /-- Emit hardware scalar FMA3 `vfmadd213sd` (single rounding). -/
  | emitVfmadd213sd
  /-- Emit exact single-rounding software `zed_rt_fma_f64` call (when `IR#fma` lacks HW FMA3). -/
  | emitSoftFmaCall
  /-- Emit strict IEEE-754 separate `vmulsd` + `vaddsd` (double rounding, non-contracting). -/
  | emitMulThenAdd
  /-- Emit exact-ring integer/ring MAC (bit-exact, no rounding). -/
  | emitExactRingMac
  /-- Fail-closed rejection (e.g., `@approx` requested inside `@cryptosafe`). -/
  | rejectCryptosafeApprox
  deriving DecidableEq, Repr

/-- Predicates characterizing the exact x86-64 FMA3 contraction gate. -/
def canFuseFloatMulAdd (pol : FusionPolicy) : Bool :=
  pol.floatMode == .approx && pol.security == .normal && pol.isa.hasScalarFma3

/-- Master x86-64 FMA3 fusion gate function mirroring `zedc`'s backend lowering rules:
    1. `exactRingMulAdd` -> always `emitExactRingMac` (bit-exact without `@approx`).
    2. `explicitIrFma` -> `emitVfmadd213sd` if `AVX+FMA3` available, else exact `emitSoftFmaCall`
       (`zed_rt_fma_f64`), NEVER degraded to double-rounded `emitMulThenAdd`.
    3. `defaultFloatMulAdd`:
       - Under `strictIeee`: ALWAYS `emitMulThenAdd` (FMA3 fusion strictly forbidden!).
       - Under `approx` + `cryptosafe`: `rejectCryptosafeApprox` (fail-closed!).
       - Under `approx` + `normal` + `AVX+FMA3`: `emitVfmadd213sd`.
       - Under `approx` + `normal` without `AVX+FMA3`: `emitMulThenAdd` (safe ISA fallback). -/
def x64Fma3Gate (pol : FusionPolicy) (origin : MulAddOrigin) : Fma3GateAction :=
  match origin with
  | .exactRingMulAdd => .emitExactRingMac
  | .explicitIrFma =>
    if pol.isa.hasScalarFma3 then .emitVfmadd213sd
    else .emitSoftFmaCall
  | .defaultFloatMulAdd =>
    match pol.floatMode, pol.security with
    | .strictIeee, _ => .emitMulThenAdd
    | .approx, .cryptosafe => .rejectCryptosafeApprox
    | .approx, .normal =>
      if pol.isa.hasScalarFma3 then .emitVfmadd213sd
      else .emitMulThenAdd

/-- Theorem 3.1: Necessary and sufficient condition for floating-point `mul + add` FMA3 fusion. -/
theorem canFuseFloatMulAdd_iff (pol : FusionPolicy) :
    canFuseFloatMulAdd pol = true ↔
      pol.floatMode = .approx ∧ pol.security = .normal ∧
      pol.isa.hasAvx = true ∧ pol.isa.hasFma3 = true := by
  unfold canFuseFloatMulAdd X64IsaFeatures.hasScalarFma3
  cases hM : pol.floatMode <;> cases hS : pol.security <;>
    cases hA : pol.isa.hasAvx <;> cases hF : pol.isa.hasFma3 <;> simp

/-- Theorem 3.2: Under default strict IEEE-754 mode, `defaultFloatMulAdd` ALWAYS lowers to
    `emitMulThenAdd` and NEVER emits `vfmadd213sd`, regardless of ISA features or security mode. -/
theorem strict_ieee_gate_forbids_fma3 (pol : FusionPolicy)
    (hStrict : pol.floatMode = .strictIeee) :
    x64Fma3Gate pol .defaultFloatMulAdd = .emitMulThenAdd ∧
    x64Fma3Gate pol .defaultFloatMulAdd ≠ .emitVfmadd213sd := by
  simp [x64Fma3Gate, hStrict]

/-- Theorem 3.3: Under `@cryptosafe`, `@approx` FMA3 contraction on `defaultFloatMulAdd`
    is always rejected fail-closed (`rejectCryptosafeApprox`). -/
theorem cryptosafe_gate_rejects_approx_fma3 (pol : FusionPolicy)
    (hApprox : pol.floatMode = .approx)
    (hCrypto : pol.security = .cryptosafe) :
    x64Fma3Gate pol .defaultFloatMulAdd = .rejectCryptosafeApprox := by
  simp [x64Fma3Gate, hApprox, hCrypto]

/-- Theorem 3.4: `x64Fma3Gate` emits `emitVfmadd213sd` for `defaultFloatMulAdd` if and only if
    `canFuseFloatMulAdd pol = true` (explicit `@approx`, non-`@cryptosafe`, `AVX + FMA3`). -/
theorem gate_defaultFloatMulAdd_eq_vfmadd_iff (pol : FusionPolicy) :
    x64Fma3Gate pol .defaultFloatMulAdd = .emitVfmadd213sd ↔
      canFuseFloatMulAdd pol = true := by
  unfold x64Fma3Gate canFuseFloatMulAdd X64IsaFeatures.hasScalarFma3
  cases hM : pol.floatMode <;> cases hS : pol.security <;>
    cases hA : pol.isa.hasAvx <;> cases hF : pol.isa.hasFma3 <;> simp

/-- Theorem 3.5: Explicit `IR#fma` NEVER degrades to double-rounded `emitMulThenAdd`
    (it always selects either hardware `vfmadd213sd` or exact software `zed_rt_fma_f64`). -/
theorem explicit_ir_fma_never_degrades_to_mul_add (pol : FusionPolicy) :
    x64Fma3Gate pol .explicitIrFma ≠ .emitMulThenAdd := by
  unfold x64Fma3Gate
  cases pol.isa.hasScalarFma3 <;> simp

/-- Theorem 3.6: Exact-ring multiply-add is ALWAYS admitted without `@approx`. -/
theorem exact_ring_always_admitted (pol : FusionPolicy) :
    x64Fma3Gate pol .exactRingMulAdd = .emitExactRingMac := rfl

/-! ============================================================================
    Part 4: Scalar Expression IR, x86-64 Lowering, and Bit-Exact Preservation
    ============================================================================ -/

/-- Scalar floating-point Zed IR expression tree with separate `f64Mul`/`f64Add`,
    explicit `f64MulAdd` fusion candidates, and explicit single-rounding `irFma`. -/
inductive F64IrExpr where
  | const  (v : F64Bits)
  | var    (idx : Nat)
  | add    (x y : F64IrExpr)
  | sub    (x y : F64IrExpr)
  | mul    (x y : F64IrExpr)
  /-- Source-level `a * b + c` (strict IEEE-754 double-rounding semantics by default). -/
  | mulAdd (a b c : F64IrExpr)
  /-- Explicit `IR#fma(a, b, c)` (single-rounding IEEE-754 FMA semantics). -/
  | irFma  (a b c : F64IrExpr)
  deriving DecidableEq, Repr

/-- Lowered x86-64 scalar floating-point machine expression tree. -/
inductive X64FpExpr where
  | const      (v : F64Bits)
  | reg        (idx : Nat)
  | vaddsd     (x y : X64FpExpr)
  | vsubsd     (x y : X64FpExpr)
  | vmulsd     (x y : X64FpExpr)
  /-- Hardware FMA3 instruction `vfmadd213sd` (single-rounding `RN(a * b + c)`). -/
  | vfmadd213sd (a b c : X64FpExpr)
  /-- Exact software `zed_rt_fma_f64(a, b, c)` call (single-rounding `RN(a * b + c)`). -/
  | callSoftFma (a b c : X64FpExpr)
  deriving DecidableEq, Repr

/-- Reference operational semantics of Zed `F64IrExpr` under IEEE-754 oracle `ops`. -/
def evalF64Ir (ops : IeeeF64Ops) (env : Nat → F64Bits) : F64IrExpr → F64Bits
  | .const v      => v
  | .var i        => env i
  | .add x y      => ops.add (evalF64Ir ops env x) (evalF64Ir ops env y)
  | .sub x y      => ops.sub (evalF64Ir ops env x) (evalF64Ir ops env y)
  | .mul x y      => ops.mul (evalF64Ir ops env x) (evalF64Ir ops env y)
  | .mulAdd a b c => ops.add (ops.mul (evalF64Ir ops env a) (evalF64Ir ops env b))
                             (evalF64Ir ops env c)
  | .irFma a b c  => ops.fma (evalF64Ir ops env a) (evalF64Ir ops env b) (evalF64Ir ops env c)

/-- Operational semantics of lowered x86-64 `X64FpExpr` under IEEE-754 oracle `ops`.
    Both hardware `vfmadd213sd` and exact software `zed_rt_fma_f64` implement `ops.fma`. -/
def evalX64Fp (ops : IeeeF64Ops) (env : Nat → F64Bits) : X64FpExpr → F64Bits
  | .const v           => v
  | .reg i             => env i
  | .vaddsd x y        => ops.add (evalX64Fp ops env x) (evalX64Fp ops env y)
  | .vsubsd x y        => ops.sub (evalX64Fp ops env x) (evalX64Fp ops env y)
  | .vmulsd x y        => ops.mul (evalX64Fp ops env x) (evalX64Fp ops env y)
  | .vfmadd213sd a b c => ops.fma (evalX64Fp ops env a) (evalX64Fp ops env b) (evalX64Fp ops env c)
  | .callSoftFma a b c => ops.fma (evalX64Fp ops env a) (evalX64Fp ops env b) (evalX64Fp ops env c)

/-- Predicate: `F64IrExpr` contains no explicit `IR#fma` nodes. -/
def noExplicitIrFma : F64IrExpr → Bool
  | .const _      => true
  | .var _        => true
  | .add x y      => noExplicitIrFma x && noExplicitIrFma y
  | .sub x y      => noExplicitIrFma x && noExplicitIrFma y
  | .mul x y      => noExplicitIrFma x && noExplicitIrFma y
  | .mulAdd a b c => noExplicitIrFma a && noExplicitIrFma b && noExplicitIrFma c
  | .irFma _ _ _  => false

/-- Predicate: lowered `X64FpExpr` contains ZERO hardware `vfmadd213sd` instructions. -/
def hasNoVfmadd : X64FpExpr → Bool
  | .const _           => true
  | .reg _             => true
  | .vaddsd x y        => hasNoVfmadd x && hasNoVfmadd y
  | .vsubsd x y        => hasNoVfmadd x && hasNoVfmadd y
  | .vmulsd x y        => hasNoVfmadd x && hasNoVfmadd y
  | .vfmadd213sd _ _ _ => false
  | .callSoftFma a b c => hasNoVfmadd a && hasNoVfmadd b && hasNoVfmadd c

/-- Predicate: every hardware `vfmadd213sd` in `X64FpExpr` is ISA-legal for `isa`. -/
def x64IsaLegal (isa : X64IsaFeatures) : X64FpExpr → Bool
  | .const _           => true
  | .reg _             => true
  | .vaddsd x y        => x64IsaLegal isa x && x64IsaLegal isa y
  | .vsubsd x y        => x64IsaLegal isa x && x64IsaLegal isa y
  | .vmulsd x y        => x64IsaLegal isa x && x64IsaLegal isa y
  | .vfmadd213sd a b c => isa.hasScalarFma3 && x64IsaLegal isa a && x64IsaLegal isa b && x64IsaLegal isa c
  | .callSoftFma a b c => x64IsaLegal isa a && x64IsaLegal isa b && x64IsaLegal isa c

/-- Checked x86-64 lowering pass governed by `x64Fma3Gate`.
    Returns `none` (fail-closed) if `@approx` FMA3 contraction is attempted inside `@cryptosafe`. -/
def lowerF64Ir (pol : FusionPolicy) : F64IrExpr → Option X64FpExpr
  | .const v => some (.const v)
  | .var i   => some (.reg i)
  | .add x y =>
    match lowerF64Ir pol x, lowerF64Ir pol y with
    | some lx, some ly => some (.vaddsd lx ly)
    | _, _ => none
  | .sub x y =>
    match lowerF64Ir pol x, lowerF64Ir pol y with
    | some lx, some ly => some (.vsubsd lx ly)
    | _, _ => none
  | .mul x y =>
    match lowerF64Ir pol x, lowerF64Ir pol y with
    | some lx, some ly => some (.vmulsd lx ly)
    | _, _ => none
  | .mulAdd a b c =>
    match lowerF64Ir pol a, lowerF64Ir pol b, lowerF64Ir pol c with
    | some la, some lb, some lc =>
      match x64Fma3Gate pol .defaultFloatMulAdd with
      | .emitVfmadd213sd => some (.vfmadd213sd la lb lc)
      | .emitMulThenAdd  => some (.vaddsd (.vmulsd la lb) lc)
      | _                => none
    | _, _, _ => none
  | .irFma a b c =>
    match lowerF64Ir pol a, lowerF64Ir pol b, lowerF64Ir pol c with
    | some la, some lb, some lc =>
      match x64Fma3Gate pol .explicitIrFma with
      | .emitVfmadd213sd => some (.vfmadd213sd la lb lc)
      | .emitSoftFmaCall => some (.callSoftFma la lb lc)
      | _                => none
    | _, _, _ => none

/-- Theorem 4.1 (Totality under Strict IEEE-754): Under default `strictIeee`, `lowerF64Ir`
    always succeeds (`some lx`) for every `F64IrExpr`. -/
theorem lowerF64Ir_strict_total (pol : FusionPolicy) (hStrict : pol.floatMode = .strictIeee)
    (e : F64IrExpr) : ∃ lx, lowerF64Ir pol e = some lx := by
  induction e with
  | const v => exact ⟨.const v, rfl⟩
  | var i => exact ⟨.reg i, rfl⟩
  | add x y ihx ihy =>
    rcases ihx with ⟨lx, hx⟩
    rcases ihy with ⟨ly, hy⟩
    exact ⟨.vaddsd lx ly, by simp [lowerF64Ir, hx, hy]⟩
  | sub x y ihx ihy =>
    rcases ihx with ⟨lx, hx⟩
    rcases ihy with ⟨ly, hy⟩
    exact ⟨.vsubsd lx ly, by simp [lowerF64Ir, hx, hy]⟩
  | mul x y ihx ihy =>
    rcases ihx with ⟨lx, hx⟩
    rcases ihy with ⟨ly, hy⟩
    exact ⟨.vmulsd lx ly, by simp [lowerF64Ir, hx, hy]⟩
  | mulAdd a b c iha ihb ihc =>
    rcases iha with ⟨la, ha⟩
    rcases ihb with ⟨lb, hb⟩
    rcases ihc with ⟨lc, hc⟩
    exact ⟨.vaddsd (.vmulsd la lb) lc, by simp [lowerF64Ir, ha, hb, hc, x64Fma3Gate, hStrict]⟩
  | irFma a b c iha ihb ihc =>
    rcases iha with ⟨la, ha⟩
    rcases ihb with ⟨lb, hb⟩
    rcases ihc with ⟨lc, hc⟩
    cases hIsa : pol.isa.hasScalarFma3
    · exact ⟨.callSoftFma la lb lc, by simp [lowerF64Ir, ha, hb, hc, x64Fma3Gate, hIsa]⟩
    · exact ⟨.vfmadd213sd la lb lc, by simp [lowerF64Ir, ha, hb, hc, x64Fma3Gate, hIsa]⟩

/-- Theorem 4.2 (Master Strict IEEE-754 Bit-Exact Soundness):
    Under default `strictIeee`, for EVERY parametric IEEE-754 oracle `ops`, EVERY ISA profile,
    EVERY register environment `env`, and EVERY `F64IrExpr` (including `mulAdd` AND explicit
    `IR#fma`), the lowered x86-64 program evaluates bit-for-bit identically to the IR semantics. -/
theorem lowerF64Ir_strict_bit_exact_sound (pol : FusionPolicy)
    (hStrict : pol.floatMode = .strictIeee)
    (ops : IeeeF64Ops) (env : Nat → F64Bits)
    (e : F64IrExpr) (lx : X64FpExpr)
    (hLower : lowerF64Ir pol e = some lx) :
    evalX64Fp ops env lx = evalF64Ir ops env e := by
  induction e generalizing lx with
  | const v =>
    simp [lowerF64Ir] at hLower
    subst hLower; rfl
  | var i =>
    simp [lowerF64Ir] at hLower
    subst hLower; rfl
  | add x y ihx ihy =>
    simp only [lowerF64Ir] at hLower
    cases hx : lowerF64Ir pol x with
    | none => simp [hx] at hLower
    | some lx' =>
      cases hy : lowerF64Ir pol y with
      | none => simp [hx, hy] at hLower
      | some ly' =>
        simp [hx, hy] at hLower
        subst hLower
        simp [evalX64Fp, evalF64Ir, ihx lx' hx, ihy ly' hy]
  | sub x y ihx ihy =>
    simp only [lowerF64Ir] at hLower
    cases hx : lowerF64Ir pol x with
    | none => simp [hx] at hLower
    | some lx' =>
      cases hy : lowerF64Ir pol y with
      | none => simp [hx, hy] at hLower
      | some ly' =>
        simp [hx, hy] at hLower
        subst hLower
        simp [evalX64Fp, evalF64Ir, ihx lx' hx, ihy ly' hy]
  | mul x y ihx ihy =>
    simp only [lowerF64Ir] at hLower
    cases hx : lowerF64Ir pol x with
    | none => simp [hx] at hLower
    | some lx' =>
      cases hy : lowerF64Ir pol y with
      | none => simp [hx, hy] at hLower
      | some ly' =>
        simp [hx, hy] at hLower
        subst hLower
        simp [evalX64Fp, evalF64Ir, ihx lx' hx, ihy ly' hy]
  | mulAdd a b c iha ihb ihc =>
    simp only [lowerF64Ir, x64Fma3Gate, hStrict] at hLower
    cases ha : lowerF64Ir pol a with
    | none => simp [ha] at hLower
    | some la =>
      cases hb : lowerF64Ir pol b with
      | none => simp [ha, hb] at hLower
      | some lb =>
        cases hc : lowerF64Ir pol c with
        | none => simp [ha, hb, hc] at hLower
        | some lc =>
          simp [ha, hb, hc] at hLower
          subst hLower
          simp [evalX64Fp, evalF64Ir, iha la ha, ihb lb hb, ihc lc hc]
  | irFma a b c iha ihb ihc =>
    simp only [lowerF64Ir, x64Fma3Gate] at hLower
    cases ha : lowerF64Ir pol a with
    | none => simp [ha] at hLower
    | some la =>
      cases hb : lowerF64Ir pol b with
      | none => simp [ha, hb] at hLower
      | some lb =>
        cases hc : lowerF64Ir pol c with
        | none => simp [ha, hb, hc] at hLower
        | some lc =>
          cases hIsa : pol.isa.hasScalarFma3 <;> simp [ha, hb, hc, hIsa] at hLower <;>
            (subst hLower; simp [evalX64Fp, evalF64Ir, iha la ha, ihb lb hb, ihc lc hc])

/-- Theorem 4.3 (Zero Unsolicited FMA3 Contraction):
    Under default `strictIeee`, any IR expression with `noExplicitIrFma e = true` lowers to
    an x86-64 program containing ZERO `vfmadd213sd` instructions, even on AVX2+FMA3/AVX-512 CPUs. -/
theorem lowerF64Ir_strict_emits_no_vfmadd (pol : FusionPolicy)
    (hStrict : pol.floatMode = .strictIeee)
    (e : F64IrExpr) (hNoFma : noExplicitIrFma e = true)
    (lx : X64FpExpr) (hLower : lowerF64Ir pol e = some lx) :
    hasNoVfmadd lx = true := by
  induction e generalizing lx with
  | const v =>
    simp [lowerF64Ir] at hLower; subst hLower; rfl
  | var i =>
    simp [lowerF64Ir] at hLower; subst hLower; rfl
  | add x y ihx ihy =>
    simp only [noExplicitIrFma, Bool.and_eq_true] at hNoFma
    simp only [lowerF64Ir] at hLower
    cases hx : lowerF64Ir pol x with
    | none => simp [hx] at hLower
    | some lx' =>
      cases hy : lowerF64Ir pol y with
      | none => simp [hx, hy] at hLower
      | some ly' =>
        simp [hx, hy] at hLower; subst hLower
        simp [hasNoVfmadd, ihx hNoFma.1 lx' hx, ihy hNoFma.2 ly' hy]
  | sub x y ihx ihy =>
    simp only [noExplicitIrFma, Bool.and_eq_true] at hNoFma
    simp only [lowerF64Ir] at hLower
    cases hx : lowerF64Ir pol x with
    | none => simp [hx] at hLower
    | some lx' =>
      cases hy : lowerF64Ir pol y with
      | none => simp [hx, hy] at hLower
      | some ly' =>
        simp [hx, hy] at hLower; subst hLower
        simp [hasNoVfmadd, ihx hNoFma.1 lx' hx, ihy hNoFma.2 ly' hy]
  | mul x y ihx ihy =>
    simp only [noExplicitIrFma, Bool.and_eq_true] at hNoFma
    simp only [lowerF64Ir] at hLower
    cases hx : lowerF64Ir pol x with
    | none => simp [hx] at hLower
    | some lx' =>
      cases hy : lowerF64Ir pol y with
      | none => simp [hx, hy] at hLower
      | some ly' =>
        simp [hx, hy] at hLower; subst hLower
        simp [hasNoVfmadd, ihx hNoFma.1 lx' hx, ihy hNoFma.2 ly' hy]
  | mulAdd a b c iha ihb ihc =>
    simp only [noExplicitIrFma, Bool.and_eq_true] at hNoFma
    simp only [lowerF64Ir, x64Fma3Gate, hStrict] at hLower
    cases ha : lowerF64Ir pol a with
    | none => simp [ha] at hLower
    | some la =>
      cases hb : lowerF64Ir pol b with
      | none => simp [ha, hb] at hLower
      | some lb =>
        cases hc : lowerF64Ir pol c with
        | none => simp [ha, hb, hc] at hLower
        | some lc =>
          simp [ha, hb, hc] at hLower; subst hLower
          simp [hasNoVfmadd, iha hNoFma.1.1 la ha, ihb hNoFma.1.2 lb hb, ihc hNoFma.2 lc hc]
  | irFma _ _ _ =>
    simp [noExplicitIrFma] at hNoFma

/-- Theorem 4.4 (Universal ISA Legality):
    Every successfully lowered x86-64 expression only emits `vfmadd213sd` when `pol.isa.hasScalarFma3`
    is `true` (never causes `#UD` illegal-instruction trap on baseline CPUs). -/
theorem lowerF64Ir_isa_legal (pol : FusionPolicy) (e : F64IrExpr) (lx : X64FpExpr)
    (hLower : lowerF64Ir pol e = some lx) :
    x64IsaLegal pol.isa lx = true := by
  induction e generalizing lx with
  | const v => simp [lowerF64Ir] at hLower; subst hLower; rfl
  | var i => simp [lowerF64Ir] at hLower; subst hLower; rfl
  | add x y ihx ihy =>
    simp only [lowerF64Ir] at hLower
    cases hx : lowerF64Ir pol x with
    | none => simp [hx] at hLower
    | some lx' =>
      cases hy : lowerF64Ir pol y with
      | none => simp [hx, hy] at hLower
      | some ly' =>
        simp [hx, hy] at hLower; subst hLower
        simp [x64IsaLegal, ihx lx' hx, ihy ly' hy]
  | sub x y ihx ihy =>
    simp only [lowerF64Ir] at hLower
    cases hx : lowerF64Ir pol x with
    | none => simp [hx] at hLower
    | some lx' =>
      cases hy : lowerF64Ir pol y with
      | none => simp [hx, hy] at hLower
      | some ly' =>
        simp [hx, hy] at hLower; subst hLower
        simp [x64IsaLegal, ihx lx' hx, ihy ly' hy]
  | mul x y ihx ihy =>
    simp only [lowerF64Ir] at hLower
    cases hx : lowerF64Ir pol x with
    | none => simp [hx] at hLower
    | some lx' =>
      cases hy : lowerF64Ir pol y with
      | none => simp [hx, hy] at hLower
      | some ly' =>
        simp [hx, hy] at hLower; subst hLower
        simp [x64IsaLegal, ihx lx' hx, ihy ly' hy]
  | mulAdd a b c iha ihb ihc =>
    simp only [lowerF64Ir] at hLower
    cases ha : lowerF64Ir pol a with
    | none => simp [ha] at hLower
    | some la =>
      cases hb : lowerF64Ir pol b with
      | none => simp [ha, hb] at hLower
      | some lb =>
        cases hc : lowerF64Ir pol c with
        | none => simp [ha, hb, hc] at hLower
        | some lc =>
          simp only [ha, hb, hc] at hLower
          cases hGate : x64Fma3Gate pol .defaultFloatMulAdd <;> simp [hGate] at hLower
          · subst hLower
            have hCan : canFuseFloatMulAdd pol = true :=
              (gate_defaultFloatMulAdd_eq_vfmadd_iff pol).mp hGate
            have hIsa : pol.isa.hasScalarFma3 = true := by
              have ⟨_, _, hA, hF⟩ := (canFuseFloatMulAdd_iff pol).mp hCan
              simp [X64IsaFeatures.hasScalarFma3, hA, hF]
            simp [x64IsaLegal, hIsa, iha la ha, ihb lb hb, ihc lc hc]
          · subst hLower
            simp [x64IsaLegal, iha la ha, ihb lb hb, ihc lc hc]
  | irFma a b c iha ihb ihc =>
    simp only [lowerF64Ir, x64Fma3Gate] at hLower
    cases ha : lowerF64Ir pol a with
    | none => simp [ha] at hLower
    | some la =>
      cases hb : lowerF64Ir pol b with
      | none => simp [ha, hb] at hLower
      | some lb =>
        cases hc : lowerF64Ir pol c with
        | none => simp [ha, hb, hc] at hLower
        | some lc =>
          cases hIsa : pol.isa.hasScalarFma3 <;> simp [ha, hb, hc, hIsa] at hLower <;>
            (subst hLower; simp [x64IsaLegal, hIsa, iha la ha, ihb lb hb, ihc lc hc])

/-- Theorem 4.5 (Explicit `IR#fma` Hardware vs. Software Fallback Bit-Exact Equivalence):
    Lowering `IR#fma(a, b, c)` on an AVX+FMA3 host (`vfmadd213sd`) and on a baseline non-FMA3
    host (`callSoftFma` = `zed_rt_fma_f64`) produce bit-for-bit identical results. -/
theorem irFma_hw_sw_bit_exact_equiv (ops : IeeeF64Ops) (env : Nat → F64Bits)
    (a b c : F64IrExpr) (lHw lSw : X64FpExpr)
    (hHw : lowerF64Ir { isa := isaV3Avx2Fma3, floatMode := .strictIeee, security := .normal }
             (.irFma a b c) = some lHw)
    (hSw : lowerF64Ir { isa := isaBaselineX64, floatMode := .strictIeee, security := .normal }
             (.irFma a b c) = some lSw) :
    evalX64Fp ops env lHw = evalX64Fp ops env lSw := by
  rw [lowerF64Ir_strict_bit_exact_sound _ rfl ops env (.irFma a b c) lHw hHw]
  rw [lowerF64Ir_strict_bit_exact_sound _ rfl ops env (.irFma a b c) lSw hSw]

/-! ============================================================================
    Part 5: 256-Bit AVX2 4-Lane (`Ymm4F64`) FMA3 Gate & VEX3 Encoding Model
    ============================================================================ -/

/-- 256-bit AVX2 `ymm` register holding 4 IEEE-754 binary64 lanes. -/
abbrev Ymm4F64 := Fin 4 → F64Bits

/-- Lane-wise strict IEEE-754 `vmulpd` + `vaddpd` (non-contracting). -/
def avx2VmulpdVaddpd (ops : IeeeF64Ops) (a b c : Ymm4F64) : Ymm4F64 :=
  fun k => ops.add (ops.mul (a k) (b k)) (c k)

/-- Lane-wise single-rounding AVX2 FMA3 `vfmadd231pd` (`RN(a_k * b_k + c_k)`). -/
def avx2Vfmadd231pd (ops : IeeeF64Ops) (a b c : Ymm4F64) : Ymm4F64 :=
  fun k => ops.fma (a k) (b k) (c k)

/-- Checked 4-lane AVX2 lowering of `a * b + c` mirroring `avx512_swar.zed::lower_mul_add_pd`
    and `simd_avx2_lower.zed`. -/
def lowerAvx2MulAdd (pol : FusionPolicy) (ops : IeeeF64Ops) (a b c : Ymm4F64) : Option Ymm4F64 :=
  match pol.floatMode, pol.security with
  | .strictIeee, _ => some (avx2VmulpdVaddpd ops a b c)
  | .approx, .cryptosafe => none
  | .approx, .normal =>
    if pol.isa.hasVec256Fma3 then some (avx2Vfmadd231pd ops a b c)
    else some (avx2VmulpdVaddpd ops a b c)

/-- Theorem 5.1 (4-Lane AVX2 Strict IEEE-754 Bit-Exact Lane Homomorphism):
    Under `strictIeee`, `lowerAvx2MulAdd` matches scalar IEEE-754 `mul + add` bit-for-bit on
    every lane `k : Fin 4`, never contracting to `vfmadd231pd`. -/
theorem lowerAvx2MulAdd_strict_lane_bit_exact (pol : FusionPolicy)
    (hStrict : pol.floatMode = .strictIeee)
    (ops : IeeeF64Ops) (a b c : Ymm4F64) :
    ∃ out, lowerAvx2MulAdd pol ops a b c = some out ∧
           ∀ k : Fin 4, out k = ops.add (ops.mul (a k) (b k)) (c k) := by
  exact ⟨avx2VmulpdVaddpd ops a b c, by simp [lowerAvx2MulAdd, hStrict], fun _ => rfl⟩

/-- Exact x86-64 VEX3 5-byte encoding of `vfmadd213sd xmm0, xmm1, xmm2` (`C4 E2 F1 A9 C2`),
    mirroring `zed/backend/x64/intrinsics.zed` (`x64_emit_ti_vfmadd213sd_fn`). -/
def vex3Vfmadd213sd_xmm0_1_2 : List UInt8 := [0xC4, 0xE2, 0xF1, 0xA9, 0xC2]

/-- Exact x86-64 VEX3 5-byte encoding of `vfmadd231pd ymm1, ymm2, ymm3` (`C4 E2 ED B8 CB`),
    mirroring `zed/backend/x64_full/avx512_swar_test.zed`. -/
def vex3Vfmadd231pd_ymm1_2_3 : List UInt8 := [0xC4, 0xE2, 0xED, 0xB8, 0xCB]

/-- Exact x86-64 VEX2 non-contracting `vmulsd xmm0, xmm0, xmm1` + `vaddsd xmm0, xmm0, xmm2`. -/
def vex2VmulsdVaddsd_xmm0_1_2 : List UInt8 := [0xC5, 0xFB, 0x59, 0xC1, 0xC5, 0xFB, 0x58, 0xC2]

/-- Byte-level FMA3 instruction detector (VEX3 `0xC4`, map `0F38` = `m-mmmm = 0x02`,
    and FMA3 opcodes `0xA9` `vfmadd213sd` or `0xB8` `vfmadd231pd`). -/
def isVex3Fma3Opcode : List UInt8 → Bool
  | 0xC4 :: b1 :: _ :: opc :: _ =>
    (b1 &&& 0x1F) == 0x02 && (opc == 0xA9 || opc == 0xB8)
  | _ => false

theorem vex3_vfmadd213sd_detected : isVex3Fma3Opcode vex3Vfmadd213sd_xmm0_1_2 = true := by decide
theorem vex3_vfmadd231pd_detected : isVex3Fma3Opcode vex3Vfmadd231pd_ymm1_2_3 = true := by decide
theorem vex2_mul_add_not_fma3     : isVex3Fma3Opcode vex2VmulsdVaddsd_xmm0_1_2 = false := by decide

/-- Checked byte-level x86-64 scalar `a * b + c` emitter governed by `x64Fma3Gate`. -/
def emitScalarMulAddBytes (pol : FusionPolicy) (origin : MulAddOrigin) : Option (List UInt8) :=
  match x64Fma3Gate pol origin with
  | .emitVfmadd213sd => some vex3Vfmadd213sd_xmm0_1_2
  | .emitMulThenAdd  => some vex2VmulsdVaddsd_xmm0_1_2
  | _                => none

theorem emitScalarMulAddBytes_strict_never_fma3 (pol : FusionPolicy)
    (hStrict : pol.floatMode = .strictIeee) :
    ∃ bs, emitScalarMulAddBytes pol .defaultFloatMulAdd = some bs ∧
          isVex3Fma3Opcode bs = false := by
  exact ⟨vex2VmulsdVaddsd_xmm0_1_2, by simp [emitScalarMulAddBytes, x64Fma3Gate, hStrict], by decide⟩

/-! ============================================================================
    Part 6: Concrete Executable Witnesses (`decide`/`rfl`) & Negative Controls
    ============================================================================ -/

/-- **NC1 (Single-Rounding vs. Double-Rounding FMA3 Contraction Counterexample)**:
    For `a = 1 + 2^-52`, `b = 1 - 2^-52`, `c = -1.0`, the exact product is `1 - 2^-104`:
    - Default IEEE-754 `RN(RN(a * b) + c)` rounds `1 - 2^-104` to `1.0`, then `1.0 + (-1.0) = +0.0`.
    - Fused `vfmadd213sd` `RN(a * b + c)` cancels `1` and `-1` exactly before rounding, yielding `-2^-104`.
    Computed directly from the executable IEEE-754 RNE definition (`roundDyadicToF64`)! -/
theorem nc1_double_round_mul_is_one :
    ieeeRneMul f64OnePlusEps f64OneMinusEps = f64One := by rfl

theorem nc1_double_round_mulAdd_is_posZero :
    ieeeRneAdd (ieeeRneMul f64OnePlusEps f64OneMinusEps) f64NegOne = f64PosZero := by rfl

theorem nc1_single_round_fma_is_neg2PowNeg104 :
    ieeeRneFma f64OnePlusEps f64OneMinusEps f64NegOne = f64Neg2PowNeg104 := by rfl

theorem nc1_fma_contraction_breaks_strict_ieee :
    ieeeRneAdd (ieeeRneMul f64OnePlusEps f64OneMinusEps) f64NegOne ≠
    ieeeRneFma f64OnePlusEps f64OneMinusEps f64NegOne := by decide

/-- **NC1 (End-to-End IR vs. Ungated FMA3 Refutation)**:
    An ungated x86-64 lowering that fuses `mulAdd` into `vfmadd213sd` on default IEEE-754 floats
    violates bit-exact semantic preservation. -/
theorem nc1_ungated_fma_fusion_unsound :
    ∃ (e : F64IrExpr) (env : Nat → F64Bits),
      evalX64Fp rneOps env (.vfmadd213sd (.reg 0) (.reg 1) (.reg 2)) ≠
      evalF64Ir rneOps env e ∧
      e = .mulAdd (.var 0) (.var 1) (.var 2) := by
  let env : Nat → F64Bits := fun
    | 0 => f64OnePlusEps
    | 1 => f64OneMinusEps
    | _ => f64NegOne
  refine ⟨.mulAdd (.var 0) (.var 1) (.var 2), env, ?_, rfl⟩
  decide

/-- **NC2 (IEEE-754 Non-Associativity Counterexample #1 — Ties-to-Even Absorption)**:
    For `x = 2^53`, `y = 1.0`, `z = 1.0`:
    - `(2^53 + 1.0) + 1.0 = 2^53 + 1.0 = 2^53` (`0x4340000000000000`),
    - `2^53 + (1.0 + 1.0) = 2^53 + 2.0 = 2^53 + 2` (`0x4340000000000001`). -/
theorem nc2_ieee_add_left_assoc_absorbs :
    ieeeRneAdd (ieeeRneAdd f64TwoPow53 f64One) f64One = f64TwoPow53 := by rfl

theorem nc2_ieee_add_right_assoc_increments :
    ieeeRneAdd f64TwoPow53 (ieeeRneAdd f64One f64One) = f64TwoPow53Plus2 := by rfl

theorem nc2_ieee_float_non_associative_absorption :
    ieeeRneAdd (ieeeRneAdd f64TwoPow53 f64One) f64One ≠
    ieeeRneAdd f64TwoPow53 (ieeeRneAdd f64One f64One) := by decide

/-- **NC3 (IEEE-754 Non-Associativity Counterexample #2 — Catastrophic Cancellation)**:
    For `x = 1.0`, `y = -1.0`, `z = 2^-54`:
    - `(1.0 + (-1.0)) + 2^-54 = +0.0 + 2^-54 = 2^-54` (`0x3C90000000000000`),
    - `1.0 + ((-1.0) + 2^-54) = 1.0 + (-1.0) = +0.0` (`0x0000000000000000`). -/
theorem nc3_ieee_cancel_left_assoc :
    ieeeRneAdd (ieeeRneAdd f64One f64NegOne) f64TwoPowNeg54 = f64TwoPowNeg54 := by rfl

theorem nc3_ieee_cancel_right_assoc :
    ieeeRneAdd f64One (ieeeRneAdd f64NegOne f64TwoPowNeg54) = f64PosZero := by rfl

theorem nc3_ieee_float_non_associative_cancellation :
    ieeeRneAdd (ieeeRneAdd f64One f64NegOne) f64TwoPowNeg54 ≠
    ieeeRneAdd f64One (ieeeRneAdd f64NegOne f64TwoPowNeg54) := by decide

/-- **NC4 (Dot-Product / MulAdd Reassociation Counterexample)**:
    Reassociating `((2^53 * 1 + 1 * 1) + 1 * 1)` into `2^53 * 1 + (1 * 1 + 1 * 1)`
    changes the bit-level result from `2^53` to `2^53 + 2`. -/
theorem nc4_dot_product_reassociation_breaks_bit_exact :
    let eLeft : F64IrExpr :=
      .mulAdd (.const f64One) (.const f64One)
        (.mulAdd (.const f64One) (.const f64One) (.mul (.const f64TwoPow53) (.const f64One)))
    let eRight : F64IrExpr :=
      .add (.mul (.const f64TwoPow53) (.const f64One))
        (.mulAdd (.const f64One) (.const f64One) (.mul (.const f64One) (.const f64One)))
    evalF64Ir rneOps (fun _ => f64PosZero) eLeft ≠
    evalF64Ir rneOps (fun _ => f64PosZero) eRight := by decide

/-- **NC5 (Degrading Explicit `IR#fma` to `vmulsd + vaddsd` Without FMA3 Is Unsound)**:
    When `hasFma3 = false`, replacing `IR#fma(1 + 2^-52, 1 - 2^-52, -1.0)` with `vmulsd + vaddsd`
    produces `+0.0 ≠ -2^-104`; only `callSoftFma` (`zed_rt_fma_f64`) preserves bit-exactness. -/
theorem nc5_ir_fma_fallback_must_be_exact_soft_fma :
    let env : Nat → F64Bits := fun
      | 0 => f64OnePlusEps
      | 1 => f64OneMinusEps
      | _ => f64NegOne
    evalX64Fp rneOps env (.vaddsd (.vmulsd (.reg 0) (.reg 1)) (.reg 2)) ≠
    evalF64Ir rneOps env (.irFma (.var 0) (.var 1) (.var 2)) ∧
    evalX64Fp rneOps env (.callSoftFma (.reg 0) (.reg 1) (.reg 2)) =
    evalF64Ir rneOps env (.irFma (.var 0) (.var 1) (.var 2)) := by
  decide

/-- **NC6 (`@cryptosafe` Rejects `@approx` FMA3 Fusion Even on AVX-512+FMA3 Hosts)**: -/
theorem nc6_cryptosafe_blocks_approx_even_with_v4_isa :
    let pol : FusionPolicy := { isa := isaV4Avx512Fma3, floatMode := .approx, security := .cryptosafe }
    x64Fma3Gate pol .defaultFloatMulAdd = .rejectCryptosafeApprox ∧
    lowerF64Ir pol (.mulAdd (.var 0) (.var 1) (.var 2)) = none := by
  decide

/-- **NC7 (Missing `AVX` or Missing `FMA3` Forbids Hardware `vfmadd213sd`)**: -/
theorem nc7_missing_avx_or_fma3_forbids_hw_fma :
    x64Fma3Gate { isa := isaAvxNoFma3, floatMode := .approx, security := .normal } .defaultFloatMulAdd =
      .emitMulThenAdd ∧
    x64Fma3Gate { isa := isaFma3NoAvx, floatMode := .approx, security := .normal } .defaultFloatMulAdd =
      .emitMulThenAdd ∧
    x64Fma3Gate { isa := isaAvxNoFma3, floatMode := .strictIeee, security := .normal } .explicitIrFma =
      .emitSoftFmaCall ∧
    x64Fma3Gate { isa := isaFma3NoAvx, floatMode := .strictIeee, security := .normal } .explicitIrFma =
      .emitSoftFmaCall := by
  decide

/-- **Positive Executable Witnesses**:
    1. Strict IEEE-754 on V3+ (`AVX+AVX2+FMA3`): `defaultFloatMulAdd -> emitMulThenAdd`, `explicitIrFma -> emitVfmadd213sd`.
    2. Explicit `@approx` on V3+ (`normal`): `defaultFloatMulAdd -> emitVfmadd213sd`.
    3. Exact-ring `UInt64` wrapping MAC: bit-exact under 64-bit modular overflow. -/
theorem witness_gate_decisions_and_exact_ring :
    x64Fma3Gate { isa := isaV3Avx2Fma3, floatMode := .strictIeee, security := .normal } .defaultFloatMulAdd =
      .emitMulThenAdd ∧
    x64Fma3Gate { isa := isaV3Avx2Fma3, floatMode := .strictIeee, security := .normal } .explicitIrFma =
      .emitVfmadd213sd ∧
    x64Fma3Gate { isa := isaV3Avx2Fma3, floatMode := .approx, security := .normal } .defaultFloatMulAdd =
      .emitVfmadd213sd ∧
    x64Fma3Gate { isa := isaBaselineX64, floatMode := .strictIeee, security := .normal } .exactRingMulAdd =
      .emitExactRingMac ∧
    u64Fma 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 0x0000000000000001 =
    u64MulAdd 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 0x0000000000000001 := by
  decide

end ZedVerify.W92.X64Fma3ApproxGateBitExactSound
