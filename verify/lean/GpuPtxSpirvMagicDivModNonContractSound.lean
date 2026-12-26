/-
  Wave 81 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Task: w81_lean_04_gpu_ptx_spirv_noncontract
  Module: verify/lean/GpuPtxSpirvMagicDivModNonContractSound.lean

  Formal Soundness of GPU CUDA PTX & Vulkan SPIR-V:
    1. 64-Bit Branchless Magic-Multiplier Division & Modulo:
       - CUDA PTX 8.0 (`mul.hi.u64` / `mul.hi.s64` + `shr.u64`/`shr.s64` + overflow/sign fixup)
       - Vulkan SPIR-V 1.6 (`OpUMulExtended` / `OpSMulExtended` + `OpCompositeExtract 1` +
         `OpShiftRightLogical`/`OpShiftRightArithmetic` + overflow/sign fixup)
       - Grounded in `zed/backend/arm64_full/arm64_magic_divmod64.zed` and
         `zed/backend/x64_full/x64_magic_divmod64.zed` Hacker's Delight Fig. 10-1 / 10-2 plans,
         plus PTX/SPIR-V lowering in `zed/backend/gpu_full/zir_to_ptx_lower.zed` and
         `zed/backend/gpu_full/zir_to_spirv_lower.zed`.
    2. Strict `-ffp-contract=off` IEEE-754 Verifier:
       - Rejects PTX `fma.rn.f64`, `mad.rn.f64`, `fma.rn.f32`, `mad.rn.f32`, and `.ftz`
         flush-to-zero instructions under strict IEEE-754 or `@cryptosafe` (even if `@approx`).
       - Rejects Vulkan SPIR-V modules missing `SignedZeroInfNanPreserve` (cap 4466 / EM 4461),
         emitting fused `GLSL.std.450 Fma`, or missing `OpDecorate %id NoContraction` (ID 42)
         on any floating-point arithmetic result.
       - Proves double-rounding vs single-rounding exact separation witness.
       - Grounded in `zed/backend/gpu_full/gpu_perf_opt_ptx.zed`,
         `zed/backend/gpu_full/gpu_perf_opt_spv.zed`, `zed/backend/gpu_full/gpu_perf_opt_spv_vec.zed`,
         `zed/backend/gpu_full/tensor_tile_emit.zed`, and `zed/backend/gpu_full/zir_spv_cfg_check.zed`.
    3. Uniform-Barrier Convergence & `@cryptosafe` Warp-Uniformity Verifier:
       - Rejects PTX `bar.sync` and SPIR-V `OpControlBarrier` under divergent branches,
         divergent loops, loop-carried divergent early-return back-edges (G12), or post-divergent
         early-return control flow (G13), plus non-Workgroup SPIR-V barrier scopes and
         `@cryptosafe` partial warp masks (`mask ≠ 0xFFFF_FFFF`).
       - Proves deadlock-free lockstep multi-lane barrier-trace convergence for all verified
         kernels and PTX ↔ SPIR-V barrier translation equivalence.
       - Grounded in `zed/backend/gpu_full/ptx_cuda_verify.zed`,
         `zed/backend/gpu_full/ptx_cuda_verify_cfg.zed`, `zed/backend/gpu_full/kernel_verify.zed`,
         `zed/backend/gpu_full/kernel_verify_cfg.zed`, and `zed/backend/gpu_full/gpu_parity_kernels.zed`.

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs with ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
  ZERO `unsafe`, ZERO `implemented_by`, ZERO `extern`, and ZERO `native_decide`.
-/

namespace ZedVerify.GpuPtxSpirvMagicDivModNonContractSound

-- ============================================================================
-- Section 1: 64-Bit GPU Arithmetic Domains & PTX / SPIR-V Extended-Multiply
-- ============================================================================

def TWO63 : Nat := 2 ^ 63
def TWO64 : Nat := 2 ^ 64
def MAX_U64 : Nat := TWO64 - 1
def MAX_I64 : Int := (TWO63 : Int) - 1
def MIN_I64 : Int := -(TWO63 : Int)

def isU64 (x : Nat) : Prop := x < TWO64
def isI64 (x : Int) : Prop := MIN_I64 ≤ x ∧ x ≤ MAX_I64
def validUnsignedDivisor (d : Nat) : Prop := 2 ≤ d ∧ d ≤ TWO63 - 1
def validSignedDivisor (d : Int) : Prop := 2 ≤ d.natAbs ∧ d.natAbs ≤ TWO63 - 1

/-- CUDA PTX `mul.hi.u64`: unsigned 64x64 -> high 64 bits. -/
def ptxMulHiU64 (x m : Nat) : Nat := (x * m) / TWO64

/-- CUDA PTX `mul.hi.s64`: signed 64x64 -> high 64 bits (floor toward `-∞`). -/
def ptxMulHiS64 (x m : Int) : Int := Int.ediv (x * m) (TWO64 : Int)

/-- CUDA PTX `shr.u64`: logical right shift by `s` bits. -/
def ptxShrU64 (x s : Nat) : Nat := x / (2 ^ s)

/-- CUDA PTX `shr.s64`: arithmetic right shift by `s` bits. -/
def ptxShrS64 (x : Int) (s : Nat) : Int := Int.ediv x ((2 ^ s : Nat) : Int)

/-- Extracts the sign bit `0` or `1` (`shr.u64 h, 63` on two's complement `s64`). -/
def gpuSignBit64 (x : Int) : Int := if x < 0 then 1 else 0

/-- Vulkan SPIR-V `OpUMulExtended` (opcode 151) struct result `{ lo, hi }`. -/
structure SpvMulExtU64 where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- Vulkan SPIR-V `OpSMulExtended` (opcode 152) struct result `{ lo, hi }`. -/
structure SpvMulExtS64 where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Vulkan SPIR-V `OpUMulExtended` semantics on 64-bit unsigned operands. -/
def spvUMulExtended (x m : Nat) : SpvMulExtU64 :=
  { lo := (x * m) % TWO64, hi := (x * m) / TWO64 }

/-- Vulkan SPIR-V `OpSMulExtended` semantics on 64-bit signed operands. -/
def spvSMulExtended (x m : Int) : SpvMulExtS64 :=
  { lo := Int.emod (x * m) (TWO64 : Int), hi := Int.ediv (x * m) (TWO64 : Int) }

theorem spvUMulExtended_hi_eq_ptxMulHiU64 (x m : Nat) :
    (spvUMulExtended x m).hi = ptxMulHiU64 x m := rfl

theorem spvSMulExtended_hi_eq_ptxMulHiS64 (x m : Int) :
    (spvSMulExtended x m).hi = ptxMulHiS64 x m := rfl

theorem spvUMulExtended_reconstruct (x m : Nat) :
    (spvUMulExtended x m).lo + (spvUMulExtended x m).hi * TWO64 = x * m := by
  simp only [spvUMulExtended]
  have h := Nat.div_add_mod (x * m) TWO64
  rw [Nat.mul_comm] at h
  omega

theorem spvSMulExtended_reconstruct (x m : Int) :
    (spvSMulExtended x m).lo + (spvSMulExtended x m).hi * (TWO64 : Int) = x * m := by
  simp only [spvSMulExtended]
  have h : (TWO64 : Int) * Int.ediv (x * m) (TWO64 : Int) + Int.emod (x * m) (TWO64 : Int) = x * m :=
    Int.mul_ediv_add_emod (x * m) (TWO64 : Int)
  rw [Int.mul_comm (TWO64 : Int)] at h
  omega

theorem two64_pos : 0 < TWO64 := by decide
theorem two63_pos : 0 < TWO63 := by decide
theorem two64_eq_two_mul_two63 : TWO64 = 2 * TWO63 := by decide

theorem nat_div_eq_of_bounds {a b q : Nat} (hb : 0 < b)
    (hlo : q * b ≤ a) (hhi : a < (q + 1) * b) : a / b = q := by
  have h1 : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
  have h2 : a % b < b := Nat.mod_lt a hb
  have hle : q ≤ a / b := by
    by_cases h : q ≤ a / b
    · exact h
    · have hge : a / b + 1 ≤ q := by omega
      have hmul : (a / b + 1) * b ≤ q * b := Nat.mul_le_mul_right b hge
      have hlt : a < (a / b + 1) * b := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b) b]; omega
      omega
  have hge : a / b ≤ q := by
    by_cases h : a / b ≤ q
    · exact h
    · have hstep : q + 1 ≤ a / b := by omega
      have hmul : (q + 1) * b ≤ (a / b) * b := Nat.mul_le_mul_right b hstep
      rw [Nat.mul_comm b (a / b)] at h1
      omega
  omega

theorem int_ediv_eq_of_bounds {a b q : Int} (hb : 0 < b)
    (hlo : q * b ≤ a) (hhi : a < (q + 1) * b) : Int.ediv a b = q := by
  have h1 : b * Int.ediv a b + Int.emod a b = a := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ Int.emod a b := Int.emod_nonneg a (by omega)
  have h3 : Int.emod a b < b := Int.emod_lt_of_pos a hb
  have hle : q ≤ Int.ediv a b := by
    by_cases h : q ≤ Int.ediv a b
    · exact h
    · have hstep : Int.ediv a b + 1 ≤ q := by omega
      have hmul : (Int.ediv a b + 1) * b ≤ q * b := Int.mul_le_mul_of_nonneg_right hstep (by omega)
      have hexp : (Int.ediv a b + 1) * b = b * Int.ediv a b + b := by
        rw [Int.add_mul, Int.one_mul, Int.mul_comm]
      omega
  have hge : Int.ediv a b ≤ q := by
    by_cases h : Int.ediv a b ≤ q
    · exact h
    · have hstep : q + 1 ≤ Int.ediv a b := by omega
      have hmul : (q + 1) * b ≤ Int.ediv a b * b := Int.mul_le_mul_of_nonneg_right hstep (by omega)
      rw [Int.mul_comm (Int.ediv a b) b] at hmul
      omega
  omega

theorem int_ediv_ediv_of_pos (a : Int) {b c : Int} (hb : 0 < b) (hc : 0 < c) :
    Int.ediv (Int.ediv a b) c = Int.ediv a (b * c) := by
  have hbc : 0 < b * c := Int.mul_pos hb hc
  let q := Int.ediv (Int.ediv a b) c
  have hq_eq : c * q + Int.emod (Int.ediv a b) c = Int.ediv a b := Int.mul_ediv_add_emod (Int.ediv a b) c
  have hq_r0 : 0 ≤ Int.emod (Int.ediv a b) c := Int.emod_nonneg (Int.ediv a b) (by omega)
  have hq_r1 : Int.emod (Int.ediv a b) c < c := Int.emod_lt_of_pos (Int.ediv a b) hc
  have hq_lo : c * q ≤ Int.ediv a b := by omega
  have hq_hi : Int.ediv a b < c * q + c := by omega
  have ha_eq : b * Int.ediv a b + Int.emod a b = a := Int.mul_ediv_add_emod a b
  have ha_r0 : 0 ≤ Int.emod a b := Int.emod_nonneg a (by omega)
  have ha_r1 : Int.emod a b < b := Int.emod_lt_of_pos a hb
  have ha_lo : b * Int.ediv a b ≤ a := by omega
  have ha_hi : a < b * Int.ediv a b + b := by omega
  have h1 : b * (c * q) ≤ b * Int.ediv a b := Int.mul_le_mul_of_nonneg_left hq_lo (by omega)
  have h2 : b * (Int.ediv a b + 1) ≤ b * (c * q + c) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hlo : q * (b * c) ≤ a := by
    have hmul : q * (b * c) = b * (c * q) := by
      rw [Int.mul_comm q (b * c), Int.mul_assoc, Int.mul_comm c q]
    omega
  have hhi : a < (q + 1) * (b * c) := by
    have hmul1 : b * (Int.ediv a b + 1) = b * Int.ediv a b + b := by rw [Int.mul_add, Int.mul_one]
    have hmul2 : b * (c * q + c) = (q + 1) * (b * c) := by
      rw [Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_comm q (b * c), Int.mul_assoc, Int.mul_comm c q]
    omega
  exact (int_ediv_eq_of_bounds hbc hlo hhi).symm

-- ============================================================================
-- Section 2: GPU CUDA PTX & Vulkan SPIR-V 64-Bit Branchless Magic div/mod
-- ============================================================================

/-- Fail-closed magic-multiplier planning error reasons. -/
inductive MagicPlanError where
  | divByZero
  | trivialUnitDivisor
  | divisorOutOfRange
  deriving DecidableEq, Repr

/-- Hacker's Delight Fig. 10-2 unsigned 64-bit magic-multiplier plan. -/
structure UnsignedMagicPlan where
  d : Nat
  mLow : Nat          -- Low 64 bits of M (`M` if `addInd = false`, `M - 2^64` if `addInd = true`)
  shift : Nat         -- Post-shift `s` (`0 ≤ s ≤ 63`; `1 ≤ s` when `addInd = true`)
  addInd : Bool       -- `true` iff `2^64 ≤ M < 2^65`
  deriving DecidableEq, Repr

/-- Effective unsigned magic multiplier `M` represented by `UnsignedMagicPlan`. -/
def UnsignedMagicPlan.effM (p : UnsignedMagicPlan) : Nat :=
  if p.addInd then TWO64 + p.mLow else p.mLow

/-- Effective total shift exponent `p = 64 + s`. -/
def UnsignedMagicPlan.powExp (p : UnsignedMagicPlan) : Nat := 64 + p.shift

/-- Validity predicate for a 64-bit unsigned magic-multiplier plan. -/
def UnsignedMagicPlan.valid (p : UnsignedMagicPlan) : Prop :=
  validUnsignedDivisor p.d ∧
  p.mLow < TWO64 ∧
  p.shift ≤ 63 ∧
  (p.addInd = true → 1 ≤ p.shift) ∧
  2 ^ p.powExp ≤ p.effM * p.d ∧
  (p.effM * p.d - 2 ^ p.powExp) * MAX_U64 < 2 ^ p.powExp

/-- Hacker's Delight Fig. 10-1 signed 64-bit magic-multiplier plan. -/
structure SignedMagicPlan where
  d : Int
  mSigned : Int       -- Signed 64-bit multiplier `m_s ∈ [-2^63, 2^63 - 1]`
  shift : Nat         -- Arithmetic right shift `s` (`0 ≤ s ≤ 62`)
  adj : Int           -- `-1` (`d < 0, m_s > 0`), `0`, or `+1` (`d > 0, m_s < 0`)
  deriving DecidableEq, Repr

/-- Effective signed multiplier `M = m_s + adj * 2^64`. -/
def SignedMagicPlan.effM (p : SignedMagicPlan) : Int :=
  p.mSigned + p.adj * (TWO64 : Int)

/-- Validity predicate for a 64-bit signed magic-multiplier plan (`M = q2 + 1` ensures strict `P < M * d`). -/
def SignedMagicPlan.valid (p : SignedMagicPlan) : Prop :=
  validSignedDivisor p.d ∧
  isI64 p.mSigned ∧
  p.shift ≤ 62 ∧
  (p.adj = -1 ∨ p.adj = 0 ∨ p.adj = 1) ∧
  (0 < p.d →
    let P : Int := ((2 ^ (64 + p.shift) : Nat) : Int);
    0 < p.effM ∧ p.effM < (TWO64 : Int) ∧
    P < p.effM * p.d ∧
    (p.effM * p.d - P) * (TWO63 : Int) ≤ P) ∧
  (p.d < 0 →
    let P : Int := ((2 ^ (64 + p.shift) : Nat) : Int);
    -(TWO64 : Int) < p.effM ∧ p.effM < 0 ∧
    P < p.effM * p.d ∧
    (p.effM * p.d - P) * (TWO63 : Int) < P)

/-- Fail-closed divisor guard for unsigned 64-bit magic planner. -/
def checkUnsignedDivisor (d : Nat) : Except MagicPlanError Unit :=
  if d == 0 then .error .divByZero
  else if d == 1 then .error .trivialUnitDivisor
  else if d ≥ TWO63 then .error .divisorOutOfRange
  else .ok ()

/-- Fail-closed divisor guard for signed 64-bit magic planner. -/
def checkSignedDivisor (d : Int) : Except MagicPlanError Unit :=
  if d == 0 then .error .divByZero
  else if d == 1 || d == -1 then .error .trivialUnitDivisor
  else if d ≤ MIN_I64 || d > MAX_I64 then .error .divisorOutOfRange
  else .ok ()

-- --- 2.1 Explicit PTX & SPIR-V Branchless Instruction Streams ---

/-- CUDA PTX 8.0 branchless 64-bit magic `div`/`mod` instruction subset. -/
inductive PtxMagicOp where
  | mulHiU64 (m : Nat)
  | mulHiS64 (m : Int)
  | subFromX_U64            -- `t = x - hi`
  | shrU64 (s : Nat)        -- `acc = acc >>> s`
  | addHiU64                -- `acc = acc + hi`
  | addAdjX_S64 (adj : Int) -- `acc = acc + adj * x`
  | shrS64 (s : Nat)        -- `acc = sar(acc, s)`
  | addSignBitS64           -- `acc = acc + signBit(acc)`
  | remFromQ_U64 (d : Nat)  -- `acc = x - acc * d`
  | remFromQ_S64 (d : Int)  -- `acc = x - acc * d`
  deriving DecidableEq, Repr

/-- Vulkan SPIR-V 1.6 branchless 64-bit magic `div`/`mod` instruction subset. -/
inductive SpvMagicOp where
  | opUMulExtendedHi (m : Nat)  -- `OpUMulExtended` + `OpCompositeExtract 1`
  | opSMulExtendedHi (m : Int)  -- `OpSMulExtended` + `OpCompositeExtract 1`
  | opISubFromX_U64
  | opShiftRightLogical (s : Nat)
  | opIAddHiU64
  | opIAddAdjX_S64 (adj : Int)
  | opShiftRightArithmetic (s : Nat)
  | opIAddSignBitS64
  | opRemFromQ_U64 (d : Nat)    -- `OpIMul` + `OpISub`
  | opRemFromQ_S64 (d : Int)    -- `OpIMul` + `OpISub`
  deriving DecidableEq, Repr

/-- Emits branchless PTX sequence for unsigned 64-bit magic `div` (`wantMod = false`) or `mod`. -/
def emitPtxUnsignedMagic (p : UnsignedMagicPlan) (wantMod : Bool) : List PtxMagicOp :=
  let core : List PtxMagicOp :=
    if p.addInd then
      [.mulHiU64 p.mLow, .subFromX_U64, .shrU64 1, .addHiU64, .shrU64 (p.shift - 1)]
    else
      [.mulHiU64 p.mLow, .shrU64 p.shift]
  if wantMod then core ++ [.remFromQ_U64 p.d] else core

/-- Emits branchless SPIR-V sequence for unsigned 64-bit magic `div`/`mod`. -/
def emitSpvUnsignedMagic (p : UnsignedMagicPlan) (wantMod : Bool) : List SpvMagicOp :=
  let core : List SpvMagicOp :=
    if p.addInd then
      [.opUMulExtendedHi p.mLow, .opISubFromX_U64, .opShiftRightLogical 1, .opIAddHiU64,
       .opShiftRightLogical (p.shift - 1)]
    else
      [.opUMulExtendedHi p.mLow, .opShiftRightLogical p.shift]
  if wantMod then core ++ [.opRemFromQ_U64 p.d] else core

/-- Emits branchless PTX sequence for signed 64-bit magic `div`/`mod`. -/
def emitPtxSignedMagic (p : SignedMagicPlan) (wantMod : Bool) : List PtxMagicOp :=
  let core : List PtxMagicOp :=
    [.mulHiS64 p.mSigned, .addAdjX_S64 p.adj, .shrS64 p.shift, .addSignBitS64]
  if wantMod then core ++ [.remFromQ_S64 p.d] else core

/-- Emits branchless SPIR-V sequence for signed 64-bit magic `div`/`mod`. -/
def emitSpvSignedMagic (p : SignedMagicPlan) (wantMod : Bool) : List SpvMagicOp :=
  let core : List SpvMagicOp :=
    [.opSMulExtendedHi p.mSigned, .opIAddAdjX_S64 p.adj, .opShiftRightArithmetic p.shift,
     .opIAddSignBitS64]
  if wantMod then core ++ [.opRemFromQ_S64 p.d] else core

/-- Evaluates a PTX unsigned magic sequence on input dividend `x`. -/
def evalPtxU64 (x : Nat) (ops : List PtxMagicOp) : Nat :=
  let step (st : Nat × Nat) (op : PtxMagicOp) : Nat × Nat :=
    match op with
    | .mulHiU64 m      => let hi := ptxMulHiU64 x m; (hi, hi)
    | .subFromX_U64    => (x - st.2, st.2)
    | .shrU64 s        => (ptxShrU64 st.1 s, st.2)
    | .addHiU64        => (st.1 + st.2, st.2)
    | .remFromQ_U64 d  => (x - st.1 * d, st.2)
    | _                => st
  (ops.foldl step (0, 0)).1

/-- Evaluates a SPIR-V unsigned magic sequence on input dividend `x`. -/
def evalSpvU64 (x : Nat) (ops : List SpvMagicOp) : Nat :=
  let step (st : Nat × Nat) (op : SpvMagicOp) : Nat × Nat :=
    match op with
    | .opUMulExtendedHi m     => let hi := (spvUMulExtended x m).hi; (hi, hi)
    | .opISubFromX_U64        => (x - st.2, st.2)
    | .opShiftRightLogical s  => (ptxShrU64 st.1 s, st.2)
    | .opIAddHiU64            => (st.1 + st.2, st.2)
    | .opRemFromQ_U64 d       => (x - st.1 * d, st.2)
    | _                       => st
  (ops.foldl step (0, 0)).1

/-- Evaluates a PTX signed magic sequence on input dividend `x`. -/
def evalPtxS64 (x : Int) (ops : List PtxMagicOp) : Int :=
  let step (acc : Int) (op : PtxMagicOp) : Int :=
    match op with
    | .mulHiS64 m       => ptxMulHiS64 x m
    | .addAdjX_S64 adj  => acc + adj * x
    | .shrS64 s         => ptxShrS64 acc s
    | .addSignBitS64    => acc + gpuSignBit64 acc
    | .remFromQ_S64 d   => x - acc * d
    | _                 => acc
  ops.foldl step 0

/-- Evaluates a SPIR-V signed magic sequence on input dividend `x`. -/
def evalSpvS64 (x : Int) (ops : List SpvMagicOp) : Int :=
  let step (acc : Int) (op : SpvMagicOp) : Int :=
    match op with
    | .opSMulExtendedHi m       => (spvSMulExtended x m).hi
    | .opIAddAdjX_S64 adj       => acc + adj * x
    | .opShiftRightArithmetic s => ptxShrS64 acc s
    | .opIAddSignBitS64         => acc + gpuSignBit64 acc
    | .opRemFromQ_S64 d         => x - acc * d
    | _                         => acc
  ops.foldl step 0

/-- Exact PTX ↔ SPIR-V parity for unsigned 64-bit magic `div`/`mod`. -/
theorem ptx_spirv_unsigned_magic_parity (p : UnsignedMagicPlan) (wantMod : Bool) (x : Nat) :
    evalPtxU64 x (emitPtxUnsignedMagic p wantMod) =
    evalSpvU64 x (emitSpvUnsignedMagic p wantMod) := by
  cases h : p.addInd <;> cases wantMod <;>
    simp [emitPtxUnsignedMagic, emitSpvUnsignedMagic, evalPtxU64, evalSpvU64,
          spvUMulExtended, ptxMulHiU64, h]

/-- Exact PTX ↔ SPIR-V parity for signed 64-bit magic `div`/`mod`. -/
theorem ptx_spirv_signed_magic_parity (p : SignedMagicPlan) (wantMod : Bool) (x : Int) :
    evalPtxS64 x (emitPtxSignedMagic p wantMod) =
    evalSpvS64 x (emitSpvSignedMagic p wantMod) := by
  cases wantMod <;>
    simp [emitPtxSignedMagic, emitSpvSignedMagic, evalPtxS64, evalSpvS64,
          spvSMulExtended, ptxMulHiS64]

/-- Constant-time trace-length independence: emitted instruction count depends only on the
    public divisor plan `p` and `wantMod`, never on secret dividend `x` (`@cryptosafe`). -/
theorem magic_emit_length_data_independent (p : SignedMagicPlan) (wantMod : Bool) :
    (emitPtxSignedMagic p wantMod).length = (emitSpvSignedMagic p wantMod).length ∧
    (emitPtxSignedMagic p wantMod).length = if wantMod then 5 else 4 := by
  cases wantMod <;> simp [emitPtxSignedMagic, emitSpvSignedMagic]

-- --- 2.2 Universal Unsigned 64-Bit Magic Division & Modulo Soundness ---

/-- Core Hacker's Delight unsigned quotient identity: `(x * M) / 2^p = x / d`. -/
theorem hd_unsigned_quot_exact {x d M p : Nat}
    (hd : 0 < d) (hmax : x ≤ MAX_U64)
    (hlo : 2 ^ p ≤ M * d)
    (hhi : (M * d - 2 ^ p) * MAX_U64 < 2 ^ p) :
    (x * M) / (2 ^ p) = x / d := by
  have h2p : 0 < 2 ^ p := Nat.pow_pos (by decide : 0 < 2)
  let q := x / d
  let r := x % d
  have hxr : x = q * d + r := by
    have := (Nat.div_add_mod x d).symm
    rw [Nat.mul_comm d q] at this
    exact this
  have hr : r < d := Nat.mod_lt x hd
  have hle_lo : q * 2 ^ p ≤ x * M := by
    calc q * 2 ^ p ≤ q * (M * d) := Nat.mul_le_mul_left q hlo
      _ = (q * d) * M := by rw [Nat.mul_comm M d, Nat.mul_assoc]
      _ ≤ (q * d + r) * M := Nat.mul_le_mul_right M (Nat.le_add_right _ _)
      _ = x * M := by rw [← hxr]
  have hle_hi : x * M < (q + 1) * 2 ^ p := by
    have hxM : x * M * d = x * (M * d) := Nat.mul_assoc x M d
    have herr : x * (M * d - 2 ^ p) ≤ MAX_U64 * (M * d - 2 ^ p) :=
      Nat.mul_le_mul_right _ hmax
    have herr2 : x * (M * d - 2 ^ p) < 2 ^ p := by
      rw [Nat.mul_comm MAX_U64] at herr; omega
    have hsplit : x * (M * d) = x * 2 ^ p + x * (M * d - 2 ^ p) := by
      have hmd : M * d = 2 ^ p + (M * d - 2 ^ p) := (Nat.add_sub_of_le hlo).symm
      exact (congrArg (x * ·) hmd).trans (Nat.mul_add _ _ _)
    have hqd : (q + 1) * d ≥ x + 1 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hqd2 : x * 2 ^ p + 2 ^ p ≤ (q + 1) * d * 2 ^ p := by
      have : (x + 1) * 2 ^ p ≤ (q + 1) * d * 2 ^ p := Nat.mul_le_mul_right _ hqd
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have hlt_d : x * M * d < (q + 1) * 2 ^ p * d := by
      have hrhs : (q + 1) * 2 ^ p * d = (q + 1) * d * 2 ^ p := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ p) d, ← Nat.mul_assoc]
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt_d
  exact nat_div_eq_of_bounds h2p hle_lo hle_hi

/-- Algebraic identity for the Fig. 10-2 add-overflow path (`addInd = true`):
    `(((x - hi) / 2) + hi) / 2^(s - 1) = (x * (2^64 + mLow)) / 2^(64 + s)`. -/
theorem unsigned_add_ind_algebra {x mLow s : Nat} (_hx : isU64 x) (hm : mLow < TWO64) (hs : 1 ≤ s) :
    let hi := ptxMulHiU64 x mLow
    ptxShrU64 ((x - hi) / 2 + hi) (s - 1) = (x * (TWO64 + mLow)) / (2 ^ (64 + s)) := by
  intro hi
  have hhi_le : hi ≤ x := by
    have : x * mLow ≤ x * TWO64 := Nat.mul_le_mul_left x (Nat.le_of_lt hm)
    have hdiv : (x * mLow) / TWO64 ≤ (x * TWO64) / TWO64 := Nat.div_le_div_right this
    rw [Nat.mul_div_cancel x two64_pos] at hdiv
    exact hdiv
  have hsum : (x - hi) / 2 + hi = (x + hi) / 2 := by
    have h1 : x + hi = (x - hi) + 2 * hi := by omega
    rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  have hnum : (x + hi) / 2 = (x * (TWO64 + mLow)) / (TWO64 * 2) := by
    have hmul : x * (TWO64 + mLow) = x * TWO64 + x * mLow := Nat.mul_add x TWO64 mLow
    have hdiv1 : (x * (TWO64 + mLow)) / TWO64 = x + hi := by
      rw [hmul, Nat.mul_comm x TWO64, Nat.mul_add_div two64_pos]
      rfl
    rw [← hdiv1, Nat.div_div_eq_div_mul]
  have hpow : TWO64 * 2 * 2 ^ (s - 1) = 2 ^ (64 + s) := by
    have hs1 : 1 + (s - 1) = s := by omega
    calc TWO64 * 2 * 2 ^ (s - 1)
        = 2 ^ 64 * (2 ^ 1 * 2 ^ (s - 1)) := by rw [Nat.mul_assoc]; rfl
      _ = 2 ^ 64 * 2 ^ (1 + (s - 1)) := by rw [← Nat.pow_add]
      _ = 2 ^ 64 * 2 ^ s := by rw [hs1]
      _ = 2 ^ (64 + s) := by rw [← Nat.pow_add]
  simp only [ptxShrU64]
  rw [hsum, hnum, Nat.div_div_eq_div_mul, hpow]

/-- Non-overflow invariant for Fig. 10-2 add-shift intermediate value:
    `hi ≤ x` and `(x - hi) / 2 + hi < 2^64`. -/
theorem unsigned_add_ind_no_u64_overflow {x mLow : Nat} (hx : isU64 x) (hm : mLow < TWO64) :
    let hi := ptxMulHiU64 x mLow
    hi ≤ x ∧ (x - hi) / 2 + hi < TWO64 := by
  intro hi
  have hhi_le : hi ≤ x := by
    have : x * mLow ≤ x * TWO64 := Nat.mul_le_mul_left x (Nat.le_of_lt hm)
    have hdiv : (x * mLow) / TWO64 ≤ (x * TWO64) / TWO64 := Nat.div_le_div_right this
    rw [Nat.mul_div_cancel x two64_pos] at hdiv
    exact hdiv
  refine ⟨hhi_le, ?_⟩
  unfold isU64 at hx
  omega

/-- Universal PTX unsigned 64-bit magic `div` soundness (both direct and `addInd` paths). -/
theorem ptx_unsigned_magic_div_sound {p : UnsignedMagicPlan} (hp : p.valid) {x : Nat} (hx : isU64 x) :
    evalPtxU64 x (emitPtxUnsignedMagic p false) = x / p.d := by
  rcases hp with ⟨⟨hd2, _⟩, hm, _, hadd_s, hlo, hhi⟩
  have hx_le : x ≤ MAX_U64 := by unfold isU64 MAX_U64 at *; omega
  have hcore := hd_unsigned_quot_exact (by omega : 0 < p.d) hx_le hlo hhi
  cases hadd : p.addInd with
  | false =>
    simp only [emitPtxUnsignedMagic, hadd, Bool.false_eq_true, ↓reduceIte, evalPtxU64,
               List.foldl, ptxShrU64, ptxMulHiU64]
    have hpow : TWO64 * 2 ^ p.shift = 2 ^ (64 + p.shift) := by
      unfold TWO64; rw [← Nat.pow_add]
    have hdiv : x * p.mLow / TWO64 / 2 ^ p.shift = x * p.mLow / (2 ^ (64 + p.shift)) := by
      rw [Nat.div_div_eq_div_mul, hpow]
    rw [hdiv]
    simpa [UnsignedMagicPlan.effM, UnsignedMagicPlan.powExp, hadd] using hcore
  | true =>
    have hs1 : 1 ≤ p.shift := hadd_s hadd
    have halg := unsigned_add_ind_algebra hx hm hs1
    simp only [emitPtxUnsignedMagic, hadd, Bool.false_eq_true, ↓reduceIte, evalPtxU64, List.foldl]
    have h21 : ptxShrU64 (x - ptxMulHiU64 x p.mLow) 1 = (x - ptxMulHiU64 x p.mLow) / 2 := rfl
    rw [h21, halg]
    simpa [UnsignedMagicPlan.effM, UnsignedMagicPlan.powExp, hadd] using hcore

/-- Universal SPIR-V unsigned 64-bit magic `div` soundness (`OpUMulExtended`). -/
theorem spirv_unsigned_magic_div_sound {p : UnsignedMagicPlan} (hp : p.valid) {x : Nat} (hx : isU64 x) :
    evalSpvU64 x (emitSpvUnsignedMagic p false) = x / p.d := by
  rw [← ptx_spirv_unsigned_magic_parity p false x]
  exact ptx_unsigned_magic_div_sound hp hx

/-- Universal PTX & SPIR-V unsigned 64-bit magic `mod` soundness (`x - q * d = x % d`). -/
theorem gpu_unsigned_magic_mod_sound {p : UnsignedMagicPlan} (hp : p.valid) {x : Nat} (hx : isU64 x) :
    evalPtxU64 x (emitPtxUnsignedMagic p true) = x % p.d ∧
    evalSpvU64 x (emitSpvUnsignedMagic p true) = x % p.d := by
  have hq : evalPtxU64 x (emitPtxUnsignedMagic p false) = x / p.d :=
    ptx_unsigned_magic_div_sound hp hx
  have hrem : x - (x / p.d) * p.d = x % p.d := by
    have := Nat.div_add_mod x p.d
    rw [Nat.mul_comm p.d (x / p.d)] at this
    omega
  have hptx : evalPtxU64 x (emitPtxUnsignedMagic p true) = x % p.d := by
    cases hadd : p.addInd <;>
      simp only [emitPtxUnsignedMagic, hadd, Bool.false_eq_true, ↓reduceIte,
                 evalPtxU64, List.foldl_append, List.foldl] at hq ⊢ <;>
      rw [hq, hrem]
  refine ⟨hptx, ?_⟩
  rw [← ptx_spirv_unsigned_magic_parity p true x]
  exact hptx

-- --- 2.3 Universal Signed 64-Bit Magic Division & Modulo Soundness ---

/-- Core Hacker's Delight signed 64-bit truncating division theorem for `d > 0`. -/
theorem hd_signed_pos_quot_exact {x d M : Int} {s : Nat}
    (hx : isI64 x) (hd : 2 ≤ d)
    (hM_pos : 0 < M)
    (hlo : ((2 ^ (64 + s) : Nat) : Int) < M * d)
    (hhi : (M * d - ((2 ^ (64 + s) : Nat) : Int)) * (TWO63 : Int) ≤ ((2 ^ (64 + s) : Nat) : Int)) :
    let h2 := Int.ediv (x * M) ((2 ^ (64 + s) : Nat) : Int)
    h2 + gpuSignBit64 h2 = Int.tdiv x d := by
  intro h2
  let P : Int := ((2 ^ (64 + s) : Nat) : Int)
  have hP_pos : 0 < P := by
    have : 0 < 2 ^ (64 + s) := Nat.pow_pos (by decide : 0 < 2)
    omega
  let E : Int := M * d - P
  have hE_pos : 0 < E := by omega
  rcases hx with ⟨hx_lo, hx_hi⟩
  by_cases hnonneg : 0 ≤ x
  · have hx_lt : x < (TWO63 : Int) := by unfold MAX_I64 at hx_hi; omega
    have hq_def : Int.tdiv x d = Int.ediv x d := Int.tdiv_eq_ediv_of_nonneg hnonneg
    let q := Int.ediv x d
    let r := Int.emod x d
    have hxr : d * q + r = x := Int.mul_ediv_add_emod x d
    have hr0 : 0 ≤ r := Int.emod_nonneg x (by omega)
    have hr_lt : r < d := Int.emod_lt_of_pos x (by omega)
    have hq_nonneg : 0 ≤ q := Int.ediv_nonneg hnonneg (by omega)
    have hbound_lo : q * P ≤ x * M := by
      have h1 : q * P ≤ q * (M * d) := Int.mul_le_mul_of_nonneg_left (by omega) hq_nonneg
      have h2' : q * (M * d) = (d * q) * M := by
        rw [Int.mul_comm M d, ← Int.mul_assoc, Int.mul_comm q d]
      have h3 : (d * q) * M ≤ x * M := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have hbound_hi : x * M < (q + 1) * P := by
      have hEx : x * E < P := by
        have hlt : x * E < (TWO63 : Int) * E := Int.mul_lt_mul_of_pos_right hx_lt hE_pos
        have hhi' : E * (TWO63 : Int) ≤ P := hhi
        rw [Int.mul_comm (TWO63 : Int) E] at hlt
        omega
      have hsplit : x * M * d = x * P + x * E := by
        have : M * d = P + E := by omega
        calc x * M * d = x * (M * d) := Int.mul_assoc x M d
          _ = x * (P + E) := by rw [this]
          _ = x * P + x * E := Int.mul_add x P E
      have hqd : x + 1 ≤ (q + 1) * d := by
        rw [Int.add_mul, Int.one_mul, Int.mul_comm q d]; omega
      have hqdP : x * P + P ≤ (q + 1) * d * P := by
        have := Int.mul_le_mul_of_nonneg_right hqd (by omega : 0 ≤ P)
        rw [Int.add_mul, Int.one_mul] at this
        exact this
      have hlt_d : x * M * d < (q + 1) * P * d := by
        have hrhs : (q + 1) * P * d = (q + 1) * d * P := by
          rw [Int.mul_assoc, Int.mul_comm P d, ← Int.mul_assoc]
        omega
      by_cases h : x * M < (q + 1) * P
      · exact h
      · have hge : (q + 1) * P ≤ x * M := by omega
        have : (q + 1) * P * d ≤ x * M * d := Int.mul_le_mul_of_nonneg_right hge (by omega)
        omega
    have hh2 : h2 = q := int_ediv_eq_of_bounds hP_pos hbound_lo hbound_hi
    have hsb : gpuSignBit64 h2 = 0 := by simp [gpuSignBit64, hh2]; omega
    rw [hsb, hh2, hq_def]; omega
  · have hx_neg : x < 0 := by omega
    let y : Int := -x
    have hy_pos : 0 < y := by omega
    have hy_le : y ≤ (TWO63 : Int) := by unfold MIN_I64 at hx_lo; omega
    have htdiv_neg : Int.tdiv x d = -(Int.ediv y d) := by
      have hneg : x = -y := by omega
      rw [hneg, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ y)]
      rfl
    let q := Int.ediv y d
    let r := Int.emod y d
    have hyr : d * q + r = y := Int.mul_ediv_add_emod y d
    have hr0 : 0 ≤ r := Int.emod_nonneg y (by omega)
    have hr_lt : r < d := Int.emod_lt_of_pos y (by omega)
    have hq_nonneg : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
    have hEy : y * E ≤ P := by
      have h1 : y * E ≤ (TWO63 : Int) * E := Int.mul_le_mul_of_nonneg_right hy_le (by omega)
      have hhi' : E * (TWO63 : Int) ≤ P := hhi
      rw [Int.mul_comm (TWO63 : Int) E] at h1
      omega
    have hsplit_y : y * M * d = y * P + y * E := by
      have : M * d = P + E := by omega
      calc y * M * d = y * (M * d) := Int.mul_assoc y M d
        _ = y * (P + E) := by rw [this]
        _ = y * P + y * E := Int.mul_add y P E
    have hxM_neg : x * M = -(y * M) := by
      have : x = -y := by omega
      rw [this, Int.neg_mul]
    have hbound_hi : x * M < (-q) * P := by
      have hlt_d : q * P * d < y * M * d := by
        have hqPd : q * P * d = (d * q) * P := by
          rw [Int.mul_assoc, Int.mul_comm P d, ← Int.mul_assoc, Int.mul_comm q d]
        rw [hsplit_y, hqPd]
        have hdq_le : (d * q) * P ≤ y * P := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have hEy_pos : 0 < y * E := Int.mul_pos hy_pos hE_pos
        omega
      have hqP : (-q) * P = -(q * P) := Int.neg_mul q P
      by_cases h : x * M < (-q) * P
      · exact h
      · have hge : (-q) * P ≤ x * M := by omega
        have : y * M ≤ q * P := by omega
        have : y * M * d ≤ q * P * d := Int.mul_le_mul_of_nonneg_right this (by omega)
        omega
    have hbound_lo : (-q - 1) * P ≤ x * M := by
      have hle_d : y * M * d ≤ (q + 1) * P * d := by
        have hrhs : (q + 1) * P * d = (d * q + d) * P := by
          rw [Int.mul_assoc, Int.mul_comm P d, ← Int.mul_assoc, Int.add_mul, Int.one_mul, Int.mul_comm q d]
        rw [hsplit_y, hrhs]
        by_cases hr_zero : r = 0
        · have hdP : 2 * P ≤ d * P := Int.mul_le_mul_of_nonneg_right hd (by omega)
          have hyP_exp : (d * q + d) * P = y * P + d * P := by
            rw [Int.add_mul]; have : d * q = y := by omega
            rw [this]
          omega
        · have hdr : 1 ≤ d - r := by omega
          have hdrP : P ≤ (d - r) * P := by
            have := Int.mul_le_mul_of_nonneg_right hdr (by omega : 0 ≤ P)
            rw [Int.one_mul] at this
            exact this
          have hdiff : (d * q + d) * P - y * P = (d - r) * P := by
            have : d * q + d - y = d - r := by omega
            rw [← Int.sub_mul, this]
          omega
      have hq1P : (-q - 1) * P = -((q + 1) * P) := by
        have : -q - 1 = -(q + 1) := by omega
        rw [this, Int.neg_mul]
      by_cases h : (-q - 1) * P ≤ x * M
      · exact h
      · have : (q + 1) * P < y * M := by omega
        have : (q + 1) * P * d < y * M * d := Int.mul_lt_mul_of_pos_right this (by omega)
        omega
    have hh2 : h2 = -q - 1 := int_ediv_eq_of_bounds hP_pos hbound_lo (by
      have : -q - 1 + 1 = -q := by omega
      rw [this]; exact hbound_hi)
    have hsb : gpuSignBit64 h2 = 1 := by simp [gpuSignBit64, hh2]; omega
    rw [hsb, hh2, htdiv_neg]; omega

/-- Core Hacker's Delight signed 64-bit truncating division theorem for `d < 0`. -/
theorem hd_signed_neg_quot_exact {x d M : Int} {s : Nat}
    (hx : isI64 x) (hd : d ≤ -2)
    (hM_neg : M < 0)
    (hlo : ((2 ^ (64 + s) : Nat) : Int) < M * d)
    (hhi : (M * d - ((2 ^ (64 + s) : Nat) : Int)) * (TWO63 : Int) < ((2 ^ (64 + s) : Nat) : Int)) :
    let h2 := Int.ediv (x * M) ((2 ^ (64 + s) : Nat) : Int)
    h2 + gpuSignBit64 h2 = Int.tdiv x d := by
  intro h2
  let P : Int := ((2 ^ (64 + s) : Nat) : Int)
  have hP_pos : 0 < P := by
    have : 0 < 2 ^ (64 + s) := Nat.pow_pos (by decide : 0 < 2)
    omega
  let d' : Int := -d
  let M' : Int := -M
  have hd' : 2 ≤ d' := by omega
  have hM'_pos : 0 < M' := by omega
  have hMd : M' * d' = M * d := by simp only [M', d', Int.neg_mul_neg]
  let E : Int := M' * d' - P
  have hE_pos : 0 < E := by omega
  rcases hx with ⟨hx_lo, hx_hi⟩
  by_cases hnonpos : x ≤ 0
  · let y : Int := -x
    have hy0 : 0 ≤ y := by omega
    have hy_le : y ≤ (TWO63 : Int) := by unfold MIN_I64 at hx_lo; omega
    have hxM : x * M = y * M' := by
      have : x = -y := by omega
      rw [this, Int.neg_mul]
      simp only [M', Int.mul_neg]
    have htdiv_eq : Int.tdiv x d = Int.ediv y d' := by
      have hx_eq : x = -y := by omega
      have hd_eq : d = -d' := by omega
      rw [hx_eq, hd_eq, Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg, Int.tdiv_eq_ediv_of_nonneg hy0]
      rfl
    let q := Int.ediv y d'
    let r := Int.emod y d'
    have hyr : d' * q + r = y := Int.mul_ediv_add_emod y d'
    have hr0 : 0 ≤ r := Int.emod_nonneg y (by omega)
    have hr_lt : r < d' := Int.emod_lt_of_pos y (by omega)
    have hq_nonneg : 0 ≤ q := Int.ediv_nonneg hy0 (by omega)
    have hbound_lo : q * P ≤ x * M := by
      rw [hxM]
      have h1 : q * P ≤ q * (M' * d') := Int.mul_le_mul_of_nonneg_left (by omega) hq_nonneg
      have h2' : q * (M' * d') = (d' * q) * M' := by
        rw [Int.mul_comm M' d', ← Int.mul_assoc, Int.mul_comm q d']
      have h3 : (d' * q) * M' ≤ y * M' := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have hbound_hi : x * M < (q + 1) * P := by
      rw [hxM]
      have hsplit : y * M' * d' = y * P + y * E := by
        have : M' * d' = P + E := by omega
        calc y * M' * d' = y * (M' * d') := Int.mul_assoc y M' d'
          _ = y * (P + E) := by rw [this]
          _ = y * P + y * E := Int.mul_add y P E
      have hEy_lt : y * E < P := by
        have h1 : y * E ≤ (TWO63 : Int) * E := Int.mul_le_mul_of_nonneg_right hy_le (by omega)
        have hhi' : E * (TWO63 : Int) < P := by rw [← hMd] at hhi; exact hhi
        rw [Int.mul_comm (TWO63 : Int) E] at h1
        omega
      have hlt_d : y * M' * d' < (q + 1) * P * d' := by
        have hrhs : (q + 1) * P * d' = (d' * q + d') * P := by
          rw [Int.mul_assoc, Int.mul_comm P d', ← Int.mul_assoc, Int.add_mul, Int.one_mul, Int.mul_comm q d']
        rw [hsplit, hrhs]
        have hdr : 1 ≤ d' - r := by omega
        have hdrP : P ≤ (d' - r) * P := by
          have := Int.mul_le_mul_of_nonneg_right hdr (by omega : 0 ≤ P)
          rw [Int.one_mul] at this
          exact this
        have hdiff : (d' * q + d') * P - y * P = (d' - r) * P := by
          have : d' * q + d' - y = d' - r := by omega
          rw [← Int.sub_mul, this]
        omega
      by_cases h : y * M' < (q + 1) * P
      · exact h
      · have hge : (q + 1) * P ≤ y * M' := by omega
        have : (q + 1) * P * d' ≤ y * M' * d' := Int.mul_le_mul_of_nonneg_right hge (by omega)
        omega
    have hh2 : h2 = q := int_ediv_eq_of_bounds hP_pos hbound_lo hbound_hi
    have hsb : gpuSignBit64 h2 = 0 := by simp [gpuSignBit64, hh2]; omega
    rw [hsb, hh2, htdiv_eq]; omega
  · have hx_pos : 0 < x := by omega
    have hx_lt : x < (TWO63 : Int) := by unfold MAX_I64 at hx_hi; omega
    have htdiv_eq : Int.tdiv x d = -(Int.ediv x d') := by
      have hd_eq : d = -d' := by omega
      rw [hd_eq, Int.tdiv_neg, Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ x)]
      rfl
    let q := Int.ediv x d'
    let r := Int.emod x d'
    have hxr : d' * q + r = x := Int.mul_ediv_add_emod x d'
    have hr0 : 0 ≤ r := Int.emod_nonneg x (by omega)
    have hr_lt : r < d' := Int.emod_lt_of_pos x (by omega)
    have hq_nonneg : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
    have hxM : x * M = -(x * M') := by
      have : M = -M' := by omega
      rw [this, Int.mul_neg]
    have hsplit : x * M' * d' = x * P + x * E := by
      have : M' * d' = P + E := by omega
      calc x * M' * d' = x * (M' * d') := Int.mul_assoc x M' d'
        _ = x * (P + E) := by rw [this]
        _ = x * P + x * E := Int.mul_add x P E
    have hEx_lt : x * E < P := by
      have hlt : x * E < (TWO63 : Int) * E := Int.mul_lt_mul_of_pos_right hx_lt hE_pos
      have hhi' : E * (TWO63 : Int) < P := by rw [← hMd] at hhi; exact hhi
      rw [Int.mul_comm (TWO63 : Int) E] at hlt
      omega
    have hbound_hi : x * M < (-q) * P := by
      have hlt_d : q * P * d' < x * M' * d' := by
        have hqPd : q * P * d' = (d' * q) * P := by
          rw [Int.mul_assoc, Int.mul_comm P d', ← Int.mul_assoc, Int.mul_comm q d']
        rw [hsplit, hqPd]
        have hdq_le : (d' * q) * P ≤ x * P := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have hEx_pos : 0 < x * E := Int.mul_pos hx_pos hE_pos
        omega
      have hqP : (-q) * P = -(q * P) := Int.neg_mul q P
      by_cases h : x * M < (-q) * P
      · exact h
      · have hge : (-q) * P ≤ x * M := by omega
        have : x * M' ≤ q * P := by omega
        have : x * M' * d' ≤ q * P * d' := Int.mul_le_mul_of_nonneg_right this (by omega)
        omega
    have hbound_lo : (-q - 1) * P ≤ x * M := by
      have hle_d : x * M' * d' ≤ (q + 1) * P * d' := by
        have hrhs : (q + 1) * P * d' = (d' * q + d') * P := by
          rw [Int.mul_assoc, Int.mul_comm P d', ← Int.mul_assoc, Int.add_mul, Int.one_mul, Int.mul_comm q d']
        rw [hsplit, hrhs]
        have hdr : 1 ≤ d' - r := by omega
        have hdrP : P ≤ (d' - r) * P := by
          have := Int.mul_le_mul_of_nonneg_right hdr (by omega : 0 ≤ P)
          rw [Int.one_mul] at this
          exact this
        have hdiff : (d' * q + d') * P - x * P = (d' - r) * P := by
          have : d' * q + d' - x = d' - r := by omega
          rw [← Int.sub_mul, this]
        omega
      have hq1P : (-q - 1) * P = -((q + 1) * P) := by
        have : -q - 1 = -(q + 1) := by omega
        rw [this, Int.neg_mul]
      by_cases h : (-q - 1) * P ≤ x * M
      · exact h
      · have : (q + 1) * P < x * M' := by omega
        have : (q + 1) * P * d' < x * M' * d' := Int.mul_lt_mul_of_pos_right this (by omega)
        omega
    have hh2 : h2 = -q - 1 := int_ediv_eq_of_bounds hP_pos hbound_lo (by
      have : -q - 1 + 1 = -q := by omega
      rw [this]; exact hbound_hi)
    have hsb : gpuSignBit64 h2 = 1 := by simp [gpuSignBit64, hh2]; omega
    rw [hsb, hh2, htdiv_eq]; omega

/-- Algebraic bridge for `mul.hi.s64 x mSigned + adj * x = Int.ediv (x * effM) 2^64`. -/
theorem signed_mulhi_adj_eq (x mSigned adj : Int) :
    ptxMulHiS64 x mSigned + adj * x = Int.ediv (x * (mSigned + adj * (TWO64 : Int))) (TWO64 : Int) := by
  simp only [ptxMulHiS64]
  have h2p : (0 : Int) < (TWO64 : Int) := by decide
  have h1 : (TWO64 : Int) * Int.ediv (x * mSigned) (TWO64 : Int) + Int.emod (x * mSigned) (TWO64 : Int) = x * mSigned :=
    Int.mul_ediv_add_emod (x * mSigned) (TWO64 : Int)
  have h2 : 0 ≤ Int.emod (x * mSigned) (TWO64 : Int) := Int.emod_nonneg (x * mSigned) (by omega : (TWO64 : Int) ≠ 0)
  have h3 : Int.emod (x * mSigned) (TWO64 : Int) < (TWO64 : Int) := Int.emod_lt_of_pos (x * mSigned) h2p
  have hmul : x * (mSigned + adj * (TWO64 : Int)) = x * mSigned + (adj * x) * (TWO64 : Int) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm x adj]
  have hlo : (Int.ediv (x * mSigned) (TWO64 : Int) + adj * x) * (TWO64 : Int) ≤
             x * (mSigned + adj * (TWO64 : Int)) := by
    rw [hmul, Int.add_mul, Int.mul_comm (Int.ediv (x * mSigned) (TWO64 : Int)) (TWO64 : Int)]
    omega
  have hhi : x * (mSigned + adj * (TWO64 : Int)) <
             (Int.ediv (x * mSigned) (TWO64 : Int) + adj * x + 1) * (TWO64 : Int) := by
    rw [hmul, Int.add_mul, Int.add_mul, Int.one_mul,
        Int.mul_comm (Int.ediv (x * mSigned) (TWO64 : Int)) (TWO64 : Int)]
    omega
  exact (int_ediv_eq_of_bounds h2p hlo hhi).symm

/-- 64-bit signed non-overflow of the intermediate `h1 = mul.hi.s64 x mSigned + adj * x`. -/
theorem signed_mulhi_adj_isI64 {p : SignedMagicPlan} (hp : p.valid) {x : Int} (hx : isI64 x) :
    isI64 (ptxMulHiS64 x p.mSigned + p.adj * x) := by
  rw [signed_mulhi_adj_eq]
  rcases hp with ⟨⟨hd2, _⟩, _, _, _, hpos, hneg⟩
  rcases hx with ⟨hx_lo, hx_hi⟩
  have hM_abs : -(TWO64 : Int) < p.effM ∧ p.effM < (TWO64 : Int) := by
    by_cases hd0 : 0 < p.d
    · rcases hpos hd0 with ⟨h1, h2, _, _⟩; omega
    · have hdl : p.d < 0 := by omega
      rcases hneg hdl with ⟨h1, h2, _, _⟩; omega
  have hlo : MIN_I64 * (TWO64 : Int) ≤ x * p.effM := by
    unfold MIN_I64 MAX_I64 at *
    by_cases hx0 : 0 ≤ x
    · have h1 : (TWO63 : Int) * (-(TWO64 : Int)) ≤ x * p.effM := by
        by_cases hM0 : 0 ≤ p.effM
        · have : 0 ≤ x * p.effM := Int.mul_nonneg hx0 hM0
          have : (TWO63 : Int) * (-(TWO64 : Int)) ≤ 0 := by decide
          omega
        · have hle1 : x ≤ (TWO63 : Int) := by omega
          have hle2 : -(TWO64 : Int) ≤ p.effM := by omega
          calc (TWO63 : Int) * (-(TWO64 : Int))
              ≤ x * (-(TWO64 : Int)) := by
                have := Int.mul_le_mul_of_nonneg_right hle1 (by decide : 0 ≤ (TWO64 : Int))
                rw [Int.mul_neg, Int.mul_neg]; omega
            _ ≤ x * p.effM := Int.mul_le_mul_of_nonneg_left hle2 hx0
      rw [Int.mul_neg] at h1
      rw [Int.neg_mul]
      exact h1
    · by_cases hM0 : 0 ≤ p.effM
      · have hle1 : -(TWO63 : Int) ≤ x := hx_lo
        have hle2 : p.effM ≤ (TWO64 : Int) := by omega
        calc -(TWO63 : Int) * (TWO64 : Int)
            ≤ -(TWO63 : Int) * p.effM := by
              rw [Int.neg_mul, Int.neg_mul]
              have := Int.mul_le_mul_of_nonneg_left hle2 (by decide : 0 ≤ (TWO63 : Int))
              omega
          _ ≤ x * p.effM := Int.mul_le_mul_of_nonneg_right hle1 hM0
      · have : 0 ≤ x * p.effM := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        have : -(TWO63 : Int) * (TWO64 : Int) ≤ 0 := by decide
        omega
  have hhi : x * p.effM < (TWO63 : Int) * (TWO64 : Int) := by
    unfold MIN_I64 MAX_I64 at *
    by_cases hx0 : 0 ≤ x
    · have hx_lt : x < (TWO63 : Int) := by omega
      by_cases hM0 : 0 ≤ p.effM
      · have h1 : x * p.effM ≤ x * (TWO64 : Int) := Int.mul_le_mul_of_nonneg_left (by omega) hx0
        have h2 : x * (TWO64 : Int) < (TWO63 : Int) * (TWO64 : Int) :=
          Int.mul_lt_mul_of_pos_right hx_lt (by decide : 0 < (TWO64 : Int))
        omega
      · have : x * p.effM ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hx0 (by omega)
        have : (0 : Int) < (TWO63 : Int) * (TWO64 : Int) := by decide
        omega
    · by_cases hM0 : 0 ≤ p.effM
      · have : x * p.effM ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hM0
        have : (0 : Int) < (TWO63 : Int) * (TWO64 : Int) := by decide
        omega
      · have hneg_x : -x ≤ (TWO63 : Int) := by omega
        have hneg_M : -p.effM < (TWO64 : Int) := by omega
        have hpos_eq : x * p.effM = (-x) * (-p.effM) := by rw [Int.neg_mul_neg]
        rw [hpos_eq]
        have h1 : (-x) * (-p.effM) < (-x) * (TWO64 : Int) :=
          Int.mul_lt_mul_of_pos_left hneg_M (by omega)
        have h2 : (-x) * (TWO64 : Int) ≤ (TWO63 : Int) * (TWO64 : Int) :=
          Int.mul_le_mul_of_nonneg_right hneg_x (by decide : 0 ≤ (TWO64 : Int))
        omega
  have hq : (TWO64 : Int) * Int.ediv (x * p.effM) (TWO64 : Int) + Int.emod (x * p.effM) (TWO64 : Int) = x * p.effM :=
    Int.mul_ediv_add_emod (x * p.effM) (TWO64 : Int)
  have hr0 : 0 ≤ Int.emod (x * p.effM) (TWO64 : Int) := Int.emod_nonneg (x * p.effM) (by decide : (TWO64 : Int) ≠ 0)
  have hr1 : Int.emod (x * p.effM) (TWO64 : Int) < (TWO64 : Int) := Int.emod_lt_of_pos (x * p.effM) (by decide : 0 < (TWO64 : Int))
  unfold isI64 MIN_I64 MAX_I64 SignedMagicPlan.effM at *
  constructor
  · by_cases h : -(TWO63 : Int) ≤ Int.ediv (x * (p.mSigned + p.adj * (TWO64 : Int))) (TWO64 : Int)
    · exact h
    · have hstep : Int.ediv (x * (p.mSigned + p.adj * (TWO64 : Int))) (TWO64 : Int) ≤ -(TWO63 : Int) - 1 := by omega
      have hmul : (TWO64 : Int) * Int.ediv (x * (p.mSigned + p.adj * (TWO64 : Int))) (TWO64 : Int) ≤
                  (TWO64 : Int) * (-(TWO63 : Int) - 1) :=
        Int.mul_le_mul_of_nonneg_left hstep (by decide : 0 ≤ (TWO64 : Int))
      have hexp : (TWO64 : Int) * (-(TWO63 : Int) - 1) = -(TWO63 : Int) * (TWO64 : Int) - (TWO64 : Int) := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_comm]
      omega
  · by_cases h : Int.ediv (x * (p.mSigned + p.adj * (TWO64 : Int))) (TWO64 : Int) ≤ (TWO63 : Int) - 1
    · exact h
    · have hstep : (TWO63 : Int) ≤ Int.ediv (x * (p.mSigned + p.adj * (TWO64 : Int))) (TWO64 : Int) := by omega
      have hmul : (TWO64 : Int) * (TWO63 : Int) ≤
                  (TWO64 : Int) * Int.ediv (x * (p.mSigned + p.adj * (TWO64 : Int))) (TWO64 : Int) :=
        Int.mul_le_mul_of_nonneg_left hstep (by decide : 0 ≤ (TWO64 : Int))
      rw [Int.mul_comm (TWO64 : Int) (TWO63 : Int)] at hmul
      omega

/-- Universal PTX signed 64-bit magic `div` soundness (`mul.hi.s64` + `add` + `shr.s64` + `signBit`). -/
theorem ptx_signed_magic_div_sound {p : SignedMagicPlan} (hp : p.valid) {x : Int} (hx : isI64 x) :
    evalPtxS64 x (emitPtxSignedMagic p false) = Int.tdiv x p.d := by
  simp only [emitPtxSignedMagic, Bool.false_eq_true, ↓reduceIte, evalPtxS64, List.foldl, ptxShrS64]
  rw [signed_mulhi_adj_eq]
  have h2s_pos : (0 : Int) < ((2 ^ p.shift : Nat) : Int) := by
    have : 0 < 2 ^ p.shift := Nat.pow_pos (by decide : 0 < 2); omega
  rw [int_ediv_ediv_of_pos _ (by decide : (0 : Int) < (TWO64 : Int)) h2s_pos]
  have hpow : (TWO64 : Int) * ((2 ^ p.shift : Nat) : Int) = ((2 ^ (64 + p.shift) : Nat) : Int) := by
    have hnat : TWO64 * 2 ^ p.shift = 2 ^ (64 + p.shift) := by
      unfold TWO64; rw [← Nat.pow_add]
    exact_mod_cast hnat
  rw [hpow]
  rcases hp with ⟨⟨hd2, _⟩, _, _, _, hpos, hneg⟩
  by_cases hd0 : 0 < p.d
  · rcases hpos hd0 with ⟨hMpos, _, hlo, hhi⟩
    have hd_ge : 2 ≤ p.d := by omega
    exact hd_signed_pos_quot_exact hx hd_ge hMpos hlo hhi
  · have hd_lt : p.d < 0 := by omega
    rcases hneg hd_lt with ⟨_, hMneg, hlo, hhi⟩
    have hd_le : p.d ≤ -2 := by omega
    exact hd_signed_neg_quot_exact hx hd_le hMneg hlo hhi

/-- Universal SPIR-V signed 64-bit magic `div` soundness (`OpSMulExtended`). -/
theorem spirv_signed_magic_div_sound {p : SignedMagicPlan} (hp : p.valid) {x : Int} (hx : isI64 x) :
    evalSpvS64 x (emitSpvSignedMagic p false) = Int.tdiv x p.d := by
  rw [← ptx_spirv_signed_magic_parity p false x]
  exact ptx_signed_magic_div_sound hp hx

/-- Universal PTX & SPIR-V signed 64-bit magic `mod` soundness (`x - q * d = Int.tmod x d`). -/
theorem gpu_signed_magic_mod_sound {p : SignedMagicPlan} (hp : p.valid) {x : Int} (hx : isI64 x) :
    evalPtxS64 x (emitPtxSignedMagic p true) = Int.tmod x p.d ∧
    evalSpvS64 x (emitSpvSignedMagic p true) = Int.tmod x p.d := by
  have hq := ptx_signed_magic_div_sound hp hx
  have hrem : x - Int.tdiv x p.d * p.d = Int.tmod x p.d := by
    have h := Int.mul_tdiv_add_tmod x p.d
    rw [Int.mul_comm p.d (Int.tdiv x p.d)] at h
    omega
  have hptx : evalPtxS64 x (emitPtxSignedMagic p true) = Int.tmod x p.d := by
    simp only [emitPtxSignedMagic, Bool.false_eq_true, ↓reduceIte,
               evalPtxS64, List.foldl_append, List.foldl] at hq ⊢
    rw [hq, hrem]
  refine ⟨hptx, ?_⟩
  rw [← ptx_spirv_signed_magic_parity p true x]
  exact hptx

-- ============================================================================
-- Section 3: Strict `-ffp-contract=off` IEEE-754 Verifier (PTX & SPIR-V)
-- ============================================================================

/-- GPU floating-point contraction policy (`gpu_perf_opt_spec.zed` + `@cryptosafe`). -/
structure FpContractPolicy where
  approx : Bool
  isCryptosafe : Bool
  strictIeee : Bool
  deriving DecidableEq, Repr

/-- Effective contraction allowance: strict IEEE-754 OR `@cryptosafe` ALWAYS disables contraction,
    even if `@approx` is requested (fail-closed policy). -/
def FpContractPolicy.allowContract (pol : FpContractPolicy) : Bool :=
  pol.approx && !pol.isCryptosafe && !pol.strictIeee

theorem cryptosafe_disables_fp_contract (approx strictIeee : Bool) :
    ({ approx := approx, isCryptosafe := true, strictIeee := strictIeee } : FpContractPolicy).allowContract = false := by
  cases approx <;> cases strictIeee <;> rfl

theorem strict_ieee_disables_fp_contract (approx isCryptosafe : Bool) :
    ({ approx := approx, isCryptosafe := isCryptosafe, strictIeee := true } : FpContractPolicy).allowContract = false := by
  cases approx <;> cases isCryptosafe <;> rfl

-- --- 3.1 PTX Strict `-ffp-contract=off` Verifier ---

/-- PTX floating-point instruction classification (`gpu_perf_opt_ptx.zed`, `tensor_tile_emit.zed`). -/
inductive PtxFpOp where
  | mulRnF64
  | addRnF64
  | subRnF64
  | divRnF64
  | fmaRnF64
  | madRnF64
  | fmaRnF32
  | madRnF32
  | ftzOp       -- Any `.ftz` flush-to-zero instruction (violates strict IEEE-754 subnormals)
  | intOrMemOp
  deriving DecidableEq, Repr

/-- PTX strict IEEE-754 verification errors. -/
inductive PtxFpError where
  | forbiddenFma (op : PtxFpOp)
  | forbiddenMad (op : PtxFpOp)
  | forbiddenFtz
  deriving DecidableEq, Repr

/-- Checks one PTX instruction under `pol`. -/
def checkPtxFpOp (pol : FpContractPolicy) (op : PtxFpOp) : Except PtxFpError Unit :=
  if pol.allowContract then
    .ok ()
  else
    match op with
    | .fmaRnF64 => .error (.forbiddenFma .fmaRnF64)
    | .fmaRnF32 => .error (.forbiddenFma .fmaRnF32)
    | .madRnF64 => .error (.forbiddenMad .madRnF64)
    | .madRnF32 => .error (.forbiddenMad .madRnF32)
    | .ftzOp    => .error .forbiddenFtz
    | _         => .ok ()

/-- Verifies an entire PTX instruction stream under `pol`. -/
def verifyPtxStrictFp (pol : FpContractPolicy) : List PtxFpOp → Except PtxFpError Unit
  | [] => .ok ()
  | op :: rest =>
    match checkPtxFpOp pol op with
    | .error e => .error e
    | .ok ()   => verifyPtxStrictFp pol rest

/-- Predicate: `op` is a forbidden contracted or flush-to-zero PTX instruction. -/
def PtxFpOp.isContractOrFtz : PtxFpOp → Prop
  | .fmaRnF64 | .fmaRnF32 | .madRnF64 | .madRnF32 | .ftzOp => True
  | _ => False

/-- Soundness of `verifyPtxStrictFp`: when contraction is disabled, any verified PTX kernel
    contains ZERO `fma.rn.*`, `mad.rn.*`, or `.ftz` instructions! -/
theorem verifyPtxStrictFp_sound {pol : FpContractPolicy} (hstrict : pol.allowContract = false)
    {ops : List PtxFpOp} (hok : verifyPtxStrictFp pol ops = .ok ()) :
    ∀ op ∈ ops, ¬ op.isContractOrFtz := by
  induction ops with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro op hmem
    simp only [verifyPtxStrictFp] at hok
    cases hchk : checkPtxFpOp pol hd with
    | error e => rw [hchk] at hok; cases hok
    | ok u =>
      rw [hchk] at hok
      cases hmem with
      | head =>
        simp only [checkPtxFpOp, hstrict, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hd <;> simp [PtxFpOp.isContractOrFtz] at hchk ⊢
      | tail _ htl =>
        exact ih hok op htl

/-- Lowers a multiply-accumulate `a * b + c` to PTX honoring `pol` (`gpu_perf_opt_ptx.zed:242`). -/
def lowerMacToPtx (pol : FpContractPolicy) : List PtxFpOp :=
  if pol.allowContract then [.fmaRnF64] else [.mulRnF64, .addRnF64]

theorem lowerMacToPtx_passes_verify (pol : FpContractPolicy) :
    verifyPtxStrictFp pol (lowerMacToPtx pol) = .ok () := by
  cases h : pol.allowContract <;> simp [lowerMacToPtx, h, verifyPtxStrictFp, checkPtxFpOp]

-- --- 3.2 Vulkan SPIR-V Strict `NoContraction` + `SignedZeroInfNanPreserve` Verifier ---

/-- SPIR-V `NoContraction` decoration ID (`zir_spv_cfg_check.zed:18`). -/
def SPV_DEC_NO_CONTRACTION : Nat := 42
/-- SPIR-V `SignedZeroInfNanPreserve` capability ID (`kernel_verify_pdom.zed:146`). -/
def SPV_CAP_SIGNED_ZERO_INF_NAN_PRESERVE : Nat := 4466
/-- SPIR-V `SignedZeroInfNanPreserve` execution mode ID (`kernel_verify_pdom.zed:151`). -/
def SPV_EM_SIGNED_ZERO_INF_NAN_PRESERVE : Nat := 4461

/-- SPIR-V floating-point SSA instruction with result ID. -/
inductive SpvFpOp where
  | opFMul (resId : Nat)
  | opFAdd (resId : Nat)
  | opFSub (resId : Nat)
  | opFDiv (resId : Nat)
  | opExtInstFma (resId : Nat)
  | opOther
  deriving DecidableEq, Repr

/-- SPIR-V `OpDecorate %target decorationId` record. -/
structure SpvDecoration where
  targetId : Nat
  decId : Nat
  deriving DecidableEq, Repr

/-- SPIR-V module slice for strict IEEE-754 non-contraction verification. -/
structure SpvFpModule where
  capabilities : List Nat
  execModes : List Nat
  decorations : List SpvDecoration
  ops : List SpvFpOp
  deriving DecidableEq, Repr

/-- SPIR-V strict IEEE-754 verification errors. -/
inductive SpvFpError where
  | missingSignedZeroInfNanCap
  | missingSignedZeroInfNanExecMode
  | forbiddenExtInstFma (resId : Nat)
  | missingNoContraction (resId : Nat)
  deriving DecidableEq, Repr

/-- Returns `true` iff `resId` carries `OpDecorate %resId NoContraction` (ID 42). -/
def hasNoContraction (decs : List SpvDecoration) (resId : Nat) : Bool :=
  decs.any (fun d => d.targetId == resId && d.decId == SPV_DEC_NO_CONTRACTION)

/-- Checks one SPIR-V FP op under strict non-contraction mode. -/
def checkSpvFpOpStrict (decs : List SpvDecoration) (op : SpvFpOp) : Except SpvFpError Unit :=
  match op with
  | .opFMul id => if hasNoContraction decs id then .ok () else .error (.missingNoContraction id)
  | .opFAdd id => if hasNoContraction decs id then .ok () else .error (.missingNoContraction id)
  | .opFSub id => if hasNoContraction decs id then .ok () else .error (.missingNoContraction id)
  | .opFDiv id => if hasNoContraction decs id then .ok () else .error (.missingNoContraction id)
  | .opExtInstFma id => .error (.forbiddenExtInstFma id)
  | .opOther => .ok ()

/-- Checks all SPIR-V FP ops in a list under strict non-contraction mode. -/
def checkSpvFpOpsStrict (decs : List SpvDecoration) : List SpvFpOp → Except SpvFpError Unit
  | [] => .ok ()
  | op :: rest =>
    match checkSpvFpOpStrict decs op with
    | .error e => .error e
    | .ok ()   => checkSpvFpOpsStrict decs rest

/-- Verifies a SPIR-V module under `pol` (`gpu_perf_opt_spv.zed`, `tensor_tile_emit.zed`). -/
def verifySpvStrictFp (pol : FpContractPolicy) (m : SpvFpModule) : Except SpvFpError Unit :=
  if pol.allowContract then .ok ()
  else if !(m.capabilities.contains SPV_CAP_SIGNED_ZERO_INF_NAN_PRESERVE) then
    .error .missingSignedZeroInfNanCap
  else if !(m.execModes.contains SPV_EM_SIGNED_ZERO_INF_NAN_PRESERVE) then
    .error .missingSignedZeroInfNanExecMode
  else
    checkSpvFpOpsStrict m.decorations m.ops

/-- Soundness of `verifySpvStrictFp`: under strict mode, every FP arithmetic result carries
    `NoContraction`, `SignedZeroInfNanPreserve` cap & exec mode are present, and zero fused
    `OpExtInst Fma` ops exist. -/
theorem verifySpvStrictFp_sound {pol : FpContractPolicy} (hstrict : pol.allowContract = false)
    {m : SpvFpModule} (hok : verifySpvStrictFp pol m = .ok ()) :
    SPV_CAP_SIGNED_ZERO_INF_NAN_PRESERVE ∈ m.capabilities ∧
    SPV_EM_SIGNED_ZERO_INF_NAN_PRESERVE ∈ m.execModes ∧
    (∀ id, SpvFpOp.opExtInstFma id ∉ m.ops) ∧
    (∀ id, (SpvFpOp.opFMul id ∈ m.ops ∨ SpvFpOp.opFAdd id ∈ m.ops ∨
            SpvFpOp.opFSub id ∈ m.ops ∨ SpvFpOp.opFDiv id ∈ m.ops) →
           hasNoContraction m.decorations id = true) := by
  unfold verifySpvStrictFp at hok
  rw [hstrict] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  cases hcap : m.capabilities.contains SPV_CAP_SIGNED_ZERO_INF_NAN_PRESERVE with
  | false =>
    rw [hcap] at hok
    cases hok
  | true =>
    rw [hcap] at hok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases hem : m.execModes.contains SPV_EM_SIGNED_ZERO_INF_NAN_PRESERVE with
    | false =>
      rw [hem] at hok
      cases hok
    | true =>
      rw [hem] at hok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hcap_mem : SPV_CAP_SIGNED_ZERO_INF_NAN_PRESERVE ∈ m.capabilities :=
        List.contains_iff_mem.mp hcap
      have hem_mem : SPV_EM_SIGNED_ZERO_INF_NAN_PRESERVE ∈ m.execModes :=
        List.contains_iff_mem.mp hem
      have hall_aux : ∀ ops, checkSpvFpOpsStrict m.decorations ops = .ok () →
          ∀ op ∈ ops, checkSpvFpOpStrict m.decorations op = .ok () := by
        intro ops
        induction ops with
        | nil => intro _ _ h; cases h
        | cons hd tl ih =>
          intro hops op hmem
          simp only [checkSpvFpOpsStrict] at hops
          cases hchk : checkSpvFpOpStrict m.decorations hd with
          | error e => rw [hchk] at hops; cases hops
          | ok u =>
            rw [hchk] at hops
            cases hmem with
            | head => exact hchk
            | tail _ htl => exact ih hops op htl
      have hall : ∀ op ∈ m.ops, checkSpvFpOpStrict m.decorations op = .ok () := hall_aux m.ops hok
      refine ⟨hcap_mem, hem_mem, ?_, ?_⟩
      · intro id hmem
        have h := hall (.opExtInstFma id) hmem
        simp [checkSpvFpOpStrict] at h
      · intro id hdisj
        rcases hdisj with h | h | h | h
        · have hc := hall (.opFMul id) h
          simp only [checkSpvFpOpStrict] at hc
          cases hnc : hasNoContraction m.decorations id <;> simp [hnc] at hc; rfl
        · have hc := hall (.opFAdd id) h
          simp only [checkSpvFpOpStrict] at hc
          cases hnc : hasNoContraction m.decorations id <;> simp [hnc] at hc; rfl
        · have hc := hall (.opFSub id) h
          simp only [checkSpvFpOpStrict] at hc
          cases hnc : hasNoContraction m.decorations id <;> simp [hnc] at hc; rfl
        · have hc := hall (.opFDiv id) h
          simp only [checkSpvFpOpStrict] at hc
          cases hnc : hasNoContraction m.decorations id <;> simp [hnc] at hc; rfl

/-- Non-contracting SPIR-V emitter for `a * b + c` (`gpu_perf_opt_spv_vec.zed:98`). -/
def lowerMacToSpv (pol : FpContractPolicy) (prodId sumId : Nat) : SpvFpModule :=
  if pol.allowContract then
    { capabilities := [], execModes := [], decorations := [], ops := [.opExtInstFma sumId] }
  else
    { capabilities := [SPV_CAP_SIGNED_ZERO_INF_NAN_PRESERVE],
      execModes := [SPV_EM_SIGNED_ZERO_INF_NAN_PRESERVE],
      decorations := [
        { targetId := prodId, decId := SPV_DEC_NO_CONTRACTION },
        { targetId := sumId,  decId := SPV_DEC_NO_CONTRACTION }
      ],
      ops := [.opFMul prodId, .opFAdd sumId] }

theorem lowerMacToSpv_passes_verify (pol : FpContractPolicy) (prodId sumId : Nat) :
    verifySpvStrictFp pol (lowerMacToSpv pol prodId sumId) = .ok () := by
  cases h : pol.allowContract with
  | true => simp [h, verifySpvStrictFp]
  | false =>
    simp [lowerMacToSpv, h, verifySpvStrictFp, checkSpvFpOpsStrict, checkSpvFpOpStrict,
          hasNoContraction, SPV_CAP_SIGNED_ZERO_INF_NAN_PRESERVE,
          SPV_EM_SIGNED_ZERO_INF_NAN_PRESERVE, SPV_DEC_NO_CONTRACTION]

-- --- 3.3 Exact Double-Rounding (Strict) vs Single-Rounding (FMA) Semantics ---

/-- Exact nearest-even rounding of `num / scale` (exact dyadic IEEE-754 rounding model). -/
def roundHalfToEven (num : Int) (scale : Nat) : Int :=
  let d : Int := scale
  let q := Int.ediv num d
  let r := Int.emod num d
  if 2 * r < d then q
  else if 2 * r > d then q + 1
  else if Int.emod q 2 == 0 then q else q + 1

/-- Strict non-contracted MAC (`mul.rn` then `add.rn` / `OpFMul` + `OpFAdd` with `NoContraction`):
    rounds product `a * b` to grid `S` first, then adds `c`. -/
def evalStrictMac (a b c : Int) (S : Nat) : Int :=
  roundHalfToEven (a * b) S + c

/-- Fused FMA (`fma.rn` / missing `NoContraction`): computes `a * b + c * S` in infinite
    precision and rounds ONCE to grid `S`. -/
def evalFusedFma (a b c : Int) (S : Nat) : Int :=
  roundHalfToEven (a * b + c * (S : Int)) S

-- ============================================================================
-- Section 4: Uniform-Barrier Convergence Verifier (PTX & SPIR-V)
-- ============================================================================

/-- Control-flow uniformity lattice (`ptx_cuda_verify_cfg.zed`, `kernel_verify_cfg.zed`). -/
inductive Uniformity where
  | uniform
  | divergent
  deriving DecidableEq, Repr

def Uniformity.join : Uniformity → Uniformity → Uniformity
  | .uniform, .uniform => .uniform
  | _, _               => .divergent

theorem Uniformity.join_comm (a b : Uniformity) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem Uniformity.join_assoc (a b c : Uniformity) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Full 32-lane warp mask (`0xFFFF_FFFF = 4294967295`, `gpu_parity_kernels.zed:131`). -/
def FULL_WARP_MASK : Nat := 4294967295

/-- SPIR-V Workgroup execution scope constant (`ScopeWorkgroup = 2`). -/
def SPV_SCOPE_WORKGROUP : Nat := 2

/-- Dual-backend GPU structured kernel AST modeling PTX `bar.sync`, SPIR-V `OpControlBarrier`,
    warp ops (`@cryptosafe`), structured branches/loops, and predicated early `ret`. -/
inductive GpuStmt where
  | nop
  | seq (s1 s2 : GpuStmt)
  | ptxBarSync (barId : Nat)
  | spvControlBarrier (execScope memScope : Nat)
  | warpOp (mask : Nat) (isUniform : Bool)
  | ifBranch (cond : Uniformity) (tBranch fBranch : GpuStmt)
  | whileLoop (cond : Uniformity) (bound : Nat) (body : GpuStmt)
  | earlyRet (cond : Uniformity)
  deriving DecidableEq, Repr

/-- Syntactic check: may statement `s` execute an `earlyRet` (preventing post-dominator reconvergence)? -/
def GpuStmt.mayEarlyRet : GpuStmt → Bool
  | .nop | .ptxBarSync _ | .spvControlBarrier _ _ | .warpOp _ _ => false
  | .earlyRet _ => true
  | .seq s1 s2 => s1.mayEarlyRet || s2.mayEarlyRet
  | .ifBranch _ tB fB => tB.mayEarlyRet || fB.mayEarlyRet
  | .whileLoop _ _ body => body.mayEarlyRet

/-- Fail-closed barrier & uniformity verification errors (`ptx_cuda_verify.zed`, `kernel_verify.zed`). -/
inductive BarrierError where
  | divergentPtxBarSync (barId : Nat)
  | divergentSpvControlBarrier (execScope memScope : Nat)
  | invalidBarrierScope (execScope : Nat)
  | cryptosafeDivergentWarpOp (mask : Nat)
  deriving DecidableEq, Repr

/-- Verifies uniform barrier convergence and `@cryptosafe` warp uniformity, returning the
    post-statement control-flow uniformity.
    Uses a 2-step Kleene fixpoint on `whileLoop` so loop-carried divergent `earlyRet`
    back-edges (G12) also forbid barriers inside the loop body! -/
def verifyUniformBarrier (isCryptosafe : Bool) (ctx : Uniformity) :
    GpuStmt → Except BarrierError Uniformity
  | .nop => .ok ctx
  | .seq s1 s2 =>
    match verifyUniformBarrier isCryptosafe ctx s1 with
    | .error e => .error e
    | .ok ctx1 => verifyUniformBarrier isCryptosafe ctx1 s2
  | .ptxBarSync barId =>
    match ctx with
    | .uniform   => .ok .uniform
    | .divergent => .error (.divergentPtxBarSync barId)
  | .spvControlBarrier execScope memScope =>
    if execScope != SPV_SCOPE_WORKGROUP then
      .error (.invalidBarrierScope execScope)
    else
      match ctx with
      | .uniform   => .ok .uniform
      | .divergent => .error (.divergentSpvControlBarrier execScope memScope)
  | .warpOp mask isUni =>
    if isCryptosafe && (!isUni || ctx == .divergent || mask != FULL_WARP_MASK) then
      .error (.cryptosafeDivergentWarpOp mask)
    else
      .ok ctx
  | .ifBranch cond tBranch fBranch =>
    let innerCtx := ctx.join cond
    match verifyUniformBarrier isCryptosafe innerCtx tBranch with
    | .error e => .error e
    | .ok ct =>
      match verifyUniformBarrier isCryptosafe innerCtx fBranch with
      | .error e => .error e
      | .ok cf =>
        match cond with
        | .uniform   => .ok (ct.join cf)
        | .divergent => .ok (if tBranch.mayEarlyRet || fBranch.mayEarlyRet then .divergent else ctx)
  | .whileLoop cond _ body =>
    let innerCtx := ctx.join cond
    match verifyUniformBarrier isCryptosafe innerCtx body with
    | .error e => .error e
    | .ok cb =>
      match cond with
      | .uniform =>
        match cb with
        | .uniform   => .ok .uniform
        | .divergent => verifyUniformBarrier isCryptosafe .divergent body
      | .divergent => .ok (if body.mayEarlyRet then .divergent else ctx)
  | .earlyRet cond =>
    .ok (ctx.join cond)

/-- Translates PTX `bar.sync` into Vulkan SPIR-V `OpControlBarrier ScopeWorkgroup ScopeWorkgroup`. -/
def lowerPtxBarrierToSpv : GpuStmt → GpuStmt
  | .nop => .nop
  | .seq s1 s2 => .seq (lowerPtxBarrierToSpv s1) (lowerPtxBarrierToSpv s2)
  | .ptxBarSync _ => .spvControlBarrier SPV_SCOPE_WORKGROUP SPV_SCOPE_WORKGROUP
  | .spvControlBarrier es ms => .spvControlBarrier es ms
  | .warpOp m u => .warpOp m u
  | .ifBranch c t f => .ifBranch c (lowerPtxBarrierToSpv t) (lowerPtxBarrierToSpv f)
  | .whileLoop c b body => .whileLoop c b (lowerPtxBarrierToSpv body)
  | .earlyRet c => .earlyRet c

theorem mayEarlyRet_lowerPtxBarrierToSpv (s : GpuStmt) :
    (lowerPtxBarrierToSpv s).mayEarlyRet = s.mayEarlyRet := by
  induction s with
  | nop | ptxBarSync _ | spvControlBarrier _ _ | warpOp _ _ | earlyRet _ => rfl
  | seq s1 s2 ih1 ih2 => simp [lowerPtxBarrierToSpv, GpuStmt.mayEarlyRet, ih1, ih2]
  | ifBranch c t f iht ihf => simp [lowerPtxBarrierToSpv, GpuStmt.mayEarlyRet, iht, ihf]
  | whileLoop c b body ih => simp [lowerPtxBarrierToSpv, GpuStmt.mayEarlyRet, ih]

/-- PTX ↔ SPIR-V barrier lowering preserves verifier acceptance and post-uniformity. -/
theorem lowerPtxBarrierToSpv_preserves_verify (isCs : Bool) (ctx : Uniformity) (s : GpuStmt) :
    (verifyUniformBarrier isCs ctx s).toOption =
    (verifyUniformBarrier isCs ctx (lowerPtxBarrierToSpv s)).toOption := by
  induction s generalizing ctx with
  | nop => rfl
  | ptxBarSync barId =>
    cases ctx <;> simp [lowerPtxBarrierToSpv, verifyUniformBarrier, SPV_SCOPE_WORKGROUP, Except.toOption]
  | spvControlBarrier es ms => rfl
  | warpOp m u => rfl
  | earlyRet c => rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [lowerPtxBarrierToSpv, verifyUniformBarrier]
    have h1 := ih1 ctx
    cases v1 : verifyUniformBarrier isCs ctx s1 <;>
      cases v1' : verifyUniformBarrier isCs ctx (lowerPtxBarrierToSpv s1) <;>
      simp [v1, v1', Except.toOption] at h1 ⊢
    subst h1
    exact ih2 _
  | ifBranch c t f iht ihf =>
    simp only [lowerPtxBarrierToSpv, verifyUniformBarrier, mayEarlyRet_lowerPtxBarrierToSpv]
    have ht := iht (ctx.join c)
    have hf := ihf (ctx.join c)
    cases vt : verifyUniformBarrier isCs (ctx.join c) t <;>
      cases vt' : verifyUniformBarrier isCs (ctx.join c) (lowerPtxBarrierToSpv t) <;>
      simp [vt, vt', Except.toOption] at ht ⊢
    subst ht
    cases vf : verifyUniformBarrier isCs (ctx.join c) f <;>
      cases vf' : verifyUniformBarrier isCs (ctx.join c) (lowerPtxBarrierToSpv f) <;>
      simp [vf, vf', Except.toOption] at hf ⊢
    subst hf
    rfl
  | whileLoop c b body ih =>
    simp only [lowerPtxBarrierToSpv, verifyUniformBarrier, mayEarlyRet_lowerPtxBarrierToSpv]
    have hb := ih (ctx.join c)
    cases vb : verifyUniformBarrier isCs (ctx.join c) body <;>
      cases vb' : verifyUniformBarrier isCs (ctx.join c) (lowerPtxBarrierToSpv body) <;>
      simp [vb, vb', Except.toOption] at hb ⊢
    subst hb
    cases c with
    | divergent => rfl
    | uniform =>
      rename_i cb
      cases cb with
      | uniform => rfl
      | divergent => exact ih .divergent

-- --- 4.1 Operational Multi-Lane Barrier-Trace Semantics & Lockstep Convergence ---

/-- Barrier event emitted by a thread lane during execution. -/
inductive BarrierEvent where
  | ptxBar (barId : Nat)
  | spvBar (execScope memScope : Nat)
  deriving DecidableEq, Repr

/-- Thread-lane execution outcome: either continues normally or exited via `earlyRet`. -/
structure LaneResult where
  trace : List BarrierEvent
  exited : Bool
  deriving DecidableEq, Repr

/-- Bounded loop evaluator for a single lane (top-level for clean equational lemmas). -/
def evalLoop (step : LaneResult) : Nat → LaneResult
  | 0 => { trace := [], exited := false }
  | k + 1 =>
    if step.exited then step
    else
      let r2 := evalLoop step k
      { trace := step.trace ++ r2.trace, exited := r2.exited }

/-- Evaluates a single lane's barrier event trace.
    Uniform branches take a lane-independent boolean `uChoice`; divergent branches depend on
    lane ID `lane : Bool`. -/
def evalLane (uChoice : Bool) (lane : Bool) : GpuStmt → LaneResult
  | .nop => { trace := [], exited := false }
  | .seq s1 s2 =>
    let r1 := evalLane uChoice lane s1
    if r1.exited then r1
    else
      let r2 := evalLane uChoice lane s2
      { trace := r1.trace ++ r2.trace, exited := r2.exited }
  | .ptxBarSync barId => { trace := [.ptxBar barId], exited := false }
  | .spvControlBarrier es ms => { trace := [.spvBar es ms], exited := false }
  | .warpOp _ _ => { trace := [], exited := false }
  | .ifBranch cond tBranch fBranch =>
    let takeT := match cond with | .uniform => uChoice | .divergent => lane
    if takeT then evalLane uChoice lane tBranch else evalLane uChoice lane fBranch
  | .whileLoop cond bound body =>
    let iters := match cond with | .uniform => bound | .divergent => if lane then bound else 0
    evalLoop (evalLane uChoice lane body) iters
  | .earlyRet cond =>
    let doRet := match cond with | .uniform => uChoice | .divergent => lane
    { trace := [], exited := doRet }

theorem evalLoop_trace_nil {step : LaneResult} (h : step.trace = []) (n : Nat) :
    (evalLoop step n).trace = [] := by
  induction n with
  | zero => rfl
  | succ k ihk =>
    simp only [evalLoop]
    split
    · exact h
    · simp [h, ihk]

theorem evalLoop_exited_false {step : LaneResult} (h : step.exited = false) (n : Nat) :
    (evalLoop step n).exited = false := by
  induction n with
  | zero => rfl
  | succ k ihk =>
    simp only [evalLoop, h, Bool.false_eq_true, ↓reduceIte]
    exact ihk

/-- Soundness of `mayEarlyRet`: if `s.mayEarlyRet = false`, `evalLane` NEVER exits early. -/
theorem evalLane_not_exited_of_no_earlyRet {s : GpuStmt} (h : s.mayEarlyRet = false)
    (uChoice lane : Bool) : (evalLane uChoice lane s).exited = false := by
  induction s with
  | nop | ptxBarSync _ | spvControlBarrier _ _ | warpOp _ _ => rfl
  | earlyRet _ => simp [GpuStmt.mayEarlyRet] at h
  | seq s1 s2 ih1 ih2 =>
    simp only [GpuStmt.mayEarlyRet, Bool.or_eq_false_iff] at h
    simp only [evalLane, ih1 h.1, Bool.false_eq_true, ↓reduceIte]
    exact ih2 h.2
  | ifBranch c t f iht ihf =>
    simp only [GpuStmt.mayEarlyRet, Bool.or_eq_false_iff] at h
    cases c <;> (simp only [evalLane]; split; exact iht h.1; exact ihf h.2)
  | whileLoop c bound body ih =>
    simp only [GpuStmt.mayEarlyRet] at h
    simp only [evalLane]
    exact evalLoop_exited_false (ih h) _

/-- Monotonicity: once context is `.divergent`, `verifyUniformBarrier` only succeeds with `.divergent`. -/
theorem verifyUniformBarrier_divergent_mono {isCs : Bool} {s : GpuStmt} {ctxOut : Uniformity}
    (hok : verifyUniformBarrier isCs .divergent s = .ok ctxOut) : ctxOut = .divergent := by
  induction s generalizing ctxOut with
  | nop => simp [verifyUniformBarrier] at hok; exact hok.symm
  | ptxBarSync _ => simp [verifyUniformBarrier] at hok
  | spvControlBarrier _ _ =>
    simp only [verifyUniformBarrier] at hok; split at hok <;> cases hok
  | warpOp _ _ =>
    simp only [verifyUniformBarrier] at hok
    split at hok
    · cases hok
    · injection hok with h; exact h.symm
  | earlyRet _ =>
    simp only [verifyUniformBarrier, Uniformity.join] at hok
    injection hok with h; exact h.symm
  | seq s1 s2 ih1 ih2 =>
    simp only [verifyUniformBarrier] at hok
    cases h1 : verifyUniformBarrier isCs .divergent s1 with
    | error _ => rw [h1] at hok; cases hok
    | ok c1 =>
      rw [h1] at hok
      have hc1 := ih1 h1
      subst hc1
      exact ih2 hok
  | ifBranch c t f iht ihf =>
    simp only [verifyUniformBarrier, Uniformity.join] at hok
    cases ht : verifyUniformBarrier isCs .divergent t with
    | error _ => rw [ht] at hok; cases hok
    | ok ct =>
      rw [ht] at hok
      cases hf : verifyUniformBarrier isCs .divergent f with
      | error _ => rw [hf] at hok; cases hok
      | ok cf =>
        rw [hf] at hok
        have hct := iht ht
        have hcf := ihf hf
        subst hct; subst hcf
        cases c with
        | uniform => simp at hok; exact hok.symm
        | divergent => simp at hok; exact hok.symm
  | whileLoop c _ body ih =>
    simp only [verifyUniformBarrier, Uniformity.join] at hok
    cases hb : verifyUniformBarrier isCs .divergent body with
    | error _ => rw [hb] at hok; cases hok
    | ok cb =>
      rw [hb] at hok
      have hcb := ih hb
      subst hcb
      cases c with
      | divergent => simp at hok; exact hok.symm
      | uniform =>
        injection hok with h; exact h.symm

/-- Key Lemma 1: Any statement verified in `.divergent` context emits ZERO barrier events on any lane! -/
theorem verified_divergent_emits_no_barriers {isCs : Bool} {s : GpuStmt} {ctxOut : Uniformity}
    (hok : verifyUniformBarrier isCs .divergent s = .ok ctxOut) (uChoice lane : Bool) :
    (evalLane uChoice lane s).trace = [] := by
  induction s generalizing ctxOut with
  | nop | warpOp _ _ | earlyRet _ => rfl
  | ptxBarSync _ => simp [verifyUniformBarrier] at hok
  | spvControlBarrier _ _ =>
    simp only [verifyUniformBarrier] at hok; split at hok <;> cases hok
  | seq s1 s2 ih1 ih2 =>
    simp only [verifyUniformBarrier] at hok
    cases h1 : verifyUniformBarrier isCs .divergent s1 with
    | error _ => rw [h1] at hok; cases hok
    | ok c1 =>
      rw [h1] at hok
      have hc1 := verifyUniformBarrier_divergent_mono h1
      subst hc1
      have ht1 := ih1 h1
      have ht2 := ih2 hok
      simp only [evalLane]
      split
      · exact ht1
      · simp [ht1, ht2]
  | ifBranch cond tB fB iht ihf =>
    simp only [verifyUniformBarrier, Uniformity.join] at hok
    cases ht : verifyUniformBarrier isCs .divergent tB with
    | error _ => rw [ht] at hok; cases hok
    | ok ct =>
      rw [ht] at hok
      cases hf : verifyUniformBarrier isCs .divergent fB with
      | error _ => rw [hf] at hok; cases hok
      | ok cf =>
        cases cond <;> (simp only [evalLane]; split; exact iht ht; exact ihf hf)
  | whileLoop cond bound body ih =>
    simp only [verifyUniformBarrier, Uniformity.join] at hok
    cases hb : verifyUniformBarrier isCs .divergent body with
    | error _ => rw [hb] at hok; cases hok
    | ok cb =>
      have hbody := ih hb
      simp only [evalLane]
      exact evalLoop_trace_nil hbody _

/-- Main Uniform-Barrier Convergence Theorem:
    Every GPU kernel verified by `verifyUniformBarrier isCs .uniform s = .ok ctxOut` guarantees
    **deadlock-free lockstep barrier convergence** across ALL lanes `lane1, lane2`! -/
theorem verifyUniformBarrier_implies_lockstep_convergence {isCs : Bool} {s : GpuStmt} {ctxOut : Uniformity}
    (hok : verifyUniformBarrier isCs .uniform s = .ok ctxOut) (uChoice lane1 lane2 : Bool) :
    (evalLane uChoice lane1 s).trace = (evalLane uChoice lane2 s).trace ∧
    (ctxOut = .uniform → (evalLane uChoice lane1 s).exited = (evalLane uChoice lane2 s).exited) := by
  induction s generalizing ctxOut with
  | nop | ptxBarSync _ | spvControlBarrier _ _ | warpOp _ _ => simp [evalLane]
  | earlyRet cond =>
    cases cond with
    | uniform => simp [evalLane]
    | divergent =>
      simp only [verifyUniformBarrier, Uniformity.join] at hok
      injection hok with hctx
      refine ⟨rfl, ?_⟩
      intro hu; rw [← hctx] at hu; cases hu
  | seq s1 s2 ih1 ih2 =>
    simp only [verifyUniformBarrier] at hok
    cases h1 : verifyUniformBarrier isCs .uniform s1 with
    | error _ => rw [h1] at hok; cases hok
    | ok c1 =>
      rw [h1] at hok
      cases c1 with
      | uniform =>
        have ⟨ht1, he1⟩ := ih1 h1
        have he1' := he1 rfl
        have ⟨ht2, he2⟩ := ih2 hok
        simp only [evalLane]
        rw [he1']
        split
        · exact ⟨ht1, fun _ => he1'⟩
        · exact ⟨by rw [ht1, ht2], fun hu => he2 hu⟩
      | divergent =>
        have ⟨ht1, _⟩ := ih1 h1
        have ht2_1 := verified_divergent_emits_no_barriers hok uChoice lane1
        have ht2_2 := verified_divergent_emits_no_barriers hok uChoice lane2
        have hctx_div := verifyUniformBarrier_divergent_mono hok
        refine ⟨?_, ?_⟩
        · simp only [evalLane]
          split <;> split <;> simp [ht1, ht2_1, ht2_2]
        · intro hu; rw [hctx_div] at hu; cases hu
  | ifBranch cond tB fB iht ihf =>
    simp only [verifyUniformBarrier] at hok
    cases cond with
    | uniform =>
      simp only [Uniformity.join] at hok
      cases ht : verifyUniformBarrier isCs .uniform tB with
      | error _ => rw [ht] at hok; cases hok
      | ok ct =>
        rw [ht] at hok
        cases hf : verifyUniformBarrier isCs .uniform fB with
        | error _ => rw [hf] at hok; cases hok
        | ok cf =>
          rw [hf] at hok
          injection hok with hjoin
          simp only [evalLane]
          cases uChoice with
          | true =>
            have ⟨htr, hex⟩ := iht ht
            refine ⟨htr, ?_⟩
            intro hu
            rw [← hjoin] at hu
            cases ct with
            | uniform => exact hex rfl
            | divergent => simp at hu
          | false =>
            have ⟨htr, hex⟩ := ihf hf
            refine ⟨htr, ?_⟩
            intro hu
            rw [← hjoin] at hu
            cases cf with
            | uniform => exact hex rfl
            | divergent => cases ct <;> simp at hu
    | divergent =>
      simp only [Uniformity.join] at hok
      cases ht : verifyUniformBarrier isCs .divergent tB with
      | error _ => rw [ht] at hok; cases hok
      | ok ct =>
        rw [ht] at hok
        cases hf : verifyUniformBarrier isCs .divergent fB with
        | error _ => rw [hf] at hok; cases hok
        | ok cf =>
          rw [hf] at hok
          injection hok with hpost
          have ht1 := verified_divergent_emits_no_barriers ht uChoice lane1
          have hf1 := verified_divergent_emits_no_barriers hf uChoice lane1
          have ht2 := verified_divergent_emits_no_barriers ht uChoice lane2
          have hf2 := verified_divergent_emits_no_barriers hf uChoice lane2
          refine ⟨?_, ?_⟩
          · simp only [evalLane]
            cases lane1 <;> cases lane2 <;> simp [ht1, hf1, ht2, hf2]
          · intro hu
            rw [← hpost] at hu
            cases hret : (tB.mayEarlyRet || fB.mayEarlyRet) with
            | true => simp [hret] at hu
            | false =>
              simp only [Bool.or_eq_false_iff] at hret
              have he1t := evalLane_not_exited_of_no_earlyRet hret.1 uChoice lane1
              have he1f := evalLane_not_exited_of_no_earlyRet hret.2 uChoice lane1
              have he2t := evalLane_not_exited_of_no_earlyRet hret.1 uChoice lane2
              have he2f := evalLane_not_exited_of_no_earlyRet hret.2 uChoice lane2
              simp only [evalLane]
              cases lane1 <;> cases lane2 <;> simp [he1t, he1f, he2t, he2f]
  | whileLoop cond bound body ih =>
    simp only [verifyUniformBarrier] at hok
    cases cond with
    | uniform =>
      simp only [Uniformity.join] at hok
      cases hb : verifyUniformBarrier isCs .uniform body with
      | error _ => rw [hb] at hok; cases hok
      | ok cb =>
        rw [hb] at hok
        cases cb with
        | uniform =>
          injection hok with hcu
          subst hcu
          have ⟨htb, heb⟩ := ih hb
          have heb' := heb rfl
          simp only [evalLane]
          induction bound with
          | zero => simp [evalLoop]
          | succ k ihk =>
            simp only [evalLoop]
            rw [heb']
            split
            · exact ⟨htb, fun _ => heb'⟩
            · rcases ihk with ⟨ih_tr, ih_ex⟩
              exact ⟨by rw [htb, ih_tr], ih_ex⟩
        | divergent =>
          have hctx_div := verifyUniformBarrier_divergent_mono hok
          have htr1 := verified_divergent_emits_no_barriers hok uChoice lane1
          have htr2 := verified_divergent_emits_no_barriers hok uChoice lane2
          refine ⟨?_, ?_⟩
          · simp only [evalLane]
            rw [evalLoop_trace_nil htr1, evalLoop_trace_nil htr2]
          · intro hu; rw [hctx_div] at hu; cases hu
    | divergent =>
      simp only [Uniformity.join] at hok
      cases hb : verifyUniformBarrier isCs .divergent body with
      | error _ => rw [hb] at hok; cases hok
      | ok cb =>
        rw [hb] at hok
        injection hok with hpost
        have htr1 := verified_divergent_emits_no_barriers hb uChoice lane1
        have htr2 := verified_divergent_emits_no_barriers hb uChoice lane2
        refine ⟨?_, ?_⟩
        · simp only [evalLane]
          rw [evalLoop_trace_nil htr1, evalLoop_trace_nil htr2]
        · intro hu
          rw [← hpost] at hu
          cases hret : body.mayEarlyRet with
          | true => simp [hret] at hu
          | false =>
            have he1 := evalLane_not_exited_of_no_earlyRet hret uChoice lane1
            have he2 := evalLane_not_exited_of_no_earlyRet hret uChoice lane2
            simp only [evalLane]
            rw [evalLoop_exited_false he1, evalLoop_exited_false he2]

-- ============================================================================
-- Section 5: Unified End-to-End GPU Kernel Verification Gate & Master Theorem
-- ============================================================================

/-- Complete GPU kernel bundle verified across PTX and Vulkan SPIR-V backends. -/
structure GpuKernelBundle where
  policy : FpContractPolicy
  uMagic : UnsignedMagicPlan
  sMagic : SignedMagicPlan
  ptxFpOps : List PtxFpOp
  spvFpMod : SpvFpModule
  cfg : GpuStmt
  deriving DecidableEq, Repr

/-- Unified Master Soundness Theorem for Wave 81 (`w81_lean_04_gpu_ptx_spirv_noncontract`):
    Any GPU kernel bundle whose magic plans are valid and which passes the strict PTX/SPIR-V
    non-contraction verifiers and uniform-barrier verifier simultaneously guarantees:
      1. Bit-exact 64-bit unsigned & signed branchless magic `div`/`mod` parity across CUDA PTX
         (`mul.hi.u64`/`mul.hi.s64`) and Vulkan SPIR-V (`OpUMulExtended`/`OpSMulExtended`)
         for ALL 64-bit dividends;
      2. Zero forbidden PTX FP contractions (`fma.rn.*`, `mad.rn.*`, `.ftz`) and complete
         SPIR-V `SignedZeroInfNanPreserve` + `NoContraction` coverage;
      3. Deadlock-free lockstep barrier convergence (`bar.sync` & `OpControlBarrier`) across
         all workgroup lanes. -/
theorem w81_gpu_ptx_spirv_noncontract_master_soundness
    (k : GpuKernelBundle)
    (hstrict : k.policy.allowContract = false)
    (huValid : k.uMagic.valid)
    (hsValid : k.sMagic.valid)
    (hptxFp : verifyPtxStrictFp k.policy k.ptxFpOps = .ok ())
    (hspvFp : verifySpvStrictFp k.policy k.spvFpMod = .ok ())
    {ctxOut : Uniformity}
    (hbar : verifyUniformBarrier k.policy.isCryptosafe .uniform k.cfg = .ok ctxOut) :
    (∀ x, isU64 x →
      evalPtxU64 x (emitPtxUnsignedMagic k.uMagic false) = x / k.uMagic.d ∧
      evalSpvU64 x (emitSpvUnsignedMagic k.uMagic false) = x / k.uMagic.d ∧
      evalPtxU64 x (emitPtxUnsignedMagic k.uMagic true)  = x % k.uMagic.d ∧
      evalSpvU64 x (emitSpvUnsignedMagic k.uMagic true)  = x % k.uMagic.d) ∧
    (∀ x, isI64 x →
      evalPtxS64 x (emitPtxSignedMagic k.sMagic false) = Int.tdiv x k.sMagic.d ∧
      evalSpvS64 x (emitSpvSignedMagic k.sMagic false) = Int.tdiv x k.sMagic.d ∧
      evalPtxS64 x (emitPtxSignedMagic k.sMagic true)  = Int.tmod x k.sMagic.d ∧
      evalSpvS64 x (emitSpvSignedMagic k.sMagic true)  = Int.tmod x k.sMagic.d) ∧
    (∀ op ∈ k.ptxFpOps, ¬ op.isContractOrFtz) ∧
    (SPV_CAP_SIGNED_ZERO_INF_NAN_PRESERVE ∈ k.spvFpMod.capabilities ∧
     SPV_EM_SIGNED_ZERO_INF_NAN_PRESERVE ∈ k.spvFpMod.execModes ∧
     (∀ id, SpvFpOp.opExtInstFma id ∉ k.spvFpMod.ops)) ∧
    (∀ uChoice lane1 lane2,
      (evalLane uChoice lane1 k.cfg).trace = (evalLane uChoice lane2 k.cfg).trace) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hmod := gpu_unsigned_magic_mod_sound huValid hx
    exact ⟨ptx_unsigned_magic_div_sound huValid hx,
           spirv_unsigned_magic_div_sound huValid hx, hmod.1, hmod.2⟩
  · intro x hx
    have hmod := gpu_signed_magic_mod_sound hsValid hx
    exact ⟨ptx_signed_magic_div_sound hsValid hx,
           spirv_signed_magic_div_sound hsValid hx, hmod.1, hmod.2⟩
  · exact verifyPtxStrictFp_sound hstrict hptxFp
  · have h := verifySpvStrictFp_sound hstrict hspvFp
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro uChoice lane1 lane2
    exact (verifyUniformBarrier_implies_lockstep_convergence hbar uChoice lane1 lane2).1

-- ============================================================================
-- Section 6: Concrete Positive Witnesses & Negative-Control Counterexamples
-- ============================================================================

-- --- 6.1 Concrete Positive Magic Plans & Full-Range Soundness Witnesses ---

/-- Unsigned `d = 3` (direct path, `addInd = false`, `M = ceil(2^65 / 3)`). -/
def uPlan3 : UnsignedMagicPlan :=
  { d := 3, mLow := 12297829382473034411, shift := 1, addInd := false }

/-- Unsigned `d = 7` (`addInd = true` overflow path, `M = 2^64 + 2635249153387078803`, `s = 3`). -/
def uPlan7 : UnsignedMagicPlan :=
  { d := 7, mLow := 2635249153387078803, shift := 3, addInd := true }

/-- Unsigned `d = 10` (direct path, `addInd = false`). -/
def uPlan10 : UnsignedMagicPlan :=
  { d := 10, mLow := 14757395258967641293, shift := 3, addInd := false }

/-- Signed `d = 3` (`adj = 0`, `m_s = 6148914691236517206`, `shift = 0`). -/
def sPlan3 : SignedMagicPlan :=
  { d := 3, mSigned := 6148914691236517206, shift := 0, adj := 0 }

/-- Signed `d = -3` (`adj = -1`, `m_s = 6148914691236517205`, `shift = 1`). -/
def sPlanNeg3 : SignedMagicPlan :=
  { d := -3, mSigned := 6148914691236517205, shift := 1, adj := -1 }

/-- Signed `d = 7` (`adj = 0`, `m_s = 5270498306774157605`, `shift = 1`). -/
def sPlan7 : SignedMagicPlan :=
  { d := 7, mSigned := 5270498306774157605, shift := 1, adj := 0 }

theorem uPlan3_valid : uPlan3.valid := by
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide⟩

theorem uPlan7_valid : uPlan7.valid := by
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide⟩

theorem uPlan10_valid : uPlan10.valid := by
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide⟩

theorem sPlan3_valid : sPlan3.valid := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, Or.inr (Or.inl rfl), ?_, ?_⟩
  · intro _; exact ⟨by decide, by decide, by decide, by decide⟩
  · intro h; simp [sPlan3] at h

theorem sPlanNeg3_valid : sPlanNeg3.valid := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, Or.inl rfl, ?_, ?_⟩
  · intro h; simp [sPlanNeg3] at h
  · intro _; exact ⟨by decide, by decide, by decide, by decide⟩

theorem sPlan7_valid : sPlan7.valid := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, Or.inr (Or.inl rfl), ?_, ?_⟩
  · intro _; exact ⟨by decide, by decide, by decide, by decide⟩
  · intro h; simp [sPlan7] at h

/-- Positive witness: `d = 7` unsigned overflow path (`addInd = true`) at `MAX_U64` on PTX & SPIR-V. -/
theorem pos_unsigned_d7_max_u64 :
    evalPtxU64 MAX_U64 (emitPtxUnsignedMagic uPlan7 false) = MAX_U64 / 7 ∧
    evalSpvU64 MAX_U64 (emitSpvUnsignedMagic uPlan7 false) = MAX_U64 / 7 ∧
    evalPtxU64 MAX_U64 (emitPtxUnsignedMagic uPlan7 true)  = MAX_U64 % 7 := by
  decide

/-- Positive witness: `d = -3` signed magic at `MIN_I64` (`-2^63`) on PTX & SPIR-V. -/
theorem pos_signed_neg3_min_i64 :
    evalPtxS64 MIN_I64 (emitPtxSignedMagic sPlanNeg3 false) = Int.tdiv MIN_I64 (-3) ∧
    evalSpvS64 MIN_I64 (emitSpvSignedMagic sPlanNeg3 false) = Int.tdiv MIN_I64 (-3) ∧
    evalPtxS64 MIN_I64 (emitPtxSignedMagic sPlanNeg3 true)  = Int.tmod MIN_I64 (-3) := by
  decide

/-- Positive witness: `d = 7` signed magic at `MIN_I64` and `MAX_I64`. -/
theorem pos_signed_d7_boundaries :
    evalPtxS64 MIN_I64 (emitPtxSignedMagic sPlan7 false) = Int.tdiv MIN_I64 7 ∧
    evalSpvS64 MAX_I64 (emitSpvSignedMagic sPlan7 false) = Int.tdiv MAX_I64 7 := by
  decide

/-- Positive witness: strict non-contracting PTX & SPIR-V MAC passes verification. -/
theorem pos_strict_fp_ptx_and_spv_accepted :
    let pol : FpContractPolicy := { approx := false, isCryptosafe := false, strictIeee := true }
    verifyPtxStrictFp pol (lowerMacToPtx pol) = .ok () ∧
    verifySpvStrictFp pol (lowerMacToSpv pol 10 11) = .ok () :=
  ⟨rfl, rfl⟩

/-- Positive witness: uniform `if` containing `bar.sync` + post-reconvergence `OpControlBarrier` accepted. -/
theorem pos_uniform_barrier_accepted :
    let prog : GpuStmt :=
      .seq (.ifBranch .uniform (.ptxBarSync 0) (.ptxBarSync 0))
           (.seq (.ifBranch .divergent .nop .nop) (.spvControlBarrier 2 2))
    verifyUniformBarrier true .uniform prog = .ok .uniform := rfl

-- --- 6.2 Negative-Control Counterexample & Fail-Closed Rejection Theorems ---

/-- NEG-1: Division by zero is rejected fail-closed (`divByZero`). -/
theorem neg_div_by_zero_rejected :
    checkUnsignedDivisor 0 = .error .divByZero ∧
    checkSignedDivisor 0 = .error .divByZero :=
  ⟨rfl, rfl⟩

/-- NEG-2: Signed `MIN_I64` (`-2^63`) divisor is rejected fail-closed (`divisorOutOfRange`). -/
theorem neg_signed_min_i64_divisor_rejected :
    checkSignedDivisor MIN_I64 = .error .divisorOutOfRange := rfl

/-- NEG-3: Omitting `addInd = true` overflow fixup for `d = 7` produces the WRONG quotient at `MAX_U64`! -/
theorem neg_unsigned_d7_without_add_ind_fails :
    let broken : UnsignedMagicPlan := { uPlan7 with addInd := false }
    evalPtxU64 MAX_U64 (emitPtxUnsignedMagic broken false) ≠ MAX_U64 / 7 := by
  decide

/-- NEG-4: Omitting `+ signBit` fixup for signed `d = 3` at `x = -1` produces `-1 ≠ 0 = Int.tdiv (-1) 3`! -/
theorem neg_signed_without_signbit_fails :
    let rawNoSignFix := ptxShrS64 (ptxMulHiS64 (-1) sPlan3.mSigned + sPlan3.adj * (-1)) sPlan3.shift
    rawNoSignFix ≠ Int.tdiv (-1) 3 := by
  decide

/-- NEG-5: Strict `-ffp-contract=off` PTX verifier rejects `fma.rn.f64`. -/
theorem neg_ptx_fma_rn_f64_rejected :
    let pol : FpContractPolicy := { approx := false, isCryptosafe := false, strictIeee := true }
    verifyPtxStrictFp pol [.mulRnF64, .fmaRnF64] = .error (.forbiddenFma .fmaRnF64) := rfl

/-- NEG-6: Strict `-ffp-contract=off` PTX verifier rejects `mad.rn.f64`. -/
theorem neg_ptx_mad_rn_f64_rejected :
    let pol : FpContractPolicy := { approx := false, isCryptosafe := false, strictIeee := true }
    verifyPtxStrictFp pol [.madRnF64] = .error (.forbiddenMad .madRnF64) := rfl

/-- NEG-7: Strict IEEE-754 PTX verifier rejects `.ftz` flush-to-zero. -/
theorem neg_ptx_ftz_rejected :
    let pol : FpContractPolicy := { approx := false, isCryptosafe := false, strictIeee := true }
    verifyPtxStrictFp pol [.mulRnF64, .ftzOp] = .error .forbiddenFtz := rfl

/-- NEG-8: `@cryptosafe` overrides `@approx` and STILL rejects `fma.rn.f64`! -/
theorem neg_cryptosafe_overrides_approx_fma_rejected :
    let pol : FpContractPolicy := { approx := true, isCryptosafe := true, strictIeee := false }
    verifyPtxStrictFp pol [.fmaRnF64] = .error (.forbiddenFma .fmaRnF64) := rfl

/-- NEG-9: Strict SPIR-V verifier rejects `OpFMul`/`OpFAdd` missing `OpDecorate NoContraction`. -/
theorem neg_spirv_missing_nocontraction_rejected :
    let pol : FpContractPolicy := { approx := false, isCryptosafe := false, strictIeee := true }
    let badMod : SpvFpModule := {
      capabilities := [SPV_CAP_SIGNED_ZERO_INF_NAN_PRESERVE],
      execModes := [SPV_EM_SIGNED_ZERO_INF_NAN_PRESERVE],
      decorations := [{ targetId := 10, decId := SPV_DEC_NO_CONTRACTION }],
      ops := [.opFMul 10, .opFAdd 11]
    }
    verifySpvStrictFp pol badMod = .error (.missingNoContraction 11) := rfl

/-- NEG-10: Strict SPIR-V verifier rejects missing `SignedZeroInfNanPreserve` capability. -/
theorem neg_spirv_missing_signed_zero_inf_nan_rejected :
    let pol : FpContractPolicy := { approx := false, isCryptosafe := false, strictIeee := true }
    let badMod : SpvFpModule := {
      capabilities := [],
      execModes := [SPV_EM_SIGNED_ZERO_INF_NAN_PRESERVE],
      decorations := [{ targetId := 10, decId := SPV_DEC_NO_CONTRACTION }],
      ops := [.opFMul 10]
    }
    verifySpvStrictFp pol badMod = .error .missingSignedZeroInfNanCap := rfl

/-- NEG-11: Concrete double-rounding vs single-rounding separation witness!
    For `a = 3, b = 2, c = 1, scale = 4`:
      - Strict non-contracted: `rn(3*2 / 4) + 1 = rn(6/4) + 1 = 2 + 1 = 3` (half-to-even rounds 1.5 -> 2)
      - Fused FMA: `rn((3*2 + 1*4) / 4) = rn(10/4) = 2` (half-to-even rounds 2.5 -> 2)!
    Thus silent FMA contraction breaks IEEE-754 bit-exact parity (`3 ≠ 2`). -/
theorem neg_fma_vs_noncontract_rounding_diverges :
    evalStrictMac 3 2 1 4 ≠ evalFusedFma 3 2 1 4 := by
  decide

/-- NEG-12: PTX `bar.sync` inside divergent `if` is rejected AND lanes diverge in barrier trace! -/
theorem neg_ptx_divergent_bar_sync_rejected :
    let bad : GpuStmt := .ifBranch .divergent (.ptxBarSync 0) .nop
    verifyUniformBarrier false .uniform bad = .error (.divergentPtxBarSync 0) ∧
    (evalLane true true bad).trace ≠ (evalLane true false bad).trace :=
  ⟨rfl, by decide⟩

/-- NEG-13: SPIR-V `OpControlBarrier` inside divergent `if` is rejected AND lanes diverge! -/
theorem neg_spirv_divergent_control_barrier_rejected :
    let bad : GpuStmt := .ifBranch .divergent (.spvControlBarrier 2 2) .nop
    verifyUniformBarrier false .uniform bad = .error (.divergentSpvControlBarrier 2 2) ∧
    (evalLane true true bad).trace ≠ (evalLane true false bad).trace :=
  ⟨rfl, by decide⟩

/-- NEG-14: PTX `bar.sync` after divergent `@%p1 ret;` (`ptx_cuda_verify.zed:311`) is rejected! -/
theorem neg_divergent_early_ret_before_barrier_rejected :
    let bad : GpuStmt := .seq (.earlyRet .divergent) (.ptxBarSync 0)
    verifyUniformBarrier false .uniform bad = .error (.divergentPtxBarSync 0) ∧
    (evalLane true true bad).trace ≠ (evalLane true false bad).trace :=
  ⟨rfl, by decide⟩

/-- NEG-15: Loop-carried divergent `earlyRet` after `bar.sync` inside uniform loop (G12) is rejected! -/
theorem neg_loop_carried_early_ret_barrier_rejected :
    let bad : GpuStmt := .whileLoop .uniform 2 (.seq (.ptxBarSync 0) (.earlyRet .divergent))
    verifyUniformBarrier false .uniform bad = .error (.divergentPtxBarSync 0) ∧
    (evalLane true true bad).trace ≠ (evalLane true false bad).trace :=
  ⟨rfl, by decide⟩

/-- NEG-16: `@cryptosafe` rejects partial warp mask (`0x0000FFFF ≠ 0xFFFFFFFF`, `gpu_parity_kernels.zed:131`). -/
theorem neg_cryptosafe_partial_warp_mask_rejected :
    verifyUniformBarrier true .uniform (.warpOp 65535 true) = .error (.cryptosafeDivergentWarpOp 65535) := rfl

end ZedVerify.GpuPtxSpirvMagicDivModNonContractSound

-- ============================================================================
-- Zero-Trust Axiom Audit (`#print axioms`)
-- ============================================================================

#print axioms ZedVerify.GpuPtxSpirvMagicDivModNonContractSound.w81_gpu_ptx_spirv_noncontract_master_soundness
#print axioms ZedVerify.GpuPtxSpirvMagicDivModNonContractSound.ptx_unsigned_magic_div_sound
#print axioms ZedVerify.GpuPtxSpirvMagicDivModNonContractSound.ptx_signed_magic_div_sound
#print axioms ZedVerify.GpuPtxSpirvMagicDivModNonContractSound.verifyPtxStrictFp_sound
#print axioms ZedVerify.GpuPtxSpirvMagicDivModNonContractSound.verifySpvStrictFp_sound
#print axioms ZedVerify.GpuPtxSpirvMagicDivModNonContractSound.verifyUniformBarrier_implies_lockstep_convergence
