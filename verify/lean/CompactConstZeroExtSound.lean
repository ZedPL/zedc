/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 32-Bit Write Implicit Zero-Extension & Compact Constant Materialization Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CompactConstZeroExtSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) covering:

    Part 1 — x86-64 Architectural Machine State & Operational Semantics
      - 16 GPRs (`rax`..`r15`), `RFlags`, 64-bit register file, byte-addressed memory
      - `writeReg32ZeroExt` (Intel SDM Vol. 1 §3.4.1.1: 32-bit GPR writes implicitly
        zero-extend bits `[63:32]`), `writeReg64`, and hypothetical `writeReg32PreserveHi`
      - Exact operational semantics for `movabs r64, imm64`, `mov r32, imm32`,
        `mov r64, imm32` (sign-extending `C7 /0`), and `xor r32, r32`
      - Frame preservation (unmodified GPRs, memory, and `RFLAGS`) and independence
        from prior dirty upper-32-bit register contents

    Part 2 — Exact Zero-Extension & Sign-Extension Equivalence Theorems
      - `mov_r32_signed_imm32_eq_movabs_iff_u31`: for any signed 32-bit immediate
        `imm32 : Int32`, `mov r32, imm32` produces identical 64-bit register value to
        `movabs r64, imm64` iff `0 ≤ imm32.toInt ∧ imm32.toInt ≤ 0x7FFFFFFF`
      - `mov_r32_eq_movabs_within_i32_iff`: for any `i32`-fittable `imm : Int64`,
        `mov r32, (truncate32 imm)` equals `movabs r64, imm` iff
        `0 ≤ imm.toInt ∧ imm.toInt ≤ 0x7FFFFFFF`
      - `mov_r32_and_mov_r64_imm32_eq_movabs_iff_u31`: unrestricted over all `imm : Int64`,
        both `mov r32, imm32` (zero-ext) and `mov r64, imm32` (sign-ext) equal `movabs`
        iff `0 ≤ imm.toInt ∧ imm.toInt ≤ 0x7FFFFFFF`
      - `mov_r32_eq_movabs_iff_u32`: exact unsigned 32-bit characterization
        (`0 ≤ imm.toInt ∧ imm.toInt ≤ 0xFFFFFFFF`)
      - `mov_r64_imm32_eq_movabs_iff_i32`: exact signed 32-bit characterization
        (`-0x80000000 ≤ imm.toInt ∧ imm.toInt ≤ 0x7FFFFFFF`)
      - Executable `Bool` guard equivalences (`fitsU31Bool_iff`, `fitsU32Bool_iff`,
        `fitsI32Bool_iff`)

    Part 3 — Compact Constant Materialization Lowering Soundness
      - `emitCompactConstU31` (uses `mov r32, imm32` for `0 ≤ imm ≤ 0x7FFFFFFF`,
        `mov r64, imm32` for `-0x80000000 ≤ imm < 0`, `movabs` otherwise)
      - `emitCompactConstU32` (extends `mov r32, imm32` to full `0 ≤ imm ≤ 0xFFFFFFFF`)
      - Total full-state soundness (`emitCompactConstU31_sound`, `emitCompactConstU32_sound`)
      - `xor r32, r32` zero-materialization register-file equivalence

    Part 4 — x86-64 Byte-Level Encoding, Decoding & Code-Size Optimality
      - Exact REX/opcode/ModRM/little-endian immediate encoder & decoder
      - Proven byte lengths: 5B (`r0..r7`) / 6B (`r8..r15`) for `mov r32, imm32`,
        7B for `mov r64, imm32`, 10B for `movabs r64, imm64`, 2B/3B for `xor r32, r32`
      - Full encode → decode → execute semantic preservation round-trip

    Part 5 — Explicit Fail-Closed Negative-Control Counterexamples
      - `neg_ctrl_neg_one_sign_ext_mismatch` (`imm = -1`: `0x00000000FFFFFFFF ≠ 0xFFFFFFFFFFFFFFFF`)
      - `neg_ctrl_i32_min_sign_ext_mismatch` (`imm = -0x80000000`: `+2^31 ≠ -2^31`)
      - `neg_ctrl_all_negative_int64_fail_mov_r32` (every negative `Int64` fails under `mov r32`)
      - `neg_ctrl_u32_high_bit_fails_mov_r64_sext` (`imm = 0x80000000` fails under sign-extending `C7 /0`)
      - `neg_ctrl_above_u32_truncates_in_mov_r32` (`imm = 0x100000000` truncates to `0`)
      - `neg_ctrl_partial_write_without_zero_ext_fails` (dirty upper 32 bits break naive 32-bit write)
      - `neg_ctrl_xor_r32_clobbers_rflags` (`xor r32, r32` clobbers `CF`, unlike `mov`)

    Part 6 — Executable Kernel-Checked Witnesses (`decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CompactConstZeroExtSound.lean
-/

namespace ZedVerify.CompactConstZeroExtSound

/-! ============================================================================
    Part 1: x86-64 Architectural Machine State & Operational Semantics
    ============================================================================ -/

/-- All 16 x86-64 general-purpose 64-bit registers (`r0..r15`). -/
inductive Gpr : Type where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Hardware 4-bit register encoding (`0..15`). -/
def Gpr.code : Gpr → UInt8
  | .rax => 0  | .rcx => 1  | .rdx => 2  | .rbx => 3
  | .rsp => 4  | .rbp => 5  | .rsi => 6  | .rdi => 7
  | .r8  => 8  | .r9  => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- Decode a 4-bit hardware register code (`0..15`) back to a `Gpr`. -/
def Gpr.ofCode : UInt8 → Option Gpr
  | 0  => some .rax | 1  => some .rcx | 2  => some .rdx | 3  => some .rbx
  | 4  => some .rsp | 5  => some .rbp | 6  => some .rsi | 7  => some .rdi
  | 8  => some .r8  | 9  => some .r9  | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 13 => some .r13 | 14 => some .r14 | 15 => some .r15
  | _  => none

/-- `true` iff the register is an extended GPR (`r8..r15`), requiring `REX.B`. -/
def Gpr.needsRexB (r : Gpr) : Bool := r.code ≥ 8

/-- Low 3 bits of the hardware register encoding (`0..7`). -/
def Gpr.low3 (r : Gpr) : UInt8 := r.code &&& 7

theorem Gpr.ofCode_code (r : Gpr) : Gpr.ofCode r.code = some r := by
  cases r <;> rfl

theorem Gpr.code_reconstruct (r : Gpr) :
    (if r.needsRexB then (8 : UInt8) else 0) + r.low3 = r.code := by
  cases r <;> rfl

theorem Gpr.low3_lt_8 (r : Gpr) : r.low3 < 8 := by
  cases r <;> decide

/-- x86-64 architectural arithmetic status flags (`RFLAGS` subset). -/
structure RFlags where
  cf : Bool
  pf : Bool
  af : Bool
  zf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Standard `RFLAGS` value produced by `xor r32, r32` (result is 0: ZF=1, PF=1, rest 0). -/
def xorZeroFlags : RFlags :=
  { cf := false, pf := true, af := false, zf := true, sf := false, of := false }

/-- x86-64 architectural state: 64-bit GPR file, `RFLAGS`, and byte-addressed memory. -/
structure X64State where
  regs  : Gpr → BitVec 64
  flags : RFlags
  mem   : BitVec 64 → UInt8

/-- Update a 64-bit GPR directly with a full 64-bit value. -/
def X64State.writeReg64 (st : X64State) (r : Gpr) (v : BitVec 64) : X64State :=
  { st with regs := fun g => if g = r then v else st.regs g }

/-- x86-64 32-bit GPR write semantics (Intel SDM Vol. 1 §3.4.1.1):
    writing a 32-bit operand to `r32` implicitly zero-extends bits `[63:32]` to `0`. -/
def X64State.writeReg32ZeroExt (st : X64State) (r : Gpr) (v : BitVec 32) : X64State :=
  st.writeReg64 r (BitVec.zeroExtend 64 v)

/-- Hypothetical partial 32-bit write that preserves bits `[63:32]` of the destination register
    (analogous to 8-bit/16-bit x86-64 partial writes), used for negative-control proofs. -/
def X64State.writeReg32PreserveHi (st : X64State) (r : Gpr) (v : BitVec 32) : X64State :=
  let hi := st.regs r &&& (0xFFFFFFFF00000000#64)
  st.writeReg64 r (hi ||| BitVec.zeroExtend 64 v)

/-- x86-64 constant-materialization instructions modeled in this proof. -/
inductive X64ConstInst : Type where
  /-- `movabs r64, imm64` (`REX.W + B8+rd io`, 10 bytes): writes full 64-bit immediate. -/
  | movAbs64 (dst : Gpr) (imm : BitVec 64)
  /-- `mov r32, imm32` (`[REX.B] + B8+rd id`, 5 or 6 bytes): writes 32-bit immediate
      with hardware implicit zero-extension into bits `[63:32]`. -/
  | movR32Imm32 (dst : Gpr) (imm : BitVec 32)
  /-- `mov r64, imm32` (`REX.W + C7 /0 id`, 7 bytes): writes sign-extended 32-bit immediate. -/
  | movR64Imm32Sext (dst : Gpr) (imm : BitVec 32)
  /-- `xor r32, r32` (`[REX.RB] + 31 /r`, 2 or 3 bytes): zeroes 64-bit register via
      32-bit write implicit zero-extension, and sets `RFLAGS` to `xorZeroFlags`. -/
  | xorR32R32 (dst : Gpr)
  deriving DecidableEq, Repr

/-- Destination register of a constant-materialization instruction. -/
def X64ConstInst.dst : X64ConstInst → Gpr
  | .movAbs64 d _       => d
  | .movR32Imm32 d _    => d
  | .movR64Imm32Sext d _ => d
  | .xorR32R32 d        => d

/-- Exact architectural operational semantics for `X64ConstInst`. -/
def execInst (inst : X64ConstInst) (st : X64State) : X64State :=
  match inst with
  | .movAbs64 dst imm       => st.writeReg64 dst imm
  | .movR32Imm32 dst imm    => st.writeReg32ZeroExt dst imm
  | .movR64Imm32Sext dst imm => st.writeReg64 dst (BitVec.signExtend 64 imm)
  | .xorR32R32 dst          =>
      let lo : BitVec 32 := BitVec.truncate 32 (st.regs dst)
      let st1 := st.writeReg32ZeroExt dst (lo ^^^ lo)
      { st1 with flags := xorZeroFlags }

theorem writeReg64_self (st : X64State) (r : Gpr) (v : BitVec 64) :
    (st.writeReg64 r v).regs r = v := by
  simp [X64State.writeReg64]

theorem writeReg64_other (st : X64State) (r g : Gpr) (v : BitVec 64) (h : g ≠ r) :
    (st.writeReg64 r v).regs g = st.regs g := by
  simp [X64State.writeReg64, h]

theorem writeReg64_eq_iff (st : X64State) (r : Gpr) (v1 v2 : BitVec 64) :
    st.writeReg64 r v1 = st.writeReg64 r v2 ↔ v1 = v2 := by
  constructor
  · intro h
    have hr := congrArg (fun s => s.regs r) h
    simpa [writeReg64_self] using hr
  · intro h
    rw [h]

theorem execInst_preserves_other_regs (inst : X64ConstInst) (st : X64State)
    (g : Gpr) (h : g ≠ inst.dst) :
    (execInst inst st).regs g = st.regs g := by
  cases inst <;>
    simp only [X64ConstInst.dst] at h <;>
    simp [execInst, X64State.writeReg32ZeroExt, X64State.writeReg64, h]

theorem execInst_preserves_mem (inst : X64ConstInst) (st : X64State) :
    (execInst inst st).mem = st.mem := by
  cases inst <;> rfl

theorem execMovAbs_preserves_flags (st : X64State) (dst : Gpr) (imm : BitVec 64) :
    (execInst (.movAbs64 dst imm) st).flags = st.flags := rfl

theorem execMovR32_preserves_flags (st : X64State) (dst : Gpr) (imm : BitVec 32) :
    (execInst (.movR32Imm32 dst imm) st).flags = st.flags := rfl

theorem execMovR64Sext_preserves_flags (st : X64State) (dst : Gpr) (imm : BitVec 32) :
    (execInst (.movR64Imm32Sext dst imm) st).flags = st.flags := rfl

/-- Implicit zero-extension guarantees bits `[63:32]` are strictly zero after `mov r32, imm32`,
    regardless of prior dirty upper bits in `dst`. -/
theorem writeReg32ZeroExt_upper32_zero (st : X64State) (dst : Gpr) (v : BitVec 32) :
    BitVec.extractLsb' 32 32 ((st.writeReg32ZeroExt dst v).regs dst) = 0#32 := by
  simp only [X64State.writeReg32ZeroExt, writeReg64_self]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth]
  have hv : v.toNat < 2 ^ 32 := v.isLt
  omega

/-- The 64-bit value written to `dst` by `mov r32, imm32` is completely independent of
    the previous 64-bit contents of `dst` (including arbitrary dirty upper 32 bits). -/
theorem mov_r32_indep_of_prior_dst (st1 st2 : X64State) (dst : Gpr) (imm : BitVec 32) :
    (execInst (.movR32Imm32 dst imm) st1).regs dst =
    (execInst (.movR32Imm32 dst imm) st2).regs dst := by
  simp [execInst, X64State.writeReg32ZeroExt, writeReg64_self]

/-! ============================================================================
    Part 2: Exact Zero-Extension & Sign-Extension Equivalence Theorems
    ============================================================================ -/

/-- Truncate a signed 64-bit immediate to its low 32-bit two's-complement pattern. -/
def truncate32 (imm : Int64) : BitVec 32 :=
  BitVec.truncate 32 imm.toBitVec

/-- Predicate: `imm` lies in the non-negative 31-bit signed range `[0, 0x7FFFFFFF]`. -/
def fitsU31 (imm : Int64) : Prop :=
  0 ≤ imm.toInt ∧ imm.toInt ≤ 0x7FFFFFFF

/-- Predicate: `imm` lies in the unsigned 32-bit range `[0, 0xFFFFFFFF]`. -/
def fitsU32 (imm : Int64) : Prop :=
  0 ≤ imm.toInt ∧ imm.toInt ≤ 0xFFFFFFFF

/-- Predicate: `imm` lies in the signed 32-bit range `[-0x80000000, 0x7FFFFFFF]`. -/
def fitsI32 (imm : Int64) : Prop :=
  -0x80000000 ≤ imm.toInt ∧ imm.toInt ≤ 0x7FFFFFFF

/-- Executable `Bool` guard for `0 ≤ imm ≤ 0x7FFFFFFF`. -/
def fitsU31Bool (imm : Int64) : Bool :=
  decide ((0 : Int64) ≤ imm) && decide (imm ≤ (0x7FFFFFFF : Int64))

/-- Executable `Bool` guard for `0 ≤ imm ≤ 0xFFFFFFFF`. -/
def fitsU32Bool (imm : Int64) : Bool :=
  decide ((0 : Int64) ≤ imm) && decide (imm ≤ (0xFFFFFFFF : Int64))

/-- Executable `Bool` guard for `-0x80000000 ≤ imm ≤ 0x7FFFFFFF`. -/
def fitsI32Bool (imm : Int64) : Bool :=
  decide ((-0x80000000 : Int64) ≤ imm) && decide (imm ≤ (0x7FFFFFFF : Int64))

theorem fitsU31Bool_iff (imm : Int64) : fitsU31Bool imm = true ↔ fitsU31 imm := by
  simp only [fitsU31Bool, fitsU31, Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le]
  have h0 : (0 : Int64).toInt = 0 := rfl
  have hmax : (0x7FFFFFFF : Int64).toInt = 0x7FFFFFFF := rfl
  rw [h0, hmax]

theorem fitsU32Bool_iff (imm : Int64) : fitsU32Bool imm = true ↔ fitsU32 imm := by
  simp only [fitsU32Bool, fitsU32, Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le]
  have h0 : (0 : Int64).toInt = 0 := rfl
  have hmax : (0xFFFFFFFF : Int64).toInt = 0xFFFFFFFF := rfl
  rw [h0, hmax]

theorem fitsI32Bool_iff (imm : Int64) : fitsI32Bool imm = true ↔ fitsI32 imm := by
  simp only [fitsI32Bool, fitsI32, Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le]
  have hmin : (-0x80000000 : Int64).toInt = -0x80000000 := rfl
  have hmax : (0x7FFFFFFF : Int64).toInt = 0x7FFFFFFF := rfl
  rw [hmin, hmax]

theorem fitsU31_imp_fitsU32 {imm : Int64} (h : fitsU31 imm) : fitsU32 imm := by
  unfold fitsU31 at h; unfold fitsU32; omega

theorem fitsU31_imp_fitsI32 {imm : Int64} (h : fitsU31 imm) : fitsI32 imm := by
  unfold fitsU31 at h; unfold fitsI32; omega

theorem fitsU31_iff_fitsU32_and_fitsI32 (imm : Int64) :
    fitsU31 imm ↔ fitsU32 imm ∧ fitsI32 imm := by
  unfold fitsU31 fitsU32 fitsI32
  omega

/-- Bit-vector characterization of zero-extending a 32-bit truncation back to 64 bits:
    `zeroExtend 64 (truncate 32 x) = x ↔ x.toNat < 2^32`. -/
theorem bv64_zeroExtend_truncate32_iff (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 x) = x ↔ x.toNat < 2 ^ 32 := by
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth] at hnat
    have hmod : x.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hlt : x.toNat % 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt] at hnat
    omega
  · intro hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt hlt]
    have h64 : x.toNat < 2 ^ 64 := x.isLt
    rw [Nat.mod_eq_of_lt h64]

/-- Linking `Int64.toInt` bounds `[0, 0xFFFFFFFF]` to `toBitVec.toNat < 2^32`. -/
theorem int64_fitsU32_iff_toNat_lt (imm : Int64) :
    fitsU32 imm ↔ imm.toBitVec.toNat < 2 ^ 32 := by
  unfold fitsU32
  have htoInt : imm.toInt = imm.toBitVec.toInt := rfl
  rw [htoInt, BitVec.toInt_eq_toNat_cond]
  have hlt := imm.toBitVec.isLt
  split <;> omega

/-- Exact `Int64` zero-extension equivalence: `zeroExtend 64 (truncate32 imm) = imm.toBitVec`
    iff `0 ≤ imm.toInt ≤ 0xFFFFFFFF`. -/
theorem int64_zeroExtend_truncate32_iff_u32 (imm : Int64) :
    BitVec.zeroExtend 64 (truncate32 imm) = imm.toBitVec ↔ fitsU32 imm := by
  unfold truncate32
  rw [bv64_zeroExtend_truncate32_iff, int64_fitsU32_iff_toNat_lt]

/-- Full-state operational equivalence for `mov r32, imm32` vs `movabs r64, imm64`
    over all `Int64` immediates (unsigned 32-bit range `0 ≤ imm ≤ 0xFFFFFFFF`). -/
theorem mov_r32_eq_movabs_iff_u32 (st : X64State) (dst : Gpr) (imm : Int64) :
    execInst (.movR32Imm32 dst (truncate32 imm)) st =
    execInst (.movAbs64 dst imm.toBitVec) st ↔ fitsU32 imm := by
  simp only [execInst, X64State.writeReg32ZeroExt, writeReg64_eq_iff]
  exact int64_zeroExtend_truncate32_iff_u32 imm

private theorem bmod_id_of_bounds {z : Int} (hlo : -(2 ^ 31 : Int) ≤ z) (hhi : z < 2 ^ 31) :
    z.bmod (2 ^ 32) = z := by
  dsimp only [Int.bmod]
  by_cases h0 : 0 ≤ z
  · have hmod : z % ((2 ^ 32 : Nat) : Int) = z := Int.emod_eq_of_lt h0 (by omega)
    rw [hmod]
    split <;> omega
  · have heq : z = (z + ((2 ^ 32 : Nat) : Int)) + ((2 ^ 32 : Nat) : Int) * (-1) := by omega
    have hmod : z % ((2 ^ 32 : Nat) : Int) = z + ((2 ^ 32 : Nat) : Int) := by
      conv => lhs; rw [heq]
      rw [Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    split <;> omega

/-- Bit-vector characterization of sign-extending a 32-bit truncation back to 64 bits:
    `signExtend 64 (truncate 32 x) = x ↔ -2^31 ≤ x.toInt ≤ 2^31 - 1`. -/
theorem bv64_signExtend_truncate32_iff (x : BitVec 64) :
    BitVec.signExtend 64 (BitVec.truncate 32 x) = x ↔
    -0x80000000 ≤ x.toInt ∧ x.toInt ≤ 0x7FFFFFFF := by
  constructor
  · intro h
    have hint := congrArg BitVec.toInt h
    rw [BitVec.toInt_signExtend] at hint
    have hmin : (min 64 32 : Nat) = 32 := rfl
    rw [hmin] at hint
    have hge := (BitVec.truncate 32 x).le_toInt
    have hlt := (BitVec.truncate 32 x).toInt_lt
    have hbmod := bmod_id_of_bounds (by omega : -(2 ^ 31 : Int) ≤ (BitVec.truncate 32 x).toInt)
      (by omega : (BitVec.truncate 32 x).toInt < 2 ^ 31)
    rw [hbmod] at hint
    omega
  · intro ⟨hlo, hhi⟩
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend]
    have hmin : (min 64 32 : Nat) = 32 := rfl
    rw [hmin]
    have hge := (BitVec.truncate 32 x).le_toInt
    have hlt32 := (BitVec.truncate 32 x).toInt_lt
    rw [bmod_id_of_bounds (by omega) (by omega)]
    rw [BitVec.toInt_eq_toNat_cond] at hlo hhi
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have hlt := x.isLt
    split at hlo
    · split at hhi
      · -- 0 ≤ x.toNat ≤ 2^31 - 1
        have hxn : x.toNat < 2 ^ 31 := by omega
        rw [Nat.mod_eq_of_lt (by omega)]
        split
        · omega
        · omega
      · omega
    · split at hhi
      · omega
      · -- 2^64 - 2^31 ≤ x.toNat < 2^64
        have hrem : x.toNat % 2 ^ 32 = x.toNat - (2 ^ 64 - 2 ^ 32) := by
          have h1 : x.toNat = (x.toNat - (2 ^ 64 - 2 ^ 32)) + 2 ^ 32 * (2 ^ 32 - 1) := by omega
          conv => lhs; rw [h1]
          rw [Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hrem]
        split
        · omega
        · omega

/-- Exact `Int64` sign-extension equivalence: `signExtend 64 (truncate32 imm) = imm.toBitVec`
    iff `-0x80000000 ≤ imm.toInt ≤ 0x7FFFFFFF`. -/
theorem int64_signExtend_truncate32_iff_i32 (imm : Int64) :
    BitVec.signExtend 64 (truncate32 imm) = imm.toBitVec ↔ fitsI32 imm := by
  unfold truncate32 fitsI32
  have htoInt : imm.toInt = imm.toBitVec.toInt := rfl
  rw [htoInt]
  exact bv64_signExtend_truncate32_iff imm.toBitVec

/-- Full-state operational equivalence for `mov r64, imm32` (sign-extending `C7 /0`) vs
    `movabs r64, imm64` over all `Int64` immediates. -/
theorem mov_r64_imm32_eq_movabs_iff_i32 (st : X64State) (dst : Gpr) (imm : Int64) :
    execInst (.movR64Imm32Sext dst (truncate32 imm)) st =
    execInst (.movAbs64 dst imm.toBitVec) st ↔ fitsI32 imm := by
  simp only [execInst, writeReg64_eq_iff]
  exact int64_signExtend_truncate32_iff_i32 imm

/-- Zero-extension and sign-extension of a 32-bit immediate agree iff its sign bit (bit 31)
    is `0`, i.e., `v.toNat < 2^31`. -/
theorem zeroExtend_eq_signExtend_iff_lt_half (v : BitVec 32) :
    BitVec.zeroExtend 64 v = BitVec.signExtend 64 v ↔ v.toNat < 2 ^ 31 := by
  have hzInt : (BitVec.zeroExtend 64 v).toInt = (v.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    have hv : v.toNat < 2 ^ 32 := v.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  have hsInt : (BitVec.signExtend 64 v).toInt = v.toInt := by
    rw [BitVec.toInt_signExtend]
    have hmin : (min 64 32 : Nat) = 32 := rfl
    rw [hmin]
    have hge := v.le_toInt
    have hlt := v.toInt_lt
    exact bmod_id_of_bounds (by omega) (by omega)
  constructor
  · intro h
    have hint := congrArg BitVec.toInt h
    rw [hzInt, hsInt, BitVec.toInt_eq_toNat_cond] at hint
    have hv : v.toNat < 2 ^ 32 := v.isLt
    split at hint <;> omega
  · intro hlt
    apply BitVec.eq_of_toInt_eq
    rw [hzInt, hsInt, BitVec.toInt_eq_toNat_cond]
    split <;> omega

/-- Primary Equivalence Theorem A (Signed `Int32` Immediate):
    For any signed 32-bit immediate `imm32 : Int32` (whose signed 64-bit value is
    `imm64 = signExtend 64 imm32.toBitVec`), `mov r32, imm32` (implicit zero-extension)
    produces the identical 64-bit register state to `movabs r64, imm64`
    **iff** `0 ≤ imm32.toInt ∧ imm32.toInt ≤ 0x7FFFFFFF`. -/
theorem mov_r32_signed_imm32_eq_movabs_iff_u31
    (st : X64State) (dst : Gpr) (imm32 : Int32) :
    execInst (.movR32Imm32 dst imm32.toBitVec) st =
    execInst (.movAbs64 dst (BitVec.signExtend 64 imm32.toBitVec)) st ↔
    0 ≤ imm32.toInt ∧ imm32.toInt ≤ 0x7FFFFFFF := by
  simp only [execInst, X64State.writeReg32ZeroExt, writeReg64_eq_iff]
  rw [zeroExtend_eq_signExtend_iff_lt_half]
  have htoInt : imm32.toInt = imm32.toBitVec.toInt := rfl
  rw [htoInt, BitVec.toInt_eq_toNat_cond]
  have hlt := imm32.toBitVec.isLt
  split <;> omega

/-- Primary Equivalence Theorem B (`i32`-Fittable `Int64` Constants):
    For any `Int64` constant `imm` fitting in signed 32 bits (`-0x80000000 ≤ imm ≤ 0x7FFFFFFF`),
    `mov r32, imm32` produces the identical 64-bit register state to `movabs r64, imm64`
    **iff** `0 ≤ imm.toInt ∧ imm.toInt ≤ 0x7FFFFFFF`. -/
theorem mov_r32_eq_movabs_within_i32_iff
    (st : X64State) (dst : Gpr) (imm : Int64) (hi32 : fitsI32 imm) :
    execInst (.movR32Imm32 dst (truncate32 imm)) st =
    execInst (.movAbs64 dst imm.toBitVec) st ↔ fitsU31 imm := by
  rw [mov_r32_eq_movabs_iff_u32]
  rw [fitsU31_iff_fitsU32_and_fitsI32]
  exact ⟨fun h => ⟨h, hi32⟩, fun h => h.1⟩

/-- Primary Equivalence Theorem C (Unrestricted Triple-Equivalence over All `Int64`):
    Over all 64-bit signed constants `imm : Int64`, BOTH `mov r32, imm32` (zero-extending)
    AND `mov r64, imm32` (sign-extending `C7 /0`) produce the identical 64-bit register state
    to `movabs r64, imm64` **iff** `0 ≤ imm.toInt ∧ imm.toInt ≤ 0x7FFFFFFF`. -/
theorem mov_r32_and_mov_r64_imm32_eq_movabs_iff_u31
    (st : X64State) (dst : Gpr) (imm : Int64) :
    (execInst (.movR32Imm32 dst (truncate32 imm)) st =
       execInst (.movAbs64 dst imm.toBitVec) st ∧
     execInst (.movR64Imm32Sext dst (truncate32 imm)) st =
       execInst (.movAbs64 dst imm.toBitVec) st) ↔
    fitsU31 imm := by
  rw [mov_r32_eq_movabs_iff_u32, mov_r64_imm32_eq_movabs_iff_i32, fitsU31_iff_fitsU32_and_fitsI32]

/-- Direct soundness corollary: whenever `0 ≤ imm.toInt ≤ 0x7FFFFFFF`,
    `mov r32, imm32` produces the exact same full architectural state (all 16 GPRs,
    `RFLAGS`, and memory) as `movabs r64, imm64`. -/
theorem mov_r32_of_u31_sound (st : X64State) (dst : Gpr) (imm : Int64) (h : fitsU31 imm) :
    execInst (.movR32Imm32 dst (truncate32 imm)) st =
    execInst (.movAbs64 dst imm.toBitVec) st :=
  (mov_r32_eq_movabs_iff_u32 st dst imm).mpr (fitsU31_imp_fitsU32 h)

/-! ============================================================================
    Part 3: Compact Constant Materialization Lowering Soundness
    ============================================================================ -/

/-- Conservative 3-tier compact constant lowering:
    - `0 ≤ imm ≤ 0x7FFFFFFF` → `mov r32, imm32` (5–6 bytes, implicit zero-extension)
    - `-0x80000000 ≤ imm < 0` → `mov r64, imm32` (7 bytes, sign-extension `C7 /0`)
    - otherwise → `movabs r64, imm64` (10 bytes). -/
def emitCompactConstU31 (dst : Gpr) (imm : Int64) : X64ConstInst :=
  if fitsU31Bool imm then
    .movR32Imm32 dst (truncate32 imm)
  else if fitsI32Bool imm then
    .movR64Imm32Sext dst (truncate32 imm)
  else
    .movAbs64 dst imm.toBitVec

/-- Optimal 3-tier compact constant lowering (exploiting full unsigned `u32` zero-extension):
    - `0 ≤ imm ≤ 0xFFFFFFFF` → `mov r32, imm32` (5–6 bytes, implicit zero-extension)
    - `-0x80000000 ≤ imm < 0` → `mov r64, imm32` (7 bytes, sign-extension `C7 /0`)
    - otherwise → `movabs r64, imm64` (10 bytes). -/
def emitCompactConstU32 (dst : Gpr) (imm : Int64) : X64ConstInst :=
  if fitsU32Bool imm then
    .movR32Imm32 dst (truncate32 imm)
  else if fitsI32Bool imm then
    .movR64Imm32Sext dst (truncate32 imm)
  else
    .movAbs64 dst imm.toBitVec

/-- Total Soundness Theorem 1: `emitCompactConstU31` is unconditionally observationally
    equivalent to `movabs r64, imm64` on the full `X64State` for every `dst` and every `Int64`. -/
theorem emitCompactConstU31_sound (st : X64State) (dst : Gpr) (imm : Int64) :
    execInst (emitCompactConstU31 dst imm) st =
    execInst (.movAbs64 dst imm.toBitVec) st := by
  unfold emitCompactConstU31
  split
  · rename_i h
    exact mov_r32_of_u31_sound st dst imm ((fitsU31Bool_iff imm).mp h)
  · split
    · rename_i h
      exact (mov_r64_imm32_eq_movabs_iff_i32 st dst imm).mpr ((fitsI32Bool_iff imm).mp h)
    · rfl

/-- Total Soundness Theorem 2: `emitCompactConstU32` is unconditionally observationally
    equivalent to `movabs r64, imm64` on the full `X64State` for every `dst` and every `Int64`. -/
theorem emitCompactConstU32_sound (st : X64State) (dst : Gpr) (imm : Int64) :
    execInst (emitCompactConstU32 dst imm) st =
    execInst (.movAbs64 dst imm.toBitVec) st := by
  unfold emitCompactConstU32
  split
  · rename_i h
    exact (mov_r32_eq_movabs_iff_u32 st dst imm).mpr ((fitsU32Bool_iff imm).mp h)
  · split
    · rename_i h
      exact (mov_r64_imm32_eq_movabs_iff_i32 st dst imm).mpr ((fitsI32Bool_iff imm).mp h)
    · rfl

/-- `xor r32, r32` produces the identical 64-bit register file as `movabs r64, 0`
    (via `x ^^^ x = 0#32` and 32-bit write implicit zero-extension). -/
theorem xor_r32_r32_regs_eq_movabs_zero (st : X64State) (dst : Gpr) :
    (execInst (.xorR32R32 dst) st).regs = (execInst (.movAbs64 dst 0#64) st).regs := by
  funext g
  simp only [execInst, X64State.writeReg32ZeroExt, X64State.writeReg64]
  split
  · rw [BitVec.xor_self]
    rfl
  · rfl

/-- `xor r32, r32` preserves memory identically to `movabs r64, 0`. -/
theorem xor_r32_r32_mem_eq_movabs_zero (st : X64State) (dst : Gpr) :
    (execInst (.xorR32R32 dst) st).mem = (execInst (.movAbs64 dst 0#64) st).mem := rfl

/-! ============================================================================
    Part 4: x86-64 Byte-Level Encoding, Decoding & Code-Size Optimality
    ============================================================================ -/

/-- Serialize a 32-bit immediate into 4 little-endian bytes. -/
def leBytes32 (v : BitVec 32) : List UInt8 :=
  [ UInt8.ofNat (v.toNat % 256)
  , UInt8.ofNat ((v.toNat / 256) % 256)
  , UInt8.ofNat ((v.toNat / 65536) % 256)
  , UInt8.ofNat ((v.toNat / 16777216) % 256) ]

/-- Deserialize 4 little-endian bytes into a 32-bit immediate. -/
def decodeLe32 : List UInt8 → Option (BitVec 32)
  | [b0, b1, b2, b3] =>
      some (BitVec.ofNat 32
        (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216))
  | _ => none

/-- Serialize a 64-bit immediate into 8 little-endian bytes. -/
def leBytes64 (v : BitVec 64) : List UInt8 :=
  leBytes32 (BitVec.truncate 32 v) ++ leBytes32 (BitVec.extractLsb' 32 32 v)

/-- Deserialize 8 little-endian bytes into a 64-bit immediate. -/
def decodeLe64 : List UInt8 → Option (BitVec 64)
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
      match decodeLe32 [b0, b1, b2, b3], decodeLe32 [b4, b5, b6, b7] with
      | some lo, some hi =>
          some (BitVec.ofNat 64 (lo.toNat + hi.toNat * 2 ^ 32))
      | _, _ => none
  | _ => none

private theorem uint8_ofNat_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  change (BitVec.ofNat 8 n).toNat = n % 256
  simp [BitVec.toNat_ofNat]

theorem decodeLe32_leBytes32 (v : BitVec 32) :
    decodeLe32 (leBytes32 v) = some v := by
  simp only [leBytes32, decodeLe32, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, uint8_ofNat_toNat]
  have hv : v.toNat < 2 ^ 32 := v.isLt
  omega

theorem decodeLe64_leBytes64 (v : BitVec 64) :
    decodeLe64 (leBytes64 v) = some v := by
  have hlo := decodeLe32_leBytes32 (BitVec.truncate 32 v)
  have hhi := decodeLe32_leBytes32 (BitVec.extractLsb' 32 32 v)
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, decodeLe64]
  simp only [leBytes32] at hlo hhi
  rw [hlo, hhi]
  simp only [Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  have hv : v.toNat < 2 ^ 64 := v.isLt
  omega

/-- Exact x86-64 machine-code byte encoder for `X64ConstInst`. -/
def encodeInst : X64ConstInst → List UInt8
  | .movR32Imm32 dst imm =>
      let opc := (0xB8 : UInt8) + dst.low3
      if dst.needsRexB then
        0x41 :: opc :: leBytes32 imm
      else
        opc :: leBytes32 imm
  | .movR64Imm32Sext dst imm =>
      let rex : UInt8 := if dst.needsRexB then 0x49 else 0x48
      let modrm : UInt8 := 0xC0 + dst.low3
      rex :: 0xC7 :: modrm :: leBytes32 imm
  | .movAbs64 dst imm =>
      let rex : UInt8 := if dst.needsRexB then 0x49 else 0x48
      let opc : UInt8 := (0xB8 : UInt8) + dst.low3
      rex :: opc :: leBytes64 imm
  | .xorR32R32 dst =>
      let modrm : UInt8 := 0xC0 + dst.low3 * 8 + dst.low3
      if dst.needsRexB then
        [0x45, 0x31, modrm]
      else
        [0x31, modrm]

/-- Exact x86-64 machine-code byte decoder for `X64ConstInst`. -/
def decodeInst : List UInt8 → Option X64ConstInst
  | opc :: b0 :: b1 :: b2 :: b3 :: [] =>
      if 0xB8 ≤ opc ∧ opc ≤ 0xBF then
        match Gpr.ofCode (opc - 0xB8), decodeLe32 [b0, b1, b2, b3] with
        | some d, some imm => some (.movR32Imm32 d imm)
        | _, _ => none
      else none
  | rex :: opc :: b0 :: b1 :: b2 :: b3 :: [] =>
      if rex = 0x41 ∧ 0xB8 ≤ opc ∧ opc ≤ 0xBF then
        match Gpr.ofCode (8 + (opc - 0xB8)), decodeLe32 [b0, b1, b2, b3] with
        | some d, some imm => some (.movR32Imm32 d imm)
        | _, _ => none
      else none
  | rex :: opc :: modrm :: b0 :: b1 :: b2 :: b3 :: [] =>
      if (rex = 0x48 ∨ rex = 0x49) ∧ opc = 0xC7 ∧ 0xC0 ≤ modrm ∧ modrm ≤ 0xC7 then
        let hi : UInt8 := if rex = 0x49 then 8 else 0
        match Gpr.ofCode (hi + (modrm - 0xC0)), decodeLe32 [b0, b1, b2, b3] with
        | some d, some imm => some (.movR64Imm32Sext d imm)
        | _, _ => none
      else none
  | rex :: opc :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: [] =>
      if (rex = 0x48 ∨ rex = 0x49) ∧ 0xB8 ≤ opc ∧ opc ≤ 0xBF then
        let hi : UInt8 := if rex = 0x49 then 8 else 0
        match Gpr.ofCode (hi + (opc - 0xB8)), decodeLe64 [b0, b1, b2, b3, b4, b5, b6, b7] with
        | some d, some imm => some (.movAbs64 d imm)
        | _, _ => none
      else none
  | [opc, modrm] =>
      if opc = 0x31 ∧ 0xC0 ≤ modrm then
        let r1 := (modrm - 0xC0) / 8
        let r2 := (modrm - 0xC0) % 8
        if r1 = r2 then
          match Gpr.ofCode r2 with
          | some d => some (.xorR32R32 d)
          | none => none
        else none
      else none
  | [rex, opc, modrm] =>
      if rex = 0x45 ∧ opc = 0x31 ∧ 0xC0 ≤ modrm then
        let r1 := (modrm - 0xC0) / 8
        let r2 := (modrm - 0xC0) % 8
        if r1 = r2 then
          match Gpr.ofCode (8 + r2) with
          | some d => some (.xorR32R32 d)
          | none => none
        else none
      else none
  | _ => none

theorem encode_movR32Imm32_len (dst : Gpr) (imm : BitVec 32) :
    (encodeInst (.movR32Imm32 dst imm)).length = if dst.needsRexB then 6 else 5 := by
  cases dst <;> rfl

theorem encode_movR64Imm32Sext_len (dst : Gpr) (imm : BitVec 32) :
    (encodeInst (.movR64Imm32Sext dst imm)).length = 7 := by
  cases dst <;> rfl

theorem encode_movAbs64_len (dst : Gpr) (imm : BitVec 64) :
    (encodeInst (.movAbs64 dst imm)).length = 10 := by
  cases dst <;> rfl

theorem encode_xorR32R32_len (dst : Gpr) :
    (encodeInst (.xorR32R32 dst)).length = if dst.needsRexB then 3 else 2 := by
  cases dst <;> rfl

/-- Compact lowering for `0 ≤ imm ≤ 0x7FFFFFFF` always encodes in at most 6 bytes
    (5 bytes for `r0..r7`, 6 bytes for `r8..r15`), saving 4–5 bytes vs 10-byte `movabs`. -/
theorem emitCompactConstU31_saves_bytes_u31 (dst : Gpr) (imm : Int64) (h : fitsU31 imm) :
    (encodeInst (emitCompactConstU31 dst imm)).length ≤ 6 ∧
    (encodeInst (emitCompactConstU31 dst imm)).length + 4 ≤
      (encodeInst (.movAbs64 dst imm.toBitVec)).length := by
  have hb : fitsU31Bool imm = true := (fitsU31Bool_iff imm).mpr h
  simp only [emitCompactConstU31, hb, ↓reduceIte, encode_movR32Imm32_len, encode_movAbs64_len]
  cases dst <;> decide

/-- Compact lowering never exceeds the 10-byte length of `movabs`. -/
theorem emitCompactConstU32_len_le_movabs (dst : Gpr) (imm : Int64) :
    (encodeInst (emitCompactConstU32 dst imm)).length ≤
    (encodeInst (.movAbs64 dst imm.toBitVec)).length := by
  unfold emitCompactConstU32
  split
  · rw [encode_movR32Imm32_len, encode_movAbs64_len]; cases dst <;> decide
  · split
    · rw [encode_movR64Imm32Sext_len, encode_movAbs64_len]; decide
    · exact Nat.le_refl _

/-- Byte-level encode → decode round-trip for `mov r32, imm32` across all 16 GPRs. -/
theorem decode_encode_movR32Imm32 (dst : Gpr) (imm : BitVec 32) :
    decodeInst (encodeInst (.movR32Imm32 dst imm)) = some (.movR32Imm32 dst imm) := by
  have hle := decodeLe32_leBytes32 imm
  simp only [leBytes32] at hle
  cases dst <;>
    simp [encodeInst, Gpr.needsRexB, Gpr.low3, Gpr.code, leBytes32, decodeInst, Gpr.ofCode, hle]

/-- Byte-level encode → decode round-trip for `mov r64, imm32` across all 16 GPRs. -/
theorem decode_encode_movR64Imm32Sext (dst : Gpr) (imm : BitVec 32) :
    decodeInst (encodeInst (.movR64Imm32Sext dst imm)) = some (.movR64Imm32Sext dst imm) := by
  have hle := decodeLe32_leBytes32 imm
  simp only [leBytes32] at hle
  cases dst <;>
    (simp only [encodeInst, Gpr.needsRexB, Gpr.low3, Gpr.code, leBytes32, decodeInst, Gpr.ofCode,
      hle]; rfl)

/-- Byte-level encode → decode round-trip for `movabs r64, imm64` across all 16 GPRs. -/
theorem decode_encode_movAbs64 (dst : Gpr) (imm : BitVec 64) :
    decodeInst (encodeInst (.movAbs64 dst imm)) = some (.movAbs64 dst imm) := by
  have hle := decodeLe64_leBytes64 imm
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append] at hle
  cases dst <;>
    (simp only [encodeInst, Gpr.needsRexB, Gpr.low3, Gpr.code, leBytes64, leBytes32, decodeInst,
      Gpr.ofCode, List.cons_append, List.nil_append, hle]; rfl)

/-- Byte-level encode → decode round-trip for `xor r32, r32` across all 16 GPRs. -/
theorem decode_encode_xorR32R32 (dst : Gpr) :
    decodeInst (encodeInst (.xorR32R32 dst)) = some (.xorR32R32 dst) := by
  cases dst <;> decide

/-- Universal encode → decode round-trip for all `X64ConstInst`. -/
theorem decode_encode_inst (inst : X64ConstInst) :
    decodeInst (encodeInst inst) = some inst := by
  cases inst with
  | movR32Imm32 d imm => exact decode_encode_movR32Imm32 d imm
  | movR64Imm32Sext d imm => exact decode_encode_movR64Imm32Sext d imm
  | movAbs64 d imm => exact decode_encode_movAbs64 d imm
  | xorR32R32 d => exact decode_encode_xorR32R32 d

/-- End-to-End Compiler Pipeline Soundness:
    lowering `imm` via `emitCompactConstU31`, encoding to x86-64 machine bytes, decoding,
    and executing produces the exact same full `X64State` as `movabs r64, imm64`. -/
theorem end_to_end_compact_const_u31_sound (st : X64State) (dst : Gpr) (imm : Int64) :
    (decodeInst (encodeInst (emitCompactConstU31 dst imm))).map (fun i => execInst i st) =
    some (execInst (.movAbs64 dst imm.toBitVec) st) := by
  rw [decode_encode_inst, Option.map_some, emitCompactConstU31_sound]

/-- End-to-End Compiler Pipeline Soundness (`emitCompactConstU32`). -/
theorem end_to_end_compact_const_u32_sound (st : X64State) (dst : Gpr) (imm : Int64) :
    (decodeInst (encodeInst (emitCompactConstU32 dst imm))).map (fun i => execInst i st) =
    some (execInst (.movAbs64 dst imm.toBitVec) st) := by
  rw [decode_encode_inst, Option.map_some, emitCompactConstU32_sound]

/-! ============================================================================
    Part 5: Explicit Fail-Closed Negative-Control Counterexamples
    ============================================================================ -/

/-- Negative Control 1 (Explicit Negative-Constant Sign-Extension Counterexample, `imm = -1`):
    For `imm = -1` (`0xFFFFFFFFFFFFFFFF`), `mov r32, 0xFFFFFFFF` implicitly zero-extends to
    `0x00000000FFFFFFFF` (`+4294967295`), NOT `0xFFFFFFFFFFFFFFFF` (`-1`). -/
theorem neg_ctrl_neg_one_values :
    BitVec.zeroExtend 64 (truncate32 (-1 : Int64)) = 0x00000000FFFFFFFF#64 ∧
    (-1 : Int64).toBitVec = 0xFFFFFFFFFFFFFFFF#64 ∧
    BitVec.zeroExtend 64 (truncate32 (-1 : Int64)) ≠ (-1 : Int64).toBitVec := by
  decide

theorem neg_ctrl_neg_one_sign_ext_mismatch (st : X64State) (dst : Gpr) :
    ¬ (execInst (.movR32Imm32 dst (truncate32 (-1 : Int64))) st =
       execInst (.movAbs64 dst (-1 : Int64).toBitVec) st) := by
  rw [mov_r32_eq_movabs_iff_u32]
  unfold fitsU32
  have h : (-1 : Int64).toInt = -1 := rfl
  omega

/-- Negative Control 2 (`imm = -0x80000000` / `Int32.minValue`):
    `mov r32, 0x80000000` produces `+2147483648` (`0x0000000080000000`),
    whereas `movabs r64, -2147483648` produces `0xFFFFFFFF80000000`. -/
theorem neg_ctrl_i32_min_sign_ext_mismatch (st : X64State) (dst : Gpr) :
    ¬ (execInst (.movR32Imm32 dst (truncate32 (-0x80000000 : Int64))) st =
       execInst (.movAbs64 dst (-0x80000000 : Int64).toBitVec) st) := by
  rw [mov_r32_eq_movabs_iff_u32]
  unfold fitsU32
  have h : (-0x80000000 : Int64).toInt = -0x80000000 := rfl
  omega

/-- Negative Control 3 (Universal Negative-Constant Obstruction):
    For EVERY negative 64-bit integer `imm < 0`, `mov r32, (truncate32 imm)` NEVER
    produces the same 64-bit register state as `movabs r64, imm` (implicit zero-extension
    always clears bit 63, whereas negative two's-complement constants have bit 63 set). -/
theorem neg_ctrl_all_negative_int64_fail_mov_r32 (st : X64State) (dst : Gpr)
    (imm : Int64) (hneg : imm < 0) :
    ¬ (execInst (.movR32Imm32 dst (truncate32 imm)) st =
       execInst (.movAbs64 dst imm.toBitVec) st) := by
  rw [mov_r32_eq_movabs_iff_u32]
  unfold fitsU32
  rw [Int64.lt_iff_toInt_lt] at hneg
  have h0 : (0 : Int64).toInt = 0 := rfl
  omega

/-- Negative Control 4 (`imm = 0x80000000 = +2147483648` fails sign-extending `mov r64, imm32`):
    `mov r64, imm32` (`C7 /0`) sign-extends bit 31 to `0xFFFFFFFF80000000` (`-2147483648`),
    which does NOT match `movabs r64, 0x80000000` (`+2147483648`). -/
theorem neg_ctrl_u32_high_bit_fails_mov_r64_sext (st : X64State) (dst : Gpr) :
    ¬ (execInst (.movR64Imm32Sext dst (truncate32 (0x80000000 : Int64))) st =
       execInst (.movAbs64 dst (0x80000000 : Int64).toBitVec) st) := by
  rw [mov_r64_imm32_eq_movabs_iff_i32]
  unfold fitsI32
  have h : (0x80000000 : Int64).toInt = 0x80000000 := rfl
  omega

/-- Negative Control 5 (`imm = 0x100000000 = 2^32` truncates to `0` under `mov r32, imm32`):
    Constants above `0xFFFFFFFF` lose their upper 32 bits under `mov r32, imm32`. -/
theorem neg_ctrl_above_u32_truncates_in_mov_r32 (st : X64State) (dst : Gpr) :
    ¬ (execInst (.movR32Imm32 dst (truncate32 (0x100000000 : Int64))) st =
       execInst (.movAbs64 dst (0x100000000 : Int64).toBitVec) st) := by
  rw [mov_r32_eq_movabs_iff_u32]
  unfold fitsU32
  have h : (0x100000000 : Int64).toInt = 0x100000000 := rfl
  omega

/-- Negative Control 6 (Why Implicit Zero-Extension Is Essential):
    A hypothetical 32-bit partial write that preserves bits `[63:32]` (like 8-bit/16-bit
    x86-64 writes) FAILS when `dst` initially holds dirty upper bits `0xDEADBEEF_00000000`. -/
theorem neg_ctrl_partial_write_without_zero_ext_fails :
    let st : X64State :=
      { regs := fun _ => 0xDEADBEEF00000000#64
      , flags := xorZeroFlags
      , mem := fun _ => 0 }
    ¬ ((st.writeReg32PreserveHi .rax 42#32).regs .rax =
       (execInst (.movAbs64 .rax 42#64) st).regs .rax) := by
  decide

/-- Negative Control 7 (`xor r32, r32` Clobbers `RFLAGS`):
    Even for `imm = 0`, `xor r32, r32` is NOT full-state equivalent to `movabs r64, 0`
    when live flags differ from `xorZeroFlags` (e.g., `CF = true`). -/
theorem neg_ctrl_xor_r32_clobbers_rflags :
    let st : X64State :=
      { regs := fun _ => 0#64
      , flags := { cf := true, pf := false, af := false, zf := false, sf := false, of := false }
      , mem := fun _ => 0 }
    ¬ (execInst (.xorR32R32 .rax) st = execInst (.movAbs64 .rax 0#64) st) := by
  intro st h
  have hcf := congrArg (fun s => s.flags.cf) h
  simp [execInst, xorZeroFlags, X64State.writeReg64, st] at hcf

/-! ============================================================================
    Part 6: Executable Kernel-Checked Witnesses (`decide`)
    ============================================================================ -/

theorem witness_range_guard_boundaries :
    fitsU31Bool (0 : Int64) = true ∧
    fitsU31Bool (1 : Int64) = true ∧
    fitsU31Bool (0x7FFFFFFF : Int64) = true ∧
    fitsU31Bool (0x80000000 : Int64) = false ∧
    fitsU31Bool (0xFFFFFFFF : Int64) = false ∧
    fitsU31Bool (-1 : Int64) = false ∧
    fitsU31Bool (-0x80000000 : Int64) = false ∧
    fitsU31Bool Int64.minValue = false ∧
    fitsU31Bool Int64.maxValue = false ∧
    fitsU32Bool (0x7FFFFFFF : Int64) = true ∧
    fitsU32Bool (0x80000000 : Int64) = true ∧
    fitsU32Bool (0xFFFFFFFF : Int64) = true ∧
    fitsU32Bool (0x100000000 : Int64) = false ∧
    fitsU32Bool (-1 : Int64) = false ∧
    fitsI32Bool (-0x80000000 : Int64) = true ∧
    fitsI32Bool (-0x80000001 : Int64) = false ∧
    fitsI32Bool (0x7FFFFFFF : Int64) = true ∧
    fitsI32Bool (0x80000000 : Int64) = false := by
  decide

theorem witness_byte_encodings :
    encodeInst (.movR32Imm32 .rax 0x12345678#32) =
      [0xB8, 0x78, 0x56, 0x34, 0x12] ∧
    encodeInst (.movR32Imm32 .r8 0x7FFFFFFF#32) =
      [0x41, 0xB8, 0xFF, 0xFF, 0xFF, 0x7F] ∧
    encodeInst (.movR64Imm32Sext .rax 0xFFFFFFFF#32) =
      [0x48, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF] ∧
    encodeInst (.movAbs64 .r15 0x0102030405060708#64) =
      [0x49, 0xBF, 0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01] ∧
    encodeInst (.xorR32R32 .rax) = [0x31, 0xC0] ∧
    encodeInst (.xorR32R32 .r8)  = [0x45, 0x31, 0xC0] := by
  decide

end ZedVerify.CompactConstZeroExtSound
