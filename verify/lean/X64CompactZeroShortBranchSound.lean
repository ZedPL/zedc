/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 Dead-Flag `mov r64, 0 -> xor r32, r32`, 32-Bit Zero-Extended Immediate
  Materialization, and Short `rel8` Branch Relaxation Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/X64CompactZeroShortBranchSound.lean
  Mirrors:
    - `zed/backend/x64_full/lower_ops.zed` (`emit_const_gpr`, `emit_const_gpr_fast`,
      `emit_const_i64_compact`)
    - `zed/backend/x64_full/mach_relax.zed` (`step_post_superopt`, `run_post_superopt_virt`)
    - `zed/backend/x64_full/superopt.zed` (`x64_superopt_flags_dead_after`)
    - `zed/backend/x64_full/mop_lower.zed` (`mop_compact_imm_inst`, `xor32_rr`, `mov_ri32`,
      `mov_eax_imm32`, `movabs`)
    - `zed/backend/x64_full/encode.zed` (`enc_gpr_mov_cond`, `encode_inst_into_ok`,
      `encode_inst_compact_into`)
    - `zed/backend/x64_full/branch_relax.zed` (`x64_disp_fits_rel8`, monotone
      fixed-point `JMP`/`Jcc` `rel32 -> rel8` relaxation)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — x86-64 Architectural Machine Model & Operational Semantics
    Part 2 — 32-Bit Zero-Extended Immediate & Compact Constant Materialization Soundness
    Part 3 — Backward `RFLAGS` Liveness Analysis & Dead-Flag `xor r32, r32` Soundness
    Part 4 — x86-64 Byte-Level Encoding, Decoding & Code-Size Optimality
    Part 5 — Variable-Length Machine Layout & Monotone `rel8` Branch Relaxation
    Part 6 — Coupled End-to-End Pipeline Soundness & Cross-Phase Synergy
    Part 7 — Constructive Negative-Control Counterexamples (Fail-Closed Necessity)
    Part 8 — Kernel-Checked Executable Witnesses (`decide` only)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/X64CompactZeroShortBranchSound.lean
-/

namespace ZedVerify.X64CompactZeroShortBranchSound

/-! ============================================================================
    Part 1: x86-64 Architectural Machine Model & Operational Semantics
    ============================================================================ -/

/-- All 16 architectural 64-bit x86-64 general-purpose registers (`rax`..`r15`). -/
inductive Gpr where
  | rax | rcx | rdx | rbx
  | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11
  | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Canonical 4-bit hardware register encoding (`0..15`). -/
def Gpr.toIdx : Gpr → Nat
  | .rax => 0  | .rcx => 1  | .rdx => 2  | .rbx => 3
  | .rsp => 4  | .rbp => 5  | .rsi => 6  | .rdi => 7
  | .r8  => 8  | .r9  => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- Inverse decoding from `0..15` to architectural GPR. -/
def Gpr.ofIdx? : Nat → Option Gpr
  | 0  => some .rax | 1  => some .rcx | 2  => some .rdx | 3  => some .rbx
  | 4  => some .rsp | 5  => some .rbp | 6  => some .rsi | 7  => some .rdi
  | 8  => some .r8  | 9  => some .r9  | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 13 => some .r13 | 14 => some .r14 | 15 => some .r15
  | _  => none

/-- Low 3 register bits encoded in opcode `+rd` or ModRM `reg`/`rm` fields. -/
def Gpr.low3 (r : Gpr) : Nat := r.toIdx % 8

/-- True iff register requires `REX.B` / `REX.R` high-register extension (`r8..r15`). -/
def Gpr.isExt (r : Gpr) : Bool := r.toIdx ≥ 8

/-- Complete list of all 16 GPRs for exhaustive executable checks. -/
def allGprs : List Gpr :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
   .r8,  .r9,  .r10, .r11, .r12, .r13, .r14, .r15]

theorem Gpr.toIdx_lt_16 (r : Gpr) : r.toIdx < 16 := by
  cases r <;> decide

theorem Gpr.low3_lt_8 (r : Gpr) : r.low3 < 8 := by
  cases r <;> decide

theorem Gpr.ofIdx?_toIdx (r : Gpr) : Gpr.ofIdx? r.toIdx = some r := by
  cases r <;> rfl

theorem Gpr.toIdx_injective {r1 r2 : Gpr} (h : r1.toIdx = r2.toIdx) : r1 = r2 := by
  have h1 := Gpr.ofIdx?_toIdx r1
  have h2 := Gpr.ofIdx?_toIdx r2
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

theorem Gpr.reconstruct_idx (r : Gpr) :
    (if r.isExt then 8 else 0) + r.low3 = r.toIdx := by
  cases r <;> decide

/-- Architectural `RFLAGS` arithmetic status flags (`CF`, `PF`, `ZF`, `SF`, `OF`). -/
structure RFlags where
  cf : Bool
  pf : Bool
  zf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Default cleared `RFLAGS` state. -/
def RFlags.zero : RFlags :=
  { cf := false, pf := false, zf := false, sf := false, of := false }

/-- Exact architectural `RFLAGS` produced by `xor r32, r32` (Intel SDM Vol. 2C:
    `CF := 0`, `OF := 0`, `SF := 0`, `ZF := 1`, `PF := 1` since `popcount(0x00) = 0` is even). -/
def RFlags.ofXorZero : RFlags :=
  { cf := false, pf := true, zf := true, sf := false, of := false }

/-- All 16 x86-64 condition codes (`0x0..0xF`). -/
inductive CondCode where
  | o  | no | b  | nb
  | e  | ne | be | a
  | s  | ns | p  | np
  | l  | ge | le | g
  deriving DecidableEq, Repr

/-- 4-bit opcode nibble (`0..15`) for `70+cc` (`Jcc rel8`), `0F 80+cc` (`Jcc rel32`),
    `0F 40+cc` (`CMOVcc`), and `0F 90+cc` (`SETcc`). -/
def CondCode.toNibble : CondCode → Nat
  | .o  => 0  | .no => 1  | .b  => 2  | .nb => 3
  | .e  => 4  | .ne => 5  | .be => 6  | .a  => 7
  | .s  => 8  | .ns => 9  | .p  => 10 | .np => 11
  | .l  => 12 | .ge => 13 | .le => 14 | .g  => 15

/-- Inverse decoding from `0..15` nibble to `CondCode`. -/
def CondCode.ofNibble? : Nat → Option CondCode
  | 0  => some .o  | 1  => some .no | 2  => some .b  | 3  => some .nb
  | 4  => some .e  | 5  => some .ne | 6  => some .be | 7  => some .a
  | 8  => some .s  | 9  => some .ns | 10 => some .p  | 11 => some .np
  | 12 => some .l  | 13 => some .ge | 14 => some .le | 15 => some .g
  | _  => none

/-- Logical negation of a condition code (flips bit 0 of the 4-bit nibble). -/
def CondCode.neg : CondCode → CondCode
  | .o  => .no | .no => .o  | .b  => .nb | .nb => .b
  | .e  => .ne | .ne => .e  | .be => .a  | .a  => .be
  | .s  => .ns | .ns => .s  | .p  => .np | .np => .p
  | .l  => .ge | .ge => .l  | .le => .g  | .g  => .le

/-- Architectural x86-64 condition-code evaluation against `RFLAGS`. -/
def evalCond (cc : CondCode) (f : RFlags) : Bool :=
  match cc with
  | .o  => f.of
  | .no => !f.of
  | .b  => f.cf
  | .nb => !f.cf
  | .e  => f.zf
  | .ne => !f.zf
  | .be => f.cf || f.zf
  | .a  => !(f.cf || f.zf)
  | .s  => f.sf
  | .ns => !f.sf
  | .p  => f.pf
  | .np => !f.pf
  | .l  => f.sf != f.of
  | .ge => !(f.sf != f.of)
  | .le => f.zf || (f.sf != f.of)
  | .g  => !(f.zf || (f.sf != f.of))

theorem CondCode.toNibble_lt_16 (cc : CondCode) : cc.toNibble < 16 := by
  cases cc <;> decide

theorem CondCode.ofNibble?_toNibble (cc : CondCode) :
    CondCode.ofNibble? cc.toNibble = some cc := by
  cases cc <;> rfl

theorem CondCode.neg_neg (cc : CondCode) : cc.neg.neg = cc := by
  cases cc <;> rfl

theorem evalCond_neg (cc : CondCode) (f : RFlags) :
    evalCond cc.neg f = !evalCond cc f := by
  cases cc <;> cases f <;> simp [CondCode.neg, evalCond]

/-- Even parity of the low 8 bits of a 64-bit result (x86-64 `PF`). -/
def evenParityLow8 (v : UInt64) : Bool :=
  let b := v.toNat % 256
  let p0 := (b / 1) % 2
  let p1 := (b / 2) % 2
  let p2 := (b / 4) % 2
  let p3 := (b / 8) % 2
  let p4 := (b / 16) % 2
  let p5 := (b / 32) % 2
  let p6 := (b / 64) % 2
  let p7 := (b / 128) % 2
  (p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7) % 2 == 0

/-- Sign bit (bit 63) of a 64-bit value. -/
def signBit64 (v : UInt64) : Bool :=
  v.toNat ≥ 0x8000000000000000

/-- Flags produced by a 64-bit bitwise logical instruction (`and`/`or`/`xor`/`test`). -/
def flagsOfLogic64 (res : UInt64) : RFlags :=
  { cf := false
  , pf := evenParityLow8 res
  , zf := res == 0
  , sf := signBit64 res
  , of := false }

theorem flagsOfLogic64_zero : flagsOfLogic64 0 = RFlags.ofXorZero := by
  decide

/-- Flags produced by 64-bit addition `a + b`. -/
def flagsOfAdd64 (a b : UInt64) : RFlags :=
  let res := a + b
  let cf := a.toNat + b.toNat ≥ 0x10000000000000000
  let sa := signBit64 a
  let sb := signBit64 b
  let sr := signBit64 res
  let of := (sa == sb) && (sr != sa)
  { cf := cf
  , pf := evenParityLow8 res
  , zf := res == 0
  , sf := sr
  , of := of }

/-- Flags produced by 64-bit subtraction `a - b` (shared by `sub` and `cmp`). -/
def flagsOfSub64 (a b : UInt64) : RFlags :=
  let res := a - b
  let cf := a.toNat < b.toNat
  let sa := signBit64 a
  let sb := signBit64 b
  let sr := signBit64 res
  let of := (sa != sb) && (sr != sa)
  { cf := cf
  , pf := evenParityLow8 res
  , zf := res == 0
  , sf := sr
  , of := of }

/-- Flags produced by 64-bit `adc a, b` with carry-in `cin`. -/
def flagsOfAdc64 (a b : UInt64) (cin : Bool) : RFlags :=
  let cNat : Nat := if cin then 1 else 0
  let c64 : UInt64 := if cin then 1 else 0
  let res := a + b + c64
  let cf := a.toNat + b.toNat + cNat ≥ 0x10000000000000000
  let sa := signBit64 a
  let sb := signBit64 b
  let sr := signBit64 res
  let of := (sa == sb) && (sr != sa)
  { cf := cf
  , pf := evenParityLow8 res
  , zf := res == 0
  , sf := sr
  , of := of }

/-- Flags produced by 64-bit `sbb a, b` with borrow-in `bin`. -/
def flagsOfSbb64 (a b : UInt64) (bin : Bool) : RFlags :=
  let bNat : Nat := if bin then 1 else 0
  let b64 : UInt64 := if bin then 1 else 0
  let res := a - b - b64
  let cf := a.toNat < b.toNat + bNat
  let sa := signBit64 a
  let sb := signBit64 b
  let sr := signBit64 res
  let of := (sa != sb) && (sr != sa)
  { cf := cf
  , pf := evenParityLow8 res
  , zf := res == 0
  , sf := sr
  , of := of }

/-- Architectural 64-bit register file. -/
abbrev RegFile := Gpr → UInt64

/-- Byte-addressed architectural memory. -/
abbrev Mem := UInt64 → UInt8

/-- Full x86-64 architectural machine state (GPRs + RFLAGS + Memory). -/
structure MachState where
  regs  : RegFile
  flags : RFlags
  mem   : Mem

/-- Update a 64-bit GPR (`writeReg64`). -/
def writeReg64 (rf : RegFile) (r : Gpr) (v : UInt64) : RegFile :=
  fun r' => if r' = r then v else rf r'

/-- Zero-extend a 32-bit unsigned value to 64 bits (Intel SDM Vol. 1 §3.4.1.1). -/
def zeroExt32 (v : UInt32) : UInt64 := v.toUInt64

/-- Sign-extend a 32-bit signed immediate to 64 bits (for `C7 /0` `mov r64, imm32`). -/
def signExt32 (v : Int32) : UInt64 := v.toInt64.toUInt64

/-- Architectural 32-bit GPR write: implicitly zero-extends bits `[63:32]` to 0. -/
def writeReg32ZeroExt (rf : RegFile) (r : Gpr) (v : UInt32) : RegFile :=
  writeReg64 rf r (zeroExt32 v)

/-- Hypothetical buggy 32-bit write that preserves upper 32 bits (used in negative controls). -/
def writeReg32PreserveHi (rf : RegFile) (r : Gpr) (v : UInt32) : RegFile :=
  let hi := rf r &&& 0xFFFFFFFF00000000
  writeReg64 rf r (hi ||| v.toUInt64)

theorem writeReg64_same (rf : RegFile) (r : Gpr) (v : UInt64) :
    writeReg64 rf r v r = v := by
  simp [writeReg64]

theorem writeReg64_other (rf : RegFile) {r r' : Gpr} (h : r' ≠ r) (v : UInt64) :
    writeReg64 rf r v r' = rf r' := by
  simp [writeReg64, h]

theorem writeReg32ZeroExt_same (rf : RegFile) (r : Gpr) (v : UInt32) :
    writeReg32ZeroExt rf r v r = zeroExt32 v := by
  simp [writeReg32ZeroExt, writeReg64]

theorem writeReg32ZeroExt_other (rf : RegFile) {r r' : Gpr} (h : r' ≠ r) (v : UInt32) :
    writeReg32ZeroExt rf r v r' = rf r' := by
  simp [writeReg32ZeroExt, writeReg64, h]

theorem writeReg32ZeroExt_clears_upper32 (rf : RegFile) (r : Gpr) (v : UInt32) :
    (writeReg32ZeroExt rf r v r).toNat < 0x100000000 := by
  simp only [writeReg32ZeroExt_same, zeroExt32, UInt32.toNat_toUInt64]
  exact v.toBitVec.isLt

theorem writeReg32ZeroExt_indep_old_dst (rf1 rf2 : RegFile) (r : Gpr) (v : UInt32)
    (hother : ∀ r', r' ≠ r → rf1 r' = rf2 r') :
    writeReg32ZeroExt rf1 r v = writeReg32ZeroExt rf2 r v := by
  funext r'
  by_cases h : r' = r
  · subst h; simp [writeReg32ZeroExt, writeReg64]
  · simp [writeReg32ZeroExt, writeReg64, h, hother r' h]

/-- Read 8 little-endian bytes from memory as a 64-bit word. -/
def loadU64 (m : Mem) (addr : UInt64) : UInt64 :=
  let b0 := (m (addr + 0)).toUInt64
  let b1 := (m (addr + 1)).toUInt64 <<< 8
  let b2 := (m (addr + 2)).toUInt64 <<< 16
  let b3 := (m (addr + 3)).toUInt64 <<< 24
  let b4 := (m (addr + 4)).toUInt64 <<< 32
  let b5 := (m (addr + 5)).toUInt64 <<< 40
  let b6 := (m (addr + 6)).toUInt64 <<< 48
  let b7 := (m (addr + 7)).toUInt64 <<< 56
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7

/-- Store a 64-bit word to memory in little-endian byte order. -/
def storeU64 (m : Mem) (addr : UInt64) (v : UInt64) : Mem :=
  fun a =>
    if a = addr + 0 then (v >>> 0).toUInt8
    else if a = addr + 1 then (v >>> 8).toUInt8
    else if a = addr + 2 then (v >>> 16).toUInt8
    else if a = addr + 3 then (v >>> 24).toUInt8
    else if a = addr + 4 then (v >>> 32).toUInt8
    else if a = addr + 5 then (v >>> 40).toUInt8
    else if a = addr + 6 then (v >>> 48).toUInt8
    else if a = addr + 7 then (v >>> 56).toUInt8
    else m a

/-- Symbolic label identifier for branch targets. -/
abbrev LabelId := Nat

/-- Encoded x86-64 branch displacement width (`rel8` short vs `rel32` near). -/
inductive BranchWidth where
  | rel8
  | rel32
  deriving DecidableEq, Repr

/-- x86-64 branch kind (`JMP` unconditional vs `Jcc` conditional). -/
inductive BranchKind where
  | jmp
  | jcc (cc : CondCode)
  deriving DecidableEq, Repr

/-- Non-branch x86-64 machine instructions modeled in the optimization pipeline. -/
inductive X64Inst where
  | movabs64    (dst : Gpr) (imm : Int64)
  | movRI32Sext (dst : Gpr) (imm : Int32)
  | movRI32Zext (dst : Gpr) (imm : UInt32)
  | xor32Self   (dst : Gpr)
  | movRR       (dst src : Gpr)
  | leaDisp     (dst base : Gpr) (disp : Int32)
  | load64      (dst base : Gpr) (disp : Int32)
  | store64     (base src : Gpr) (disp : Int32)
  | addRR       (dst src : Gpr)
  | subRR       (dst src : Gpr)
  | andRR       (dst src : Gpr)
  | orRR        (dst src : Gpr)
  | xorRR       (dst src : Gpr)
  | cmpRR       (lhs rhs : Gpr)
  | cmpRI       (lhs : Gpr) (imm : Int32)
  | testRR      (lhs rhs : Gpr)
  | cmovCC      (cc : CondCode) (dst src : Gpr)
  | setCC       (cc : CondCode) (dst : Gpr)
  | adcRR       (dst src : Gpr)
  | sbbRR       (dst src : Gpr)
  | nop
  deriving DecidableEq, Repr

/-- Operational semantics for a single non-branch x86-64 instruction. -/
def stepInst (inst : X64Inst) (st : MachState) : MachState :=
  match inst with
  | .movabs64 dst imm =>
    { st with regs := writeReg64 st.regs dst imm.toUInt64 }
  | .movRI32Sext dst imm =>
    { st with regs := writeReg64 st.regs dst (signExt32 imm) }
  | .movRI32Zext dst imm =>
    { st with regs := writeReg32ZeroExt st.regs dst imm }
  | .xor32Self dst =>
    { st with regs := writeReg32ZeroExt st.regs dst 0, flags := RFlags.ofXorZero }
  | .movRR dst src =>
    { st with regs := writeReg64 st.regs dst (st.regs src) }
  | .leaDisp dst base disp =>
    { st with regs := writeReg64 st.regs dst (st.regs base + signExt32 disp) }
  | .load64 dst base disp =>
    let addr := st.regs base + signExt32 disp
    { st with regs := writeReg64 st.regs dst (loadU64 st.mem addr) }
  | .store64 base src disp =>
    let addr := st.regs base + signExt32 disp
    { st with mem := storeU64 st.mem addr (st.regs src) }
  | .addRR dst src =>
    let a := st.regs dst
    let b := st.regs src
    { st with regs := writeReg64 st.regs dst (a + b), flags := flagsOfAdd64 a b }
  | .subRR dst src =>
    let a := st.regs dst
    let b := st.regs src
    { st with regs := writeReg64 st.regs dst (a - b), flags := flagsOfSub64 a b }
  | .andRR dst src =>
    let res := st.regs dst &&& st.regs src
    { st with regs := writeReg64 st.regs dst res, flags := flagsOfLogic64 res }
  | .orRR dst src =>
    let res := st.regs dst ||| st.regs src
    { st with regs := writeReg64 st.regs dst res, flags := flagsOfLogic64 res }
  | .xorRR dst src =>
    let res := st.regs dst ^^^ st.regs src
    { st with regs := writeReg64 st.regs dst res, flags := flagsOfLogic64 res }
  | .cmpRR lhs rhs =>
    { st with flags := flagsOfSub64 (st.regs lhs) (st.regs rhs) }
  | .cmpRI lhs imm =>
    { st with flags := flagsOfSub64 (st.regs lhs) (signExt32 imm) }
  | .testRR lhs rhs =>
    { st with flags := flagsOfLogic64 (st.regs lhs &&& st.regs rhs) }
  | .cmovCC cc dst src =>
    if evalCond cc st.flags then
      { st with regs := writeReg64 st.regs dst (st.regs src) }
    else st
  | .setCC cc dst =>
    let low : UInt64 := if evalCond cc st.flags then 1 else 0
    let old := st.regs dst &&& 0xFFFFFFFFFFFFFF00
    { st with regs := writeReg64 st.regs dst (old ||| low) }
  | .adcRR dst src =>
    let a := st.regs dst
    let b := st.regs src
    let c64 : UInt64 := if st.flags.cf then 1 else 0
    { st with
      regs  := writeReg64 st.regs dst (a + b + c64)
      flags := flagsOfAdc64 a b st.flags.cf }
  | .sbbRR dst src =>
    let a := st.regs dst
    let b := st.regs src
    let b64 : UInt64 := if st.flags.cf then 1 else 0
    { st with
      regs  := writeReg64 st.regs dst (a - b - b64)
      flags := flagsOfSbb64 a b st.flags.cf }
  | .nop => st

/-- Frame preservation theorems for constant-materialization instructions. -/
theorem stepInst_movabs64_flags (dst : Gpr) (imm : Int64) (st : MachState) :
    (stepInst (.movabs64 dst imm) st).flags = st.flags := rfl

theorem stepInst_movabs64_mem (dst : Gpr) (imm : Int64) (st : MachState) :
    (stepInst (.movabs64 dst imm) st).mem = st.mem := rfl

theorem stepInst_movRI32Zext_flags (dst : Gpr) (imm : UInt32) (st : MachState) :
    (stepInst (.movRI32Zext dst imm) st).flags = st.flags := rfl

theorem stepInst_movRI32Zext_mem (dst : Gpr) (imm : UInt32) (st : MachState) :
    (stepInst (.movRI32Zext dst imm) st).mem = st.mem := rfl

theorem stepInst_movRI32Sext_flags (dst : Gpr) (imm : Int32) (st : MachState) :
    (stepInst (.movRI32Sext dst imm) st).flags = st.flags := rfl

theorem stepInst_movRI32Sext_mem (dst : Gpr) (imm : Int32) (st : MachState) :
    (stepInst (.movRI32Sext dst imm) st).mem = st.mem := rfl

theorem stepInst_xor32Self_regs_zero (dst : Gpr) (st : MachState) :
    (stepInst (.xor32Self dst) st).regs dst = 0 := by
  simp [stepInst, writeReg32ZeroExt, writeReg64, zeroExt32]

theorem stepInst_xor32Self_regs_other (dst r : Gpr) (h : r ≠ dst) (st : MachState) :
    (stepInst (.xor32Self dst) st).regs r = st.regs r := by
  simp [stepInst, writeReg32ZeroExt, writeReg64, h]

theorem stepInst_xor32Self_mem (dst : Gpr) (st : MachState) :
    (stepInst (.xor32Self dst) st).mem = st.mem := rfl

theorem stepInst_xor32Self_flags (dst : Gpr) (st : MachState) :
    (stepInst (.xor32Self dst) st).flags = RFlags.ofXorZero := rfl

theorem stepInst_xor32Self_regs_eq_movabs_zero (dst : Gpr) (st : MachState) :
    (stepInst (.xor32Self dst) st).regs = (stepInst (.movabs64 dst 0) st).regs := by
  funext r
  by_cases h : r = dst
  · subst h
    simp only [stepInst, writeReg32ZeroExt, writeReg64, zeroExt32, ↓reduceIte]
    decide
  · simp [stepInst, writeReg32ZeroExt, writeReg64, h]

/-! ============================================================================
    Part 2: 32-Bit Zero-Extended Immediate & Compact Constant Materialization
    ============================================================================ -/

/-- Mathematical unsigned 32-bit range predicate (`0 ≤ imm ≤ 2^32 - 1`). -/
def FitsU32 (imm : Int64) : Prop :=
  0 ≤ imm.toInt ∧ imm.toInt ≤ 0xFFFFFFFF

/-- Mathematical unsigned 31-bit overlap predicate (`0 ≤ imm ≤ 2^31 - 1`). -/
def FitsU31 (imm : Int64) : Prop :=
  0 ≤ imm.toInt ∧ imm.toInt ≤ 0x7FFFFFFF

/-- Mathematical signed 32-bit range predicate (`-2^31 ≤ imm ≤ 2^31 - 1`). -/
def FitsI32 (imm : Int64) : Prop :=
  -0x80000000 ≤ imm.toInt ∧ imm.toInt ≤ 0x7FFFFFFF

/-- Executable `Bool` guard for `FitsU32` (`mov r32, imm32`). -/
def fitsU32Bool (imm : Int64) : Bool :=
  (0 : Int64) ≤ imm && imm ≤ (0xFFFFFFFF : Int64)

/-- Executable `Bool` guard for `FitsU31` (overlap of zero-ext and sign-ext). -/
def fitsU31Bool (imm : Int64) : Bool :=
  (0 : Int64) ≤ imm && imm ≤ (0x7FFFFFFF : Int64)

/-- Executable `Bool` guard for `FitsI32` (`mov r64, imm32` sign-extending `C7 /0`). -/
def fitsI32Bool (imm : Int64) : Bool :=
  (-0x80000000 : Int64) ≤ imm && imm ≤ (0x7FFFFFFF : Int64)

theorem fitsU32Bool_iff (imm : Int64) :
    fitsU32Bool imm = true ↔ FitsU32 imm := by
  simp only [fitsU32Bool, FitsU32, Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le]
  have h0 : (0 : Int64).toInt = 0 := by decide
  have h1 : (0xFFFFFFFF : Int64).toInt = 0xFFFFFFFF := by decide
  rw [h0, h1]

theorem fitsU31Bool_iff (imm : Int64) :
    fitsU31Bool imm = true ↔ FitsU31 imm := by
  simp only [fitsU31Bool, FitsU31, Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le]
  have h0 : (0 : Int64).toInt = 0 := by decide
  have h1 : (0x7FFFFFFF : Int64).toInt = 0x7FFFFFFF := by decide
  rw [h0, h1]

theorem fitsI32Bool_iff (imm : Int64) :
    fitsI32Bool imm = true ↔ FitsI32 imm := by
  simp only [fitsI32Bool, FitsI32, Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le]
  have h0 : (-0x80000000 : Int64).toInt = -0x80000000 := by decide
  have h1 : (0x7FFFFFFF : Int64).toInt = 0x7FFFFFFF := by decide
  rw [h0, h1]

/-- Low 32-bit unsigned truncation of a signed 64-bit immediate. -/
def truncU32 (imm : Int64) : UInt32 := imm.toUInt64.toUInt32

/-- Low 32-bit signed truncation of a signed 64-bit immediate. -/
def truncI32 (imm : Int64) : Int32 := imm.toInt32

/-- Exact `Int64.toInt` vs `UInt64.toNat` relation for non-negative `Int64`. -/
private theorem int64_toUInt64_toNat_of_nonneg (imm : Int64) (hnn : 0 ≤ imm.toInt) :
    (imm.toUInt64.toNat : Int) = imm.toInt := by
  have hlt : imm.toBitVec.toNat < 2 ^ 63 := by
    have hbv : imm.toInt = imm.toBitVec.toInt := rfl
    rw [hbv, BitVec.toInt_eq_toNat_cond] at hnn
    split at hnn
    · omega
    · have hlt64 := imm.toBitVec.isLt
      omega
  have hbv : imm.toInt = imm.toBitVec.toInt := rfl
  rw [hbv, BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · omega

/-- Exact `Int64.toInt` vs `UInt64.toNat` relation for negative `Int64`. -/
private theorem int64_toUInt64_toNat_of_neg (imm : Int64) (hneg : imm.toInt < 0) :
    (imm.toUInt64.toNat : Int) = imm.toInt + 2 ^ 64 := by
  have hnat : imm.toUInt64.toNat = imm.toBitVec.toNat := rfl
  have hbv : imm.toInt = imm.toBitVec.toInt := rfl
  rw [hnat]
  rw [hbv, BitVec.toInt_eq_toNat_cond] at hneg ⊢
  split at hneg
  · omega
  · split
    · omega
    · omega

/-- Helper: `zeroExt32 (truncU32 imm)` has `toNat = imm.toUInt64.toNat % 2^32`. -/
theorem zeroExt32_truncU32_toNat (imm : Int64) :
    (zeroExt32 (truncU32 imm)).toNat = imm.toUInt64.toNat % 2 ^ 32 := by
  simp only [zeroExt32, truncU32, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]

/-- **Theorem 2.1 (Exact Unsigned 32-Bit Zero-Extension Characterization):**
    `zeroExt32 (truncU32 imm) = imm.toUInt64` **iff** `0 ≤ imm.toInt ≤ 0xFFFFFFFF`. -/
theorem zeroExt32_truncU32_eq_iff_u32 (imm : Int64) :
    zeroExt32 (truncU32 imm) = imm.toUInt64 ↔ FitsU32 imm := by
  constructor
  · intro heq
    have hnat : (zeroExt32 (truncU32 imm)).toNat = imm.toUInt64.toNat :=
      congrArg UInt64.toNat heq
    rw [zeroExt32_truncU32_toNat] at hnat
    have hlt32 : imm.toUInt64.toNat < 2 ^ 32 := by
      rw [← hnat]
      exact Nat.mod_lt _ (by decide)
    have hnn : 0 ≤ imm.toInt := by
      by_cases h : 0 ≤ imm.toInt
      · exact h
      · have hneg : imm.toInt < 0 := by omega
        have hval := int64_toUInt64_toNat_of_neg imm hneg
        have hlo : -2 ^ 63 ≤ imm.toInt := Int64.le_toInt imm
        omega
    have hval := int64_toUInt64_toNat_of_nonneg imm hnn
    exact ⟨hnn, by omega⟩
  · intro ⟨hnn, hle⟩
    have hval := int64_toUInt64_toNat_of_nonneg imm hnn
    have hlt32 : imm.toUInt64.toNat < 2 ^ 32 := by omega
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (zeroExt32 (truncU32 imm)).toNat = imm.toUInt64.toNat
    rw [zeroExt32_truncU32_toNat]
    exact Nat.mod_eq_of_lt hlt32

/-- **Theorem 2.2 (Full-State Equivalence for `mov r32, imm32` vs `movabs r64, imm64`):**
    Executing `mov r32, (truncU32 imm)` yields the exact same architectural `MachState`
    (all 16 GPRs, `RFLAGS`, and `Mem`) as `movabs r64, imm` **iff** `FitsU32 imm`. -/
theorem movRI32Zext_eq_movabs64_iff_u32 (dst : Gpr) (imm : Int64) :
    (∀ st : MachState, stepInst (.movRI32Zext dst (truncU32 imm)) st = stepInst (.movabs64 dst imm) st)
    ↔ FitsU32 imm := by
  constructor
  · intro hall
    let st0 : MachState := { regs := fun _ => 0, flags := RFlags.zero, mem := fun _ => 0 }
    have hdst := congrArg (fun s => s.regs dst) (hall st0)
    simp [stepInst, writeReg32ZeroExt, writeReg64] at hdst
    exact (zeroExt32_truncU32_eq_iff_u32 imm).mp hdst
  · intro hfit st
    have hval := (zeroExt32_truncU32_eq_iff_u32 imm).mpr hfit
    simp [stepInst, writeReg32ZeroExt, hval]

/-- **Theorem 2.3 (Exact Signed 32-Bit Sign-Extension Characterization):**
    `signExt32 (truncI32 imm) = imm.toUInt64` **iff** `-0x80000000 ≤ imm.toInt ≤ 0x7FFFFFFF`. -/
theorem signExt32_truncI32_eq_iff_i32 (imm : Int64) :
    signExt32 (truncI32 imm) = imm.toUInt64 ↔ FitsI32 imm := by
  constructor
  · intro heq
    have hbv : (truncI32 imm).toInt64.toBitVec = imm.toBitVec :=
      congrArg UInt64.toBitVec heq
    have hint : (truncI32 imm).toInt64.toInt = imm.toInt :=
      congrArg BitVec.toInt hbv
    have h32 : (truncI32 imm).toInt64.toInt = (truncI32 imm).toInt :=
      Int32.toInt_toInt64 (truncI32 imm)
    have hlo : -2 ^ 31 ≤ (truncI32 imm).toInt := Int32.le_toInt (truncI32 imm)
    have hhi : (truncI32 imm).toInt < 2 ^ 31 := Int32.toInt_lt (truncI32 imm)
    unfold FitsI32
    rw [← hint, h32]
    exact ⟨by omega, by omega⟩
  · intro ⟨hlo, hhi⟩
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toInt_eq
    change (truncI32 imm).toInt64.toInt = imm.toInt
    rw [Int32.toInt_toInt64]
    unfold truncI32
    rw [Int64.toInt_toInt32]
    rw [Int.bmod_eq_of_le (by omega) (by omega)]

/-- **Theorem 2.4 (Full-State Equivalence for `mov r64, imm32` vs `movabs r64, imm64`):**
    Executing `mov r64, (truncI32 imm)` (sign-extending `C7 /0`) yields the exact same
    `MachState` as `movabs r64, imm` **iff** `FitsI32 imm`. -/
theorem movRI32Sext_eq_movabs64_iff_i32 (dst : Gpr) (imm : Int64) :
    (∀ st : MachState, stepInst (.movRI32Sext dst (truncI32 imm)) st = stepInst (.movabs64 dst imm) st)
    ↔ FitsI32 imm := by
  constructor
  · intro hall
    let st0 : MachState := { regs := fun _ => 0, flags := RFlags.zero, mem := fun _ => 0 }
    have hdst := congrArg (fun s => s.regs dst) (hall st0)
    simp [stepInst, writeReg64] at hdst
    exact (signExt32_truncI32_eq_iff_i32 imm).mp hdst
  · intro hfit st
    have hval := (signExt32_truncI32_eq_iff_i32 imm).mpr hfit
    simp [stepInst, hval]

/-- **Theorem 2.5 (Exact Overlap Characterization `FitsU31`):**
    Both `mov r32, imm32` (zero-ext) and `mov r64, imm32` (sign-ext) equal `movabs r64, imm`
    **iff** `0 ≤ imm.toInt ≤ 0x7FFFFFFF`. -/
theorem both_32bit_forms_eq_movabs64_iff_u31 (imm : Int64) :
    (zeroExt32 (truncU32 imm) = imm.toUInt64 ∧ signExt32 (truncI32 imm) = imm.toUInt64)
    ↔ FitsU31 imm := by
  rw [zeroExt32_truncU32_eq_iff_u32, signExt32_truncI32_eq_iff_i32]
  simp only [FitsU32, FitsI32, FitsU31]
  omega

/-- Flag-preserving compact constant lowerer (generalized to all 16 GPRs):
    - `0 ≤ imm ≤ 0xFFFFFFFF` → `mov r32, imm32` (5B `r0..r7` / 6B `r8..r15`)
    - `-0x80000000 ≤ imm < 0` → `mov r64, imm32` (7B sign-ext `C7 /0`)
    - otherwise → `movabs r64, imm64` (10B) -/
def lowerConstPreserveFlags (dst : Gpr) (imm : Int64) : X64Inst :=
  if fitsU32Bool imm then .movRI32Zext dst (truncU32 imm)
  else if fitsI32Bool imm then .movRI32Sext dst (truncI32 imm)
  else .movabs64 dst imm

/-- Exact mirror of `zed/backend/x64_full/lower_ops.zed` `emit_const_gpr`:
    uses `mov eax, imm32` for `rax ∧ fitsU32`, `mov r64, imm32` for `fitsI32`, else `movabs`. -/
def lowerConstGprZedc (dst : Gpr) (imm : Int64) : X64Inst :=
  if dst == .rax && fitsU32Bool imm then .movRI32Zext .rax (truncU32 imm)
  else if fitsI32Bool imm then .movRI32Sext dst (truncI32 imm)
  else .movabs64 dst imm

/-- Dead-flag compact constant lowerer (mirrors `emit_const_gpr_fast`):
    uses `xor r32, r32` (2B/3B) for `imm = 0`, else `lowerConstPreserveFlags`. -/
def lowerConstDeadFlags (dst : Gpr) (imm : Int64) : X64Inst :=
  if imm == 0 then .xor32Self dst
  else lowerConstPreserveFlags dst imm

/-- **Theorem 2.6 (Total Full-State Soundness of `lowerConstPreserveFlags`):**
    Preserves all 16 GPRs, `RFLAGS`, and `Mem` identically to `movabs64 dst imm`. -/
theorem lowerConstPreserveFlags_sound (dst : Gpr) (imm : Int64) (st : MachState) :
    stepInst (lowerConstPreserveFlags dst imm) st = stepInst (.movabs64 dst imm) st := by
  unfold lowerConstPreserveFlags
  split
  · rename_i hu32
    have hfit := (fitsU32Bool_iff imm).mp hu32
    exact (movRI32Zext_eq_movabs64_iff_u32 dst imm).mpr hfit st
  · split
    · rename_i hi32
      have hfit := (fitsI32Bool_iff imm).mp hi32
      exact (movRI32Sext_eq_movabs64_iff_i32 dst imm).mpr hfit st
    · rfl

/-- **Theorem 2.7 (Total Full-State Soundness of `lowerConstGprZedc`):**
    Exact `zedc` `emit_const_gpr` preserves all 16 GPRs, `RFLAGS`, and `Mem`. -/
theorem lowerConstGprZedc_sound (dst : Gpr) (imm : Int64) (st : MachState) :
    stepInst (lowerConstGprZedc dst imm) st = stepInst (.movabs64 dst imm) st := by
  unfold lowerConstGprZedc
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨hr, hu32⟩
    subst hr
    have hfit := (fitsU32Bool_iff imm).mp hu32
    exact (movRI32Zext_eq_movabs64_iff_u32 .rax imm).mpr hfit st
  · split
    · rename_i hi32
      have hfit := (fitsI32Bool_iff imm).mp hi32
      exact (movRI32Sext_eq_movabs64_iff_i32 dst imm).mpr hfit st
    · rfl

/-- **Theorem 2.8 (Register & Memory Soundness of `lowerConstDeadFlags`):**
    Matches `movabs64 dst imm` on all 16 GPRs and all of memory for every `imm : Int64`. -/
theorem lowerConstDeadFlags_regs_mem_sound (dst : Gpr) (imm : Int64) (st : MachState) :
    (stepInst (lowerConstDeadFlags dst imm) st).regs = (stepInst (.movabs64 dst imm) st).regs ∧
    (stepInst (lowerConstDeadFlags dst imm) st).mem  = (stepInst (.movabs64 dst imm) st).mem := by
  unfold lowerConstDeadFlags
  split
  · rename_i hz
    simp only [beq_iff_eq] at hz
    subst hz
    exact ⟨stepInst_xor32Self_regs_eq_movabs_zero dst st, rfl⟩
  · have h := lowerConstPreserveFlags_sound dst imm st
    rw [h]
    exact ⟨rfl, rfl⟩


/-! ============================================================================
    Part 3: Backward `RFLAGS` Liveness Analysis & Dead-Flag `xor r32, r32`
    ============================================================================ -/

/-- Machine-block item stream shared across peephole compaction and branch relaxation. -/
inductive MachItem where
  | inst       (i : X64Inst) (pinned : Bool := false)
  | label      (lbl : LabelId)
  | branch     (bk : BranchKind) (tgt : LabelId)
  | ret
  | callDirect (sym : Nat)
  deriving DecidableEq, Repr

/-- Exact `RFLAGS` read/write classification for a non-branch x86-64 instruction. -/
inductive FlagEffect where
  | none
  | write
  | read
  | readWrite
  deriving DecidableEq, Repr

/-- Maps each `X64Inst` to its exact architectural `RFLAGS` effect. -/
def flagEffectOf : X64Inst → FlagEffect
  | .movabs64 _ _    => .none
  | .movRI32Sext _ _ => .none
  | .movRI32Zext _ _ => .none
  | .xor32Self _     => .write
  | .movRR _ _       => .none
  | .leaDisp _ _ _   => .none
  | .load64 _ _ _    => .none
  | .store64 _ _ _   => .none
  | .addRR _ _       => .write
  | .subRR _ _       => .write
  | .andRR _ _       => .write
  | .orRR _ _        => .write
  | .xorRR _ _       => .write
  | .cmpRR _ _       => .write
  | .cmpRI _ _       => .write
  | .testRR _ _      => .write
  | .cmovCC _ _ _    => .read
  | .setCC _ _       => .read
  | .adcRR _ _       => .readWrite
  | .sbbRR _ _       => .readWrite
  | .nop             => .none

/-- Observable architectural equivalence modulo dead `RFLAGS`. -/
def StateEqModFlags (s1 s2 : MachState) : Prop :=
  s1.regs = s2.regs ∧ s1.mem = s2.mem

theorem StateEqModFlags.refl (s : MachState) : StateEqModFlags s s := ⟨rfl, rfl⟩

theorem StateEqModFlags.symm {s1 s2 : MachState} (h : StateEqModFlags s1 s2) :
    StateEqModFlags s2 s1 := ⟨h.1.symm, h.2.symm⟩

theorem StateEqModFlags.trans {s1 s2 s3 : MachState}
    (h12 : StateEqModFlags s1 s2) (h23 : StateEqModFlags s2 s3) :
    StateEqModFlags s1 s3 := ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩

/-- **Lemma 3.1 (`flagEffectOf = .none` preserves `RFLAGS`):** -/
theorem stepInst_flagNone_preserves_flags (i : X64Inst) (h : flagEffectOf i = .none)
    (st : MachState) :
    (stepInst i st).flags = st.flags := by
  cases i <;> simp [flagEffectOf] at h <;> rfl

/-- **Lemma 3.2 (`flagEffectOf = .none` respects `StateEqModFlags`):** -/
theorem stepInst_flagNone_modFlags (i : X64Inst) (h : flagEffectOf i = .none)
    {s1 s2 : MachState} (hm : StateEqModFlags s1 s2) :
    StateEqModFlags (stepInst i s1) (stepInst i s2) := by
  rcases hm with ⟨hr, hmem⟩
  cases i <;> simp [flagEffectOf] at h <;>
    simp [StateEqModFlags, stepInst, hr, hmem]

/-- **Lemma 3.3 (`flagEffectOf = .write` synchronizes full `MachState` including `RFLAGS`):**
    Any flag-killing instruction overwrites all architectural status flags purely as a
    function of GPRs, so two states agreeing on `(regs, mem)` become *completely identical*
    after executing `i`. -/
theorem stepInst_flagWrite_syncs_full_state (i : X64Inst) (h : flagEffectOf i = .write)
    {s1 s2 : MachState} (hm : StateEqModFlags s1 s2) :
    stepInst i s1 = stepInst i s2 := by
  rcases s1 with ⟨r1, f1, m1⟩
  rcases s2 with ⟨r2, f2, m2⟩
  rcases hm with ⟨hr, hmem⟩
  dsimp at hr hmem
  subst hr; subst hmem
  cases i <;> simp [flagEffectOf] at h <;> rfl

/-- Conservative forward-scanning dead-flag analyzer mirroring `x64_superopt_flags_dead_after`
    in `zed/backend/x64_full/superopt.zed`.
    Returns `true` iff `RFLAGS` is guaranteed overwritten or discarded (`ret`/`callDirect`)
    before any flag-reading instruction, branch, label, or block exit. -/
def flagsDeadInTail : List MachItem → Bool
  | [] => false
  | .label _ :: _ => false
  | .branch _ _ :: _ => false
  | .ret :: _ => true
  | .callDirect _ :: _ => true
  | .inst i _ :: rest =>
    match flagEffectOf i with
    | .none => flagsDeadInTail rest
    | .write => true
    | .read => false
    | .readWrite => false

/-- Straight-line operational outcome of executing a `MachItem` sequence. -/
inductive ExecOutcome where
  | fallthrough (st : MachState)
  | jumped      (tgt : LabelId) (st : MachState)
  | returned    (regs : RegFile) (mem : Mem)
  | called      (sym : Nat) (regs : RegFile) (mem : Mem)

/-- Operational semantics of executing a `MachItem` stream from architectural state `st`. -/
def execItems : List MachItem → MachState → ExecOutcome
  | [], st => .fallthrough st
  | .label _ :: rest, st => execItems rest st
  | .ret :: _, st => .returned st.regs st.mem
  | .callDirect sym :: _, st => .called sym st.regs st.mem
  | .branch .jmp tgt :: _, st => .jumped tgt st
  | .branch (.jcc cc) tgt :: rest, st =>
    if evalCond cc st.flags then .jumped tgt st else execItems rest st
  | .inst i _ :: rest, st => execItems rest (stepInst i st)

/-- **Theorem 3.4 (Dead-Flag Tail Bisimulation — Exact Outcome Equality):**
    If two machine states agree on `(regs, mem)` and `flagsDeadInTail items = true`,
    then executing `items` from `s1` and `s2` yields the **exact same `ExecOutcome`**
    (identical final GPRs, memory, branch target, and even final `RFLAGS`). -/
theorem execItems_eq_of_flagsDeadInTail :
    ∀ (items : List MachItem) (s1 s2 : MachState),
      StateEqModFlags s1 s2 →
      flagsDeadInTail items = true →
      execItems items s1 = execItems items s2
  | [], _, _, _, hdead => by simp [flagsDeadInTail] at hdead
  | .label _ :: _, _, _, _, hdead => by simp [flagsDeadInTail] at hdead
  | .branch _ _ :: _, _, _, _, hdead => by simp [flagsDeadInTail] at hdead
  | .ret :: _, s1, s2, hm, _ => by
    simp [execItems, hm.1, hm.2]
  | .callDirect sym :: _, s1, s2, hm, _ => by
    simp [execItems, hm.1, hm.2]
  | .inst i _ :: rest, s1, s2, hm, hdead => by
    simp only [execItems]
    cases heff : flagEffectOf i with
    | none =>
      simp only [flagsDeadInTail, heff] at hdead
      exact execItems_eq_of_flagsDeadInTail rest (stepInst i s1) (stepInst i s2)
        (stepInst_flagNone_modFlags i heff hm) hdead
    | write =>
      have hsync := stepInst_flagWrite_syncs_full_state i heff hm
      rw [hsync]
    | read =>
      simp [flagsDeadInTail, heff] at hdead
    | readWrite =>
      simp [flagsDeadInTail, heff] at hdead

/-- Extracts destination GPR if `i` materializes constant `0` into a GPR without touching flags. -/
def isMovZeroDst : X64Inst → Option Gpr
  | .movabs64 dst imm    => if imm == 0 then some dst else none
  | .movRI32Sext dst imm => if imm == 0 then some dst else none
  | .movRI32Zext dst imm => if imm == 0 then some dst else none
  | _                    => none

theorem stepInst_isMovZeroDst_eq_movabs0 (i : X64Inst) (dst : Gpr)
    (h : isMovZeroDst i = some dst) (st : MachState) :
    stepInst i st = stepInst (.movabs64 dst 0) st := by
  cases i with
  | movabs64 d imm =>
    simp only [isMovZeroDst] at h
    split at h
    · rename_i hz
      simp only [Option.some.injEq, beq_iff_eq] at h hz
      subst h; subst hz; rfl
    · cases h
  | movRI32Sext d imm =>
    simp only [isMovZeroDst] at h
    split at h
    · rename_i hz
      simp only [Option.some.injEq, beq_iff_eq] at h hz
      subst h; subst hz
      simp only [stepInst, signExt32]
      have h0 : (0 : Int32).toInt64.toUInt64 = (0 : Int64).toUInt64 := by decide
      rw [h0]
    · cases h
  | movRI32Zext d imm =>
    simp only [isMovZeroDst] at h
    split at h
    · rename_i hz
      simp only [Option.some.injEq, beq_iff_eq] at h hz
      subst h; subst hz
      simp only [stepInst, writeReg32ZeroExt, zeroExt32]
      have h0 : (0 : UInt32).toUInt64 = (0 : Int64).toUInt64 := by decide
      rw [h0]
    · cases h
  | _ => simp [isMovZeroDst] at h

/-- **Theorem 3.5 (Single-Site Dead-Flag `mov r64, 0 → xor r32, r32` Soundness):**
    If `i` is any flag-preserving zero load into `dst` (`movabs64 dst 0`,
    `movRI32Sext dst 0`, or `movRI32Zext dst 0`) and `flagsDeadInTail rest = true`,
    replacing `i` with `xor32Self dst` preserves exact `execItems` outcome. -/
theorem rewrite_mov_zero_to_xor32_sound (i : X64Inst) (dst : Gpr) (p : Bool)
    (rest : List MachItem) (st : MachState)
    (hz : isMovZeroDst i = some dst) (hdead : flagsDeadInTail rest = true) :
    execItems (.inst (.xor32Self dst) p :: rest) st = execItems (.inst i p :: rest) st := by
  simp only [execItems]
  apply execItems_eq_of_flagsDeadInTail rest _ _ _ hdead
  rw [stepInst_isMovZeroDst_eq_movabs0 i dst hz st]
  exact ⟨stepInst_xor32Self_regs_eq_movabs_zero dst st, rfl⟩

/-- Rewrites a single non-pinned instruction using dead-flag zero compaction and
    32-bit zero-extended immediate compaction (mirrors `run_post_superopt_virt` + `emit_const_gpr_fast`). -/
def compactOneInst (i : X64Inst) (flagsDead : Bool) : X64Inst :=
  match i with
  | .movabs64 d imm =>
    if imm == 0 && flagsDead then .xor32Self d
    else lowerConstPreserveFlags d imm
  | .movRI32Sext d imm =>
    if imm == 0 && flagsDead then .xor32Self d
    else if fitsU32Bool imm.toInt64 then .movRI32Zext d (truncU32 imm.toInt64)
    else .movRI32Sext d imm
  | .movRI32Zext d imm =>
    if imm == 0 && flagsDead then .xor32Self d
    else .movRI32Zext d imm
  | other => other

/-- Full-block / full-program compact-zero and 32-bit zero-ext peephole pass.
    Pinned instructions, labels, branches, `ret`, and `callDirect` are preserved verbatim. -/
def compactPass : List MachItem → List MachItem
  | [] => []
  | .inst i false :: rest =>
    .inst (compactOneInst i (flagsDeadInTail rest)) false :: compactPass rest
  | item :: rest => item :: compactPass rest

/-- Helper: `compactOneInst` preserves full `MachState` when `flagsDead = false`. -/
theorem compactOneInst_full_sound_of_live (i : X64Inst) (st : MachState) :
    stepInst (compactOneInst i false) st = stepInst i st := by
  cases i with
  | movabs64 d imm =>
    simp only [compactOneInst, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact lowerConstPreserveFlags_sound d imm st
  | movRI32Sext d imm =>
    simp only [compactOneInst, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hu32
      have hfit := (fitsU32Bool_iff imm.toInt64).mp hu32
      exact (movRI32Zext_eq_movabs64_iff_u32 d imm.toInt64).mpr hfit st
    · rfl
  | movRI32Zext d imm =>
    simp only [compactOneInst, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

/-- Helper: `compactOneInst` always preserves `(regs, mem)` even when `flagsDead = true`. -/
theorem compactOneInst_modFlags_sound (i : X64Inst) (flagsDead : Bool) (st : MachState) :
    StateEqModFlags (stepInst (compactOneInst i flagsDead) st) (stepInst i st) := by
  cases flagsDead with
  | false =>
    rw [compactOneInst_full_sound_of_live]
    exact StateEqModFlags.refl _
  | true =>
    cases i with
    | movabs64 d imm =>
      simp only [compactOneInst, Bool.and_true]
      split
      · rename_i hz
        simp only [beq_iff_eq] at hz; subst hz
        exact ⟨stepInst_xor32Self_regs_eq_movabs_zero d st, rfl⟩
      · rw [lowerConstPreserveFlags_sound]
        exact StateEqModFlags.refl _
    | movRI32Sext d imm =>
      simp only [compactOneInst, Bool.and_true]
      split
      · rename_i hz
        simp only [beq_iff_eq] at hz; subst hz
        have h0 : stepInst (.movRI32Sext d 0) st = stepInst (.movabs64 d 0) st :=
          stepInst_isMovZeroDst_eq_movabs0 (.movRI32Sext d 0) d rfl st
        rw [h0]
        exact ⟨stepInst_xor32Self_regs_eq_movabs_zero d st, rfl⟩
      · split
        · rename_i hu32
          have hfit := (fitsU32Bool_iff imm.toInt64).mp hu32
          have h1 := (movRI32Zext_eq_movabs64_iff_u32 d imm.toInt64).mpr hfit st
          rw [h1]; exact StateEqModFlags.refl _
        · exact StateEqModFlags.refl _
    | movRI32Zext d imm =>
      simp only [compactOneInst, Bool.and_true]
      split
      · rename_i hz
        simp only [beq_iff_eq] at hz; subst hz
        have h0 : stepInst (.movRI32Zext d 0) st = stepInst (.movabs64 d 0) st :=
          stepInst_isMovZeroDst_eq_movabs0 (.movRI32Zext d 0) d rfl st
        rw [h0]
        exact ⟨stepInst_xor32Self_regs_eq_movabs_zero d st, rfl⟩
      · exact StateEqModFlags.refl _
    | _ => exact StateEqModFlags.refl _

/-- Helper: `flagEffectOf (lowerConstPreserveFlags d imm) = .none`. -/
theorem flagEffectOf_lowerConstPreserveFlags (d : Gpr) (imm : Int64) :
    flagEffectOf (lowerConstPreserveFlags d imm) = .none := by
  unfold lowerConstPreserveFlags
  split
  · rfl
  · split <;> rfl

/-- Helper: `compactOneInst` never weakens `flagEffectOf` from `.none`/`.write` to `.read`/`.readWrite`. -/
theorem flagEffectOf_compactOneInst_monotone (i : X64Inst) (d : Bool) :
    (flagEffectOf i = .none →
      flagEffectOf (compactOneInst i d) = .none ∨ flagEffectOf (compactOneInst i d) = .write) ∧
    (flagEffectOf i = .write → flagEffectOf (compactOneInst i d) = .write) := by
  cases i with
  | movabs64 dst imm =>
    refine ⟨fun _ => ?_, fun h => by simp [flagEffectOf] at h⟩
    simp only [compactOneInst]
    split
    · exact Or.inr rfl
    · exact Or.inl (flagEffectOf_lowerConstPreserveFlags dst imm)
  | movRI32Sext dst imm =>
    refine ⟨fun _ => ?_, fun h => by simp [flagEffectOf] at h⟩
    simp only [compactOneInst]
    split
    · exact Or.inr rfl
    · split
      · exact Or.inl rfl
      · exact Or.inl rfl
  | movRI32Zext dst imm =>
    refine ⟨fun _ => ?_, fun h => by simp [flagEffectOf] at h⟩
    simp only [compactOneInst]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  | _ =>
    exact ⟨fun h => Or.inl h, fun h => h⟩

/-- **Lemma 3.6 (`compactPass` preserves dead-flag property):**
    If `flagsDeadInTail items = true`, then `flagsDeadInTail (compactPass items) = true`. -/
theorem flagsDeadInTail_compactPass :
    ∀ (items : List MachItem),
      flagsDeadInTail items = true →
      flagsDeadInTail (compactPass items) = true
  | [], h => by simp [flagsDeadInTail] at h
  | .label _ :: _, h => by simp [flagsDeadInTail] at h
  | .branch _ _ :: _, h => by simp [flagsDeadInTail] at h
  | .ret :: _, _ => rfl
  | .callDirect _ :: _, _ => rfl
  | .inst i true :: rest, h => by
    simp only [compactPass, flagsDeadInTail] at h ⊢
    cases heff : flagEffectOf i with
    | none =>
      simp only [heff] at h ⊢
      exact flagsDeadInTail_compactPass rest h
    | write => rfl
    | read => simp [heff] at h
    | readWrite => simp [heff] at h
  | .inst i false :: rest, h => by
    simp only [compactPass, flagsDeadInTail] at h ⊢
    cases heff : flagEffectOf i with
    | none =>
      simp only [heff] at h ⊢
      have hm := (flagEffectOf_compactOneInst_monotone i (flagsDeadInTail rest)).1 heff
      rcases hm with hnone | hwrite
      · rw [hnone]; exact flagsDeadInTail_compactPass rest h
      · rw [hwrite]
    | write =>
      have hm := (flagEffectOf_compactOneInst_monotone i (flagsDeadInTail rest)).2 heff
      rw [hm]
    | read => simp [heff] at h
    | readWrite => simp [heff] at h

/-- **Theorem 3.7 (End-to-End Soundness of `compactPass`):**
    Executing `compactPass items` from any architectural state `st` produces the
    **exact same `ExecOutcome`** as executing the original `items` from `st`. -/
theorem execItems_compactPass_sound :
    ∀ (items : List MachItem) (st : MachState),
      execItems (compactPass items) st = execItems items st
  | [], _ => rfl
  | .label _ :: rest, st => execItems_compactPass_sound rest st
  | .ret :: _, _ => rfl
  | .callDirect _ :: _, _ => rfl
  | .branch .jmp _ :: _, _ => rfl
  | .branch (.jcc cc) tgt :: rest, st => by
    simp only [compactPass, execItems]
    split
    · rfl
    · exact execItems_compactPass_sound rest st
  | .inst i true :: rest, st => by
    simp only [compactPass, execItems]
    exact execItems_compactPass_sound rest (stepInst i st)
  | .inst i false :: rest, st => by
    simp only [compactPass, execItems]
    cases hdead : flagsDeadInTail rest with
    | false =>
      rw [compactOneInst_full_sound_of_live]
      exact execItems_compactPass_sound rest (stepInst i st)
    | true =>
      have hdead' := flagsDeadInTail_compactPass rest hdead
      have hmod := compactOneInst_modFlags_sound i true st
      have heq1 := execItems_eq_of_flagsDeadInTail (compactPass rest)
        (stepInst (compactOneInst i true) st) (stepInst i st) hmod hdead'
      rw [heq1]
      exact execItems_compactPass_sound rest (stepInst i st)

/-- `compactPass` preserves item list length. -/
theorem compactPass_length :
    ∀ (items : List MachItem), (compactPass items).length = items.length
  | [] => rfl
  | .inst _ false :: rest => by simp [compactPass, compactPass_length rest]
  | .inst _ true :: rest => by simp [compactPass, compactPass_length rest]
  | .label _ :: rest => by simp [compactPass, compactPass_length rest]
  | .branch _ _ :: rest => by simp [compactPass, compactPass_length rest]
  | .ret :: rest => by simp [compactPass, compactPass_length rest]
  | .callDirect _ :: rest => by simp [compactPass, compactPass_length rest]

/-! ============================================================================
    Part 4: x86-64 Byte-Level Encoding, Decoding & Code-Size Optimality
    ============================================================================ -/

/-- Little-endian 4-byte serialization of a `UInt32`. -/
def encodeLe32 (v : UInt32) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256) ]

/-- Little-endian 4-byte deserialization to `UInt32`. -/
def decodeLe32 : List UInt8 → Option UInt32
  | [b0, b1, b2, b3] =>
    some (UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216))
  | _ => none

/-- Little-endian 8-byte serialization of a `UInt64`. -/
def encodeLe64 (v : UInt64) : List UInt8 :=
  let lo := v.toNat % 4294967296
  let hi := v.toNat / 4294967296
  encodeLe32 (UInt32.ofNat lo) ++ encodeLe32 (UInt32.ofNat hi)

/-- Little-endian 8-byte deserialization to `UInt64`. -/
def decodeLe64 : List UInt8 → Option UInt64
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    match decodeLe32 [b0, b1, b2, b3], decodeLe32 [b4, b5, b6, b7] with
    | some lo, some hi => some (UInt64.ofNat (lo.toNat + hi.toNat * 4294967296))
    | _, _ => none
  | _ => none

theorem encodeLe32_length (v : UInt32) : (encodeLe32 v).length = 4 := rfl

theorem encodeLe64_length (v : UInt64) : (encodeLe64 v).length = 8 := rfl

private theorem uint8_ofNat_toNat_of_lt (n : Nat) (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem uint32_ofNat_toNat_of_lt (n : Nat) (h : n < 4294967296) :
    (UInt32.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem uint64_ofNat_toNat_of_lt (n : Nat) (h : n < 18446744073709551616) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

/-- **Lemma 4.1 (Exact Little-Endian 32-Bit Round-Trip):** -/
theorem decodeLe32_encodeLe32 (v : UInt32) :
    decodeLe32 (encodeLe32 v) = some v := by
  simp only [encodeLe32, decodeLe32, Option.some.injEq]
  have hv : v.toNat < 4294967296 := v.toBitVec.isLt
  have h0 : (UInt8.ofNat (v.toNat % 256)).toNat = v.toNat % 256 :=
    uint8_ofNat_toNat_of_lt _ (Nat.mod_lt _ (by decide))
  have h1 : (UInt8.ofNat ((v.toNat / 256) % 256)).toNat = (v.toNat / 256) % 256 :=
    uint8_ofNat_toNat_of_lt _ (Nat.mod_lt _ (by decide))
  have h2 : (UInt8.ofNat ((v.toNat / 65536) % 256)).toNat = (v.toNat / 65536) % 256 :=
    uint8_ofNat_toNat_of_lt _ (Nat.mod_lt _ (by decide))
  have h3 : (UInt8.ofNat ((v.toNat / 16777216) % 256)).toNat = (v.toNat / 16777216) % 256 :=
    uint8_ofNat_toNat_of_lt _ (Nat.mod_lt _ (by decide))
  rw [h0, h1, h2, h3]
  have hsum : v.toNat % 256 + (v.toNat / 256) % 256 * 256 +
              (v.toNat / 65536) % 256 * 65536 + (v.toNat / 16777216) % 256 * 16777216 = v.toNat := by
    omega
  rw [hsum]
  exact UInt32.ofNat_toNat

/-- **Lemma 4.2 (Exact Little-Endian 64-Bit Round-Trip):** -/
theorem decodeLe64_encodeLe64 (v : UInt64) :
    decodeLe64 (encodeLe64 v) = some v := by
  have hv : v.toNat < 18446744073709551616 := v.toBitVec.isLt
  let lo : UInt32 := UInt32.ofNat (v.toNat % 4294967296)
  let hi : UInt32 := UInt32.ofNat (v.toNat / 4294967296)
  have hlo_rt := decodeLe32_encodeLe32 lo
  have hhi_rt := decodeLe32_encodeLe32 hi
  have hlo_nat : lo.toNat = v.toNat % 4294967296 :=
    uint32_ofNat_toNat_of_lt _ (Nat.mod_lt _ (by decide))
  have hhi_nat : hi.toNat = v.toNat / 4294967296 :=
    uint32_ofNat_toNat_of_lt _ (by omega)
  change decodeLe64 (encodeLe32 lo ++ encodeLe32 hi) = some v
  simp only [encodeLe32, List.cons_append, List.nil_append, decodeLe64]
  simp only [encodeLe32] at hlo_rt hhi_rt
  rw [hlo_rt, hhi_rt]
  simp only [Option.some.injEq]
  rw [hlo_nat, hhi_nat]
  have hsum : v.toNat % 4294967296 + v.toNat / 4294967296 * 4294967296 = v.toNat := by omega
  rw [hsum]
  exact UInt64.ofNat_toNat

/-- Builds an x86-64 `REX` prefix byte `0100 W R X B`. -/
def rexByte (w r x b : Bool) : UInt8 :=
  UInt8.ofNat (0x40 + (if w then 8 else 0) + (if r then 4 else 0) + (if x then 2 else 0) + (if b then 1 else 0))

/-- Builds a register-register `ModRM` byte (`mod = 11b`, `reg`, `rm`). -/
def modrmRR (reg rm : Gpr) : UInt8 :=
  UInt8.ofNat (0xC0 + reg.low3 * 8 + rm.low3)

/-- Builds a `/ext` opcode-extension `ModRM` byte (`mod = 11b`, `reg = ext`, `rm`). -/
def modrmExt (ext : Nat) (rm : Gpr) : UInt8 :=
  UInt8.ofNat (0xC0 + (ext % 8) * 8 + rm.low3)

/-- Exact x86-64 byte encoding for the 4 constant-materialization instructions:
    - `xor32Self dst`: `[0x31, modrm(dst, dst)]` (2B) or `[0x45, 0x31, modrm(dst, dst)]` (3B for `r8..r15`)
    - `movRI32Zext dst imm`: `[0xB8 + low3] ++ le32(imm)` (5B) or `[0x41, 0xB8 + low3] ++ le32(imm)` (6B)
    - `movRI32Sext dst imm`: `[REX.W(B), 0xC7, modrm(/0, dst)] ++ le32(imm)` (7B)
    - `movabs64 dst imm`: `[REX.W(B), 0xB8 + low3] ++ le64(imm)` (10B) -/
def encodeConstInst : X64Inst → Option (List UInt8)
  | .xor32Self dst =>
    let body := [0x31, modrmRR dst dst]
    some (if dst.isExt then rexByte false true false true :: body else body)
  | .movRI32Zext dst imm =>
    let op := UInt8.ofNat (0xB8 + dst.low3)
    let body := op :: encodeLe32 imm
    some (if dst.isExt then rexByte false false false true :: body else body)
  | .movRI32Sext dst imm =>
    some ([rexByte true false false dst.isExt, 0xC7, modrmExt 0 dst] ++ encodeLe32 imm.toUInt32)
  | .movabs64 dst imm =>
    let op := UInt8.ofNat (0xB8 + dst.low3)
    some ([rexByte true false false dst.isExt, op] ++ encodeLe64 imm.toUInt64)
  | _ => none

/-- Exact x86-64 byte decoder for the 4 constant-materialization instructions. -/
def decodeConstInst (bs : List UInt8) : Option X64Inst :=
  match bs with
  | [0x31, m] =>
    if m.toNat ≥ 0xC0 then
      let reg := (m.toNat - 0xC0) / 8
      let rm  := (m.toNat - 0xC0) % 8
      if reg == rm then (Gpr.ofIdx? rm).map X64Inst.xor32Self else none
    else none
  | [0x45, 0x31, m] =>
    if m.toNat ≥ 0xC0 then
      let reg := (m.toNat - 0xC0) / 8
      let rm  := (m.toNat - 0xC0) % 8
      if reg == rm then (Gpr.ofIdx? (8 + rm)).map X64Inst.xor32Self else none
    else none
  | [op, b0, b1, b2, b3] =>
    if 0xB8 ≤ op.toNat ∧ op.toNat ≤ 0xBF then
      match Gpr.ofIdx? (op.toNat - 0xB8), decodeLe32 [b0, b1, b2, b3] with
      | some dst, some imm => some (.movRI32Zext dst imm)
      | _, _ => none
    else none
  | [0x41, op, b0, b1, b2, b3] =>
    if 0xB8 ≤ op.toNat ∧ op.toNat ≤ 0xBF then
      match Gpr.ofIdx? (8 + (op.toNat - 0xB8)), decodeLe32 [b0, b1, b2, b3] with
      | some dst, some imm => some (.movRI32Zext dst imm)
      | _, _ => none
    else none
  | [rex, 0xC7, m, b0, b1, b2, b3] =>
    if (rex = 0x48 ∨ rex = 0x49) ∧ 0xC0 ≤ m.toNat ∧ m.toNat ≤ 0xC7 then
      let base := if rex = 0x49 then 8 else 0
      match Gpr.ofIdx? (base + (m.toNat - 0xC0)), decodeLe32 [b0, b1, b2, b3] with
      | some dst, some u => some (.movRI32Sext dst u.toInt32)
      | _, _ => none
    else none
  | [rex, op, b0, b1, b2, b3, b4, b5, b6, b7] =>
    if (rex = 0x48 ∨ rex = 0x49) ∧ 0xB8 ≤ op.toNat ∧ op.toNat ≤ 0xBF then
      let base := if rex = 0x49 then 8 else 0
      match Gpr.ofIdx? (base + (op.toNat - 0xB8)), decodeLe64 [b0, b1, b2, b3, b4, b5, b6, b7] with
      | some dst, some u => some (.movabs64 dst u.toInt64)
      | _, _ => none
    else none
  | _ => none

/-- **Theorem 4.3 (`xor r32, r32` Encode → Decode Round-Trip across all 16 GPRs):** -/
theorem decodeConstInst_encode_xor32Self (dst : Gpr) :
    (encodeConstInst (.xor32Self dst)).bind decodeConstInst = some (.xor32Self dst) := by
  cases dst <;> decide

/-- **Theorem 4.4 (`mov r32, imm32` Encode → Decode Round-Trip across all 16 GPRs & all `UInt32`):** -/
theorem decodeConstInst_encode_movRI32Zext (dst : Gpr) (imm : UInt32) :
    (encodeConstInst (.movRI32Zext dst imm)).bind decodeConstInst = some (.movRI32Zext dst imm) := by
  have hle := decodeLe32_encodeLe32 imm
  simp only [encodeLe32] at hle
  cases dst <;>
    simp [encodeConstInst, Gpr.isExt, Gpr.toIdx, Gpr.low3, rexByte, encodeLe32, decodeConstInst,
          hle, Gpr.ofIdx?]

/-- **Theorem 4.5 (`mov r64, imm32` Sign-Ext Encode → Decode Round-Trip across all 16 GPRs & all `Int32`):** -/
theorem decodeConstInst_encode_movRI32Sext (dst : Gpr) (imm : Int32) :
    (encodeConstInst (.movRI32Sext dst imm)).bind decodeConstInst = some (.movRI32Sext dst imm) := by
  have hle := decodeLe32_encodeLe32 imm.toUInt32
  simp only [encodeLe32] at hle
  have hrt : imm.toUInt32.toInt32 = imm := Int32.toInt32_toUInt32 imm
  cases dst <;>
    simp [encodeConstInst, Gpr.isExt, Gpr.toIdx, Gpr.low3, rexByte, modrmExt, encodeLe32,
          decodeConstInst, hle, hrt, Gpr.ofIdx?]

/-- **Theorem 4.6 (`movabs r64, imm64` Encode → Decode Round-Trip across all 16 GPRs & all `Int64`):** -/
theorem decodeConstInst_encode_movabs64 (dst : Gpr) (imm : Int64) :
    (encodeConstInst (.movabs64 dst imm)).bind decodeConstInst = some (.movabs64 dst imm) := by
  have hle := decodeLe64_encodeLe64 imm.toUInt64
  have hrt : imm.toUInt64.toInt64 = imm := Int64.toInt64_toUInt64 imm
  rcases hlen : encodeLe64 imm.toUInt64 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  · have := encodeLe64_length imm.toUInt64; simp [hlen] at this
  · have := encodeLe64_length imm.toUInt64; simp [hlen] at this
  · have := encodeLe64_length imm.toUInt64; simp [hlen] at this
  · have := encodeLe64_length imm.toUInt64; simp [hlen] at this
  · have := encodeLe64_length imm.toUInt64; simp [hlen] at this
  · have := encodeLe64_length imm.toUInt64; simp [hlen] at this
  · have := encodeLe64_length imm.toUInt64; simp [hlen] at this
  · have := encodeLe64_length imm.toUInt64; simp [hlen] at this
  · rw [hlen] at hle
    cases dst <;>
      simp [encodeConstInst, Gpr.isExt, Gpr.toIdx, Gpr.low3, rexByte, hlen,
            decodeConstInst, hle, hrt, Gpr.ofIdx?]
  · have := encodeLe64_length imm.toUInt64; simp [hlen] at this

/-- Exact encoded x86-64 byte length for every `X64Inst`. -/
def instByteLen : X64Inst → Nat
  | .xor32Self dst     => if dst.isExt then 3 else 2
  | .movRI32Zext dst _ => if dst.isExt then 6 else 5
  | .movRI32Sext _ _   => 7
  | .movabs64 _ _      => 10
  | .movRR _ _         => 3
  | .leaDisp _ _ _     => 7
  | .load64 _ _ _      => 7
  | .store64 _ _ _     => 7
  | .addRR _ _         => 3
  | .subRR _ _         => 3
  | .andRR _ _         => 3
  | .orRR _ _          => 3
  | .xorRR _ _         => 3
  | .cmpRR _ _         => 3
  | .cmpRI _ _         => 7
  | .testRR _ _        => 3
  | .cmovCC _ _ _      => 4
  | .setCC _ dst       => if dst.toIdx ≥ 4 then 4 else 3
  | .adcRR _ _         => 3
  | .sbbRR _ _         => 3
  | .nop               => 1

/-- Encoded byte length matches `instByteLen` for all 4 constant-materialization forms. -/
theorem encodeConstInst_length_xor32Self (dst : Gpr) :
    (encodeConstInst (.xor32Self dst)).map List.length = some (instByteLen (.xor32Self dst)) := by
  cases dst <;> decide

theorem encodeConstInst_length_movRI32Zext (dst : Gpr) (imm : UInt32) :
    (encodeConstInst (.movRI32Zext dst imm)).map List.length =
      some (instByteLen (.movRI32Zext dst imm)) := by
  cases dst <;> simp [encodeConstInst, instByteLen, Gpr.isExt, Gpr.toIdx, encodeLe32]

theorem encodeConstInst_length_movRI32Sext (dst : Gpr) (imm : Int32) :
    (encodeConstInst (.movRI32Sext dst imm)).map List.length =
      some (instByteLen (.movRI32Sext dst imm)) := by
  cases dst <;> simp [encodeConstInst, instByteLen, encodeLe32]

theorem encodeConstInst_length_movabs64 (dst : Gpr) (imm : Int64) :
    (encodeConstInst (.movabs64 dst imm)).map List.length =
      some (instByteLen (.movabs64 dst imm)) := by
  cases dst <;> simp [encodeConstInst, instByteLen, encodeLe64, encodeLe32]

/-- **Theorem 4.7 (Strict Code-Size Hierarchy for Constant Materialization):**
    `xor r32, r32` (2B/3B) `<` `mov r32, imm32` (5B/6B) `<` `mov r64, imm32` (7B) `<` `movabs` (10B). -/
theorem instByteLen_xor32_saves_3_vs_zext (dst : Gpr) (imm : UInt32) :
    instByteLen (.xor32Self dst) + 3 = instByteLen (.movRI32Zext dst imm) := by
  cases dst <;> simp [instByteLen, Gpr.isExt, Gpr.toIdx]

theorem instByteLen_zext_lt_sext (dst : Gpr) (u : UInt32) (i : Int32) :
    instByteLen (.movRI32Zext dst u) < instByteLen (.movRI32Sext dst i) := by
  cases dst <;> simp [instByteLen, Gpr.isExt, Gpr.toIdx]

theorem instByteLen_sext_saves_3_vs_movabs (dst : Gpr) (i : Int32) (i64 : Int64) :
    instByteLen (.movRI32Sext dst i) + 3 = instByteLen (.movabs64 dst i64) := by
  rfl

theorem instByteLen_xor32_saves_7_or_8_vs_movabs (dst : Gpr) (i64 : Int64) :
    instByteLen (.xor32Self dst) + (if dst.isExt then 7 else 8) =
      instByteLen (.movabs64 dst i64) := by
  cases dst <;> simp [instByteLen, Gpr.isExt, Gpr.toIdx]

theorem instByteLen_lowerConstPreserveFlags_le (dst : Gpr) (imm : Int64) :
    instByteLen (lowerConstPreserveFlags dst imm) ≤ instByteLen (.movabs64 dst imm) := by
  unfold lowerConstPreserveFlags
  split
  · cases dst <;> simp [instByteLen, Gpr.isExt, Gpr.toIdx]
  · split
    · simp [instByteLen]
    · exact Nat.le_refl _

theorem instByteLen_lowerConstDeadFlags_le (dst : Gpr) (imm : Int64) :
    instByteLen (lowerConstDeadFlags dst imm) ≤ instByteLen (lowerConstPreserveFlags dst imm) := by
  unfold lowerConstDeadFlags
  split
  · unfold lowerConstPreserveFlags
    split
    · cases dst <;> simp [instByteLen, Gpr.isExt, Gpr.toIdx]
    · split
      · cases dst <;> simp [instByteLen, Gpr.isExt, Gpr.toIdx]
      · cases dst <;> simp [instByteLen, Gpr.isExt, Gpr.toIdx]
  · exact Nat.le_refl _

/-- **Theorem 4.8 (`compactOneInst` is Monotonically Size-Non-Increasing):** -/
theorem instByteLen_compactOneInst_le (i : X64Inst) (d : Bool) :
    instByteLen (compactOneInst i d) ≤ instByteLen i := by
  cases i with
  | movabs64 dst imm =>
    simp only [compactOneInst]
    split
    · cases dst <;> simp [instByteLen, Gpr.isExt, Gpr.toIdx]
    · exact instByteLen_lowerConstPreserveFlags_le dst imm
  | movRI32Sext dst imm =>
    simp only [compactOneInst]
    split
    · cases dst <;> simp [instByteLen, Gpr.isExt, Gpr.toIdx]
    · split
      · cases dst <;> simp [instByteLen, Gpr.isExt, Gpr.toIdx]
      · exact Nat.le_refl _
  | movRI32Zext dst imm =>
    simp only [compactOneInst]
    split
    · cases dst <;> simp [instByteLen, Gpr.isExt, Gpr.toIdx]
    · exact Nat.le_refl _
  | _ => exact Nat.le_refl _


/-! ============================================================================
    Part 5: Variable-Length Machine Layout & Monotone `rel8` Branch Relaxation
    ============================================================================ -/

/-- Exact x86-64 encoded byte length of a branch (`JMP` 2B/5B, `Jcc` 2B/6B). -/
def branchLen : BranchKind → BranchWidth → Nat
  | .jmp,   .rel8  => 2
  | .jmp,   .rel32 => 5
  | .jcc _, .rel8  => 2
  | .jcc _, .rel32 => 6

/-- Bytes saved by relaxing a branch from `rel32` to `rel8` (3B for `JMP`, 4B for `Jcc`). -/
def branchSaved : BranchKind → Nat
  | .jmp   => 3
  | .jcc _ => 4

theorem branchLen_rel8_add_saved (bk : BranchKind) :
    branchLen bk .rel8 + branchSaved bk = branchLen bk .rel32 := by
  cases bk <;> rfl

theorem branchLen_rel8_lt_rel32 (bk : BranchKind) :
    branchLen bk .rel8 < branchLen bk .rel32 := by
  cases bk <;> simp [branchLen]

/-- Executable signed 8-bit `rel8` range check (`[-128, 127]`). -/
def fitsRel8 (disp : Int) : Bool :=
  decide (-128 ≤ disp ∧ disp ≤ 127)

/-- Executable signed 32-bit `rel32` range check (`[-2^31, 2^31 - 1]`). -/
def fitsRel32 (disp : Int) : Bool :=
  decide (-2147483648 ≤ disp ∧ disp ≤ 2147483647)

theorem fitsRel8_iff (disp : Int) :
    fitsRel8 disp = true ↔ -128 ≤ disp ∧ disp ≤ 127 := by
  simp [fitsRel8]

theorem fitsRel32_iff (disp : Int) :
    fitsRel32 disp = true ↔ -2147483648 ≤ disp ∧ disp ≤ 2147483647 := by
  simp [fitsRel32]

theorem fitsRel8_implies_fitsRel32 (disp : Int) (h : fitsRel8 disp = true) :
    fitsRel32 disp = true := by
  rw [fitsRel8_iff] at h
  rw [fitsRel32_iff]
  omega

/-- Encodes a signed displacement as a two's-complement `rel8` byte. -/
def encodeRel8 (disp : Int) : UInt8 :=
  UInt8.ofNat (Int.toNat (disp % 256))

/-- Decodes a two's-complement `rel8` byte to a signed displacement in `[-128, 127]`. -/
def decodeRel8 (b : UInt8) : Int :=
  if b.toNat < 128 then (b.toNat : Int) else (b.toNat : Int) - 256

/-- **Lemma 5.1 (Exact `rel8` Encode → Decode Round-Trip):** -/
theorem decodeRel8_encodeRel8_exact (disp : Int) (h : fitsRel8 disp = true) :
    decodeRel8 (encodeRel8 disp) = disp := by
  rw [fitsRel8_iff] at h
  simp only [encodeRel8, decodeRel8]
  have hmod_nonneg : 0 ≤ disp % 256 := Int.emod_nonneg disp (by decide)
  have hmod_lt : disp % 256 < 256 := Int.emod_lt_of_pos disp (by decide)
  have hnat_lt : Int.toNat (disp % 256) < 256 := by omega
  have hb : (UInt8.ofNat (Int.toNat (disp % 256))).toNat = Int.toNat (disp % 256) :=
    uint8_ofNat_toNat_of_lt _ hnat_lt
  simp only [hb]
  by_cases hnn : 0 ≤ disp
  · have hmod : disp % 256 = disp := Int.emod_eq_of_lt hnn (by omega)
    rw [hmod]
    have hlt128 : Int.toNat disp < 128 := by omega
    simp [hlt128]
    omega
  · have hmod : disp % 256 = disp + 256 := by
      have h1 : (disp + 256) % 256 = disp % 256 := Int.add_emod_right disp 256
      rw [← h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have hge128 : ¬ (Int.toNat (disp + 256) < 128) := by omega
    simp [hge128]
    omega

/-- Encodes a signed displacement as 4 little-endian two's-complement `rel32` bytes. -/
def encodeRel32 (disp : Int) : List UInt8 :=
  encodeLe32 (UInt32.ofNat (Int.toNat (disp % 4294967296)))

/-- Decodes 4 little-endian `rel32` bytes to a signed 32-bit displacement. -/
def decodeRel32 (bs : List UInt8) : Option Int :=
  (decodeLe32 bs).map fun u =>
    if u.toNat < 2147483648 then (u.toNat : Int) else (u.toNat : Int) - 4294967296

theorem encodeRel32_length (disp : Int) : (encodeRel32 disp).length = 4 := rfl

/-- **Lemma 5.2 (Exact `rel32` Encode → Decode Round-Trip):** -/
theorem decodeRel32_encodeRel32_exact (disp : Int) (h : fitsRel32 disp = true) :
    decodeRel32 (encodeRel32 disp) = some disp := by
  rw [fitsRel32_iff] at h
  simp only [encodeRel32, decodeRel32, decodeLe32_encodeLe32, Option.map_some, Option.some.injEq]
  have hmod_nonneg : 0 ≤ disp % 4294967296 := Int.emod_nonneg disp (by decide)
  have hmod_lt : disp % 4294967296 < 4294967296 := Int.emod_lt_of_pos disp (by decide)
  have hnat_lt : Int.toNat (disp % 4294967296) < 4294967296 := by omega
  have hu : (UInt32.ofNat (Int.toNat (disp % 4294967296))).toNat = Int.toNat (disp % 4294967296) :=
    uint32_ofNat_toNat_of_lt _ hnat_lt
  rw [hu]
  by_cases hnn : 0 ≤ disp
  · have hmod : disp % 4294967296 = disp := Int.emod_eq_of_lt hnn (by omega)
    rw [hmod]
    have hlt : Int.toNat disp < 2147483648 := by omega
    simp [hlt]
    omega
  · have hmod : disp % 4294967296 = disp + 4294967296 := by
      have h1 : (disp + 4294967296) % 4294967296 = disp % 4294967296 :=
        Int.add_emod_right disp 4294967296
      rw [← h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have hge : ¬ (Int.toNat (disp + 4294967296) < 2147483648) := by omega
    simp [hge]
    omega

/-- Branch width assignment mapping item index to `.rel8` or `.rel32`. -/
abbrev WidthCfg := Nat → BranchWidth

/-- Initial conservative configuration: every branch starts as `rel32`. -/
def initCfg : WidthCfg := fun _ => .rel32

/-- Monotone shrinking partial order on width configurations:
    `ShrinkLe cfg₁ cfg₂` iff every `rel8` in `cfg₁` remains `rel8` in `cfg₂`. -/
def ShrinkLe (cfg₁ cfg₂ : WidthCfg) : Prop :=
  ∀ idx, cfg₁ idx = .rel8 → cfg₂ idx = .rel8

theorem ShrinkLe.refl (cfg : WidthCfg) : ShrinkLe cfg cfg := fun _ h => h

theorem ShrinkLe.trans {c1 c2 c3 : WidthCfg}
    (h12 : ShrinkLe c1 c2) (h23 : ShrinkLe c2 c3) : ShrinkLe c1 c3 :=
  fun i h => h23 i (h12 i h)

theorem initCfg_shrinkLe (cfg : WidthCfg) : ShrinkLe initCfg cfg := by
  intro _ h; simp [initCfg] at h

/-- Encoded byte length of a single `MachItem` under width `w`. -/
def machItemLen (item : MachItem) (w : BranchWidth) : Nat :=
  match item with
  | .inst i _     => instByteLen i
  | .label _      => 0
  | .branch bk _  => branchLen bk w
  | .ret          => 1
  | .callDirect _ => 5

theorem machItemLen_mono_width (item : MachItem) {w1 w2 : BranchWidth}
    (h : w1 = .rel8 → w2 = .rel8) :
    machItemLen item w2 ≤ machItemLen item w1 := by
  cases item with
  | branch bk _ =>
    cases w1 with
    | rel8 => rw [h rfl]; exact Nat.le_refl _
    | rel32 =>
      cases w2 with
      | rel8 => exact Nat.le_of_lt (branchLen_rel8_lt_rel32 bk)
      | rel32 => exact Nat.le_refl _
  | _ => exact Nat.le_refl _

/-- Byte length of the first `count` items starting at stream position `pos`. -/
def spanBytesAux : List MachItem → WidthCfg → Nat → Nat → Nat
  | [], _, _, _ => 0
  | _, _, _, 0 => 0
  | it :: rest, cfg, pos, n + 1 =>
    machItemLen it (cfg pos) + spanBytesAux rest cfg (pos + 1) n

/-- Byte offset of item index `idx` inside `items` under width assignment `cfg`. -/
def offsetAt (items : List MachItem) (cfg : WidthCfg) (idx : Nat) : Nat :=
  spanBytesAux items cfg 0 idx

/-- Total encoded byte size of `items` under width assignment `cfg`. -/
def totalSize (items : List MachItem) (cfg : WidthCfg) : Nat :=
  offsetAt items cfg items.length

theorem spanBytesAux_add :
    ∀ (items : List MachItem) (cfg : WidthCfg) (pos a b : Nat),
      spanBytesAux items cfg pos (a + b) =
        spanBytesAux items cfg pos a + spanBytesAux (items.drop a) cfg (pos + a) b
  | [], _, _, a, _ => by simp [spanBytesAux]
  | _ :: _, _, _, 0, _ => by simp [spanBytesAux]
  | it :: rest, cfg, pos, a + 1, b => by
    have hstep : a + 1 + b = (a + b) + 1 := by omega
    rw [hstep]
    simp only [spanBytesAux, List.drop_succ_cons]
    have ih := spanBytesAux_add rest cfg (pos + 1) a b
    have hpos : pos + 1 + a = pos + (a + 1) := by omega
    rw [hpos] at ih
    rw [ih]
    omega

theorem spanBytesAux_mono_shrink :
    ∀ (items : List MachItem) {c1 c2 : WidthCfg} (pos n : Nat),
      ShrinkLe c1 c2 →
      spanBytesAux items c2 pos n ≤ spanBytesAux items c1 pos n
  | [], _, _, _, _, _ => Nat.le_refl 0
  | _ :: _, _, _, _, 0, _ => Nat.le_refl 0
  | it :: rest, _, _, pos, n + 1, hle => by
    simp only [spanBytesAux]
    have h1 := machItemLen_mono_width it (hle pos)
    have h2 := spanBytesAux_mono_shrink rest (pos + 1) n hle
    omega

theorem offsetAt_mono_idx (items : List MachItem) (cfg : WidthCfg) {i j : Nat} (hij : i ≤ j) :
    offsetAt items cfg i ≤ offsetAt items cfg j := by
  have hj : j = i + (j - i) := by omega
  rw [hj]
  unfold offsetAt
  rw [spanBytesAux_add]
  omega

theorem offsetAt_mono_shrink (items : List MachItem) {c1 c2 : WidthCfg} (idx : Nat)
    (hle : ShrinkLe c1 c2) :
    offsetAt items c2 idx ≤ offsetAt items c1 idx :=
  spanBytesAux_mono_shrink items 0 idx hle

theorem totalSize_mono_shrink (items : List MachItem) {c1 c2 : WidthCfg} (hle : ShrinkLe c1 c2) :
    totalSize items c2 ≤ totalSize items c1 :=
  offsetAt_mono_shrink items items.length hle

/-- **Lemma 5.3 (Interval Span Monotonicity under Branch Shrinking):**
    For any `i ≤ j`, shrinking branch widths never increases the byte distance
    `offsetAt items cfg j - offsetAt items cfg i`. -/
theorem offsetAt_diff_mono_shrink (items : List MachItem) {c1 c2 : WidthCfg} {i j : Nat}
    (hij : i ≤ j) (hle : ShrinkLe c1 c2) :
    offsetAt items c2 j - offsetAt items c2 i ≤ offsetAt items c1 j - offsetAt items c1 i := by
  have hj : j = i + (j - i) := by omega
  unfold offsetAt
  rw [hj, spanBytesAux_add, spanBytesAux_add]
  have hspan := spanBytesAux_mono_shrink (items.drop i) (0 + i) (j - i) hle
  omega

/-- Signed byte displacement from end of branch item `bi` to target item `ti`. -/
def branchDisp (items : List MachItem) (cfg : WidthCfg) (bi ti : Nat) : Int :=
  (offsetAt items cfg ti : Int) - (offsetAt items cfg (bi + 1) : Int)

/-- **Theorem 5.4 (Forward Branch Displacement Contraction):** -/
theorem branchDisp_forward_shrink (items : List MachItem) {c1 c2 : WidthCfg} {bi ti : Nat}
    (hfwd : bi + 1 ≤ ti) (hle : ShrinkLe c1 c2) :
    0 ≤ branchDisp items c2 bi ti ∧
    branchDisp items c2 bi ti ≤ branchDisp items c1 bi ti := by
  unfold branchDisp
  have hle1 := offsetAt_mono_idx items c1 hfwd
  have hle2 := offsetAt_mono_idx items c2 hfwd
  have hdiff := offsetAt_diff_mono_shrink items hfwd hle
  omega

/-- **Theorem 5.5 (Backward Branch Displacement Contraction):** -/
theorem branchDisp_backward_shrink (items : List MachItem) {c1 c2 : WidthCfg} {bi ti : Nat}
    (hbwd : ti ≤ bi + 1) (hle : ShrinkLe c1 c2) :
    branchDisp items c1 bi ti ≤ branchDisp items c2 bi ti ∧
    branchDisp items c2 bi ti ≤ 0 := by
  unfold branchDisp
  have hle1 := offsetAt_mono_idx items c1 hbwd
  have hle2 := offsetAt_mono_idx items c2 hbwd
  have hdiff := offsetAt_diff_mono_shrink items hbwd hle
  omega

/-- **Theorem 5.6 (`fitsRel8` is Invariant under Any Monotone Shrinking):** -/
theorem fitsRel8_preserved_under_shrink (items : List MachItem) {c1 c2 : WidthCfg}
    (bi ti : Nat) (hle : ShrinkLe c1 c2)
    (hfit : fitsRel8 (branchDisp items c1 bi ti) = true) :
    fitsRel8 (branchDisp items c2 bi ti) = true := by
  rw [fitsRel8_iff] at hfit ⊢
  by_cases hfwd : bi + 1 ≤ ti
  · have ⟨h0, hle'⟩ := branchDisp_forward_shrink items hfwd hle
    omega
  · have hbwd : ti ≤ bi + 1 := by omega
    have ⟨hle', h0⟩ := branchDisp_backward_shrink items hbwd hle
    omega

/-- **Theorem 5.7 (`fitsRel32` is Invariant under Any Monotone Shrinking):** -/
theorem fitsRel32_preserved_under_shrink (items : List MachItem) {c1 c2 : WidthCfg}
    (bi ti : Nat) (hle : ShrinkLe c1 c2)
    (hfit : fitsRel32 (branchDisp items c1 bi ti) = true) :
    fitsRel32 (branchDisp items c2 bi ti) = true := by
  rw [fitsRel32_iff] at hfit ⊢
  by_cases hfwd : bi + 1 ≤ ti
  · have ⟨h0, hle'⟩ := branchDisp_forward_shrink items hfwd hle
    omega
  · have hbwd : ti ≤ bi + 1 := by omega
    have ⟨hle', h0⟩ := branchDisp_backward_shrink items hbwd hle
    omega

/-- Finds the first item index carrying `.label lbl`. -/
def findLabelIdxAux : List MachItem → LabelId → Nat → Option Nat
  | [], _, _ => none
  | .label l :: rest, lbl, pos => if l == lbl then some pos else findLabelIdxAux rest lbl (pos + 1)
  | _ :: rest, lbl, pos => findLabelIdxAux rest lbl (pos + 1)

def findLabelIdx? (items : List MachItem) (lbl : LabelId) : Option Nat :=
  findLabelIdxAux items lbl 0

/-- Signed displacement of branch at index `bi` targeting label `tgt` (if label exists). -/
def branchDispOf (items : List MachItem) (cfg : WidthCfg) (bi : Nat) (tgt : LabelId) : Option Int :=
  (findLabelIdx? items tgt).map (branchDisp items cfg bi)

/-- Single monotone relaxation sweep: promotes every `.rel32` branch whose current
    displacement fits in `rel8` to `.rel8`, never widening an existing `.rel8`. -/
def relaxStep (items : List MachItem) (cfg : WidthCfg) : WidthCfg :=
  fun idx =>
    match items[idx]? with
    | some (.branch _ tgt) =>
      match cfg idx with
      | .rel8 => .rel8
      | .rel32 =>
        match branchDispOf items cfg idx tgt with
        | some d => if fitsRel8 d then .rel8 else .rel32
        | none => .rel32
    | _ => cfg idx

/-- **Lemma 5.8 (`relaxStep` is Extensional / Monotone in `ShrinkLe`):** -/
theorem relaxStep_shrinkLe (items : List MachItem) (cfg : WidthCfg) :
    ShrinkLe cfg (relaxStep items cfg) := by
  intro idx h8
  simp only [relaxStep]
  cases items[idx]? with
  | none => exact h8
  | some it =>
    cases it with
    | branch _ _ => simp [h8]
    | _ => exact h8

/-- **Lemma 5.9 (`relaxStep` is Order-Monotone):** -/
theorem relaxStep_order_mono (items : List MachItem) {c1 c2 : WidthCfg} (hle : ShrinkLe c1 c2) :
    ShrinkLe (relaxStep items c1) (relaxStep items c2) := by
  intro idx h8
  simp only [relaxStep] at h8 ⊢
  cases hget : items[idx]? with
  | none => rw [hget] at h8; exact hle idx h8
  | some it =>
    rw [hget] at h8
    cases it with
    | branch bk tgt =>
      cases hc1 : c1 idx with
      | rel8 =>
        have hc2 := hle idx hc1
        simp [hc2]
      | rel32 =>
        simp only [hc1] at h8
        cases hc2 : c2 idx with
        | rel8 => rfl
        | rel32 =>
          simp only [branchDispOf] at h8 ⊢
          cases hlbl : findLabelIdx? items tgt with
          | none => simp [hlbl] at h8
          | some ti =>
            simp only [hlbl, Option.map_some] at h8 ⊢
            split at h8
            · rename_i hfit1
              have hfit2 := fitsRel8_preserved_under_shrink items idx ti hle hfit1
              simp [hfit2]
            · cases h8
    | _ => exact hle idx h8

/-- Invariant: every branch currently marked `.rel8` genuinely fits in `[-128, 127]`
    under the current layout `cfg`. -/
def AllShortValid (items : List MachItem) (cfg : WidthCfg) : Prop :=
  ∀ idx bk tgt,
    items[idx]? = some (.branch bk tgt) →
    cfg idx = .rel8 →
    ∃ ti, findLabelIdx? items tgt = some ti ∧ fitsRel8 (branchDisp items cfg idx ti) = true

/-- Invariant: every branch currently marked `.rel32` fits in `rel32` under `cfg`. -/
def AllLongValid (items : List MachItem) (cfg : WidthCfg) : Prop :=
  ∀ idx bk tgt,
    items[idx]? = some (.branch bk tgt) →
    cfg idx = .rel32 →
    ∃ ti, findLabelIdx? items tgt = some ti ∧ fitsRel32 (branchDisp items cfg idx ti) = true

theorem allShortValid_init (items : List MachItem) : AllShortValid items initCfg := by
  intro _ _ _ _ h; simp [initCfg] at h

/-- **Theorem 5.10 (`relaxStep` Preserves `AllShortValid`):** -/
theorem allShortValid_relaxStep (items : List MachItem) (cfg : WidthCfg)
    (hvalid : AllShortValid items cfg) :
    AllShortValid items (relaxStep items cfg) := by
  intro idx bk tgt hget h8
  have hle := relaxStep_shrinkLe items cfg
  cases hc : cfg idx with
  | rel8 =>
    rcases hvalid idx bk tgt hget hc with ⟨ti, hlbl, hfit⟩
    exact ⟨ti, hlbl, fitsRel8_preserved_under_shrink items idx ti hle hfit⟩
  | rel32 =>
    simp only [relaxStep, hget, hc, branchDispOf] at h8
    cases hlbl : findLabelIdx? items tgt with
    | none => simp [hlbl] at h8
    | some ti =>
      simp only [hlbl, Option.map_some] at h8
      split at h8
      · rename_i hfit
        exact ⟨ti, rfl, fitsRel8_preserved_under_shrink items idx ti hle hfit⟩
      · cases h8

/-- **Theorem 5.11 (`relaxStep` Preserves `AllLongValid`):** -/
theorem allLongValid_relaxStep (items : List MachItem) (cfg : WidthCfg)
    (hvalid : AllLongValid items cfg) :
    AllLongValid items (relaxStep items cfg) := by
  intro idx bk tgt hget h32
  have hle := relaxStep_shrinkLe items cfg
  cases hc : cfg idx with
  | rel8 =>
    have h8 := hle idx hc
    rw [h8] at h32; cases h32
  | rel32 =>
    rcases hvalid idx bk tgt hget hc with ⟨ti, hlbl, hfit⟩
    exact ⟨ti, hlbl, fitsRel32_preserved_under_shrink items idx ti hle hfit⟩

/-- Counts total branch items in `items`. -/
def numBranches : List MachItem → Nat
  | [] => 0
  | .branch _ _ :: rest => 1 + numBranches rest
  | _ :: rest => numBranches rest

/-- Counts branches still at `.rel32` in `items` starting at position `pos`. -/
def longBranchCountAux : List MachItem → WidthCfg → Nat → Nat
  | [], _, _ => 0
  | .branch _ _ :: rest, cfg, pos =>
    (if cfg pos == .rel32 then 1 else 0) + longBranchCountAux rest cfg (pos + 1)
  | _ :: rest, cfg, pos => longBranchCountAux rest cfg (pos + 1)

def longBranchCount (items : List MachItem) (cfg : WidthCfg) : Nat :=
  longBranchCountAux items cfg 0

theorem longBranchCountAux_init :
    ∀ (items : List MachItem) (pos : Nat),
      longBranchCountAux items initCfg pos = numBranches items
  | [], _ => rfl
  | .branch _ _ :: rest, pos => by
    simp [longBranchCountAux, initCfg, numBranches, longBranchCountAux_init rest (pos + 1)]
  | .inst _ _ :: rest, pos => by
    simp [longBranchCountAux, numBranches, longBranchCountAux_init rest (pos + 1)]
  | .label _ :: rest, pos => by
    simp [longBranchCountAux, numBranches, longBranchCountAux_init rest (pos + 1)]
  | .ret :: rest, pos => by
    simp [longBranchCountAux, numBranches, longBranchCountAux_init rest (pos + 1)]
  | .callDirect _ :: rest, pos => by
    simp [longBranchCountAux, numBranches, longBranchCountAux_init rest (pos + 1)]

theorem longBranchCount_init (items : List MachItem) :
    longBranchCount items initCfg = numBranches items :=
  longBranchCountAux_init items 0

theorem longBranchCountAux_mono_shrink :
    ∀ (items : List MachItem) {c1 c2 : WidthCfg} (pos : Nat),
      ShrinkLe c1 c2 →
      longBranchCountAux items c2 pos ≤ longBranchCountAux items c1 pos
  | [], _, _, _, _ => Nat.le_refl 0
  | .branch _ _ :: rest, c1, c2, pos, hle => by
    simp only [longBranchCountAux]
    have hrest := longBranchCountAux_mono_shrink rest (pos + 1) hle
    cases h1 : c1 pos with
    | rel8 =>
      have h2 := hle pos h1
      simp [h2]; exact hrest
    | rel32 =>
      cases h2 : c2 pos <;> simp <;> omega
  | .inst _ _ :: rest, _, _, pos, hle => longBranchCountAux_mono_shrink rest (pos + 1) hle
  | .label _ :: rest, _, _, pos, hle => longBranchCountAux_mono_shrink rest (pos + 1) hle
  | .ret :: rest, _, _, pos, hle => longBranchCountAux_mono_shrink rest (pos + 1) hle
  | .callDirect _ :: rest, _, _, pos, hle => longBranchCountAux_mono_shrink rest (pos + 1) hle

theorem longBranchCountAux_strict_lt :
    ∀ (items : List MachItem) {c1 c2 : WidthCfg} (pos k : Nat),
      ShrinkLe c1 c2 →
      k < items.length →
      (∃ bk tgt, items[k]? = some (.branch bk tgt)) →
      c1 (pos + k) = .rel32 →
      c2 (pos + k) = .rel8 →
      longBranchCountAux items c2 pos < longBranchCountAux items c1 pos
  | [], _, _, _, _, _, hlt, _, _, _ => by simp at hlt
  | it :: rest, c1, c2, pos, 0, hle, _, ⟨bk, tgt, hget⟩, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [Nat.add_zero] at h1 h2
    simp only [longBranchCountAux, h1, h2]
    have hrest := longBranchCountAux_mono_shrink rest (pos + 1) hle
    simp; omega
  | it :: rest, c1, c2, pos, k + 1, hle, hlt, ⟨bk, tgt, hget⟩, h1, h2 => by
    simp only [List.getElem?_cons_succ] at hget
    have hlt' : k < rest.length := by simp at hlt; omega
    have hpos : pos + 1 + k = pos + (k + 1) := by omega
    rw [← hpos] at h1 h2
    have ih := longBranchCountAux_strict_lt rest (pos + 1) k hle hlt' ⟨bk, tgt, hget⟩ h1 h2
    cases it with
    | branch _ _ =>
      simp only [longBranchCountAux]
      cases hc1 : c1 pos with
      | rel8 =>
        have hc2 := hle pos hc1
        simp [hc2]; exact ih
      | rel32 =>
        cases hc2 : c2 pos <;> simp <;> omega
    | _ => exact ih

/-- **Lemma 5.12 (Strict Decrease of `longBranchCount` on Any Non-Fixpoint Step):** -/
theorem longBranchCount_relaxStep_lt (items : List MachItem) (cfg : WidthCfg)
    (idx : Nat) (hlt : idx < items.length)
    (hne : relaxStep items cfg idx ≠ cfg idx) :
    longBranchCount items (relaxStep items cfg) < longBranchCount items cfg := by
  have hle := relaxStep_shrinkLe items cfg
  cases hget : items[idx]? with
  | none =>
    have : items[idx]? = some items[idx] := List.getElem?_eq_getElem hlt
    rw [hget] at this; cases this
  | some it =>
    cases it with
    | branch bk tgt =>
      cases hc : cfg idx with
      | rel8 =>
        have h8 := hle idx hc
        exact absurd (h8.trans hc.symm) hne
      | rel32 =>
        have hnew : relaxStep items cfg idx = .rel8 := by
          cases h2 : relaxStep items cfg idx with
          | rel8 => rfl
          | rel32 => exact absurd (h2.trans hc.symm) hne
        exact longBranchCountAux_strict_lt items 0 idx hle hlt ⟨bk, tgt, hget⟩
          (by simpa using hc) (by simpa using hnew)
    | _ =>
      simp [relaxStep, hget] at hne

/-- Iterates `relaxStep` up to `fuel` times. -/
def relaxIter (items : List MachItem) : Nat → WidthCfg → WidthCfg
  | 0, cfg => cfg
  | fuel + 1, cfg => relaxIter items fuel (relaxStep items cfg)

/-- Complete monotone fixed-point branch relaxation pass (`fuel = numBranches items`). -/
def relaxProg (items : List MachItem) : WidthCfg :=
  relaxIter items (numBranches items) initCfg

theorem relaxIter_shrinkLe (items : List MachItem) :
    ∀ (fuel : Nat) (cfg : WidthCfg), ShrinkLe cfg (relaxIter items fuel cfg)
  | 0, cfg => ShrinkLe.refl cfg
  | fuel + 1, cfg =>
    ShrinkLe.trans (relaxStep_shrinkLe items cfg) (relaxIter_shrinkLe items fuel (relaxStep items cfg))

theorem relaxIter_order_mono (items : List MachItem) :
    ∀ (fuel : Nat) {c1 c2 : WidthCfg},
      ShrinkLe c1 c2 → ShrinkLe (relaxIter items fuel c1) (relaxIter items fuel c2)
  | 0, _, _, hle => hle
  | fuel + 1, _, _, hle => relaxIter_order_mono items fuel (relaxStep_order_mono items hle)

theorem relaxIter_allShortValid (items : List MachItem) :
    ∀ (fuel : Nat) (cfg : WidthCfg),
      AllShortValid items cfg → AllShortValid items (relaxIter items fuel cfg)
  | 0, _, h => h
  | fuel + 1, cfg, h => relaxIter_allShortValid items fuel _ (allShortValid_relaxStep items cfg h)

theorem relaxIter_allLongValid (items : List MachItem) :
    ∀ (fuel : Nat) (cfg : WidthCfg),
      AllLongValid items cfg → AllLongValid items (relaxIter items fuel cfg)
  | 0, _, h => h
  | fuel + 1, cfg, h => relaxIter_allLongValid items fuel _ (allLongValid_relaxStep items cfg h)

/-- Helper: if `relaxStep` is a fixpoint on `0..items.length-1`, iterating preserves it. -/
private theorem relaxStep_eqOn_of_eqOn (items : List MachItem) {c1 c2 : WidthCfg}
    (heq : ∀ idx < items.length, c1 idx = c2 idx) :
    ∀ idx < items.length, relaxStep items c1 idx = relaxStep items c2 idx := by
  have hspan : ∀ (l : List MachItem) (pos n : Nat),
      (∀ k, k < n → pos + k < items.length → c1 (pos + k) = c2 (pos + k)) →
      pos + l.length ≤ items.length →
      spanBytesAux l c1 pos n = spanBytesAux l c2 pos n := by
    intro l
    induction l with
    | nil => intros; simp [spanBytesAux]
    | cons it rest ih =>
      intro pos n hagree hbound
      cases n with
      | zero => rfl
      | succ n' =>
        simp only [spanBytesAux]
        have h0 : c1 pos = c2 pos := by
          have := hagree 0 (Nat.zero_lt_succ n') (by simp at hbound; omega)
          simpa using this
        rw [h0]
        congr 1
        apply ih (pos + 1) n'
        · intro k hk hlt
          have := hagree (k + 1) (Nat.succ_lt_succ hk) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
        · simp at hbound; omega
  have hoff : ∀ k, offsetAt items c1 k = offsetAt items c2 k := by
    intro k
    unfold offsetAt
    apply hspan items 0 k
    · intro j _ hlt; simpa using heq j (by simpa using hlt)
    · simp
  intro idx hlt
  simp only [relaxStep]
  cases hget : items[idx]? with
  | none => exact heq idx hlt
  | some it =>
    cases it with
    | branch bk tgt =>
      rw [heq idx hlt]
      cases c2 idx with
      | rel8 => rfl
      | rel32 =>
        have hdisp : branchDisp items c1 idx = branchDisp items c2 idx := by
          funext ti; simp [branchDisp, hoff]
        simp only [branchDispOf, hdisp]
    | _ => exact heq idx hlt

/-- **Theorem 5.13 (Fixpoint Convergence in `≤ longBranchCount items cfg` Steps):** -/
theorem relaxIter_is_fixpoint :
    ∀ (fuel : Nat) (items : List MachItem) (cfg : WidthCfg),
      longBranchCount items cfg ≤ fuel →
      ∀ idx < items.length,
        relaxStep items (relaxIter items fuel cfg) idx = relaxIter items fuel cfg idx
  | 0, items, cfg, hle, idx, hlt => by
    by_cases heq : relaxStep items cfg idx = cfg idx
    · exact heq
    · have hlt0 := longBranchCount_relaxStep_lt items cfg idx hlt heq
      omega
  | fuel + 1, items, cfg, hle, idx, hlt => by
    by_cases hfix : ∀ j < items.length, relaxStep items cfg j = cfg j
    · -- Already at a fixpoint: `relaxIter` leaves all indices `< items.length` unchanged.
      have hsame : ∀ k (c : WidthCfg), (∀ j < items.length, relaxStep items c j = c j) →
          ∀ j < items.length, relaxIter items k c j = c j := by
        intro k
        induction k with
        | zero => intro _ _ _ _; rfl
        | succ k' ih =>
          intro c hc j hj
          have hstep : ∀ i < items.length, relaxStep items (relaxStep items c) i = relaxStep items c i := by
            intro i hi
            exact relaxStep_eqOn_of_eqOn items hc i hi
          rw [relaxIter, ih (relaxStep items c) hstep j hj, hc j hj]
      have h1 : ∀ j < items.length, relaxIter items (fuel + 1) cfg j = cfg j :=
        hsame (fuel + 1) cfg hfix
      rw [relaxStep_eqOn_of_eqOn items h1 idx hlt, h1 idx hlt, hfix idx hlt]
    · -- Some index `< items.length` changed, so `longBranchCount` strictly decreased!
      have hex : ∃ j < items.length, relaxStep items cfg j ≠ cfg j :=
        Classical.byContradiction fun hno =>
          hfix fun j hj =>
            Classical.byContradiction fun hneq => hno ⟨j, hj, hneq⟩
      rcases hex with ⟨j, hj, hne⟩
      have hdec := longBranchCount_relaxStep_lt items cfg j hj hne
      exact relaxIter_is_fixpoint fuel items (relaxStep items cfg) (by omega) idx hlt

/-- **Theorem 5.14 (`relaxProg` Converges to a Valid, Optimal Fixed Point in `≤ |branches|` Passes):** -/
theorem relaxProg_allShortValid (items : List MachItem) :
    AllShortValid items (relaxProg items) :=
  relaxIter_allShortValid items (numBranches items) initCfg (allShortValid_init items)

theorem relaxProg_allLongValid (items : List MachItem) (hinit : AllLongValid items initCfg) :
    AllLongValid items (relaxProg items) :=
  relaxIter_allLongValid items (numBranches items) initCfg hinit

theorem relaxProg_is_fixpoint (items : List MachItem) :
    ∀ idx < items.length,
      relaxStep items (relaxProg items) idx = relaxProg items idx :=
  relaxIter_is_fixpoint (numBranches items) items initCfg
    (Nat.le_of_eq (longBranchCount_init items))

/-- **Theorem 5.15 (`relaxProg` Leaves Zero Missed `rel8` Opportunities):** -/
theorem relaxProg_no_missed_short (items : List MachItem)
    (idx : Nat) (hlt : idx < items.length) (bk : BranchKind) (tgt : LabelId) (ti : Nat)
    (hget : items[idx]? = some (.branch bk tgt))
    (hlbl : findLabelIdx? items tgt = some ti)
    (hfit : fitsRel8 (branchDisp items (relaxProg items) idx ti) = true) :
    relaxProg items idx = .rel8 := by
  have hfp := relaxProg_is_fixpoint items idx hlt
  cases hc : relaxProg items idx with
  | rel8 => rfl
  | rel32 =>
    simp only [relaxStep, hget, hc, branchDispOf, hlbl, Option.map_some, hfit, ↓reduceIte] at hfp
    cases hfp

theorem relaxProg_totalSize_le_init (items : List MachItem) :
    totalSize items (relaxProg items) ≤ totalSize items initCfg :=
  totalSize_mono_shrink items (relaxIter_shrinkLe items (numBranches items) initCfg)

/-- Exact x86-64 byte encoder for `JMP`/`Jcc` branches (`rel8` 2B vs `rel32` 5B/6B). -/
def emitBranchBytes (bk : BranchKind) (w : BranchWidth) (disp : Int) : List UInt8 :=
  match bk, w with
  | .jmp,    .rel8  => [0xEB, encodeRel8 disp]
  | .jmp,    .rel32 => 0xE9 :: encodeRel32 disp
  | .jcc cc, .rel8  => [UInt8.ofNat (0x70 + cc.toNibble), encodeRel8 disp]
  | .jcc cc, .rel32 => [0x0F, UInt8.ofNat (0x80 + cc.toNibble)] ++ encodeRel32 disp

theorem emitBranchBytes_length (bk : BranchKind) (w : BranchWidth) (disp : Int) :
    (emitBranchBytes bk w disp).length = branchLen bk w := by
  cases bk <;> cases w <;> rfl

/-- Exact x86-64 byte decoder for `JMP`/`Jcc` branches returning `(BranchKind, targetOffset)`. -/
def decodeBranchTarget (pc : Nat) (bs : List UInt8) : Option (BranchKind × Int) :=
  match bs with
  | [0xEB, d] =>
    some (.jmp, (pc + 2 : Int) + decodeRel8 d)
  | [0xE9, b0, b1, b2, b3] =>
    (decodeRel32 [b0, b1, b2, b3]).map fun d => (.jmp, (pc + 5 : Int) + d)
  | [op, d] =>
    if 0x70 ≤ op.toNat ∧ op.toNat ≤ 0x7F then
      (CondCode.ofNibble? (op.toNat - 0x70)).map fun cc => (.jcc cc, (pc + 2 : Int) + decodeRel8 d)
    else none
  | [0x0F, op, b0, b1, b2, b3] =>
    if 0x80 ≤ op.toNat ∧ op.toNat ≤ 0x8F then
      match CondCode.ofNibble? (op.toNat - 0x80), decodeRel32 [b0, b1, b2, b3] with
      | some cc, some d => some (.jcc cc, (pc + 6 : Int) + d)
      | _, _ => none
    else none
  | _ => none

/-- Helper: `offsetAt items cfg (idx + 1) = offsetAt items cfg idx + machItemLen it (cfg idx)`. -/
theorem offsetAt_succ_of_getElem? (items : List MachItem) (cfg : WidthCfg)
    (idx : Nat) (it : MachItem) (hget : items[idx]? = some it) :
    offsetAt items cfg (idx + 1) = offsetAt items cfg idx + machItemLen it (cfg idx) := by
  unfold offsetAt
  rw [spanBytesAux_add]
  have hdrop : ∃ rest, items.drop idx = it :: rest := by
    have hlt : idx < items.length := by
      by_cases hlt : idx < items.length
      · exact hlt
      · have hge' : items.length ≤ idx := Nat.le_of_not_lt hlt
        rw [List.getElem?_eq_none hge'] at hget
        cases hget
    have hcons := List.drop_eq_getElem_cons hlt
    have hval : items[idx] = it := by
      rw [List.getElem?_eq_getElem hlt] at hget
      exact Option.some.inj hget
    rw [hval] at hcons
    exact ⟨items.drop (idx + 1), hcons⟩
  rcases hdrop with ⟨rest, hdrop⟩
  rw [hdrop]
  simp only [spanBytesAux, Nat.zero_add]
  cases rest <;> simp [spanBytesAux]

/-- **Theorem 5.16 (Exact Decoded Branch Target for Short `rel8` Branches):** -/
theorem emitted_branch_target_exact_short (items : List MachItem) (cfg : WidthCfg)
    (bi ti : Nat) (bk : BranchKind) (tgt : LabelId)
    (hget : items[bi]? = some (.branch bk tgt))
    (hw : cfg bi = .rel8)
    (hfit : fitsRel8 (branchDisp items cfg bi ti) = true) :
    decodeBranchTarget (offsetAt items cfg bi)
      (emitBranchBytes bk .rel8 (branchDisp items cfg bi ti)) =
      some (bk, (offsetAt items cfg ti : Int)) := by
  have hsucc := offsetAt_succ_of_getElem? items cfg bi (.branch bk tgt) hget
  rw [hw] at hsucc
  have hdec := decodeRel8_encodeRel8_exact (branchDisp items cfg bi ti) hfit
  cases bk with
  | jmp =>
    simp only [emitBranchBytes, decodeBranchTarget, hdec, Option.some.injEq, Prod.mk.injEq, true_and]
    simp only [machItemLen, branchLen] at hsucc
    unfold branchDisp
    omega
  | jcc cc =>
    have hgoal : (offsetAt items cfg bi + 2 : Int) + branchDisp items cfg bi ti =
        (offsetAt items cfg ti : Int) := by
      simp only [machItemLen, branchLen] at hsucc
      unfold branchDisp
      omega
    cases cc <;>
      simp [emitBranchBytes, CondCode.toNibble, decodeBranchTarget, CondCode.ofNibble?, hdec, hgoal]

/-- **Theorem 5.17 (Exact Decoded Branch Target for Near `rel32` Branches):** -/
theorem emitted_branch_target_exact_long (items : List MachItem) (cfg : WidthCfg)
    (bi ti : Nat) (bk : BranchKind) (tgt : LabelId)
    (hget : items[bi]? = some (.branch bk tgt))
    (hw : cfg bi = .rel32)
    (hfit : fitsRel32 (branchDisp items cfg bi ti) = true) :
    decodeBranchTarget (offsetAt items cfg bi)
      (emitBranchBytes bk .rel32 (branchDisp items cfg bi ti)) =
      some (bk, (offsetAt items cfg ti : Int)) := by
  have hsucc := offsetAt_succ_of_getElem? items cfg bi (.branch bk tgt) hget
  rw [hw] at hsucc
  have hdec := decodeRel32_encodeRel32_exact (branchDisp items cfg bi ti) hfit
  rcases hlen : encodeRel32 (branchDisp items cfg bi ti) with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
  · have := encodeRel32_length (branchDisp items cfg bi ti); simp [hlen] at this
  · have := encodeRel32_length (branchDisp items cfg bi ti); simp [hlen] at this
  · have := encodeRel32_length (branchDisp items cfg bi ti); simp [hlen] at this
  · have := encodeRel32_length (branchDisp items cfg bi ti); simp [hlen] at this
  · rw [hlen] at hdec
    cases bk with
    | jmp =>
      simp only [emitBranchBytes, hlen, decodeBranchTarget, hdec, Option.map_some,
                 Option.some.injEq, Prod.mk.injEq, true_and]
      simp only [machItemLen, branchLen] at hsucc
      unfold branchDisp
      omega
    | jcc cc =>
      have hnib : cc.toNibble < 16 := cc.toNibble_lt_16
      have hop : (UInt8.ofNat (0x80 + cc.toNibble)).toNat = 0x80 + cc.toNibble :=
        uint8_ofNat_toNat_of_lt _ (by omega)
      simp only [emitBranchBytes, hlen, List.cons_append, List.nil_append, decodeBranchTarget,
                 hop, show 0x80 ≤ 0x80 + cc.toNibble ∧ 0x80 + cc.toNibble ≤ 0x8F by omega,
                 and_self, ↓reduceIte, Nat.add_sub_cancel_left, CondCode.ofNibble?_toNibble,
                 hdec, Option.some.injEq, Prod.mk.injEq, true_and]
      simp only [machItemLen, branchLen] at hsucc
      unfold branchDisp
      omega
  · have := encodeRel32_length (branchDisp items cfg bi ti); simp [hlen] at this


/-! ============================================================================
    Part 6: Coupled End-to-End Pipeline Soundness & Cross-Phase Synergy
    ============================================================================ -/

/-- Full coupled optimization pipeline mirroring `zedc`'s x86-64 backend:
    1. Phase 1 (`compactPass`): dead-flag `mov r64, 0 → xor r32, r32` and 32-bit
       zero-extended `mov r32, imm32` / sign-extended `mov r64, imm32`.
    2. Phase 2 (`relaxProg`): monotone fixed-point `rel32 → rel8` branch relaxation
       on the compacted instruction stream. -/
def compileCompactAndRelax (items : List MachItem) : List MachItem × WidthCfg :=
  let compacted := compactPass items
  (compacted, relaxProg compacted)

/-- `compactPass` preserves `findLabelIdxAux` verbatim. -/
theorem findLabelIdxAux_compactPass :
    ∀ (items : List MachItem) (lbl : LabelId) (pos : Nat),
      findLabelIdxAux (compactPass items) lbl pos = findLabelIdxAux items lbl pos
  | [], _, _ => rfl
  | .inst _ false :: rest, lbl, pos => findLabelIdxAux_compactPass rest lbl (pos + 1)
  | .inst _ true :: rest, lbl, pos => findLabelIdxAux_compactPass rest lbl (pos + 1)
  | .label l :: rest, lbl, pos => by
    simp only [compactPass, findLabelIdxAux]
    split
    · rfl
    · exact findLabelIdxAux_compactPass rest lbl (pos + 1)
  | .branch _ _ :: rest, lbl, pos => findLabelIdxAux_compactPass rest lbl (pos + 1)
  | .ret :: rest, lbl, pos => findLabelIdxAux_compactPass rest lbl (pos + 1)
  | .callDirect _ :: rest, lbl, pos => findLabelIdxAux_compactPass rest lbl (pos + 1)

theorem findLabelIdx?_compactPass (items : List MachItem) (lbl : LabelId) :
    findLabelIdx? (compactPass items) lbl = findLabelIdx? items lbl :=
  findLabelIdxAux_compactPass items lbl 0

/-- `compactPass` preserves total branch count verbatim. -/
theorem numBranches_compactPass :
    ∀ (items : List MachItem), numBranches (compactPass items) = numBranches items
  | [] => rfl
  | .inst _ false :: rest => numBranches_compactPass rest
  | .inst _ true :: rest => numBranches_compactPass rest
  | .label _ :: rest => numBranches_compactPass rest
  | .branch _ _ :: rest => by simp [compactPass, numBranches, numBranches_compactPass rest]
  | .ret :: rest => numBranches_compactPass rest
  | .callDirect _ :: rest => numBranches_compactPass rest

/-- `compactPass` preserves every branch item's exact position, kind, and target label. -/
theorem getElem?_compactPass_branch_iff :
    ∀ (items : List MachItem) (idx : Nat) (bk : BranchKind) (tgt : LabelId),
      (compactPass items)[idx]? = some (.branch bk tgt) ↔
        items[idx]? = some (.branch bk tgt)
  | [], _, _, _ => by simp [compactPass]
  | .inst _ false :: rest, 0, _, _ => by simp [compactPass]
  | .inst _ false :: rest, idx + 1, bk, tgt => by
    simp only [compactPass, List.getElem?_cons_succ]
    exact getElem?_compactPass_branch_iff rest idx bk tgt
  | .inst _ true :: rest, 0, _, _ => by simp [compactPass]
  | .inst _ true :: rest, idx + 1, bk, tgt => by
    simp only [compactPass, List.getElem?_cons_succ]
    exact getElem?_compactPass_branch_iff rest idx bk tgt
  | .label _ :: rest, 0, _, _ => by simp [compactPass]
  | .label _ :: rest, idx + 1, bk, tgt => by
    simp only [compactPass, List.getElem?_cons_succ]
    exact getElem?_compactPass_branch_iff rest idx bk tgt
  | .branch _ _ :: rest, 0, _, _ => by simp [compactPass]
  | .branch _ _ :: rest, idx + 1, bk, tgt => by
    simp only [compactPass, List.getElem?_cons_succ]
    exact getElem?_compactPass_branch_iff rest idx bk tgt
  | .ret :: rest, 0, _, _ => by simp [compactPass]
  | .ret :: rest, idx + 1, bk, tgt => by
    simp only [compactPass, List.getElem?_cons_succ]
    exact getElem?_compactPass_branch_iff rest idx bk tgt
  | .callDirect _ :: rest, 0, _, _ => by simp [compactPass]
  | .callDirect _ :: rest, idx + 1, bk, tgt => by
    simp only [compactPass, List.getElem?_cons_succ]
    exact getElem?_compactPass_branch_iff rest idx bk tgt

/-- `compactPass` commutes with `List.drop`. -/
theorem drop_compactPass :
    ∀ (items : List MachItem) (k : Nat),
      (compactPass items).drop k = compactPass (items.drop k)
  | [], _ => by simp [compactPass]
  | _, 0 => rfl
  | .inst _ false :: rest, k + 1 => by
    simp only [compactPass, List.drop_succ_cons]
    exact drop_compactPass rest k
  | .inst _ true :: rest, k + 1 => by
    simp only [compactPass, List.drop_succ_cons]
    exact drop_compactPass rest k
  | .label _ :: rest, k + 1 => by
    simp only [compactPass, List.drop_succ_cons]
    exact drop_compactPass rest k
  | .branch _ _ :: rest, k + 1 => by
    simp only [compactPass, List.drop_succ_cons]
    exact drop_compactPass rest k
  | .ret :: rest, k + 1 => by
    simp only [compactPass, List.drop_succ_cons]
    exact drop_compactPass rest k
  | .callDirect _ :: rest, k + 1 => by
    simp only [compactPass, List.drop_succ_cons]
    exact drop_compactPass rest k

/-- **Lemma 6.1 (Phase 1 Monotone Span Contraction):**
    For any `cfg`, `pos`, and `n`, compacting `items` via `compactPass` never increases
    any byte span `spanBytesAux`. -/
theorem spanBytesAux_compactPass_le :
    ∀ (items : List MachItem) (cfg : WidthCfg) (pos n : Nat),
      spanBytesAux (compactPass items) cfg pos n ≤ spanBytesAux items cfg pos n
  | [], _, _, _ => Nat.le_refl 0
  | x :: xs, _, _, 0 => by
    cases compactPass (x :: xs) <;> exact Nat.le_refl 0
  | .inst i false :: rest, cfg, pos, n + 1 => by
    simp only [compactPass, spanBytesAux, machItemLen]
    have h1 := instByteLen_compactOneInst_le i (flagsDeadInTail rest)
    have h2 := spanBytesAux_compactPass_le rest cfg (pos + 1) n
    omega
  | .inst _ true :: rest, cfg, pos, n + 1 => by
    simp only [compactPass, spanBytesAux]
    have h2 := spanBytesAux_compactPass_le rest cfg (pos + 1) n
    omega
  | .label _ :: rest, cfg, pos, n + 1 => by
    simp only [compactPass, spanBytesAux]
    have h2 := spanBytesAux_compactPass_le rest cfg (pos + 1) n
    omega
  | .branch _ _ :: rest, cfg, pos, n + 1 => by
    simp only [compactPass, spanBytesAux]
    have h2 := spanBytesAux_compactPass_le rest cfg (pos + 1) n
    omega
  | .ret :: rest, cfg, pos, n + 1 => by
    simp only [compactPass, spanBytesAux]
    have h2 := spanBytesAux_compactPass_le rest cfg (pos + 1) n
    omega
  | .callDirect _ :: rest, cfg, pos, n + 1 => by
    simp only [compactPass, spanBytesAux]
    have h2 := spanBytesAux_compactPass_le rest cfg (pos + 1) n
    omega

theorem offsetAt_diff_compactPass_le (items : List MachItem) (cfg : WidthCfg) {i j : Nat}
    (hij : i ≤ j) :
    offsetAt (compactPass items) cfg j - offsetAt (compactPass items) cfg i ≤
      offsetAt items cfg j - offsetAt items cfg i := by
  have hj : j = i + (j - i) := by omega
  unfold offsetAt
  rw [hj, spanBytesAux_add, spanBytesAux_add, drop_compactPass]
  have hspan := spanBytesAux_compactPass_le (items.drop i) cfg (0 + i) (j - i)
  omega

/-- **Theorem 6.2 (Cross-Phase Displacement Contraction — Phase 1 Preserves & Unlocks `rel8`):**
    Compacting instructions via `compactPass` monotonically pulls every branch displacement
    closer to `0`, so every `rel8`-eligible branch before Phase 1 remains `rel8`-eligible
    after Phase 1 (and newly-shortened blocks can unlock additional `rel8` branches). -/
theorem fitsRel8_preserved_by_compactPass (items : List MachItem) (cfg : WidthCfg)
    (bi ti : Nat) (hfit : fitsRel8 (branchDisp items cfg bi ti) = true) :
    fitsRel8 (branchDisp (compactPass items) cfg bi ti) = true := by
  rw [fitsRel8_iff] at hfit ⊢
  unfold branchDisp at hfit ⊢
  by_cases hfwd : bi + 1 ≤ ti
  · have h1 := offsetAt_mono_idx items cfg hfwd
    have h2 := offsetAt_mono_idx (compactPass items) cfg hfwd
    have hd := offsetAt_diff_compactPass_le items cfg hfwd
    omega
  · have hbwd : ti ≤ bi + 1 := by omega
    have h1 := offsetAt_mono_idx items cfg hbwd
    have h2 := offsetAt_mono_idx (compactPass items) cfg hbwd
    have hd := offsetAt_diff_compactPass_le items cfg hbwd
    omega

theorem fitsRel32_preserved_by_compactPass (items : List MachItem) (cfg : WidthCfg)
    (bi ti : Nat) (hfit : fitsRel32 (branchDisp items cfg bi ti) = true) :
    fitsRel32 (branchDisp (compactPass items) cfg bi ti) = true := by
  rw [fitsRel32_iff] at hfit ⊢
  unfold branchDisp at hfit ⊢
  by_cases hfwd : bi + 1 ≤ ti
  · have h1 := offsetAt_mono_idx items cfg hfwd
    have h2 := offsetAt_mono_idx (compactPass items) cfg hfwd
    have hd := offsetAt_diff_compactPass_le items cfg hfwd
    omega
  · have hbwd : ti ≤ bi + 1 := by omega
    have h1 := offsetAt_mono_idx items cfg hbwd
    have h2 := offsetAt_mono_idx (compactPass items) cfg hbwd
    have hd := offsetAt_diff_compactPass_le items cfg hbwd
    omega

/-- **Theorem 6.3 (Cross-Phase Lattice Synergy):**
    Every branch relaxed to `.rel8` on the original program is ALSO relaxed to `.rel8`
    on the compacted program (`ShrinkLe (relaxProg items) (relaxProg (compactPass items))`). -/
theorem relaxStep_compactPass_ge (items : List MachItem) {c1 c2 : WidthCfg}
    (hle : ShrinkLe c1 c2) :
    ShrinkLe (relaxStep items c1) (relaxStep (compactPass items) c2) := by
  intro idx h8
  simp only [relaxStep] at h8 ⊢
  cases hget : items[idx]? with
  | none =>
    have hge : items.length ≤ idx := by
      by_cases hlt : idx < items.length
      · have := List.getElem?_eq_getElem hlt; rw [hget] at this; cases this
      · exact Nat.le_of_not_lt hlt
    have hget' : (compactPass items)[idx]? = none := by
      rw [List.getElem?_eq_none]; rw [compactPass_length]; exact hge
    rw [hget] at h8
    rw [hget']
    exact hle idx h8
  | some it =>
    rw [hget] at h8
    cases it with
    | branch bk tgt =>
      have hget' : (compactPass items)[idx]? = some (.branch bk tgt) :=
        (getElem?_compactPass_branch_iff items idx bk tgt).mpr hget
      rw [hget']
      cases hc1 : c1 idx with
      | rel8 =>
        have hc2 := hle idx hc1
        simp [hc2]
      | rel32 =>
        simp only [hc1] at h8
        cases hc2 : c2 idx with
        | rel8 => rfl
        | rel32 =>
          simp only [branchDispOf, findLabelIdx?_compactPass] at h8 ⊢
          cases hlbl : findLabelIdx? items tgt with
          | none => simp [hlbl] at h8
          | some ti =>
            simp only [hlbl, Option.map_some] at h8 ⊢
            split at h8
            · rename_i hfit1
              have hfit2 := fitsRel8_preserved_under_shrink items idx ti hle hfit1
              have hfit3 := fitsRel8_preserved_by_compactPass items c2 idx ti hfit2
              simp [hfit3]
            · cases h8
    | _ =>
      cases hget' : (compactPass items)[idx]? with
      | none => exact hle idx h8
      | some it' =>
        cases it' with
        | branch bk' tgt' =>
          have hcontra := (getElem?_compactPass_branch_iff items idx bk' tgt').mp hget'
          rw [hget] at hcontra; cases hcontra
        | _ => exact hle idx h8

theorem relaxProg_compactPass_ge (items : List MachItem) :
    ShrinkLe (relaxProg items) (relaxProg (compactPass items)) := by
  unfold relaxProg
  rw [numBranches_compactPass]
  have hiter : ∀ k (c1 c2 : WidthCfg), ShrinkLe c1 c2 →
      ShrinkLe (relaxIter items k c1) (relaxIter (compactPass items) k c2) := by
    intro k
    induction k with
    | zero => intro _ _ h; exact h
    | succ k' ih =>
      intro c1 c2 h
      exact ih _ _ (relaxStep_compactPass_ge items h)
  exact hiter (numBranches items) initCfg initCfg (ShrinkLe.refl initCfg)

/-- **Theorem 6.4 (Monotone Code-Size Reduction Across Both Phases):**
    `totalSize (compactPass items) (relaxProg (compactPass items)) ≤ totalSize items (relaxProg items) ≤ totalSize items initCfg`. -/
theorem compileCompactAndRelax_size_le (items : List MachItem) :
    let (c, cfg) := compileCompactAndRelax items
    totalSize c cfg ≤ totalSize items (relaxProg items) ∧
    totalSize items (relaxProg items) ≤ totalSize items initCfg := by
  dsimp only [compileCompactAndRelax]
  constructor
  · have hle := relaxProg_compactPass_ge items
    have h1 : totalSize (compactPass items) (relaxProg (compactPass items)) ≤
              totalSize (compactPass items) (relaxProg items) :=
      totalSize_mono_shrink (compactPass items) hle
    have h2 : totalSize (compactPass items) (relaxProg items) ≤
              totalSize items (relaxProg items) := by
      unfold totalSize offsetAt
      rw [compactPass_length]
      exact spanBytesAux_compactPass_le items (relaxProg items) 0 items.length
    exact Nat.le_trans h1 h2
  · exact relaxProg_totalSize_le_init items

/-- **Theorem 6.5 (Master End-to-End Soundness Theorem — `x64_compact_zero_short_branch_pipeline_sound`):**
    For any machine-block item stream `items` whose initial `rel32` layout has all branches
    within `rel32` range (`AllLongValid items initCfg`), running the coupled pipeline
    `compileCompactAndRelax items = (c, cfg)` simultaneously guarantees:
    1. **Exact Semantic Equivalence**: for every initial `MachState`, `execItems c st = execItems items st`
       (identical GPRs, memory, branch decisions, and return/call outcomes).
    2. **Exact Short-Branch Validity**: every `.rel8` branch in `(c, cfg)` fits in `[-128, 127]`.
    3. **Fixpoint Optimality**: no `.rel32` branch in `(c, cfg)` can be shrunk further to `.rel8`.
    4. **Exact Byte-Level Branch Target Decoding**: for every branch `bk tgt` at index `bi` in `c`,
       emitting `emitBranchBytes bk (cfg bi) disp` at `offsetAt c cfg bi` decodes back to the
       exact byte offset `offsetAt c cfg ti` of label `tgt`.
    5. **Monotone Code-Size Reduction**: `totalSize c cfg ≤ totalSize items (relaxProg items) ≤ totalSize items initCfg`. -/
theorem x64_compact_zero_short_branch_pipeline_sound (items : List MachItem)
    (hlongInit : AllLongValid items initCfg) :
    let res := compileCompactAndRelax items
    let c   := res.1
    let cfg := res.2
    (∀ st : MachState, execItems c st = execItems items st) ∧
    AllShortValid c cfg ∧
    (∀ idx < c.length, relaxStep c cfg idx = cfg idx) ∧
    (∀ bi bk tgt, c[bi]? = some (.branch bk tgt) →
      ∃ ti, findLabelIdx? c tgt = some ti ∧
        decodeBranchTarget (offsetAt c cfg bi)
          (emitBranchBytes bk (cfg bi) (branchDisp c cfg bi ti)) =
          some (bk, (offsetAt c cfg ti : Int))) ∧
    totalSize c cfg ≤ totalSize items (relaxProg items) ∧
    totalSize items (relaxProg items) ≤ totalSize items initCfg := by
  dsimp only [compileCompactAndRelax]
  have hlongCompactInit : AllLongValid (compactPass items) initCfg := by
    intro idx bk tgt hget _
    have hget0 := (getElem?_compactPass_branch_iff items idx bk tgt).mp hget
    rcases hlongInit idx bk tgt hget0 rfl with ⟨ti, hlbl, hfit⟩
    exact ⟨ti, by rw [findLabelIdx?_compactPass]; exact hlbl,
           fitsRel32_preserved_by_compactPass items initCfg idx ti hfit⟩
  have hshort := relaxProg_allShortValid (compactPass items)
  have hlong  := relaxProg_allLongValid (compactPass items) hlongCompactInit
  have hsize  := compileCompactAndRelax_size_le items
  refine ⟨execItems_compactPass_sound items, hshort, relaxProg_is_fixpoint (compactPass items), ?_,
          hsize.1, hsize.2⟩
  intro bi bk tgt hget
  cases hw : relaxProg (compactPass items) bi with
  | rel8 =>
    rcases hshort bi bk tgt hget hw with ⟨ti, hlbl, hfit⟩
    exact ⟨ti, hlbl, emitted_branch_target_exact_short (compactPass items) _ bi ti bk tgt hget hw hfit⟩
  | rel32 =>
    rcases hlong bi bk tgt hget hw with ⟨ti, hlbl, hfit⟩
    exact ⟨ti, hlbl, emitted_branch_target_exact_long (compactPass items) _ bi ti bk tgt hget hw hfit⟩

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexamples (Fail-Closed Necessity)
    ============================================================================ -/

/-- **Negative Control 1 (`xor r32, r32` clobbers live `RFLAGS` and flips `je`):**
    Replacing `movabs rax, 0` with `xor eax, eax` immediately before `je L1` when `ZF = false`
    flips the branch from fallthrough to taken! -/
theorem neg_ctrl_1_xor32_clobbers_live_flags_breaks_jcc :
    let st : MachState := { regs := fun _ => 42, flags := RFlags.zero, mem := fun _ => 0 }
    let orig : List MachItem := [.inst (.movabs64 .rax 0), .branch (.jcc .e) 1]
    let bad  : List MachItem := [.inst (.xor32Self .rax),  .branch (.jcc .e) 1]
    flagsDeadInTail [.branch (.jcc .e) 1] = false ∧
    (match execItems orig st with | .fallthrough _ => true | _ => false) = true ∧
    (match execItems bad  st with | .jumped 1 _    => true | _ => false) = true := by
  decide

/-- **Negative Control 2 (`xor r32, r32` before `cmove` corrupts selected value):**
    When `ZF = false`, `movabs rcx, 0; cmove rax, rdx` leaves `rax` untouched;
    unsoundly rewriting to `xor ecx, ecx` sets `ZF = true` and overwrites `rax`! -/
theorem neg_ctrl_2_xor32_before_cmov_breaks_result :
    let rf : RegFile := fun r => if r = .rax then 100 else if r = .rdx then 999 else 0
    let st : MachState := { regs := rf, flags := RFlags.zero, mem := fun _ => 0 }
    let orig : List MachItem := [.inst (.movabs64 .rcx 0), .inst (.cmovCC .e .rax .rdx)]
    let bad  : List MachItem := [.inst (.xor32Self .rcx),  .inst (.cmovCC .e .rax .rdx)]
    flagsDeadInTail [.inst (.cmovCC .e .rax .rdx)] = false ∧
    (match execItems orig st with | .fallthrough s => s.regs .rax | _ => 0) = 100 ∧
    (match execItems bad  st with | .fallthrough s => s.regs .rax | _ => 0) = 999 := by
  decide

/-- **Negative Control 3 (Label blocks dead-flag propagation — fail-closed):**
    Even if a flag-killing `cmp` follows a `.label`, `flagsDeadInTail` MUST return `false`
    because a branch target could observe or split control flow at the label boundary. -/
theorem neg_ctrl_3_label_blocks_flagsDeadInTail :
    let tail : List MachItem := [.label 0, .inst (.cmpRR .rax .rcx)]
    flagsDeadInTail tail = false ∧
    compactPass (.inst (.movabs64 .rax 0) :: tail) =
      .inst (.movRI32Zext .rax 0) :: tail := by
  decide

/-- **Negative Control 4 (`imm = -1` fails `mov r32, imm32` zero-extension):**
    `mov eax, 0xFFFFFFFF` produces `0x00000000FFFFFFFF ≠ 0xFFFFFFFFFFFFFFFF = (-1 : Int64)`. -/
theorem neg_ctrl_4_neg_one_fails_movRI32Zext :
    let imm : Int64 := -1
    fitsU32Bool imm = false ∧
    zeroExt32 (truncU32 imm) ≠ imm.toUInt64 ∧
    zeroExt32 (truncU32 imm) = 0x00000000FFFFFFFF ∧
    imm.toUInt64 = 0xFFFFFFFFFFFFFFFF := by
  decide

/-- **Negative Control 5 (`imm = -0x80000000` fails `mov r32, imm32` zero-extension):**
    Zero-extension produces `+2147483648`, whereas `Int64` `-2147483648` is `0xFFFFFFFF80000000`. -/
theorem neg_ctrl_5_i32_min_fails_movRI32Zext :
    let imm : Int64 := -0x80000000
    fitsU32Bool imm = false ∧
    fitsI32Bool imm = true ∧
    zeroExt32 (truncU32 imm) ≠ imm.toUInt64 ∧
    signExt32 (truncI32 imm) = imm.toUInt64 := by
  decide

/-- **Negative Control 6 (`imm = 0x80000000` fails sign-extending `mov r64, imm32`):**
    Sign-extending `C7 /0` turns `0x80000000` into `0xFFFFFFFF80000000`, whereas
    zero-extending `mov r32, imm32` produces the exact `0x0000000080000000`. -/
theorem neg_ctrl_6_u32_high_bit_fails_movRI32Sext :
    let imm : Int64 := 0x80000000
    fitsU32Bool imm = true ∧
    fitsI32Bool imm = false ∧
    signExt32 (truncI32 imm) ≠ imm.toUInt64 ∧
    zeroExt32 (truncU32 imm) = imm.toUInt64 := by
  decide

/-- **Negative Control 7 (`imm = 0x100000000` truncates to `0` in `mov r32, imm32`):**
    Any immediate `≥ 2^32` loses bit 32+ under `mov r32, imm32` and MUST fall back to `movabs`. -/
theorem neg_ctrl_7_above_u32_truncates_in_movRI32Zext :
    let imm : Int64 := 0x100000000
    fitsU32Bool imm = false ∧
    fitsI32Bool imm = false ∧
    zeroExt32 (truncU32 imm) = 0 ∧
    zeroExt32 (truncU32 imm) ≠ imm.toUInt64 ∧
    lowerConstPreserveFlags .rax imm = .movabs64 .rax imm := by
  decide

/-- **Negative Control 8 (Naive 32-bit write without implicit zero-extension fails):**
    If upper 32 bits of `rax` are dirty (`0xDEADBEEF00000000`), `writeReg32PreserveHi`
    produces `0xDEADBEEF00000007 ≠ 7`, proving x86-64's implicit zero-extension rule is essential. -/
theorem neg_ctrl_8_naive_32bit_preserve_hi_fails :
    let rf : RegFile := fun _ => 0xDEADBEEF00000000
    writeReg32PreserveHi rf .rax 7 .rax = 0xDEADBEEF00000007 ∧
    writeReg32ZeroExt    rf .rax 7 .rax = 7 ∧
    writeReg32PreserveHi rf .rax 7 .rax ≠ writeReg32ZeroExt rf .rax 7 .rax := by
  decide

/-- **Negative Control 9 (Forcing `rel8` at `disp = 128` wraps to `-128`, corrupting target by -256B):** -/
theorem neg_ctrl_9_force_rel8_disp128_corrupts_target :
    fitsRel8 128 = false ∧
    decodeRel8 (encodeRel8 128) = -128 ∧
    decodeRel8 (encodeRel8 128) ≠ 128 := by
  decide

/-- **Negative Control 10 (Forcing `rel8` at `disp = -129` wraps to `+127`, corrupting target by +256B):** -/
theorem neg_ctrl_10_force_rel8_dispNeg129_corrupts_target :
    fitsRel8 (-129) = false ∧
    decodeRel8 (encodeRel8 (-129)) = 127 ∧
    decodeRel8 (encodeRel8 (-129)) ≠ -129 := by
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses (`decide` only)
    ============================================================================ -/

/-- **Witness 1 (Exhaustive 16-GPR `xor r32, r32` & `mov r32, imm32` Byte Codec Round-Trip):** -/
theorem witness_1_all_16_gprs_const_encode_decode :
    allGprs.all (fun r =>
      (encodeConstInst (.xor32Self r)).bind decodeConstInst == some (.xor32Self r) &&
      (encodeConstInst (.movRI32Zext r 0x12345678)).bind decodeConstInst ==
        some (.movRI32Zext r 0x12345678) &&
      (encodeConstInst (.movRI32Sext r (-42))).bind decodeConstInst ==
        some (.movRI32Sext r (-42)) &&
      (encodeConstInst (.movabs64 r 0x0102030405060708)).bind decodeConstInst ==
        some (.movabs64 r 0x0102030405060708)) = true := by
  decide

/-- **Witness 2 (Exact Constant Lowering Boundary Table):**
    Checks all critical signed/unsigned 32-bit boundaries: `0`, `1`, `0x7FFFFFFF`,
    `0x80000000`, `0xFFFFFFFF`, `0x100000000`, `-1`, `-0x80000000`, `-0x80000001`. -/
theorem witness_2_const_boundary_lowering :
    lowerConstDeadFlags .rax 0 = .xor32Self .rax ∧
    lowerConstPreserveFlags .rax 0 = .movRI32Zext .rax 0 ∧
    lowerConstPreserveFlags .rax 0x7FFFFFFF = .movRI32Zext .rax 0x7FFFFFFF ∧
    lowerConstPreserveFlags .rax 0x80000000 = .movRI32Zext .rax 0x80000000 ∧
    lowerConstPreserveFlags .rax 0xFFFFFFFF = .movRI32Zext .rax 0xFFFFFFFF ∧
    lowerConstPreserveFlags .rax 0x100000000 = .movabs64 .rax 0x100000000 ∧
    lowerConstPreserveFlags .rax (-1) = .movRI32Sext .rax (-1) ∧
    lowerConstPreserveFlags .rax (-0x80000000) = .movRI32Sext .rax (-0x80000000) ∧
    lowerConstPreserveFlags .rax (-0x80000001) = .movabs64 .rax (-0x80000001) := by
  decide

/-- **Witness 3 (Exact Byte Lengths Across Low `rax..rdi` and Extended `r8..r15` GPRs):** -/
theorem witness_3_byte_lengths_low_and_ext :
    instByteLen (.xor32Self .rax) = 2 ∧
    instByteLen (.xor32Self .r8)  = 3 ∧
    instByteLen (.movRI32Zext .rax 1) = 5 ∧
    instByteLen (.movRI32Zext .r15 1) = 6 ∧
    instByteLen (.movRI32Sext .rax (-1)) = 7 ∧
    instByteLen (.movRI32Sext .r15 (-1)) = 7 ∧
    instByteLen (.movabs64 .rax 0x100000000) = 10 ∧
    instByteLen (.movabs64 .r15 0x100000000) = 10 := by
  decide

/-- **Witness 4 (Dead-Flag Zero Compaction Across Transparent Instructions Before `cmp`/`ret`):** -/
theorem witness_4_dead_flag_across_transparent_ops :
    let prog : List MachItem :=
      [ .inst (.movabs64 .rax 0)
      , .inst (.movRR .rcx .rax)
      , .inst (.leaDisp .rdx .rcx 16)
      , .inst (.store64 .rsp .rdx 0)
      , .inst (.cmpRR .rax .rbx)
      , .branch (.jcc .e) 1
      , .label 1
      , .ret ]
    let opt := compactPass prog
    opt[0]? = some (.inst (.xor32Self .rax) false) ∧
    totalSize opt initCfg + 8 = totalSize prog initCfg := by
  decide

/-- **Witness 5 (Live-Flag Preservation: `movabs rax, 0` Before `jcc` Compacts to `mov eax, 0`, NOT `xor`):** -/
theorem witness_5_live_flag_uses_mov_r32_not_xor :
    let prog : List MachItem :=
      [ .inst (.cmpRR .rdi .rsi)
      , .inst (.movabs64 .rax 0)
      , .branch (.jcc .ne) 1
      , .label 1
      , .ret ]
    let opt := compactPass prog
    opt[1]? = some (.inst (.movRI32Zext .rax 0) false) ∧
    totalSize opt initCfg + 5 = totalSize prog initCfg := by
  decide

/-- Compact byte-exact padding helper using 7-byte `lea r10, [r10+0]` + 1-byte `nop`
    (preserves flags and is invariant under `compactPass`, keeping witness lists short). -/
def padBytes (n : Nat) : List MachItem :=
  List.replicate (n / 7) (.inst (.leaDisp .r10 .r10 0)) ++
  List.replicate (n % 7) (.inst .nop)

/-- **Witness 6 (Exact `rel8` Forward Boundary: `disp = 127` Shrinks, `disp = 128` Stays `rel32`):** -/
theorem witness_6_rel8_forward_boundary_127_vs_128 :
    let p127 : List MachItem := [.branch (.jcc .e) 0] ++ padBytes 127 ++ [.label 0, .ret]
    let p128 : List MachItem := [.branch (.jcc .e) 0] ++ padBytes 128 ++ [.label 0, .ret]
    relaxProg p127 0 = .rel8 ∧
    branchDisp p127 (relaxProg p127) 0 20 = 127 ∧
    decodeBranchTarget (offsetAt p127 (relaxProg p127) 0)
      (emitBranchBytes (.jcc .e) .rel8 127) = some (.jcc .e, 129) ∧
    relaxProg p128 0 = .rel32 ∧
    branchDisp p128 (relaxProg p128) 0 21 = 128 := by
  decide

/-- **Witness 7 (Exact `rel8` Backward Boundary: `disp = -128` Shrinks, `disp = -129` Stays `rel32`):**
    Note: for a backward `JMP` of length `L`, `disp = -(pad + L)`.
    With `pad = 123`, initial `rel32` (`L = 5`) has `disp = -128` (fits `rel8`!), then shrinks to `L = 2` (`disp = -125`).
    With `pad = 124`, initial `rel32` (`L = 5`) has `disp = -129` (exceeds `rel8`, stays `rel32`). -/
theorem witness_7_rel8_backward_boundary_neg128_vs_neg129 :
    let p123 : List MachItem := [.label 0] ++ padBytes 123 ++ [.branch .jmp 0]
    let p124 : List MachItem := [.label 0] ++ padBytes 124 ++ [.branch .jmp 0]
    relaxProg p123 22 = .rel8 ∧
    branchDisp p123 (relaxProg p123) 22 0 = -125 ∧
    decodeBranchTarget (offsetAt p123 (relaxProg p123) 22)
      (emitBranchBytes .jmp .rel8 (-125)) = some (.jmp, 0) ∧
    relaxProg p124 23 = .rel32 ∧
    branchDisp p124 (relaxProg p124) 23 0 = -129 := by
  decide

/-- **Witness 8 (Two-Pass Cascading Relaxation):**
    Outer `Jcc` at index 0 spans an inner `Jcc` (6B → 2B, saving 4B) plus 123 bytes of body:
    - Initial (`initCfg`): outer `disp = 6 + 123 = 129` (does NOT fit `rel8` on Pass 1!).
    - Pass 1: inner `Jcc` shrinks `6B → 2B`, outer stays `rel32`.
    - Pass 2: outer `disp = 2 + 123 = 125` (NOW fits `rel8`!) → outer shrinks `6B → 2B`! -/
theorem witness_8_cascading_two_pass_relaxation :
    let prog : List MachItem :=
      [.branch (.jcc .ne) 2, .branch (.jcc .e) 1, .label 1] ++
      padBytes 123 ++
      [.label 2, .ret]
    let pass1 := relaxStep prog initCfg
    let pass2 := relaxStep prog pass1
    branchDisp prog initCfg 0 24 = 129 ∧
    pass1 0 = .rel32 ∧ pass1 1 = .rel8 ∧
    branchDisp prog pass1 0 24 = 125 ∧
    pass2 0 = .rel8 ∧ pass2 1 = .rel8 ∧
    relaxProg prog 0 = .rel8 ∧
    totalSize prog (relaxProg prog) + 8 = totalSize prog initCfg := by
  decide

/-- **Witness 9 (Coupled Cross-Phase Synergy — Compact Zero Unlocks Short `rel8` Branch!):**
    A forward `Jcc` at index 0 spans two dead-flag `movabs r64, 0` (2×10B = 20B) +
    a `cmp` (3B) + 110 bytes of body = `133B` initial displacement (too far for `rel8`!).
    - Without Phase 1 (`relaxProg prog`): `disp = 133 > 127`, so `Jcc` stays `rel32` (6B).
    - With Phase 1 (`compileCompactAndRelax prog`): both `movabs r64, 0` compact to
      `xor r32, r32` (2×2B = 4B, saving 16B!), reducing `disp` from `133` to `117 ≤ 127`!
    - Phase 2 then shrinks `Jcc` from `rel32` (6B) to `rel8` (2B, saving 4B more) —
      **20 bytes saved total** with exact decoded branch target `119`! -/
theorem witness_9_coupled_synergy_compact_zero_unlocks_rel8 :
    let prog : List MachItem :=
      [ .branch (.jcc .l) 1
      , .inst (.movabs64 .rax 0)
      , .inst (.movabs64 .rcx 0)
      , .inst (.cmpRR .rax .rcx) ] ++
      padBytes 110 ++
      [ .label 1, .ret ]
    let res := compileCompactAndRelax prog
    let c   := res.1
    let cfg := res.2
    relaxProg prog 0 = .rel32 ∧
    branchDisp prog (relaxProg prog) 0 24 = 133 ∧
    c[1]? = some (.inst (.xor32Self .rax) false) ∧
    c[2]? = some (.inst (.xor32Self .rcx) false) ∧
    cfg 0 = .rel8 ∧
    branchDisp c cfg 0 24 = 117 ∧
    decodeBranchTarget (offsetAt c cfg 0) (emitBranchBytes (.jcc .l) .rel8 117) =
      some (.jcc .l, (offsetAt c cfg 24 : Int)) ∧
    totalSize c cfg + 20 = totalSize prog initCfg := by
  decide

/-- **Witness 10 (Coupled Cross-Phase Synergy — 32-Bit Zero-Ext Imm Unlocks Short `rel8` Branch!):**
    A forward `JMP` spans two `movabs r64, 0xCAFEBABE` (`0xCAFEBABE ∈ [2^31, 2^32-1]`,
    so `fitsU32` is true while `fitsI32` is false!) + 112 bytes of body = `132B` initial `disp`.
    Phase 1 compacts both `movabs` (20B) → `mov r32, imm32` (10B, saving 10B),
    dropping `disp` to `122 ≤ 127`, unlocking `JMP rel8` (saving 3B more = 13B total)! -/
theorem witness_10_coupled_synergy_zext32_unlocks_rel8 :
    let prog : List MachItem :=
      [ .branch .jmp 1
      , .inst (.movabs64 .rax 0xCAFEBABE)
      , .inst (.movabs64 .rdx 0xDEADBEEF) ] ++
      padBytes 112 ++
      [ .label 1, .ret ]
    let res := compileCompactAndRelax prog
    let c   := res.1
    let cfg := res.2
    relaxProg prog 0 = .rel32 ∧
    c[1]? = some (.inst (.movRI32Zext .rax 0xCAFEBABE) false) ∧
    c[2]? = some (.inst (.movRI32Zext .rdx 0xDEADBEEF) false) ∧
    cfg 0 = .rel8 ∧
    branchDisp c cfg 0 19 = 122 ∧
    decodeBranchTarget (offsetAt c cfg 0) (emitBranchBytes .jmp .rel8 122) =
      some (.jmp, (offsetAt c cfg 19 : Int)) ∧
    totalSize c cfg + 13 = totalSize prog initCfg := by
  decide

/-- **Witness 11 (Pinned Instruction Guard Preserves Exact Bytes):**
    A pinned `movabs rax, 0` (e.g. patchable relocation site) is never rewritten to `xor eax, eax`. -/
theorem witness_11_pinned_instruction_never_compacted :
    let prog : List MachItem := [.inst (.movabs64 .rax 0) true, .ret]
    compactPass prog = prog := by
  decide

/-- **Witness 12 (All 16 Condition Codes Round-Trip Through `Jcc rel8` and `Jcc rel32` Codecs):** -/
theorem witness_12_all_16_condcodes_branch_codec :
    let allCC : List CondCode :=
      [.o, .no, .b, .nb, .e, .ne, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]
    allCC.all (fun cc =>
      decodeBranchTarget 100 (emitBranchBytes (.jcc cc) .rel8 (-20)) == some (.jcc cc, 82) &&
      decodeBranchTarget 100 (emitBranchBytes (.jcc cc) .rel32 1000) == some (.jcc cc, 1106)) = true := by
  decide

end ZedVerify.X64CompactZeroShortBranchSound
