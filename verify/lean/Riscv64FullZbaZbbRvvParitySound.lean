/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  User Req #68/#69 RV64GC / Zba / Zbb / RVV Backend Encoding & Parity Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Riscv64FullZbaZbbRvvParitySound.lean

  Mirrors:
    - `zed/backend/riscv64_full/encode_rv64gc.zed`
    - `zed/backend/riscv64_full/rv64_v11_rvv_zba_zbb.zed`
    - `zed/selfhost/stage1_driver/riscv64_bridge_enc.zed`
    - `zed/selfhost/stage1_driver/riscv64_lp64d_abi.zed`
    - `zed/backend/riscv64_full/elf64_rv64_relocs.zed`
    - `zed/backend/link/elf64_rv64_reloc.zed`

  Standalone zero-trust proof (Lean 4 `Init` only; zero imports, zero sorry/admit,
  zero custom axioms, zero unsafe/opaque/partial/native_decide/noncomputable).

  Pillars proved:
    Part 1 — RV64GC/Zba/Zbb/RVV 32-Bit Instruction Format Encoding Round-Trips & Disjointness
    Part 2 — Sign-Extended 64-Bit Immediate Materialization (`lui`/`addi`/`addiw`/`slli`)
             including `0x80000000`, `INT64_MIN`, `0x0123456789abcdef`, `0x7ffff800`
    Part 3 — LP64D ABI Argument Register & 9+ Stack-Arg Placement Soundness
    Part 4 — Zba (`sh1add`/`sh2add`/`sh3add`) & Zbb (`clz`/`ctz`/`cpop`/`rol`/`ror`)
    Part 5 — `EM_RISCV` (243) Relocation Patch Arithmetic & Fail-Closed Validation
    Part 6 — RVV 1.0 Strip-Mined Ordered Reduction & Opcode Disjointness
    Part 7 — Explicit Fail-Closed Negative Controls
-/

namespace ZedVerify.Riscv64FullZbaZbbRvvParitySound

/-! ============================================================================
    Part 1: RV64GC / Zba / Zbb / RVV 32-Bit Instruction Format Encoding
    ============================================================================ -/

/-- Architectural RV64 register index (`x0`..`x31`). -/
abbrev Reg := Fin 32

/-- 64-bit architectural machine word (`XLEN = 64`). -/
abbrev Word64 := BitVec 64

/-- 32-bit subword and encoded instruction word. -/
abbrev Word32 := BitVec 32

/-- Architectural integer register file. -/
abbrev RegFile := Reg → Word64

/-- Hardwired zero register `x0` and sample architectural registers. -/
def x0 : Reg := ⟨0, by decide⟩
def x1 : Reg := ⟨1, by decide⟩
def x2 : Reg := ⟨2, by decide⟩
def x5 : Reg := ⟨5, by decide⟩
def x10 : Reg := ⟨10, by decide⟩

/-- Architectural register read: `x0` always reads `0#64`. -/
def readReg (rf : RegFile) (r : Reg) : Word64 :=
  if r = x0 then 0#64 else rf r

/-- Architectural register write: writes to `x0` are silently discarded. -/
def writeReg (rf : RegFile) (r : Reg) (v : Word64) : RegFile :=
  if r = x0 then rf else fun r' => if r' = r then v else rf r'

/-- Register-file equivalence on all architectural registers except a dead temporary `t`. -/
def RegEqExcept (t : Reg) (rf1 rf2 : RegFile) : Prop :=
  ∀ r : Reg, r ≠ t → readReg rf1 r = readReg rf2 r

theorem readReg_writeReg_self (rf : RegFile) (r : Reg) (v : Word64) (h : r ≠ x0) :
    readReg (writeReg rf r v) r = v := by
  simp [readReg, writeReg, h]

theorem readReg_writeReg_ne (rf : RegFile) (r r' : Reg) (v : Word64) (h : r' ≠ r) :
    readReg (writeReg rf r v) r' = readReg rf r' := by
  by_cases hx : r = x0
  · simp [writeReg, hx]
  · by_cases hx' : r' = x0
    · simp [readReg, hx']
    · simp [readReg, writeReg, hx, hx', h]

/-- RV64 base opcodes (`bits[6:0]`) mirroring `RV_OPC` in `encode_rv64gc.zed`. -/
def OPC_LOAD    : BitVec 7 := 0x03#7
def OPC_OP_IMM  : BitVec 7 := 0x13#7
def OPC_AUIPC   : BitVec 7 := 0x17#7
def OPC_OP_IMMW : BitVec 7 := 0x1B#7
def OPC_STORE   : BitVec 7 := 0x23#7
def OPC_OP      : BitVec 7 := 0x33#7
def OPC_LUI     : BitVec 7 := 0x37#7
def OPC_OP32    : BitVec 7 := 0x3B#7
def OPC_OP_V    : BitVec 7 := 0x57#7
def OPC_BRANCH  : BitVec 7 := 0x63#7
def OPC_JALR    : BitVec 7 := 0x67#7
def OPC_JAL     : BitVec 7 := 0x6F#7

/-- R-type 32-bit encoder: `f7[31:25] | rs2[24:20] | rs1[19:15] | f3[14:12] | rd[11:7] | opc[6:0]`. -/
def encR (opc : BitVec 7) (rd : BitVec 5) (f3 : BitVec 3)
    (rs1 rs2 : BitVec 5) (f7 : BitVec 7) : Word32 :=
  (opc.zeroExtend 32) |||
  ((rd.zeroExtend 32) <<< 7) |||
  ((f3.zeroExtend 32) <<< 12) |||
  ((rs1.zeroExtend 32) <<< 15) |||
  ((rs2.zeroExtend 32) <<< 20) |||
  ((f7.zeroExtend 32) <<< 25)

/-- I-type 32-bit encoder: `imm12[31:20] | rs1[19:15] | f3[14:12] | rd[11:7] | opc[6:0]`. -/
def encI (opc : BitVec 7) (rd : BitVec 5) (f3 : BitVec 3)
    (rs1 : BitVec 5) (imm12 : BitVec 12) : Word32 :=
  (opc.zeroExtend 32) |||
  ((rd.zeroExtend 32) <<< 7) |||
  ((f3.zeroExtend 32) <<< 12) |||
  ((rs1.zeroExtend 32) <<< 15) |||
  ((imm12.zeroExtend 32) <<< 20)

/-- S-type 32-bit encoder: `imm[11:5]@31:25 | rs2@24:20 | rs1@19:15 | f3@14:12 | imm[4:0]@11:7 | opc@6:0`. -/
def encS (opc : BitVec 7) (f3 : BitVec 3)
    (rs1 rs2 : BitVec 5) (imm12 : BitVec 12) : Word32 :=
  let lo5 : BitVec 5 := imm12.extractLsb' 0 5
  let hi7 : BitVec 7 := imm12.extractLsb' 5 7
  encR opc lo5 f3 rs1 rs2 hi7

/-- U-type 32-bit encoder: `imm20[31:12] | rd[11:7] | opc[6:0]`. -/
def encU (opc : BitVec 7) (rd : BitVec 5) (imm20 : BitVec 20) : Word32 :=
  (opc.zeroExtend 32) |||
  ((rd.zeroExtend 32) <<< 7) |||
  ((imm20.zeroExtend 32) <<< 12)

/-- B-type 32-bit conditional branch encoder (`opc = 0x63`). -/
def encB (f3 : BitVec 3) (rs1 rs2 : BitVec 5) (imm13 : BitVec 13) : Word32 :=
  let b12 : BitVec 1 := imm13.extractLsb' 12 1
  let b11 : BitVec 1 := imm13.extractLsb' 11 1
  let b10_5 : BitVec 6 := imm13.extractLsb' 5 6
  let b4_1 : BitVec 4 := imm13.extractLsb' 1 4
  let lo5 : BitVec 5 := ((b4_1.zeroExtend 5) <<< 1) ||| (b11.zeroExtend 5)
  let hi7 : BitVec 7 := ((b12.zeroExtend 7) <<< 6) ||| (b10_5.zeroExtend 7)
  encR OPC_BRANCH lo5 f3 rs1 rs2 hi7

/-- J-type 32-bit unconditional jump encoder (`jal = 0x6F`). -/
def encJ (rd : BitVec 5) (imm21 : BitVec 21) : Word32 :=
  let b20 : BitVec 1 := imm21.extractLsb' 20 1
  let b10_1 : BitVec 10 := imm21.extractLsb' 1 10
  let b11 : BitVec 1 := imm21.extractLsb' 11 1
  let b19_12 : BitVec 8 := imm21.extractLsb' 12 8
  let imm20 : BitVec 20 :=
    ((b20.zeroExtend 20) <<< 19) |||
    ((b10_1.zeroExtend 20) <<< 9) |||
    ((b11.zeroExtend 20) <<< 8) |||
    (b19_12.zeroExtend 20)
  encU OPC_JAL rd imm20

/-- Instruction bitfield decoders. -/
def decOpc (w : Word32) : BitVec 7 := w.extractLsb' 0 7
def decRd  (w : Word32) : BitVec 5 := w.extractLsb' 7 5
def decF3  (w : Word32) : BitVec 3 := w.extractLsb' 12 3
def decRs1 (w : Word32) : BitVec 5 := w.extractLsb' 15 5
def decRs2 (w : Word32) : BitVec 5 := w.extractLsb' 20 5
def decF7  (w : Word32) : BitVec 7 := w.extractLsb' 25 7

def decImmI (w : Word32) : BitVec 12 := w.extractLsb' 20 12

def decImmS (w : Word32) : BitVec 12 :=
  let lo5 : BitVec 5 := w.extractLsb' 7 5
  let hi7 : BitVec 7 := w.extractLsb' 25 7
  (lo5.zeroExtend 12) ||| ((hi7.zeroExtend 12) <<< 5)

def decImmU (w : Word32) : BitVec 20 := w.extractLsb' 12 20

def decImmB (w : Word32) : BitVec 13 :=
  let b11 : BitVec 1 := w.extractLsb' 7 1
  let b4_1 : BitVec 4 := w.extractLsb' 8 4
  let b10_5 : BitVec 6 := w.extractLsb' 25 6
  let b12 : BitVec 1 := w.extractLsb' 31 1
  ((b4_1.zeroExtend 13) <<< 1) |||
  ((b10_5.zeroExtend 13) <<< 5) |||
  ((b11.zeroExtend 13) <<< 11) |||
  ((b12.zeroExtend 13) <<< 12)

def decImmJ (w : Word32) : BitVec 21 :=
  let b19_12 : BitVec 8 := w.extractLsb' 12 8
  let b11 : BitVec 1 := w.extractLsb' 20 1
  let b10_1 : BitVec 10 := w.extractLsb' 21 10
  let b20 : BitVec 1 := w.extractLsb' 31 1
  ((b10_1.zeroExtend 21) <<< 1) |||
  ((b11.zeroExtend 21) <<< 11) |||
  ((b19_12.zeroExtend 21) <<< 12) |||
  ((b20.zeroExtend 21) <<< 20)

/-- Helper: `BitVec.getLsbD` is `false` at any index `≥ w`. -/
theorem bv_getLsbD_ge {w : Nat} (x : BitVec w) {i : Nat} (h : w ≤ i) :
    x.getLsbD i = false :=
  BitVec.getLsbD_of_ge x i h

/-- Theorem 1: R-type instruction encoding round-trips all 6 architectural fields losslessly. -/
theorem encR_decode_roundtrip (opc : BitVec 7) (rd : BitVec 5) (f3 : BitVec 3)
    (rs1 rs2 : BitVec 5) (f7 : BitVec 7) :
    let w := encR opc rd f3 rs1 rs2 f7
    decOpc w = opc ∧ decRd w = rd ∧ decF3 w = f3 ∧
    decRs1 w = rs1 ∧ decRs2 w = rs2 ∧ decF7 w = f7 := by
  dsimp only [encR, decOpc, decRd, decF3, decRs1, decRs2, decF7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i hi
    simp [show i < 7 by omega, show i < 12 by omega, show i < 15 by omega,
          show i < 20 by omega, show i < 25 by omega, show i < 32 by omega]
  · ext i hi
    simp [show ¬(7 + i < 7) by omega, show 7 + i < 12 by omega,
          show 7 + i < 15 by omega, show 7 + i < 20 by omega, show 7 + i < 25 by omega,
          show 7 + i < 32 by omega, BitVec.getLsbD_eq_getElem hi]
  · ext i hi
    simp [bv_getLsbD_ge opc (show 7 ≤ 12 + i by omega),
          bv_getLsbD_ge rd (show 5 ≤ 12 + i - 7 by omega),
          show ¬(12 + i < 7) by omega, show ¬(12 + i < 12) by omega,
          show 12 + i < 15 by omega, show 12 + i < 20 by omega, show 12 + i < 25 by omega,
          show 12 + i < 32 by omega, BitVec.getLsbD_eq_getElem hi]
  · ext i hi
    simp [bv_getLsbD_ge opc (show 7 ≤ 15 + i by omega),
          bv_getLsbD_ge rd (show 5 ≤ 15 + i - 7 by omega),
          bv_getLsbD_ge f3 (show 3 ≤ 15 + i - 12 by omega),
          show ¬(15 + i < 7) by omega, show ¬(15 + i < 12) by omega,
          show ¬(15 + i < 15) by omega, show 15 + i < 20 by omega, show 15 + i < 25 by omega,
          show 15 + i < 32 by omega, BitVec.getLsbD_eq_getElem hi]
  · ext i hi
    simp [bv_getLsbD_ge opc (show 7 ≤ 20 + i by omega),
          bv_getLsbD_ge rd (show 5 ≤ 20 + i - 7 by omega),
          bv_getLsbD_ge f3 (show 3 ≤ 20 + i - 12 by omega),
          bv_getLsbD_ge rs1 (show 5 ≤ 20 + i - 15 by omega),
          show ¬(20 + i < 7) by omega, show ¬(20 + i < 12) by omega,
          show ¬(20 + i < 15) by omega, show ¬(20 + i < 20) by omega, show 20 + i < 25 by omega,
          show 20 + i < 32 by omega, BitVec.getLsbD_eq_getElem hi]
  · ext i hi
    simp [bv_getLsbD_ge opc (show 7 ≤ 25 + i by omega),
          bv_getLsbD_ge rd (show 5 ≤ 25 + i - 7 by omega),
          bv_getLsbD_ge f3 (show 3 ≤ 25 + i - 12 by omega),
          bv_getLsbD_ge rs1 (show 5 ≤ 25 + i - 15 by omega),
          bv_getLsbD_ge rs2 (show 5 ≤ 25 + i - 20 by omega),
          show ¬(25 + i < 7) by omega, show ¬(25 + i < 12) by omega,
          show ¬(25 + i < 15) by omega, show ¬(25 + i < 20) by omega, show ¬(25 + i < 25) by omega,
          show 25 + i < 32 by omega, BitVec.getLsbD_eq_getElem hi]

/-- Theorem 2: I-type instruction encoding round-trips all 5 architectural fields losslessly. -/
theorem encI_decode_roundtrip (opc : BitVec 7) (rd : BitVec 5) (f3 : BitVec 3)
    (rs1 : BitVec 5) (imm12 : BitVec 12) :
    let w := encI opc rd f3 rs1 imm12
    decOpc w = opc ∧ decRd w = rd ∧ decF3 w = f3 ∧
    decRs1 w = rs1 ∧ decImmI w = imm12 := by
  dsimp only [encI, decOpc, decRd, decF3, decRs1, decImmI]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i hi
    simp [show i < 7 by omega, show i < 12 by omega, show i < 15 by omega,
          show i < 20 by omega, show i < 32 by omega]
  · ext i hi
    simp [show ¬(7 + i < 7) by omega, show 7 + i < 12 by omega,
          show 7 + i < 15 by omega, show 7 + i < 20 by omega,
          show 7 + i < 32 by omega, BitVec.getLsbD_eq_getElem hi]
  · ext i hi
    simp [bv_getLsbD_ge opc (show 7 ≤ 12 + i by omega),
          bv_getLsbD_ge rd (show 5 ≤ 12 + i - 7 by omega),
          show ¬(12 + i < 7) by omega, show ¬(12 + i < 12) by omega,
          show 12 + i < 15 by omega, show 12 + i < 20 by omega,
          show 12 + i < 32 by omega, BitVec.getLsbD_eq_getElem hi]
  · ext i hi
    simp [bv_getLsbD_ge opc (show 7 ≤ 15 + i by omega),
          bv_getLsbD_ge rd (show 5 ≤ 15 + i - 7 by omega),
          bv_getLsbD_ge f3 (show 3 ≤ 15 + i - 12 by omega),
          show ¬(15 + i < 7) by omega, show ¬(15 + i < 12) by omega,
          show ¬(15 + i < 15) by omega, show 15 + i < 20 by omega,
          show 15 + i < 32 by omega, BitVec.getLsbD_eq_getElem hi]
  · ext i hi
    simp [bv_getLsbD_ge opc (show 7 ≤ 20 + i by omega),
          bv_getLsbD_ge rd (show 5 ≤ 20 + i - 7 by omega),
          bv_getLsbD_ge f3 (show 3 ≤ 20 + i - 12 by omega),
          bv_getLsbD_ge rs1 (show 5 ≤ 20 + i - 15 by omega),
          show ¬(20 + i < 7) by omega, show ¬(20 + i < 12) by omega,
          show ¬(20 + i < 15) by omega, show ¬(20 + i < 20) by omega,
          show 20 + i < 32 by omega, BitVec.getLsbD_eq_getElem hi]

/-- Theorem 3: U-type instruction encoding round-trips `opc`, `rd`, and `imm20` losslessly. -/
theorem encU_decode_roundtrip (opc : BitVec 7) (rd : BitVec 5) (imm20 : BitVec 20) :
    let w := encU opc rd imm20
    decOpc w = opc ∧ decRd w = rd ∧ decImmU w = imm20 := by
  dsimp only [encU, decOpc, decRd, decImmU]
  refine ⟨?_, ?_, ?_⟩
  · ext i hi
    simp [show i < 7 by omega, show i < 12 by omega, show i < 32 by omega]
  · ext i hi
    simp [show ¬(7 + i < 7) by omega, show 7 + i < 12 by omega,
          show 7 + i < 32 by omega, BitVec.getLsbD_eq_getElem hi]
  · ext i hi
    simp [bv_getLsbD_ge opc (show 7 ≤ 12 + i by omega),
          bv_getLsbD_ge rd (show 5 ≤ 12 + i - 7 by omega),
          show ¬(12 + i < 7) by omega, show ¬(12 + i < 12) by omega,
          show 12 + i < 32 by omega, BitVec.getLsbD_eq_getElem hi]

/-- Theorem 4: S-type instruction encoding round-trips all 5 fields including split `imm12`. -/
theorem encS_decode_roundtrip (opc : BitVec 7) (f3 : BitVec 3)
    (rs1 rs2 : BitVec 5) (imm12 : BitVec 12) :
    let w := encS opc f3 rs1 rs2 imm12
    decOpc w = opc ∧ decF3 w = f3 ∧ decRs1 w = rs1 ∧
    decRs2 w = rs2 ∧ decImmS w = imm12 := by
  have hr := encR_decode_roundtrip opc (imm12.extractLsb' 0 5) f3 rs1 rs2 (imm12.extractLsb' 5 7)
  rcases hr with ⟨hopc, hrd, hf3, hrs1, hrs2, hf7⟩
  refine ⟨hopc, hf3, hrs1, hrs2, ?_⟩
  dsimp only [encS, decImmS]
  change (decRd (encR opc (imm12.extractLsb' 0 5) f3 rs1 rs2 (imm12.extractLsb' 5 7))).zeroExtend 12 |||
         ((decF7 (encR opc (imm12.extractLsb' 0 5) f3 rs1 rs2 (imm12.extractLsb' 5 7))).zeroExtend 12 <<< 5) = imm12
  rw [hrd, hf7]
  ext i hi
  by_cases h5 : i < 5
  · simp [h5, BitVec.getLsbD_eq_getElem hi]
  · simp [h5, bv_getLsbD_ge (imm12.extractLsb' 0 5) (show 5 ≤ i by omega),
          show i - 5 < 7 by omega, show 5 + (i - 5) = i by omega,
          BitVec.getLsbD_eq_getElem hi]

/-- Theorem 5: B-type branch encoding round-trips any 2-byte-aligned 13-bit signed offset. -/
theorem encB_decode_roundtrip (f3 : BitVec 3) (rs1 rs2 : BitVec 5) (imm13 : BitVec 13)
    (heven : imm13.getLsbD 0 = false) :
    decImmB (encB f3 rs1 rs2 imm13) = imm13 := by
  dsimp only [encB, decImmB]
  let lo5 : BitVec 5 := ((imm13.extractLsb' 1 4).zeroExtend 5 <<< 1) ||| (imm13.extractLsb' 11 1).zeroExtend 5
  let hi7 : BitVec 7 := ((imm13.extractLsb' 12 1).zeroExtend 7 <<< 6) ||| (imm13.extractLsb' 5 6).zeroExtend 7
  let w : Word32 := encR OPC_BRANCH lo5 f3 rs1 rs2 hi7
  have hr := encR_decode_roundtrip OPC_BRANCH lo5 f3 rs1 rs2 hi7
  rcases hr with ⟨_, hrd, _, _, _, hf7⟩
  have hlo : ∀ j (hj : j < 5), w[7 + j]'(by omega) = lo5[j] := by
    intro j hj
    have h1 := congrArg (fun v => v[j]'hj) hrd
    simpa [decRd, w, BitVec.getLsbD_eq_getElem (show 7 + j < 32 by omega)] using h1
  have hhi : ∀ j (hj : j < 7), w[25 + j]'(by omega) = hi7[j] := by
    intro j hj
    have h1 := congrArg (fun v => v[j]'hj) hf7
    simpa [decF7, w, BitVec.getLsbD_eq_getElem (show 25 + j < 32 by omega)] using h1
  have hev : imm13[0] = false := by simpa [BitVec.getLsbD_eq_getElem] using heven
  ext i hi
  change ((((w.extractLsb' 8 4).zeroExtend 13 <<< 1) |||
           ((w.extractLsb' 25 6).zeroExtend 13 <<< 5) |||
           ((w.extractLsb' 7 1).zeroExtend 13 <<< 11) |||
           ((w.extractLsb' 31 1).zeroExtend 13 <<< 12)))[i] = imm13[i]
  have hcases : i = 0 ∨ (1 ≤ i ∧ i < 5) ∨ (5 ≤ i ∧ i < 11) ∨ i = 11 ∨ i = 12 := by omega
  rcases hcases with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl
  · simp [hev]
  · have hstep := hlo i (by omega)
    simp [show ¬(i < 1) by omega, show i - 1 < 4 by omega, show i < 5 by omega,
          show i < 11 by omega, show i < 12 by omega, show 8 + (i - 1) = 7 + i by omega,
          BitVec.getLsbD_eq_getElem (show 7 + i < 32 by omega), hstep, lo5,
          bv_getLsbD_ge (imm13.extractLsb' 11 1) (show 1 ≤ i by omega),
          show 1 + (i - 1) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · have hstep := hhi (i - 5) (by omega)
    simp [show ¬(i < 1) by omega, show ¬(i - 1 < 4) by omega, show ¬(i < 5) by omega,
          show i - 5 < 6 by omega, show i < 11 by omega, show i < 12 by omega,
          BitVec.getLsbD_eq_getElem (show 25 + (i - 5) < 32 by omega), hstep, hi7,
          show 5 + (i - 5) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · have hstep := hlo 0 (by omega)
    simp [hstep, lo5]
  · have hstep := hhi 6 (by omega)
    simp [hstep, hi7]

/-- Theorem 6: J-type `jal` encoding round-trips any 2-byte-aligned 21-bit signed offset. -/
theorem encJ_decode_roundtrip (rd : BitVec 5) (imm21 : BitVec 21)
    (heven : imm21.getLsbD 0 = false) :
    decImmJ (encJ rd imm21) = imm21 := by
  dsimp only [encJ, decImmJ]
  let imm20 : BitVec 20 :=
    ((imm21.extractLsb' 20 1).zeroExtend 20 <<< 19) |||
    ((imm21.extractLsb' 1 10).zeroExtend 20 <<< 9) |||
    ((imm21.extractLsb' 11 1).zeroExtend 20 <<< 8) |||
    (imm21.extractLsb' 12 8).zeroExtend 20
  let w : Word32 := encU OPC_JAL rd imm20
  have hu := encU_decode_roundtrip OPC_JAL rd imm20
  rcases hu with ⟨_, _, himm⟩
  have hbit : ∀ j (hj : j < 20), w[12 + j]'(by omega) = imm20[j] := by
    intro j hj
    have h1 := congrArg (fun v => v[j]'hj) himm
    simpa [decImmU, w, BitVec.getLsbD_eq_getElem (show 12 + j < 32 by omega)] using h1
  have hev : imm21[0] = false := by simpa [BitVec.getLsbD_eq_getElem] using heven
  ext i hi
  change ((((w.extractLsb' 21 10).zeroExtend 21 <<< 1) |||
           ((w.extractLsb' 20 1).zeroExtend 21 <<< 11) |||
           ((w.extractLsb' 12 8).zeroExtend 21 <<< 12) |||
           ((w.extractLsb' 31 1).zeroExtend 21 <<< 20)))[i] = imm21[i]
  have hcases : i = 0 ∨ (1 ≤ i ∧ i < 11) ∨ i = 11 ∨ (12 ≤ i ∧ i < 20) ∨ i = 20 := by omega
  rcases hcases with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl
  · simp [hev]
  · have hstep := hbit (8 + i) (by omega)
    simp [show ¬(i < 1) by omega, show i - 1 < 10 by omega, show i < 11 by omega,
          show i < 12 by omega, show i < 20 by omega, show 21 + (i - 1) = 12 + (8 + i) by omega,
          BitVec.getLsbD_eq_getElem (show 12 + (8 + i) < 32 by omega), hstep, imm20,
          show 8 + i < 19 by omega, show ¬(8 + i < 9) by omega, show 8 + i - 9 < 10 by omega,
          show ¬(8 + i < 8) by omega,
          show 1 + (8 + i - 9) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · have hstep := hbit 8 (by omega)
    simp [hstep, imm20]
  · have hstep : w[i]'(by omega) = imm20[i - 12]'(by omega) := by
      simpa [show 12 + (i - 12) = i by omega] using hbit (i - 12) (by omega)
    simp [show ¬(i < 1) by omega, show ¬(i - 1 < 10) by omega, show ¬(i < 11) by omega,
          show ¬(i - 11 < 1) by omega, show ¬(i < 12) by omega, show i - 12 < 8 by omega,
          show i < 20 by omega, BitVec.getLsbD_eq_getElem (show i < 32 by omega),
          hstep, imm20, show i - 12 < 19 by omega, show i - 12 < 9 by omega,
          show 12 + (i - 12) = i by omega, BitVec.getLsbD_eq_getElem hi]
  · have hstep := hbit 19 (by omega)
    simp [hstep, imm20]

/-- Zba & Zbb instruction encoders mirroring `RV_R64` and `RV_ZBB_U` in `encode_rv64gc.zed`. -/
def encSh1Add (rd rs1 rs2 : BitVec 5) : Word32 := encR OPC_OP rd 0x2#3 rs1 rs2 0x10#7
def encSh2Add (rd rs1 rs2 : BitVec 5) : Word32 := encR OPC_OP rd 0x4#3 rs1 rs2 0x10#7
def encSh3Add (rd rs1 rs2 : BitVec 5) : Word32 := encR OPC_OP rd 0x6#3 rs1 rs2 0x10#7
def encRol    (rd rs1 rs2 : BitVec 5) : Word32 := encR OPC_OP rd 0x1#3 rs1 rs2 0x30#7
def encRor    (rd rs1 rs2 : BitVec 5) : Word32 := encR OPC_OP rd 0x5#3 rs1 rs2 0x30#7
def encClz    (rd rs1 : BitVec 5)     : Word32 := encI OPC_OP_IMM rd 0x1#3 rs1 0x600#12
def encCtz    (rd rs1 : BitVec 5)     : Word32 := encI OPC_OP_IMM rd 0x1#3 rs1 0x601#12
def encCpop   (rd rs1 : BitVec 5)     : Word32 := encI OPC_OP_IMM rd 0x1#3 rs1 0x602#12

/-- Theorem 7: Zba (`sh1add`/`sh2add`/`sh3add`) and Zbb (`rol`/`ror`/`clz`/`ctz`/`cpop`)
    encodings are pairwise disjoint for all register operands. -/
theorem zba_zbb_encodings_disjoint (rd rs1 rs2 rd' rs1' rs2' : BitVec 5) :
    encSh1Add rd rs1 rs2 ≠ encSh2Add rd' rs1' rs2' ∧
    encSh1Add rd rs1 rs2 ≠ encSh3Add rd' rs1' rs2' ∧
    encSh2Add rd rs1 rs2 ≠ encSh3Add rd' rs1' rs2' ∧
    encRol rd rs1 rs2 ≠ encRor rd' rs1' rs2' ∧
    encClz rd rs1 ≠ encCtz rd' rs1' ∧
    encClz rd rs1 ≠ encCpop rd' rs1' ∧
    encCtz rd rs1 ≠ encCpop rd' rs1' ∧
    encSh1Add rd rs1 rs2 ≠ encClz rd' rs1' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg decF3 h
    have ⟨_, _, hf3a, _, _, _⟩ := encR_decode_roundtrip OPC_OP rd 0x2#3 rs1 rs2 0x10#7
    have ⟨_, _, hf3b, _, _, _⟩ := encR_decode_roundtrip OPC_OP rd' 0x4#3 rs1' rs2' 0x10#7
    unfold encSh1Add encSh2Add at h1; rw [hf3a, hf3b] at h1; exact absurd h1 (by decide)
  · intro h
    have h1 := congrArg decF3 h
    have ⟨_, _, hf3a, _, _, _⟩ := encR_decode_roundtrip OPC_OP rd 0x2#3 rs1 rs2 0x10#7
    have ⟨_, _, hf3b, _, _, _⟩ := encR_decode_roundtrip OPC_OP rd' 0x6#3 rs1' rs2' 0x10#7
    unfold encSh1Add encSh3Add at h1; rw [hf3a, hf3b] at h1; exact absurd h1 (by decide)
  · intro h
    have h1 := congrArg decF3 h
    have ⟨_, _, hf3a, _, _, _⟩ := encR_decode_roundtrip OPC_OP rd 0x4#3 rs1 rs2 0x10#7
    have ⟨_, _, hf3b, _, _, _⟩ := encR_decode_roundtrip OPC_OP rd' 0x6#3 rs1' rs2' 0x10#7
    unfold encSh2Add encSh3Add at h1; rw [hf3a, hf3b] at h1; exact absurd h1 (by decide)
  · intro h
    have h1 := congrArg decF3 h
    have ⟨_, _, hf3a, _, _, _⟩ := encR_decode_roundtrip OPC_OP rd 0x1#3 rs1 rs2 0x30#7
    have ⟨_, _, hf3b, _, _, _⟩ := encR_decode_roundtrip OPC_OP rd' 0x5#3 rs1' rs2' 0x30#7
    unfold encRol encRor at h1; rw [hf3a, hf3b] at h1; exact absurd h1 (by decide)
  · intro h
    have h1 := congrArg decImmI h
    have ⟨_, _, _, _, ha⟩ := encI_decode_roundtrip OPC_OP_IMM rd 0x1#3 rs1 0x600#12
    have ⟨_, _, _, _, hb⟩ := encI_decode_roundtrip OPC_OP_IMM rd' 0x1#3 rs1' 0x601#12
    unfold encClz encCtz at h1; rw [ha, hb] at h1; exact absurd h1 (by decide)
  · intro h
    have h1 := congrArg decImmI h
    have ⟨_, _, _, _, ha⟩ := encI_decode_roundtrip OPC_OP_IMM rd 0x1#3 rs1 0x600#12
    have ⟨_, _, _, _, hb⟩ := encI_decode_roundtrip OPC_OP_IMM rd' 0x1#3 rs1' 0x602#12
    unfold encClz encCpop at h1; rw [ha, hb] at h1; exact absurd h1 (by decide)
  · intro h
    have h1 := congrArg decImmI h
    have ⟨_, _, _, _, ha⟩ := encI_decode_roundtrip OPC_OP_IMM rd 0x1#3 rs1 0x601#12
    have ⟨_, _, _, _, hb⟩ := encI_decode_roundtrip OPC_OP_IMM rd' 0x1#3 rs1' 0x602#12
    unfold encCtz encCpop at h1; rw [ha, hb] at h1; exact absurd h1 (by decide)
  · intro h
    have h1 := congrArg decOpc h
    have ⟨ha, _, _, _, _, _⟩ := encR_decode_roundtrip OPC_OP rd 0x2#3 rs1 rs2 0x10#7
    have ⟨hb, _, _, _, _⟩ := encI_decode_roundtrip OPC_OP_IMM rd' 0x1#3 rs1' 0x600#12
    unfold encSh1Add encClz at h1; rw [ha, hb] at h1; exact absurd h1 (by decide)

/-! ============================================================================
    Part 2: Sign-Extended 64-Bit Immediate Materialization (`lui`/`addi`/`addiw`/`slli`)
    ============================================================================ -/

/-- Minimal RV64 immediate-materialization instruction subset mirroring `emit_rv_li`. -/
inductive LiInst where
  | lui   (imm20 : BitVec 20)
  | addi0 (imm12 : BitVec 12)   -- `addi rd, x0, imm12`
  | addi  (imm12 : BitVec 12)   -- `addi rd, rd, imm12`
  | addiw (imm12 : BitVec 12)   -- `addiw rd, rd, imm12`
  | slli  (shamt : Nat)         -- `slli rd, rd, shamt` (0 ≤ shamt < 64)
  deriving DecidableEq, Repr

/-- Exact RV64 architectural semantics of a single `LiInst` updating register `rd`. -/
def stepLi (cur : Word64) : LiInst → Word64
  | .lui imm20   => ((imm20.zeroExtend 32) <<< 12).signExtend 64
  | .addi0 imm12 => imm12.signExtend 64
  | .addi imm12  => cur + imm12.signExtend 64
  | .addiw imm12 => ((cur.truncate 32) + imm12.signExtend 32).signExtend 64
  | .slli shamt  => cur <<< (shamt % 64)

/-- Sequential execution of a `LiInst` list. -/
def execLiSeq (insns : List LiInst) (init : Word64) : Word64 :=
  insns.foldl stepLi init

theorem execLiSeq_append (xs ys : List LiInst) (init : Word64) :
    execLiSeq (xs ++ ys) init = execLiSeq ys (execLiSeq xs init) := by
  simp [execLiSeq, List.foldl_append]

/-- Signed 12-bit split on a 32-bit word: `lo = w[11:0]`, `hi = ((w - sext12(lo)) >>> 12)[19:0]`. -/
def split12_32 (w : Word32) : BitVec 12 × BitVec 20 :=
  let lo : BitVec 12 := w.truncate 12
  let hi : BitVec 20 := ((w - lo.signExtend 32) >>> 12).truncate 20
  (lo, hi)

/-- Signed 12-bit split on a 64-bit word mirroring `split12` in `riscv64_bridge_enc.zed`. -/
def split12_64 (v : Word64) : BitVec 12 × Word64 :=
  let lo : BitVec 12 := v.truncate 12
  let hi : Word64 := (v - lo.signExtend 64).sshiftRight 12
  (lo, hi)

/-- True iff `v : Word64` is the sign-extension of a 32-bit signed integer (`[-2^31, 2^31-1]`). -/
def fitsS32 (v : Word64) : Bool :=
  (v.truncate 32).signExtend 64 == v

/-- 32-bit sign-extended materializer mirroring `emit_li32` in `riscv64_bridge_enc.zed`. -/
def emitLi32 (w : Word32) : List LiInst :=
  let lo12 : BitVec 12 := w.truncate 12
  if lo12.signExtend 32 == w then
    [.addi0 lo12]
  else
    let (lo, hi) := split12_32 w
    if lo == 0#12 then [.lui hi] else [.lui hi, .addiw lo]

/-- Coalescing shift-and-add stage mirroring the 3-step loop in `emit_rv_li`. -/
def emitShiftAdd (sh : Nat) (lo : BitVec 12) : List LiInst × Nat :=
  let ns := sh + 12
  if lo != 0#12 then
    ([.slli ns, .addi lo], 0)
  else
    ([], ns)

/-- Full 64-bit constant materializer mirroring `emit_rv_li` in `riscv64_bridge_enc.zed`. -/
def emitLi64 (v : Word64) : List LiInst :=
  if fitsS32 v then
    emitLi32 (v.truncate 32)
  else
    let (s0, r1) := split12_64 v
    let (s1, r2) := split12_64 r1
    let (s2, r3) := split12_64 r2
    let b0 := emitLi32 (r3.truncate 32)
    let (b1, sh1) := emitShiftAdd 0 s2
    let (b2, sh2) := emitShiftAdd sh1 s1
    let (b3, sh3) := emitShiftAdd sh2 s0
    let b4 := if sh3 > 0 then [.slli sh3] else []
    b0 ++ b1 ++ b2 ++ b3 ++ b4

/-- Key helper: subtracting `sext12(w.truncate 12)` zeroes the lowest 12 bits of any 32-bit word. -/
theorem sub_sext12_32_low12_zero (w : Word32) :
    (w - (w.truncate 12).signExtend 32).truncate 12 = 0#12 := by
  apply BitVec.eq_of_toNat_eq
  have htr : ((w.truncate 12).signExtend 32).truncate 12 = w.truncate 12 := by
    ext i hi
    simp [BitVec.getElem_signExtend, hi, show i < 32 by omega]
  have hs : ((w.setWidth 12).signExtend 32).toNat % 4096 = w.toNat % 4096 := by
    have htn := congrArg BitVec.toNat htr
    simpa [BitVec.truncate, BitVec.toNat_setWidth] using htn
  have hw := w.isLt
  have hse := ((w.setWidth 12).signExtend 32).isLt
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Key helper: `split12_32` reconstructs any 32-bit word exactly via `(hi <<< 12) + sext12(lo)`. -/
theorem split12_32_reconstruct (w : Word32) :
    let lo := (split12_32 w).1
    let hi := (split12_32 w).2
    ((hi.zeroExtend 32) <<< 12) + lo.signExtend 32 = w := by
  dsimp only [split12_32]
  let lo : BitVec 12 := w.truncate 12
  let d : Word32 := w - lo.signExtend 32
  have hdlow : ∀ i (hi : i < 12), d[i]'(by omega) = false := by
    intro i hi
    have h0 := congrArg (fun v => v[i]'hi) (sub_sext12_32_low12_zero w)
    simpa [d, lo, BitVec.getLsbD_eq_getElem (show i < 32 by omega)] using h0
  have hshift : ((d >>> 12).truncate 20).zeroExtend 32 <<< 12 = d := by
    ext i hi
    by_cases h12 : i < 12
    · simp [h12, hdlow i h12]
    · simp [h12, show i - 12 < 20 by omega, show 12 + (i - 12) = i by omega,
            BitVec.getLsbD_eq_getElem hi]
  change (((d >>> 12).truncate 20).zeroExtend 32 <<< 12) + lo.signExtend 32 = w
  rw [hshift]
  exact BitVec.sub_add_cancel w (lo.signExtend 32)

/-- Theorem 8: `emitLi32` materializes `w.signExtend 64` exactly for EVERY 32-bit word `w`. -/
theorem emitLi32_sound (w : Word32) (init : Word64) :
    execLiSeq (emitLi32 w) init = w.signExtend 64 := by
  unfold emitLi32
  by_cases h12 : ((w.truncate 12).signExtend 32 == w) = true
  · simp only [h12, ↓reduceIte, execLiSeq, List.foldl, stepLi]
    have heq : (w.truncate 12).signExtend 32 = w := eq_of_beq h12
    conv => rhs; rw [← heq]
    ext i hi
    by_cases hlt : i < 12
    · simp [BitVec.getElem_signExtend, hlt, show i < 32 by omega]
    · by_cases h32 : i < 32
      · simp [BitVec.getElem_signExtend, hlt, h32]
      · simp [BitVec.getElem_signExtend, hlt, h32, BitVec.msb_signExtend]
  · simp only [h12, Bool.false_eq_true, ↓reduceIte, split12_32]
    by_cases hlo0 : (w.truncate 12 == 0#12) = true
    · simp only [hlo0, ↓reduceIte, execLiSeq, List.foldl, stepLi]
      have hlo : w.truncate 12 = 0#12 := eq_of_beq hlo0
      have hrec := split12_32_reconstruct w
      simp only [split12_32] at hrec
      have hsext0 : (0#12).signExtend 32 = 0#32 := by decide
      rw [hlo, hsext0, BitVec.add_zero] at hrec
      rw [hlo, hsext0, hrec]
    · simp only [hlo0, Bool.false_eq_true, ↓reduceIte, execLiSeq, List.foldl, stepLi]
      have htrunc : BitVec.truncate 32
          (((((w - (w.truncate 12).signExtend 32) >>> 12).truncate 20).zeroExtend 32 <<< 12).signExtend 64) =
          (((w - (w.truncate 12).signExtend 32) >>> 12).truncate 20).zeroExtend 32 <<< 12 := by
        ext i hi
        simp only [BitVec.truncate, BitVec.getElem_setWidth, BitVec.getLsbD_signExtend, hi, show i < 64 by omega, decide_true, Bool.true_and, ↓reduceIte, BitVec.getLsbD_eq_getElem hi]
      rw [htrunc]
      have hrec := split12_32_reconstruct w
      simp only [split12_32] at hrec
      rw [hrec]

/-- Key helper: subtracting `sext12(v.truncate 12)` zeroes the lowest 12 bits of any 64-bit word. -/
theorem sub_sext12_64_low12_zero (v : Word64) :
    (v - (v.truncate 12).signExtend 64).truncate 12 = 0#12 := by
  apply BitVec.eq_of_toNat_eq
  have htr : ((v.truncate 12).signExtend 64).truncate 12 = v.truncate 12 := by
    ext i hi
    simp [BitVec.getElem_signExtend, hi, show i < 64 by omega]
  have hs : ((v.setWidth 12).signExtend 64).toNat % 4096 = v.toNat % 4096 := by
    have htn := congrArg BitVec.toNat htr
    simpa [BitVec.truncate, BitVec.toNat_setWidth] using htn
  have hv := v.isLt
  have hse := ((v.setWidth 12).signExtend 64).isLt
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Theorem 9: `split12_64` reconstructs EVERY 64-bit word `v` via `(hi <<< 12) + sext12(lo)`. -/
theorem split12_64_reconstruct (v : Word64) :
    let lo := (split12_64 v).1
    let hi := (split12_64 v).2
    (hi <<< 12) + lo.signExtend 64 = v := by
  dsimp only [split12_64]
  let lo : BitVec 12 := v.truncate 12
  let d : Word64 := v - lo.signExtend 64
  have hdlow : ∀ i (hi : i < 12), d[i]'(by omega) = false := by
    intro i hi
    have h0 := congrArg (fun x => x[i]'hi) (sub_sext12_64_low12_zero v)
    simpa [d, lo, BitVec.getLsbD_eq_getElem (show i < 64 by omega)] using h0
  have hshift : (d.sshiftRight 12) <<< 12 = d := by
    ext i hi
    by_cases h12 : i < 12
    · simp [h12, hdlow i h12]
    · simp [h12, BitVec.getElem_sshiftRight, show 12 + (i - 12) = i by omega, hi]
  change (d.sshiftRight 12 <<< 12) + lo.signExtend 64 = v
  rw [hshift]
  exact BitVec.sub_add_cancel v (lo.signExtend 64)

/-- Exact signed shrinking bound for `split12_64` after one step. -/
theorem split12_64_abs_shrink (v : Word64) :
    -(2 ^ 51 : Int) ≤ (split12_64 v).2.toInt ∧ (split12_64 v).2.toInt ≤ (2 ^ 51 : Int) - 1 := by
  dsimp only [split12_64]
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have h1 := (v - (v.truncate 12).signExtend 64).le_toInt
  have h2 := (v - (v.truncate 12).signExtend 64).toInt_lt
  omega

/-- Signed shrinking bound for `split12_64` when `|v.toInt| ≤ B ≤ 2^60`. -/
theorem split12_64_toInt_bound (v : Word64) (B : Int) (hB0 : 0 ≤ B) (hBhi : B ≤ (2 ^ 60 : Int))
    (hlo : -B ≤ v.toInt) (hhi : v.toInt ≤ B) :
    -(B / 4096 + 2) ≤ (split12_64 v).2.toInt ∧ (split12_64 v).2.toInt ≤ B / 4096 + 2 := by
  dsimp only [split12_64]
  have hlo_ge : -2048 ≤ ((v.truncate 12).signExtend 64).toInt := by
    rw [BitVec.toInt_signExtend_of_le (by omega)]
    have := (v.truncate 12).le_toInt
    omega
  have hlo_le : ((v.truncate 12).signExtend 64).toInt ≤ 2047 := by
    rw [BitVec.toInt_signExtend_of_le (by omega)]
    have := (v.truncate 12).toInt_lt
    omega
  have hsub : (v - (v.truncate 12).signExtend 64).toInt =
      v.toInt - ((v.truncate 12).signExtend 64).toInt := by
    rw [BitVec.toInt_sub]
    rw [Int.bmod_eq_of_le_mul_two] <;> omega
  rw [BitVec.toInt_sshiftRight, hsub, Int.shiftRight_eq_div_pow]
  omega

/-- After 3 `split12_64` rounds, the top quotient `r3` ALWAYS fits strictly inside signed 32-bit. -/
theorem split12_64_r3_fitsS32 (v : Word64) :
    let r1 := (split12_64 v).2
    let r2 := (split12_64 r1).2
    let r3 := (split12_64 r2).2
    (r3.truncate 32).signExtend 64 = r3 := by
  have hr1 := split12_64_abs_shrink v
  have hr2 := split12_64_toInt_bound (split12_64 v).2 (2 ^ 51) (by omega) (by omega) hr1.1 (by omega)
  have hr3 := split12_64_toInt_bound (split12_64 (split12_64 v).2).2 (2 ^ 39 + 2)
    (by omega) (by omega) (by omega) (by omega)
  have hbound : -(2 ^ 31 : Int) ≤ (split12_64 (split12_64 (split12_64 v).2).2).2.toInt ∧
      (split12_64 (split12_64 (split12_64 v).2).2).2.toInt < (2 ^ 31 : Int) := by omega
  dsimp only
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  change ((split12_64 (split12_64 (split12_64 v).2).2).2.setWidth 32).toInt =
         (split12_64 (split12_64 (split12_64 v).2).2).2.toInt
  rw [BitVec.toInt_setWidth]
  have hdef : (split12_64 (split12_64 (split12_64 v).2).2).2.toInt =
      if 2 * (split12_64 (split12_64 (split12_64 v).2).2).2.toNat < 2 ^ 64 then
        ((split12_64 (split12_64 (split12_64 v).2).2).2.toNat : Int)
      else
        ((split12_64 (split12_64 (split12_64 v).2).2).2.toNat : Int) - 2 ^ 64 := rfl
  have hlt := (split12_64 (split12_64 (split12_64 v).2).2).2.isLt
  rw [hdef] at hbound ⊢
  split at hbound
  · rename_i hpos
    simp only [hpos, ↓reduceIte]
    rw [Int.bmod_eq_of_le_mul_two] <;> omega
  · rename_i hneg
    simp only [hneg, ↓reduceIte]
    have hmod_eq : Int.bmod ((split12_64 (split12_64 (split12_64 v).2).2).2.toNat : Int) (2 ^ 32) =
        Int.bmod (((split12_64 (split12_64 (split12_64 v).2).2).2.toNat : Int) - 2 ^ 64) (2 ^ 32) := by
      have hdiv : ((split12_64 (split12_64 (split12_64 v).2).2).2.toNat : Int) % (2 ^ 32 : Nat) =
                  (((split12_64 (split12_64 (split12_64 v).2).2).2.toNat : Int) - 2 ^ 64) % (2 ^ 32 : Nat) := by omega
      unfold Int.bmod
      rw [hdiv]
    rw [hmod_eq, Int.bmod_eq_of_le_mul_two] <;> omega

/-- Theorem 10: Universal soundness of `emitLi64` — for EVERY 64-bit word `v : BitVec 64`,
    `execLiSeq (emitLi64 v) init = v`. -/
theorem emitLi64_sound (v init : Word64) :
    execLiSeq (emitLi64 v) init = v := by
  unfold emitLi64
  by_cases h32 : fitsS32 v = true
  · simp only [h32, ↓reduceIte]
    have heq : (v.truncate 32).signExtend 64 = v := eq_of_beq h32
    rw [emitLi32_sound, heq]
  · simp only [h32, Bool.false_eq_true, ↓reduceIte, execLiSeq_append]
    let s0 := (split12_64 v).1
    let r1 := (split12_64 v).2
    let s1 := (split12_64 r1).1
    let r2 := (split12_64 r1).2
    let s2 := (split12_64 r2).1
    let r3 := (split12_64 r2).2
    have hr3_fit : (r3.truncate 32).signExtend 64 = r3 := split12_64_r3_fitsS32 v
    have hb0 : execLiSeq (emitLi32 (r3.truncate 32)) init = r3 := by
      rw [emitLi32_sound, hr3_fit]
    have hrec2 : (r3 <<< 12) + s2.signExtend 64 = r2 := split12_64_reconstruct r2
    have hrec1 : (r2 <<< 12) + s1.signExtend 64 = r1 := split12_64_reconstruct r1
    have hrec0 : (r1 <<< 12) + s0.signExtend 64 = v := split12_64_reconstruct v
    have h0s : (0#12).signExtend 64 = 0#64 := by decide
    change execLiSeq (if (emitShiftAdd (emitShiftAdd (emitShiftAdd 0 s2).2 s1).2 s0).2 > 0
                      then [LiInst.slli (emitShiftAdd (emitShiftAdd (emitShiftAdd 0 s2).2 s1).2 s0).2]
                      else [])
      (execLiSeq (emitShiftAdd (emitShiftAdd (emitShiftAdd 0 s2).2 s1).2 s0).1
        (execLiSeq (emitShiftAdd (emitShiftAdd 0 s2).2 s1).1
          (execLiSeq (emitShiftAdd 0 s2).1 (execLiSeq (emitLi32 (r3.truncate 32)) init)))) = v
    rw [hb0]
    have hsh_add : ∀ (x : Word64) (a b : Nat), (x <<< a) <<< b = x <<< (a + b) := by
      intro x a b; exact (BitVec.shiftLeft_add x a b).symm
    unfold emitShiftAdd
    by_cases h2 : s2 = 0#12 <;>
    by_cases h1 : s1 = 0#12 <;>
    by_cases h0 : s0 = 0#12
    · rw [h2] at hrec2; rw [h1] at hrec1; rw [h0] at hrec0
      rw [h0s, BitVec.add_zero] at hrec2 hrec1 hrec0
      simp only [h2, h1, h0, bne_self_eq_false, ↓reduceIte, Bool.false_eq_true, execLiSeq,
                 List.foldl, stepLi, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod, show 36 > 0 by decide]
      rw [← hrec0, ← hrec1, ← hrec2, hsh_add, hsh_add]
    · have hb0' : (s0 != 0#12) = true := by simp [h0]
      rw [h2] at hrec2; rw [h1] at hrec1
      rw [h0s, BitVec.add_zero] at hrec2 hrec1
      simp only [h2, h1, bne_self_eq_false, hb0', ↓reduceIte, Bool.false_eq_true, execLiSeq,
                 List.foldl, stepLi, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod, show ¬(0 > 0) by decide]
      rw [← hrec0, ← hrec1, ← hrec2, hsh_add, hsh_add]
    · have hb1' : (s1 != 0#12) = true := by simp [h1]
      rw [h2] at hrec2; rw [h0] at hrec0
      rw [h0s, BitVec.add_zero] at hrec2 hrec0
      simp only [h2, h0, bne_self_eq_false, hb1', ↓reduceIte, Bool.false_eq_true, execLiSeq,
                 List.foldl, stepLi, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod, show 12 > 0 by decide]
      rw [← hrec0, ← hrec1, ← hrec2, hsh_add]
    · have hb1' : (s1 != 0#12) = true := by simp [h1]
      have hb0' : (s0 != 0#12) = true := by simp [h0]
      rw [h2] at hrec2
      rw [h0s, BitVec.add_zero] at hrec2
      simp only [h2, bne_self_eq_false, hb1', hb0', ↓reduceIte, Bool.false_eq_true, execLiSeq,
                 List.foldl, stepLi, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod, show ¬(0 > 0) by decide]
      rw [← hrec0, ← hrec1, ← hrec2, hsh_add]
    · have hb2' : (s2 != 0#12) = true := by simp [h2]
      rw [h1] at hrec1; rw [h0] at hrec0
      rw [h0s, BitVec.add_zero] at hrec1 hrec0
      simp only [h1, h0, bne_self_eq_false, hb2', ↓reduceIte, Bool.false_eq_true, execLiSeq,
                 List.foldl, stepLi, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod, show 24 > 0 by decide]
      rw [← hrec0, ← hrec1, ← hrec2, hsh_add]
    · have hb2' : (s2 != 0#12) = true := by simp [h2]
      have hb0' : (s0 != 0#12) = true := by simp [h0]
      rw [h1] at hrec1
      rw [h0s, BitVec.add_zero] at hrec1
      simp only [h1, bne_self_eq_false, hb2', hb0', ↓reduceIte, Bool.false_eq_true, execLiSeq,
                 List.foldl, stepLi, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod, show ¬(0 > 0) by decide]
      rw [← hrec0, ← hrec1, ← hrec2, hsh_add]
    · have hb2' : (s2 != 0#12) = true := by simp [h2]
      have hb1' : (s1 != 0#12) = true := by simp [h1]
      rw [h0] at hrec0
      rw [h0s, BitVec.add_zero] at hrec0
      simp only [h0, bne_self_eq_false, hb2', hb1', ↓reduceIte, Bool.false_eq_true, execLiSeq,
                 List.foldl, stepLi, Nat.zero_add, Nat.reduceMod, show 12 > 0 by decide]
      rw [hrec2, hrec1, hrec0]
    · have hb2' : (s2 != 0#12) = true := by simp [h2]
      have hb1' : (s1 != 0#12) = true := by simp [h1]
      have hb0' : (s0 != 0#12) = true := by simp [h0]
      simp only [hb2', hb1', hb0', ↓reduceIte, execLiSeq, List.foldl, stepLi,
                 Nat.zero_add, Nat.reduceMod, show ¬(0 > 0) by decide]
      rw [hrec2, hrec1, hrec0]

/-- Theorem 11: `emitLi64` emits at most 8 instructions for ANY 64-bit immediate. -/
theorem emitLi64_length_le_8 (v : Word64) : (emitLi64 v).length ≤ 8 := by
  have hli32 : ∀ w : Word32, (emitLi32 w).length ≤ 2 := by
    intro w
    unfold emitLi32
    by_cases h12 : ((w.truncate 12).signExtend 32 == w) = true
    · simp [h12]
    · simp only [h12, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : ((split12_32 w).1 == 0#12) = true <;> simp [h0]
  unfold emitLi64
  by_cases h32 : fitsS32 v = true
  · simp only [h32, ↓reduceIte]
    have := hli32 (v.truncate 32); omega
  · simp only [h32, Bool.false_eq_true, ↓reduceIte, List.length_append]
    let s0 := (split12_64 v).1
    let r1 := (split12_64 v).2
    let s1 := (split12_64 r1).1
    let r2 := (split12_64 r1).2
    let s2 := (split12_64 r2).1
    let r3 := (split12_64 r2).2
    have h0 := hli32 (r3.setWidth 32)
    change (emitLi32 (r3.setWidth 32)).length +
           (emitShiftAdd 0 s2).1.length +
           (emitShiftAdd (emitShiftAdd 0 s2).2 s1).1.length +
           (emitShiftAdd (emitShiftAdd (emitShiftAdd 0 s2).2 s1).2 s0).1.length +
           (if (emitShiftAdd (emitShiftAdd (emitShiftAdd 0 s2).2 s1).2 s0).2 > 0
            then [LiInst.slli (emitShiftAdd (emitShiftAdd (emitShiftAdd 0 s2).2 s1).2 s0).2] else []).length ≤ 8
    unfold emitShiftAdd
    by_cases c2 : (s2 != 0#12) = true <;>
    by_cases c1 : (s1 != 0#12) = true <;>
    by_cases c0 : (s0 != 0#12) = true <;>
    simp [c2, c1, c0] <;> omega

/-- Theorem 12: Exact corner-case materialization witnesses (`0x80000000`, `INT64_MIN`,
    `0x0123456789abcdef`, `0x7ffff800`, `-1`). -/
theorem emitLi64_corner_cases :
    execLiSeq (emitLi64 0x0000000080000000#64) 0#64 = 0x0000000080000000#64 ∧
    execLiSeq (emitLi64 0x8000000000000000#64) 0#64 = 0x8000000000000000#64 ∧
    execLiSeq (emitLi64 0x0123456789abcdef#64) 0#64 = 0x0123456789abcdef#64 ∧
    execLiSeq (emitLi64 0x000000007ffff800#64) 0#64 = 0x000000007ffff800#64 ∧
    execLiSeq (emitLi64 0xffffffffffffffff#64) 0#64 = 0xffffffffffffffff#64 :=
  ⟨emitLi64_sound _ 0#64, emitLi64_sound _ 0#64, emitLi64_sound _ 0#64,
   emitLi64_sound _ 0#64, emitLi64_sound _ 0#64⟩

/-! ============================================================================
    Part 3: LP64D ABI Argument Register & 9+ Stack-Arg Placement
    ============================================================================ -/

/-- LP64D ABI constants mirroring `riscv64_lp64d_abi.zed`. -/
def LP64D_ARG_BASE : Nat := 10
def LP64D_ARG_REGS : Nat := 8
def LP64D_SLOT_BYTES : Nat := 8

/-- Argument type class in ZedC RV64 IR (`int64`/pointer vs `f64`). -/
inductive AbiArgTy where
  | int64
  | f64
  deriving DecidableEq, Repr

/-- LP64D argument placement class mirroring `LP64D_LOC`. -/
inductive Lp64dLoc where
  | gpr      (reg : Nat)
  | fpr      (reg : Nat)
  | f64InGpr (reg : Nat)
  | stk      (slot : Nat)
  deriving DecidableEq, Repr

/-- Underlying physical storage location for alias-freedom proofs. -/
inductive PhysLoc where
  | physGpr (reg : Nat)
  | physFpr (reg : Nat)
  | physStk (slot : Nat)
  deriving DecidableEq, Repr

def toPhysLoc : Lp64dLoc → PhysLoc
  | .gpr r      => .physGpr r
  | .fpr r      => .physFpr r
  | .f64InGpr r => .physGpr r
  | .stk s      => .physStk s

/-- Running LP64D allocator state (`gn` GPRs, `fn` FPRs, `sn` stack slots). -/
structure AbiState where
  gn : Nat
  fn : Nat
  sn : Nat
  deriving DecidableEq, Repr

def AbiState.init : AbiState := ⟨0, 0, 0⟩

/-- Single-argument LP64D placement transition. -/
def stepLp64d (st : AbiState) : AbiArgTy → Lp64dLoc × AbiState
  | .f64 =>
      if st.fn < LP64D_ARG_REGS then
        (.fpr (LP64D_ARG_BASE + st.fn), { st with fn := st.fn + 1 })
      else if st.gn < LP64D_ARG_REGS then
        (.f64InGpr (LP64D_ARG_BASE + st.gn), { st with gn := st.gn + 1 })
      else
        (.stk st.sn, { st with sn := st.sn + 1 })
  | .int64 =>
      if st.gn < LP64D_ARG_REGS then
        (.gpr (LP64D_ARG_BASE + st.gn), { st with gn := st.gn + 1 })
      else
        (.stk st.sn, { st with sn := st.sn + 1 })

/-- Structural fold mirroring `plan_lp64d_args`. -/
def planLp64dFrom (st : AbiState) : List AbiArgTy → List Lp64dLoc × AbiState
  | []      => ([], st)
  | k :: ks =>
      let (loc, st1) := stepLp64d st k
      let (locs, st2) := planLp64dFrom st1 ks
      (loc :: locs, st2)

def planLp64d (args : List AbiArgTy) : List Lp64dLoc × AbiState :=
  planLp64dFrom AbiState.init args

/-- Sibling tail-call register-fit predicate mirroring `lp64d_tail_call_ok`. -/
def lp64dTailCallOk (args : List AbiArgTy) : Bool :=
  (planLp64d args).2.sn == 0

/-- 16-byte stack frame alignment mirroring LP64D `sp` alignment. -/
def align16 (n : Nat) : Nat := ((n + 15) / 16) * 16

/-- Theorem 13: `align16` is always 16-byte aligned and never shrinks the frame. -/
theorem align16_sound (n : Nat) : align16 n % 16 = 0 ∧ n ≤ align16 n ∧ align16 n < n + 16 := by
  unfold align16
  omega

/-- Theorem 14: `planLp64dFrom` preserves argument list length. -/
theorem planLp64dFrom_length (st : AbiState) (args : List AbiArgTy) :
    (planLp64dFrom st args).1.length = args.length := by
  induction args generalizing st with
  | nil => simp [planLp64dFrom]
  | cons k ks ih =>
      simp only [planLp64dFrom, List.length_cons]
      exact congrArg Nat.succ (ih (stepLp64d st k).2)

/-- Helper: every placement produced from `st` has its counter ≥ the initial counter in `st`. -/
def locAbove (st : AbiState) : PhysLoc → Prop
  | .physGpr r => LP64D_ARG_BASE + st.gn ≤ r
  | .physFpr r => LP64D_ARG_BASE + st.fn ≤ r
  | .physStk s => st.sn ≤ s

theorem stepLp64d_mono (st : AbiState) (k : AbiArgTy) :
    st.gn ≤ (stepLp64d st k).2.gn ∧ st.fn ≤ (stepLp64d st k).2.fn ∧ st.sn ≤ (stepLp64d st k).2.sn := by
  cases k
  · simp only [stepLp64d]
    split <;> simp
  · simp only [stepLp64d]
    split
    · simp
    · split <;> simp

theorem planLp64dFrom_all_above (st : AbiState) (args : List AbiArgTy) :
    ∀ loc ∈ (planLp64dFrom st args).1, locAbove st (toPhysLoc loc) := by
  induction args generalizing st with
  | nil => simp [planLp64dFrom]
  | cons k ks ih =>
      intro loc hmem
      simp only [planLp64dFrom, List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · cases k
        · simp only [stepLp64d]
          split <;> simp [toPhysLoc, locAbove]
        · simp only [stepLp64d]
          split
          · simp [toPhysLoc, locAbove]
          · split <;> simp [toPhysLoc, locAbove]
      · have hab := ih (stepLp64d st k).2 loc htail
        have hmo := stepLp64d_mono st k
        cases hpl : toPhysLoc loc <;> rw [hpl] at hab <;> simp only [locAbove] at hab ⊢ <;> omega

theorem stepLp64d_not_above_next (st : AbiState) (k : AbiArgTy) :
    ¬ locAbove (stepLp64d st k).2 (toPhysLoc (stepLp64d st k).1) := by
  cases k
  · simp only [stepLp64d]
    split <;> simp [toPhysLoc, locAbove]
  · simp only [stepLp64d]
    split
    · simp [toPhysLoc, locAbove]
    · split <;> simp [toPhysLoc, locAbove]

/-- Theorem 15: LP64D physical locations are strictly pairwise distinct (zero caller/callee aliasing). -/
theorem planLp64dFrom_nodup_phys (st : AbiState) (args : List AbiArgTy) :
    ((planLp64dFrom st args).1.map toPhysLoc).Nodup := by
  induction args generalizing st with
  | nil => simp [planLp64dFrom]
  | cons k ks ih =>
      simp only [planLp64dFrom, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (stepLp64d st k).2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨loc, hloc, heq⟩
      have hab := planLp64dFrom_all_above (stepLp64d st k).2 ks loc hloc
      rw [heq] at hab
      exact stepLp64d_not_above_next st k hab

/-- Theorem 16: Every LP64D register assignment stays strictly inside `a0..a7` / `fa0..fa7` (`10..17`). -/
theorem planLp64dFrom_reg_bounds (st : AbiState) (args : List AbiArgTy)
    (hgn : st.gn ≤ LP64D_ARG_REGS) (hfn : st.fn ≤ LP64D_ARG_REGS) :
    (planLp64dFrom st args).2.gn ≤ LP64D_ARG_REGS ∧
    (planLp64dFrom st args).2.fn ≤ LP64D_ARG_REGS ∧
    ∀ loc ∈ (planLp64dFrom st args).1, match loc with
      | .gpr r | .fpr r | .f64InGpr r => LP64D_ARG_BASE ≤ r ∧ r < LP64D_ARG_BASE + LP64D_ARG_REGS
      | .stk _ => True := by
  induction args generalizing st with
  | nil => simp [planLp64dFrom, hgn, hfn]
  | cons k ks ih =>
      have hnext : (stepLp64d st k).2.gn ≤ LP64D_ARG_REGS ∧ (stepLp64d st k).2.fn ≤ LP64D_ARG_REGS := by
        cases k
        · simp only [stepLp64d]
          split
          · rename_i hlt; simp; omega
          · simp; omega
        · simp only [stepLp64d]
          split
          · rename_i hlt; simp; omega
          · split
            · rename_i hlt; simp; omega
            · simp; omega
      have hloc_ok : match (stepLp64d st k).1 with
          | .gpr r | .fpr r | .f64InGpr r => LP64D_ARG_BASE ≤ r ∧ r < LP64D_ARG_BASE + LP64D_ARG_REGS
          | .stk _ => True := by
        cases k
        · dsimp only [stepLp64d]
          by_cases hlt : st.gn < LP64D_ARG_REGS
          · simp only [hlt, ↓reduceIte]; omega
          · simp only [hlt, ↓reduceIte]
        · dsimp only [stepLp64d]
          by_cases hfnlt : st.fn < LP64D_ARG_REGS
          · simp only [hfnlt, ↓reduceIte]; omega
          · by_cases hgnlt : st.gn < LP64D_ARG_REGS
            · simp only [hfnlt, hgnlt, ↓reduceIte]; omega
            · simp only [hfnlt, hgnlt, ↓reduceIte]
      have htail := ih (stepLp64d st k).2 hnext.1 hnext.2
      simp only [planLp64dFrom]
      refine ⟨htail.1, htail.2.1, ?_⟩
      intro loc hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | ht
      · exact hloc_ok
      · exact htail.2.2 loc ht

/-- Theorem 17: Pure integer `n`-argument placement places `0..7` in `a0..a7` and `8..n-1`
    (9th+ arguments) sequentially on the stack at slots `0, 1, ..., n-9` (bytes `0, 8, ...`). -/
theorem planLp64d_int_n_exact (n : Nat) :
    (planLp64d (List.replicate n .int64)).2.gn = min n 8 ∧
    (planLp64d (List.replicate n .int64)).2.fn = 0 ∧
    (planLp64d (List.replicate n .int64)).2.sn = n - 8 ∧
    ∀ i (hi : i < (planLp64d (List.replicate n .int64)).1.length),
      (planLp64d (List.replicate n .int64)).1[i] = if i < 8 then .gpr (10 + i) else .stk (i - 8) := by
  suffices hgen : ∀ (m k : Nat) (st : AbiState),
      st.gn = min k 8 → st.fn = 0 → st.sn = k - 8 →
        (planLp64dFrom st (List.replicate m .int64)).2.gn = min (k + m) 8 ∧
        (planLp64dFrom st (List.replicate m .int64)).2.fn = 0 ∧
        (planLp64dFrom st (List.replicate m .int64)).2.sn = (k + m) - 8 ∧
        ∀ i (hi : i < (planLp64dFrom st (List.replicate m .int64)).1.length),
          (planLp64dFrom st (List.replicate m .int64)).1[i] =
            if k + i < 8 then .gpr (10 + (k + i)) else .stk ((k + i) - 8) by
    simpa [planLp64d, AbiState.init] using hgen n 0 AbiState.init rfl rfl rfl
  intro m
  induction m with
  | zero =>
      intro k st hgn hfn hsn
      simp [planLp64dFrom, hgn, hfn, hsn]
  | succ m ih =>
      intro k st hgn hfn hsn
      by_cases hk8 : k < 8
      · have hstep : stepLp64d st .int64 = (.gpr (10 + k), { st with gn := k + 1 }) := by
          unfold stepLp64d; simp [LP64D_ARG_BASE, LP64D_ARG_REGS, hgn, show min k 8 = k by omega, hk8]
        have htail := ih (k + 1) { st with gn := k + 1 } (by dsimp only; omega) hfn (by dsimp only; omega)
        simp only [List.replicate_succ, planLp64dFrom, hstep]
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 m] using htail.1,
                htail.2.1,
                by simpa [Nat.add_assoc, Nat.add_comm 1 m] using htail.2.2.1, ?_⟩
        intro i hi
        cases i with
        | zero => simp [hk8]
        | succ j =>
            simp only [List.getElem_cons_succ]
            have := htail.2.2.2 j (by simpa using hi)
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
      · have hstep : stepLp64d st .int64 = (.stk (k - 8), { st with sn := (k - 8) + 1 }) := by
          unfold stepLp64d; simp [LP64D_ARG_REGS, hgn, hsn, show min k 8 = 8 by omega]
        have htail := ih (k + 1) { st with sn := (k - 8) + 1 } (by dsimp only; omega) hfn (by dsimp only; omega)
        simp only [List.replicate_succ, planLp64dFrom, hstep]
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 m] using htail.1,
                htail.2.1,
                by simpa [Nat.add_assoc, Nat.add_comm 1 m] using htail.2.2.1, ?_⟩
        intro i hi
        cases i with
        | zero => simp [hk8]
        | succ j =>
            simp only [List.getElem_cons_succ]
            have := htail.2.2.2 j (by simpa using hi)
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- Abstract LP64D call-boundary storage state (GPRs, FPRs, outgoing/incoming stack slots). -/
abbrev AbiMem := PhysLoc → Word64

/-- Marshals concrete argument words into `AbiMem` according to `locs`. -/
def marshalArgs (m : AbiMem) : List (Lp64dLoc × Word64) → AbiMem
  | [] => m
  | (loc, v) :: rest =>
      let m' : AbiMem := fun p => if p = toPhysLoc loc then v else m p
      marshalArgs m' rest

/-- Theorem 18: Caller-to-callee LP64D argument parity — marshaling any argument list according
    to `planLp64d` and reading each callee parameter from its planned `PhysLoc` recovers every
    argument value bit-for-bit without interference. -/
theorem marshalArgs_readback_parity (m : AbiMem) (pairs : List (Lp64dLoc × Word64))
    (hnodup : (pairs.map (fun p => toPhysLoc p.1)).Nodup) :
    ∀ i (hi : i < pairs.length),
      marshalArgs m pairs (toPhysLoc pairs[i].1) = pairs[i].2 := by
  induction pairs generalizing m with
  | nil => intro i hi; simp at hi
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnotmem, htl_nodup⟩
      intro i hi
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero, marshalArgs]
          have hpres : ∀ (m0 : AbiMem) (xs : List (Lp64dLoc × Word64)),
              toPhysLoc hd.1 ∉ xs.map (fun p => toPhysLoc p.1) →
              marshalArgs m0 xs (toPhysLoc hd.1) = m0 (toPhysLoc hd.1) := by
            intro m0 xs hnm
            induction xs generalizing m0 with
            | nil => rfl
            | cons x xs' ihx =>
                simp only [List.map_cons, List.mem_cons, not_or] at hnm
                simp only [marshalArgs]
                rw [ihx _ hnm.2]
                simp [hnm.1]
          rw [hpres _ tl hnotmem]
          simp
      | succ j =>
          simp only [List.getElem_cons_succ, marshalArgs]
          exact ih _ htl_nodup j (by simpa using hi)

/-- Theorem 19: Concrete 10-argument mixed `(int64, f64)` and 10-argument integer placement witness
    verifying 9th/10th stack slots at `[sp + 0]` and `[sp + 8]`. -/
theorem lp64d_9plus_concrete_witness :
    (planLp64d (List.replicate 10 .int64)).1 =
      [.gpr 10, .gpr 11, .gpr 12, .gpr 13, .gpr 14, .gpr 15, .gpr 16, .gpr 17, .stk 0, .stk 1] ∧
    (planLp64d (List.replicate 10 .f64)).1 =
      [.fpr 10, .fpr 11, .fpr 12, .fpr 13, .fpr 14, .fpr 15, .fpr 16, .fpr 17, .f64InGpr 10, .f64InGpr 11] ∧
    lp64dTailCallOk (List.replicate 8 .int64) = true ∧
    lp64dTailCallOk (List.replicate 9 .int64) = false := by
  decide

/-! ============================================================================
    Part 4: Zba (`sh1add`/`sh2add`/`sh3add`) & Zbb (`clz`/`ctz`/`cpop`/`rol`/`ror`)
    ============================================================================ -/

/-- Zba shift-and-add semantics (`XLEN = 64`). -/
def zbaSh1Add (rs1 rs2 : Word64) : Word64 := (rs1 <<< 1) + rs2
def zbaSh2Add (rs1 rs2 : Word64) : Word64 := (rs1 <<< 2) + rs2
def zbaSh3Add (rs1 rs2 : Word64) : Word64 := (rs1 <<< 3) + rs2

/-- Theorem 20: Zba `sh1add`/`sh2add`/`sh3add` are bit-identical to 64-bit scaled array addressing
    `base + idx * {2, 4, 8}`. -/
theorem zba_scaled_addressing_sound (idx base : Word64) :
    zbaSh1Add idx base = base + idx * 2#64 ∧
    zbaSh2Add idx base = base + idx * 4#64 ∧
    zbaSh3Add idx base = base + idx * 8#64 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold zbaSh1Add
    rw [BitVec.add_comm, BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  · unfold zbaSh2Add
    rw [BitVec.add_comm, BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  · unfold zbaSh3Add
    rw [BitVec.add_comm, BitVec.shiftLeft_eq_mul_twoPow]
    rfl

/-- Theorem 21: Machine-level Zba 2-instruction fusion (`slli t, rs1, 3; add rd, rs2, t` ->
    `sh3add rd, rs1, rs2`) preserves `rd` and all live registers outside dead temporary `t`. -/
theorem zba_fusion_regfile_sound (rf : RegFile) (t rd rs1 rs2 : Reg)
    (ht : t ≠ x0) (ht_rs2 : t ≠ rs2) :
    let rf_orig1 := writeReg rf t (readReg rf rs1 <<< 3)
    let rf_orig2 := writeReg rf_orig1 rd (readReg rf_orig1 rs2 + readReg rf_orig1 t)
    let rf_fused := writeReg rf rd (zbaSh3Add (readReg rf rs1) (readReg rf rs2))
    RegEqExcept t rf_orig2 rf_fused ∧
    (rd ≠ x0 → readReg rf_orig2 rd = readReg rf_fused rd) := by
  have h1 : readReg (writeReg rf t (readReg rf rs1 <<< 3)) rs2 = readReg rf rs2 :=
    readReg_writeReg_ne rf t rs2 _ (Ne.symm ht_rs2)
  have h2 : readReg (writeReg rf t (readReg rf rs1 <<< 3)) t = readReg rf rs1 <<< 3 :=
    readReg_writeReg_self rf t _ ht
  have hval : readReg (writeReg rf t (readReg rf rs1 <<< 3)) rs2 +
      readReg (writeReg rf t (readReg rf rs1 <<< 3)) t =
      zbaSh3Add (readReg rf rs1) (readReg rf rs2) := by
    rw [h1, h2]; unfold zbaSh3Add; exact BitVec.add_comm _ _
  refine ⟨?_, ?_⟩
  · intro r hrt
    by_cases hrd : r = rd
    · subst hrd
      by_cases hrx0 : r = x0
      · subst hrx0; simp [readReg]
      · simp [readReg_writeReg_self _ r _ hrx0, hval]
    · rw [readReg_writeReg_ne _ rd r _ hrd, readReg_writeReg_ne _ rd r _ hrd,
          readReg_writeReg_ne _ t r _ hrt]
  · intro hrd0
    simp [readReg_writeReg_self _ rd _ hrd0, hval]

/-- Total structurally-recursive Zbb `clz` helper scanning from MSB `63` downward. -/
def clzAux (x : Word64) : Nat → Nat
  | 0 => 0
  | n + 1 => if x.getLsbD n then 0 else 1 + clzAux x n

/-- Zbb `clz` (count leading zeros on 64-bit word). -/
def zbbClz (x : Word64) : Nat := clzAux x 64

/-- Total structurally-recursive Zbb `ctz` helper scanning from LSB `i` upward for `rem` bits. -/
def ctzAux (x : Word64) (i : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 => if x.getLsbD i then 0 else 1 + ctzAux x (i + 1) rem

/-- Zbb `ctz` (count trailing zeros on 64-bit word). -/
def zbbCtz (x : Word64) : Nat := ctzAux x 0 64

/-- Total structurally-recursive Zbb `cpop` helper counting set bits in `0..n-1`. -/
def cpopAux (x : Word64) : Nat → Nat
  | 0 => 0
  | n + 1 => (if x.getLsbD n then 1 else 0) + cpopAux x n

/-- Zbb `cpop` (population count on 64-bit word). -/
def zbbCpop (x : Word64) : Nat := cpopAux x 64

theorem clzAux_le (x : Word64) (n : Nat) : clzAux x n ≤ n := by
  induction n with
  | zero => simp [clzAux]
  | succ n ih => unfold clzAux; split <;> omega

theorem ctzAux_le (x : Word64) (i rem : Nat) : ctzAux x i rem ≤ rem := by
  induction rem generalizing i with
  | zero => simp [ctzAux]
  | succ rem ih =>
      unfold ctzAux
      split
      · omega
      · have := ih (i + 1); omega

theorem cpopAux_le (x : Word64) (n : Nat) : cpopAux x n ≤ n := by
  induction n with
  | zero => simp [cpopAux]
  | succ n ih => unfold cpopAux; split <;> omega

/-- Theorem 22: Zbb `clz`, `ctz`, and `cpop` results are always bounded by `64`. -/
theorem zbb_bitcnt_bounds (x : Word64) :
    zbbClz x ≤ 64 ∧ zbbCtz x ≤ 64 ∧ zbbCpop x ≤ 64 :=
  ⟨clzAux_le x 64, ctzAux_le x 0 64, cpopAux_le x 64⟩

/-- Theorem 23: `zbbClz` exact zero-prefix and first-set-bit specification. -/
theorem zbbClz_spec (x : Word64) :
    (∀ k, k < zbbClz x → x.getLsbD (63 - k) = false) ∧
    (zbbClz x < 64 → x.getLsbD (63 - zbbClz x) = true) := by
  suffices h : ∀ n,
      (∀ k, k < clzAux x n → x.getLsbD (n - 1 - k) = false) ∧
      (clzAux x n < n → x.getLsbD (n - 1 - clzAux x n) = true) by
    simpa [zbbClz] using h 64
  intro n
  induction n with
  | zero => simp [clzAux]
  | succ n ih =>
      unfold clzAux
      split
      · rename_i hbit
        refine ⟨by intro k hk; omega, by intro _; simpa using hbit⟩
      · rename_i hbit
        have hfalse : x.getLsbD n = false := by cases h : x.getLsbD n <;> simp_all
        refine ⟨?_, ?_⟩
        · intro k hk
          cases k with
          | zero => simpa using hfalse
          | succ k' =>
              have h1 := ih.1 k' (by omega)
              simpa [show n - (k' + 1) = n - 1 - k' by omega] using h1
        · intro hlt
          have h1 := ih.2 (by omega)
          simpa [show n - (1 + clzAux x n) = n - 1 - clzAux x n by omega] using h1

/-- Theorem 24: `zbbCtz` exact zero-suffix and first-set-bit specification. -/
theorem zbbCtz_spec (x : Word64) :
    (∀ k, k < zbbCtz x → x.getLsbD k = false) ∧
    (zbbCtz x < 64 → x.getLsbD (zbbCtz x) = true) := by
  suffices h : ∀ rem i,
      (∀ k, k < ctzAux x i rem → x.getLsbD (i + k) = false) ∧
      (ctzAux x i rem < rem → x.getLsbD (i + ctzAux x i rem) = true) by
    simpa [zbbCtz] using h 64 0
  intro rem
  induction rem with
  | zero => intro i; simp [ctzAux]
  | succ rem ih =>
      intro i
      unfold ctzAux
      split
      · rename_i hbit
        refine ⟨by intro k hk; omega, by intro _; simpa using hbit⟩
      · rename_i hbit
        have hfalse : x.getLsbD i = false := by cases h : x.getLsbD i <;> simp_all
        refine ⟨?_, ?_⟩
        · intro k hk
          cases k with
          | zero => simpa using hfalse
          | succ k' =>
              have h1 := (ih (i + 1)).1 k' (by omega)
              simpa [show i + (k' + 1) = (i + 1) + k' by omega] using h1
        · intro hlt
          have h1 := (ih (i + 1)).2 (by omega)
          simpa [show i + (1 + ctzAux x (i + 1) rem) = (i + 1) + ctzAux x (i + 1) rem by omega] using h1

/-- Theorem 25: `zbbClz x = 64 ↔ x = 0#64` and `zbbCtz x = 64 ↔ x = 0#64`. -/
theorem zbbClz_ctz_eq_64_iff_zero (x : Word64) :
    (zbbClz x = 64 ↔ x = 0#64) ∧ (zbbCtz x = 64 ↔ x = 0#64) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    ext i hi
    have hspec := (zbbClz_spec x).1 (63 - i) (by omega)
    simpa [BitVec.getLsbD_eq_getElem, hi, show 63 - (63 - i) = i by omega] using hspec
  · intro h; subst h; decide
  · intro h
    ext i hi
    have hspec := (zbbCtz_spec x).1 i (by omega)
    simpa [BitVec.getLsbD_eq_getElem, hi] using hspec
  · intro h; subst h; decide

/-- Theorem 26: For any nonzero 64-bit word, `zbbClz x + zbbCtz x ≤ 63`. -/
theorem zbbClz_add_zbbCtz_le_63 (x : Word64) (hne : x ≠ 0#64) :
    zbbClz x + zbbCtz x ≤ 63 := by
  have hclz_lt : zbbClz x < 64 := by
    have hb := (zbb_bitcnt_bounds x).1
    have hne64 : zbbClz x ≠ 64 := fun heq => hne ((zbbClz_ctz_eq_64_iff_zero x).1.mp heq)
    omega
  have hbit_true := (zbbClz_spec x).2 hclz_lt
  by_cases hle : zbbClz x + zbbCtz x ≤ 63
  · exact hle
  · have hlt : 63 - zbbClz x < zbbCtz x := by omega
    have hbit_false := (zbbCtz_spec x).1 (63 - zbbClz x) hlt
    rw [hbit_true] at hbit_false
    cases hbit_false

/-- Theorem 27: Zbb `cpop` complement duality: `zbbCpop x + zbbCpop (~~~x) = 64`. -/
theorem zbbCpop_complement (x : Word64) :
    zbbCpop x + zbbCpop (~~~x) = 64 := by
  suffices h : ∀ n, n ≤ 64 → cpopAux x n + cpopAux (~~~x) n = n by
    exact h 64 (Nat.le_refl 64)
  intro n hn
  induction n with
  | zero => simp [cpopAux]
  | succ n ih =>
      unfold cpopAux
      have hnot : (~~~x).getLsbD n = !(x.getLsbD n) := by
        simp [show n < 64 by omega]
      rw [hnot]
      have hrec := ih (by omega)
      cases x.getLsbD n <;> simp <;> omega

/-- Theorem 28: `zbbCpop x = 0 ↔ x = 0#64`. -/
theorem zbbCpop_eq_zero_iff (x : Word64) : zbbCpop x = 0 ↔ x = 0#64 := by
  constructor
  · intro h
    suffices hall : ∀ n, cpopAux x n = 0 → ∀ i, i < n → x.getLsbD i = false by
      ext i hi; simpa [BitVec.getLsbD_eq_getElem, hi] using hall 64 h i hi
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
        unfold cpopAux
        intro hsum i hi
        cases hbit : x.getLsbD n
        · by_cases heq : i = n
          · subst heq; exact hbit
          · exact ih (by simpa [hbit] using hsum) i (by omega)
        · simp [hbit] at hsum
  · intro h; subst h; decide

/-- Zbb 64-bit rotate-left and rotate-right semantics. -/
def zbbRol (x r : Word64) : Word64 :=
  let s := r.toNat % 64
  (x <<< s) ||| (x >>> ((64 - s) % 64))

def zbbRor (x r : Word64) : Word64 :=
  let s := r.toNat % 64
  (x >>> s) ||| (x <<< ((64 - s) % 64))

/-- Theorem 29: Exact bit-level semantics of `zbbRol` and `zbbRor`. -/
theorem zbbRol_getLsbD (x r : Word64) (i : Nat) (hi : i < 64) :
    (zbbRol x r).getLsbD i = x.getLsbD ((i + (64 - r.toNat % 64)) % 64) := by
  unfold zbbRol
  have hs : r.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  by_cases hs0 : r.toNat % 64 = 0
  · simp [hs0, hi, Nat.mod_eq_of_lt hi]
  · by_cases hsi : r.toNat % 64 ≤ i
    · have hmod : (i + (64 - r.toNat % 64)) % 64 = i - r.toNat % 64 := by omega
      simp [hi, show ¬(i < r.toNat % 64) by omega,
            show (64 - r.toNat % 64) % 64 = 64 - r.toNat % 64 by omega,
            bv_getLsbD_ge x (show 64 ≤ 64 - r.toNat % 64 + i by omega), hmod,
            BitVec.getLsbD_eq_getElem (show i - r.toNat % 64 < 64 by omega)]
    · have hmod : (i + (64 - r.toNat % 64)) % 64 = i + (64 - r.toNat % 64) := by omega
      simp [hi, show i < r.toNat % 64 by omega,
            show (64 - r.toNat % 64) % 64 = 64 - r.toNat % 64 by omega,
            show 64 - r.toNat % 64 + i = i + (64 - r.toNat % 64) by omega, hmod]

theorem zbbRor_getLsbD (x r : Word64) (i : Nat) (hi : i < 64) :
    (zbbRor x r).getLsbD i = x.getLsbD ((i + r.toNat % 64) % 64) := by
  unfold zbbRor
  have hs : r.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  by_cases hs0 : r.toNat % 64 = 0
  · simp [hs0, hi, Nat.mod_eq_of_lt hi]
  · by_cases hlt : i + r.toNat % 64 < 64
    · simp [hi, show (64 - r.toNat % 64) % 64 = 64 - r.toNat % 64 by omega,
            show i < 64 - r.toNat % 64 by omega,
            show r.toNat % 64 + i = i + r.toNat % 64 by omega, Nat.mod_eq_of_lt hlt]
    · have hmod : (i + r.toNat % 64) % 64 = i - (64 - r.toNat % 64) := by omega
      simp [hi, show (64 - r.toNat % 64) % 64 = 64 - r.toNat % 64 by omega,
            show ¬(i < 64 - r.toNat % 64) by omega,
            bv_getLsbD_ge x (show 64 ≤ r.toNat % 64 + i by omega), hmod,
            BitVec.getLsbD_eq_getElem (show i - (64 - r.toNat % 64) < 64 by omega)]

/-- Theorem 30: `zbbRol` and `zbbRor` are exact mutual inverses for all `x, r : Word64`. -/
theorem zbbRol_zbbRor_inv (x r : Word64) :
    zbbRor (zbbRol x r) r = x ∧ zbbRol (zbbRor x r) r = x := by
  have hs : r.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [zbbRor_getLsbD _ r i hi, zbbRol_getLsbD x r _ (Nat.mod_lt _ (by decide))]
    have hidx : ((i + r.toNat % 64) % 64 + (64 - r.toNat % 64)) % 64 = i := by
      by_cases h1 : i + r.toNat % 64 < 64
      · rw [Nat.mod_eq_of_lt h1]; omega
      · have : (i + r.toNat % 64) % 64 = i + r.toNat % 64 - 64 := by omega
        rw [this]; omega
    rw [hidx]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [zbbRol_getLsbD _ r i hi, zbbRor_getLsbD x r _ (Nat.mod_lt _ (by decide))]
    have hidx : ((i + (64 - r.toNat % 64)) % 64 + r.toNat % 64) % 64 = i := by
      by_cases h1 : i + (64 - r.toNat % 64) < 64
      · rw [Nat.mod_eq_of_lt h1]; omega
      · have : (i + (64 - r.toNat % 64)) % 64 = i + (64 - r.toNat % 64) - 64 := by omega
        rw [this]; omega
    rw [hidx]

/-- Theorem 31: 4-instruction RV64 variable-rotate fusion (`try_quad_rot` in
    `rv64_v11_rvv_zba_zbb.zed`): `sub neg, x0, r; sll t1, x, r; srl t2, x, neg; or rd, t1, t2`
    is bit-identical to `zbbRol x r` (and symmetrically `zbbRor x r`). -/
theorem zbb_quad_rot_fusion_sound (x r : Word64) :
    let neg := 0#64 - r
    ((x <<< (r.toNat % 64)) ||| (x >>> (neg.toNat % 64))) = zbbRol x r ∧
    ((x >>> (r.toNat % 64)) ||| (x <<< (neg.toNat % 64))) = zbbRor x r := by
  have hneg : (0#64 - r).toNat % 64 = (64 - r.toNat % 64) % 64 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have hr := r.isLt
    omega
  simp only [zbbRol, zbbRor, hneg, and_self]

/-! ============================================================================
    Part 5: `EM_RISCV` (243) Relocation Patch Arithmetic & Validation
    ============================================================================ -/

/-- Official RISC-V ELF64 constants mirroring `elf64_rv64_relocs.zed` and `elf64_rv64_reloc.zed`. -/
def EM_RISCV : Nat := 243
def EF_RISCV_FLOAT_ABI_DOUBLE : Nat := 4
def R_RISCV_64 : Nat := 2
def R_RISCV_BRANCH : Nat := 16
def R_RISCV_JAL : Nat := 17
def R_RISCV_CALL_PLT : Nat := 19
def R_RISCV_PCREL_HI20 : Nat := 23
def R_RISCV_PCREL_LO12_I : Nat := 24
def R_RISCV_PCREL_LO12_S : Nat := 25
def R_RISCV_RELAX : Nat := 51

/-- Relocation byte width validator (`0` for unsupported or forbidden `R_RISCV_RELAX = 51`). -/
def rv64RelocWidth (kind : Nat) : Nat :=
  if kind == R_RISCV_64 || kind == R_RISCV_CALL_PLT then 8
  else if kind == R_RISCV_BRANCH || kind == R_RISCV_JAL ||
          kind == R_RISCV_PCREL_HI20 || kind == R_RISCV_PCREL_LO12_I ||
          kind == R_RISCV_PCREL_LO12_S then 4
  else 0

/-- Signed 12-bit interpretation of a raw unsigned 12-bit value in `[0, 4095]`. -/
def signExt12Int (loRaw : Int) : Int :=
  if loRaw ≥ 2048 then loRaw - 4096 else loRaw

/-- Exact `rv64_split_hi_lo` from `zed/backend/link/elf64_rv64_reloc.zed`. -/
def rv64SplitHiLo (v : Int) : Option (Int × Int) :=
  let loRaw := v % 4096
  let loS := signExt12Int loRaw
  let hi20 := (v - loS) / 4096
  if hi20 < -524288 || hi20 > 524287 then none else some (hi20, loRaw)

/-- Theorem 32: `rv64SplitHiLo` exact algebraic reconstruction and range bounds. -/
theorem rv64SplitHiLo_sound (v hi20 loRaw : Int)
    (h : rv64SplitHiLo v = some (hi20, loRaw)) :
    hi20 * 4096 + signExt12Int loRaw = v ∧
    0 ≤ loRaw ∧ loRaw < 4096 ∧
    -2048 ≤ signExt12Int loRaw ∧ signExt12Int loRaw ≤ 2047 ∧
    -524288 ≤ hi20 ∧ hi20 ≤ 524287 := by
  unfold rv64SplitHiLo at h
  simp only [] at h
  split at h
  · cases h
  · rename_i hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at hok
    injection h with hp
    have hhi : hi20 = (v - signExt12Int (v % 4096)) / 4096 := (Prod.mk.inj hp).1.symm
    have hlo : loRaw = v % 4096 := (Prod.mk.inj hp).2.symm
    subst hhi; subst hlo
    unfold signExt12Int at hok ⊢
    by_cases hge : v % 4096 ≥ 2048
    · simp only [hge, ↓reduceIte] at hok ⊢
      omega
    · simp only [hge, ↓reduceIte] at hok ⊢
      omega

/-- Theorem 33: Exact PC-relative target range characterization of `rv64SplitHiLo`:
    succeeds iff `-2147485696 ≤ v ≤ 2147481599`. -/
theorem rv64SplitHiLo_some_iff (v : Int) :
    (rv64SplitHiLo v).isSome = true ↔ (-2147485696 ≤ v ∧ v ≤ 2147481599) := by
  unfold rv64SplitHiLo signExt12Int
  by_cases hge : v % 4096 ≥ 2048
  · simp only [hge, ↓reduceIte]
    split
    · rename_i hbad
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      omega
    · rename_i hok
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at hok
      simp only [Option.isSome_some, true_iff]
      omega
  · simp only [hge, ↓reduceIte]
    split
    · rename_i hbad
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      omega
    · rename_i hok
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at hok
      simp only [Option.isSome_some, true_iff]
      omega

/-- Word-level relocation patchers mirroring `rv_rw` in `elf64_rv64_reloc.zed`. -/
def patchPcrelHi20Word (w : Word32) (hi20 : BitVec 20) : Word32 :=
  (w &&& 0x00000FFF#32) ||| ((hi20.zeroExtend 32) <<< 12)

def patchPcrelLo12IWord (w : Word32) (lo12 : BitVec 12) : Word32 :=
  (w &&& 0x000FFFFF#32) ||| ((lo12.zeroExtend 32) <<< 20)

def patchPcrelLo12SWord (w : Word32) (lo12 : BitVec 12) : Word32 :=
  let lo5 : BitVec 5 := lo12.extractLsb' 0 5
  let hi7 : BitVec 7 := lo12.extractLsb' 5 7
  (w &&& 0x01FFF07F#32) ||| ((hi7.zeroExtend 32) <<< 25) ||| ((lo5.zeroExtend 32) <<< 7)

/-- Theorem 34: `R_RISCV_PCREL_HI20` patching preserves `opcode` and `rd` while installing `hi20`. -/
theorem patchPcrelHi20Word_sound (w : Word32) (hi20 : BitVec 20) :
    let w' := patchPcrelHi20Word w hi20
    decOpc w' = decOpc w ∧ decRd w' = decRd w ∧ decImmU w' = hi20 := by
  have hlo : ∀ k, k < 12 → (0x00000FFF#32).getLsbD k = true := by
    intro k hk
    change Nat.testBit (2 ^ 12 - 1) k = true
    rw [Nat.testBit_two_pow_sub_one]; simp [hk]
  have hhi : ∀ k, 12 ≤ k → k < 32 → (0x00000FFF#32).getLsbD k = false := by
    intro k hk1 _
    change Nat.testBit (2 ^ 12 - 1) k = false
    rw [Nat.testBit_two_pow_sub_one]; simp [show ¬(k < 12) by omega]
  unfold patchPcrelHi20Word decOpc decRd decImmU
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 12 by omega, hlo i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 7 + i < 12 by omega, hlo (7 + i) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm := hhi (12 + i) (by omega) (by omega)
    rw [BitVec.getLsbD_eq_getElem (by omega)] at hm
    simp [hi, show ¬(12 + i < 12) by omega, show 12 + i < 32 by omega, hm]

/-- Theorem 35: `R_RISCV_PCREL_LO12_I` patching preserves `opcode`, `rd`, `funct3`, and `rs1`
    while installing `lo12`. -/
theorem patchPcrelLo12IWord_sound (w : Word32) (lo12 : BitVec 12) :
    let w' := patchPcrelLo12IWord w lo12
    decOpc w' = decOpc w ∧ decRd w' = decRd w ∧ decF3 w' = decF3 w ∧
    decRs1 w' = decRs1 w ∧ decImmI w' = lo12 := by
  have hmask_lo : ∀ k, k < 20 → (0x000FFFFF#32).getLsbD k = true := by
    intro k hk
    change Nat.testBit (2 ^ 20 - 1) k = true
    rw [Nat.testBit_two_pow_sub_one]; simp [hk]
  have hmask_hi : ∀ k, 20 ≤ k → k < 32 → (0x000FFFFF#32).getLsbD k = false := by
    intro k hk1 _
    change Nat.testBit (2 ^ 20 - 1) k = false
    rw [Nat.testBit_two_pow_sub_one]; simp [show ¬(k < 20) by omega]
  unfold patchPcrelLo12IWord decOpc decRd decF3 decRs1 decImmI
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 20 by omega, hmask_lo i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 7 + i < 20 by omega, hmask_lo (7 + i) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 12 + i < 20 by omega, hmask_lo (12 + i) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 15 + i < 20 by omega, hmask_lo (15 + i) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm := hmask_hi (20 + i) (by omega) (by omega)
    rw [BitVec.getLsbD_eq_getElem (by omega)] at hm
    simp [hi, show ¬(20 + i < 20) by omega, show 20 + i < 32 by omega, hm]

/-- Theorem 36: `R_RISCV_PCREL_LO12_S` patching preserves `opcode`, `funct3`, `rs1`, and `rs2`
    while installing split `lo12` into S-type bits `[31:25]` and `[11:7]`. -/
theorem patchPcrelLo12SWord_sound (w : Word32) (lo12 : BitVec 12) :
    let w' := patchPcrelLo12SWord w lo12
    decOpc w' = decOpc w ∧ decF3 w' = decF3 w ∧ decRs1 w' = decRs1 w ∧
    decRs2 w' = decRs2 w ∧ decImmS w' = lo12 := by
  have hkeep_opc : ∀ k, k < 7 → (0x01FFF07F#32).getLsbD k = true := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hkeep_mid : ∀ k, 12 ≤ k → k < 25 → (0x01FFF07F#32).getLsbD k = true := by
    intro k hk1 hk2
    have : k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨
           k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hclr_lo : ∀ k, 7 ≤ k → k < 12 → (0x01FFF07F#32).getLsbD k = false := by
    intro k hk1 hk2
    have : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have hclr_hi : ∀ k, 25 ≤ k → k < 32 → (0x01FFF07F#32).getLsbD k = false := by
    intro k hk1 hk2
    have : k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold patchPcrelLo12SWord decOpc decF3 decRs1 decRs2 decImmS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 25 by omega, hkeep_opc i hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 12 + i < 25 by omega, show ¬(12 + i < 7) by omega,
          bv_getLsbD_ge (lo12.extractLsb' 0 5) (show 5 ≤ 12 + i - 7 by omega),
          hkeep_mid (12 + i) (by omega) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 15 + i < 25 by omega, show ¬(15 + i < 7) by omega,
          bv_getLsbD_ge (lo12.extractLsb' 0 5) (show 5 ≤ 15 + i - 7 by omega),
          hkeep_mid (15 + i) (by omega) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 20 + i < 25 by omega, show ¬(20 + i < 7) by omega,
          bv_getLsbD_ge (lo12.extractLsb' 0 5) (show 5 ≤ 20 + i - 7 by omega),
          hkeep_mid (20 + i) (by omega) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h5 : i < 5
    · have hm := hclr_lo (7 + i) (by omega) (by omega)
      rw [BitVec.getLsbD_eq_getElem (by omega)] at hm
      simp [hi, h5, show ¬(7 + i < 7) by omega, show 7 + i < 25 by omega,
            show 7 + i < 32 by omega, hm]
    · have hm := hclr_hi (25 + (i - 5)) (by omega) (by omega)
      rw [BitVec.getLsbD_eq_getElem (by omega)] at hm
      simp [hi, h5, show ¬(25 + (i - 5) < 25) by omega, show ¬(25 + (i - 5) < 7) by omega,
            show i - 5 < 7 by omega, show 5 + (i - 5) = i by omega,
            show 25 + (i - 5) < 32 by omega,
            bv_getLsbD_ge (lo12.extractLsb' 0 5) (show 5 ≤ 25 + (i - 5) - 7 by omega), hm]

/-- Theorem 37: `R_RISCV_CALL_PLT` (`auipc + jalr`) effective target address soundness:
    when `rv64SplitHiLo (s + a - p) = some (hi20, loRaw)`, the patched pair resolves to exact
    target address `s + a`. -/
theorem call_plt_effective_target_sound (p s a hi20 loRaw : Int)
    (h : rv64SplitHiLo (s + a - p) = some (hi20, loRaw)) :
    p + hi20 * 4096 + signExt12Int loRaw = s + a := by
  have ⟨hrec, _⟩ := rv64SplitHiLo_sound (s + a - p) hi20 loRaw h
  omega

/-- Theorem 38: `R_RISCV_RELAX (51)` is strictly rejected (`rv64RelocWidth = 0`) while all
    7 supported `EM_RISCV` relocation kinds have exact 4- or 8-byte patch widths. -/
theorem rv64RelocWidth_spec :
    rv64RelocWidth R_RISCV_RELAX = 0 ∧
    rv64RelocWidth R_RISCV_64 = 8 ∧
    rv64RelocWidth R_RISCV_CALL_PLT = 8 ∧
    rv64RelocWidth R_RISCV_BRANCH = 4 ∧
    rv64RelocWidth R_RISCV_JAL = 4 ∧
    rv64RelocWidth R_RISCV_PCREL_HI20 = 4 ∧
    rv64RelocWidth R_RISCV_PCREL_LO12_I = 4 ∧
    rv64RelocWidth R_RISCV_PCREL_LO12_S = 4 := by
  decide

/-! ============================================================================
    Part 6: RVV 1.0 Strip-Mined Ordered Reduction & Opcode Disjointness
    ============================================================================ -/

/-- Dynamic `vsetvli` strip-mined ordered reduction over any (possibly non-associative) binary op
    `f : α → α → α` (e.g. strict IEEE-754 `vfredosum.vs`), structurally terminating on `fuel`. -/
def rvvStripMineFold {α : Type} (f : α → α → α) (vlPolicy : Nat → Nat) :
    Nat → α → List α → α
  | 0, acc, _ => acc
  | _ + 1, acc, [] => acc
  | fuel + 1, acc, xs =>
      let vl := vlPolicy xs.length
      let chunk := xs.take vl
      let rest := xs.drop vl
      let acc' := chunk.foldl f acc
      rvvStripMineFold f vlPolicy fuel acc' rest

/-- Theorem 39: RVV 1.0 strip-mined ordered reduction (`vfredosum.vs`) is bit-identical to scalar
    left-to-right `List.foldl` for ANY `f` (even non-associative IEEE-754 `fadd`) and ANY valid
    hardware `vsetvli` policy `1 ≤ vlPolicy n ≤ n`. -/
theorem rvvStripMineFold_eq_foldl {α : Type} (f : α → α → α) (vlPolicy : Nat → Nat)
    (hvl : ∀ n, 0 < n → 1 ≤ vlPolicy n ∧ vlPolicy n ≤ n) :
    ∀ (fuel : Nat) (acc : α) (xs : List α),
      xs.length ≤ fuel →
      rvvStripMineFold f vlPolicy fuel acc xs = xs.foldl f acc := by
  intro fuel
  induction fuel with
  | zero =>
      intro acc xs hlen
      cases xs with
      | nil => simp [rvvStripMineFold]
      | cons _ _ => simp at hlen
  | succ fuel ih =>
      intro acc xs hlen
      cases xs with
      | nil => simp [rvvStripMineFold]
      | cons x xs' =>
          simp only [rvvStripMineFold]
          have hpos : 0 < (x :: xs').length := Nat.succ_pos _
          have ⟨hlo, hhi⟩ := hvl (x :: xs').length hpos
          have hdrop_len : ((x :: xs').drop (vlPolicy (x :: xs').length)).length ≤ fuel := by
            simp only [List.length_drop, List.length_cons] at hlo hhi hlen ⊢
            omega
          rw [ih _ _ hdrop_len, ← List.foldl_append, List.take_append_drop]

/-- Theorem 40: RVV 1.0 `OP-V (0x57)` opcode is strictly disjoint from all RV64GC base opcodes. -/
theorem rvv_opcode_disjoint_from_rv64gc :
    OPC_OP_V ≠ OPC_LOAD ∧ OPC_OP_V ≠ OPC_OP_IMM ∧ OPC_OP_V ≠ OPC_AUIPC ∧
    OPC_OP_V ≠ OPC_OP_IMMW ∧ OPC_OP_V ≠ OPC_STORE ∧ OPC_OP_V ≠ OPC_OP ∧
    OPC_OP_V ≠ OPC_LUI ∧ OPC_OP_V ≠ OPC_OP32 ∧ OPC_OP_V ≠ OPC_BRANCH ∧
    OPC_OP_V ≠ OPC_JALR ∧ OPC_OP_V ≠ OPC_JAL := by
  decide

/-! ============================================================================
    Part 7: Explicit Fail-Closed Negative Controls
    ============================================================================ -/

/-- Theorem 41 (Negative Control): Using `addi` instead of `addiw` after `lui 0x80000` fails to
    materialize `0x000000007ffff800` (yields `0xffffffff7ffff800`). -/
theorem neg_lui_addi_instead_of_addiw_fails :
    execLiSeq [.lui 0x80000#20, .addi 0x800#12] 0#64 ≠ 0x000000007ffff800#64 := by
  decide

/-- Theorem 42 (Negative Control): Treating `0x80000000` as a 32-bit `lui` sign-extends to
    `0xffffffff80000000`, which does not equal unsigned `0x0000000080000000`. -/
theorem neg_li32_signext_0x80000000_mismatch :
    execLiSeq (emitLi32 0x80000000#32) 0#64 ≠ 0x0000000080000000#64 := by
  rw [emitLi32_sound]
  decide

/-- Theorem 43 (Negative Control): `rv64SplitHiLo` fails closed (`none`) at the upper overflow
    boundary `v = 2147481600` (`0x7ffff800`, where `hi20 = 524288 > 524287`) and lower boundary
    `v = -2147485697`. -/
theorem neg_rv64SplitHiLo_overflow_boundaries :
    rv64SplitHiLo 2147481600 = none ∧ rv64SplitHiLo (-2147485697) = none := by
  constructor
  · cases h : rv64SplitHiLo 2147481600 with
    | none => rfl
    | some _ =>
        have hs : (rv64SplitHiLo 2147481600).isSome = true := by simp [h]
        have := (rv64SplitHiLo_some_iff 2147481600).mp hs
        omega
  · cases h : rv64SplitHiLo (-2147485697) with
    | none => rfl
    | some _ =>
        have hs : (rv64SplitHiLo (-2147485697)).isSome = true := by simp [h]
        have := (rv64SplitHiLo_some_iff (-2147485697)).mp hs
        omega

/-- Theorem 44 (Negative Control): Zba `sh2add` (`idx * 4 + base`) is NOT equivalent to `sh3add`
    (`idx * 8 + base`) on nonzero indices. -/
theorem neg_zba_sh2add_ne_sh3add :
    zbaSh2Add 1#64 0#64 ≠ zbaSh3Add 1#64 0#64 := by
  decide

end ZedVerify.Riscv64FullZbaZbbRvvParitySound
