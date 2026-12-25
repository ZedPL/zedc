/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  RISC-V RV64D Floating-Point Arithmetic, Sign-Injection, Square-Root,
  Int64<->Double Conversion, and Bit-Move 32-Bit Instruction Encoding & Decoding
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Rv64FpCvtSqrtEncodeSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) formally proving:

    Part 1 — Exact 32-bit R-Type OP-FP Bitfield Packing, Unpacking & Bijection
      - Exact bit-slice layout matching `zed/backend/riscv64_full/encode_fp_rvv.zed`:
          bits `[6:0]`   = `opcode` (`0x53` for `OP-FP`)
          bits `[11:7]`  = `rd`     (5-bit destination register)
          bits `[14:12]` = `rm`     (3-bit rounding mode / `funct3`)
          bits `[19:15]` = `rs1`    (5-bit source register 1)
          bits `[24:20]` = `rs2`    (5-bit source register 2 / unary sub-op selector)
          bits `[31:25]` = `funct7` (7-bit major op + 2-bit `fmt = 01` in bits `[26:25]`)
      - Equivalence between bitwise shift-OR packing and `BitVec.append` concatenation
      - Exact non-overlapping extraction of all 6 bitfields for arbitrary inputs
      - Equivalence between `BitVec.extractLsb'` and shift-and-mask `((w >>> sh) % 2^len)`
      - Full 32-bit word reconstruction and injectivity of `packRType`

    Part 2 — Exact Per-Instruction Bitfield Specification (10 RV64D Instructions)
      - `fadd.d`   (`opcode = 0x53`, `funct7 = 0x01`)
      - `fsub.d`   (`opcode = 0x53`, `funct7 = 0x05`)
      - `fmul.d`   (`opcode = 0x53`, `funct7 = 0x09`)
      - `fdiv.d`   (`opcode = 0x53`, `funct7 = 0x0D`)
      - `fsgnjn.d` (`opcode = 0x53`, `funct7 = 0x11`, `rm = 1`)
      - `fsqrt.d`  (`opcode = 0x53`, `funct7 = 0x2D`, `rs2 = 0`)
      - `fcvt.l.d` (`opcode = 0x53`, `funct7 = 0x61`, `rs2 = 2`)
      - `fcvt.d.l` (`opcode = 0x53`, `funct7 = 0x69`, `rs2 = 2`)
      - `fmv.x.d`  (`opcode = 0x53`, `funct7 = 0x71`, `rs2 = 0`, `rm = 0`)
      - `fmv.d.x`  (`opcode = 0x53`, `funct7 = 0x79`, `rs2 = 0`, `rm = 0`)

    Part 3 — Round-Trip Encoding/Decoding, Injectivity & Checked Rounding-Mode Soundness
      - `decodeRv64d (encodeRv64d inst) = some inst` (for all `inst`)
      - `decodeRv64d w = some inst → encodeRv64d inst = w` (exact inverse on valid words)
      - `encodeRv64d i1 = encodeRv64d i2 → i1 = i2` (collision-free encoding)
      - Checked rounding-mode (`0..=4` or `7`, rejecting reserved `5` and `6`) round-trip proofs

    Part 4 — Explicit Proof That `funct7 = 0x19` Is NOT in the Valid RV64D Set & Negative Controls
      - `0x19#7 ∉ validRv64dFunct7List` and `¬ ValidRv64dFunct7 0x19#7`
      - `0x19#7 ∉ validAllRv64dOpFpFunct7List` (also disjoint from `fmin/fmax` `0x15` and `fcmp` `0x51`)
      - `∀ inst, extractFunct7 (encodeRv64d inst) ≠ 0x19#7`
      - `∀ w, extractFunct7 w = 0x19#7 → decodeRv64d w = none`
      - Fail-closed rejection of invalid opcodes, invalid fixed `rs2`/`rm`, and reserved rounding modes

    Part 5 — Concrete 32-Bit Machine-Word Witnesses (Kernel `rfl` Checked)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Rv64FpCvtSqrtEncodeSound.lean
-/

namespace ZedVerify.Rv64FpCvtSqrtEncodeSound

/-! ============================================================================
    Section 1: Architectural Types, Constants, and Valid-Set Predicates
    ============================================================================ -/

/-- 5-bit RV64 register index (`x0`..`x31` or `f0`..`f31`). -/
abbrev Reg5 := BitVec 5

/-- 3-bit RV64D rounding mode / `funct3` field (`bits[14:12]`). -/
abbrev Rm3 := BitVec 3

/-- 7-bit RV64 `funct7` field (`bits[31:25]`). -/
abbrev Funct7 := BitVec 7

/-- 7-bit RV64 base opcode field (`bits[6:0]`). -/
abbrev Opcode7 := BitVec 7

/-- 32-bit RV64 instruction word. -/
abbrev Word32 := BitVec 32

/-- RISC-V `OP-FP` base opcode (`0x53 = 0b1010011`). -/
def OP_FP : Opcode7 := 0x53#7

/-- RISC-V double-precision format field `fmt = 01` in `funct7[1:0]` (`bits[26:25]`). -/
def FMT_D : BitVec 2 := 0x1#2

/-- RV64D `funct7` constants (all have `fmt = 01` in bits `[1:0]`). -/
def F7_FADD_D   : Funct7 := 0x01#7
def F7_FSUB_D   : Funct7 := 0x05#7
def F7_FMUL_D   : Funct7 := 0x09#7
def F7_FDIV_D   : Funct7 := 0x0D#7
def F7_FSGNJN_D : Funct7 := 0x11#7
def F7_FSQRT_D  : Funct7 := 0x2D#7
def F7_FCVT_L_D : Funct7 := 0x61#7
def F7_FCVT_D_L : Funct7 := 0x69#7
def F7_FMV_X_D  : Funct7 := 0x71#7
def F7_FMV_D_X  : Funct7 := 0x79#7

/-- Remaining standard RV64D `OP-FP` `funct7` codes (`fmin.d`/`fmax.d` and `feq`/`flt`/`fle.d`). -/
def F7_FMINMAX_D : Funct7 := 0x15#7
def F7_FCMP_D    : Funct7 := 0x51#7

/-- Invalid / unassigned RV64D `funct7 = 0x19` explicitly excluded from the valid set. -/
def F7_INVALID_0x19 : Funct7 := 0x19#7

/-- Fixed `rs2` and `rm`/`funct3` sub-opcode selectors. -/
def RS2_ZERO  : Reg5 := 0#5
def RS2_CVT_L : Reg5 := 2#5
def RM_FMV    : Rm3  := 0#3
def RM_FSGNJN : Rm3  := 1#3

/-- Standard RISC-V floating-point rounding mode codes. -/
def RM_RNE : Rm3 := 0#3  -- Round to Nearest, ties to Even
def RM_RTZ : Rm3 := 1#3  -- Round towards Zero
def RM_RDN : Rm3 := 2#3  -- Round Down (towards -∞)
def RM_RUP : Rm3 := 3#3  -- Round Up (towards +∞)
def RM_RMM : Rm3 := 4#3  -- Round to Nearest, ties to Max Magnitude
def RM_DYN : Rm3 := 7#3  -- Dynamic rounding mode (from `frm` CSR)

/-- Valid RISC-V rounding mode predicate (`0..=4` or `7`; `5` and `6` are reserved). -/
def ValidRm (rm : Rm3) : Prop :=
  rm = RM_RNE ∨ rm = RM_RTZ ∨ rm = RM_RDN ∨ rm = RM_RUP ∨ rm = RM_RMM ∨ rm = RM_DYN

/-- Decidable boolean check for valid RISC-V rounding modes (matching `ok_rm` in `encode_fp_rvv.zed`). -/
def isValidRm (rm : Rm3) : Bool :=
  rm.toNat ≤ 4 || rm == RM_DYN

theorem isValidRm_iff_ValidRm (rm : Rm3) : isValidRm rm = true ↔ ValidRm rm := by
  unfold isValidRm ValidRm RM_RNE RM_RTZ RM_RDN RM_RUP RM_RMM RM_DYN
  have hlt : rm.toNat < 8 := rm.isLt
  constructor
  · intro h
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with hle | heq
    · have hcases :
          rm.toNat = 0 ∨ rm.toNat = 1 ∨ rm.toNat = 2 ∨ rm.toNat = 3 ∨ rm.toNat = 4 := by omega
      rcases hcases with h0 | h1 | h2 | h3 | h4
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; left; exact BitVec.eq_of_toNat_eq h1
      · right; right; left; exact BitVec.eq_of_toNat_eq h2
      · right; right; right; left; exact BitVec.eq_of_toNat_eq h3
      · right; right; right; right; left; exact BitVec.eq_of_toNat_eq h4
    · right; right; right; right; right; exact heq
  · intro h
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem reserved_rm_5_invalid : ¬ ValidRm 5#3 := by
  rw [← isValidRm_iff_ValidRm]; decide

theorem reserved_rm_6_invalid : ¬ ValidRm 6#3 := by
  rw [← isValidRm_iff_ValidRm]; decide

/-- Canonical list of the 10 verified RV64D `funct7` opcodes in this module. -/
def validRv64dFunct7List : List Funct7 :=
  [ F7_FADD_D
  , F7_FSUB_D
  , F7_FMUL_D
  , F7_FDIV_D
  , F7_FSGNJN_D
  , F7_FSQRT_D
  , F7_FCVT_L_D
  , F7_FCVT_D_L
  , F7_FMV_X_D
  , F7_FMV_D_X
  ]

/-- Full list of all 12 RV64D `OP-FP` `funct7` opcodes in `encode_fp_rvv.zed` (`FP_F7`). -/
def validAllRv64dOpFpFunct7List : List Funct7 :=
  validRv64dFunct7List ++ [F7_FMINMAX_D, F7_FCMP_D]

/-- Proposition asserting `f7` belongs to the verified 10-element RV64D `funct7` set. -/
abbrev ValidRv64dFunct7 (f7 : Funct7) : Prop :=
  f7 ∈ validRv64dFunct7List

/-- Proposition asserting `f7` belongs to the full 12-element RV64D `OP-FP` `funct7` set. -/
abbrev ValidAllRv64dOpFpFunct7 (f7 : Funct7) : Prop :=
  f7 ∈ validAllRv64dOpFpFunct7List

/-! ============================================================================
    Section 2: Exact 32-bit R-Type Bitfield Packer, Unpackers & Bijection
    ============================================================================ -/

/-- Exact 32-bit R-type bitfield packer mirroring `pr(opc, rd, f3, rs1, rs2, f7)`
    in `zed/backend/riscv64_full/encode_fp_rvv.zed`:
      `opc | (rd << 7) | (rm << 12) | (rs1 << 15) | (rs2 << 20) | (f7 << 25)`. -/
def packRType (opc : Opcode7) (rd : Reg5) (rm : Rm3) (rs1 : Reg5) (rs2 : Reg5)
    (f7 : Funct7) : Word32 :=
  opc.zeroExtend 32
    ||| (rd.zeroExtend 32 <<< 7)
    ||| (rm.zeroExtend 32 <<< 12)
    ||| (rs1.zeroExtend 32 <<< 15)
    ||| (rs2.zeroExtend 32 <<< 20)
    ||| (f7.zeroExtend 32 <<< 25)

/-- Concatenation-based 32-bit R-type builder (`f7 ++ rs2 ++ rs1 ++ rm ++ rd ++ opc`). -/
def packRTypeAppend (opc : Opcode7) (rd : Reg5) (rm : Rm3) (rs1 : Reg5) (rs2 : Reg5)
    (f7 : Funct7) : Word32 :=
  BitVec.cast (by decide) (f7 ++ rs2 ++ rs1 ++ rm ++ rd ++ opc)

/-- Bitfield extractors from a 32-bit RV64 instruction word. -/
def extractOpcode (w : Word32) : Opcode7  := w.extractLsb' 0 7
def extractRd     (w : Word32) : Reg5     := w.extractLsb' 7 5
def extractRm     (w : Word32) : Rm3      := w.extractLsb' 12 3
def extractRs1    (w : Word32) : Reg5     := w.extractLsb' 15 5
def extractRs2    (w : Word32) : Reg5     := w.extractLsb' 20 5
def extractFunct7 (w : Word32) : Funct7   := w.extractLsb' 25 7
def extractFmt    (w : Word32) : BitVec 2 := w.extractLsb' 25 2

/-- Helper lemma: bit `i` of a shifted zero-extended bitvector (`getElem` form). -/
private theorem getElem_shiftLeft_zeroExtend {n : Nat} (x : BitVec n) (sh i : Nat)
    (hi : i < 32) :
    (x.zeroExtend 32 <<< sh)[i]'hi =
      if h : sh ≤ i ∧ i - sh < n then x[i - sh]'(h.2) else false := by
  simp only [BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  by_cases hsh : i < sh
  · have hnot : ¬ (sh ≤ i ∧ i - sh < n) := by omega
    simp [hsh, hnot]
  · by_cases hn : i - sh < n
    · have hok : sh ≤ i ∧ i - sh < n := by omega
      simp [hsh, hn, hok]
    · have hnot : ¬ (sh ≤ i ∧ i - sh < n) := by omega
      have hfalse : x.getLsbD (i - sh) = false := BitVec.getLsbD_of_ge x (i - sh) (by omega)
      simp [hsh, hnot, hfalse]

/-- Helper lemma: bit `i` of `packRType` directly selects the owning bitfield. -/
theorem getElem_packRType (opc : Opcode7) (rd : Reg5) (rm : Rm3) (rs1 : Reg5) (rs2 : Reg5)
    (f7 : Funct7) (i : Nat) (hi : i < 32) :
    (packRType opc rd rm rs1 rs2 f7)[i]'hi =
      if h7 : i < 7 then opc[i]'h7
      else if h12 : i < 12 then rd[i - 7]'(by omega)
      else if h15 : i < 15 then rm[i - 12]'(by omega)
      else if h20 : i < 20 then rs1[i - 15]'(by omega)
      else if h25 : i < 25 then rs2[i - 20]'(by omega)
      else f7[i - 25]'(by omega) := by
  unfold packRType
  simp only [BitVec.getElem_or, getElem_shiftLeft_zeroExtend, BitVec.getElem_setWidth]
  by_cases h7 : i < 7
  · have hnot1 : ¬ (7 ≤ i ∧ i - 7 < 5) := by omega
    have hnot2 : ¬ (12 ≤ i ∧ i - 12 < 3) := by omega
    have hnot3 : ¬ (15 ≤ i ∧ i - 15 < 5) := by omega
    have hnot4 : ¬ (20 ≤ i ∧ i - 20 < 5) := by omega
    have hnot5 : ¬ (25 ≤ i ∧ i - 25 < 7) := by omega
    simp [h7, hnot1, hnot2, hnot3, hnot4, hnot5]
  · have hopc : opc.getLsbD i = false := BitVec.getLsbD_of_ge opc i (by omega)
    by_cases h12 : i < 12
    · have hok1 : 7 ≤ i ∧ i - 7 < 5 := by omega
      have hnot2 : ¬ (12 ≤ i ∧ i - 12 < 3) := by omega
      have hnot3 : ¬ (15 ≤ i ∧ i - 15 < 5) := by omega
      have hnot4 : ¬ (20 ≤ i ∧ i - 20 < 5) := by omega
      have hnot5 : ¬ (25 ≤ i ∧ i - 25 < 7) := by omega
      simp [h7, h12, hok1, hnot2, hnot3, hnot4, hnot5]
    · by_cases h15 : i < 15
      · have hnot1 : ¬ (7 ≤ i ∧ i - 7 < 5) := by omega
        have hok2 : 12 ≤ i ∧ i - 12 < 3 := by omega
        have hnot3 : ¬ (15 ≤ i ∧ i - 15 < 5) := by omega
        have hnot4 : ¬ (20 ≤ i ∧ i - 20 < 5) := by omega
        have hnot5 : ¬ (25 ≤ i ∧ i - 25 < 7) := by omega
        simp [h7, h12, h15, hopc, hnot1, hok2, hnot3, hnot4, hnot5]
      · by_cases h20 : i < 20
        · have hnot1 : ¬ (7 ≤ i ∧ i - 7 < 5) := by omega
          have hnot2 : ¬ (12 ≤ i ∧ i - 12 < 3) := by omega
          have hok3 : 15 ≤ i ∧ i - 15 < 5 := by omega
          have hnot4 : ¬ (20 ≤ i ∧ i - 20 < 5) := by omega
          have hnot5 : ¬ (25 ≤ i ∧ i - 25 < 7) := by omega
          simp [h7, h12, h15, h20, hopc, hnot1, hnot2, hok3, hnot4, hnot5]
        · by_cases h25 : i < 25
          · have hnot1 : ¬ (7 ≤ i ∧ i - 7 < 5) := by omega
            have hnot2 : ¬ (12 ≤ i ∧ i - 12 < 3) := by omega
            have hnot3 : ¬ (15 ≤ i ∧ i - 15 < 5) := by omega
            have hok4 : 20 ≤ i ∧ i - 20 < 5 := by omega
            have hnot5 : ¬ (25 ≤ i ∧ i - 25 < 7) := by omega
            simp [h7, h12, h15, h20, h25, hopc, hnot1, hnot2, hnot3, hok4, hnot5]
          · have hnot1 : ¬ (7 ≤ i ∧ i - 7 < 5) := by omega
            have hnot2 : ¬ (12 ≤ i ∧ i - 12 < 3) := by omega
            have hnot3 : ¬ (15 ≤ i ∧ i - 15 < 5) := by omega
            have hnot4 : ¬ (20 ≤ i ∧ i - 20 < 5) := by omega
            have hok5 : 25 ≤ i ∧ i - 25 < 7 := by omega
            simp [h7, h12, h15, h20, h25, hopc, hnot1, hnot2, hnot3, hnot4, hok5]

/-- Shift-OR packing equals exact `BitVec.append` concatenation. -/
theorem packRType_eq_packRTypeAppend (opc : Opcode7) (rd : Reg5) (rm : Rm3)
    (rs1 : Reg5) (rs2 : Reg5) (f7 : Funct7) :
    packRType opc rd rm rs1 rs2 f7 = packRTypeAppend opc rd rm rs1 rs2 f7 := by
  ext i hi
  rw [getElem_packRType opc rd rm rs1 rs2 f7 i hi]
  unfold packRTypeAppend
  simp only [BitVec.getElem_cast, BitVec.getElem_append]
  by_cases h7 : i < 7
  · simp [h7]
  · by_cases h12 : i < 12
    · have h5 : i - 7 < 5 := by omega
      simp [h7, h12, h5]
    · by_cases h15 : i < 15
      · have h5 : ¬ (i - 7 < 5) := by omega
        have heq : i - 7 - 5 = i - 12 := by omega
        have h3 : i - 12 < 3 := by omega
        simp [h7, h12, h15, h5, heq, h3]
      · by_cases h20 : i < 20
        · have h5 : ¬ (i - 7 < 5) := by omega
          have h3 : ¬ (i - 7 - 5 < 3) := by omega
          have heq : i - 7 - 5 - 3 = i - 15 := by omega
          have h5' : i - 15 < 5 := by omega
          simp [h7, h12, h15, h20, h5, h3, heq, h5']
        · by_cases h25 : i < 25
          · have h5 : ¬ (i - 7 < 5) := by omega
            have h3 : ¬ (i - 7 - 5 < 3) := by omega
            have h5' : ¬ (i - 7 - 5 - 3 < 5) := by omega
            have heq : i - 7 - 5 - 3 - 5 = i - 20 := by omega
            have h5'' : i - 20 < 5 := by omega
            simp [h7, h12, h15, h20, h25, h5, h3, h5', heq, h5'']
          · have h5 : ¬ (i - 7 < 5) := by omega
            have h3 : ¬ (i - 7 - 5 < 3) := by omega
            have h5' : ¬ (i - 7 - 5 - 3 < 5) := by omega
            have h5'' : ¬ (i - 7 - 5 - 3 - 5 < 5) := by omega
            have heq : i - 7 - 5 - 3 - 5 - 5 = i - 25 := by omega
            simp [h7, h12, h15, h20, h25, h5, h3, h5', h5'', heq]

/-- Non-overlapping bitfield extraction theorems for `packRType`. -/
theorem extractOpcode_packRType (opc : Opcode7) (rd : Reg5) (rm : Rm3) (rs1 : Reg5)
    (rs2 : Reg5) (f7 : Funct7) :
    extractOpcode (packRType opc rd rm rs1 rs2 f7) = opc := by
  ext i hi
  unfold extractOpcode
  rw [BitVec.getElem_extractLsb']
  have h32 : 0 + i < 32 := by omega
  rw [BitVec.getLsbD_eq_getElem h32, getElem_packRType opc rd rm rs1 rs2 f7 (0 + i) h32]
  simp [hi]

theorem extractRd_packRType (opc : Opcode7) (rd : Reg5) (rm : Rm3) (rs1 : Reg5)
    (rs2 : Reg5) (f7 : Funct7) :
    extractRd (packRType opc rd rm rs1 rs2 f7) = rd := by
  ext i hi
  unfold extractRd
  rw [BitVec.getElem_extractLsb']
  have h32 : 7 + i < 32 := by omega
  rw [BitVec.getLsbD_eq_getElem h32, getElem_packRType opc rd rm rs1 rs2 f7 (7 + i) h32]
  have h1 : ¬ (7 + i < 7) := by omega
  have h2 : 7 + i < 12 := by omega
  have h3 : 7 + i - 7 = i := by omega
  simp [h1, h2, h3]

theorem extractRm_packRType (opc : Opcode7) (rd : Reg5) (rm : Rm3) (rs1 : Reg5)
    (rs2 : Reg5) (f7 : Funct7) :
    extractRm (packRType opc rd rm rs1 rs2 f7) = rm := by
  ext i hi
  unfold extractRm
  rw [BitVec.getElem_extractLsb']
  have h32 : 12 + i < 32 := by omega
  rw [BitVec.getLsbD_eq_getElem h32, getElem_packRType opc rd rm rs1 rs2 f7 (12 + i) h32]
  have h1 : ¬ (12 + i < 7) := by omega
  have h2 : ¬ (12 + i < 12) := by omega
  have h3 : 12 + i < 15 := by omega
  have h4 : 12 + i - 12 = i := by omega
  simp [h1, h2, h3, h4]

theorem extractRs1_packRType (opc : Opcode7) (rd : Reg5) (rm : Rm3) (rs1 : Reg5)
    (rs2 : Reg5) (f7 : Funct7) :
    extractRs1 (packRType opc rd rm rs1 rs2 f7) = rs1 := by
  ext i hi
  unfold extractRs1
  rw [BitVec.getElem_extractLsb']
  have h32 : 15 + i < 32 := by omega
  rw [BitVec.getLsbD_eq_getElem h32, getElem_packRType opc rd rm rs1 rs2 f7 (15 + i) h32]
  have h1 : ¬ (15 + i < 7) := by omega
  have h2 : ¬ (15 + i < 12) := by omega
  have h3 : ¬ (15 + i < 15) := by omega
  have h4 : 15 + i < 20 := by omega
  have h5 : 15 + i - 15 = i := by omega
  simp [h1, h2, h3, h4, h5]

theorem extractRs2_packRType (opc : Opcode7) (rd : Reg5) (rm : Rm3) (rs1 : Reg5)
    (rs2 : Reg5) (f7 : Funct7) :
    extractRs2 (packRType opc rd rm rs1 rs2 f7) = rs2 := by
  ext i hi
  unfold extractRs2
  rw [BitVec.getElem_extractLsb']
  have h32 : 20 + i < 32 := by omega
  rw [BitVec.getLsbD_eq_getElem h32, getElem_packRType opc rd rm rs1 rs2 f7 (20 + i) h32]
  have h1 : ¬ (20 + i < 7) := by omega
  have h2 : ¬ (20 + i < 12) := by omega
  have h3 : ¬ (20 + i < 15) := by omega
  have h4 : ¬ (20 + i < 20) := by omega
  have h5 : 20 + i < 25 := by omega
  have h6 : 20 + i - 20 = i := by omega
  simp [h1, h2, h3, h4, h5, h6]

theorem extractFunct7_packRType (opc : Opcode7) (rd : Reg5) (rm : Rm3) (rs1 : Reg5)
    (rs2 : Reg5) (f7 : Funct7) :
    extractFunct7 (packRType opc rd rm rs1 rs2 f7) = f7 := by
  ext i hi
  unfold extractFunct7
  rw [BitVec.getElem_extractLsb']
  have h32 : 25 + i < 32 := by omega
  rw [BitVec.getLsbD_eq_getElem h32, getElem_packRType opc rd rm rs1 rs2 f7 (25 + i) h32]
  have h1 : ¬ (25 + i < 7) := by omega
  have h2 : ¬ (25 + i < 12) := by omega
  have h3 : ¬ (25 + i < 15) := by omega
  have h4 : ¬ (25 + i < 20) := by omega
  have h5 : ¬ (25 + i < 25) := by omega
  have h6 : 25 + i - 25 = i := by omega
  simp [h1, h2, h3, h4, h5, h6]

theorem extractFmt_packRType (opc : Opcode7) (rd : Reg5) (rm : Rm3) (rs1 : Reg5)
    (rs2 : Reg5) (f7 : Funct7) :
    extractFmt (packRType opc rd rm rs1 rs2 f7) = f7.extractLsb' 0 2 := by
  ext i hi
  unfold extractFmt
  rw [BitVec.getElem_extractLsb', BitVec.getElem_extractLsb']
  have h32 : 25 + i < 32 := by omega
  have h7 : 0 + i < 7 := by omega
  rw [BitVec.getLsbD_eq_getElem h32, BitVec.getLsbD_eq_getElem h7,
    getElem_packRType opc rd rm rs1 rs2 f7 (25 + i) h32]
  have h1 : ¬ (25 + i < 7) := by omega
  have h2 : ¬ (25 + i < 12) := by omega
  have h3 : ¬ (25 + i < 15) := by omega
  have h4 : ¬ (25 + i < 20) := by omega
  have h5 : ¬ (25 + i < 25) := by omega
  have h6 : 25 + i - 25 = 0 + i := by omega
  simp [h1, h2, h3, h4, h5, h6]

/-- Full 32-bit word reconstruction from the 6 extracted R-type fields. -/
theorem packRType_reconstruct (w : Word32) :
    packRType (extractOpcode w) (extractRd w) (extractRm w)
              (extractRs1 w) (extractRs2 w) (extractFunct7 w) = w := by
  ext i hi
  rw [getElem_packRType _ _ _ _ _ _ i hi]
  unfold extractOpcode extractRd extractRm extractRs1 extractRs2 extractFunct7
  by_cases h7 : i < 7
  · simp [h7, BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem hi]
  · by_cases h12 : i < 12
    · have hadd : 7 + (i - 7) = i := by omega
      simp [h7, h12, BitVec.getElem_extractLsb', hadd, BitVec.getLsbD_eq_getElem hi]
    · by_cases h15 : i < 15
      · have hadd : 12 + (i - 12) = i := by omega
        simp [h7, h12, h15, BitVec.getElem_extractLsb', hadd, BitVec.getLsbD_eq_getElem hi]
      · by_cases h20 : i < 20
        · have hadd : 15 + (i - 15) = i := by omega
          simp [h7, h12, h15, h20, BitVec.getElem_extractLsb', hadd, BitVec.getLsbD_eq_getElem hi]
        · by_cases h25 : i < 25
          · have hadd : 20 + (i - 20) = i := by omega
            simp [h7, h12, h15, h20, h25, BitVec.getElem_extractLsb', hadd, BitVec.getLsbD_eq_getElem hi]
          · have hadd : 25 + (i - 25) = i := by omega
            simp [h7, h12, h15, h20, h25, BitVec.getElem_extractLsb', hadd, BitVec.getLsbD_eq_getElem hi]

/-- Injectivity of `packRType`: equal 32-bit words have identical bitfields. -/
theorem packRType_injective
    {opc1 opc2 : Opcode7} {rd1 rd2 : Reg5} {rm1 rm2 : Rm3}
    {rs1_1 rs1_2 rs2_1 rs2_2 : Reg5} {f7_1 f7_2 : Funct7}
    (h : packRType opc1 rd1 rm1 rs1_1 rs2_1 f7_1 = packRType opc2 rd2 rm2 rs1_2 rs2_2 f7_2) :
    opc1 = opc2 ∧ rd1 = rd2 ∧ rm1 = rm2 ∧ rs1_1 = rs1_2 ∧ rs2_1 = rs2_2 ∧ f7_1 = f7_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg extractOpcode h
    simpa [extractOpcode_packRType] using this
  · have := congrArg extractRd h
    simpa [extractRd_packRType] using this
  · have := congrArg extractRm h
    simpa [extractRm_packRType] using this
  · have := congrArg extractRs1 h
    simpa [extractRs1_packRType] using this
  · have := congrArg extractRs2 h
    simpa [extractRs2_packRType] using this
  · have := congrArg extractFunct7 h
    simpa [extractFunct7_packRType] using this

/-- Equivalence between `extractLsb'` and shift-and-mask `(w.toNat >>> sh) % 2^len`
    matching `ub(w, sh, m)` in `encode_fp_rvv.zed`. -/
theorem extractLsb'_eq_ushr_mod (w : Word32) (sh len : Nat) :
    (w.extractLsb' sh len).toNat = (w.toNat >>> sh) % (2 ^ len) := by
  simp [BitVec.extractLsb'_toNat]

/-! ============================================================================
    Section 3: RV64D FP Instruction AST, Encoder, and Exact Decoder
    ============================================================================ -/

/-- Exact architectural AST for the 10 RV64D FP arithmetic, sign-injection,
    square-root, integer-conversion, and bit-move instructions. -/
inductive Rv64dInst where
  | faddD   (rd rs1 rs2 : Reg5) (rm : Rm3)
  | fsubD   (rd rs1 rs2 : Reg5) (rm : Rm3)
  | fmulD   (rd rs1 rs2 : Reg5) (rm : Rm3)
  | fdivD   (rd rs1 rs2 : Reg5) (rm : Rm3)
  | fsgnjnD (rd rs1 rs2 : Reg5)
  | fsqrtD  (rd rs1 : Reg5)     (rm : Rm3)
  | fcvtLD  (rd rs1 : Reg5)     (rm : Rm3)
  | fcvtDL  (rd rs1 : Reg5)     (rm : Rm3)
  | fmvXD   (rd rs1 : Reg5)
  | fmvDX   (rd rs1 : Reg5)
  deriving DecidableEq, Repr

/-- Exact 32-bit RV64D instruction encoder (matches `encode_fp_rvv.zed`). -/
def encodeRv64d : Rv64dInst → Word32
  | .faddD   rd rs1 rs2 rm => packRType OP_FP rd rm        rs1 rs2       F7_FADD_D
  | .fsubD   rd rs1 rs2 rm => packRType OP_FP rd rm        rs1 rs2       F7_FSUB_D
  | .fmulD   rd rs1 rs2 rm => packRType OP_FP rd rm        rs1 rs2       F7_FMUL_D
  | .fdivD   rd rs1 rs2 rm => packRType OP_FP rd rm        rs1 rs2       F7_FDIV_D
  | .fsgnjnD rd rs1 rs2    => packRType OP_FP rd RM_FSGNJN rs1 rs2       F7_FSGNJN_D
  | .fsqrtD  rd rs1     rm => packRType OP_FP rd rm        rs1 RS2_ZERO  F7_FSQRT_D
  | .fcvtLD  rd rs1     rm => packRType OP_FP rd rm        rs1 RS2_CVT_L F7_FCVT_L_D
  | .fcvtDL  rd rs1     rm => packRType OP_FP rd rm        rs1 RS2_CVT_L F7_FCVT_D_L
  | .fmvXD   rd rs1        => packRType OP_FP rd RM_FMV    rs1 RS2_ZERO  F7_FMV_X_D
  | .fmvDX   rd rs1        => packRType OP_FP rd RM_FMV    rs1 RS2_ZERO  F7_FMV_D_X

/-- Exact architectural 32-bit RV64D decoder (strictly validates `opcode`, `funct7`,
    fixed `rs2` selectors, and fixed `rm`/`funct3` selectors). -/
def decodeRv64d (w : Word32) : Option Rv64dInst :=
  if extractOpcode w != OP_FP then
    none
  else
    let rd  := extractRd w
    let rm  := extractRm w
    let rs1 := extractRs1 w
    let rs2 := extractRs2 w
    let f7  := extractFunct7 w
    if f7 == F7_FADD_D then
      some (.faddD rd rs1 rs2 rm)
    else if f7 == F7_FSUB_D then
      some (.fsubD rd rs1 rs2 rm)
    else if f7 == F7_FMUL_D then
      some (.fmulD rd rs1 rs2 rm)
    else if f7 == F7_FDIV_D then
      some (.fdivD rd rs1 rs2 rm)
    else if f7 == F7_FSGNJN_D then
      if rm == RM_FSGNJN then some (.fsgnjnD rd rs1 rs2) else none
    else if f7 == F7_FSQRT_D then
      if rs2 == RS2_ZERO then some (.fsqrtD rd rs1 rm) else none
    else if f7 == F7_FCVT_L_D then
      if rs2 == RS2_CVT_L then some (.fcvtLD rd rs1 rm) else none
    else if f7 == F7_FCVT_D_L then
      if rs2 == RS2_CVT_L then some (.fcvtDL rd rs1 rm) else none
    else if f7 == F7_FMV_X_D then
      if rs2 == RS2_ZERO && rm == RM_FMV then some (.fmvXD rd rs1) else none
    else if f7 == F7_FMV_D_X then
      if rs2 == RS2_ZERO && rm == RM_FMV then some (.fmvDX rd rs1) else none
    else
      none

/-- Rounding-mode validity predicate on an `Rv64dInst` (always holds for fixed-`funct3` ops). -/
def InstValidRm : Rv64dInst → Prop
  | .faddD   _ _ _ rm => ValidRm rm
  | .fsubD   _ _ _ rm => ValidRm rm
  | .fmulD   _ _ _ rm => ValidRm rm
  | .fdivD   _ _ _ rm => ValidRm rm
  | .fsgnjnD _ _ _    => True
  | .fsqrtD  _ _ rm   => ValidRm rm
  | .fcvtLD  _ _ rm   => ValidRm rm
  | .fcvtDL  _ _ rm   => ValidRm rm
  | .fmvXD   _ _      => True
  | .fmvDX   _ _      => True

/-- Decidable rounding-mode validity check for `Rv64dInst`. -/
def isInstValidRm : Rv64dInst → Bool
  | .faddD   _ _ _ rm => isValidRm rm
  | .fsubD   _ _ _ rm => isValidRm rm
  | .fmulD   _ _ _ rm => isValidRm rm
  | .fdivD   _ _ _ rm => isValidRm rm
  | .fsgnjnD _ _ _    => true
  | .fsqrtD  _ _ rm   => isValidRm rm
  | .fcvtLD  _ _ rm   => isValidRm rm
  | .fcvtDL  _ _ rm   => isValidRm rm
  | .fmvXD   _ _      => true
  | .fmvDX   _ _      => true

theorem isInstValidRm_iff (inst : Rv64dInst) : isInstValidRm inst = true ↔ InstValidRm inst := by
  cases inst <;> simp [isInstValidRm, InstValidRm, isValidRm_iff_ValidRm]

/-- Checked encoder rejecting reserved rounding modes `5` and `6` (mirrors `fp_rm` / `fp_un`). -/
def encodeRv64dChecked (inst : Rv64dInst) : Option Word32 :=
  if isInstValidRm inst then some (encodeRv64d inst) else none

/-- Checked decoder rejecting reserved rounding modes `5` and `6`. -/
def decodeRv64dChecked (w : Word32) : Option Rv64dInst :=
  match decodeRv64d w with
  | some inst => if isInstValidRm inst then some inst else none
  | none      => none

/-! ============================================================================
    Section 4: Exact Per-Instruction Bitfield Specification Theorems
    ============================================================================ -/

theorem faddD_bitfields (rd rs1 rs2 : Reg5) (rm : Rm3) :
    let w := encodeRv64d (.faddD rd rs1 rs2 rm)
    extractOpcode w = 0x53#7 ∧ extractFunct7 w = 0x01#7 ∧ extractFmt w = 0x1#2 ∧
    extractRs2 w = rs2 ∧ extractRs1 w = rs1 ∧ extractRm w = rm ∧ extractRd w = rd := by
  simp [encodeRv64d, OP_FP, F7_FADD_D,
    extractOpcode_packRType, extractFunct7_packRType, extractFmt_packRType,
    extractRs2_packRType, extractRs1_packRType, extractRm_packRType, extractRd_packRType]

theorem fsubD_bitfields (rd rs1 rs2 : Reg5) (rm : Rm3) :
    let w := encodeRv64d (.fsubD rd rs1 rs2 rm)
    extractOpcode w = 0x53#7 ∧ extractFunct7 w = 0x05#7 ∧ extractFmt w = 0x1#2 ∧
    extractRs2 w = rs2 ∧ extractRs1 w = rs1 ∧ extractRm w = rm ∧ extractRd w = rd := by
  simp [encodeRv64d, OP_FP, F7_FSUB_D,
    extractOpcode_packRType, extractFunct7_packRType, extractFmt_packRType,
    extractRs2_packRType, extractRs1_packRType, extractRm_packRType, extractRd_packRType]

theorem fmulD_bitfields (rd rs1 rs2 : Reg5) (rm : Rm3) :
    let w := encodeRv64d (.fmulD rd rs1 rs2 rm)
    extractOpcode w = 0x53#7 ∧ extractFunct7 w = 0x09#7 ∧ extractFmt w = 0x1#2 ∧
    extractRs2 w = rs2 ∧ extractRs1 w = rs1 ∧ extractRm w = rm ∧ extractRd w = rd := by
  simp [encodeRv64d, OP_FP, F7_FMUL_D,
    extractOpcode_packRType, extractFunct7_packRType, extractFmt_packRType,
    extractRs2_packRType, extractRs1_packRType, extractRm_packRType, extractRd_packRType]

theorem fdivD_bitfields (rd rs1 rs2 : Reg5) (rm : Rm3) :
    let w := encodeRv64d (.fdivD rd rs1 rs2 rm)
    extractOpcode w = 0x53#7 ∧ extractFunct7 w = 0x0D#7 ∧ extractFmt w = 0x1#2 ∧
    extractRs2 w = rs2 ∧ extractRs1 w = rs1 ∧ extractRm w = rm ∧ extractRd w = rd := by
  simp [encodeRv64d, OP_FP, F7_FDIV_D,
    extractOpcode_packRType, extractFunct7_packRType, extractFmt_packRType,
    extractRs2_packRType, extractRs1_packRType, extractRm_packRType, extractRd_packRType]

theorem fsgnjnD_bitfields (rd rs1 rs2 : Reg5) :
    let w := encodeRv64d (.fsgnjnD rd rs1 rs2)
    extractOpcode w = 0x53#7 ∧ extractFunct7 w = 0x11#7 ∧ extractFmt w = 0x1#2 ∧
    extractRs2 w = rs2 ∧ extractRs1 w = rs1 ∧ extractRm w = 1#3 ∧ extractRd w = rd := by
  simp [encodeRv64d, OP_FP, F7_FSGNJN_D, RM_FSGNJN,
    extractOpcode_packRType, extractFunct7_packRType, extractFmt_packRType,
    extractRs2_packRType, extractRs1_packRType, extractRm_packRType, extractRd_packRType]

theorem fsqrtD_bitfields (rd rs1 : Reg5) (rm : Rm3) :
    let w := encodeRv64d (.fsqrtD rd rs1 rm)
    extractOpcode w = 0x53#7 ∧ extractFunct7 w = 0x2D#7 ∧ extractFmt w = 0x1#2 ∧
    extractRs2 w = 0#5 ∧ extractRs1 w = rs1 ∧ extractRm w = rm ∧ extractRd w = rd := by
  simp [encodeRv64d, OP_FP, F7_FSQRT_D, RS2_ZERO,
    extractOpcode_packRType, extractFunct7_packRType, extractFmt_packRType,
    extractRs2_packRType, extractRs1_packRType, extractRm_packRType, extractRd_packRType]

theorem fcvtLD_bitfields (rd rs1 : Reg5) (rm : Rm3) :
    let w := encodeRv64d (.fcvtLD rd rs1 rm)
    extractOpcode w = 0x53#7 ∧ extractFunct7 w = 0x61#7 ∧ extractFmt w = 0x1#2 ∧
    extractRs2 w = 2#5 ∧ extractRs1 w = rs1 ∧ extractRm w = rm ∧ extractRd w = rd := by
  simp [encodeRv64d, OP_FP, F7_FCVT_L_D, RS2_CVT_L,
    extractOpcode_packRType, extractFunct7_packRType, extractFmt_packRType,
    extractRs2_packRType, extractRs1_packRType, extractRm_packRType, extractRd_packRType]

theorem fcvtDL_bitfields (rd rs1 : Reg5) (rm : Rm3) :
    let w := encodeRv64d (.fcvtDL rd rs1 rm)
    extractOpcode w = 0x53#7 ∧ extractFunct7 w = 0x69#7 ∧ extractFmt w = 0x1#2 ∧
    extractRs2 w = 2#5 ∧ extractRs1 w = rs1 ∧ extractRm w = rm ∧ extractRd w = rd := by
  simp [encodeRv64d, OP_FP, F7_FCVT_D_L, RS2_CVT_L,
    extractOpcode_packRType, extractFunct7_packRType, extractFmt_packRType,
    extractRs2_packRType, extractRs1_packRType, extractRm_packRType, extractRd_packRType]

theorem fmvXD_bitfields (rd rs1 : Reg5) :
    let w := encodeRv64d (.fmvXD rd rs1)
    extractOpcode w = 0x53#7 ∧ extractFunct7 w = 0x71#7 ∧ extractFmt w = 0x1#2 ∧
    extractRs2 w = 0#5 ∧ extractRs1 w = rs1 ∧ extractRm w = 0#3 ∧ extractRd w = rd := by
  simp [encodeRv64d, OP_FP, F7_FMV_X_D, RS2_ZERO, RM_FMV,
    extractOpcode_packRType, extractFunct7_packRType, extractFmt_packRType,
    extractRs2_packRType, extractRs1_packRType, extractRm_packRType, extractRd_packRType]

theorem fmvDX_bitfields (rd rs1 : Reg5) :
    let w := encodeRv64d (.fmvDX rd rs1)
    extractOpcode w = 0x53#7 ∧ extractFunct7 w = 0x79#7 ∧ extractFmt w = 0x1#2 ∧
    extractRs2 w = 0#5 ∧ extractRs1 w = rs1 ∧ extractRm w = 0#3 ∧ extractRd w = rd := by
  simp [encodeRv64d, OP_FP, F7_FMV_D_X, RS2_ZERO, RM_FMV,
    extractOpcode_packRType, extractFunct7_packRType, extractFmt_packRType,
    extractRs2_packRType, extractRs1_packRType, extractRm_packRType, extractRd_packRType]

/-- Every encoded RV64D instruction has `opcode = 0x53`, double-precision `fmt = 01`,
    and a `funct7` belonging to `validRv64dFunct7List`. -/
theorem encodeRv64d_universal_invariants (inst : Rv64dInst) :
    extractOpcode (encodeRv64d inst) = OP_FP ∧
    extractFmt (encodeRv64d inst) = FMT_D ∧
    ValidRv64dFunct7 (extractFunct7 (encodeRv64d inst)) := by
  cases inst with
  | faddD rd rs1 rs2 rm =>
    refine ⟨?_, ?_, ?_⟩
    · exact (faddD_bitfields rd rs1 rs2 rm).1
    · exact (faddD_bitfields rd rs1 rs2 rm).2.2.1
    · rw [(faddD_bitfields rd rs1 rs2 rm).2.1]; decide
  | fsubD rd rs1 rs2 rm =>
    refine ⟨?_, ?_, ?_⟩
    · exact (fsubD_bitfields rd rs1 rs2 rm).1
    · exact (fsubD_bitfields rd rs1 rs2 rm).2.2.1
    · rw [(fsubD_bitfields rd rs1 rs2 rm).2.1]; decide
  | fmulD rd rs1 rs2 rm =>
    refine ⟨?_, ?_, ?_⟩
    · exact (fmulD_bitfields rd rs1 rs2 rm).1
    · exact (fmulD_bitfields rd rs1 rs2 rm).2.2.1
    · rw [(fmulD_bitfields rd rs1 rs2 rm).2.1]; decide
  | fdivD rd rs1 rs2 rm =>
    refine ⟨?_, ?_, ?_⟩
    · exact (fdivD_bitfields rd rs1 rs2 rm).1
    · exact (fdivD_bitfields rd rs1 rs2 rm).2.2.1
    · rw [(fdivD_bitfields rd rs1 rs2 rm).2.1]; decide
  | fsgnjnD rd rs1 rs2 =>
    refine ⟨?_, ?_, ?_⟩
    · exact (fsgnjnD_bitfields rd rs1 rs2).1
    · exact (fsgnjnD_bitfields rd rs1 rs2).2.2.1
    · rw [(fsgnjnD_bitfields rd rs1 rs2).2.1]; decide
  | fsqrtD rd rs1 rm =>
    refine ⟨?_, ?_, ?_⟩
    · exact (fsqrtD_bitfields rd rs1 rm).1
    · exact (fsqrtD_bitfields rd rs1 rm).2.2.1
    · rw [(fsqrtD_bitfields rd rs1 rm).2.1]; decide
  | fcvtLD rd rs1 rm =>
    refine ⟨?_, ?_, ?_⟩
    · exact (fcvtLD_bitfields rd rs1 rm).1
    · exact (fcvtLD_bitfields rd rs1 rm).2.2.1
    · rw [(fcvtLD_bitfields rd rs1 rm).2.1]; decide
  | fcvtDL rd rs1 rm =>
    refine ⟨?_, ?_, ?_⟩
    · exact (fcvtDL_bitfields rd rs1 rm).1
    · exact (fcvtDL_bitfields rd rs1 rm).2.2.1
    · rw [(fcvtDL_bitfields rd rs1 rm).2.1]; decide
  | fmvXD rd rs1 =>
    refine ⟨?_, ?_, ?_⟩
    · exact (fmvXD_bitfields rd rs1).1
    · exact (fmvXD_bitfields rd rs1).2.2.1
    · rw [(fmvXD_bitfields rd rs1).2.1]; decide
  | fmvDX rd rs1 =>
    refine ⟨?_, ?_, ?_⟩
    · exact (fmvDX_bitfields rd rs1).1
    · exact (fmvDX_bitfields rd rs1).2.2.1
    · rw [(fmvDX_bitfields rd rs1).2.1]; decide

/-! ============================================================================
    Section 5: Round-Trip Decoding, Injectivity & Checked Rounding-Mode Soundness
    ============================================================================ -/

/-- All 10 RV64D `funct7` opcodes are pairwise distinct. -/
theorem validRv64dFunct7List_nodup : validRv64dFunct7List.Nodup := by
  decide

/-- All 12 RV64D `OP-FP` `funct7` opcodes are pairwise distinct. -/
theorem validAllRv64dOpFpFunct7List_nodup : validAllRv64dOpFpFunct7List.Nodup := by
  decide

/-- **Master Round-Trip Theorem (Encode -> Decode):**
    Decoding the 32-bit encoding of any RV64D instruction recovers the exact instruction. -/
theorem decode_encode_roundtrip (inst : Rv64dInst) :
    decodeRv64d (encodeRv64d inst) = some inst := by
  cases inst <;>
    simp [encodeRv64d, decodeRv64d,
      extractOpcode_packRType, extractRd_packRType, extractRm_packRType,
      extractRs1_packRType, extractRs2_packRType, extractFunct7_packRType,
      OP_FP, F7_FADD_D, F7_FSUB_D, F7_FMUL_D, F7_FDIV_D, F7_FSGNJN_D,
      F7_FSQRT_D, F7_FCVT_L_D, F7_FCVT_D_L, F7_FMV_X_D, F7_FMV_D_X,
      RS2_ZERO, RS2_CVT_L, RM_FMV, RM_FSGNJN]

/-- **Master Reverse Round-Trip Theorem (Decode -> Encode):**
    Re-encoding any successfully decoded 32-bit word reproduces the exact original 32-bit word. -/
theorem encode_decode_roundtrip (w : Word32) (inst : Rv64dInst)
    (h : decodeRv64d w = some inst) :
    encodeRv64d inst = w := by
  unfold decodeRv64d at h
  by_cases hopc : extractOpcode w = OP_FP
  · simp only [bne_iff_ne, ne_eq, hopc, not_true_eq_false, ↓reduceIte, beq_iff_eq] at h
    by_cases h1 : extractFunct7 w = F7_FADD_D
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      simpa [encodeRv64d, hopc, h1] using packRType_reconstruct w
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : extractFunct7 w = F7_FSUB_D
      · simp only [h2, ↓reduceIte, Option.some.injEq] at h
        subst h
        simpa [encodeRv64d, hopc, h2] using packRType_reconstruct w
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : extractFunct7 w = F7_FMUL_D
        · simp only [h3, ↓reduceIte, Option.some.injEq] at h
          subst h
          simpa [encodeRv64d, hopc, h3] using packRType_reconstruct w
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : extractFunct7 w = F7_FDIV_D
          · simp only [h4, ↓reduceIte, Option.some.injEq] at h
            subst h
            simpa [encodeRv64d, hopc, h4] using packRType_reconstruct w
          · simp only [h4, ↓reduceIte] at h
            by_cases h5 : extractFunct7 w = F7_FSGNJN_D
            · simp only [h5, ↓reduceIte] at h
              by_cases hrm : extractRm w = RM_FSGNJN
              · simp only [hrm, ↓reduceIte, Option.some.injEq] at h
                subst h
                simpa [encodeRv64d, hopc, h5, hrm] using packRType_reconstruct w
              · simp [hrm] at h
            · simp only [h5, ↓reduceIte] at h
              by_cases h6 : extractFunct7 w = F7_FSQRT_D
              · simp only [h6, ↓reduceIte] at h
                by_cases hrs2 : extractRs2 w = RS2_ZERO
                · simp only [hrs2, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  simpa [encodeRv64d, hopc, h6, hrs2] using packRType_reconstruct w
                · simp [hrs2] at h
              · simp only [h6, ↓reduceIte] at h
                by_cases h7 : extractFunct7 w = F7_FCVT_L_D
                · simp only [h7, ↓reduceIte] at h
                  by_cases hrs2 : extractRs2 w = RS2_CVT_L
                  · simp only [hrs2, ↓reduceIte, Option.some.injEq] at h
                    subst h
                    simpa [encodeRv64d, hopc, h7, hrs2] using packRType_reconstruct w
                  · simp [hrs2] at h
                · simp only [h7, ↓reduceIte] at h
                  by_cases h8 : extractFunct7 w = F7_FCVT_D_L
                  · simp only [h8, ↓reduceIte] at h
                    by_cases hrs2 : extractRs2 w = RS2_CVT_L
                    · simp only [hrs2, ↓reduceIte, Option.some.injEq] at h
                      subst h
                      simpa [encodeRv64d, hopc, h8, hrs2] using packRType_reconstruct w
                    · simp [hrs2] at h
                  · simp only [h8, ↓reduceIte] at h
                    by_cases h9 : extractFunct7 w = F7_FMV_X_D
                    · simp only [h9, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
                      by_cases hsub : extractRs2 w = RS2_ZERO ∧ extractRm w = RM_FMV
                      · rcases hsub with ⟨hrs2, hrm⟩
                        simp only [hrs2, hrm, and_self, ↓reduceIte, Option.some.injEq] at h
                        subst h
                        simpa [encodeRv64d, hopc, h9, hrs2, hrm] using packRType_reconstruct w
                      · simp [hsub] at h
                    · simp only [h9, ↓reduceIte] at h
                      by_cases h10 : extractFunct7 w = F7_FMV_D_X
                      · simp only [h10, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
                        by_cases hsub : extractRs2 w = RS2_ZERO ∧ extractRm w = RM_FMV
                        · rcases hsub with ⟨hrs2, hrm⟩
                          simp only [hrs2, hrm, and_self, ↓reduceIte, Option.some.injEq] at h
                          subst h
                          simpa [encodeRv64d, hopc, h10, hrs2, hrm] using packRType_reconstruct w
                        · simp [hsub] at h
                      · simp [h10] at h
  · simp [bne_iff_ne, hopc] at h

/-- **Injectivity Theorem:** distinct RV64D instructions never collide in 32-bit encoding space. -/
theorem encodeRv64d_injective {i1 i2 : Rv64dInst}
    (h : encodeRv64d i1 = encodeRv64d i2) : i1 = i2 := by
  have h1 := decode_encode_roundtrip i1
  have h2 := decode_encode_roundtrip i2
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- **Checked Encode -> Decode Round-Trip** (with valid rounding modes `0..=4` or `7`). -/
theorem decodeChecked_encodeChecked_roundtrip (inst : Rv64dInst) (hrm : InstValidRm inst) :
    encodeRv64dChecked inst = some (encodeRv64d inst) ∧
    decodeRv64dChecked (encodeRv64d inst) = some inst := by
  have hb : isInstValidRm inst = true := (isInstValidRm_iff inst).2 hrm
  constructor
  · simp [encodeRv64dChecked, hb]
  · simp [decodeRv64dChecked, decode_encode_roundtrip, hb]

/-- **Checked Decode -> Encode Round-Trip.** -/
theorem encodeChecked_decodeChecked_roundtrip (w : Word32) (inst : Rv64dInst)
    (h : decodeRv64dChecked w = some inst) :
    encodeRv64dChecked inst = some w ∧ InstValidRm inst := by
  unfold decodeRv64dChecked at h
  cases hdec : decodeRv64d w with
  | none => simp [hdec] at h
  | some i =>
    simp only [hdec] at h
    by_cases hb : isInstValidRm i = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h
      subst h
      have henc : encodeRv64d i = w := encode_decode_roundtrip w i hdec
      exact ⟨by simp [encodeRv64dChecked, hb, henc], (isInstValidRm_iff i).1 hb⟩
    · simp [hb] at h

/-! ============================================================================
    Section 6: Explicit Proof That `funct7 = 0x19` Is NOT Valid & Negative Controls
    ============================================================================ -/

/-- `funct7 = 0x19` is NOT in the verified 10-element RV64D `funct7` list. -/
theorem funct7_0x19_not_in_validRv64dFunct7List :
    F7_INVALID_0x19 ∉ validRv64dFunct7List := by
  decide

/-- `funct7 = 0x19` does NOT satisfy `ValidRv64dFunct7`. -/
theorem funct7_0x19_not_validRv64d : ¬ ValidRv64dFunct7 0x19#7 := by
  decide

/-- `funct7 = 0x19` is NOT even in the full 12-element RV64D `OP-FP` `funct7` set
    (including `fmin.d`/`fmax.d` `0x15` and `feq.d`/`flt.d`/`fle.d` `0x51`). -/
theorem funct7_0x19_not_in_allRv64dOpFp :
    ¬ ValidAllRv64dOpFpFunct7 0x19#7 := by
  decide

/-- No valid `Rv64dInst` can ever encode to a 32-bit word with `funct7 = 0x19`. -/
theorem encodeRv64d_funct7_ne_0x19 (inst : Rv64dInst) :
    extractFunct7 (encodeRv64d inst) ≠ 0x19#7 := by
  intro heq
  have hvalid : ValidRv64dFunct7 (extractFunct7 (encodeRv64d inst)) :=
    (encodeRv64d_universal_invariants inst).2.2
  rw [heq] at hvalid
  exact funct7_0x19_not_validRv64d hvalid

/-- Decoding any 32-bit word whose `funct7` is `0x19` MUST fail (`none`). -/
theorem decodeRv64d_rejects_funct7_0x19 (w : Word32) (h : extractFunct7 w = 0x19#7) :
    decodeRv64d w = none := by
  unfold decodeRv64d
  by_cases hopc : extractOpcode w = OP_FP
  · simp [hopc, h, F7_FADD_D, F7_FSUB_D, F7_FMUL_D, F7_FDIV_D, F7_FSGNJN_D,
      F7_FSQRT_D, F7_FCVT_L_D, F7_FCVT_D_L, F7_FMV_X_D, F7_FMV_D_X]
  · simp [bne_iff_ne, hopc]

/-- Explicitly constructing a packed `OP-FP` word with `funct7 = 0x19` always decodes to `none`. -/
theorem decodeRv64d_packRType_0x19_none (rd rs1 rs2 : Reg5) (rm : Rm3) :
    decodeRv64d (packRType OP_FP rd rm rs1 rs2 0x19#7) = none :=
  decodeRv64d_rejects_funct7_0x19 _ (extractFunct7_packRType OP_FP rd rm rs1 rs2 0x19#7)

/-- Fail-closed negative control: any non-`OP-FP` opcode decodes to `none`. -/
theorem decodeRv64d_rejects_wrong_opcode (w : Word32) (h : extractOpcode w ≠ OP_FP) :
    decodeRv64d w = none := by
  unfold decodeRv64d
  simp [bne_iff_ne, h]

/-- Fail-closed negative control: `fsqrt.d` with `rs2 ≠ 0` decodes to `none`. -/
theorem decodeRv64d_rejects_fsqrtD_bad_rs2 (rd rs1 rs2 : Reg5) (rm : Rm3)
    (h : rs2 ≠ 0#5) :
    decodeRv64d (packRType OP_FP rd rm rs1 rs2 F7_FSQRT_D) = none := by
  unfold decodeRv64d
  simp [extractOpcode_packRType, extractFunct7_packRType, extractRs2_packRType,
    F7_FADD_D, F7_FSUB_D, F7_FMUL_D, F7_FDIV_D, F7_FSGNJN_D, F7_FSQRT_D, RS2_ZERO, h]

/-- Fail-closed negative control: `fcvt.l.d` with `rs2 ≠ 2` decodes to `none`. -/
theorem decodeRv64d_rejects_fcvtLD_bad_rs2 (rd rs1 rs2 : Reg5) (rm : Rm3)
    (h : rs2 ≠ 2#5) :
    decodeRv64d (packRType OP_FP rd rm rs1 rs2 F7_FCVT_L_D) = none := by
  unfold decodeRv64d
  simp [extractOpcode_packRType, extractFunct7_packRType, extractRs2_packRType,
    F7_FADD_D, F7_FSUB_D, F7_FMUL_D, F7_FDIV_D, F7_FSGNJN_D, F7_FSQRT_D,
    F7_FCVT_L_D, RS2_CVT_L, h]

/-- Fail-closed negative control: `fcvt.d.l` with `rs2 ≠ 2` decodes to `none`. -/
theorem decodeRv64d_rejects_fcvtDL_bad_rs2 (rd rs1 rs2 : Reg5) (rm : Rm3)
    (h : rs2 ≠ 2#5) :
    decodeRv64d (packRType OP_FP rd rm rs1 rs2 F7_FCVT_D_L) = none := by
  unfold decodeRv64d
  simp [extractOpcode_packRType, extractFunct7_packRType, extractRs2_packRType,
    F7_FADD_D, F7_FSUB_D, F7_FMUL_D, F7_FDIV_D, F7_FSGNJN_D, F7_FSQRT_D,
    F7_FCVT_L_D, F7_FCVT_D_L, RS2_CVT_L, h]

/-- Fail-closed negative control: `fsgnjn.d` with `rm ≠ 1` decodes to `none`. -/
theorem decodeRv64d_rejects_fsgnjnD_bad_rm (rd rs1 rs2 : Reg5) (rm : Rm3)
    (h : rm ≠ 1#3) :
    decodeRv64d (packRType OP_FP rd rm rs1 rs2 F7_FSGNJN_D) = none := by
  unfold decodeRv64d
  simp [extractOpcode_packRType, extractFunct7_packRType, extractRm_packRType,
    F7_FADD_D, F7_FSUB_D, F7_FMUL_D, F7_FDIV_D, F7_FSGNJN_D, RM_FSGNJN, h]

/-- Fail-closed negative control: `fmv.x.d` with `rs2 ≠ 0 ∨ rm ≠ 0` decodes to `none`. -/
theorem decodeRv64d_rejects_fmvXD_bad_subfields (rd rs1 rs2 : Reg5) (rm : Rm3)
    (h : rs2 ≠ 0#5 ∨ rm ≠ 0#3) :
    decodeRv64d (packRType OP_FP rd rm rs1 rs2 F7_FMV_X_D) = none := by
  unfold decodeRv64d
  have hfalse : ((rs2 == RS2_ZERO) && (rm == RM_FMV)) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, RS2_ZERO, RM_FMV]
    exact h
  simp [extractOpcode_packRType, extractFunct7_packRType, extractRs2_packRType,
    extractRm_packRType, F7_FADD_D, F7_FSUB_D, F7_FMUL_D, F7_FDIV_D, F7_FSGNJN_D,
    F7_FSQRT_D, F7_FCVT_L_D, F7_FCVT_D_L, F7_FMV_X_D, hfalse]

/-- Fail-closed negative control: `fmv.d.x` with `rs2 ≠ 0 ∨ rm ≠ 0` decodes to `none`. -/
theorem decodeRv64d_rejects_fmvDX_bad_subfields (rd rs1 rs2 : Reg5) (rm : Rm3)
    (h : rs2 ≠ 0#5 ∨ rm ≠ 0#3) :
    decodeRv64d (packRType OP_FP rd rm rs1 rs2 F7_FMV_D_X) = none := by
  unfold decodeRv64d
  have hfalse : ((rs2 == RS2_ZERO) && (rm == RM_FMV)) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, RS2_ZERO, RM_FMV]
    exact h
  simp [extractOpcode_packRType, extractFunct7_packRType, extractRs2_packRType,
    extractRm_packRType, F7_FADD_D, F7_FSUB_D, F7_FMUL_D, F7_FDIV_D, F7_FSGNJN_D,
    F7_FSQRT_D, F7_FCVT_L_D, F7_FCVT_D_L, F7_FMV_X_D, F7_FMV_D_X, hfalse]

/-- Fail-closed negative control: reserved rounding mode `5#3` is rejected by checked encoder. -/
theorem encodeRv64dChecked_rejects_reserved_rm_5 (rd rs1 : Reg5) :
    encodeRv64dChecked (.fsqrtD rd rs1 5#3) = none := by
  simp [encodeRv64dChecked, isInstValidRm, isValidRm, RM_DYN]

/-- Fail-closed negative control: reserved rounding mode `6#3` is rejected by checked encoder. -/
theorem encodeRv64dChecked_rejects_reserved_rm_6 (rd rs1 : Reg5) :
    encodeRv64dChecked (.fcvtLD rd rs1 6#3) = none := by
  simp [encodeRv64dChecked, isInstValidRm, isValidRm, RM_DYN]

/-! ============================================================================
    Section 7: Concrete 32-Bit RISC-V Spec Encoding Witnesses (`rfl` Checked)
    ============================================================================ -/

theorem witness_fadd_d :
    encodeRv64d (.faddD 1#5 2#5 3#5 RM_RNE) = 0x023100D3#32 := rfl

theorem witness_fsub_d :
    encodeRv64d (.fsubD 4#5 5#5 6#5 RM_RTZ) = 0x0A629253#32 := rfl

theorem witness_fmul_d :
    encodeRv64d (.fmulD 7#5 8#5 9#5 RM_DYN) = 0x129473D3#32 := rfl

theorem witness_fdiv_d :
    encodeRv64d (.fdivD 10#5 11#5 12#5 RM_RDN) = 0x1AC5A553#32 := rfl

theorem witness_fsgnjn_d :
    encodeRv64d (.fsgnjnD 13#5 14#5 15#5) = 0x22F716D3#32 := rfl

theorem witness_fsqrt_d :
    encodeRv64d (.fsqrtD 16#5 17#5 RM_DYN) = 0x5A08F853#32 := rfl

theorem witness_fcvt_l_d :
    encodeRv64d (.fcvtLD 10#5 11#5 RM_RTZ) = 0xC2259553#32 := rfl

theorem witness_fcvt_d_l :
    encodeRv64d (.fcvtDL 12#5 13#5 RM_DYN) = 0xD226F653#32 := rfl

theorem witness_fmv_x_d :
    encodeRv64d (.fmvXD 14#5 15#5) = 0xE2078753#32 := rfl

theorem witness_fmv_d_x :
    encodeRv64d (.fmvDX 16#5 17#5) = 0xF2088853#32 := rfl

end ZedVerify.Rv64FpCvtSqrtEncodeSound
