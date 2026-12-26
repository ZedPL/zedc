/-
  Wave 86 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ArmCortexMThumb2EncodingRoundtripSound.lean

  ARM Cortex-M Thumb-2 16/32-Bit Instruction Encoding/Decoding Roundtrip &
  PC-Relative Branch Range Soundness:
  Formalizes `zed/backend/mcu_cortex_m/encode.zed` (ARMv7E-M Thumb-1 / Thumb-2
  instruction encoding, decoding, prefix-free variable-length framing, little-endian
  byte-stream serialization, and PC-relative branch target semantics), proving:
    1. Exact architectural bitfield packing/unpacking and 16-bit halfword bounds
       for all 32 canonical Cortex-M Thumb-1 (16-bit) and Thumb-2 (32-bit)
       instructions (`MOVS`, `CMP`, `ADDS`, `SUBS`, `LSLS`, `LSRS`, `ASRS`,
       `ANDS`, `EORS`, `ORRS`, `MULS`, `MOV` high, `LDR`, `STR`, `PUSH`, `POP`,
       `BX`, `B<c>`, `B`, `NOP`, `WFI`, `BKPT`, `MOVW`, `MOVT`, `BL`, `SDIV`,
       `UDIV`, `MLA`, `VADD.F32`, `VMUL.F32`).
    2. Prefix-free 16/32-bit instruction width discrimination:
       `isThumb2Prefix hw1 = false` for every valid 16-bit Thumb-1 encoding and
       `isThumb2Prefix hw1 = true` for every valid 32-bit Thumb-2 encoding
       (`hw1[15:11] ∈ {0b11101, 0b11110, 0b11111}`).
    3. Universal single-instruction roundtrip (`decodeEncoded(encodeCmInst i) = some i`)
       for all well-formed instructions, including the ARMv7-M `BL` sign-XORed
       `S`/`J1`/`J2` 24-bit displacement involution, and fail-closed rejection
       (`encodeCmInst i = .invalid`) for every ill-formed instruction.
    4. Universal mixed 16/32-bit little-endian byte-stream serialization roundtrip
       (`decodeStream(encodeStream prog) = some prog`) with even byte-length
       and halfword PC alignment preservation.
    5. Exact PC-relative branch range & target semantics for `B<c>` (`[-256, 254]`),
       `B` (`[-2048, 2046]`), and `BL` (`[-16777216, 16777214]`) with ARMv7-M
       `PC + 4` pipeline offset, halfword alignment, Thumb `LR` LSB=1 return-
       address invariant, and small-step branch execution preservation.
    6. Constructive positive end-to-end mixed-width routine witness and 6 concrete
       negative-control counterexample/refutation theorems.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/ArmCortexMThumb2EncodingRoundtripSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/ArmCortexMThumb2EncodingRoundtripSound.lean
-/

namespace ZedVerify.ArmCortexMThumb2EncodingRoundtripSound

/-! ## Section 1: Architectural Constants & Bitfield Primitives -/

/-- Instruction byte widths: 2 bytes for 16-bit Thumb-1, 4 bytes for 32-bit Thumb-2. -/
def WIDTH_T16 : Nat := 2
def WIDTH_T32 : Nat := 4

/-- Architectural Thumb-2 32-bit prefix threshold on `hw1[15:11]` (`29 = 0b11101`). -/
def T32_PREFIX_MIN : Nat := 29

/-- Special ARM Cortex-M general-purpose register indices. -/
def REG_R12 : Nat := 12
def REG_SP  : Nat := 13
def REG_LR  : Nat := 14
def REG_PC  : Nat := 15

/-- Maximum valid conditional branch condition code (`0..13`; excludes `AL=14`, `NV=15`). -/
def COND_MAX : Nat := 13

/-- Maximum byte offset for Thumb-1 `LDR`/`STR` immediate (`31 * 4 = 124`). -/
def LDR_OFF_MAX : Nat := 124

/-- PC-relative signed byte displacement limits for `B<c>`, `B`, and `BL`. -/
def BCOND_MIN   : Int := -256
def BCOND_MAX   : Int := 254
def BUNCOND_MIN : Int := -2048
def BUNCOND_MAX : Int := 2046
def BL_MIN      : Int := -16777216
def BL_MAX      : Int := 16777214

/-- Halfword sign thresholds for signed branch decoding (`2^7`, `2^10`, `2^23`). -/
def BCOND_SIGN   : Nat := 128
def BUNCOND_SIGN : Nat := 1024
def BL_SIGN      : Nat := 8388608

/-- Architectural opcode base patterns and decode masks (matching `encode.zed`). -/
def PAT_T16_LSL      : Nat := 0x0000
def PAT_T16_LSR      : Nat := 0x0800
def PAT_T16_ASR      : Nat := 0x1000
def PAT_T16_ADD_REG  : Nat := 0x1800
def PAT_T16_SUB_REG  : Nat := 0x1A00
def PAT_T16_ADD_IMM3 : Nat := 0x1C00
def PAT_T16_SUB_IMM3 : Nat := 0x1E00
def PAT_T16_MOV_IMM  : Nat := 0x2000
def PAT_T16_CMP_IMM  : Nat := 0x2800
def PAT_T16_AND_REG  : Nat := 0x4000
def PAT_T16_EOR_REG  : Nat := 0x4040
def PAT_T16_ORR_REG  : Nat := 0x4300
def PAT_T16_MUL_REG  : Nat := 0x4340
def PAT_T16_MOV_HI   : Nat := 0x4600
def PAT_T16_BX       : Nat := 0x4700
def PAT_T16_STR_IMM  : Nat := 0x6000
def PAT_T16_LDR_IMM  : Nat := 0x6800
def PAT_T16_PUSH     : Nat := 0xB400
def PAT_T16_POP      : Nat := 0xBC00
def PAT_T16_BKPT     : Nat := 0xBE00
def PAT_T16_NOP      : Nat := 0xBF00
def PAT_T16_WFI      : Nat := 0xBF30
def PAT_T16_B_COND   : Nat := 0xD000
def PAT_T16_B_UNCOND : Nat := 0xE000

def MASK_TOP4  : Nat := 0xF000
def MASK_TOP5  : Nat := 0xF800
def MASK_TOP7  : Nat := 0xFE00
def MASK_TOP8  : Nat := 0xFF00
def MASK_TOP10 : Nat := 0xFFC0
def MASK_BX    : Nat := 0xFF87

def PAT_T32_MOVW  : Nat := 0xF240
def PAT_T32_MOVT  : Nat := 0xF2C0
def MASK_T32_MOV  : Nat := 0xFBF0
def PAT_T32_BL1   : Nat := 0xF000
def PAT_T32_BL2   : Nat := 0xD000
def PAT_T32_SDIV  : Nat := 0xFB90
def PAT_T32_UDIV  : Nat := 0xFBB0
def PAT_T32_DIV2  : Nat := 0xF0F0
def PAT_T32_MLA1  : Nat := 0xFB00
def MASK_T32_MLA1 : Nat := 0xFFF0
def MASK_T32_MLA2 : Nat := 0x00F0
def PAT_T32_VADD  : Nat := 0xEE30
def PAT_T32_VMUL  : Nat := 0xEE20
def MASK_T32_VFP1 : Nat := 0xFFB0
def PAT_T32_VFP2  : Nat := 0x0A00
def MASK_T32_VFP2 : Nat := 0x0F50

/-- Unsigned bitfield extraction `(w >>> sh) &&& m`. -/
def bf (w sh m : Nat) : Nat := (w >>> sh) &&& m

/-- ARMv7-M 32-bit Thumb-2 prefix predicate (`hw1[15:11] ∈ {29, 30, 31}`). -/
def isThumb2Prefix (hw1 : Nat) : Bool :=
  decide (bf hw1 11 31 ≥ T32_PREFIX_MIN)

/-- Register class predicates matching `encode.zed`. -/
def okLo (r : Nat) : Bool := decide (r < 8)
def okHi (r : Nat) : Bool := decide (r < 16)
def okT32Reg (r : Nat) : Bool := decide (r ≤ REG_R12 ∨ r = REG_LR)
def okSReg (r : Nat) : Bool := decide (r < 32)
def okCond (c : Nat) : Bool := decide (c ≤ COND_MAX)

/-- Signed halfword-aligned displacement range check. -/
def okBranchDisp (lo hi : Int) (imm : Int) : Bool :=
  decide (lo ≤ imm ∧ imm ≤ hi ∧ imm % 2 = 0)

/-- Encodes a signed even displacement `imm ∈ [-2*sign, 2*sign - 2]` into its
    two's-complement halfword unsigned field `u ∈ [0, 2*sign - 1]`. -/
def encodeSignedHalf (sign : Nat) (imm : Int) : Nat :=
  if imm / 2 < 0 then (imm / 2 + (2 * sign : Int)).toNat else (imm / 2).toNat

/-- Decodes a two's-complement halfword unsigned field `u ∈ [0, 2*sign - 1]`
    back into a signed even byte displacement `imm ∈ [-2*sign, 2*sign - 2]`. -/
def decodeSignedHalf (sign : Nat) (u : Nat) : Int :=
  if u ≥ sign then ((u : Int) - (2 * sign : Int)) * 2 else (u : Int) * 2

theorem encodeSignedHalf_lt (sign : Nat) (imm : Int)
    (hlo : -(2 * sign : Int) ≤ imm) (hhi : imm ≤ (2 * sign : Int) - 2) :
    encodeSignedHalf sign imm < 2 * sign := by
  unfold encodeSignedHalf
  split <;> omega

theorem decodeSignedHalf_encodeSignedHalf (sign : Nat) (imm : Int)
    (hlo : -(2 * sign : Int) ≤ imm) (hhi : imm ≤ (2 * sign : Int) - 2)
    (heven : imm % 2 = 0) :
    decodeSignedHalf sign (encodeSignedHalf sign imm) = imm := by
  unfold decodeSignedHalf encodeSignedHalf
  split <;> split <;> omega

theorem decodeSignedHalf_bounds (sign u : Nat) (hu : u < 2 * sign) :
    -(2 * sign : Int) ≤ decodeSignedHalf sign u ∧
    decodeSignedHalf sign u ≤ (2 * sign : Int) - 2 ∧
    decodeSignedHalf sign u % 2 = 0 := by
  unfold decodeSignedHalf
  split <;> omega

/-- General bit-level helper: `x < 2^k` implies `x.testBit i = false` for `i ≥ k`. -/
theorem testBit_false_of_lt_pow2 {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) :
    x.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi)

/-- General bit-level helper: `(x &&& (2^k - 1)).testBit i`. -/
theorem testBit_and_mask (x k i : Nat) :
    (x &&& (2 ^ k - 1)).testBit i = (decide (i < k) && x.testBit i) := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_comm]

/-- General bit-level helper: `(bf w sh (2^k - 1)).testBit i`. -/
theorem testBit_bf_mask (w sh k i : Nat) :
    (bf w sh (2 ^ k - 1)).testBit i = (decide (i < k) && w.testBit (i + sh)) := by
  unfold bf
  rw [testBit_and_mask, Nat.testBit_shiftRight, Nat.add_comm]

/-- Literal-mask bit-extraction lemmas (eliminates definitional `change` overhead). -/
private theorem tb_and_1    (x i : Nat) : (x &&& 1).testBit i    = (decide (i < 1)  && x.testBit i) := testBit_and_mask x 1 i
private theorem tb_and_7    (x i : Nat) : (x &&& 7).testBit i    = (decide (i < 3)  && x.testBit i) := testBit_and_mask x 3 i
private theorem tb_and_15   (x i : Nat) : (x &&& 15).testBit i   = (decide (i < 4)  && x.testBit i) := testBit_and_mask x 4 i
private theorem tb_and_255  (x i : Nat) : (x &&& 255).testBit i  = (decide (i < 8)  && x.testBit i) := testBit_and_mask x 8 i
private theorem tb_and_511  (x i : Nat) : (x &&& 511).testBit i  = (decide (i < 9)  && x.testBit i) := testBit_and_mask x 9 i
private theorem tb_and_1023 (x i : Nat) : (x &&& 1023).testBit i = (decide (i < 10) && x.testBit i) := testBit_and_mask x 10 i
private theorem tb_and_2047 (x i : Nat) : (x &&& 2047).testBit i = (decide (i < 11) && x.testBit i) := testBit_and_mask x 11 i

private theorem tb_bf_1    (w s i : Nat) : (bf w s 1).testBit i    = (decide (i < 1)  && w.testBit (i + s)) := testBit_bf_mask w s 1 i
private theorem tb_bf_7    (w s i : Nat) : (bf w s 7).testBit i    = (decide (i < 3)  && w.testBit (i + s)) := testBit_bf_mask w s 3 i
private theorem tb_bf_15   (w s i : Nat) : (bf w s 15).testBit i   = (decide (i < 4)  && w.testBit (i + s)) := testBit_bf_mask w s 4 i
private theorem tb_bf_31   (w s i : Nat) : (bf w s 31).testBit i   = (decide (i < 5)  && w.testBit (i + s)) := testBit_bf_mask w s 5 i
private theorem tb_bf_255  (w s i : Nat) : (bf w s 255).testBit i  = (decide (i < 8)  && w.testBit (i + s)) := testBit_bf_mask w s 8 i
private theorem tb_bf_1023 (w s i : Nat) : (bf w s 1023).testBit i = (decide (i < 10) && w.testBit (i + s)) := testBit_bf_mask w s 10 i

/-- General bit-level helper: `(x ||| y) < 2^k` when `x < 2^k` and `y < 2^k`. -/
theorem lor_lt_two_pow {x y k : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    (x ||| y) < 2 ^ k :=
  Nat.or_lt_two_pow hx hy

/-- General bit-level helper: `(x <<< s) < 2^(k + s)` when `x < 2^k`. -/
theorem shiftLeft_lt_two_pow {x s k : Nat} (hx : x < 2 ^ k) :
    (x <<< s) < 2 ^ (k + s) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos s)

/-- ARMv7-M `BL` 1-bit sign-XOR involution: `1 ^^^ ((1 ^^^ (b ^^^ s)) ^^^ s) = b` for `b, s < 2`. -/
theorem bl_jbit_involution (b s : Nat) (hb : b < 2) (hs : s < 2) :
    (1 ^^^ ((1 ^^^ (b ^^^ s)) ^^^ s)) = b := by
  have hb' : b = 0 ∨ b = 1 := by omega
  have hs' : s = 0 ∨ s = 1 := by omega
  rcases hb' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-! ## Section 2: Canonical Cortex-M Instruction IR & Well-Formedness -/

/-- Canonical structured representation of all 32 ARM Cortex-M Thumb-1/Thumb-2
    instructions from `zed/backend/mcu_cortex_m/encode.zed`. -/
inductive CmInst where
  -- 16-bit Thumb-1 instructions (width = 2)
  | movImm  (rd imm8 : Nat)
  | cmpImm  (rn imm8 : Nat)
  | addImm3 (rd rn imm3 : Nat)
  | subImm3 (rd rn imm3 : Nat)
  | addReg  (rd rn rm : Nat)
  | subReg  (rd rn rm : Nat)
  | lslImm  (rd rm imm5 : Nat)
  | lsrImm  (rd rm imm5 : Nat)
  | asrImm  (rd rm imm5 : Nat)
  | andReg  (rd rm : Nat)
  | eorReg  (rd rm : Nat)
  | orrReg  (rd rm : Nat)
  | mulReg  (rd rm : Nat)
  | movHi   (rd rm : Nat)
  | ldrImm  (rd rn imm : Nat)
  | strImm  (rd rn imm : Nat)
  | push    (mask9 : Nat)
  | pop     (mask9 : Nat)
  | bx      (rm : Nat)
  | bCond   (cond : Nat) (imm : Int)
  | bUncond (imm : Int)
  | nop
  | wfi
  | bkpt    (imm8 : Nat)
  -- 32-bit Thumb-2 instructions (width = 4)
  | movw    (rd imm16 : Nat)
  | movt    (rd imm16 : Nat)
  | bl      (imm : Int)
  | sdiv    (rd rn rm : Nat)
  | udiv    (rd rn rm : Nat)
  | mla     (rd rn rm ra : Nat)
  | vaddF32 (sd sn sm : Nat)
  | vmulF32 (sd sn sm : Nat)
  deriving DecidableEq, Repr

/-- Encoded machine instruction result (fail-closed `.invalid`, 16-bit `.t16`, or 32-bit `.t32`). -/
inductive EncodedInst where
  | invalid
  | t16 (hw1 : Nat)
  | t32 (hw1 hw2 : Nat)
  deriving DecidableEq, Repr

/-- Architectural byte width of a canonical `CmInst` (2 for Thumb-1, 4 for Thumb-2). -/
def CmInst.byteWidth : CmInst → Nat
  | .movw _ _ | .movt _ _ | .bl _ | .sdiv _ _ _ | .udiv _ _ _
  | .mla _ _ _ _ | .vaddF32 _ _ _ | .vmulF32 _ _ _ => WIDTH_T32
  | _ => WIDTH_T16

/-- Whether a `CmInst` is a 32-bit Thumb-2 instruction. -/
def CmInst.isWide (i : CmInst) : Bool := decide (i.byteWidth = WIDTH_T32)

/-- Architectural well-formedness predicate for `CmInst` (exact operand & alignment invariants). -/
def CmInst.WellFormed : CmInst → Prop
  | .movImm rd imm8      => rd < 8 ∧ imm8 < 256
  | .cmpImm rn imm8      => rn < 8 ∧ imm8 < 256
  | .addImm3 rd rn imm3  => rd < 8 ∧ rn < 8 ∧ imm3 < 8
  | .subImm3 rd rn imm3  => rd < 8 ∧ rn < 8 ∧ imm3 < 8
  | .addReg rd rn rm     => rd < 8 ∧ rn < 8 ∧ rm < 8
  | .subReg rd rn rm     => rd < 8 ∧ rn < 8 ∧ rm < 8
  | .lslImm rd rm imm5   => rd < 8 ∧ rm < 8 ∧ 1 ≤ imm5 ∧ imm5 < 32
  | .lsrImm rd rm imm5   => rd < 8 ∧ rm < 8 ∧ 1 ≤ imm5 ∧ imm5 < 32
  | .asrImm rd rm imm5   => rd < 8 ∧ rm < 8 ∧ 1 ≤ imm5 ∧ imm5 < 32
  | .andReg rd rm        => rd < 8 ∧ rm < 8
  | .eorReg rd rm        => rd < 8 ∧ rm < 8
  | .orrReg rd rm        => rd < 8 ∧ rm < 8
  | .mulReg rd rm        => rd < 8 ∧ rm < 8
  | .movHi rd rm         => rd < 16 ∧ rm < 16 ∧ ¬(rd = REG_PC ∧ rm = REG_PC)
  | .ldrImm rd rn imm    => rd < 8 ∧ rn < 8 ∧ imm ≤ LDR_OFF_MAX ∧ imm % 4 = 0
  | .strImm rd rn imm    => rd < 8 ∧ rn < 8 ∧ imm ≤ LDR_OFF_MAX ∧ imm % 4 = 0
  | .push mask9          => 1 ≤ mask9 ∧ mask9 < 512
  | .pop mask9           => 1 ≤ mask9 ∧ mask9 < 512
  | .bx rm               => rm < 16 ∧ rm ≠ REG_PC
  | .bCond cond imm      => cond ≤ COND_MAX ∧ BCOND_MIN ≤ imm ∧ imm ≤ BCOND_MAX ∧ imm % 2 = 0
  | .bUncond imm         => BUNCOND_MIN ≤ imm ∧ imm ≤ BUNCOND_MAX ∧ imm % 2 = 0
  | .nop                 => True
  | .wfi                 => True
  | .bkpt imm8           => imm8 < 256
  | .movw rd imm16       => (rd ≤ REG_R12 ∨ rd = REG_LR) ∧ imm16 < 65536
  | .movt rd imm16       => (rd ≤ REG_R12 ∨ rd = REG_LR) ∧ imm16 < 65536
  | .bl imm              => BL_MIN ≤ imm ∧ imm ≤ BL_MAX ∧ imm % 2 = 0
  | .sdiv rd rn rm       => (rd ≤ REG_R12 ∨ rd = REG_LR) ∧ (rn ≤ REG_R12 ∨ rn = REG_LR) ∧
                            (rm ≤ REG_R12 ∨ rm = REG_LR)
  | .udiv rd rn rm       => (rd ≤ REG_R12 ∨ rd = REG_LR) ∧ (rn ≤ REG_R12 ∨ rn = REG_LR) ∧
                            (rm ≤ REG_R12 ∨ rm = REG_LR)
  | .mla rd rn rm ra     => (rd ≤ REG_R12 ∨ rd = REG_LR) ∧ (rn ≤ REG_R12 ∨ rn = REG_LR) ∧
                            (rm ≤ REG_R12 ∨ rm = REG_LR) ∧ (ra ≤ REG_R12 ∨ ra = REG_LR)
  | .vaddF32 sd sn sm    => sd < 32 ∧ sn < 32 ∧ sm < 32
  | .vmulF32 sd sn sm    => sd < 32 ∧ sn < 32 ∧ sm < 32

/-! ## Section 3: Exact Bit-Level Encoder & Decoder -/

/-- Packs a 3-field Thumb-1 ALU/shift/load-store halfword `base | a<<6 | rn<<3 | rd`. -/
def packT16 (base a rn rd : Nat) : EncodedInst :=
  .t16 (base ||| (a <<< 6) ||| (rn <<< 3) ||| rd)

/-- Encodes any canonical `CmInst` into its exact 16-bit Thumb-1 or 32-bit Thumb-2
    machine halfword(s), returning `.invalid` fail-closed on any operand violation. -/
def encodeCmInst : CmInst → EncodedInst
  | .movImm rd imm8 =>
      if okLo rd && decide (imm8 < 256) then .t16 (PAT_T16_MOV_IMM ||| (rd <<< 8) ||| imm8)
      else .invalid
  | .cmpImm rn imm8 =>
      if okLo rn && decide (imm8 < 256) then .t16 (PAT_T16_CMP_IMM ||| (rn <<< 8) ||| imm8)
      else .invalid
  | .addImm3 rd rn imm3 =>
      if okLo rd && okLo rn && okLo imm3 then packT16 PAT_T16_ADD_IMM3 imm3 rn rd
      else .invalid
  | .subImm3 rd rn imm3 =>
      if okLo rd && okLo rn && okLo imm3 then packT16 PAT_T16_SUB_IMM3 imm3 rn rd
      else .invalid
  | .addReg rd rn rm =>
      if okLo rd && okLo rn && okLo rm then packT16 PAT_T16_ADD_REG rm rn rd
      else .invalid
  | .subReg rd rn rm =>
      if okLo rd && okLo rn && okLo rm then packT16 PAT_T16_SUB_REG rm rn rd
      else .invalid
  | .lslImm rd rm imm5 =>
      if okLo rd && okLo rm && decide (1 ≤ imm5 ∧ imm5 < 32) then packT16 PAT_T16_LSL imm5 rm rd
      else .invalid
  | .lsrImm rd rm imm5 =>
      if okLo rd && okLo rm && decide (1 ≤ imm5 ∧ imm5 < 32) then packT16 PAT_T16_LSR imm5 rm rd
      else .invalid
  | .asrImm rd rm imm5 =>
      if okLo rd && okLo rm && decide (1 ≤ imm5 ∧ imm5 < 32) then packT16 PAT_T16_ASR imm5 rm rd
      else .invalid
  | .andReg rd rm =>
      if okLo rd && okLo rm then .t16 (PAT_T16_AND_REG ||| (rm <<< 3) ||| rd) else .invalid
  | .eorReg rd rm =>
      if okLo rd && okLo rm then .t16 (PAT_T16_EOR_REG ||| (rm <<< 3) ||| rd) else .invalid
  | .orrReg rd rm =>
      if okLo rd && okLo rm then .t16 (PAT_T16_ORR_REG ||| (rm <<< 3) ||| rd) else .invalid
  | .mulReg rd rm =>
      if okLo rd && okLo rm then .t16 (PAT_T16_MUL_REG ||| (rm <<< 3) ||| rd) else .invalid
  | .movHi rd rm =>
      if okHi rd && okHi rm && !(decide (rd = REG_PC ∧ rm = REG_PC)) then
        let d := (bf rd 3 1) <<< 7
        .t16 (PAT_T16_MOV_HI ||| d ||| (rm <<< 3) ||| (rd &&& 7))
      else .invalid
  | .ldrImm rd rn imm =>
      if okLo rd && okLo rn && decide (imm ≤ LDR_OFF_MAX ∧ imm % 4 = 0) then
        packT16 PAT_T16_LDR_IMM (bf imm 2 31) rn rd
      else .invalid
  | .strImm rd rn imm =>
      if okLo rd && okLo rn && decide (imm ≤ LDR_OFF_MAX ∧ imm % 4 = 0) then
        packT16 PAT_T16_STR_IMM (bf imm 2 31) rn rd
      else .invalid
  | .push mask9 =>
      if decide (1 ≤ mask9 ∧ mask9 < 512) then .t16 (PAT_T16_PUSH ||| mask9) else .invalid
  | .pop mask9 =>
      if decide (1 ≤ mask9 ∧ mask9 < 512) then .t16 (PAT_T16_POP ||| mask9) else .invalid
  | .bx rm =>
      if okHi rm && decide (rm ≠ REG_PC) then .t16 (PAT_T16_BX ||| (rm <<< 3)) else .invalid
  | .bCond cond imm =>
      if okCond cond && okBranchDisp BCOND_MIN BCOND_MAX imm then
        let u8 := encodeSignedHalf BCOND_SIGN imm
        .t16 (PAT_T16_B_COND ||| (cond <<< 8) ||| u8)
      else .invalid
  | .bUncond imm =>
      if okBranchDisp BUNCOND_MIN BUNCOND_MAX imm then
        let u11 := encodeSignedHalf BUNCOND_SIGN imm
        .t16 (PAT_T16_B_UNCOND ||| u11)
      else .invalid
  | .nop => .t16 PAT_T16_NOP
  | .wfi => .t16 PAT_T16_WFI
  | .bkpt imm8 =>
      if decide (imm8 < 256) then .t16 (PAT_T16_BKPT ||| imm8) else .invalid
  | .movw rd imm16 =>
      if okT32Reg rd && decide (imm16 < 65536) then
        let h1 := PAT_T32_MOVW ||| ((bf imm16 11 1) <<< 10) ||| (bf imm16 12 15)
        let h2 := ((bf imm16 8 7) <<< 12) ||| (rd <<< 8) ||| (imm16 &&& 255)
        .t32 h1 h2
      else .invalid
  | .movt rd imm16 =>
      if okT32Reg rd && decide (imm16 < 65536) then
        let h1 := PAT_T32_MOVT ||| ((bf imm16 11 1) <<< 10) ||| (bf imm16 12 15)
        let h2 := ((bf imm16 8 7) <<< 12) ||| (rd <<< 8) ||| (imm16 &&& 255)
        .t32 h1 h2
      else .invalid
  | .bl imm =>
      if okBranchDisp BL_MIN BL_MAX imm then
        let u24 := encodeSignedHalf BL_SIGN imm
        let s   := bf u24 23 1
        let i1  := bf u24 22 1
        let i2  := bf u24 21 1
        let j1  := 1 ^^^ (i1 ^^^ s)
        let j2  := 1 ^^^ (i2 ^^^ s)
        let h1  := PAT_T32_BL1 ||| (s <<< 10) ||| (bf u24 11 1023)
        let h2  := PAT_T32_BL2 ||| (j1 <<< 13) ||| (j2 <<< 11) ||| (u24 &&& 2047)
        .t32 h1 h2
      else .invalid
  | .sdiv rd rn rm =>
      if okT32Reg rd && okT32Reg rn && okT32Reg rm then
        .t32 (PAT_T32_SDIV ||| rn) (PAT_T32_DIV2 ||| (rd <<< 8) ||| rm)
      else .invalid
  | .udiv rd rn rm =>
      if okT32Reg rd && okT32Reg rn && okT32Reg rm then
        .t32 (PAT_T32_UDIV ||| rn) (PAT_T32_DIV2 ||| (rd <<< 8) ||| rm)
      else .invalid
  | .mla rd rn rm ra =>
      if okT32Reg rd && okT32Reg rn && okT32Reg rm && okT32Reg ra then
        .t32 (PAT_T32_MLA1 ||| rn) ((ra <<< 12) ||| (rd <<< 8) ||| rm)
      else .invalid
  | .vaddF32 sd sn sm =>
      if okSReg sd && okSReg sn && okSReg sm then
        let h1 := PAT_T32_VADD ||| ((sd &&& 1) <<< 6) ||| (bf sn 1 15)
        let h2 := PAT_T32_VFP2 ||| ((bf sd 1 15) <<< 12) ||| ((sn &&& 1) <<< 7) |||
                  ((sm &&& 1) <<< 5) ||| (bf sm 1 15)
        .t32 h1 h2
      else .invalid
  | .vmulF32 sd sn sm =>
      if okSReg sd && okSReg sn && okSReg sm then
        let h1 := PAT_T32_VMUL ||| ((sd &&& 1) <<< 6) ||| (bf sn 1 15)
        let h2 := PAT_T32_VFP2 ||| ((bf sd 1 15) <<< 12) ||| ((sn &&& 1) <<< 7) |||
                  ((sm &&& 1) <<< 5) ||| (bf sm 1 15)
        .t32 h1 h2
      else .invalid

/-- Decodes a 16-bit Thumb-1 halfword into `Option CmInst`. -/
def decodeT16 (hw : Nat) : Option CmInst :=
  let w    := hw &&& 0xFFFF
  let r0   := w &&& 7
  let r3   := bf w 3 7
  let r6   := bf w 6 7
  let r8   := bf w 8 7
  let imm5 := bf w 6 31
  let imm8 := w &&& 255
  let t4   := w &&& MASK_TOP4
  let t5   := w &&& MASK_TOP5
  let t7   := w &&& MASK_TOP7
  let t8   := w &&& MASK_TOP8
  let t10  := w &&& MASK_TOP10
  if w == PAT_T16_NOP then some .nop
  else if w == PAT_T16_WFI then some .wfi
  else if t8 == PAT_T16_BKPT then some (.bkpt imm8)
  else if t5 == PAT_T16_MOV_IMM then some (.movImm r8 imm8)
  else if t5 == PAT_T16_CMP_IMM then some (.cmpImm r8 imm8)
  else if t7 == PAT_T16_ADD_REG then some (.addReg r0 r3 r6)
  else if t7 == PAT_T16_SUB_REG then some (.subReg r0 r3 r6)
  else if t7 == PAT_T16_ADD_IMM3 then some (.addImm3 r0 r3 r6)
  else if t7 == PAT_T16_SUB_IMM3 then some (.subImm3 r0 r3 r6)
  else if t5 == PAT_T16_LSL && decide (imm5 ≥ 1) then some (.lslImm r0 r3 imm5)
  else if t5 == PAT_T16_LSR && decide (imm5 ≥ 1) then some (.lsrImm r0 r3 imm5)
  else if t5 == PAT_T16_ASR && decide (imm5 ≥ 1) then some (.asrImm r0 r3 imm5)
  else if t10 == PAT_T16_AND_REG then some (.andReg r0 r3)
  else if t10 == PAT_T16_EOR_REG then some (.eorReg r0 r3)
  else if t10 == PAT_T16_ORR_REG then some (.orrReg r0 r3)
  else if t10 == PAT_T16_MUL_REG then some (.mulReg r0 r3)
  else if t8 == PAT_T16_MOV_HI then
    let rd := ((bf w 7 1) <<< 3) ||| r0
    let rm := bf w 3 15
    if decide (rd = REG_PC ∧ rm = REG_PC) then none else some (.movHi rd rm)
  else if (w &&& MASK_BX) == PAT_T16_BX then
    let rm := bf w 3 15
    if decide (rm = REG_PC) then none else some (.bx rm)
  else if t5 == PAT_T16_LDR_IMM then some (.ldrImm r0 r3 (imm5 <<< 2))
  else if t5 == PAT_T16_STR_IMM then some (.strImm r0 r3 (imm5 <<< 2))
  else if t7 == PAT_T16_PUSH then
    let m9 := w &&& 511
    if decide (m9 ≥ 1) then some (.push m9) else none
  else if t7 == PAT_T16_POP then
    let m9 := w &&& 511
    if decide (m9 ≥ 1) then some (.pop m9) else none
  else if t4 == PAT_T16_B_COND then
    let c := bf w 8 15
    if okCond c then some (.bCond c (decodeSignedHalf BCOND_SIGN imm8)) else none
  else if t5 == PAT_T16_B_UNCOND then
    some (.bUncond (decodeSignedHalf BUNCOND_SIGN (w &&& 2047)))
  else none

/-- Decodes a 32-bit Thumb-2 halfword pair `(hw1, hw2)` into `Option CmInst`. -/
def decodeT32 (hw1Raw hw2Raw : Nat) : Option CmInst :=
  let h1   := hw1Raw &&& 0xFFFF
  let h2   := hw2Raw &&& 0xFFFF
  let rd   := bf h2 8 15
  let rn   := h1 &&& 15
  let rm   := h2 &&& 15
  let mm   := h1 &&& MASK_T32_MOV
  let mlaM := h1 &&& MASK_T32_MLA1
  let vfpM := h1 &&& MASK_T32_VFP1
  if (mm == PAT_T32_MOVW || mm == PAT_T32_MOVT) && (h2 &&& 0x8000) == 0 then
    let imm16 := (rn <<< 12) ||| ((bf h1 10 1) <<< 11) ||| ((bf h2 12 7) <<< 8) ||| (h2 &&& 255)
    if okT32Reg rd then
      if mm == PAT_T32_MOVW then some (.movw rd imm16) else some (.movt rd imm16)
    else none
  else if (h1 &&& MASK_TOP5) == PAT_T32_BL1 && (h2 &&& PAT_T32_BL2) == PAT_T32_BL2 then
    let s   := bf h1 10 1
    let i1  := 1 ^^^ ((bf h2 13 1) ^^^ s)
    let i2  := 1 ^^^ ((bf h2 11 1) ^^^ s)
    let u24 := (s <<< 23) ||| (i1 <<< 22) ||| (i2 <<< 21) ||| ((h1 &&& 1023) <<< 11) ||| (h2 &&& 2047)
    some (.bl (decodeSignedHalf BL_SIGN u24))
  else if (mlaM == PAT_T32_SDIV || mlaM == PAT_T32_UDIV) && (h2 &&& PAT_T32_DIV2) == PAT_T32_DIV2 then
    if okT32Reg rd && okT32Reg rn && okT32Reg rm then
      if mlaM == PAT_T32_SDIV then some (.sdiv rd rn rm) else some (.udiv rd rn rm)
    else none
  else if mlaM == PAT_T32_MLA1 && (h2 &&& MASK_T32_MLA2) == 0 then
    let ra := bf h2 12 15
    if okT32Reg rd && okT32Reg rn && okT32Reg rm && okT32Reg ra then
      some (.mla rd rn rm ra)
    else none
  else if (vfpM == PAT_T32_VADD || vfpM == PAT_T32_VMUL) && (h2 &&& MASK_T32_VFP2) == PAT_T32_VFP2 then
    let sd := ((bf h2 12 15) <<< 1) ||| (bf h1 6 1)
    let sn := (rn <<< 1) ||| (bf h2 7 1)
    let sm := (rm <<< 1) ||| (bf h2 5 1)
    if vfpM == PAT_T32_VADD then some (.vaddF32 sd sn sm) else some (.vmulF32 sd sn sm)
  else none

/-- Dispatches decoding from an `EncodedInst` using `isThumb2Prefix`. -/
def decodeEncoded : EncodedInst → Option CmInst
  | .invalid     => none
  | .t16 hw1     => if isThumb2Prefix hw1 then none else decodeT16 hw1
  | .t32 hw1 hw2 => if isThumb2Prefix hw1 then decodeT32 hw1 hw2 else none

/-! ## Section 4: Universal Bitfield Lemmas, Bounds & Prefix Discrimination -/

private theorem bf_low_eq {x k : Nat} (hx : x < 2 ^ k) : x &&& (2 ^ k - 1) = x := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_and_mask]
  by_cases hi : i < k
  · simp [hi]
  · have hx0 : x.testBit i = false := testBit_false_of_lt_pow2 hx (by omega)
    simp [hi, hx0]

private theorem and_65535_eq {x : Nat} (hx : x < 65536) : x &&& 0xFFFF = x :=
  bf_low_eq (k := 16) hx

private theorem lor_shiftRight_of_lt {a b sh : Nat} (hb : b < 2 ^ sh) :
    (a ||| b) >>> sh = a >>> sh := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_or]
  have hbf : b.testBit (sh + i) = false := testBit_false_of_lt_pow2 hb (by omega)
  simp [hbf]

/-- Universal disjoint-mask lemma: if `m &&& (2^k - 1) = 0` and `p < 2^k`, then `(base ||| p) &&& m = base &&& m`. -/
private theorem and_mask_of_lt {base p k m : Nat}
    (hm : m &&& (2 ^ k - 1) = 0) (hp : p < 2 ^ k) :
    (base ||| p) &&& m = base &&& m := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or]
  cases hmi : m.testBit i
  · simp
  · have hi : k ≤ i := by
      if hlt : i < k then
        have h0 : (m &&& (2 ^ k - 1)).testBit i = false := by rw [hm]; simp
        rw [testBit_and_mask] at h0
        simp [hlt, hmi] at h0
      else omega
    have hp0 : p.testBit i = false := testBit_false_of_lt_pow2 hp hi
    simp [hp0]

/-- Universal disjoint-bitmask lemma: if `m &&& pm = 0` and `p &&& pm = p`, then `(base ||| p) &&& m = base &&& m`. -/
private theorem and_mask_of_disjoint {base p m pm : Nat}
    (hdisj : m &&& pm = 0) (hp : p &&& pm = p) :
    (base ||| p) &&& m = base &&& m := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or]
  cases hmi : m.testBit i
  · simp
  · have hpm0 : pm.testBit i = false := by
      have h0 : (m &&& pm).testBit i = false := by rw [hdisj]; simp
      rw [Nat.testBit_and, hmi] at h0
      simpa using h0
    have hp0 : p.testBit i = false := by
      have h1 := congrArg (fun x => x.testBit i) hp
      rw [Nat.testBit_and, hpm0, Bool.and_false] at h1
      exact h1.symm
    simp [hp0]

private theorem testBit_false_of_and_zero {base k i : Nat}
    (h : base &&& (2 ^ k - 1) = 0) (hi : i < k) : base.testBit i = false := by
  have h0 : (base &&& (2 ^ k - 1)).testBit i = false := by rw [h]; simp
  rw [testBit_and_mask] at h0
  simp [hi] at h0
  exact h0

private theorem isThumb2Prefix_lor_lt2048 {base payload : Nat} (hp : payload < 2048) :
    isThumb2Prefix (base ||| payload) = isThumb2Prefix base := by
  unfold isThumb2Prefix bf
  rw [lor_shiftRight_of_lt (sh := 11) hp]

private theorem isThumb2Prefix_lt_0xE800 {hw : Nat} (h : hw < 0xE800) :
    isThumb2Prefix hw = false := by
  unfold isThumb2Prefix bf T32_PREFIX_MIN
  have h1 : hw >>> 11 < 29 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have h2 : (hw >>> 11) &&& 31 ≤ hw >>> 11 := Nat.and_le_left
  simp only [decide_eq_false_iff_not]
  omega

private theorem isThumb2Prefix_ge_0xE800 {hw : Nat} (hlo : 0xE800 ≤ hw) (hhi : hw < 65536) :
    isThumb2Prefix hw = true := by
  unfold isThumb2Prefix bf T32_PREFIX_MIN
  have h1 : hw >>> 11 ≥ 29 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have h2 : hw >>> 11 < 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have h3 : (hw >>> 11) &&& 31 = hw >>> 11 := bf_low_eq (k := 5) h2
  rw [h3]
  simp only [decide_eq_true_eq]
  omega

private theorem hw_lt_65536_lor {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    (a ||| b) < 65536 :=
  lor_lt_two_pow (k := 16) ha hb

private theorem le_lor_left (a b : Nat) : a ≤ a ||| b := Nat.left_le_or

/-- Pack-3 bitfield extraction lemmas for 9-bit payload instructions (`base &&& 511 = 0`, `a < 8`). -/
private theorem packT16_fields9 {base a rn rd : Nat}
    (hbase : base < 65536) (hbaseLow : base &&& (2 ^ 9 - 1) = 0)
    (ha : a < 8) (hrn : rn < 8) (hrd : rd < 8) :
    let w := base ||| (a <<< 6) ||| (rn <<< 3) ||| rd
    w < 65536 ∧ w &&& 7 = rd ∧ bf w 3 7 = rn ∧ bf w 6 7 = a := by
  intro w
  have ha_lt512 : (a <<< 6) < 2 ^ 9 := shiftLeft_lt_two_pow (k := 3) (s := 6) ha
  have hrn_lt64 : (rn <<< 3) < 2 ^ 6 := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn
  have hw_lt : w < 65536 :=
    hw_lt_65536_lor (hw_lt_65536_lor (hw_lt_65536_lor hbase (by omega)) (by omega)) (by omega)
  have hw_r0 : w &&& 7 = rd := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_and_7]
    by_cases hi : i < 3
    · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : base.testBit i = false := testBit_false_of_and_zero hbaseLow (by omega)
      simp [hba, show ¬(6 ≤ i) by omega, show ¬(3 ≤ i) by omega]
    · have hrd0 : rd.testBit i = false := testBit_false_of_lt_pow2 (k := 3) hrd (by omega)
      simp [hi, hrd0]
  have hw_r3 : bf w 3 7 = rn := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_7]
    by_cases hi : i < 3
    · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : base.testBit (i + 3) = false := testBit_false_of_and_zero hbaseLow (by omega)
      have hrd0 : rd.testBit (i + 3) = false := testBit_false_of_lt_pow2 (k := 3) hrd (by omega)
      have hsub : i + 3 - 3 = i := by omega
      simp [hba, hrd0, hsub, show ¬(6 ≤ i + 3) by omega, show 3 ≤ i + 3 by omega]
    · have hrn0 : rn.testBit i = false := testBit_false_of_lt_pow2 (k := 3) hrn (by omega)
      simp [hi, hrn0]
  have hw_a : bf w 6 7 = a := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_7]
    by_cases hi : i < 3
    · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : base.testBit (i + 6) = false := testBit_false_of_and_zero hbaseLow (by omega)
      have hrd0 : rd.testBit (i + 6) = false := testBit_false_of_lt_pow2 (k := 3) hrd (by omega)
      have hrn0 : rn.testBit (i + 3) = false := testBit_false_of_lt_pow2 (k := 3) hrn (by omega)
      have hsub6 : i + 6 - 6 = i := by omega
      have hsub3 : i + 6 - 3 = i + 3 := by omega
      simp [hba, hrd0, hsub6, hsub3, hrn0, show 6 ≤ i + 6 by omega, show 3 ≤ i + 6 by omega]
    · have ha0 : a.testBit i = false := testBit_false_of_lt_pow2 (k := 3) ha (by omega)
      simp [hi, ha0]
  exact ⟨hw_lt, hw_r0, hw_r3, hw_a⟩

/-- Pack-3 bitfield extraction lemmas for `packT16 base a rn rd` (`base &&& 2047 = 0`). -/
private theorem packT16_fields {base a rn rd : Nat}
    (hbase : base < 65536) (hbaseLow : base &&& (2 ^ 11 - 1) = 0)
    (ha : a < 32) (hrn : rn < 8) (hrd : rd < 8) :
    let w := base ||| (a <<< 6) ||| (rn <<< 3) ||| rd
    w < 65536 ∧
    w &&& 7 = rd ∧
    bf w 3 7 = rn ∧
    bf w 6 31 = a ∧
    (a < 8 → bf w 6 7 = a) ∧
    w &&& MASK_TOP5 = base &&& MASK_TOP5 := by
  intro w
  have ha_lt2048 : (a <<< 6) < 2 ^ 11 := shiftLeft_lt_two_pow (k := 5) (s := 6) ha
  have hrn_lt64  : (rn <<< 3) < 2 ^ 6 := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn
  have hw_lt : w < 65536 :=
    hw_lt_65536_lor (hw_lt_65536_lor (hw_lt_65536_lor hbase (by omega)) (by omega)) (by omega)
  have hw_r0 : w &&& 7 = rd := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_and_7]
    by_cases hi : i < 3
    · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : base.testBit i = false := testBit_false_of_and_zero hbaseLow (by omega)
      simp [hba, show ¬(6 ≤ i) by omega, show ¬(3 ≤ i) by omega]
    · have hrd0 : rd.testBit i = false := testBit_false_of_lt_pow2 (k := 3) hrd (by omega)
      simp [hi, hrd0]
  have hw_r3 : bf w 3 7 = rn := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_7]
    by_cases hi : i < 3
    · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : base.testBit (i + 3) = false := testBit_false_of_and_zero hbaseLow (by omega)
      have hrd0 : rd.testBit (i + 3) = false := testBit_false_of_lt_pow2 (k := 3) hrd (by omega)
      have hsub : i + 3 - 3 = i := by omega
      simp [hba, hrd0, hsub, show ¬(6 ≤ i + 3) by omega, show 3 ≤ i + 3 by omega]
    · have hrn0 : rn.testBit i = false := testBit_false_of_lt_pow2 (k := 3) hrn (by omega)
      simp [hi, hrn0]
  have hw_a : bf w 6 31 = a := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_31]
    by_cases hi : i < 5
    · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : base.testBit (i + 6) = false := testBit_false_of_and_zero hbaseLow (by omega)
      have hrd0 : rd.testBit (i + 6) = false := testBit_false_of_lt_pow2 (k := 3) hrd (by omega)
      have hrn0 : rn.testBit (i + 3) = false := testBit_false_of_lt_pow2 (k := 3) hrn (by omega)
      have hsub6 : i + 6 - 6 = i := by omega
      have hsub3 : i + 6 - 3 = i + 3 := by omega
      simp [hba, hrd0, hsub6, hsub3, hrn0, show 6 ≤ i + 6 by omega, show 3 ≤ i + 6 by omega]
    · have ha0 : a.testBit i = false := testBit_false_of_lt_pow2 (k := 5) ha (by omega)
      simp [hi, ha0]
  have hw_a3 : a < 8 → bf w 6 7 = a := by
    intro ha3
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_7]
    by_cases hi : i < 3
    · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : base.testBit (i + 6) = false := testBit_false_of_and_zero hbaseLow (by omega)
      have hrd0 : rd.testBit (i + 6) = false := testBit_false_of_lt_pow2 (k := 3) hrd (by omega)
      have hrn0 : rn.testBit (i + 3) = false := testBit_false_of_lt_pow2 (k := 3) hrn (by omega)
      have hsub6 : i + 6 - 6 = i := by omega
      have hsub3 : i + 6 - 3 = i + 3 := by omega
      simp [hba, hrd0, hsub6, hsub3, hrn0, show 6 ≤ i + 6 by omega, show 3 ≤ i + 6 by omega]
    · have ha0 : a.testBit i = false := testBit_false_of_lt_pow2 (k := 3) ha3 (by omega)
      simp [hi, ha0]
  have hw_t5 : w &&& MASK_TOP5 = base &&& MASK_TOP5 := by
    have hp : ((a <<< 6) ||| (rn <<< 3) ||| rd) < 2 ^ 11 :=
      lor_lt_two_pow (k := 11) (lor_lt_two_pow (k := 11) ha_lt2048 (by omega)) (by omega)
    have hassoc : w = base ||| ((a <<< 6) ||| (rn <<< 3) ||| rd) := by simp [w, Nat.or_assoc]
    rw [hassoc]
    exact and_mask_of_lt (k := 11) (by decide) hp
  exact ⟨hw_lt, hw_r0, hw_r3, hw_a, hw_a3, hw_t5⟩

/-- Theorem: `MOVW` / `MOVT` 16-bit immediate split & reassembly is an exact identity. -/
theorem movwt_imm16_roundtrip (base rd imm16 : Nat)
    (hbase : base = PAT_T32_MOVW ∨ base = PAT_T32_MOVT)
    (hrd : rd < 16) (himm : imm16 < 65536) :
    let h1 := base ||| ((bf imm16 11 1) <<< 10) ||| (bf imm16 12 15)
    let h2 := ((bf imm16 8 7) <<< 12) ||| (rd <<< 8) ||| (imm16 &&& 255)
    h1 < 65536 ∧ h2 < 65536 ∧
    isThumb2Prefix h1 = true ∧
    (h1 &&& MASK_T32_MOV) = base ∧
    (h2 &&& 0x8000) = 0 ∧
    bf h2 8 15 = rd ∧
    (((h1 &&& 15) <<< 12) ||| ((bf h1 10 1) <<< 11) ||| ((bf h2 12 7) <<< 8) ||| (h2 &&& 255)) = imm16 := by
  intro h1 h2
  have hbf1_lt : bf imm16 11 1 < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hbf4_lt : bf imm16 12 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hbf3_lt : bf imm16 8 7 < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hlo8_lt : (imm16 &&& 255) < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h1_lt : h1 < 65536 := by
    have hb : base < 65536 := by rcases hbase with rfl | rfl <;> decide
    have ha : ((bf imm16 11 1) <<< 10) < 65536 := by
      have := shiftLeft_lt_two_pow (k := 1) (s := 10) hbf1_lt; omega
    exact hw_lt_65536_lor (hw_lt_65536_lor hb ha) (by omega)
  have h2_lt32768 : h2 < 32768 := by
    have ha : ((bf imm16 8 7) <<< 12) < 2 ^ 15 := shiftLeft_lt_two_pow (k := 3) (s := 12) hbf3_lt
    have hb : (rd <<< 8) < 2 ^ 15 := by have := shiftLeft_lt_two_pow (k := 4) (s := 8) hrd; omega
    exact lor_lt_two_pow (k := 15) (lor_lt_two_pow (k := 15) ha hb) (by omega)
  have h2_lt : h2 < 65536 := by omega
  have h1_pref : isThumb2Prefix h1 = true := by
    apply isThumb2Prefix_ge_0xE800 _ h1_lt
    have hb : 0xE800 ≤ base := by rcases hbase with rfl | rfl <;> decide
    exact Nat.le_trans hb (Nat.le_trans (le_lor_left base _) (le_lor_left _ _))
  have h1_mask : h1 &&& MASK_T32_MOV = base := by
    have hp_mask : (((bf imm16 11 1) <<< 10) ||| bf imm16 12 15) &&& 0x040F =
                   (((bf imm16 11 1) <<< 10) ||| bf imm16 12 15) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hi4 : i < 4
      · have hpm : (0x040F : Nat).testBit i = true := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> decide
        simp [hpm]
      · by_cases hi10 : i = 10
        · subst hi10
          have hpm10 : (0x040F : Nat).testBit 10 = true := by decide
          simp [hpm10]
        · have hb1 : (decide (10 ≤ i) && (bf imm16 11 1).testBit (i - 10)) = false := by
            by_cases h10 : 10 ≤ i
            · have hbf10 : (bf imm16 11 1).testBit (i - 10) = false :=
                testBit_false_of_lt_pow2 (k := 1) hbf1_lt (by omega)
              simp [h10, hbf10]
            · simp [h10]
          have hb4 : (bf imm16 12 15).testBit i = false :=
            testBit_false_of_lt_pow2 (k := 4) hbf4_lt (by omega)
          simp [hb1, hb4]
    have hassoc : h1 = base ||| (((bf imm16 11 1) <<< 10) ||| bf imm16 12 15) := by
      simp [h1, Nat.or_assoc]
    rw [hassoc, and_mask_of_disjoint (pm := 0x040F) (by decide) hp_mask]
    rcases hbase with rfl | rfl <;> decide
  have h2_hi0 : h2 &&& 0x8000 = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi : i = 15
    · subst hi
      have h0 : h2.testBit 15 = false := testBit_false_of_lt_pow2 (k := 15) h2_lt32768 (by omega)
      simp [h0]
    · have hbit : (0x8000 : Nat).testBit i = false := by
        change (2 ^ 15).testBit i = false
        rw [Nat.testBit_two_pow]; simp [Ne.symm hi]
      simp [hbit]
  have h2_rd : bf h2 8 15 = rd := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_15]
    by_cases hi : i < 4
    · simp only [h2, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hlow : (imm16 &&& 255).testBit (i + 8) = false :=
        testBit_false_of_lt_pow2 (k := 8) hlo8_lt (by omega)
      have hsub : i + 8 - 8 = i := by omega
      simp [hlow, hsub, show ¬(12 ≤ i + 8) by omega, show 8 ≤ i + 8 by omega]
    · have hrd0 : rd.testBit i = false := testBit_false_of_lt_pow2 (k := 4) hrd (by omega)
      simp [hi, hrd0]
  have himm_eq :
      (((h1 &&& 15) <<< 12) ||| ((bf h1 10 1) <<< 11) ||| ((bf h2 12 7) <<< 8) ||| (h2 &&& 255)) = imm16 := by
    have h1_lo4 : h1 &&& 15 = bf imm16 12 15 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_and_15, tb_bf_15]
      by_cases hi : i < 4
      · simp only [h1, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, tb_bf_15]
        have hb0 : base.testBit i = false := by
          rcases hbase with rfl | rfl
          · exact testBit_false_of_and_zero (k := 4) (by decide) hi
          · exact testBit_false_of_and_zero (k := 4) (by decide) hi
        simp [hb0, show ¬(10 ≤ i) by omega]
      · simp [hi]
    have h1_b10 : bf h1 10 1 = bf imm16 11 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_bf_1, tb_bf_1]
      by_cases hi : i < 1
      · have hi0 : i = 0 := by omega
        subst hi0
        simp only [h1, Nat.testBit_or, Nat.testBit_shiftLeft, tb_bf_1]
        have hb10 : base.testBit 10 = false := by rcases hbase with rfl | rfl <;> decide
        have hbf4 : (bf imm16 12 15).testBit 10 = false :=
          testBit_false_of_lt_pow2 (k := 4) hbf4_lt (by omega)
        simp [hb10, hbf4]
      · simp [hi]
    have h2_b12 : bf h2 12 7 = bf imm16 8 7 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_bf_7, tb_bf_7]
      by_cases hi : i < 3
      · simp only [h2, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, tb_bf_7]
        have hrd0 : rd.testBit (i + 4) = false := testBit_false_of_lt_pow2 (k := 4) hrd (by omega)
        have hlow : (imm16 &&& 255).testBit (i + 12) = false :=
          testBit_false_of_lt_pow2 (k := 8) hlo8_lt (by omega)
        have hsub12 : i + 12 - 12 = i := by omega
        have hsub8  : i + 12 - 8 = i + 4 := by omega
        simp [hrd0, hlow, hsub12, hsub8, hi, show 12 ≤ i + 12 by omega, show 8 ≤ i + 12 by omega]
      · simp [hi]
    have h2_lo8 : h2 &&& 255 = imm16 &&& 255 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_and_255, tb_and_255]
      by_cases hi : i < 8
      · simp only [h2, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, tb_and_255]
        simp [show ¬(12 ≤ i) by omega, show ¬(8 ≤ i) by omega]
      · simp [hi]
    rw [h1_lo4, h1_b10, h2_b12, h2_lo8]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, tb_bf_15, tb_bf_1, tb_bf_7, tb_and_255]
    by_cases h8 : i < 8
    · simp [h8, show ¬(12 ≤ i) by omega, show ¬(11 ≤ i) by omega, show ¬(8 ≤ i) by omega]
    · by_cases h11 : i < 11
      · have hsub : i - 8 + 8 = i := by omega
        simp [h8, hsub, show ¬(12 ≤ i) by omega, show ¬(11 ≤ i) by omega,
              show 8 ≤ i by omega, show i - 8 < 3 by omega]
      · by_cases h12 : i < 12
        · have hi11 : i = 11 := by omega
          subst hi11; simp
        · by_cases h16 : i < 16
          · have hsub : i - 12 + 12 = i := by omega
            simp [hsub, show 12 ≤ i by omega, show i - 12 < 4 by omega,
                  show ¬(i - 11 < 1) by omega, show ¬(i - 8 < 3) by omega, show ¬(i < 8) by omega]
          · have h0 : imm16.testBit i = false := testBit_false_of_lt_pow2 (k := 16) himm (by omega)
            simp [h0, show ¬(i - 12 < 4) by omega, show ¬(i - 11 < 1) by omega,
                  show ¬(i - 8 < 3) by omega, show ¬(i < 8) by omega]
  exact ⟨h1_lt, h2_lt, h1_pref, h1_mask, h2_hi0, h2_rd, himm_eq⟩

/-- Theorem: ARMv7-M 32-bit `BL` sign-XORed `S`/`J1`/`J2`/`imm10`/`imm11` bitfield roundtrip. -/
theorem bl_u24_roundtrip (u24 : Nat) (hu : u24 < 16777216) :
    let s  := bf u24 23 1
    let i1 := bf u24 22 1
    let i2 := bf u24 21 1
    let j1 := 1 ^^^ (i1 ^^^ s)
    let j2 := 1 ^^^ (i2 ^^^ s)
    let h1 := PAT_T32_BL1 ||| (s <<< 10) ||| (bf u24 11 1023)
    let h2 := PAT_T32_BL2 ||| (j1 <<< 13) ||| (j2 <<< 11) ||| (u24 &&& 2047)
    h1 < 65536 ∧ h2 < 65536 ∧
    isThumb2Prefix h1 = true ∧
    (h1 &&& MASK_TOP5) = PAT_T32_BL1 ∧
    (h2 &&& PAT_T32_BL2) = PAT_T32_BL2 ∧
    (h2 &&& 0x8000 ≠ 0) ∧
    let s'  := bf h1 10 1
    let i1' := 1 ^^^ ((bf h2 13 1) ^^^ s')
    let i2' := 1 ^^^ ((bf h2 11 1) ^^^ s')
    ((s' <<< 23) ||| (i1' <<< 22) ||| (i2' <<< 21) ||| ((h1 &&& 1023) <<< 11) ||| (h2 &&& 2047)) = u24 := by
  intro s i1 i2 j1 j2 h1 h2
  have hs_lt  : s < 2  := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hi1_lt : i1 < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hi2_lt : i2 < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hj1_lt : j1 < 2 :=
    Nat.xor_lt_two_pow (n := 1) (by decide) (Nat.xor_lt_two_pow (n := 1) hi1_lt hs_lt)
  have hj2_lt : j2 < 2 :=
    Nat.xor_lt_two_pow (n := 1) (by decide) (Nat.xor_lt_two_pow (n := 1) hi2_lt hs_lt)
  have himm10_lt : bf u24 11 1023 < 1024 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have himm11_lt : (u24 &&& 2047) < 2048 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h1_lt : h1 < 65536 :=
    hw_lt_65536_lor (hw_lt_65536_lor (by decide) (by have := shiftLeft_lt_two_pow (k := 1) (s := 10) hs_lt; omega)) (by omega)
  have h2_lt : h2 < 65536 :=
    hw_lt_65536_lor (hw_lt_65536_lor (hw_lt_65536_lor (by decide)
      (by have := shiftLeft_lt_two_pow (k := 1) (s := 13) hj1_lt; omega))
      (by have := shiftLeft_lt_two_pow (k := 1) (s := 11) hj2_lt; omega)) (by omega)
  have h1_pref : isThumb2Prefix h1 = true := by
    apply isThumb2Prefix_ge_0xE800 _ h1_lt
    exact Nat.le_trans (by decide : 0xE800 ≤ PAT_T32_BL1) (Nat.le_trans (le_lor_left _ _) (le_lor_left _ _))
  have h1_top5 : h1 &&& MASK_TOP5 = PAT_T32_BL1 := by
    have hp : ((s <<< 10) ||| bf u24 11 1023) < 2 ^ 11 :=
      lor_lt_two_pow (k := 11) (shiftLeft_lt_two_pow (k := 1) (s := 10) hs_lt) (by omega)
    have hassoc : h1 = PAT_T32_BL1 ||| ((s <<< 10) ||| bf u24 11 1023) := by simp [h1, Nat.or_assoc]
    rw [hassoc, and_mask_of_lt (k := 11) (by decide) hp]; decide
  have h2_bl2 : h2 &&& PAT_T32_BL2 = PAT_T32_BL2 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [h2, Nat.testBit_and, Nat.testBit_or]
    cases PAT_T32_BL2.testBit i <;> simp
  have h2_hi1 : h2 &&& 0x8000 ≠ 0 := by
    intro heq
    have hbit := congrArg (fun x => x.testBit 15) heq
    simp only [h2, Nat.testBit_and, Nat.testBit_or] at hbit
    have hb15 : PAT_T32_BL2.testBit 15 = true := by decide
    have hm15 : (0x8000 : Nat).testBit 15 = true := by decide
    simp [hb15, hm15] at hbit
  have hs_eq : bf h1 10 1 = s := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_1]
    by_cases hi : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [h1, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hbl10 : PAT_T32_BL1.testBit 10 = false := by decide
      have h10 : (bf u24 11 1023).testBit 10 = false := testBit_false_of_lt_pow2 (k := 10) himm10_lt (by omega)
      simp [hbl10, h10]
    · have hs0 : s.testBit i = false := testBit_false_of_lt_pow2 (k := 1) hs_lt (by omega)
      simp [hi, hs0]
  have hj1_eq : bf h2 13 1 = j1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_1]
    by_cases hi : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [h2, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hbl13 : PAT_T32_BL2.testBit 13 = false := by decide
      have hj20 : j2.testBit (13 - 11) = false := testBit_false_of_lt_pow2 (k := 1) hj2_lt (by omega)
      have h110 : (u24 &&& 2047).testBit 13 = false := testBit_false_of_lt_pow2 (k := 11) himm11_lt (by omega)
      simp [hbl13, hj20, h110]
    · have hj10 : j1.testBit i = false := testBit_false_of_lt_pow2 (k := 1) hj1_lt (by omega)
      simp [hi, hj10]
  have hj2_eq : bf h2 11 1 = j2 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_1]
    by_cases hi : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [h2, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hbl11 : PAT_T32_BL2.testBit 11 = false := by decide
      have h110 : (u24 &&& 2047).testBit 11 = false := testBit_false_of_lt_pow2 (k := 11) himm11_lt (by omega)
      simp [hbl11, h110]
    · have hj20 : j2.testBit i = false := testBit_false_of_lt_pow2 (k := 1) hj2_lt (by omega)
      simp [hi, hj20]
  have himm10_eq : h1 &&& 1023 = bf u24 11 1023 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_and_1023, tb_bf_1023]
    by_cases hi : i < 10
    · simp only [h1, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, tb_bf_1023]
      have hbl0 : PAT_T32_BL1.testBit i = false := testBit_false_of_and_zero (k := 10) (by decide) hi
      simp [hbl0, show ¬(10 ≤ i) by omega]
    · simp [hi]
  have himm11_eq : h2 &&& 2047 = u24 &&& 2047 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_and_2047, tb_and_2047]
    by_cases hi : i < 11
    · simp only [h2, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, tb_and_2047]
      have hbl0 : PAT_T32_BL2.testBit i = false := testBit_false_of_and_zero (k := 11) (by decide) hi
      simp [hbl0, show ¬(13 ≤ i) by omega, show ¬(11 ≤ i) by omega]
    · simp [hi]
  refine ⟨h1_lt, h2_lt, h1_pref, h1_top5, h2_bl2, h2_hi1, ?_⟩
  simp only [hs_eq, hj1_eq, hj2_eq, himm10_eq, himm11_eq]
  rw [bl_jbit_involution i1 s hi1_lt hs_lt, bl_jbit_involution i2 s hi2_lt hs_lt]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, s, i1, i2, tb_bf_1, tb_bf_1023, tb_and_2047]
  by_cases h11 : i < 11
  · simp [h11, show ¬(23 ≤ i) by omega, show ¬(22 ≤ i) by omega,
          show ¬(21 ≤ i) by omega, show ¬(11 ≤ i) by omega]
  · by_cases h21 : i < 21
    · have hsub : i - 11 + 11 = i := by omega
      simp [h11, hsub, show ¬(23 ≤ i) by omega, show ¬(22 ≤ i) by omega,
            show ¬(21 ≤ i) by omega, show 11 ≤ i by omega, show i - 11 < 10 by omega]
    · by_cases h24 : i < 24
      · have hcase : i = 21 ∨ i = 22 ∨ i = 23 := by omega
        rcases hcase with rfl | rfl | rfl <;> simp
      · have h0 : u24.testBit i = false := testBit_false_of_lt_pow2 (k := 24) hu (by omega)
        simp [h0, show ¬(i - 23 < 1) by omega, show ¬(i - 22 < 1) by omega,
              show ¬(i - 21 < 1) by omega, show ¬(i - 11 < 10) by omega, show ¬(i < 11) by omega]

private theorem sreg_split_roundtrip (r : Nat) (hr : r < 32) :
    ((bf r 1 15) <<< 1) ||| (r &&& 1) = r := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, tb_bf_15, tb_and_1]
  by_cases hi0 : i = 0
  · subst hi0; simp
  · by_cases hi5 : i < 5
    · have hsub : i - 1 + 1 = i := by omega
      simp [hsub, show 1 ≤ i by omega, show i - 1 < 4 by omega, show ¬(i < 1) by omega]
    · have h0 : r.testBit i = false := testBit_false_of_lt_pow2 (k := 5) hr (by omega)
      simp [h0, show ¬(i - 1 < 4) by omega, show ¬(i < 1) by omega]

private theorem reg4_split_roundtrip (r : Nat) (hr : r < 16) :
    ((bf r 3 1) <<< 3) ||| (r &&& 7) = r := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, tb_bf_1, tb_and_7]
  by_cases hi3 : i < 3
  · simp [hi3, show ¬(3 ≤ i) by omega]
  · by_cases hi4 : i < 4
    · have hi : i = 3 := by omega
      subst hi; simp
    · have h0 : r.testBit i = false := testBit_false_of_lt_pow2 (k := 4) hr (by omega)
      simp [h0, show ¬(i - 3 < 1) by omega, show ¬(i < 3) by omega]

private theorem ldr_imm_roundtrip (imm : Nat) (hhi : imm ≤ LDR_OFF_MAX) (hmod : imm % 4 = 0) :
    (bf imm 2 31) <<< 2 = imm := by
  have h1 : bf imm 2 31 = imm / 4 := by
    unfold bf
    rw [Nat.shiftRight_eq_div_pow]
    have hlt : imm / 4 < 32 := by unfold LDR_OFF_MAX at hhi; omega
    exact bf_low_eq (k := 5) hlt
  rw [h1, Nat.shiftLeft_eq]
  omega

/-- Halfword 16-bit bounds and exact Thumb-2 prefix discrimination for every encoded instruction. -/
theorem encodeCmInst_bounds_and_prefix (i : CmInst) :
    match encodeCmInst i with
    | .invalid => ¬ i.WellFormed
    | .t16 hw1 => i.WellFormed ∧ i.isWide = false ∧ hw1 < 65536 ∧ isThumb2Prefix hw1 = false
    | .t32 hw1 hw2 => i.WellFormed ∧ i.isWide = true ∧ hw1 < 65536 ∧ hw2 < 65536 ∧
                      isThumb2Prefix hw1 = true := by
  cases i with
  | movImm rd imm8 =>
      by_cases h : rd < 8 ∧ imm8 < 256
      · rcases h with ⟨hrd, himm⟩
        have he : encodeCmInst (.movImm rd imm8) = .t16 (PAT_T16_MOV_IMM ||| (rd <<< 8) ||| imm8) := by
          simp [encodeCmInst, okLo, hrd, himm]
        rw [he]
        have hp : ((rd <<< 8) ||| imm8) < 2048 :=
          lor_lt_two_pow (k := 11) (shiftLeft_lt_two_pow (k := 3) (s := 8) hrd) (by omega)
        have hlt : PAT_T16_MOV_IMM ||| (rd <<< 8) ||| imm8 < 0xE800 := by
          have h1 : PAT_T16_MOV_IMM ||| ((rd <<< 8) ||| imm8) < 2 ^ 14 :=
            lor_lt_two_pow (k := 14) (by decide) (by omega)
          simpa [Nat.or_assoc] using (show _ < 0xE800 by omega)
        exact ⟨⟨hrd, himm⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 hlt⟩
      · have he : encodeCmInst (.movImm rd imm8) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | cmpImm rn imm8 =>
      by_cases h : rn < 8 ∧ imm8 < 256
      · rcases h with ⟨hrn, himm⟩
        have he : encodeCmInst (.cmpImm rn imm8) = .t16 (PAT_T16_CMP_IMM ||| (rn <<< 8) ||| imm8) := by
          simp [encodeCmInst, okLo, hrn, himm]
        rw [he]
        have hp : ((rn <<< 8) ||| imm8) < 2048 :=
          lor_lt_two_pow (k := 11) (shiftLeft_lt_two_pow (k := 3) (s := 8) hrn) (by omega)
        have hlt : PAT_T16_CMP_IMM ||| (rn <<< 8) ||| imm8 < 0xE800 := by
          have h1 : PAT_T16_CMP_IMM ||| ((rn <<< 8) ||| imm8) < 2 ^ 14 :=
            lor_lt_two_pow (k := 14) (by decide) (by omega)
          simpa [Nat.or_assoc] using (show _ < 0xE800 by omega)
        exact ⟨⟨hrn, himm⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 hlt⟩
      · have he : encodeCmInst (.cmpImm rn imm8) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | addImm3 rd rn imm3 =>
      by_cases h : rd < 8 ∧ rn < 8 ∧ imm3 < 8
      · rcases h with ⟨hrd, hrn, himm⟩
        have he : encodeCmInst (.addImm3 rd rn imm3) = packT16 PAT_T16_ADD_IMM3 imm3 rn rd := by
          simp [encodeCmInst, okLo, hrd, hrn, himm]
        rw [he]; unfold packT16
        have hlt : PAT_T16_ADD_IMM3 ||| (imm3 <<< 6) ||| (rn <<< 3) ||| rd < 2 ^ 13 :=
          lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13)
            (by decide) (by have := shiftLeft_lt_two_pow (k := 3) (s := 6) himm; omega))
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn; omega)) (by omega)
        exact ⟨⟨hrd, hrn, himm⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.addImm3 rd rn imm3) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h
  | subImm3 rd rn imm3 =>
      by_cases h : rd < 8 ∧ rn < 8 ∧ imm3 < 8
      · rcases h with ⟨hrd, hrn, himm⟩
        have he : encodeCmInst (.subImm3 rd rn imm3) = packT16 PAT_T16_SUB_IMM3 imm3 rn rd := by
          simp [encodeCmInst, okLo, hrd, hrn, himm]
        rw [he]; unfold packT16
        have hlt : PAT_T16_SUB_IMM3 ||| (imm3 <<< 6) ||| (rn <<< 3) ||| rd < 2 ^ 13 :=
          lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13)
            (by decide) (by have := shiftLeft_lt_two_pow (k := 3) (s := 6) himm; omega))
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn; omega)) (by omega)
        exact ⟨⟨hrd, hrn, himm⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.subImm3 rd rn imm3) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h
  | addReg rd rn rm =>
      by_cases h : rd < 8 ∧ rn < 8 ∧ rm < 8
      · rcases h with ⟨hrd, hrn, hrm⟩
        have he : encodeCmInst (.addReg rd rn rm) = packT16 PAT_T16_ADD_REG rm rn rd := by
          simp [encodeCmInst, okLo, hrd, hrn, hrm]
        rw [he]; unfold packT16
        have hlt : PAT_T16_ADD_REG ||| (rm <<< 6) ||| (rn <<< 3) ||| rd < 2 ^ 13 :=
          lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13)
            (by decide) (by have := shiftLeft_lt_two_pow (k := 3) (s := 6) hrm; omega))
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn; omega)) (by omega)
        exact ⟨⟨hrd, hrn, hrm⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.addReg rd rn rm) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h
  | subReg rd rn rm =>
      by_cases h : rd < 8 ∧ rn < 8 ∧ rm < 8
      · rcases h with ⟨hrd, hrn, hrm⟩
        have he : encodeCmInst (.subReg rd rn rm) = packT16 PAT_T16_SUB_REG rm rn rd := by
          simp [encodeCmInst, okLo, hrd, hrn, hrm]
        rw [he]; unfold packT16
        have hlt : PAT_T16_SUB_REG ||| (rm <<< 6) ||| (rn <<< 3) ||| rd < 2 ^ 13 :=
          lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13)
            (by decide) (by have := shiftLeft_lt_two_pow (k := 3) (s := 6) hrm; omega))
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn; omega)) (by omega)
        exact ⟨⟨hrd, hrn, hrm⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.subReg rd rn rm) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h
  | lslImm rd rm imm5 =>
      by_cases h : rd < 8 ∧ rm < 8 ∧ 1 ≤ imm5 ∧ imm5 < 32
      · rcases h with ⟨hrd, hrm, h1, h32⟩
        have he : encodeCmInst (.lslImm rd rm imm5) = packT16 PAT_T16_LSL imm5 rm rd := by
          simp [encodeCmInst, okLo, hrd, hrm, h1, h32]
        rw [he]; unfold packT16
        have hlt : PAT_T16_LSL ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd < 2 ^ 13 :=
          lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13)
            (by decide) (by have := shiftLeft_lt_two_pow (k := 5) (s := 6) h32; omega))
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrm; omega)) (by omega)
        exact ⟨⟨hrd, hrm, h1, h32⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.lslImm rd rm imm5) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h
  | lsrImm rd rm imm5 =>
      by_cases h : rd < 8 ∧ rm < 8 ∧ 1 ≤ imm5 ∧ imm5 < 32
      · rcases h with ⟨hrd, hrm, h1, h32⟩
        have he : encodeCmInst (.lsrImm rd rm imm5) = packT16 PAT_T16_LSR imm5 rm rd := by
          simp [encodeCmInst, okLo, hrd, hrm, h1, h32]
        rw [he]; unfold packT16
        have hlt : PAT_T16_LSR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd < 2 ^ 13 :=
          lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13)
            (by decide) (by have := shiftLeft_lt_two_pow (k := 5) (s := 6) h32; omega))
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrm; omega)) (by omega)
        exact ⟨⟨hrd, hrm, h1, h32⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.lsrImm rd rm imm5) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h
  | asrImm rd rm imm5 =>
      by_cases h : rd < 8 ∧ rm < 8 ∧ 1 ≤ imm5 ∧ imm5 < 32
      · rcases h with ⟨hrd, hrm, h1, h32⟩
        have he : encodeCmInst (.asrImm rd rm imm5) = packT16 PAT_T16_ASR imm5 rm rd := by
          simp [encodeCmInst, okLo, hrd, hrm, h1, h32]
        rw [he]; unfold packT16
        have hlt : PAT_T16_ASR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd < 2 ^ 13 :=
          lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13) (lor_lt_two_pow (k := 13)
            (by decide) (by have := shiftLeft_lt_two_pow (k := 5) (s := 6) h32; omega))
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrm; omega)) (by omega)
        exact ⟨⟨hrd, hrm, h1, h32⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.asrImm rd rm imm5) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h
  | andReg rd rm =>
      by_cases h : rd < 8 ∧ rm < 8
      · rcases h with ⟨hrd, hrm⟩
        have he : encodeCmInst (.andReg rd rm) = .t16 (PAT_T16_AND_REG ||| (rm <<< 3) ||| rd) := by
          simp [encodeCmInst, okLo, hrd, hrm]
        rw [he]
        have hlt : PAT_T16_AND_REG ||| (rm <<< 3) ||| rd < 2 ^ 15 :=
          lor_lt_two_pow (k := 15) (lor_lt_two_pow (k := 15) (by decide)
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrm; omega)) (by omega)
        exact ⟨⟨hrd, hrm⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.andReg rd rm) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | eorReg rd rm =>
      by_cases h : rd < 8 ∧ rm < 8
      · rcases h with ⟨hrd, hrm⟩
        have he : encodeCmInst (.eorReg rd rm) = .t16 (PAT_T16_EOR_REG ||| (rm <<< 3) ||| rd) := by
          simp [encodeCmInst, okLo, hrd, hrm]
        rw [he]
        have hlt : PAT_T16_EOR_REG ||| (rm <<< 3) ||| rd < 2 ^ 15 :=
          lor_lt_two_pow (k := 15) (lor_lt_two_pow (k := 15) (by decide)
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrm; omega)) (by omega)
        exact ⟨⟨hrd, hrm⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.eorReg rd rm) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | orrReg rd rm =>
      by_cases h : rd < 8 ∧ rm < 8
      · rcases h with ⟨hrd, hrm⟩
        have he : encodeCmInst (.orrReg rd rm) = .t16 (PAT_T16_ORR_REG ||| (rm <<< 3) ||| rd) := by
          simp [encodeCmInst, okLo, hrd, hrm]
        rw [he]
        have hlt : PAT_T16_ORR_REG ||| (rm <<< 3) ||| rd < 2 ^ 15 :=
          lor_lt_two_pow (k := 15) (lor_lt_two_pow (k := 15) (by decide)
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrm; omega)) (by omega)
        exact ⟨⟨hrd, hrm⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.orrReg rd rm) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | mulReg rd rm =>
      by_cases h : rd < 8 ∧ rm < 8
      · rcases h with ⟨hrd, hrm⟩
        have he : encodeCmInst (.mulReg rd rm) = .t16 (PAT_T16_MUL_REG ||| (rm <<< 3) ||| rd) := by
          simp [encodeCmInst, okLo, hrd, hrm]
        rw [he]
        have hlt : PAT_T16_MUL_REG ||| (rm <<< 3) ||| rd < 2 ^ 15 :=
          lor_lt_two_pow (k := 15) (lor_lt_two_pow (k := 15) (by decide)
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrm; omega)) (by omega)
        exact ⟨⟨hrd, hrm⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.mulReg rd rm) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | movHi rd rm =>
      by_cases h : rd < 16 ∧ rm < 16 ∧ ¬(rd = REG_PC ∧ rm = REG_PC)
      · rcases h with ⟨hrd, hrm, hne⟩
        have he : encodeCmInst (.movHi rd rm) =
            .t16 (PAT_T16_MOV_HI ||| (bf rd 3 1 <<< 7) ||| (rm <<< 3) ||| (rd &&& 7)) := by
          simp [encodeCmInst, okHi, hrd, hrm, hne]
        rw [he]
        have hlt : PAT_T16_MOV_HI ||| (bf rd 3 1 <<< 7) ||| (rm <<< 3) ||| (rd &&& 7) < 2 ^ 15 := by
          have hd : (bf rd 3 1 <<< 7) < 256 :=
            shiftLeft_lt_two_pow (k := 1) (s := 7) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
          have hm : (rm <<< 3) < 128 := shiftLeft_lt_two_pow (k := 4) (s := 3) hrm
          have hr : (rd &&& 7) < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
          exact lor_lt_two_pow (k := 15) (lor_lt_two_pow (k := 15) (lor_lt_two_pow (k := 15)
            (by decide) (by omega)) (by omega)) (by omega)
        exact ⟨⟨hrd, hrm, hne⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.movHi rd rm) = .invalid := by
          simp only [encodeCmInst, okHi, Bool.and_eq_true, Bool.not_eq_true',
                     decide_eq_true_eq, decide_eq_false_iff_not]
          rw [ite_eq_right_iff]; intro ⟨⟨h1, h2⟩, h3⟩; exact absurd ⟨h1, h2, h3⟩ h
        rw [he]; exact h
  | ldrImm rd rn imm =>
      by_cases h : rd < 8 ∧ rn < 8 ∧ imm ≤ LDR_OFF_MAX ∧ imm % 4 = 0
      · rcases h with ⟨hrd, hrn, hhi, hmod⟩
        have he : encodeCmInst (.ldrImm rd rn imm) = packT16 PAT_T16_LDR_IMM (bf imm 2 31) rn rd := by
          simp [encodeCmInst, okLo, hrd, hrn, hhi, hmod]
        rw [he]; unfold packT16
        have hlt : PAT_T16_LDR_IMM ||| (bf imm 2 31 <<< 6) ||| (rn <<< 3) ||| rd < 2 ^ 15 := by
          have ha : (bf imm 2 31 <<< 6) < 2048 :=
            shiftLeft_lt_two_pow (k := 5) (s := 6) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
          have hb : (rn <<< 3) < 64 := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn
          exact lor_lt_two_pow (k := 15) (lor_lt_two_pow (k := 15) (lor_lt_two_pow (k := 15)
            (by decide) (by omega)) (by omega)) (by omega)
        exact ⟨⟨hrd, hrn, hhi, hmod⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.ldrImm rd rn imm) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h
  | strImm rd rn imm =>
      by_cases h : rd < 8 ∧ rn < 8 ∧ imm ≤ LDR_OFF_MAX ∧ imm % 4 = 0
      · rcases h with ⟨hrd, hrn, hhi, hmod⟩
        have he : encodeCmInst (.strImm rd rn imm) = packT16 PAT_T16_STR_IMM (bf imm 2 31) rn rd := by
          simp [encodeCmInst, okLo, hrd, hrn, hhi, hmod]
        rw [he]; unfold packT16
        have hlt : PAT_T16_STR_IMM ||| (bf imm 2 31 <<< 6) ||| (rn <<< 3) ||| rd < 2 ^ 15 := by
          have ha : (bf imm 2 31 <<< 6) < 2048 :=
            shiftLeft_lt_two_pow (k := 5) (s := 6) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
          have hb : (rn <<< 3) < 64 := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn
          exact lor_lt_two_pow (k := 15) (lor_lt_two_pow (k := 15) (lor_lt_two_pow (k := 15)
            (by decide) (by omega)) (by omega)) (by omega)
        exact ⟨⟨hrd, hrn, hhi, hmod⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.strImm rd rn imm) = .invalid := by
          simp only [encodeCmInst, okLo, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h
  | push mask9 =>
      by_cases h : 1 ≤ mask9 ∧ mask9 < 512
      · have he : encodeCmInst (.push mask9) = .t16 (PAT_T16_PUSH ||| mask9) := by
          simp [encodeCmInst, h]
        rw [he]
        have hlt : PAT_T16_PUSH ||| mask9 < 65536 := hw_lt_65536_lor (by decide) (by omega)
        have hpref : isThumb2Prefix (PAT_T16_PUSH ||| mask9) = false := by
          rw [isThumb2Prefix_lor_lt2048 (by omega)]; decide
        exact ⟨h, rfl, hlt, hpref⟩
      · have he : encodeCmInst (.push mask9) = .invalid := by
          simp only [encodeCmInst, decide_eq_true_eq]; rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | pop mask9 =>
      by_cases h : 1 ≤ mask9 ∧ mask9 < 512
      · have he : encodeCmInst (.pop mask9) = .t16 (PAT_T16_POP ||| mask9) := by
          simp [encodeCmInst, h]
        rw [he]
        have hlt : PAT_T16_POP ||| mask9 < 65536 := hw_lt_65536_lor (by decide) (by omega)
        have hpref : isThumb2Prefix (PAT_T16_POP ||| mask9) = false := by
          rw [isThumb2Prefix_lor_lt2048 (by omega)]; decide
        exact ⟨h, rfl, hlt, hpref⟩
      · have he : encodeCmInst (.pop mask9) = .invalid := by
          simp only [encodeCmInst, decide_eq_true_eq]; rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | bx rm =>
      by_cases h : rm < 16 ∧ rm ≠ REG_PC
      · rcases h with ⟨hrm, hne⟩
        have he : encodeCmInst (.bx rm) = .t16 (PAT_T16_BX ||| (rm <<< 3)) := by
          simp [encodeCmInst, okHi, hrm, hne]
        rw [he]
        have hlt : PAT_T16_BX ||| (rm <<< 3) < 2 ^ 15 :=
          lor_lt_two_pow (k := 15) (by decide) (by have := shiftLeft_lt_two_pow (k := 4) (s := 3) hrm; omega)
        exact ⟨⟨hrm, hne⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 (by omega)⟩
      · have he : encodeCmInst (.bx rm) = .invalid := by
          simp only [encodeCmInst, okHi, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | bCond cond imm =>
      by_cases h : cond ≤ COND_MAX ∧ BCOND_MIN ≤ imm ∧ imm ≤ BCOND_MAX ∧ imm % 2 = 0
      · rcases h with ⟨hc, hlo, hhi, hev⟩
        have he : encodeCmInst (.bCond cond imm) =
            .t16 (PAT_T16_B_COND ||| (cond <<< 8) ||| encodeSignedHalf BCOND_SIGN imm) := by
          simp [encodeCmInst, okCond, okBranchDisp, hc, hlo, hhi, hev]
        rw [he]
        have hu8 : encodeSignedHalf BCOND_SIGN imm < 256 := encodeSignedHalf_lt BCOND_SIGN imm hlo hhi
        have hc16 : cond < 16 := by unfold COND_MAX at hc; omega
        have hp : ((cond <<< 8) ||| encodeSignedHalf BCOND_SIGN imm) < 4096 :=
          lor_lt_two_pow (k := 12) (shiftLeft_lt_two_pow (k := 4) (s := 8) hc16) (by omega)
        have hlt : PAT_T16_B_COND ||| (cond <<< 8) ||| encodeSignedHalf BCOND_SIGN imm < 65536 :=
          hw_lt_65536_lor (hw_lt_65536_lor (by decide) (by omega)) (by omega)
        have hpref : isThumb2Prefix (PAT_T16_B_COND ||| (cond <<< 8) ||| encodeSignedHalf BCOND_SIGN imm) = false := by
          apply isThumb2Prefix_lt_0xE800
          have htop : (PAT_T16_B_COND ||| ((cond <<< 8) ||| encodeSignedHalf BCOND_SIGN imm)) < 0xE000 := by
            have hadd : PAT_T16_B_COND + ((cond <<< 8) ||| encodeSignedHalf BCOND_SIGN imm) < 0xE000 := by
              unfold PAT_T16_B_COND; omega
            exact Nat.lt_of_le_of_lt Nat.or_le_add hadd
          simpa [Nat.or_assoc] using (show _ < 0xE800 by omega)
        exact ⟨⟨hc, hlo, hhi, hev⟩, rfl, hlt, hpref⟩
      · have he : encodeCmInst (.bCond cond imm) = .invalid := by
          simp only [encodeCmInst, okCond, okBranchDisp, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | bUncond imm =>
      by_cases h : BUNCOND_MIN ≤ imm ∧ imm ≤ BUNCOND_MAX ∧ imm % 2 = 0
      · rcases h with ⟨hlo, hhi, hev⟩
        have he : encodeCmInst (.bUncond imm) =
            .t16 (PAT_T16_B_UNCOND ||| encodeSignedHalf BUNCOND_SIGN imm) := by
          simp [encodeCmInst, okBranchDisp, hlo, hhi, hev]
        rw [he]
        have hu11 : encodeSignedHalf BUNCOND_SIGN imm < 2048 := encodeSignedHalf_lt BUNCOND_SIGN imm hlo hhi
        have hlt : PAT_T16_B_UNCOND ||| encodeSignedHalf BUNCOND_SIGN imm < 0xE800 := by
          have hadd : PAT_T16_B_UNCOND + encodeSignedHalf BUNCOND_SIGN imm < 0xE800 := by
            unfold PAT_T16_B_UNCOND; omega
          exact Nat.lt_of_le_of_lt Nat.or_le_add hadd
        exact ⟨⟨hlo, hhi, hev⟩, rfl, by omega, isThumb2Prefix_lt_0xE800 hlt⟩
      · have he : encodeCmInst (.bUncond imm) = .invalid := by
          simp only [encodeCmInst, okBranchDisp, decide_eq_true_eq]; rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | nop =>
      simp [encodeCmInst, CmInst.WellFormed, CmInst.isWide, CmInst.byteWidth, WIDTH_T16, WIDTH_T32]
      decide
  | wfi =>
      simp [encodeCmInst, CmInst.WellFormed, CmInst.isWide, CmInst.byteWidth, WIDTH_T16, WIDTH_T32]
      decide
  | bkpt imm8 =>
      by_cases h : imm8 < 256
      · have he : encodeCmInst (.bkpt imm8) = .t16 (PAT_T16_BKPT ||| imm8) := by
          simp [encodeCmInst, h]
        rw [he]
        have hlt : PAT_T16_BKPT ||| imm8 < 65536 := hw_lt_65536_lor (by decide) (by omega)
        have hpref : isThumb2Prefix (PAT_T16_BKPT ||| imm8) = false := by
          rw [isThumb2Prefix_lor_lt2048 (by omega)]; decide
        exact ⟨h, rfl, hlt, hpref⟩
      · have he : encodeCmInst (.bkpt imm8) = .invalid := by
          simp only [encodeCmInst, decide_eq_true_eq]; rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | movw rd imm16 =>
      by_cases h : (rd ≤ REG_R12 ∨ rd = REG_LR) ∧ imm16 < 65536
      · rcases h with ⟨hrd, himm⟩
        have he : encodeCmInst (.movw rd imm16) =
            .t32 (PAT_T32_MOVW ||| ((bf imm16 11 1) <<< 10) ||| bf imm16 12 15)
                 (((bf imm16 8 7) <<< 12) ||| (rd <<< 8) ||| (imm16 &&& 255)) := by
          simp [encodeCmInst, okT32Reg, hrd, himm]
        rw [he]
        have hrd16 : rd < 16 := by unfold REG_R12 REG_LR at hrd; omega
        have hm := movwt_imm16_roundtrip PAT_T32_MOVW rd imm16 (Or.inl rfl) hrd16 himm
        exact ⟨⟨hrd, himm⟩, rfl, hm.1, hm.2.1, hm.2.2.1⟩
      · have he : encodeCmInst (.movw rd imm16) = .invalid := by
          simp only [encodeCmInst, okT32Reg, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | movt rd imm16 =>
      by_cases h : (rd ≤ REG_R12 ∨ rd = REG_LR) ∧ imm16 < 65536
      · rcases h with ⟨hrd, himm⟩
        have he : encodeCmInst (.movt rd imm16) =
            .t32 (PAT_T32_MOVT ||| ((bf imm16 11 1) <<< 10) ||| bf imm16 12 15)
                 (((bf imm16 8 7) <<< 12) ||| (rd <<< 8) ||| (imm16 &&& 255)) := by
          simp [encodeCmInst, okT32Reg, hrd, himm]
        rw [he]
        have hrd16 : rd < 16 := by unfold REG_R12 REG_LR at hrd; omega
        have hm := movwt_imm16_roundtrip PAT_T32_MOVT rd imm16 (Or.inr rfl) hrd16 himm
        exact ⟨⟨hrd, himm⟩, rfl, hm.1, hm.2.1, hm.2.2.1⟩
      · have he : encodeCmInst (.movt rd imm16) = .invalid := by
          simp only [encodeCmInst, okT32Reg, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | bl imm =>
      by_cases h : BL_MIN ≤ imm ∧ imm ≤ BL_MAX ∧ imm % 2 = 0
      · rcases h with ⟨hlo, hhi, hev⟩
        have he : encodeCmInst (.bl imm) =
            let u24 := encodeSignedHalf BL_SIGN imm
            let s  := bf u24 23 1
            let i1 := bf u24 22 1
            let i2 := bf u24 21 1
            let j1 := 1 ^^^ (i1 ^^^ s)
            let j2 := 1 ^^^ (i2 ^^^ s)
            .t32 (PAT_T32_BL1 ||| (s <<< 10) ||| (bf u24 11 1023))
                 (PAT_T32_BL2 ||| (j1 <<< 13) ||| (j2 <<< 11) ||| (u24 &&& 2047)) := by
          simp [encodeCmInst, okBranchDisp, hlo, hhi, hev]
        rw [he]
        have hu24 : encodeSignedHalf BL_SIGN imm < 16777216 := encodeSignedHalf_lt BL_SIGN imm hlo hhi
        have hb := bl_u24_roundtrip (encodeSignedHalf BL_SIGN imm) hu24
        exact ⟨⟨hlo, hhi, hev⟩, rfl, hb.1, hb.2.1, hb.2.2.1⟩
      · have he : encodeCmInst (.bl imm) = .invalid := by
          simp only [encodeCmInst, okBranchDisp, decide_eq_true_eq]; rw [ite_eq_right_iff]; intro hc; exact absurd hc h
        rw [he]; exact h
  | sdiv rd rn rm =>
      by_cases h : (rd ≤ REG_R12 ∨ rd = REG_LR) ∧ (rn ≤ REG_R12 ∨ rn = REG_LR) ∧ (rm ≤ REG_R12 ∨ rm = REG_LR)
      · rcases h with ⟨hrd, hrn, hrm⟩
        have he : encodeCmInst (.sdiv rd rn rm) = .t32 (PAT_T32_SDIV ||| rn) (PAT_T32_DIV2 ||| (rd <<< 8) ||| rm) := by
          simp [encodeCmInst, okT32Reg, hrd, hrn, hrm]
        rw [he]
        have hrd16 : rd < 16 := by unfold REG_R12 REG_LR at hrd; omega
        have hrn16 : rn < 16 := by unfold REG_R12 REG_LR at hrn; omega
        have hrm16 : rm < 16 := by unfold REG_R12 REG_LR at hrm; omega
        have h1lt : PAT_T32_SDIV ||| rn < 65536 := hw_lt_65536_lor (by decide) (by omega)
        have h2lt : PAT_T32_DIV2 ||| (rd <<< 8) ||| rm < 65536 :=
          hw_lt_65536_lor (hw_lt_65536_lor (by decide) (by have := shiftLeft_lt_two_pow (k := 4) (s := 8) hrd16; omega)) (by omega)
        have hpref : isThumb2Prefix (PAT_T32_SDIV ||| rn) = true := by
          rw [isThumb2Prefix_lor_lt2048 (by omega)]; decide
        exact ⟨⟨hrd, hrn, hrm⟩, rfl, h1lt, h2lt, hpref⟩
      · have he : encodeCmInst (.sdiv rd rn rm) = .invalid := by
          simp only [encodeCmInst, okT32Reg, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h
  | udiv rd rn rm =>
      by_cases h : (rd ≤ REG_R12 ∨ rd = REG_LR) ∧ (rn ≤ REG_R12 ∨ rn = REG_LR) ∧ (rm ≤ REG_R12 ∨ rm = REG_LR)
      · rcases h with ⟨hrd, hrn, hrm⟩
        have he : encodeCmInst (.udiv rd rn rm) = .t32 (PAT_T32_UDIV ||| rn) (PAT_T32_DIV2 ||| (rd <<< 8) ||| rm) := by
          simp [encodeCmInst, okT32Reg, hrd, hrn, hrm]
        rw [he]
        have hrd16 : rd < 16 := by unfold REG_R12 REG_LR at hrd; omega
        have hrn16 : rn < 16 := by unfold REG_R12 REG_LR at hrn; omega
        have hrm16 : rm < 16 := by unfold REG_R12 REG_LR at hrm; omega
        have h1lt : PAT_T32_UDIV ||| rn < 65536 := hw_lt_65536_lor (by decide) (by omega)
        have h2lt : PAT_T32_DIV2 ||| (rd <<< 8) ||| rm < 65536 :=
          hw_lt_65536_lor (hw_lt_65536_lor (by decide) (by have := shiftLeft_lt_two_pow (k := 4) (s := 8) hrd16; omega)) (by omega)
        have hpref : isThumb2Prefix (PAT_T32_UDIV ||| rn) = true := by
          rw [isThumb2Prefix_lor_lt2048 (by omega)]; decide
        exact ⟨⟨hrd, hrn, hrm⟩, rfl, h1lt, h2lt, hpref⟩
      · have he : encodeCmInst (.udiv rd rn rm) = .invalid := by
          simp only [encodeCmInst, okT32Reg, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h
  | mla rd rn rm ra =>
      by_cases h : (rd ≤ REG_R12 ∨ rd = REG_LR) ∧ (rn ≤ REG_R12 ∨ rn = REG_LR) ∧
                   (rm ≤ REG_R12 ∨ rm = REG_LR) ∧ (ra ≤ REG_R12 ∨ ra = REG_LR)
      · rcases h with ⟨hrd, hrn, hrm, hra⟩
        have he : encodeCmInst (.mla rd rn rm ra) =
            .t32 (PAT_T32_MLA1 ||| rn) ((ra <<< 12) ||| (rd <<< 8) ||| rm) := by
          simp [encodeCmInst, okT32Reg, hrd, hrn, hrm, hra]
        rw [he]
        have hrd16 : rd < 16 := by unfold REG_R12 REG_LR at hrd; omega
        have hrn16 : rn < 16 := by unfold REG_R12 REG_LR at hrn; omega
        have hrm16 : rm < 16 := by unfold REG_R12 REG_LR at hrm; omega
        have hra16 : ra < 16 := by unfold REG_R12 REG_LR at hra; omega
        have h1lt : PAT_T32_MLA1 ||| rn < 65536 := hw_lt_65536_lor (by decide) (by omega)
        have h2lt : (ra <<< 12) ||| (rd <<< 8) ||| rm < 65536 :=
          hw_lt_65536_lor (hw_lt_65536_lor (shiftLeft_lt_two_pow (k := 4) (s := 12) hra16)
            (by have := shiftLeft_lt_two_pow (k := 4) (s := 8) hrd16; omega)) (by omega)
        have hpref : isThumb2Prefix (PAT_T32_MLA1 ||| rn) = true := by
          rw [isThumb2Prefix_lor_lt2048 (by omega)]; decide
        exact ⟨⟨hrd, hrn, hrm, hra⟩, rfl, h1lt, h2lt, hpref⟩
      · have he : encodeCmInst (.mla rd rn rm ra) = .invalid := by
          simp only [encodeCmInst, okT32Reg, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h
  | vaddF32 sd sn sm =>
      by_cases h : sd < 32 ∧ sn < 32 ∧ sm < 32
      · rcases h with ⟨hsd, hsn, hsm⟩
        have he : encodeCmInst (.vaddF32 sd sn sm) =
            .t32 (PAT_T32_VADD ||| ((sd &&& 1) <<< 6) ||| bf sn 1 15)
                 (PAT_T32_VFP2 ||| (bf sd 1 15 <<< 12) ||| ((sn &&& 1) <<< 7) ||| ((sm &&& 1) <<< 5) ||| bf sm 1 15) := by
          simp [encodeCmInst, okSReg, hsd, hsn, hsm]
        rw [he]
        have hd0 : (sd &&& 1) < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have hn0 : (sn &&& 1) < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have hm0 : (sm &&& 1) < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have hd4 : bf sd 1 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have hn4 : bf sn 1 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have hm4 : bf sm 1 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have h1p : (((sd &&& 1) <<< 6) ||| bf sn 1 15) < 2048 :=
          lor_lt_two_pow (k := 11) (by have := shiftLeft_lt_two_pow (k := 1) (s := 6) hd0; omega) (by omega)
        have h1lt : PAT_T32_VADD ||| ((sd &&& 1) <<< 6) ||| bf sn 1 15 < 65536 :=
          hw_lt_65536_lor (hw_lt_65536_lor (by decide) (by have := shiftLeft_lt_two_pow (k := 1) (s := 6) hd0; omega)) (by omega)
        have h2lt : PAT_T32_VFP2 ||| (bf sd 1 15 <<< 12) ||| ((sn &&& 1) <<< 7) ||| ((sm &&& 1) <<< 5) ||| bf sm 1 15 < 65536 :=
          hw_lt_65536_lor (hw_lt_65536_lor (hw_lt_65536_lor (hw_lt_65536_lor (by decide)
            (shiftLeft_lt_two_pow (k := 4) (s := 12) hd4))
            (by have := shiftLeft_lt_two_pow (k := 1) (s := 7) hn0; omega))
            (by have := shiftLeft_lt_two_pow (k := 1) (s := 5) hm0; omega)) (by omega)
        have hpref : isThumb2Prefix (PAT_T32_VADD ||| ((sd &&& 1) <<< 6) ||| bf sn 1 15) = true := by
          have hassoc : PAT_T32_VADD ||| ((sd &&& 1) <<< 6) ||| bf sn 1 15 =
                        PAT_T32_VADD ||| (((sd &&& 1) <<< 6) ||| bf sn 1 15) := by simp [Nat.or_assoc]
          rw [hassoc, isThumb2Prefix_lor_lt2048 h1p]; decide
        exact ⟨⟨hsd, hsn, hsm⟩, rfl, h1lt, h2lt, hpref⟩
      · have he : encodeCmInst (.vaddF32 sd sn sm) = .invalid := by
          simp only [encodeCmInst, okSReg, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h
  | vmulF32 sd sn sm =>
      by_cases h : sd < 32 ∧ sn < 32 ∧ sm < 32
      · rcases h with ⟨hsd, hsn, hsm⟩
        have he : encodeCmInst (.vmulF32 sd sn sm) =
            .t32 (PAT_T32_VMUL ||| ((sd &&& 1) <<< 6) ||| bf sn 1 15)
                 (PAT_T32_VFP2 ||| (bf sd 1 15 <<< 12) ||| ((sn &&& 1) <<< 7) ||| ((sm &&& 1) <<< 5) ||| bf sm 1 15) := by
          simp [encodeCmInst, okSReg, hsd, hsn, hsm]
        rw [he]
        have hd0 : (sd &&& 1) < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have hn0 : (sn &&& 1) < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have hm0 : (sm &&& 1) < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have hd4 : bf sd 1 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have hn4 : bf sn 1 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have hm4 : bf sm 1 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have h1p : (((sd &&& 1) <<< 6) ||| bf sn 1 15) < 2048 :=
          lor_lt_two_pow (k := 11) (by have := shiftLeft_lt_two_pow (k := 1) (s := 6) hd0; omega) (by omega)
        have h1lt : PAT_T32_VMUL ||| ((sd &&& 1) <<< 6) ||| bf sn 1 15 < 65536 :=
          hw_lt_65536_lor (hw_lt_65536_lor (by decide) (by have := shiftLeft_lt_two_pow (k := 1) (s := 6) hd0; omega)) (by omega)
        have h2lt : PAT_T32_VFP2 ||| (bf sd 1 15 <<< 12) ||| ((sn &&& 1) <<< 7) ||| ((sm &&& 1) <<< 5) ||| bf sm 1 15 < 65536 :=
          hw_lt_65536_lor (hw_lt_65536_lor (hw_lt_65536_lor (hw_lt_65536_lor (by decide)
            (shiftLeft_lt_two_pow (k := 4) (s := 12) hd4))
            (by have := shiftLeft_lt_two_pow (k := 1) (s := 7) hn0; omega))
            (by have := shiftLeft_lt_two_pow (k := 1) (s := 5) hm0; omega)) (by omega)
        have hpref : isThumb2Prefix (PAT_T32_VMUL ||| ((sd &&& 1) <<< 6) ||| bf sn 1 15) = true := by
          have hassoc : PAT_T32_VMUL ||| ((sd &&& 1) <<< 6) ||| bf sn 1 15 =
                        PAT_T32_VMUL ||| (((sd &&& 1) <<< 6) ||| bf sn 1 15) := by simp [Nat.or_assoc]
          rw [hassoc, isThumb2Prefix_lor_lt2048 h1p]; decide
        exact ⟨⟨hsd, hsn, hsm⟩, rfl, h1lt, h2lt, hpref⟩
      · have he : encodeCmInst (.vmulF32 sd sn sm) = .invalid := by
          simp only [encodeCmInst, okSReg, Bool.and_eq_true, decide_eq_true_eq]
          rw [ite_eq_right_iff]; intro hc; omega
        rw [he]; exact h

/-- Fail-closed corollary: every ill-formed instruction encodes to `.invalid`. -/
theorem encodeCmInst_illFormed_invalid (i : CmInst) (h : ¬ i.WellFormed) :
    encodeCmInst i = .invalid := by
  have hb := encodeCmInst_bounds_and_prefix i
  cases he : encodeCmInst i with
  | invalid => rfl
  | t16 hw1 => rw [he] at hb; exact absurd hb.1 h
  | t32 hw1 hw2 => rw [he] at hb; exact absurd hb.1 h

/-! ## Section 5: Modular Single-Instruction Roundtrip Lemmas -/

private theorem t16_not_sys_of_lt {w : Nat} (hlt : w < 0xBE00) :
    w ≠ PAT_T16_NOP ∧ w ≠ PAT_T16_WFI ∧ w &&& MASK_TOP8 ≠ PAT_T16_BKPT := by
  have h1 : w ≠ PAT_T16_NOP := by unfold PAT_T16_NOP; omega
  have h2 : w ≠ PAT_T16_WFI := by unfold PAT_T16_WFI; omega
  have h3 : w &&& MASK_TOP8 ≠ PAT_T16_BKPT := by
    have hle : w &&& MASK_TOP8 ≤ w := Nat.and_le_left
    unfold PAT_T16_BKPT; omega
  exact ⟨h1, h2, h3⟩

private theorem t16_imm8_fields {base reg imm8 : Nat}
    (hbaseLow : base &&& (2 ^ 11 - 1) = 0) (hreg : reg < 8) (himm : imm8 < 256) :
    let w := base ||| (reg <<< 8) ||| imm8
    bf w 8 7 = reg ∧ w &&& 255 = imm8 ∧ w &&& MASK_TOP5 = base &&& MASK_TOP5 := by
  intro w
  have hr8 : bf w 8 7 = reg := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_7]
    by_cases hi : i < 3
    · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : base.testBit (i + 8) = false := testBit_false_of_and_zero hbaseLow (by omega)
      have him0 : imm8.testBit (i + 8) = false := testBit_false_of_lt_pow2 (k := 8) himm (by omega)
      have hsub : i + 8 - 8 = i := by omega
      simp [hba, him0, hsub, show 8 ≤ i + 8 by omega]
    · have hreg0 : reg.testBit i = false := testBit_false_of_lt_pow2 (k := 3) hreg (by omega)
      simp [hi, hreg0]
  have hi8 : w &&& 255 = imm8 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_and_255]
    by_cases hi : i < 8
    · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : base.testBit i = false := testBit_false_of_and_zero hbaseLow (by omega)
      simp [hba, show ¬(8 ≤ i) by omega]
    · have him0 : imm8.testBit i = false := testBit_false_of_lt_pow2 (k := 8) himm (by omega)
      simp [hi, him0]
  have ht5 : w &&& MASK_TOP5 = base &&& MASK_TOP5 := by
    have hp : ((reg <<< 8) ||| imm8) < 2 ^ 11 :=
      lor_lt_two_pow (k := 11) (shiftLeft_lt_two_pow (k := 3) (s := 8) hreg) (by omega)
    have hassoc : w = base ||| ((reg <<< 8) ||| imm8) := by simp [w, Nat.or_assoc]
    rw [hassoc]
    exact and_mask_of_lt (k := 11) (by decide) hp
  exact ⟨hr8, hi8, ht5⟩

private theorem t16_dp_fields {base rm rd : Nat}
    (hbaseLow : base &&& (2 ^ 6 - 1) = 0) (hrm : rm < 8) (hrd : rd < 8) :
    let w := base ||| (rm <<< 3) ||| rd
    w &&& 7 = rd ∧ bf w 3 7 = rm ∧
    w &&& MASK_TOP10 = base &&& MASK_TOP10 ∧
    w &&& MASK_TOP8 = base &&& MASK_TOP8 ∧
    w &&& MASK_TOP7 = base &&& MASK_TOP7 ∧
    w &&& MASK_TOP5 = base &&& MASK_TOP5 := by
  intro w
  have hp : ((rm <<< 3) ||| rd) < 2 ^ 6 :=
    lor_lt_two_pow (k := 6) (shiftLeft_lt_two_pow (k := 3) (s := 3) hrm) (by omega)
  have hassoc : w = base ||| ((rm <<< 3) ||| rd) := by simp [w, Nat.or_assoc]
  have hr0 : w &&& 7 = rd := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_and_7]
    by_cases hi : i < 3
    · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : base.testBit i = false := testBit_false_of_and_zero hbaseLow (by omega)
      simp [hba, show ¬(3 ≤ i) by omega]
    · have hrd0 : rd.testBit i = false := testBit_false_of_lt_pow2 (k := 3) hrd (by omega)
      simp [hi, hrd0]
  have hr3 : bf w 3 7 = rm := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_7]
    by_cases hi : i < 3
    · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : base.testBit (i + 3) = false := testBit_false_of_and_zero hbaseLow (by omega)
      have hrd0 : rd.testBit (i + 3) = false := testBit_false_of_lt_pow2 (k := 3) hrd (by omega)
      have hsub : i + 3 - 3 = i := by omega
      simp [hba, hrd0, hsub, show 3 ≤ i + 3 by omega]
    · have hrm0 : rm.testBit i = false := testBit_false_of_lt_pow2 (k := 3) hrm (by omega)
      simp [hi, hrm0]
  refine ⟨hr0, hr3, ?_, ?_, ?_, ?_⟩
  · rw [hassoc]; exact and_mask_of_lt (k := 6) (by decide) hp
  · rw [hassoc]; exact and_mask_of_lt (k := 6) (by decide) hp
  · rw [hassoc]; exact and_mask_of_lt (k := 6) (by decide) hp
  · rw [hassoc]; exact and_mask_of_lt (k := 6) (by decide) hp

/-- Shared VFP bitfield roundtrip helper for both `VADD.F32` and `VMUL.F32`. -/
private theorem vfp_f32_roundtrip (base sd sn sm : Nat)
    (hbase : base = PAT_T32_VADD ∨ base = PAT_T32_VMUL)
    (hsd : sd < 32) (hsn : sn < 32) (hsm : sm < 32) :
    let h1 := base ||| ((sd &&& 1) <<< 6) ||| bf sn 1 15
    let h2 := PAT_T32_VFP2 ||| (bf sd 1 15 <<< 12) ||| ((sn &&& 1) <<< 7) ||| ((sm &&& 1) <<< 5) ||| bf sm 1 15
    decodeT32 h1 h2 = some (if base == PAT_T32_VADD then .vaddF32 sd sn sm else .vmulF32 sd sn sm) := by
  intro h1 h2
  have hd0_lt : (sd &&& 1) < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hn0_lt : (sn &&& 1) < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hm0_lt : (sm &&& 1) < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hd4_lt : bf sd 1 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hn4_lt : bf sn 1 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hm4_lt : bf sm 1 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h1_p : (((sd &&& 1) <<< 6) ||| bf sn 1 15) < 2 ^ 7 :=
    lor_lt_two_pow (k := 7) (shiftLeft_lt_two_pow (k := 1) (s := 6) hd0_lt) (by omega)
  have h1_assoc : h1 = base ||| (((sd &&& 1) <<< 6) ||| bf sn 1 15) := by simp [h1, Nat.or_assoc]
  have h1_lt_F000 : h1 < 0xF000 := by
    rw [h1_assoc]
    rcases hbase with rfl | rfl
    · exact Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T32_VADD; omega)
    · exact Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T32_VMUL; omega)
  have h1_lt : h1 < 65536 := by omega
  have h2_lt : h2 < 65536 :=
    hw_lt_65536_lor (hw_lt_65536_lor (hw_lt_65536_lor (hw_lt_65536_lor (by decide)
      (shiftLeft_lt_two_pow (k := 4) (s := 12) hd4_lt))
      (by have := shiftLeft_lt_two_pow (k := 1) (s := 7) hn0_lt; omega))
      (by have := shiftLeft_lt_two_pow (k := 1) (s := 5) hm0_lt; omega)) (by omega)
  have h1_top5 : h1 &&& MASK_TOP5 = 0xE800 := by
    rw [h1_assoc, and_mask_of_lt (k := 7) (by decide) h1_p]
    rcases hbase with rfl | rfl <;> decide
  have h1_mm_lt  : h1 &&& MASK_T32_MOV  < 0xF000 := Nat.lt_of_le_of_lt Nat.and_le_left h1_lt_F000
  have h1_mla_lt : h1 &&& MASK_T32_MLA1 < 0xF000 := Nat.lt_of_le_of_lt Nat.and_le_left h1_lt_F000
  have h1_vfp : h1 &&& MASK_T32_VFP1 = base := by
    have hpm : (((sd &&& 1) <<< 6) ||| bf sn 1 15) &&& 0x004F = (((sd &&& 1) <<< 6) ||| bf sn 1 15) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hi4 : i < 4
      · have hm : (0x004F : Nat).testBit i = true := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> decide
        simp [hm]
      · by_cases hi6 : i = 6
        · subst hi6
          have hm6 : (0x004F : Nat).testBit 6 = true := by decide
          simp [hm6]
        · have hb1 : (decide (6 ≤ i) && (sd &&& 1).testBit (i - 6)) = false := by
            by_cases h6 : 6 ≤ i
            · have h0 : (sd &&& 1).testBit (i - 6) = false := testBit_false_of_lt_pow2 (k := 1) hd0_lt (by omega)
              rw [h0]; simp [h6]
            · simp [h6]
          have hb4 : (bf sn 1 15).testBit i = false := testBit_false_of_lt_pow2 (k := 4) hn4_lt (by omega)
          rw [hb1, hb4]; simp
    rw [h1_assoc, and_mask_of_disjoint (pm := 0x004F) (by decide) hpm]
    rcases hbase with rfl | rfl <;> decide
  have h2_vfp : h2 &&& MASK_T32_VFP2 = PAT_T32_VFP2 := by
    have h2_assoc : h2 = PAT_T32_VFP2 ||| ((bf sd 1 15 <<< 12) ||| ((sn &&& 1) <<< 7) ||| ((sm &&& 1) <<< 5) ||| bf sm 1 15) := by
      simp [h2, Nat.or_assoc]
    have hpm : ((bf sd 1 15 <<< 12) ||| ((sn &&& 1) <<< 7) ||| ((sm &&& 1) <<< 5) ||| bf sm 1 15) &&& 0xF0AF =
               ((bf sd 1 15 <<< 12) ||| ((sn &&& 1) <<< 7) ||| ((sm &&& 1) <<< 5) ||| bf sm 1 15) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and]
      cases hm : (0xF0AF : Nat).testBit i
      · simp only [Bool.and_false, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hcases : i = 4 ∨ i = 6 ∨ (8 ≤ i ∧ i < 12) ∨ 16 ≤ i := by
          if h16 : i < 16 then
            if h8 : 8 ≤ i ∧ i < 12 then exact Or.inr (Or.inr (Or.inl h8))
            else
              have hsmall : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
                            i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
              rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd hm (by decide) | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
          else exact Or.inr (Or.inr (Or.inr (by omega)))
        rcases hcases with rfl | rfl | ⟨h8, h12⟩ | h16
        · have h1 : (bf sm 1 15).testBit 4 = false := testBit_false_of_lt_pow2 (k := 4) hm4_lt (by omega)
          rw [h1]; simp
        · have h1 : (sm &&& 1).testBit (6 - 5) = false := testBit_false_of_lt_pow2 (k := 1) hm0_lt (by omega)
          have h2 : (bf sm 1 15).testBit 6 = false := testBit_false_of_lt_pow2 (k := 4) hm4_lt (by omega)
          rw [h1, h2]; simp
        · have h1 : (sn &&& 1).testBit (i - 7) = false := testBit_false_of_lt_pow2 (k := 1) hn0_lt (by omega)
          have h2 : (sm &&& 1).testBit (i - 5) = false := testBit_false_of_lt_pow2 (k := 1) hm0_lt (by omega)
          have h3 : (bf sm 1 15).testBit i = false := testBit_false_of_lt_pow2 (k := 4) hm4_lt (by omega)
          rw [h1, h2, h3]; simp [show ¬(12 ≤ i) by omega]
        · have h1 : (bf sd 1 15).testBit (i - 12) = false := testBit_false_of_lt_pow2 (k := 4) hd4_lt (by omega)
          have h2 : (sn &&& 1).testBit (i - 7) = false := testBit_false_of_lt_pow2 (k := 1) hn0_lt (by omega)
          have h3 : (sm &&& 1).testBit (i - 5) = false := testBit_false_of_lt_pow2 (k := 1) hm0_lt (by omega)
          have h4 : (bf sm 1 15).testBit i = false := testBit_false_of_lt_pow2 (k := 4) hm4_lt (by omega)
          rw [h1, h2, h3, h4]; simp
      · simp
    rw [h2_assoc, and_mask_of_disjoint (pm := 0xF0AF) (by decide) hpm]; decide
  have h_d0 : bf h1 6 1 = sd &&& 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_1]
    by_cases hi : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [h1, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : base.testBit 6 = false := by rcases hbase with rfl | rfl <;> decide
      have hn0 : (bf sn 1 15).testBit 6 = false := testBit_false_of_lt_pow2 (k := 4) hn4_lt (by omega)
      simp [hba, hn0]
    · have h0 : (sd &&& 1).testBit i = false := testBit_false_of_lt_pow2 (k := 1) hd0_lt (by omega)
      rw [h0]; simp [hi]
  have h_n4 : h1 &&& 15 = bf sn 1 15 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_and_15]
    by_cases hi : i < 4
    · simp only [h1, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : base.testBit i = false := by
        rcases hbase with rfl | rfl
        · exact testBit_false_of_and_zero (k := 4) (by decide) hi
        · exact testBit_false_of_and_zero (k := 4) (by decide) hi
      simp [hba, show ¬(6 ≤ i) by omega]
    · have h0 : (bf sn 1 15).testBit i = false := testBit_false_of_lt_pow2 (k := 4) hn4_lt (by omega)
      simp [hi, h0]
  have h_d4 : bf h2 12 15 = bf sd 1 15 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_15]
    by_cases hi : i < 4
    · simp only [h2, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : PAT_T32_VFP2.testBit (i + 12) = false := testBit_false_of_lt_pow2 (k := 12) (by decide) (by omega)
      have hn0 : (sn &&& 1).testBit (i + 5) = false := testBit_false_of_lt_pow2 (k := 1) hn0_lt (by omega)
      have hm0 : (sm &&& 1).testBit (i + 7) = false := testBit_false_of_lt_pow2 (k := 1) hm0_lt (by omega)
      have hm4 : (bf sm 1 15).testBit (i + 12) = false := testBit_false_of_lt_pow2 (k := 4) hm4_lt (by omega)
      have hsub12 : i + 12 - 12 = i := by omega
      have hsub7  : i + 12 - 7 = i + 5 := by omega
      have hsub5  : i + 12 - 5 = i + 7 := by omega
      rw [hsub12, hsub7, hsub5, hba, hn0, hm0, hm4]; simp [show 12 ≤ i + 12 by omega, show 7 ≤ i + 12 by omega, show 5 ≤ i + 12 by omega]
    · have h0 : (bf sd 1 15).testBit i = false := testBit_false_of_lt_pow2 (k := 4) hd4_lt (by omega)
      simp [hi, h0]
  have h_n0 : bf h2 7 1 = sn &&& 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_1]
    by_cases hi : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [h2, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : PAT_T32_VFP2.testBit 7 = false := by decide
      have hm0 : (sm &&& 1).testBit (7 - 5) = false := testBit_false_of_lt_pow2 (k := 1) hm0_lt (by omega)
      have hm4 : (bf sm 1 15).testBit 7 = false := testBit_false_of_lt_pow2 (k := 4) hm4_lt (by omega)
      rw [hba, hm0, hm4]; simp
    · have h0 : (sn &&& 1).testBit i = false := testBit_false_of_lt_pow2 (k := 1) hn0_lt (by omega)
      rw [h0]; simp [hi]
  have h_m0 : bf h2 5 1 = sm &&& 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_1]
    by_cases hi : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [h2, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : PAT_T32_VFP2.testBit 5 = false := by decide
      have hm4 : (bf sm 1 15).testBit 5 = false := testBit_false_of_lt_pow2 (k := 4) hm4_lt (by omega)
      simp [hba, hm4]
    · have h0 : (sm &&& 1).testBit i = false := testBit_false_of_lt_pow2 (k := 1) hm0_lt (by omega)
      rw [h0]; simp [hi]
  have h_m4 : h2 &&& 15 = bf sm 1 15 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_and_15]
    by_cases hi : i < 4
    · simp only [h2, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : PAT_T32_VFP2.testBit i = false := testBit_false_of_and_zero (k := 4) (by decide) hi
      simp [hba, show ¬(12 ≤ i) by omega, show ¬(7 ≤ i) by omega, show ¬(5 ≤ i) by omega]
    · have h0 : (bf sm 1 15).testBit i = false := testBit_false_of_lt_pow2 (k := 4) hm4_lt (by omega)
      simp [hi, h0]
  simp only [decodeT32, and_65535_eq h1_lt, and_65535_eq h2_lt, h1_top5, h1_vfp, h2_vfp,
             h_d0, h_n4, h_d4, h_n0, h_m0, h_m4,
             sreg_split_roundtrip sd hsd, sreg_split_roundtrip sn hsn, sreg_split_roundtrip sm hsm]
  have hm1 : (h1 &&& MASK_T32_MOV == PAT_T32_MOVW) = false := beq_false_of_ne (by unfold PAT_T32_MOVW; omega)
  have hm2 : (h1 &&& MASK_T32_MOV == PAT_T32_MOVT) = false := beq_false_of_ne (by unfold PAT_T32_MOVT; omega)
  have hm3 : (0xE800 == PAT_T32_BL1) = false := by decide
  have hm4 : (h1 &&& MASK_T32_MLA1 == PAT_T32_SDIV) = false := beq_false_of_ne (by unfold PAT_T32_SDIV; omega)
  have hm5 : (h1 &&& MASK_T32_MLA1 == PAT_T32_UDIV) = false := beq_false_of_ne (by unfold PAT_T32_UDIV; omega)
  have hm6 : (h1 &&& MASK_T32_MLA1 == PAT_T32_MLA1) = false := beq_false_of_ne (by unfold PAT_T32_MLA1; omega)
  have hbase_or : (base == PAT_T32_VADD || base == PAT_T32_VMUL) = true := by
    rcases hbase with rfl | rfl <;> decide
  simp only [hm1, hm2, hm3, hm4, hm5, hm6, hbase_or, Bool.false_eq_true, Bool.or_false, Bool.false_and, ↓reduceIte]
  rcases hbase with rfl | rfl <;> simp [PAT_T32_VADD, PAT_T32_VMUL]

/-- Shared `SDIV` / `UDIV` roundtrip helper. -/
private theorem div32_roundtrip (base rd rn rm : Nat)
    (hbase : base = PAT_T32_SDIV ∨ base = PAT_T32_UDIV)
    (hrd : rd ≤ REG_R12 ∨ rd = REG_LR) (hrn : rn ≤ REG_R12 ∨ rn = REG_LR)
    (hrm : rm ≤ REG_R12 ∨ rm = REG_LR) :
    decodeT32 (base ||| rn) (PAT_T32_DIV2 ||| (rd <<< 8) ||| rm) =
      some (if base == PAT_T32_SDIV then .sdiv rd rn rm else .udiv rd rn rm) := by
  have hrd16 : rd < 16 := by unfold REG_R12 REG_LR at hrd; omega
  have hrn16 : rn < 16 := by unfold REG_R12 REG_LR at hrn; omega
  have hrm16 : rm < 16 := by unfold REG_R12 REG_LR at hrm; omega
  let h1 := base ||| rn
  let h2 := PAT_T32_DIV2 ||| (rd <<< 8) ||| rm
  change decodeT32 h1 h2 = _
  have h1_lt : h1 < 65536 := hw_lt_65536_lor (by rcases hbase with rfl | rfl <;> decide) (by omega)
  have h2_lt : h2 < 65536 :=
    hw_lt_65536_lor (hw_lt_65536_lor (by decide) (by have := shiftLeft_lt_two_pow (k := 4) (s := 8) hrd16; omega)) (by omega)
  have h1_mm : h1 &&& MASK_T32_MOV = base := by
    rw [and_mask_of_lt (k := 4) (by decide) hrn16]; rcases hbase with rfl | rfl <;> decide
  have h1_top5 : h1 &&& MASK_TOP5 = 0xF800 := by
    rw [and_mask_of_lt (k := 4) (by decide) hrn16]; rcases hbase with rfl | rfl <;> decide
  have h1_mla : h1 &&& MASK_T32_MLA1 = base := by
    rw [and_mask_of_lt (k := 4) (by decide) hrn16]; rcases hbase with rfl | rfl <;> decide
  have h2_div : h2 &&& PAT_T32_DIV2 = PAT_T32_DIV2 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [h2, Nat.testBit_and, Nat.testBit_or]
    cases PAT_T32_DIV2.testBit i <;> simp
  have h1_rn : h1 &&& 15 = rn := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_and_15]
    by_cases hi : i < 4
    · simp only [h1, hi, decide_true, Bool.true_and, Nat.testBit_or]
      have hba : base.testBit i = false := by
        rcases hbase with rfl | rfl
        · exact testBit_false_of_and_zero (k := 4) (by decide) hi
        · exact testBit_false_of_and_zero (k := 4) (by decide) hi
      simp [hba]
    · have h0 : rn.testBit i = false := testBit_false_of_lt_pow2 (k := 4) hrn16 (by omega)
      simp [hi, h0]
  have h2_rd : bf h2 8 15 = rd := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_bf_15]
    by_cases hi : i < 4
    · simp only [h2, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : PAT_T32_DIV2.testBit (i + 8) = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      have hm0 : rm.testBit (i + 8) = false := testBit_false_of_lt_pow2 (k := 4) hrm16 (by omega)
      have hsub : i + 8 - 8 = i := by omega
      simp [hba, hm0, hsub, show 8 ≤ i + 8 by omega]
    · have h0 : rd.testBit i = false := testBit_false_of_lt_pow2 (k := 4) hrd16 (by omega)
      simp [hi, h0]
  have h2_rm : h2 &&& 15 = rm := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [tb_and_15]
    by_cases hi : i < 4
    · simp only [h2, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hba : PAT_T32_DIV2.testBit i = false := testBit_false_of_and_zero (k := 4) (by decide) hi
      simp [hba, show ¬(8 ≤ i) by omega]
    · have h0 : rm.testBit i = false := testBit_false_of_lt_pow2 (k := 4) hrm16 (by omega)
      simp [hi, h0]
  simp only [decodeT32, and_65535_eq h1_lt, and_65535_eq h2_lt, h1_mm, h1_top5, h1_mla, h2_div,
             h1_rn, h2_rd, h2_rm, okT32Reg, hrd, hrn, hrm, decide_true, Bool.and_self]
  rcases hbase with rfl | rfl <;> simp [PAT_T32_SDIV, PAT_T32_UDIV, PAT_T32_MOVW, PAT_T32_MOVT, PAT_T32_BL1]

/-- Master single-instruction roundtrip theorem:
    every well-formed 16-bit Thumb-1 or 32-bit Thumb-2 instruction encodes and decodes
    back identically (`decodeEncoded (encodeCmInst i) = some i`). -/
theorem decodeEncoded_encodeCmInst (i : CmInst) (hwf : i.WellFormed) :
    decodeEncoded (encodeCmInst i) = some i := by
  have hbp := encodeCmInst_bounds_and_prefix i
  cases i with
  | movImm rd imm8 =>
      rcases hwf with ⟨hrd, himm⟩
      simp only [encodeCmInst, okLo, hrd, himm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hf := t16_imm8_fields (base := PAT_T16_MOV_IMM) (by decide) hrd himm
      have hsys := t16_not_sys_of_lt (w := PAT_T16_MOV_IMM ||| (rd <<< 8) ||| imm8) (by
        have hp : ((rd <<< 8) ||| imm8) < 2048 :=
          lor_lt_two_pow (k := 11) (shiftLeft_lt_two_pow (k := 3) (s := 8) hrd) (by omega)
        have h1 : PAT_T16_MOV_IMM ||| ((rd <<< 8) ||| imm8) < 0xBE00 :=
          Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_MOV_IMM; omega)
        simpa [Nat.or_assoc] using h1)
      have ht5 : (PAT_T16_MOV_IMM ||| (rd <<< 8) ||| imm8) &&& MASK_TOP5 = PAT_T16_MOV_IMM := by
        rw [hf.2.2]; decide
      simp [hsys.1, hsys.2.1, hsys.2.2, ht5, hf.1, hf.2.1]
  | cmpImm rn imm8 =>
      rcases hwf with ⟨hrn, himm⟩
      simp only [encodeCmInst, okLo, hrn, himm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hf := t16_imm8_fields (base := PAT_T16_CMP_IMM) (by decide) hrn himm
      have hsys := t16_not_sys_of_lt (w := PAT_T16_CMP_IMM ||| (rn <<< 8) ||| imm8) (by
        have hp : ((rn <<< 8) ||| imm8) < 2048 :=
          lor_lt_two_pow (k := 11) (shiftLeft_lt_two_pow (k := 3) (s := 8) hrn) (by omega)
        have h1 : PAT_T16_CMP_IMM ||| ((rn <<< 8) ||| imm8) < 0xBE00 :=
          Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_CMP_IMM; omega)
        simpa [Nat.or_assoc] using h1)
      have ht5 : (PAT_T16_CMP_IMM ||| (rn <<< 8) ||| imm8) &&& MASK_TOP5 = PAT_T16_CMP_IMM := by
        rw [hf.2.2]; decide
      simp only [hsys.1, hsys.2.1, hsys.2.2, ht5, hf.1, hf.2.1, beq_iff_eq, ↓reduceIte]
      simp [PAT_T16_CMP_IMM, PAT_T16_MOV_IMM]
  | addImm3 rd rn imm3 =>
      rcases hwf with ⟨hrd, hrn, himm⟩
      simp only [encodeCmInst, packT16, okLo, hrd, hrn, himm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hp : ((imm3 <<< 6) ||| (rn <<< 3) ||| rd) < 2 ^ 9 :=
        lor_lt_two_pow (k := 9) (lor_lt_two_pow (k := 9) (shiftLeft_lt_two_pow (k := 3) (s := 6) himm)
          (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn; omega)) (by omega)
      have hassoc : PAT_T16_ADD_IMM3 ||| (imm3 <<< 6) ||| (rn <<< 3) ||| rd =
                    PAT_T16_ADD_IMM3 ||| ((imm3 <<< 6) ||| (rn <<< 3) ||| rd) := by simp [Nat.or_assoc]
      have hsys := t16_not_sys_of_lt (w := PAT_T16_ADD_IMM3 ||| (imm3 <<< 6) ||| (rn <<< 3) ||| rd) (by
        rw [hassoc]; exact Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_ADD_IMM3; omega))
      have ht5 : (PAT_T16_ADD_IMM3 ||| (imm3 <<< 6) ||| (rn <<< 3) ||| rd) &&& MASK_TOP5 = 0x1800 := by
        rw [hassoc, and_mask_of_lt (k := 9) (by decide) hp]; decide
      have ht7 : (PAT_T16_ADD_IMM3 ||| (imm3 <<< 6) ||| (rn <<< 3) ||| rd) &&& MASK_TOP7 = PAT_T16_ADD_IMM3 := by
        rw [hassoc, and_mask_of_lt (k := 9) (by decide) hp]; decide
      have hf := packT16_fields9 (base := PAT_T16_ADD_IMM3) (by decide) (by decide) himm hrn hrd
      simp only [hsys.1, hsys.2.1, hsys.2.2, ht5, ht7, hf.2.1, hf.2.2.1, hf.2.2.2, beq_iff_eq, ↓reduceIte]
      simp [PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_ADD_REG, PAT_T16_SUB_REG, PAT_T16_ADD_IMM3]
  | subImm3 rd rn imm3 =>
      rcases hwf with ⟨hrd, hrn, himm⟩
      simp only [encodeCmInst, packT16, okLo, hrd, hrn, himm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hp : ((imm3 <<< 6) ||| (rn <<< 3) ||| rd) < 2 ^ 9 :=
        lor_lt_two_pow (k := 9) (lor_lt_two_pow (k := 9) (shiftLeft_lt_two_pow (k := 3) (s := 6) himm)
          (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn; omega)) (by omega)
      have hassoc : PAT_T16_SUB_IMM3 ||| (imm3 <<< 6) ||| (rn <<< 3) ||| rd =
                    PAT_T16_SUB_IMM3 ||| ((imm3 <<< 6) ||| (rn <<< 3) ||| rd) := by simp [Nat.or_assoc]
      have hsys := t16_not_sys_of_lt (w := PAT_T16_SUB_IMM3 ||| (imm3 <<< 6) ||| (rn <<< 3) ||| rd) (by
        rw [hassoc]; exact Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_SUB_IMM3; omega))
      have ht5 : (PAT_T16_SUB_IMM3 ||| (imm3 <<< 6) ||| (rn <<< 3) ||| rd) &&& MASK_TOP5 = 0x1800 := by
        rw [hassoc, and_mask_of_lt (k := 9) (by decide) hp]; decide
      have ht7 : (PAT_T16_SUB_IMM3 ||| (imm3 <<< 6) ||| (rn <<< 3) ||| rd) &&& MASK_TOP7 = PAT_T16_SUB_IMM3 := by
        rw [hassoc, and_mask_of_lt (k := 9) (by decide) hp]; decide
      have hf := packT16_fields9 (base := PAT_T16_SUB_IMM3) (by decide) (by decide) himm hrn hrd
      simp only [hsys.1, hsys.2.1, hsys.2.2, ht5, ht7, hf.2.1, hf.2.2.1, hf.2.2.2, beq_iff_eq, ↓reduceIte]
      simp [PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_ADD_REG, PAT_T16_SUB_REG, PAT_T16_ADD_IMM3, PAT_T16_SUB_IMM3]
  | addReg rd rn rm =>
      rcases hwf with ⟨hrd, hrn, hrm⟩
      simp only [encodeCmInst, packT16, okLo, hrd, hrn, hrm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hp : ((rm <<< 6) ||| (rn <<< 3) ||| rd) < 2 ^ 9 :=
        lor_lt_two_pow (k := 9) (lor_lt_two_pow (k := 9) (shiftLeft_lt_two_pow (k := 3) (s := 6) hrm)
          (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn; omega)) (by omega)
      have hassoc : PAT_T16_ADD_REG ||| (rm <<< 6) ||| (rn <<< 3) ||| rd =
                    PAT_T16_ADD_REG ||| ((rm <<< 6) ||| (rn <<< 3) ||| rd) := by simp [Nat.or_assoc]
      have hsys := t16_not_sys_of_lt (w := PAT_T16_ADD_REG ||| (rm <<< 6) ||| (rn <<< 3) ||| rd) (by
        rw [hassoc]; exact Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_ADD_REG; omega))
      have ht5 : (PAT_T16_ADD_REG ||| (rm <<< 6) ||| (rn <<< 3) ||| rd) &&& MASK_TOP5 = 0x1800 := by
        rw [hassoc, and_mask_of_lt (k := 9) (by decide) hp]; decide
      have ht7 : (PAT_T16_ADD_REG ||| (rm <<< 6) ||| (rn <<< 3) ||| rd) &&& MASK_TOP7 = PAT_T16_ADD_REG := by
        rw [hassoc, and_mask_of_lt (k := 9) (by decide) hp]; decide
      have hf := packT16_fields9 (base := PAT_T16_ADD_REG) (by decide) (by decide) hrm hrn hrd
      simp only [hsys.1, hsys.2.1, hsys.2.2, ht5, ht7, hf.2.1, hf.2.2.1, hf.2.2.2, beq_iff_eq, ↓reduceIte]
      simp [PAT_T16_MOV_IMM, PAT_T16_CMP_IMM]
  | subReg rd rn rm =>
      rcases hwf with ⟨hrd, hrn, hrm⟩
      simp only [encodeCmInst, packT16, okLo, hrd, hrn, hrm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hp : ((rm <<< 6) ||| (rn <<< 3) ||| rd) < 2 ^ 9 :=
        lor_lt_two_pow (k := 9) (lor_lt_two_pow (k := 9) (shiftLeft_lt_two_pow (k := 3) (s := 6) hrm)
          (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn; omega)) (by omega)
      have hassoc : PAT_T16_SUB_REG ||| (rm <<< 6) ||| (rn <<< 3) ||| rd =
                    PAT_T16_SUB_REG ||| ((rm <<< 6) ||| (rn <<< 3) ||| rd) := by simp [Nat.or_assoc]
      have hsys := t16_not_sys_of_lt (w := PAT_T16_SUB_REG ||| (rm <<< 6) ||| (rn <<< 3) ||| rd) (by
        rw [hassoc]; exact Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_SUB_REG; omega))
      have ht5 : (PAT_T16_SUB_REG ||| (rm <<< 6) ||| (rn <<< 3) ||| rd) &&& MASK_TOP5 = 0x1800 := by
        rw [hassoc, and_mask_of_lt (k := 9) (by decide) hp]; decide
      have ht7 : (PAT_T16_SUB_REG ||| (rm <<< 6) ||| (rn <<< 3) ||| rd) &&& MASK_TOP7 = PAT_T16_SUB_REG := by
        rw [hassoc, and_mask_of_lt (k := 9) (by decide) hp]; decide
      have hf := packT16_fields9 (base := PAT_T16_SUB_REG) (by decide) (by decide) hrm hrn hrd
      simp only [hsys.1, hsys.2.1, hsys.2.2, ht5, ht7, hf.2.1, hf.2.2.1, hf.2.2.2, beq_iff_eq, ↓reduceIte]
      simp [PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_ADD_REG, PAT_T16_SUB_REG]
  | lslImm rd rm imm5 =>
      rcases hwf with ⟨hrd, hrm, h1, h32⟩
      simp only [encodeCmInst, packT16, okLo, hrd, hrm, h1, h32, and_self, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hf := packT16_fields (base := PAT_T16_LSL) (by decide) (by decide) h32 hrm hrd
      have hlt_w : PAT_T16_LSL ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd < 0x0800 := by
        have hp : ((imm5 <<< 6) ||| (rm <<< 3) ||| rd) < 2 ^ 11 :=
          lor_lt_two_pow (k := 11) (lor_lt_two_pow (k := 11) (shiftLeft_lt_two_pow (k := 5) (s := 6) h32)
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrm; omega)) (by omega)
        have hassoc : PAT_T16_LSL ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd =
                      PAT_T16_LSL ||| ((imm5 <<< 6) ||| (rm <<< 3) ||| rd) := by simp [Nat.or_assoc]
        rw [hassoc]; simp [PAT_T16_LSL]; omega
      have hsys := t16_not_sys_of_lt (w := PAT_T16_LSL ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) (by omega)
      have ht5 : (PAT_T16_LSL ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP5 = PAT_T16_LSL := by
        rw [hf.2.2.2.2.2]; decide
      have ht7_lt : (PAT_T16_LSL ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7 < 0x0800 :=
        Nat.lt_of_le_of_lt Nat.and_le_left hlt_w
      simp only [hsys.1, hsys.2.1, hsys.2.2, ht5, hf.2.1, hf.2.2.1, hf.2.2.2.1, h1, beq_iff_eq,
            show ((PAT_T16_LSL ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7) ≠ PAT_T16_ADD_REG by unfold PAT_T16_ADD_REG; omega,
            show ((PAT_T16_LSL ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7) ≠ PAT_T16_SUB_REG by unfold PAT_T16_SUB_REG; omega,
            show ((PAT_T16_LSL ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7) ≠ PAT_T16_ADD_IMM3 by unfold PAT_T16_ADD_IMM3; omega,
            show ((PAT_T16_LSL ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7) ≠ PAT_T16_SUB_IMM3 by unfold PAT_T16_SUB_IMM3; omega, ↓reduceIte]
      simp [PAT_T16_LSL, PAT_T16_MOV_IMM, PAT_T16_CMP_IMM]
  | lsrImm rd rm imm5 =>
      rcases hwf with ⟨hrd, hrm, h1, h32⟩
      simp only [encodeCmInst, packT16, okLo, hrd, hrm, h1, h32, and_self, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hf := packT16_fields (base := PAT_T16_LSR) (by decide) (by decide) h32 hrm hrd
      have hlt_w : PAT_T16_LSR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd < 0x1000 := by
        have hp : ((imm5 <<< 6) ||| (rm <<< 3) ||| rd) < 2 ^ 11 :=
          lor_lt_two_pow (k := 11) (lor_lt_two_pow (k := 11) (shiftLeft_lt_two_pow (k := 5) (s := 6) h32)
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrm; omega)) (by omega)
        have hassoc : PAT_T16_LSR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd =
                      PAT_T16_LSR ||| ((imm5 <<< 6) ||| (rm <<< 3) ||| rd) := by simp [Nat.or_assoc]
        rw [hassoc]; exact Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_LSR; omega)
      have hsys := t16_not_sys_of_lt (w := PAT_T16_LSR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) (by omega)
      have ht5 : (PAT_T16_LSR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP5 = PAT_T16_LSR := by
        rw [hf.2.2.2.2.2]; decide
      have ht7_lt : (PAT_T16_LSR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7 < 0x1000 :=
        Nat.lt_of_le_of_lt Nat.and_le_left hlt_w
      simp only [hsys.1, hsys.2.1, hsys.2.2, ht5, hf.2.1, hf.2.2.1, hf.2.2.2.1, h1, beq_iff_eq,
            show ((PAT_T16_LSR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7) ≠ PAT_T16_ADD_REG by unfold PAT_T16_ADD_REG; omega,
            show ((PAT_T16_LSR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7) ≠ PAT_T16_SUB_REG by unfold PAT_T16_SUB_REG; omega,
            show ((PAT_T16_LSR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7) ≠ PAT_T16_ADD_IMM3 by unfold PAT_T16_ADD_IMM3; omega,
            show ((PAT_T16_LSR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7) ≠ PAT_T16_SUB_IMM3 by unfold PAT_T16_SUB_IMM3; omega, ↓reduceIte]
      simp [PAT_T16_LSL, PAT_T16_LSR, PAT_T16_MOV_IMM, PAT_T16_CMP_IMM]
  | asrImm rd rm imm5 =>
      rcases hwf with ⟨hrd, hrm, h1, h32⟩
      simp only [encodeCmInst, packT16, okLo, hrd, hrm, h1, h32, and_self, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hf := packT16_fields (base := PAT_T16_ASR) (by decide) (by decide) h32 hrm hrd
      have hlt_w : PAT_T16_ASR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd < 0x1800 := by
        have hp : ((imm5 <<< 6) ||| (rm <<< 3) ||| rd) < 2 ^ 11 :=
          lor_lt_two_pow (k := 11) (lor_lt_two_pow (k := 11) (shiftLeft_lt_two_pow (k := 5) (s := 6) h32)
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrm; omega)) (by omega)
        have hassoc : PAT_T16_ASR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd =
                      PAT_T16_ASR ||| ((imm5 <<< 6) ||| (rm <<< 3) ||| rd) := by simp [Nat.or_assoc]
        rw [hassoc]; exact Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_ASR; omega)
      have hsys := t16_not_sys_of_lt (w := PAT_T16_ASR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) (by omega)
      have ht5 : (PAT_T16_ASR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP5 = PAT_T16_ASR := by
        rw [hf.2.2.2.2.2]; decide
      have ht7_lt : (PAT_T16_ASR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7 < 0x1800 :=
        Nat.lt_of_le_of_lt Nat.and_le_left hlt_w
      simp only [hsys.1, hsys.2.1, hsys.2.2, ht5, hf.2.1, hf.2.2.1, hf.2.2.2.1, h1, beq_iff_eq,
            show ((PAT_T16_ASR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7) ≠ PAT_T16_ADD_REG by unfold PAT_T16_ADD_REG; omega,
            show ((PAT_T16_ASR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7) ≠ PAT_T16_SUB_REG by unfold PAT_T16_SUB_REG; omega,
            show ((PAT_T16_ASR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7) ≠ PAT_T16_ADD_IMM3 by unfold PAT_T16_ADD_IMM3; omega,
            show ((PAT_T16_ASR ||| (imm5 <<< 6) ||| (rm <<< 3) ||| rd) &&& MASK_TOP7) ≠ PAT_T16_SUB_IMM3 by unfold PAT_T16_SUB_IMM3; omega, ↓reduceIte]
      simp [PAT_T16_LSL, PAT_T16_LSR, PAT_T16_ASR, PAT_T16_MOV_IMM, PAT_T16_CMP_IMM]
  | andReg rd rm =>
      rcases hwf with ⟨hrd, hrm⟩
      simp only [encodeCmInst, okLo, hrd, hrm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hf := t16_dp_fields (base := PAT_T16_AND_REG) (by decide) hrm hrd
      have hsys := t16_not_sys_of_lt (w := PAT_T16_AND_REG ||| (rm <<< 3) ||| rd) (by
        have hp : ((rm <<< 3) ||| rd) < 64 := lor_lt_two_pow (k := 6) (shiftLeft_lt_two_pow (k := 3) (s := 3) hrm) (by omega)
        have h1 : PAT_T16_AND_REG ||| ((rm <<< 3) ||| rd) < 0xBE00 := Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_AND_REG; omega)
        simpa [Nat.or_assoc] using h1)
      have ht5  : (PAT_T16_AND_REG ||| (rm <<< 3) ||| rd) &&& MASK_TOP5  = 0x4000 := by rw [hf.2.2.2.2.2]; decide
      have ht7  : (PAT_T16_AND_REG ||| (rm <<< 3) ||| rd) &&& MASK_TOP7  = 0x4000 := by rw [hf.2.2.2.2.1]; decide
      have ht10 : (PAT_T16_AND_REG ||| (rm <<< 3) ||| rd) &&& MASK_TOP10 = PAT_T16_AND_REG := by rw [hf.2.2.1]; decide
      simp only [hsys.1, hsys.2.1, hsys.2.2, ht5, ht7, ht10, hf.1, hf.2.1, beq_iff_eq, ↓reduceIte]
      simp [PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_ADD_REG, PAT_T16_SUB_REG,
            PAT_T16_ADD_IMM3, PAT_T16_SUB_IMM3, PAT_T16_LSL, PAT_T16_LSR, PAT_T16_ASR, PAT_T16_AND_REG]
  | eorReg rd rm =>
      rcases hwf with ⟨hrd, hrm⟩
      simp only [encodeCmInst, okLo, hrd, hrm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hf := t16_dp_fields (base := PAT_T16_EOR_REG) (by decide) hrm hrd
      have hsys := t16_not_sys_of_lt (w := PAT_T16_EOR_REG ||| (rm <<< 3) ||| rd) (by
        have hp : ((rm <<< 3) ||| rd) < 64 := lor_lt_two_pow (k := 6) (shiftLeft_lt_two_pow (k := 3) (s := 3) hrm) (by omega)
        have h1 : PAT_T16_EOR_REG ||| ((rm <<< 3) ||| rd) < 0xBE00 := Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_EOR_REG; omega)
        simpa [Nat.or_assoc] using h1)
      have ht5  : (PAT_T16_EOR_REG ||| (rm <<< 3) ||| rd) &&& MASK_TOP5  = 0x4000 := by rw [hf.2.2.2.2.2]; decide
      have ht7  : (PAT_T16_EOR_REG ||| (rm <<< 3) ||| rd) &&& MASK_TOP7  = 0x4000 := by rw [hf.2.2.2.2.1]; decide
      have ht10 : (PAT_T16_EOR_REG ||| (rm <<< 3) ||| rd) &&& MASK_TOP10 = PAT_T16_EOR_REG := by rw [hf.2.2.1]; decide
      simp only [hsys.1, hsys.2.1, hsys.2.2, ht5, ht7, ht10, hf.1, hf.2.1, beq_iff_eq, ↓reduceIte]
      simp [PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_ADD_REG, PAT_T16_SUB_REG,
            PAT_T16_ADD_IMM3, PAT_T16_SUB_IMM3, PAT_T16_LSL, PAT_T16_LSR, PAT_T16_ASR,
            PAT_T16_AND_REG, PAT_T16_EOR_REG]
  | orrReg rd rm =>
      rcases hwf with ⟨hrd, hrm⟩
      simp only [encodeCmInst, okLo, hrd, hrm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hf := t16_dp_fields (base := PAT_T16_ORR_REG) (by decide) hrm hrd
      have hsys := t16_not_sys_of_lt (w := PAT_T16_ORR_REG ||| (rm <<< 3) ||| rd) (by
        have hp : ((rm <<< 3) ||| rd) < 64 := lor_lt_two_pow (k := 6) (shiftLeft_lt_two_pow (k := 3) (s := 3) hrm) (by omega)
        have h1 : PAT_T16_ORR_REG ||| ((rm <<< 3) ||| rd) < 0xBE00 := Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_ORR_REG; omega)
        simpa [Nat.or_assoc] using h1)
      have ht5  : (PAT_T16_ORR_REG ||| (rm <<< 3) ||| rd) &&& MASK_TOP5  = 0x4000 := by rw [hf.2.2.2.2.2]; decide
      have ht7  : (PAT_T16_ORR_REG ||| (rm <<< 3) ||| rd) &&& MASK_TOP7  = 0x4200 := by rw [hf.2.2.2.2.1]; decide
      have ht10 : (PAT_T16_ORR_REG ||| (rm <<< 3) ||| rd) &&& MASK_TOP10 = PAT_T16_ORR_REG := by rw [hf.2.2.1]; decide
      simp only [hsys.1, hsys.2.1, hsys.2.2, ht5, ht7, ht10, hf.1, hf.2.1, beq_iff_eq, ↓reduceIte]
      simp [PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_ADD_REG, PAT_T16_SUB_REG,
            PAT_T16_ADD_IMM3, PAT_T16_SUB_IMM3, PAT_T16_LSL, PAT_T16_LSR, PAT_T16_ASR,
            PAT_T16_AND_REG, PAT_T16_EOR_REG, PAT_T16_ORR_REG]
  | mulReg rd rm =>
      rcases hwf with ⟨hrd, hrm⟩
      simp only [encodeCmInst, okLo, hrd, hrm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hf := t16_dp_fields (base := PAT_T16_MUL_REG) (by decide) hrm hrd
      have hsys := t16_not_sys_of_lt (w := PAT_T16_MUL_REG ||| (rm <<< 3) ||| rd) (by
        have hp : ((rm <<< 3) ||| rd) < 64 := lor_lt_two_pow (k := 6) (shiftLeft_lt_two_pow (k := 3) (s := 3) hrm) (by omega)
        have h1 : PAT_T16_MUL_REG ||| ((rm <<< 3) ||| rd) < 0xBE00 := Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_MUL_REG; omega)
        simpa [Nat.or_assoc] using h1)
      have ht5  : (PAT_T16_MUL_REG ||| (rm <<< 3) ||| rd) &&& MASK_TOP5  = 0x4000 := by rw [hf.2.2.2.2.2]; decide
      have ht7  : (PAT_T16_MUL_REG ||| (rm <<< 3) ||| rd) &&& MASK_TOP7  = 0x4200 := by rw [hf.2.2.2.2.1]; decide
      have ht10 : (PAT_T16_MUL_REG ||| (rm <<< 3) ||| rd) &&& MASK_TOP10 = PAT_T16_MUL_REG := by rw [hf.2.2.1]; decide
      simp only [hsys.1, hsys.2.1, hsys.2.2, ht5, ht7, ht10, hf.1, hf.2.1, beq_iff_eq, ↓reduceIte]
      simp [PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_ADD_REG, PAT_T16_SUB_REG,
            PAT_T16_ADD_IMM3, PAT_T16_SUB_IMM3, PAT_T16_LSL, PAT_T16_LSR, PAT_T16_ASR,
            PAT_T16_AND_REG, PAT_T16_EOR_REG, PAT_T16_ORR_REG, PAT_T16_MUL_REG]
  | movHi rd rm =>
      rcases hwf with ⟨hrd, hrm, hne⟩
      simp only [encodeCmInst, okHi, hrd, hrm, hne, decide_true, decide_false, Bool.not_false, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      let w := PAT_T16_MOV_HI ||| (bf rd 3 1 <<< 7) ||| (rm <<< 3) ||| (rd &&& 7)
      change decodeEncoded (.t16 w) = _
      change isThumb2Prefix w = false at hpref
      change w < 65536 at hwlt
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hd_lt : bf rd 3 1 < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have hr0_lt : (rd &&& 7) < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have hp : ((bf rd 3 1 <<< 7) ||| (rm <<< 3) ||| (rd &&& 7)) < 2 ^ 8 :=
        lor_lt_two_pow (k := 8) (lor_lt_two_pow (k := 8) (shiftLeft_lt_two_pow (k := 1) (s := 7) hd_lt)
          (by have := shiftLeft_lt_two_pow (k := 4) (s := 3) hrm; omega)) (by omega)
      have hassoc : w = PAT_T16_MOV_HI ||| ((bf rd 3 1 <<< 7) ||| (rm <<< 3) ||| (rd &&& 7)) := by simp [w, Nat.or_assoc]
      have hlt_w : w < 0x4700 := by rw [hassoc]; exact Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_MOV_HI; omega)
      have hsys := t16_not_sys_of_lt (by omega : w < 0xBE00)
      have ht8 : w &&& MASK_TOP8 = PAT_T16_MOV_HI := by rw [hassoc, and_mask_of_lt (k := 8) (by decide) hp]; decide
      have ht7 : w &&& MASK_TOP7 = 0x4600 := by rw [hassoc, and_mask_of_lt (k := 8) (by decide) hp]; decide
      have ht5 : w &&& MASK_TOP5 = 0x4000 := by rw [hassoc, and_mask_of_lt (k := 8) (by decide) hp]; decide
      have ht10_ge : 0x4600 ≤ w &&& MASK_TOP10 := by
        have hbit : w &&& MASK_TOP8 ≤ w &&& MASK_TOP10 := by
          calc w &&& MASK_TOP8 = w &&& (MASK_TOP10 &&& MASK_TOP8) := by rw [show MASK_TOP10 &&& MASK_TOP8 = MASK_TOP8 by decide]
            _ = (w &&& MASK_TOP10) &&& MASK_TOP8 := by rw [Nat.and_assoc]
            _ ≤ w &&& MASK_TOP10 := Nat.and_le_left
        rw [ht8] at hbit; unfold PAT_T16_MOV_HI at hbit; exact hbit
      have h_b7 : bf w 7 1 = bf rd 3 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_bf_1]
        by_cases hi : i < 1
        · have hi0 : i = 0 := by omega
          subst hi0
          simp only [w, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hba : PAT_T16_MOV_HI.testBit 7 = false := by decide
          have hrm0 : rm.testBit (7 - 3) = false := testBit_false_of_lt_pow2 (k := 4) hrm (by omega)
          have hr00 : (rd &&& 7).testBit 7 = false := testBit_false_of_lt_pow2 (k := 3) hr0_lt (by omega)
          simp [hba, hrm0, hr00]
        · have hd0 : (bf rd 3 1).testBit i = false := testBit_false_of_lt_pow2 (k := 1) hd_lt (by omega)
          simp [hi, hd0]
      have h_r0 : w &&& 7 = rd &&& 7 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_and_7, tb_and_7]
        by_cases hi : i < 3
        · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, tb_and_7]
          have hba : PAT_T16_MOV_HI.testBit i = false := testBit_false_of_and_zero (k := 3) (by decide) hi
          simp [hba, show ¬(7 ≤ i) by omega, show ¬(3 ≤ i) by omega]
        · simp [hi]
      have h_rm : bf w 3 15 = rm := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_bf_15]
        by_cases hi : i < 4
        · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hba : PAT_T16_MOV_HI.testBit (i + 3) = false := testBit_false_of_and_zero (k := 8) (by decide) (by omega)
          have hr00 : (rd &&& 7).testBit (i + 3) = false := testBit_false_of_lt_pow2 (k := 3) hr0_lt (by omega)
          have hsub : i + 3 - 3 = i := by omega
          simp [hba, hr00, hsub, show ¬(7 ≤ i + 3) by omega, show 3 ≤ i + 3 by omega]
        · have hrm0 : rm.testBit i = false := testBit_false_of_lt_pow2 (k := 4) hrm (by omega)
          simp [hi, hrm0]
      have h_rd : ((bf w 7 1) <<< 3) ||| (w &&& 7) = rd := by
        rw [h_b7, h_r0]; exact reg4_split_roundtrip rd hrd
      simp [hsys.1, hsys.2.1, ht5, ht7, ht8, h_rd, h_rm, hne,
            show w &&& MASK_TOP10 ≠ PAT_T16_AND_REG by unfold PAT_T16_AND_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_EOR_REG by unfold PAT_T16_EOR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_ORR_REG by unfold PAT_T16_ORR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_MUL_REG by unfold PAT_T16_MUL_REG; omega,
            PAT_T16_BKPT, PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_ADD_REG, PAT_T16_SUB_REG,
            PAT_T16_ADD_IMM3, PAT_T16_SUB_IMM3, PAT_T16_LSL, PAT_T16_LSR, PAT_T16_ASR, PAT_T16_MOV_HI]
  | ldrImm rd rn imm =>
      rcases hwf with ⟨hrd, hrn, hhi, hmod⟩
      simp only [encodeCmInst, packT16, okLo, hrd, hrn, hhi, hmod, and_self, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      let w := PAT_T16_LDR_IMM ||| (bf imm 2 31 <<< 6) ||| (rn <<< 3) ||| rd
      change decodeEncoded (.t16 w) = _
      change isThumb2Prefix w = false at hpref
      change w < 65536 at hwlt
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have ha_lt : bf imm 2 31 < 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have hf := packT16_fields (base := PAT_T16_LDR_IMM) (by decide) (by decide) ha_lt hrn hrd
      have hlt_w : w < 0x7000 := by
        have hp : ((bf imm 2 31 <<< 6) ||| (rn <<< 3) ||| rd) < 2 ^ 11 :=
          lor_lt_two_pow (k := 11) (lor_lt_two_pow (k := 11) (shiftLeft_lt_two_pow (k := 5) (s := 6) ha_lt)
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn; omega)) (by omega)
        have hassoc : w = PAT_T16_LDR_IMM ||| ((bf imm 2 31 <<< 6) ||| (rn <<< 3) ||| rd) := by simp [w, Nat.or_assoc]
        rw [hassoc]; exact Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_LDR_IMM; omega)
      have hsys := t16_not_sys_of_lt (by omega : w < 0xBE00)
      have ht5 : w &&& MASK_TOP5 = PAT_T16_LDR_IMM := by rw [hf.2.2.2.2.2]; decide
      have hle_m : ∀ m, (m &&& MASK_TOP5 = MASK_TOP5) → 0x6800 ≤ w &&& m := by
        intro m hm
        have h1 : w &&& MASK_TOP5 ≤ w &&& m := by
          calc w &&& MASK_TOP5 = w &&& (m &&& MASK_TOP5) := by rw [hm]
            _ = (w &&& m) &&& MASK_TOP5 := by rw [Nat.and_assoc]
            _ ≤ w &&& m := Nat.and_le_left
        rw [ht5] at h1; unfold PAT_T16_LDR_IMM at h1; exact h1
      have ht7_ge  : 0x6800 ≤ w &&& MASK_TOP7  := hle_m MASK_TOP7  (by decide)
      have ht8_ge  : 0x6800 ≤ w &&& MASK_TOP8  := hle_m MASK_TOP8  (by decide)
      have ht10_ge : 0x6800 ≤ w &&& MASK_TOP10 := hle_m MASK_TOP10 (by decide)
      have hbx_ge  : 0x6800 ≤ w &&& MASK_BX    := hle_m MASK_BX    (by decide)
      simp [hsys.1, hsys.2.1, hsys.2.2, ht5,
            show w &&& MASK_TOP7  ≠ PAT_T16_ADD_REG  by unfold PAT_T16_ADD_REG; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_SUB_REG  by unfold PAT_T16_SUB_REG; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_ADD_IMM3 by unfold PAT_T16_ADD_IMM3; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_SUB_IMM3 by unfold PAT_T16_SUB_IMM3; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_AND_REG  by unfold PAT_T16_AND_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_EOR_REG  by unfold PAT_T16_EOR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_ORR_REG  by unfold PAT_T16_ORR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_MUL_REG  by unfold PAT_T16_MUL_REG; omega,
            show w &&& MASK_TOP8  ≠ PAT_T16_MOV_HI   by unfold PAT_T16_MOV_HI; omega,
            show w &&& MASK_BX    ≠ PAT_T16_BX       by unfold PAT_T16_BX; omega,
            PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_LSL, PAT_T16_LSR, PAT_T16_ASR, PAT_T16_LDR_IMM]
      exact ⟨hf.2.1, hf.2.2.1, by rw [show bf w 6 31 = bf imm 2 31 from hf.2.2.2.1]; exact ldr_imm_roundtrip imm hhi hmod⟩
  | strImm rd rn imm =>
      rcases hwf with ⟨hrd, hrn, hhi, hmod⟩
      simp only [encodeCmInst, packT16, okLo, hrd, hrn, hhi, hmod, and_self, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      let w := PAT_T16_STR_IMM ||| (bf imm 2 31 <<< 6) ||| (rn <<< 3) ||| rd
      change decodeEncoded (.t16 w) = _
      change isThumb2Prefix w = false at hpref
      change w < 65536 at hwlt
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have ha_lt : bf imm 2 31 < 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have hf := packT16_fields (base := PAT_T16_STR_IMM) (by decide) (by decide) ha_lt hrn hrd
      have hlt_w : w < 0x6800 := by
        have hp : ((bf imm 2 31 <<< 6) ||| (rn <<< 3) ||| rd) < 2 ^ 11 :=
          lor_lt_two_pow (k := 11) (lor_lt_two_pow (k := 11) (shiftLeft_lt_two_pow (k := 5) (s := 6) ha_lt)
            (by have := shiftLeft_lt_two_pow (k := 3) (s := 3) hrn; omega)) (by omega)
        have hassoc : w = PAT_T16_STR_IMM ||| ((bf imm 2 31 <<< 6) ||| (rn <<< 3) ||| rd) := by simp [w, Nat.or_assoc]
        rw [hassoc]; exact Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_STR_IMM; omega)
      have hsys := t16_not_sys_of_lt (by omega : w < 0xBE00)
      have ht5 : w &&& MASK_TOP5 = PAT_T16_STR_IMM := by rw [hf.2.2.2.2.2]; decide
      have hle_m : ∀ m, (m &&& MASK_TOP5 = MASK_TOP5) → 0x6000 ≤ w &&& m := by
        intro m hm
        have h1 : w &&& MASK_TOP5 ≤ w &&& m := by
          calc w &&& MASK_TOP5 = w &&& (m &&& MASK_TOP5) := by rw [hm]
            _ = (w &&& m) &&& MASK_TOP5 := by rw [Nat.and_assoc]
            _ ≤ w &&& m := Nat.and_le_left
        rw [ht5] at h1; unfold PAT_T16_STR_IMM at h1; exact h1
      have ht7_ge  : 0x6000 ≤ w &&& MASK_TOP7  := hle_m MASK_TOP7  (by decide)
      have ht8_ge  : 0x6000 ≤ w &&& MASK_TOP8  := hle_m MASK_TOP8  (by decide)
      have ht10_ge : 0x6000 ≤ w &&& MASK_TOP10 := hle_m MASK_TOP10 (by decide)
      have hbx_ge  : 0x6000 ≤ w &&& MASK_BX    := hle_m MASK_BX    (by decide)
      simp [hsys.1, hsys.2.1, hsys.2.2, ht5,
            show w &&& MASK_TOP7  ≠ PAT_T16_ADD_REG  by unfold PAT_T16_ADD_REG; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_SUB_REG  by unfold PAT_T16_SUB_REG; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_ADD_IMM3 by unfold PAT_T16_ADD_IMM3; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_SUB_IMM3 by unfold PAT_T16_SUB_IMM3; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_AND_REG  by unfold PAT_T16_AND_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_EOR_REG  by unfold PAT_T16_EOR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_ORR_REG  by unfold PAT_T16_ORR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_MUL_REG  by unfold PAT_T16_MUL_REG; omega,
            show w &&& MASK_TOP8  ≠ PAT_T16_MOV_HI   by unfold PAT_T16_MOV_HI; omega,
            show w &&& MASK_BX    ≠ PAT_T16_BX       by unfold PAT_T16_BX; omega,
            PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_LSL, PAT_T16_LSR, PAT_T16_ASR, PAT_T16_LDR_IMM, PAT_T16_STR_IMM]
      exact ⟨hf.2.1, hf.2.2.1, by rw [show bf w 6 31 = bf imm 2 31 from hf.2.2.2.1]; exact ldr_imm_roundtrip imm hhi hmod⟩
  | push mask9 =>
      rcases hwf with ⟨h1, h512⟩
      simp only [encodeCmInst, h1, h512, and_self, decide_true, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      let w := PAT_T16_PUSH ||| mask9
      change decodeEncoded (.t16 w) = _
      change isThumb2Prefix w = false at hpref
      change w < 65536 at hwlt
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hlt_w : w < 0xB600 := Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_PUSH; omega)
      have hsys := t16_not_sys_of_lt (by omega : w < 0xBE00)
      have ht7 : w &&& MASK_TOP7 = PAT_T16_PUSH := by rw [and_mask_of_lt (k := 9) (by decide) h512]; decide
      have ht5 : w &&& MASK_TOP5 = 0xB000 := by rw [and_mask_of_lt (k := 9) (by decide) h512]; decide
      have hle_m : ∀ m, (m &&& MASK_TOP7 = MASK_TOP7) → 0xB400 ≤ w &&& m := by
        intro m hm
        have h1 : w &&& MASK_TOP7 ≤ w &&& m := by
          calc w &&& MASK_TOP7 = w &&& (m &&& MASK_TOP7) := by rw [hm]
            _ = (w &&& m) &&& MASK_TOP7 := by rw [Nat.and_assoc]
            _ ≤ w &&& m := Nat.and_le_left
        rw [ht7] at h1; unfold PAT_T16_PUSH at h1; exact h1
      have ht8_ge  : 0xB400 ≤ w &&& MASK_TOP8  := hle_m MASK_TOP8  (by decide)
      have ht10_ge : 0xB400 ≤ w &&& MASK_TOP10 := hle_m MASK_TOP10 (by decide)
      have hbx_ge  : 0xB400 ≤ w &&& MASK_BX    := hle_m MASK_BX    (by decide)
      have hm9 : w &&& 511 = mask9 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_and_511]
        by_cases hi : i < 9
        · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or]
          have hba : PAT_T16_PUSH.testBit i = false := testBit_false_of_and_zero (k := 9) (by decide) hi
          simp [hba]
        · have hm0 : mask9.testBit i = false := testBit_false_of_lt_pow2 (k := 9) h512 (by omega)
          simp [hi, hm0]
      simp [hsys.1, hsys.2.1, hsys.2.2, ht5, ht7, hm9, h1,
            show w &&& MASK_TOP10 ≠ PAT_T16_AND_REG by unfold PAT_T16_AND_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_EOR_REG by unfold PAT_T16_EOR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_ORR_REG by unfold PAT_T16_ORR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_MUL_REG by unfold PAT_T16_MUL_REG; omega,
            show w &&& MASK_TOP8  ≠ PAT_T16_MOV_HI  by unfold PAT_T16_MOV_HI; omega,
            show w &&& MASK_BX    ≠ PAT_T16_BX      by unfold PAT_T16_BX; omega,
            PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_ADD_REG, PAT_T16_SUB_REG,
            PAT_T16_ADD_IMM3, PAT_T16_SUB_IMM3, PAT_T16_LSL, PAT_T16_LSR, PAT_T16_ASR,
            PAT_T16_LDR_IMM, PAT_T16_STR_IMM, PAT_T16_PUSH]
  | pop mask9 =>
      rcases hwf with ⟨h1, h512⟩
      simp only [encodeCmInst, h1, h512, and_self, decide_true, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      let w := PAT_T16_POP ||| mask9
      change decodeEncoded (.t16 w) = _
      change isThumb2Prefix w = false at hpref
      change w < 65536 at hwlt
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hlt_w : w < 0xBE00 := Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_POP; omega)
      have hsys := t16_not_sys_of_lt hlt_w
      have ht7 : w &&& MASK_TOP7 = PAT_T16_POP := by rw [and_mask_of_lt (k := 9) (by decide) h512]; decide
      have ht5 : w &&& MASK_TOP5 = 0xB800 := by rw [and_mask_of_lt (k := 9) (by decide) h512]; decide
      have hle_m : ∀ m, (m &&& MASK_TOP7 = MASK_TOP7) → 0xBC00 ≤ w &&& m := by
        intro m hm
        have h1 : w &&& MASK_TOP7 ≤ w &&& m := by
          calc w &&& MASK_TOP7 = w &&& (m &&& MASK_TOP7) := by rw [hm]
            _ = (w &&& m) &&& MASK_TOP7 := by rw [Nat.and_assoc]
            _ ≤ w &&& m := Nat.and_le_left
        rw [ht7] at h1; unfold PAT_T16_POP at h1; exact h1
      have ht8_ge  : 0xBC00 ≤ w &&& MASK_TOP8  := hle_m MASK_TOP8  (by decide)
      have ht10_ge : 0xBC00 ≤ w &&& MASK_TOP10 := hle_m MASK_TOP10 (by decide)
      have hbx_ge  : 0xBC00 ≤ w &&& MASK_BX    := hle_m MASK_BX    (by decide)
      have hm9 : w &&& 511 = mask9 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_and_511]
        by_cases hi : i < 9
        · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or]
          have hba : PAT_T16_POP.testBit i = false := testBit_false_of_and_zero (k := 9) (by decide) hi
          simp [hba]
        · have hm0 : mask9.testBit i = false := testBit_false_of_lt_pow2 (k := 9) h512 (by omega)
          simp [hi, hm0]
      simp [hsys.1, hsys.2.1, hsys.2.2, ht5, ht7, hm9, h1,
            show w &&& MASK_TOP10 ≠ PAT_T16_AND_REG by unfold PAT_T16_AND_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_EOR_REG by unfold PAT_T16_EOR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_ORR_REG by unfold PAT_T16_ORR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_MUL_REG by unfold PAT_T16_MUL_REG; omega,
            show w &&& MASK_TOP8  ≠ PAT_T16_MOV_HI  by unfold PAT_T16_MOV_HI; omega,
            show w &&& MASK_BX    ≠ PAT_T16_BX      by unfold PAT_T16_BX; omega,
            PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_ADD_REG, PAT_T16_SUB_REG,
            PAT_T16_ADD_IMM3, PAT_T16_SUB_IMM3, PAT_T16_LSL, PAT_T16_LSR, PAT_T16_ASR,
            PAT_T16_LDR_IMM, PAT_T16_STR_IMM, PAT_T16_PUSH, PAT_T16_POP]
  | bx rm =>
      rcases hwf with ⟨hrm, hne⟩
      have he : encodeCmInst (.bx rm) = .t16 (PAT_T16_BX ||| (rm <<< 3)) := by simp [encodeCmInst, okHi, hrm, hne]
      rw [he] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      let w := PAT_T16_BX ||| (rm <<< 3)
      change decodeEncoded (.t16 w) = _
      change isThumb2Prefix w = false at hpref
      change w < 65536 at hwlt
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hp : (rm <<< 3) < 2 ^ 7 := shiftLeft_lt_two_pow (k := 4) (s := 3) hrm
      have hlt_w : w < 0x4780 := Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_BX; omega)
      have hsys := t16_not_sys_of_lt (by omega : w < 0xBE00)
      have ht8 : w &&& MASK_TOP8 = 0x4700 := by rw [and_mask_of_lt (k := 7) (by decide) hp]; decide
      have ht7 : w &&& MASK_TOP7 = 0x4600 := by rw [and_mask_of_lt (k := 7) (by decide) hp]; decide
      have ht5 : w &&& MASK_TOP5 = 0x4000 := by rw [and_mask_of_lt (k := 7) (by decide) hp]; decide
      have hbx : w &&& MASK_BX = PAT_T16_BX := by
        have hpm : (rm <<< 3) &&& 0x0078 = (rm <<< 3) := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.testBit_shiftLeft]
          by_cases h3 : 3 ≤ i
          · by_cases h7 : i < 7
            · have hm : (0x0078 : Nat).testBit i = true := by
                have : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
                rcases this with rfl | rfl | rfl | rfl <;> decide
              simp [h3, hm]
            · have hrm0 : rm.testBit (i - 3) = false := testBit_false_of_lt_pow2 (k := 4) hrm (by omega)
              simp [h3, hrm0]
          · simp [h3]
        rw [and_mask_of_disjoint (pm := 0x0078) (by decide) hpm]; decide
      have ht10_ge : 0x4700 ≤ w &&& MASK_TOP10 := by
        have h1 : w &&& MASK_TOP8 ≤ w &&& MASK_TOP10 := by
          calc w &&& MASK_TOP8 = w &&& (MASK_TOP10 &&& MASK_TOP8) := by rw [show MASK_TOP10 &&& MASK_TOP8 = MASK_TOP8 by decide]
            _ = (w &&& MASK_TOP10) &&& MASK_TOP8 := by rw [Nat.and_assoc]
            _ ≤ w &&& MASK_TOP10 := Nat.and_le_left
        rw [ht8] at h1; exact h1
      have h_rm : bf w 3 15 = rm := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_bf_15]
        by_cases hi : i < 4
        · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hba : PAT_T16_BX.testBit (i + 3) = false := testBit_false_of_and_zero (k := 7) (by decide) (by omega)
          have hsub : i + 3 - 3 = i := by omega
          simp [hba, hsub, show 3 ≤ i + 3 by omega]
        · have hrm0 : rm.testBit i = false := testBit_false_of_lt_pow2 (k := 4) hrm (by omega)
          simp [hi, hrm0]
      simp [hsys.1, hsys.2.1, ht5, ht7, ht8, hbx, h_rm, hne,
            show w &&& MASK_TOP10 ≠ PAT_T16_AND_REG by unfold PAT_T16_AND_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_EOR_REG by unfold PAT_T16_EOR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_ORR_REG by unfold PAT_T16_ORR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_MUL_REG by unfold PAT_T16_MUL_REG; omega,
            PAT_T16_BKPT, PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_ADD_REG, PAT_T16_SUB_REG,
            PAT_T16_ADD_IMM3, PAT_T16_SUB_IMM3, PAT_T16_LSL, PAT_T16_LSR, PAT_T16_ASR,
            PAT_T16_MOV_HI, PAT_T16_BX]
  | bCond cond imm =>
      rcases hwf with ⟨hc, hlo, hhi, hev⟩
      simp only [encodeCmInst, okCond, okBranchDisp, hc, hlo, hhi, hev, and_self, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      let u8 := encodeSignedHalf BCOND_SIGN imm
      let w  := PAT_T16_B_COND ||| (cond <<< 8) ||| u8
      change decodeEncoded (.t16 w) = _
      change isThumb2Prefix w = false at hpref
      change w < 65536 at hwlt
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hu8 : u8 < 256 := encodeSignedHalf_lt BCOND_SIGN imm hlo hhi
      have hc16 : cond < 16 := by unfold COND_MAX at hc; omega
      have hp : ((cond <<< 8) ||| u8) < 2 ^ 12 :=
        lor_lt_two_pow (k := 12) (shiftLeft_lt_two_pow (k := 4) (s := 8) hc16) (by omega)
      have hassoc : w = PAT_T16_B_COND ||| ((cond <<< 8) ||| u8) := by simp [w, Nat.or_assoc]
      have ht4 : w &&& MASK_TOP4 = PAT_T16_B_COND := by rw [hassoc, and_mask_of_lt (k := 12) (by decide) hp]; decide
      have hle_m : ∀ m, (m &&& MASK_TOP4 = MASK_TOP4) → 0xD000 ≤ w &&& m := by
        intro m hm
        have h1 : w &&& MASK_TOP4 ≤ w &&& m := by
          calc w &&& MASK_TOP4 = w &&& (m &&& MASK_TOP4) := by rw [hm]
            _ = (w &&& m) &&& MASK_TOP4 := by rw [Nat.and_assoc]
            _ ≤ w &&& m := Nat.and_le_left
        rw [ht4] at h1; unfold PAT_T16_B_COND at h1; exact h1
      have hw_ge   : 0xD000 ≤ w := Nat.le_trans (by decide : 0xD000 ≤ PAT_T16_B_COND) (Nat.le_trans (le_lor_left _ _) (le_lor_left _ _))
      have ht5_ge  : 0xD000 ≤ w &&& MASK_TOP5  := hle_m MASK_TOP5  (by decide)
      have ht7_ge  : 0xD000 ≤ w &&& MASK_TOP7  := hle_m MASK_TOP7  (by decide)
      have ht8_ge  : 0xD000 ≤ w &&& MASK_TOP8  := hle_m MASK_TOP8  (by decide)
      have ht10_ge : 0xD000 ≤ w &&& MASK_TOP10 := hle_m MASK_TOP10 (by decide)
      have hbx_ge  : 0xD000 ≤ w &&& MASK_BX    := hle_m MASK_BX    (by decide)
      have h_c : bf w 8 15 = cond := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_bf_15]
        by_cases hi : i < 4
        · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hba : PAT_T16_B_COND.testBit (i + 8) = false := testBit_false_of_and_zero (k := 12) (by decide) (by omega)
          have hu0 : u8.testBit (i + 8) = false := testBit_false_of_lt_pow2 (k := 8) hu8 (by omega)
          have hsub : i + 8 - 8 = i := by omega
          simp [hba, hu0, hsub, show 8 ≤ i + 8 by omega]
        · have hc0 : cond.testBit i = false := testBit_false_of_lt_pow2 (k := 4) hc16 (by omega)
          simp [hi, hc0]
      have h_u8 : w &&& 255 = u8 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_and_255]
        by_cases hi : i < 8
        · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hba : PAT_T16_B_COND.testBit i = false := testBit_false_of_and_zero (k := 12) (by decide) (by omega)
          simp [hba, show ¬(8 ≤ i) by omega]
        · have hu0 : u8.testBit i = false := testBit_false_of_lt_pow2 (k := 8) hu8 (by omega)
          simp [hi, hu0]
      have hdec : decodeSignedHalf BCOND_SIGN u8 = imm :=
        decodeSignedHalf_encodeSignedHalf BCOND_SIGN imm hlo hhi hev
      simp [ht4, h_c, h_u8, okCond, hc, hdec,
            show w ≠ PAT_T16_NOP by unfold PAT_T16_NOP; omega,
            show w ≠ PAT_T16_WFI by unfold PAT_T16_WFI; omega,
            show w &&& MASK_TOP8  ≠ PAT_T16_BKPT     by unfold PAT_T16_BKPT; omega,
            show w &&& MASK_TOP5  ≠ PAT_T16_MOV_IMM  by unfold PAT_T16_MOV_IMM; omega,
            show w &&& MASK_TOP5  ≠ PAT_T16_CMP_IMM  by unfold PAT_T16_CMP_IMM; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_ADD_REG  by unfold PAT_T16_ADD_REG; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_SUB_REG  by unfold PAT_T16_SUB_REG; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_ADD_IMM3 by unfold PAT_T16_ADD_IMM3; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_SUB_IMM3 by unfold PAT_T16_SUB_IMM3; omega,
            show w &&& MASK_TOP5  ≠ PAT_T16_LSL      by unfold PAT_T16_LSL; omega,
            show w &&& MASK_TOP5  ≠ PAT_T16_LSR      by unfold PAT_T16_LSR; omega,
            show w &&& MASK_TOP5  ≠ PAT_T16_ASR      by unfold PAT_T16_ASR; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_AND_REG  by unfold PAT_T16_AND_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_EOR_REG  by unfold PAT_T16_EOR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_ORR_REG  by unfold PAT_T16_ORR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_MUL_REG  by unfold PAT_T16_MUL_REG; omega,
            show w &&& MASK_TOP8  ≠ PAT_T16_MOV_HI   by unfold PAT_T16_MOV_HI; omega,
            show w &&& MASK_BX    ≠ PAT_T16_BX       by unfold PAT_T16_BX; omega,
            show w &&& MASK_TOP5  ≠ PAT_T16_LDR_IMM  by unfold PAT_T16_LDR_IMM; omega,
            show w &&& MASK_TOP5  ≠ PAT_T16_STR_IMM  by unfold PAT_T16_STR_IMM; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_PUSH     by unfold PAT_T16_PUSH; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_POP      by unfold PAT_T16_POP; omega]
  | bUncond imm =>
      rcases hwf with ⟨hlo, hhi, hev⟩
      simp only [encodeCmInst, okBranchDisp, hlo, hhi, hev, and_self, decide_true, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      let u11 := encodeSignedHalf BUNCOND_SIGN imm
      let w   := PAT_T16_B_UNCOND ||| u11
      change decodeEncoded (.t16 w) = _
      change isThumb2Prefix w = false at hpref
      change w < 65536 at hwlt
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hu11 : u11 < 2 ^ 11 := encodeSignedHalf_lt BUNCOND_SIGN imm hlo hhi
      have ht5 : w &&& MASK_TOP5 = PAT_T16_B_UNCOND := by rw [and_mask_of_lt (k := 11) (by decide) hu11]; decide
      have ht4 : w &&& MASK_TOP4 = 0xE000 := by rw [and_mask_of_lt (k := 11) (by decide) hu11]; decide
      have hle_m : ∀ m, (m &&& MASK_TOP5 = MASK_TOP5) → 0xE000 ≤ w &&& m := by
        intro m hm
        have h1 : w &&& MASK_TOP5 ≤ w &&& m := by
          calc w &&& MASK_TOP5 = w &&& (m &&& MASK_TOP5) := by rw [hm]
            _ = (w &&& m) &&& MASK_TOP5 := by rw [Nat.and_assoc]
            _ ≤ w &&& m := Nat.and_le_left
        rw [ht5] at h1; unfold PAT_T16_B_UNCOND at h1; exact h1
      have hw_ge   : 0xE000 ≤ w := Nat.le_trans (by decide : 0xE000 ≤ PAT_T16_B_UNCOND) (le_lor_left _ _)
      have ht7_ge  : 0xE000 ≤ w &&& MASK_TOP7  := hle_m MASK_TOP7  (by decide)
      have ht8_ge  : 0xE000 ≤ w &&& MASK_TOP8  := hle_m MASK_TOP8  (by decide)
      have ht10_ge : 0xE000 ≤ w &&& MASK_TOP10 := hle_m MASK_TOP10 (by decide)
      have hbx_ge  : 0xE000 ≤ w &&& MASK_BX    := hle_m MASK_BX    (by decide)
      have h_u11 : w &&& 2047 = u11 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_and_2047]
        by_cases hi : i < 11
        · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or]
          have hba : PAT_T16_B_UNCOND.testBit i = false := testBit_false_of_and_zero (k := 11) (by decide) hi
          simp [hba]
        · have hu0 : u11.testBit i = false := testBit_false_of_lt_pow2 (k := 11) hu11 (by omega)
          simp [hi, hu0]
      have hdec : decodeSignedHalf BUNCOND_SIGN u11 = imm :=
        decodeSignedHalf_encodeSignedHalf BUNCOND_SIGN imm hlo hhi hev
      simp [ht4, ht5, h_u11, hdec,
            show w ≠ PAT_T16_NOP by unfold PAT_T16_NOP; omega,
            show w ≠ PAT_T16_WFI by unfold PAT_T16_WFI; omega,
            show w &&& MASK_TOP8  ≠ PAT_T16_BKPT     by unfold PAT_T16_BKPT; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_ADD_REG  by unfold PAT_T16_ADD_REG; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_SUB_REG  by unfold PAT_T16_SUB_REG; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_ADD_IMM3 by unfold PAT_T16_ADD_IMM3; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_SUB_IMM3 by unfold PAT_T16_SUB_IMM3; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_AND_REG  by unfold PAT_T16_AND_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_EOR_REG  by unfold PAT_T16_EOR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_ORR_REG  by unfold PAT_T16_ORR_REG; omega,
            show w &&& MASK_TOP10 ≠ PAT_T16_MUL_REG  by unfold PAT_T16_MUL_REG; omega,
            show w &&& MASK_TOP8  ≠ PAT_T16_MOV_HI   by unfold PAT_T16_MOV_HI; omega,
            show w &&& MASK_BX    ≠ PAT_T16_BX       by unfold PAT_T16_BX; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_PUSH     by unfold PAT_T16_PUSH; omega,
            show w &&& MASK_TOP7  ≠ PAT_T16_POP      by unfold PAT_T16_POP; omega,
            PAT_T16_MOV_IMM, PAT_T16_CMP_IMM, PAT_T16_LSL, PAT_T16_LSR, PAT_T16_ASR,
            PAT_T16_LDR_IMM, PAT_T16_STR_IMM, PAT_T16_B_COND, PAT_T16_B_UNCOND]
  | nop => decide
  | wfi => decide
  | bkpt imm8 =>
      change imm8 < 256 at hwf
      have he : encodeCmInst (.bkpt imm8) = .t16 (PAT_T16_BKPT ||| imm8) := by simp [encodeCmInst, hwf]
      rw [he] at hbp ⊢
      rcases hbp with ⟨_, _, hwlt, hpref⟩
      let w := PAT_T16_BKPT ||| imm8
      change decodeEncoded (.t16 w) = _
      change isThumb2Prefix w = false at hpref
      change w < 65536 at hwlt
      simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte, decodeT16, and_65535_eq hwlt]
      have hlt_w : w < 0xBF00 := Nat.lt_of_le_of_lt Nat.or_le_add (by unfold PAT_T16_BKPT; omega)
      have ht8 : w &&& MASK_TOP8 = PAT_T16_BKPT := by rw [and_mask_of_lt (k := 8) (by decide) hwf]; decide
      have hi8 : w &&& 255 = imm8 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_and_255]
        by_cases hi : i < 8
        · simp only [w, hi, decide_true, Bool.true_and, Nat.testBit_or]
          have hba : PAT_T16_BKPT.testBit i = false := testBit_false_of_and_zero (k := 8) (by decide) hi
          simp [hba]
        · have hm0 : imm8.testBit i = false := testBit_false_of_lt_pow2 (k := 8) hwf (by omega)
          simp [hi, hm0]
      simp [ht8, hi8, show w ≠ PAT_T16_NOP by unfold PAT_T16_NOP; omega,
            show w ≠ PAT_T16_WFI by unfold PAT_T16_WFI; omega]
  | movw rd imm16 =>
      rcases hwf with ⟨hrd, himm⟩
      simp only [encodeCmInst, okT32Reg, hrd, himm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, h1lt, h2lt, hpref⟩
      have hrd16 : rd < 16 := by unfold REG_R12 REG_LR at hrd; omega
      have hm := movwt_imm16_roundtrip PAT_T32_MOVW rd imm16 (Or.inl rfl) hrd16 himm
      simp only [decodeEncoded, hpref, ↓reduceIte, decodeT32, and_65535_eq h1lt, and_65535_eq h2lt,
                 hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, okT32Reg, hrd, decide_true,
                 beq_self_eq_true, Bool.true_or, Bool.and_self, ↓reduceIte]
  | movt rd imm16 =>
      rcases hwf with ⟨hrd, himm⟩
      simp only [encodeCmInst, okT32Reg, hrd, himm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, h1lt, h2lt, hpref⟩
      have hrd16 : rd < 16 := by unfold REG_R12 REG_LR at hrd; omega
      have hm := movwt_imm16_roundtrip PAT_T32_MOVT rd imm16 (Or.inr rfl) hrd16 himm
      simp only [decodeEncoded, hpref, ↓reduceIte, decodeT32, and_65535_eq h1lt, and_65535_eq h2lt,
                 hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, okT32Reg, hrd, decide_true,
                 beq_self_eq_true, Bool.or_true, Bool.and_self, ↓reduceIte]
      have hne : (PAT_T32_MOVT == PAT_T32_MOVW) = false := by decide
      simp [hne]
  | bl imm =>
      rcases hwf with ⟨hlo, hhi, hev⟩
      simp only [encodeCmInst, okBranchDisp, hlo, hhi, hev, and_self, decide_true, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, h1lt, h2lt, hpref⟩
      have hu24 : encodeSignedHalf BL_SIGN imm < 16777216 := encodeSignedHalf_lt BL_SIGN imm hlo hhi
      have hb := bl_u24_roundtrip (encodeSignedHalf BL_SIGN imm) hu24
      simp only [decodeEncoded, hpref, ↓reduceIte, decodeT32, and_65535_eq h1lt, and_65535_eq h2lt,
                 hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2, beq_self_eq_true, Bool.and_self]
      have hne0 : ((PAT_T32_BL2 ||| ((1 ^^^ (bf (encodeSignedHalf BL_SIGN imm) 22 1 ^^^ bf (encodeSignedHalf BL_SIGN imm) 23 1)) <<< 13) |||
                    ((1 ^^^ (bf (encodeSignedHalf BL_SIGN imm) 21 1 ^^^ bf (encodeSignedHalf BL_SIGN imm) 23 1)) <<< 11) |||
                    (encodeSignedHalf BL_SIGN imm &&& 2047)) &&& 0x8000 == 0) = false :=
        beq_false_of_ne hb.2.2.2.2.2.1
      simp only [hne0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [decodeSignedHalf_encodeSignedHalf BL_SIGN imm hlo hhi hev]
  | sdiv rd rn rm =>
      rcases hwf with ⟨hrd, hrn, hrm⟩
      simp only [encodeCmInst, okT32Reg, hrd, hrn, hrm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      simp only [decodeEncoded, hbp.2.2.2.2, ↓reduceIte]
      simpa using div32_roundtrip PAT_T32_SDIV rd rn rm (Or.inl rfl) hrd hrn hrm
  | udiv rd rn rm =>
      rcases hwf with ⟨hrd, hrn, hrm⟩
      simp only [encodeCmInst, okT32Reg, hrd, hrn, hrm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      simp only [decodeEncoded, hbp.2.2.2.2, ↓reduceIte]
      have hne : (PAT_T32_UDIV == PAT_T32_SDIV) = false := by decide
      simpa [hne] using div32_roundtrip PAT_T32_UDIV rd rn rm (Or.inr rfl) hrd hrn hrm
  | mla rd rn rm ra =>
      rcases hwf with ⟨hrd, hrn, hrm, hra⟩
      simp only [encodeCmInst, okT32Reg, hrd, hrn, hrm, hra, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      rcases hbp with ⟨_, _, h1lt, h2lt, hpref⟩
      have hrd16 : rd < 16 := by unfold REG_R12 REG_LR at hrd; omega
      have hrn16 : rn < 16 := by unfold REG_R12 REG_LR at hrn; omega
      have hrm16 : rm < 16 := by unfold REG_R12 REG_LR at hrm; omega
      have hra16 : ra < 16 := by unfold REG_R12 REG_LR at hra; omega
      let h1 := PAT_T32_MLA1 ||| rn
      let h2 := (ra <<< 12) ||| (rd <<< 8) ||| rm
      change decodeEncoded (.t32 h1 h2) = _
      change isThumb2Prefix h1 = true at hpref
      change h1 < 65536 at h1lt
      change h2 < 65536 at h2lt
      simp only [decodeEncoded, hpref, ↓reduceIte, decodeT32, and_65535_eq h1lt, and_65535_eq h2lt]
      have h1_mm   : h1 &&& MASK_T32_MOV  = 0xFB00 := by rw [and_mask_of_lt (k := 4) (by decide) hrn16]; decide
      have h1_top5 : h1 &&& MASK_TOP5     = 0xF800 := by rw [and_mask_of_lt (k := 4) (by decide) hrn16]; decide
      have h1_mla  : h1 &&& MASK_T32_MLA1 = PAT_T32_MLA1 := by rw [and_mask_of_lt (k := 4) (by decide) hrn16]; decide
      have h2_mla2 : h2 &&& MASK_T32_MLA2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and]
        cases hm : MASK_T32_MLA2.testBit i
        · simp
        · have hi : 4 ≤ i ∧ i < 8 := by
            have hlt8 : i < 8 := by
              if h8 : i < 8 then exact h8
              else
                have : MASK_T32_MLA2.testBit i = false := testBit_false_of_lt_pow2 (k := 8) (by decide) (by omega)
                rw [this] at hm; exact absurd hm (by decide)
            have hge4 : 4 ≤ i := by
              if h4 : i < 4 then
                have : MASK_T32_MLA2.testBit i = false := testBit_false_of_and_zero (k := 4) (by decide) h4
                rw [this] at hm; exact absurd hm (by decide)
              else omega
            exact ⟨hge4, hlt8⟩
          simp only [h2, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hm0 : rm.testBit i = false := testBit_false_of_lt_pow2 (k := 4) hrm16 (by omega)
          simp [hm0, show ¬(12 ≤ i) by omega, show ¬(8 ≤ i) by omega]
      have h1_rn : h1 &&& 15 = rn := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_and_15]
        by_cases hi : i < 4
        · simp only [h1, hi, decide_true, Bool.true_and, Nat.testBit_or]
          have hba : PAT_T32_MLA1.testBit i = false := testBit_false_of_and_zero (k := 4) (by decide) hi
          simp [hba]
        · have h0 : rn.testBit i = false := testBit_false_of_lt_pow2 (k := 4) hrn16 (by omega)
          simp [hi, h0]
      have h2_ra : bf h2 12 15 = ra := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_bf_15]
        by_cases hi : i < 4
        · simp only [h2, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hd0 : rd.testBit (i + 4) = false := testBit_false_of_lt_pow2 (k := 4) hrd16 (by omega)
          have hm0 : rm.testBit (i + 12) = false := testBit_false_of_lt_pow2 (k := 4) hrm16 (by omega)
          have hsub12 : i + 12 - 12 = i := by omega
          have hsub8  : i + 12 - 8 = i + 4 := by omega
          simp [hd0, hm0, hsub12, hsub8, show 12 ≤ i + 12 by omega, show 8 ≤ i + 12 by omega]
        · have h0 : ra.testBit i = false := testBit_false_of_lt_pow2 (k := 4) hra16 (by omega)
          simp [hi, h0]
      have h2_rd : bf h2 8 15 = rd := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_bf_15]
        by_cases hi : i < 4
        · simp only [h2, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hm0 : rm.testBit (i + 8) = false := testBit_false_of_lt_pow2 (k := 4) hrm16 (by omega)
          have hsub : i + 8 - 8 = i := by omega
          simp [hm0, hsub, show ¬(12 ≤ i + 8) by omega, show 8 ≤ i + 8 by omega]
        · have h0 : rd.testBit i = false := testBit_false_of_lt_pow2 (k := 4) hrd16 (by omega)
          simp [hi, h0]
      have h2_rm : h2 &&& 15 = rm := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [tb_and_15]
        by_cases hi : i < 4
        · simp only [h2, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
          simp [show ¬(12 ≤ i) by omega, show ¬(8 ≤ i) by omega]
        · have h0 : rm.testBit i = false := testBit_false_of_lt_pow2 (k := 4) hrm16 (by omega)
          simp [hi, h0]
      simp [h1_mm, h1_top5, h1_mla, h2_mla2, h1_rn, h2_ra, h2_rd, h2_rm, okT32Reg, hrd, hrn, hrm, hra,
            PAT_T32_MOVW, PAT_T32_MOVT, PAT_T32_BL1, PAT_T32_SDIV, PAT_T32_UDIV, PAT_T32_MLA1]
  | vaddF32 sd sn sm =>
      rcases hwf with ⟨hsd, hsn, hsm⟩
      simp only [encodeCmInst, okSReg, hsd, hsn, hsm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      simp only [decodeEncoded, hbp.2.2.2.2, ↓reduceIte]
      simpa using vfp_f32_roundtrip PAT_T32_VADD sd sn sm (Or.inl rfl) hsd hsn hsm
  | vmulF32 sd sn sm =>
      rcases hwf with ⟨hsd, hsn, hsm⟩
      simp only [encodeCmInst, okSReg, hsd, hsn, hsm, decide_true, Bool.and_self, ↓reduceIte] at hbp ⊢
      simp only [decodeEncoded, hbp.2.2.2.2, ↓reduceIte]
      have hne : (PAT_T32_VMUL == PAT_T32_VADD) = false := by decide
      simpa [hne] using vfp_f32_roundtrip PAT_T32_VMUL sd sn sm (Or.inr rfl) hsd hsn hsm

/-! ## Section 6: Little-Endian Byte-Stream Serialization & Mixed 16/32-Bit Stream Roundtrip -/

/-- Reads a 16-bit halfword from two little-endian bytes `(lo, hi)`. -/
def readU16Le (lo hi : Nat) : Nat := lo ||| (hi <<< 8)

/-- Little-endian 16-bit halfword roundtrip: `readU16Le (hw &&& 255) (bf hw 8 255) = hw`. -/
theorem readU16Le_emit_roundtrip (hw : Nat) (hhw : hw < 65536) :
    readU16Le (hw &&& 255) (bf hw 8 255) = hw := by
  unfold readU16Le
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, tb_and_255, tb_bf_255]
  by_cases h8 : i < 8
  · simp [h8, show ¬(8 ≤ i) by omega]
  · by_cases h16 : i < 16
    · have hsub : i - 8 + 8 = i := by omega
      simp [h8, hsub, show 8 ≤ i by omega, show i - 8 < 8 by omega]
    · have h0 : hw.testBit i = false := testBit_false_of_lt_pow2 (k := 16) hhw (by omega)
      simp [h0, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega]

/-- Emits an encoded instruction as 2 (Thumb-1) or 4 (Thumb-2) little-endian bytes. -/
def emitEncodedBytes : EncodedInst → Option (List Nat)
  | .invalid     => none
  | .t16 hw1     => some [hw1 &&& 255, bf hw1 8 255]
  | .t32 hw1 hw2 => some [hw1 &&& 255, bf hw1 8 255, hw2 &&& 255, bf hw2 8 255]

/-- Encodes a sequence of mixed 16-bit Thumb-1 and 32-bit Thumb-2 instructions into a
    little-endian byte stream, failing closed on any ill-formed instruction. -/
def encodeStream : List CmInst → Option (List Nat)
  | [] => some []
  | i :: rest =>
      match emitEncodedBytes (encodeCmInst i), encodeStream rest with
      | some bs, some tail => some (bs ++ tail)
      | _, _ => none

/-- Decodes a little-endian Thumb-1/Thumb-2 byte stream using prefix-free `isThumb2Prefix`
    framing (consuming 2 bytes when `hw1[15:11] < 29` and 4 bytes when `hw1[15:11] ≥ 29`). -/
def decodeStream : List Nat → Option (List CmInst)
  | [] => some []
  | [_] => none
  | b0 :: b1 :: rest =>
      let hw1 := readU16Le b0 b1
      if isThumb2Prefix hw1 then
        match rest with
        | b2 :: b3 :: rest' =>
            match decodeT32 hw1 (readU16Le b2 b3), decodeStream rest' with
            | some inst, some tail => some (inst :: tail)
            | _, _ => none
        | _ => none
      else
        match decodeT16 hw1, decodeStream rest with
        | some inst, some tail => some (inst :: tail)
        | _, _ => none

/-- Exact architectural byte length of an instruction sequence. -/
def streamByteLen : List CmInst → Nat
  | [] => 0
  | i :: rest => i.byteWidth + streamByteLen rest

/-- Every instruction byte width is even (2 or 4), so every instruction stream length is even. -/
theorem streamByteLen_even (insts : List CmInst) : streamByteLen insts % 2 = 0 := by
  induction insts with
  | nil => rfl
  | cons i rest ih =>
      unfold streamByteLen
      cases i <;> simp [CmInst.byteWidth, WIDTH_T16, WIDTH_T32] <;> omega

/-- Universal mixed 16/32-bit little-endian byte-stream roundtrip theorem:
    any well-formed sequence of Thumb-1 and Thumb-2 instructions encodes to a byte stream
    of exact even length `streamByteLen insts` and decodes back identically. -/
theorem decodeStream_encodeStream (insts : List CmInst)
    (hwf : ∀ i ∈ insts, i.WellFormed) :
    ∃ bytes, encodeStream insts = some bytes ∧
             decodeStream bytes = some insts ∧
             bytes.length = streamByteLen insts ∧
             bytes.length % 2 = 0 := by
  induction insts with
  | nil =>
      exact ⟨[], rfl, rfl, rfl, rfl⟩
  | cons i rest ih =>
      have hi_wf : i.WellFormed := hwf i (List.mem_cons_self ..)
      have hrest_wf : ∀ j ∈ rest, j.WellFormed := fun j hj => hwf j (List.mem_cons_of_mem i hj)
      rcases ih hrest_wf with ⟨tailBytes, hEncTail, hDecTail, hLenTail, hEvenTail⟩
      have hbp := encodeCmInst_bounds_and_prefix i
      have hrt := decodeEncoded_encodeCmInst i hi_wf
      cases he : encodeCmInst i with
      | invalid =>
          rw [he] at hbp
          exact absurd hi_wf hbp
      | t16 hw1 =>
          rw [he] at hbp hrt
          rcases hbp with ⟨_, hwide, hw1lt, hpref⟩
          simp only [decodeEncoded, hpref, Bool.false_eq_true, ↓reduceIte] at hrt
          have hwidth : i.byteWidth = 2 := by
            unfold CmInst.isWide WIDTH_T32 at hwide
            cases i <;> simp [CmInst.byteWidth, WIDTH_T16, WIDTH_T32] at hwide ⊢
          refine ⟨(hw1 &&& 255) :: (bf hw1 8 255) :: tailBytes, ?_, ?_, ?_, ?_⟩
          · simp [encodeStream, he, emitEncodedBytes, hEncTail]
          · unfold decodeStream
            simp only [readU16Le_emit_roundtrip hw1 hw1lt, hpref,
                       Bool.false_eq_true, ↓reduceIte, hrt, hDecTail]
          · simp [streamByteLen, hwidth, hLenTail]; omega
          · simp; omega
      | t32 hw1 hw2 =>
          rw [he] at hbp hrt
          rcases hbp with ⟨_, hwide, hw1lt, hw2lt, hpref⟩
          simp only [decodeEncoded, hpref, ↓reduceIte] at hrt
          have hwidth : i.byteWidth = 4 := by
            unfold CmInst.isWide WIDTH_T32 at hwide
            simp only [decide_eq_true_eq] at hwide
            exact hwide
          refine ⟨(hw1 &&& 255) :: (bf hw1 8 255) :: (hw2 &&& 255) :: (bf hw2 8 255) :: tailBytes, ?_, ?_, ?_, ?_⟩
          · simp [encodeStream, he, emitEncodedBytes, hEncTail]
          · rw [decodeStream]
            simp only [readU16Le_emit_roundtrip hw1 hw1lt,
                       readU16Le_emit_roundtrip hw2 hw2lt, hpref, ↓reduceIte, hrt, hDecTail]
          · simp [streamByteLen, hwidth, hLenTail]; omega
          · simp; omega

/-! ## Section 7: PC-Relative Branch Target Semantics & Range Soundness -/

/-- Architectural ARM Cortex-M Thumb pipeline PC target: `PC_read + disp = (pc + 4) + disp`. -/
def branchTarget (pc : Nat) (disp : Int) : Int := (pc : Int) + 4 + disp

/-- Required PC-relative displacement from instruction address `pc` to `target`. -/
def branchDisp (pc target : Nat) : Int := (target : Int) - ((pc : Int) + 4)

/-- ARMv7-M `BL` link-register return address: `(pc + 4) | 1` (Thumb interworking LSB = 1). -/
def blReturnAddr (pc : Nat) : Nat := (pc + 4) ||| 1

/-- `branchTarget` and `branchDisp` are exact inverses. -/
theorem branchTarget_branchDisp (pc target : Nat) :
    branchTarget pc (branchDisp pc target) = (target : Int) := by
  unfold branchTarget branchDisp; omega

/-- Halfword-aligned `pc` and `target` yield an even displacement `branchDisp pc target`. -/
theorem branchDisp_even_of_aligned (pc target : Nat)
    (hpc : pc % 2 = 0) (htgt : target % 2 = 0) :
    branchDisp pc target % 2 = 0 := by
  unfold branchDisp; omega

/-- `BL` return address always has Thumb interworking bit LSB = 1 and points to `pc + 4`. -/
theorem blReturnAddr_thumb_sound (pc : Nat) (hpc : pc % 2 = 0) :
    blReturnAddr pc % 2 = 1 ∧ blReturnAddr pc - 1 = pc + 4 := by
  unfold blReturnAddr
  have hor : (pc + 4) ||| 1 = pc + 4 + 1 := by
    have hbit0 : (pc + 4).testBit 0 = false := by
      rw [Nat.testBit_zero]; simp; omega
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i = 0
    · subst hi
      rw [Nat.testBit_or, hbit0, Nat.testBit_zero]
      simp; omega
    · rw [Nat.testBit_or]
      have h1 : (1 : Nat).testBit i = false := testBit_false_of_lt_pow2 (k := 1) (by decide) (by omega)
      have hadd : (pc + 4 + 1).testBit i = (pc + 4).testBit i := by
        cases i with
        | zero => exact absurd rfl hi
        | succ k =>
            rw [Nat.testBit_succ, Nat.testBit_succ]
            have hdiv2 : (pc + 4 + 1) / 2 = (pc + 4) / 2 := by omega
            rw [hdiv2]
      rw [h1, Bool.or_false, hadd]
  omega

/-- PC-relative branch range soundness for 16-bit Thumb-1 `B<c>` (`[-256, 254]`). -/
theorem bcond_pc_relative_sound (pc target cond : Nat)
    (hpc : pc % 2 = 0) (htgt : target % 2 = 0) (hc : cond ≤ COND_MAX)
    (hlo : BCOND_MIN ≤ branchDisp pc target) (hhi : branchDisp pc target ≤ BCOND_MAX) :
    let inst := CmInst.bCond cond (branchDisp pc target)
    ∃ hw1, encodeCmInst inst = .t16 hw1 ∧
           isThumb2Prefix hw1 = false ∧
           decodeT16 hw1 = some inst ∧
           branchTarget pc (branchDisp pc target) = (target : Int) := by
  intro inst
  have hev : branchDisp pc target % 2 = 0 := branchDisp_even_of_aligned pc target hpc htgt
  have hwf : inst.WellFormed := ⟨hc, hlo, hhi, hev⟩
  have hbp := encodeCmInst_bounds_and_prefix inst
  have hrt := decodeEncoded_encodeCmInst inst hwf
  cases he : encodeCmInst inst with
  | invalid => rw [he] at hbp; exact absurd hwf hbp
  | t32 _ _ => rw [he] at hbp; exact absurd hbp.2.1 (by simp [inst, CmInst.isWide, CmInst.byteWidth, WIDTH_T16, WIDTH_T32])
  | t16 hw1 =>
      rw [he] at hbp hrt
      simp only [decodeEncoded, hbp.2.2.2, Bool.false_eq_true, ↓reduceIte] at hrt
      exact ⟨hw1, rfl, hbp.2.2.2, hrt, branchTarget_branchDisp pc target⟩

/-- PC-relative branch range soundness for 16-bit Thumb-1 `B` (`[-2048, 2046]`). -/
theorem buncond_pc_relative_sound (pc target : Nat)
    (hpc : pc % 2 = 0) (htgt : target % 2 = 0)
    (hlo : BUNCOND_MIN ≤ branchDisp pc target) (hhi : branchDisp pc target ≤ BUNCOND_MAX) :
    let inst := CmInst.bUncond (branchDisp pc target)
    ∃ hw1, encodeCmInst inst = .t16 hw1 ∧
           isThumb2Prefix hw1 = false ∧
           decodeT16 hw1 = some inst ∧
           branchTarget pc (branchDisp pc target) = (target : Int) := by
  intro inst
  have hev : branchDisp pc target % 2 = 0 := branchDisp_even_of_aligned pc target hpc htgt
  have hwf : inst.WellFormed := ⟨hlo, hhi, hev⟩
  have hbp := encodeCmInst_bounds_and_prefix inst
  have hrt := decodeEncoded_encodeCmInst inst hwf
  cases he : encodeCmInst inst with
  | invalid => rw [he] at hbp; exact absurd hwf hbp
  | t32 _ _ => rw [he] at hbp; exact absurd hbp.2.1 (by simp [inst, CmInst.isWide, CmInst.byteWidth, WIDTH_T16, WIDTH_T32])
  | t16 hw1 =>
      rw [he] at hbp hrt
      simp only [decodeEncoded, hbp.2.2.2, Bool.false_eq_true, ↓reduceIte] at hrt
      exact ⟨hw1, rfl, hbp.2.2.2, hrt, branchTarget_branchDisp pc target⟩

/-- PC-relative branch range & Thumb `LR` soundness for 32-bit Thumb-2 `BL` (`[-16777216, 16777214]`). -/
theorem bl_pc_relative_sound (pc target : Nat)
    (hpc : pc % 2 = 0) (htgt : target % 2 = 0)
    (hlo : BL_MIN ≤ branchDisp pc target) (hhi : branchDisp pc target ≤ BL_MAX) :
    let inst := CmInst.bl (branchDisp pc target)
    ∃ hw1 hw2, encodeCmInst inst = .t32 hw1 hw2 ∧
               isThumb2Prefix hw1 = true ∧
               decodeT32 hw1 hw2 = some inst ∧
               branchTarget pc (branchDisp pc target) = (target : Int) ∧
               blReturnAddr pc % 2 = 1 ∧
               blReturnAddr pc - 1 = pc + 4 := by
  intro inst
  have hev : branchDisp pc target % 2 = 0 := branchDisp_even_of_aligned pc target hpc htgt
  have hwf : inst.WellFormed := ⟨hlo, hhi, hev⟩
  have hbp := encodeCmInst_bounds_and_prefix inst
  have hrt := decodeEncoded_encodeCmInst inst hwf
  cases he : encodeCmInst inst with
  | invalid => rw [he] at hbp; exact absurd hwf hbp
  | t16 _ => rw [he] at hbp; exact absurd hbp.2.1 (by simp [inst, CmInst.isWide, CmInst.byteWidth, WIDTH_T32])
  | t32 hw1 hw2 =>
      rw [he] at hbp hrt
      simp only [decodeEncoded, hbp.2.2.2.2, ↓reduceIte] at hrt
      have hlr := blReturnAddr_thumb_sound pc hpc
      exact ⟨hw1, hw2, rfl, hbp.2.2.2.2, hrt, branchTarget_branchDisp pc target, hlr.1, hlr.2⟩

/-- Branch range hierarchy: `B<c> ⊂ B ⊂ BL` (strictly monotonic reachability). -/
theorem branch_range_hierarchy (d : Int) :
    ((BCOND_MIN ≤ d ∧ d ≤ BCOND_MAX) → (BUNCOND_MIN ≤ d ∧ d ≤ BUNCOND_MAX)) ∧
    ((BUNCOND_MIN ≤ d ∧ d ≤ BUNCOND_MAX) → (BL_MIN ≤ d ∧ d ≤ BL_MAX)) := by
  unfold BCOND_MIN BCOND_MAX BUNCOND_MIN BUNCOND_MAX BL_MIN BL_MAX
  constructor <;> omega

/-- Minimal Cortex-M control-flow execution state (`pc`, `lr`, condition predicate). -/
structure CmControlState where
  pc : Nat
  lr : Nat
  condTrue : Nat → Bool

/-- Small-step control-flow transition for a decoded `CmInst` (returns next `(pc, lr)`). -/
def stepControl (st : CmControlState) (inst : CmInst) : Option (Nat × Nat) :=
  match inst with
  | .bCond c disp =>
      if st.condTrue c then
        let t := branchTarget st.pc disp
        if 0 ≤ t then some (t.toNat, st.lr) else none
      else
        some (st.pc + WIDTH_T16, st.lr)
  | .bUncond disp =>
      let t := branchTarget st.pc disp
      if 0 ≤ t then some (t.toNat, st.lr) else none
  | .bl disp =>
      let t := branchTarget st.pc disp
      if 0 ≤ t then some (t.toNat, blReturnAddr st.pc) else none
  | other =>
      some (st.pc + other.byteWidth, st.lr)

/-- Preservation of halfword PC alignment (`pc % 2 = 0`) across every well-formed control step. -/
theorem stepControl_preserves_pc_even (st : CmControlState) (inst : CmInst)
    (hpc : st.pc % 2 = 0) (hwf : inst.WellFormed)
    (pc' lr' : Nat) (hstep : stepControl st inst = some (pc', lr')) :
    pc' % 2 = 0 := by
  cases inst with
  | bCond c disp =>
      rcases hwf with ⟨_, _, _, hev⟩
      simp only [stepControl] at hstep
      split at hstep
      · split at hstep
        · injection hstep with hpair
          have hp : pc' = (branchTarget st.pc disp).toNat := (Prod.mk.inj hpair).1.symm
          rw [hp]; unfold branchTarget at *; omega
        · cases hstep
      · injection hstep with hpair
        have hp : pc' = st.pc + WIDTH_T16 := (Prod.mk.inj hpair).1.symm
        rw [hp]; unfold WIDTH_T16; omega
  | bUncond disp =>
      rcases hwf with ⟨_, _, hev⟩
      simp only [stepControl] at hstep
      split at hstep
      · injection hstep with hpair
        have hp : pc' = (branchTarget st.pc disp).toNat := (Prod.mk.inj hpair).1.symm
        rw [hp]; unfold branchTarget at *; omega
      · cases hstep
  | bl disp =>
      rcases hwf with ⟨_, _, hev⟩
      simp only [stepControl] at hstep
      split at hstep
      · injection hstep with hpair
        have hp : pc' = (branchTarget st.pc disp).toNat := (Prod.mk.inj hpair).1.symm
        rw [hp]; unfold branchTarget at *; omega
      · cases hstep
  | movImm _ _ | cmpImm _ _ | addImm3 _ _ _ | subImm3 _ _ _ | addReg _ _ _ | subReg _ _ _
  | lslImm _ _ _ | lsrImm _ _ _ | asrImm _ _ _ | andReg _ _ | eorReg _ _ | orrReg _ _ | mulReg _ _
  | movHi _ _ | ldrImm _ _ _ | strImm _ _ _ | push _ | pop _ | bx _ | nop | wfi | bkpt _
  | movw _ _ | movt _ _ | sdiv _ _ _ | udiv _ _ _ | mla _ _ _ _ | vaddF32 _ _ _ | vmulF32 _ _ _ =>
      simp only [stepControl, CmInst.byteWidth, WIDTH_T16, WIDTH_T32] at hstep
      injection hstep with hpair
      have hp := (Prod.mk.inj hpair).1.symm
      omega

/-! ## Section 8: Positive End-to-End Witness & Concrete Negative-Control Refutations -/

/-- Constructive positive end-to-end mixed 16/32-bit Cortex-M routine witness:
    `push {r4, lr}; movw r0, #0x1234; movt r0, #0x5678; bl #-16777216;
     bCond eq #254; bUncond #-2048; vaddF32 s31, s0, s15; pop {r4, pc}`. -/
def positiveMixedRoutine : List CmInst :=
  [ .push 0x110
  , .movw 0 0x1234
  , .movt 0 0x5678
  , .bl (-16777216)
  , .bCond 0 254
  , .bUncond (-2048)
  , .vaddF32 31 0 15
  , .pop 0x110
  ]

theorem positive_mixed_routine_roundtrip :
    ∃ bytes, encodeStream positiveMixedRoutine = some bytes ∧
             decodeStream bytes = some positiveMixedRoutine ∧
             bytes.length = 24 ∧
             bytes.length % 2 = 0 := by
  have hwf : ∀ i ∈ positiveMixedRoutine, i.WellFormed := by
    intro i hi
    simp only [positiveMixedRoutine, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [CmInst.WellFormed, REG_R12, REG_LR, COND_MAX, BCOND_MIN, BCOND_MAX,
          BUNCOND_MIN, BUNCOND_MAX, BL_MIN, BL_MAX]
  rcases decodeStream_encodeStream positiveMixedRoutine hwf with ⟨bytes, he, hd, hlen, hev⟩
  have hlen24 : streamByteLen positiveMixedRoutine = 24 := rfl
  rw [hlen24] at hlen
  exact ⟨bytes, he, hd, hlen, hev⟩

/-- Negative Control 1: `B<c>` out-of-range overflow (`+256` and `-258`) is fail-closed rejected,
    whereas unguarded 8-bit truncation aliases `+256` to `-256` (a 512-byte misbranch). -/
theorem neg_bcond_overflow_rejected :
    encodeCmInst (.bCond 0 256) = .invalid ∧
    encodeCmInst (.bCond 0 (-258)) = .invalid ∧
    decodeSignedHalf BCOND_SIGN ((256 / 2) % 256) = -256 := by
  decide

/-- Negative Control 2: Non-halfword-aligned (odd) branch displacement (`+3`, `-5`, `+7`)
    is fail-closed rejected across all three branch forms (`B`, `B<c>`, `BL`). -/
theorem neg_buncond_misaligned_odd_rejected :
    encodeCmInst (.bUncond 3) = .invalid ∧
    encodeCmInst (.bCond 1 (-5)) = .invalid ∧
    encodeCmInst (.bl 7) = .invalid := by
  decide

/-- Negative Control 3: 32-bit `BL` displacement overflow (`+16777216 = +2^24` and `-16777218`)
    is fail-closed rejected, preventing silent 32 MiB sign-bit wraparound. -/
theorem neg_bl_range_overflow_rejected :
    encodeCmInst (.bl 16777216) = .invalid ∧
    encodeCmInst (.bl (-16777218)) = .invalid ∧
    decodeSignedHalf BL_SIGN ((16777216 / 2) % 16777216) = -16777216 := by
  refine ⟨?_, ?_, ?_⟩
  · exact encodeCmInst_illFormed_invalid (.bl 16777216) (by simp [CmInst.WellFormed, BL_MAX])
  · exact encodeCmInst_illFormed_invalid (.bl (-16777218)) (by simp [CmInst.WellFormed, BL_MIN])
  · unfold decodeSignedHalf BL_SIGN; omega

/-- Negative Control 4: Reserved condition codes `AL (14)` and `NV/SVC (15)` in `B<c>`
    are fail-closed rejected (architecturally `UDF` / `SVC`, not conditional branches). -/
theorem neg_bcond_invalid_cond_al_nv_rejected :
    encodeCmInst (.bCond 14 0) = .invalid ∧
    encodeCmInst (.bCond 15 0) = .invalid := by
  decide

/-- Negative Control 5: Forbidden `SP`/`PC` register operands in Thumb-2 (`MOVW sp`, `SDIV pc`)
    and Thumb-1 (`BX pc`, `MOV pc, pc`) are fail-closed rejected. -/
theorem neg_forbidden_sp_pc_regs_rejected :
    encodeCmInst (.movw REG_SP 0) = .invalid ∧
    encodeCmInst (.sdiv REG_PC 0 1) = .invalid ∧
    encodeCmInst (.bx REG_PC) = .invalid ∧
    encodeCmInst (.movHi REG_PC REG_PC) = .invalid := by
  decide

/-- Negative Control 6: Truncated 32-bit Thumb-2 instruction stream (only the first halfword `hw1`
    of a `BL` with `isThumb2Prefix hw1 = true`) is fail-closed rejected by `decodeStream`,
    never silently misdecoded as a 16-bit Thumb-1 instruction. -/
theorem neg_truncated_thumb2_stream_rejected :
    isThumb2Prefix (readU16Le 0x00 0xF0) = true ∧
    decodeStream [0x00, 0xF0] = none := by
  decide

/-! ## Section 9: Master Soundness Theorem & Zero-Trust Axiom Audit -/

/-- Master Soundness Theorem for ARM Cortex-M Thumb-2 16/32-Bit Instruction
    Encoding/Decoding Roundtrip & PC-Relative Branch Range Soundness:
    1. Every well-formed instruction encodes with exact 16-bit halfword bounds and
       prefix-free 16/32-bit discrimination, and decodes back identically.
    2. Every ill-formed instruction is fail-closed rejected (`.invalid`).
    3. Every well-formed mixed 16/32-bit instruction stream roundtrips identically
       through little-endian byte serialization with exact even byte length.
    4. Every in-range halfword-aligned `B<c>`, `B`, and `BL` branch encodes, decodes,
       and computes the exact ARMv7-M `PC + 4 + disp` target (with Thumb `LR` LSB=1 on `BL`). -/
theorem arm_cortex_m_thumb2_encoding_roundtrip_and_branch_sound :
    (∀ i : CmInst, i.WellFormed → decodeEncoded (encodeCmInst i) = some i) ∧
    (∀ i : CmInst, ¬ i.WellFormed → encodeCmInst i = .invalid) ∧
    (∀ insts : List CmInst, (∀ i ∈ insts, i.WellFormed) →
      ∃ bytes, encodeStream insts = some bytes ∧
               decodeStream bytes = some insts ∧
               bytes.length = streamByteLen insts ∧
               bytes.length % 2 = 0) ∧
    (∀ pc target cond : Nat, pc % 2 = 0 → target % 2 = 0 → cond ≤ COND_MAX →
      BCOND_MIN ≤ branchDisp pc target → branchDisp pc target ≤ BCOND_MAX →
      ∃ hw1, encodeCmInst (.bCond cond (branchDisp pc target)) = .t16 hw1 ∧
             isThumb2Prefix hw1 = false ∧
             decodeT16 hw1 = some (.bCond cond (branchDisp pc target)) ∧
             branchTarget pc (branchDisp pc target) = (target : Int)) ∧
    (∀ pc target : Nat, pc % 2 = 0 → target % 2 = 0 →
      BUNCOND_MIN ≤ branchDisp pc target → branchDisp pc target ≤ BUNCOND_MAX →
      ∃ hw1, encodeCmInst (.bUncond (branchDisp pc target)) = .t16 hw1 ∧
             isThumb2Prefix hw1 = false ∧
             decodeT16 hw1 = some (.bUncond (branchDisp pc target)) ∧
             branchTarget pc (branchDisp pc target) = (target : Int)) ∧
    (∀ pc target : Nat, pc % 2 = 0 → target % 2 = 0 →
      BL_MIN ≤ branchDisp pc target → branchDisp pc target ≤ BL_MAX →
      ∃ hw1 hw2, encodeCmInst (.bl (branchDisp pc target)) = .t32 hw1 hw2 ∧
                 isThumb2Prefix hw1 = true ∧
                 decodeT32 hw1 hw2 = some (.bl (branchDisp pc target)) ∧
                 branchTarget pc (branchDisp pc target) = (target : Int) ∧
                 blReturnAddr pc % 2 = 1 ∧
                 blReturnAddr pc - 1 = pc + 4) := by
  refine ⟨decodeEncoded_encodeCmInst, encodeCmInst_illFormed_invalid, decodeStream_encodeStream,
          ?_, ?_, ?_⟩
  · intro pc target cond hpc htgt hc hlo hhi
    exact bcond_pc_relative_sound pc target cond hpc htgt hc hlo hhi
  · intro pc target hpc htgt hlo hhi
    exact buncond_pc_relative_sound pc target hpc htgt hlo hhi
  · intro pc target hpc htgt hlo hhi
    exact bl_pc_relative_sound pc target hpc htgt hlo hhi

#print axioms arm_cortex_m_thumb2_encoding_roundtrip_and_branch_sound

end ZedVerify.ArmCortexMThumb2EncodingRoundtripSound
