/-
  Wave 84 (`w84_lean_14_rv64_cext_biject`) — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Rv64CompressedCExtDecodeBijectSound.lean

  RISC-V 64 RVC (16-Bit Compressed Extension, RV64IC) Instruction Encode/Decode
  Bijectivity Soundness and Fail-Closed Illegal/Reserved Zero-Encoding Rejection:

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `partial`)
  covering all 29 canonical integer RV64C compressed instructions across all three
  compressed quadrants (Q0, Q1, Q2):

    1. **16-Bit Halfword Framing & Bitfield Packers/Unpackers**:
       - Top-level framing `pack16 (f3 : BitVec 3) (body : BitVec 11) (op : BitVec 2) : BitVec 16`
         proven bit-identical to hardware shift-OR packing
         `op.zeroExtend 16 ||| (body.zeroExtend 16 <<< 2) ||| (f3.zeroExtend 16 <<< 13)`.
       - Exact round-trip and reconstruction lemmas for all 7 RVC 16-bit formats:
         CIW, CL/CS, CI/CR, CSS, CB, CA, CJ.
       - Compressed 3-bit register expansion `expandReg (r' : BitVec 3) : BitVec 5`
         mapping `x8..x15` injectively and proving `expandReg r' ≠ 0#5`.

    2. **Exact Bit-Scramble Bijections for Every Scrambled RVC Immediate**:
       - `C.ADDI4SPN` (`nzuimm[9:2]` <-> `w[12:5] = [5:4|9:6|2|3]`), preserving non-zero
       - `C.LW` / `C.SW` (`uimm[6:2]` <-> `w[12:10], w[6:5]`)
       - `C.LD` / `C.SD` (`uimm[7:3]` <-> `w[12:10], w[6:5]`)
       - `C.ADDI16SP` (`nzimm[9:4]` <-> `w[12], w[6:2] = [4|6|8:7|5]`), preserving non-zero
       - `C.J` (`imm[11:1]` <-> `w[12:2] = [11|4|9:8|10|6|7|3:1|5]`)
       - `C.BEQZ` / `C.BNEZ` (`imm[8:1]` <-> `w[12:10], w[6:2] = [8|4:3], [7:6|2:1|5]`)
       - `C.LWSP` (`uimm[7:2]` <-> `w[12], w[6:2]`)
       - `C.LDSP` (`uimm[8:3]` <-> `w[12], w[6:2]`)
       - `C.SWSP` (`uimm[7:2]` <-> `w[12:7]`)
       - `C.SDSP` (`uimm[8:3]` <-> `w[12:7]`)

    3. **Canonical Encode/Decode Bijectivity Across All 29 RV64IC Instructions**:
       - Q0 (`op = 00`): `C.ADDI4SPN`, `C.LW`, `C.LD`, `C.SW`, `C.SD`
       - Q1 (`op = 01`): `C.NOP`, `C.ADDI`, `C.ADDIW`, `C.LI`, `C.ADDI16SP`, `C.LUI`,
         `C.SRLI`, `C.SRAI`, `C.ANDI`, `C.SUB`, `C.XOR`, `C.OR`, `C.AND`, `C.SUBW`,
         `C.ADDW`, `C.J`, `C.BEQZ`, `C.BNEZ`
       - Q2 (`op = 10`): `C.SLLI`, `C.LWSP`, `C.LDSP`, `C.JR`, `C.MV`, `C.EBREAK`,
         `C.JALR`, `C.ADD`, `C.SWSP`, `C.SDSP`
       - Proves:
         (a) `decode (encode inst) = some inst` for all `ValidInst inst`
         (b) `decode w = some inst → encode inst = w ∧ ValidInst inst`
         (c) `encode i1 = encode i2 → i1 = i2` for all valid `i1, i2`
         (d) Exact bijection: `decode w = some inst ↔ ValidInst inst ∧ encode inst = w`

    4. **Fail-Closed Rejection of Illegal, Reserved, Zero, Non-RVC, and HINT Encodings**:
       - All-zero illegal halfword `0x0000#16` rejected (`decode 0x0000#16 = none`)
         and never emitted by `encode` on any valid instruction
       - All 32-bit / non-RVC encodings (`op = 0b11`) rejected fail-closed
       - Reserved zero-immediate encodings (`C.ADDI4SPN nzuimm=0`, `C.ADDI16SP nzimm=0`,
         `C.LUI nzimm=0`) rejected fail-closed
       - Reserved zero-register encodings (`C.ADDIW rd=0`, `C.LWSP rd=0`, `C.LDSP rd=0`,
         `C.JR rs1=0`) rejected fail-closed
       - Reserved opcode spaces (Q0 `funct3 = 100`, Q1 `ALU funct2=11 bit12=1 subop ∈ {10,11}`)
         and non-canonical HINT encodings (`C.ADDI` with `rd=0` or `imm=0`, `C.LI` with `rd=0`,
         `C.SRLI`/`C.SRAI`/`C.SLLI` with `shamt=0`, `C.SLLI`/`C.MV`/`C.ADD` with `rd=0`)
         all rejected fail-closed.

    5. **Concrete ISA Golden Encoding Witnesses (Kernel `rfl` Checked)**.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Rv64CompressedCExtDecodeBijectSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/Rv64CompressedCExtDecodeBijectSound.lean
-/

namespace ZedVerify.Rv64CompressedCExtDecodeBijectSound

/-! ============================================================================
    Section 1: Architectural Types, Constants & Compressed Register Expansion
    ============================================================================ -/

/-- 16-bit RISC-V compressed instruction halfword. -/
abbrev Half16 := BitVec 16

/-- 2-bit RVC quadrant opcode (`00` = Q0, `01` = Q1, `10` = Q2; `11` is non-RVC). -/
abbrev Quad2 := BitVec 2

/-- 3-bit RVC major `funct3` field (`w[15:13]`). -/
abbrev Funct3 := BitVec 3

/-- 5-bit full RV64 integer register index (`x0`..`x31`). -/
abbrev Reg5 := BitVec 5

/-- 3-bit compressed RVC register index (`rd'`, `rs1'`, `rs2'`, mapping to `x8`..`x15`). -/
abbrev Reg3 := BitVec 3

/-- RVC quadrant constants. -/
def OP_Q0     : Quad2 := 0#2  -- 0b00
def OP_Q1     : Quad2 := 1#2  -- 0b01
def OP_Q2     : Quad2 := 2#2  -- 0b10
def OP_NONRVC : Quad2 := 3#2  -- 0b11 (32-bit or wider instruction)

/-- Architectural stack pointer `sp` = `x2`. -/
def REG_SP : Reg5 := 2#5

/-- Architectural zero register `zero` = `x0`. -/
def REG_ZERO : Reg5 := 0#5

/-- Expand a 3-bit compressed register `r'` (`0..7`) to its 5-bit RV64 register `x8..x15`. -/
def expandReg (r' : Reg3) : Reg5 :=
  BitVec.cast (by decide) (1#2 ++ r')

theorem expandReg_toNat (r' : Reg3) : (expandReg r').toNat = 8 + r'.toNat := by
  have hlt : r'.toNat < 8 := r'.isLt
  have hc : r'.toNat = 0 ∨ r'.toNat = 1 ∨ r'.toNat = 2 ∨ r'.toNat = 3 ∨
            r'.toNat = 4 ∨ r'.toNat = 5 ∨ r'.toNat = 6 ∨ r'.toNat = 7 := by omega
  rcases hc with h | h | h | h | h | h | h | h
  · have hr : r' = 0#3 := BitVec.eq_of_toNat_eq h; subst hr; rfl
  · have hr : r' = 1#3 := BitVec.eq_of_toNat_eq h; subst hr; rfl
  · have hr : r' = 2#3 := BitVec.eq_of_toNat_eq h; subst hr; rfl
  · have hr : r' = 3#3 := BitVec.eq_of_toNat_eq h; subst hr; rfl
  · have hr : r' = 4#3 := BitVec.eq_of_toNat_eq h; subst hr; rfl
  · have hr : r' = 5#3 := BitVec.eq_of_toNat_eq h; subst hr; rfl
  · have hr : r' = 6#3 := BitVec.eq_of_toNat_eq h; subst hr; rfl
  · have hr : r' = 7#3 := BitVec.eq_of_toNat_eq h; subst hr; rfl

theorem expandReg_bounds (r' : Reg3) :
    8 ≤ (expandReg r').toNat ∧ (expandReg r').toNat ≤ 15 := by
  rw [expandReg_toNat]
  have hlt : r'.toNat < 8 := r'.isLt
  omega

theorem expandReg_ne_zero (r' : Reg3) : expandReg r' ≠ REG_ZERO := by
  intro h
  have hnat := congrArg BitVec.toNat h
  rw [expandReg_toNat] at hnat
  simp [REG_ZERO] at hnat

theorem expandReg_injective (r1 r2 : Reg3) (h : expandReg r1 = expandReg r2) : r1 = r2 := by
  have hnat := congrArg BitVec.toNat h
  rw [expandReg_toNat, expandReg_toNat] at hnat
  exact BitVec.eq_of_toNat_eq (by omega)

/-! ============================================================================
    Section 2: 16-Bit Framing (`funct3 ++ body ++ op`) & Shift-OR Equivalence
    ============================================================================ -/

/-- Pack a 16-bit RVC halfword from `funct3[15:13]`, 11-bit `body[12:2]`, and `op[1:0]`. -/
def pack16 (f3 : Funct3) (body : BitVec 11) (op : Quad2) : Half16 :=
  BitVec.cast (by decide) (f3 ++ body ++ op)

/-- Hardware shift-OR formulation of `pack16`. -/
def pack16ShiftOr (f3 : Funct3) (body : BitVec 11) (op : Quad2) : Half16 :=
  op.zeroExtend 16 ||| (body.zeroExtend 16 <<< 2) ||| (f3.zeroExtend 16 <<< 13)

/-- Top-level 16-bit field extractors. -/
def extractOp     (w : Half16) : Quad2     := w.extractLsb' 0 2
def extractBody   (w : Half16) : BitVec 11 := w.extractLsb' 2 11
def extractFunct3 (w : Half16) : Funct3    := w.extractLsb' 13 3

private theorem getElem_shiftLeft_zeroExtend16 {n : Nat} (x : BitVec n) (sh i : Nat)
    (hi : i < 16) :
    (x.zeroExtend 16 <<< sh)[i]'hi =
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

theorem pack16_eq_shiftOr (f3 : Funct3) (body : BitVec 11) (op : Quad2) :
    pack16 f3 body op = pack16ShiftOr f3 body op := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  unfold pack16 pack16ShiftOr
  simp only [BitVec.getElem_cast, BitVec.getElem_append, BitVec.getElem_or,
    getElem_shiftLeft_zeroExtend16, BitVec.getElem_setWidth]
  by_cases h2 : i < 2
  · have hn1 : ¬ (2 ≤ i ∧ i - 2 < 11) := by omega
    have hn2 : ¬ (13 ≤ i ∧ i - 13 < 3) := by omega
    simp [h2, hn1, hn2]
  · have hop : op.getLsbD i = false := BitVec.getLsbD_of_ge op i (by omega)
    by_cases h13 : i < 13
    · have hk1 : 2 ≤ i ∧ i - 2 < 11 := by omega
      have hn2 : ¬ (13 ≤ i ∧ i - 13 < 3) := by omega
      simp [h2, hk1, hn2]
    · have hk2 : 13 ≤ i ∧ i - 13 < 3 := by omega
      have hsub : ¬ (i - 2 < 11) := by omega
      have hsub2 : i - 2 - 11 = i - 13 := by omega
      simp [h2, hop, hk2, hsub, hsub2]

theorem extractOp_pack16 (f3 : Funct3) (body : BitVec 11) (op : Quad2) :
    extractOp (pack16 f3 body op) = op := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold extractOp pack16
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp [hi]

theorem extractBody_pack16 (f3 : Funct3) (body : BitVec 11) (op : Quad2) :
    extractBody (pack16 f3 body op) = body := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold extractBody pack16
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (2 + i < 2) := by omega
  have h3 : 2 + i - 2 = i := by omega
  simp [hi, h1, h3]

theorem extractFunct3_pack16 (f3 : Funct3) (body : BitVec 11) (op : Quad2) :
    extractFunct3 (pack16 f3 body op) = f3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold extractFunct3 pack16
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (13 + i < 2) := by omega
  have h2 : ¬ (13 + i - 2 < 11) := by omega
  have h3 : 13 + i - 2 - 11 = i := by omega
  simp [hi, h1, h2, h3]

theorem pack16_extract (w : Half16) :
    pack16 (extractFunct3 w) (extractBody w) (extractOp w) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold pack16 extractFunct3 extractBody extractOp
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h2 : i < 2
  · simp [h2]
  · by_cases h13 : i - 2 < 11
    · have heq : 2 + (i - 2) = i := by omega
      simp [h2, h13, heq]
    · have h3 : i - 2 - 11 < 3 := by omega
      have heq : 13 + (i - 2 - 11) = i := by omega
      simp [h2, h13, h3, heq]

/-! ============================================================================
    Section 3: 11-Bit RVC Body Format Packers & Unpackers (CIW, CL/CS, CI/CR,
               CSS, CB, CA)
    ============================================================================ -/

/-- CIW body: `imm8[10:3] ++ rd'[2:0]` (`8 + 3 = 11`). -/
def bodyCiw (imm8 : BitVec 8) (rd' : Reg3) : BitVec 11 :=
  BitVec.cast (by decide) (imm8 ++ rd')

def ciwImm8 (b : BitVec 11) : BitVec 8 := b.extractLsb' 3 8
def ciwRd'  (b : BitVec 11) : Reg3     := b.extractLsb' 0 3

theorem ciwImm8_bodyCiw (imm8 : BitVec 8) (rd' : Reg3) :
    ciwImm8 (bodyCiw imm8 rd') = imm8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold ciwImm8 bodyCiw
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (3 + i < 3) := by omega
  have h2 : 3 + i - 3 = i := by omega
  simp [hi, h1, h2]

theorem ciwRd'_bodyCiw (imm8 : BitVec 8) (rd' : Reg3) :
    ciwRd' (bodyCiw imm8 rd') = rd' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold ciwRd' bodyCiw
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp [hi]

theorem bodyCiw_extract (b : BitVec 11) :
    bodyCiw (ciwImm8 b) (ciwRd' b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bodyCiw ciwImm8 ciwRd'
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h3 : i < 3
  · simp [h3]
  · have h8 : i - 3 < 8 := by omega
    have h : 3 + (i - 3) = i := by omega
    simp [h3, h8, h]

/-- CL / CS body: `imm3[10:8] ++ rs1'[7:5] ++ imm2[4:3] ++ rd_rs2'[2:0]` (`3+3+2+3 = 11`). -/
def bodyClCs (imm3 : BitVec 3) (rs1' : Reg3) (imm2 : BitVec 2) (r2' : Reg3) : BitVec 11 :=
  BitVec.cast (by decide) (imm3 ++ rs1' ++ imm2 ++ r2')

def clcsImm3 (b : BitVec 11) : BitVec 3 := b.extractLsb' 8 3
def clcsRs1' (b : BitVec 11) : Reg3     := b.extractLsb' 5 3
def clcsImm2 (b : BitVec 11) : BitVec 2 := b.extractLsb' 3 2
def clcsR2'  (b : BitVec 11) : Reg3     := b.extractLsb' 0 3

theorem clcsImm3_bodyClCs (i3 : BitVec 3) (rs1' : Reg3) (i2 : BitVec 2) (r2' : Reg3) :
    clcsImm3 (bodyClCs i3 rs1' i2 r2') = i3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold clcsImm3 bodyClCs
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (8 + i < 3) := by omega
  have h2 : ¬ (8 + i - 3 < 2) := by omega
  have h3 : ¬ (8 + i - 3 - 2 < 3) := by omega
  have h4 : 8 + i - 3 - 2 - 3 = i := by omega
  simp [hi, h1, h2, h3, h4]

theorem clcsRs1'_bodyClCs (i3 : BitVec 3) (rs1' : Reg3) (i2 : BitVec 2) (r2' : Reg3) :
    clcsRs1' (bodyClCs i3 rs1' i2 r2') = rs1' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold clcsRs1' bodyClCs
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (5 + i < 3) := by omega
  have h2 : ¬ (5 + i - 3 < 2) := by omega
  have h4 : 5 + i - 3 - 2 = i := by omega
  simp [hi, h1, h2, h4]

theorem clcsImm2_bodyClCs (i3 : BitVec 3) (rs1' : Reg3) (i2 : BitVec 2) (r2' : Reg3) :
    clcsImm2 (bodyClCs i3 rs1' i2 r2') = i2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold clcsImm2 bodyClCs
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (3 + i < 3) := by omega
  have h3 : 3 + i - 3 = i := by omega
  simp [hi, h1, h3]

theorem clcsR2'_bodyClCs (i3 : BitVec 3) (rs1' : Reg3) (i2 : BitVec 2) (r2' : Reg3) :
    clcsR2' (bodyClCs i3 rs1' i2 r2') = r2' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold clcsR2' bodyClCs
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp [hi]

theorem bodyClCs_extract (b : BitVec 11) :
    bodyClCs (clcsImm3 b) (clcsRs1' b) (clcsImm2 b) (clcsR2' b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bodyClCs clcsImm3 clcsRs1' clcsImm2 clcsR2'
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h3 : i < 3
  · simp [h3]
  · by_cases h5 : i - 3 < 2
    · have h : 3 + (i - 3) = i := by omega
      simp [h3, h5, h]
    · by_cases h8 : i - 3 - 2 < 3
      · have h : 5 + (i - 3 - 2) = i := by omega
        simp [h3, h5, h8, h]
      · have h9 : i - 3 - 2 - 3 < 3 := by omega
        have h : 8 + (i - 3 - 2 - 3) = i := by omega
        simp [h3, h5, h8, h9, h]

/-- CI / CR body: `bit12[10] ++ rd[9:5] ++ imm5[4:0]` (`1 + 5 + 5 = 11`). -/
def bodyCiCr (b12 : BitVec 1) (rd : Reg5) (imm5 : BitVec 5) : BitVec 11 :=
  BitVec.cast (by decide) (b12 ++ rd ++ imm5)

def cicrBit12 (b : BitVec 11) : BitVec 1 := b.extractLsb' 10 1
def cicrRd    (b : BitVec 11) : Reg5     := b.extractLsb' 5 5
def cicrImm5  (b : BitVec 11) : BitVec 5 := b.extractLsb' 0 5

theorem cicrBit12_bodyCiCr (b12 : BitVec 1) (rd : Reg5) (imm5 : BitVec 5) :
    cicrBit12 (bodyCiCr b12 rd imm5) = b12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold cicrBit12 bodyCiCr
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (10 + i < 5) := by omega
  have h2 : ¬ (10 + i - 5 < 5) := by omega
  have h3 : 10 + i - 5 - 5 = i := by omega
  simp [hi, h1, h2, h3]

theorem cicrRd_bodyCiCr (b12 : BitVec 1) (rd : Reg5) (imm5 : BitVec 5) :
    cicrRd (bodyCiCr b12 rd imm5) = rd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold cicrRd bodyCiCr
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (5 + i < 5) := by omega
  have h3 : 5 + i - 5 = i := by omega
  simp [hi, h1, h3]

theorem cicrImm5_bodyCiCr (b12 : BitVec 1) (rd : Reg5) (imm5 : BitVec 5) :
    cicrImm5 (bodyCiCr b12 rd imm5) = imm5 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold cicrImm5 bodyCiCr
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp [hi]

theorem bodyCiCr_extract (b : BitVec 11) :
    bodyCiCr (cicrBit12 b) (cicrRd b) (cicrImm5 b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bodyCiCr cicrBit12 cicrRd cicrImm5
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h5 : i < 5
  · simp [h5]
  · by_cases h10 : i - 5 < 5
    · have h : 5 + (i - 5) = i := by omega
      simp [h5, h10, h]
    · have h11 : i - 5 - 5 < 1 := by omega
      have h : 10 + (i - 5 - 5) = i := by omega
      simp [h5, h10, h11, h]

/-- CSS body: `imm6[10:5] ++ rs2[4:0]` (`6 + 5 = 11`). -/
def bodyCss (imm6 : BitVec 6) (rs2 : Reg5) : BitVec 11 :=
  BitVec.cast (by decide) (imm6 ++ rs2)

def cssImm6 (b : BitVec 11) : BitVec 6 := b.extractLsb' 5 6
def cssRs2  (b : BitVec 11) : Reg5     := b.extractLsb' 0 5

theorem cssImm6_bodyCss (imm6 : BitVec 6) (rs2 : Reg5) :
    cssImm6 (bodyCss imm6 rs2) = imm6 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold cssImm6 bodyCss
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (5 + i < 5) := by omega
  have h2 : 5 + i - 5 = i := by omega
  simp [hi, h1, h2]

theorem cssRs2_bodyCss (imm6 : BitVec 6) (rs2 : Reg5) :
    cssRs2 (bodyCss imm6 rs2) = rs2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold cssRs2 bodyCss
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp [hi]

theorem bodyCss_extract (b : BitVec 11) :
    bodyCss (cssImm6 b) (cssRs2 b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bodyCss cssImm6 cssRs2
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h5 : i < 5
  · simp [h5]
  · have h6 : i - 5 < 6 := by omega
    have h : 5 + (i - 5) = i := by omega
    simp [h5, h6, h]

/-- CB body: `imm3[10:8] ++ rs1'[7:5] ++ imm5[4:0]` (`3 + 3 + 5 = 11`). -/
def bodyCb (imm3 : BitVec 3) (rs1' : Reg3) (imm5 : BitVec 5) : BitVec 11 :=
  BitVec.cast (by decide) (imm3 ++ rs1' ++ imm5)

def cbImm3 (b : BitVec 11) : BitVec 3 := b.extractLsb' 8 3
def cbRs1' (b : BitVec 11) : Reg3     := b.extractLsb' 5 3
def cbImm5 (b : BitVec 11) : BitVec 5 := b.extractLsb' 0 5

theorem cbImm3_bodyCb (i3 : BitVec 3) (rs1' : Reg3) (i5 : BitVec 5) :
    cbImm3 (bodyCb i3 rs1' i5) = i3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold cbImm3 bodyCb
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (8 + i < 5) := by omega
  have h2 : ¬ (8 + i - 5 < 3) := by omega
  have h3 : 8 + i - 5 - 3 = i := by omega
  simp [hi, h1, h2, h3]

theorem cbRs1'_bodyCb (i3 : BitVec 3) (rs1' : Reg3) (i5 : BitVec 5) :
    cbRs1' (bodyCb i3 rs1' i5) = rs1' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold cbRs1' bodyCb
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (5 + i < 5) := by omega
  have h3 : 5 + i - 5 = i := by omega
  simp [hi, h1, h3]

theorem cbImm5_bodyCb (i3 : BitVec 3) (rs1' : Reg3) (i5 : BitVec 5) :
    cbImm5 (bodyCb i3 rs1' i5) = i5 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold cbImm5 bodyCb
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp [hi]

theorem bodyCb_extract (b : BitVec 11) :
    bodyCb (cbImm3 b) (cbRs1' b) (cbImm5 b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bodyCb cbImm3 cbRs1' cbImm5
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h5 : i < 5
  · simp [h5]
  · by_cases h8 : i - 5 < 3
    · have h : 5 + (i - 5) = i := by omega
      simp [h5, h8, h]
    · have h9 : i - 5 - 3 < 3 := by omega
      have h : 8 + (i - 5 - 3) = i := by omega
      simp [h5, h8, h9, h]

/-- CA / Q1-ALU body: `bit12[10] ++ funct2[9:8] ++ rd'[7:5] ++ subop[4:3] ++ rs2'[2:0]`. -/
def bodyCa (b12 : BitVec 1) (f2 : BitVec 2) (rd' : Reg3) (subop : BitVec 2) (rs2' : Reg3) :
    BitVec 11 :=
  BitVec.cast (by decide) (b12 ++ f2 ++ rd' ++ subop ++ rs2')

def caBit12  (b : BitVec 11) : BitVec 1 := b.extractLsb' 10 1
def caFunct2 (b : BitVec 11) : BitVec 2 := b.extractLsb' 8 2
def caRd'    (b : BitVec 11) : Reg3     := b.extractLsb' 5 3
def caSubop  (b : BitVec 11) : BitVec 2 := b.extractLsb' 3 2
def caRs2'   (b : BitVec 11) : Reg3     := b.extractLsb' 0 3

theorem caBit12_bodyCa (b12 : BitVec 1) (f2 : BitVec 2) (rd' : Reg3) (sub : BitVec 2) (rs2' : Reg3) :
    caBit12 (bodyCa b12 f2 rd' sub rs2') = b12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold caBit12 bodyCa
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (10 + i < 3) := by omega
  have h2 : ¬ (10 + i - 3 < 2) := by omega
  have h3 : ¬ (10 + i - 3 - 2 < 3) := by omega
  have h4 : ¬ (10 + i - 3 - 2 - 3 < 2) := by omega
  have h5 : 10 + i - 3 - 2 - 3 - 2 = i := by omega
  simp [hi, h1, h2, h3, h4, h5]

theorem caFunct2_bodyCa (b12 : BitVec 1) (f2 : BitVec 2) (rd' : Reg3) (sub : BitVec 2) (rs2' : Reg3) :
    caFunct2 (bodyCa b12 f2 rd' sub rs2') = f2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold caFunct2 bodyCa
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (8 + i < 3) := by omega
  have h2 : ¬ (8 + i - 3 < 2) := by omega
  have h3 : ¬ (8 + i - 3 - 2 < 3) := by omega
  have h5 : 8 + i - 3 - 2 - 3 = i := by omega
  simp [hi, h1, h2, h3, h5]

theorem caRd'_bodyCa (b12 : BitVec 1) (f2 : BitVec 2) (rd' : Reg3) (sub : BitVec 2) (rs2' : Reg3) :
    caRd' (bodyCa b12 f2 rd' sub rs2') = rd' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold caRd' bodyCa
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (5 + i < 3) := by omega
  have h2 : ¬ (5 + i - 3 < 2) := by omega
  have h4 : 5 + i - 3 - 2 = i := by omega
  simp [hi, h1, h2, h4]

theorem caSubop_bodyCa (b12 : BitVec 1) (f2 : BitVec 2) (rd' : Reg3) (sub : BitVec 2) (rs2' : Reg3) :
    caSubop (bodyCa b12 f2 rd' sub rs2') = sub := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold caSubop bodyCa
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (3 + i < 3) := by omega
  have h3 : 3 + i - 3 = i := by omega
  simp [hi, h1, h3]

theorem caRs2'_bodyCa (b12 : BitVec 1) (f2 : BitVec 2) (rd' : Reg3) (sub : BitVec 2) (rs2' : Reg3) :
    caRs2' (bodyCa b12 f2 rd' sub rs2') = rs2' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold caRs2' bodyCa
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp [hi]

theorem bodyCa_extract (b : BitVec 11) :
    bodyCa (caBit12 b) (caFunct2 b) (caRd' b) (caSubop b) (caRs2' b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bodyCa caBit12 caFunct2 caRd' caSubop caRs2'
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h3 : i < 3
  · simp [h3]
  · by_cases h5 : i - 3 < 2
    · have h : 3 + (i - 3) = i := by omega
      simp [h3, h5, h]
    · by_cases h8 : i - 3 - 2 < 3
      · have h : 5 + (i - 3 - 2) = i := by omega
        simp [h3, h5, h8, h]
      · by_cases h10 : i - 3 - 2 - 3 < 2
        · have h : 8 + (i - 3 - 2 - 3) = i := by omega
          simp [h3, h5, h8, h10, h]
        · have h11 : i - 3 - 2 - 3 - 2 < 1 := by omega
          have h : 10 + (i - 3 - 2 - 3 - 2) = i := by omega
          simp [h3, h5, h8, h10, h11, h]

/-- Q1-ALU shift/andi body (`bit12 ++ funct2 ++ rd' ++ imm5`, `1+2+3+5 = 11`). -/
def bodyCbAlu (b12 : BitVec 1) (f2 : BitVec 2) (rd' : Reg3) (imm5 : BitVec 5) : BitVec 11 :=
  BitVec.cast (by decide) (b12 ++ f2 ++ rd' ++ imm5)

theorem caBit12_bodyCbAlu (b12 : BitVec 1) (f2 : BitVec 2) (rd' : Reg3) (imm5 : BitVec 5) :
    caBit12 (bodyCbAlu b12 f2 rd' imm5) = b12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold caBit12 bodyCbAlu
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (10 + i < 5) := by omega
  have h2 : ¬ (10 + i - 5 < 3) := by omega
  have h3 : ¬ (10 + i - 5 - 3 < 2) := by omega
  have h4 : 10 + i - 5 - 3 - 2 = i := by omega
  simp [hi, h1, h2, h3, h4]

theorem caFunct2_bodyCbAlu (b12 : BitVec 1) (f2 : BitVec 2) (rd' : Reg3) (imm5 : BitVec 5) :
    caFunct2 (bodyCbAlu b12 f2 rd' imm5) = f2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold caFunct2 bodyCbAlu
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (8 + i < 5) := by omega
  have h2 : ¬ (8 + i - 5 < 3) := by omega
  have h4 : 8 + i - 5 - 3 = i := by omega
  simp [hi, h1, h2, h4]

theorem caRd'_bodyCbAlu (b12 : BitVec 1) (f2 : BitVec 2) (rd' : Reg3) (imm5 : BitVec 5) :
    caRd' (bodyCbAlu b12 f2 rd' imm5) = rd' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold caRd' bodyCbAlu
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (5 + i < 5) := by omega
  have h3 : 5 + i - 5 = i := by omega
  simp [hi, h1, h3]

theorem cbImm5_bodyCbAlu (b12 : BitVec 1) (f2 : BitVec 2) (rd' : Reg3) (imm5 : BitVec 5) :
    cbImm5 (bodyCbAlu b12 f2 rd' imm5) = imm5 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold cbImm5 bodyCbAlu
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp [hi]

theorem bodyCbAlu_extract (b : BitVec 11) :
    bodyCbAlu (caBit12 b) (caFunct2 b) (caRd' b) (cbImm5 b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bodyCbAlu caBit12 caFunct2 caRd' cbImm5
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h5 : i < 5
  · simp [h5]
  · by_cases h8 : i - 5 < 3
    · have h : 5 + (i - 5) = i := by omega
      simp [h5, h8, h]
    · by_cases h10 : i - 5 - 3 < 2
      · have h : 8 + (i - 5 - 3) = i := by omega
        simp [h5, h8, h10, h]
      · have h11 : i - 5 - 3 - 2 < 1 := by omega
        have h : 10 + (i - 5 - 3 - 2) = i := by omega
        simp [h5, h8, h10, h11, h]

/-! ============================================================================
    Section 4: Exact Immediate Bit-Scramble Bijections (All 10 RVC Layouts)
    ============================================================================ -/

/-! ### 4.1: Standard 6-bit CI split (`bit12 = u[5]`, `imm5 = u[4:0]`) -/

def ciSplitHi (u : BitVec 6) : BitVec 1 := u.extractLsb' 5 1
def ciSplitLo (u : BitVec 6) : BitVec 5 := u.extractLsb' 0 5
def ciJoin (hi : BitVec 1) (lo : BitVec 5) : BitVec 6 := BitVec.cast (by decide) (hi ++ lo)

theorem ciJoin_split (u : BitVec 6) : ciJoin (ciSplitHi u) (ciSplitLo u) = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold ciJoin ciSplitHi ciSplitLo
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h5 : i < 5
  · simp [h5]
  · have h6 : i - 5 < 1 := by omega
    have h : 5 + (i - 5) = i := by omega
    simp [h5, h6, h]

theorem ciSplitHi_join (hi : BitVec 1) (lo : BitVec 5) : ciSplitHi (ciJoin hi lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  unfold ciSplitHi ciJoin
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h1 : ¬ (5 + i < 5) := by omega
  have h2 : 5 + i - 5 = i := by omega
  simp [hlt, h1, h2]

theorem ciSplitLo_join (hi : BitVec 1) (lo : BitVec 5) : ciSplitLo (ciJoin hi lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  unfold ciSplitLo ciJoin
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp [hlt]

/-! ### 4.2: `C.ADDI4SPN` 8-bit `nzuimm[9:2]` scramble (`[5:4 | 9:6 | 2 | 3]`) -/

def scrambleAddi4spn (u : BitVec 8) : BitVec 8 :=
  BitVec.cast (by decide)
    (u.extractLsb' 2 2 ++ u.extractLsb' 4 4 ++ u.extractLsb' 0 1 ++ u.extractLsb' 1 1)

def unscrambleAddi4spn (p : BitVec 8) : BitVec 8 :=
  BitVec.cast (by decide)
    (p.extractLsb' 2 4 ++ p.extractLsb' 6 2 ++ p.extractLsb' 0 1 ++ p.extractLsb' 1 1)

theorem unscramble_scramble_addi4spn (u : BitVec 8) :
    unscrambleAddi4spn (scrambleAddi4spn u) = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold unscrambleAddi4spn scrambleAddi4spn
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scramble_unscramble_addi4spn (p : BitVec 8) :
    scrambleAddi4spn (unscrambleAddi4spn p) = p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold unscrambleAddi4spn scrambleAddi4spn
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scrambleAddi4spn_zero : scrambleAddi4spn 0#8 = 0#8 := rfl
theorem unscrambleAddi4spn_zero : unscrambleAddi4spn 0#8 = 0#8 := rfl

/-! ### 4.3: `C.LW` / `C.SW` 5-bit `uimm[6:2]` scramble (`[5:3]`, `[2|6]`) -/

def scrambleLwHi (u : BitVec 5) : BitVec 3 := u.extractLsb' 1 3
def scrambleLwLo (u : BitVec 5) : BitVec 2 :=
  BitVec.cast (by decide) (u.extractLsb' 0 1 ++ u.extractLsb' 4 1)

def unscrambleLw (hi : BitVec 3) (lo : BitVec 2) : BitVec 5 :=
  BitVec.cast (by decide) (lo.extractLsb' 0 1 ++ hi ++ lo.extractLsb' 1 1)

theorem unscramble_scramble_lw (u : BitVec 5) :
    unscrambleLw (scrambleLwHi u) (scrambleLwLo u) = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  unfold unscrambleLw scrambleLwHi scrambleLwLo
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scrambleLwHi_unscramble (hi : BitVec 3) (lo : BitVec 2) :
    scrambleLwHi (unscrambleLw hi lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  unfold unscrambleLw scrambleLwHi
  rcases hc with rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scrambleLwLo_unscramble (hi : BitVec 3) (lo : BitVec 2) :
    scrambleLwLo (unscrambleLw hi lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  have hc : i = 0 ∨ i = 1 := by omega
  unfold unscrambleLw scrambleLwLo
  rcases hc with rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

/-! ### 4.4: `C.LD` / `C.SD` 5-bit `uimm[7:3]` scramble (`[5:3]`, `[7:6]`) -/

def scrambleLdHi (u : BitVec 5) : BitVec 3 := u.extractLsb' 0 3
def scrambleLdLo (u : BitVec 5) : BitVec 2 := u.extractLsb' 3 2

def unscrambleLd (hi : BitVec 3) (lo : BitVec 2) : BitVec 5 :=
  BitVec.cast (by decide) (lo ++ hi)

theorem unscramble_scramble_ld (u : BitVec 5) :
    unscrambleLd (scrambleLdHi u) (scrambleLdLo u) = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  unfold unscrambleLd scrambleLdHi scrambleLdLo
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scrambleLdHi_unscramble (hi : BitVec 3) (lo : BitVec 2) :
    scrambleLdHi (unscrambleLd hi lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  unfold unscrambleLd scrambleLdHi
  rcases hc with rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scrambleLdLo_unscramble (hi : BitVec 3) (lo : BitVec 2) :
    scrambleLdLo (unscrambleLd hi lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  have hc : i = 0 ∨ i = 1 := by omega
  unfold unscrambleLd scrambleLdLo
  rcases hc with rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

/-! ### 4.5: `C.ADDI16SP` 6-bit `nzimm[9:4]` scramble (`[9]`, `[4|6|8:7|5]`) -/

def scrambleAddi16spHi (u : BitVec 6) : BitVec 1 := u.extractLsb' 5 1
def scrambleAddi16spLo (u : BitVec 6) : BitVec 5 :=
  BitVec.cast (by decide)
    (u.extractLsb' 0 1 ++ u.extractLsb' 2 1 ++ u.extractLsb' 3 2 ++ u.extractLsb' 1 1)

def unscrambleAddi16sp (hi : BitVec 1) (lo : BitVec 5) : BitVec 6 :=
  BitVec.cast (by decide)
    (hi ++ lo.extractLsb' 1 2 ++ lo.extractLsb' 3 1 ++ lo.extractLsb' 0 1 ++ lo.extractLsb' 4 1)

theorem unscramble_scramble_addi16sp (u : BitVec 6) :
    unscrambleAddi16sp (scrambleAddi16spHi u) (scrambleAddi16spLo u) = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  unfold unscrambleAddi16sp scrambleAddi16spHi scrambleAddi16spLo
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scrambleAddi16spHi_unscramble (hi : BitVec 1) (lo : BitVec 5) :
    scrambleAddi16spHi (unscrambleAddi16sp hi lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  have hc : i = 0 := by omega
  unfold unscrambleAddi16sp scrambleAddi16spHi
  rcases hc with rfl
  (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scrambleAddi16spLo_unscramble (hi : BitVec 1) (lo : BitVec 5) :
    scrambleAddi16spLo (unscrambleAddi16sp hi lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  unfold unscrambleAddi16sp scrambleAddi16spLo
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

/-! ### 4.6: `C.J` 11-bit `imm[11:1]` scramble (`[11|4|9:8|10|6|7|3:1|5]`) -/

def scrambleCj (u : BitVec 11) : BitVec 11 :=
  BitVec.cast (by decide)
    (u.extractLsb' 10 1 ++ u.extractLsb' 3 1 ++ u.extractLsb' 7 2 ++
     u.extractLsb' 9 1 ++ u.extractLsb' 5 1 ++ u.extractLsb' 6 1 ++
     u.extractLsb' 0 3 ++ u.extractLsb' 4 1)

def unscrambleCj (b : BitVec 11) : BitVec 11 :=
  BitVec.cast (by decide)
    (b.extractLsb' 10 1 ++ b.extractLsb' 6 1 ++ b.extractLsb' 7 2 ++
     b.extractLsb' 4 1 ++ b.extractLsb' 5 1 ++ b.extractLsb' 0 1 ++
     b.extractLsb' 9 1 ++ b.extractLsb' 1 3)

theorem unscramble_scramble_cj (u : BitVec 11) :
    unscrambleCj (scrambleCj u) = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
            i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  unfold unscrambleCj scrambleCj
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scramble_unscramble_cj (b : BitVec 11) :
    scrambleCj (unscrambleCj b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
            i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  unfold unscrambleCj scrambleCj
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

/-! ### 4.7: `C.BEQZ` / `C.BNEZ` 8-bit `imm[8:1]` scramble (`[8|4:3]`, `[7:6|2:1|5]`) -/

def scrambleCbHi (u : BitVec 8) : BitVec 3 :=
  BitVec.cast (by decide) (u.extractLsb' 7 1 ++ u.extractLsb' 2 2)

def scrambleCbLo (u : BitVec 8) : BitVec 5 :=
  BitVec.cast (by decide) (u.extractLsb' 5 2 ++ u.extractLsb' 0 2 ++ u.extractLsb' 4 1)

def unscrambleCb (hi : BitVec 3) (lo : BitVec 5) : BitVec 8 :=
  BitVec.cast (by decide)
    (hi.extractLsb' 2 1 ++ lo.extractLsb' 3 2 ++ lo.extractLsb' 0 1 ++
     hi.extractLsb' 0 2 ++ lo.extractLsb' 1 2)

theorem unscramble_scramble_cb (u : BitVec 8) :
    unscrambleCb (scrambleCbHi u) (scrambleCbLo u) = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold unscrambleCb scrambleCbHi scrambleCbLo
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scrambleCbHi_unscramble (hi : BitVec 3) (lo : BitVec 5) :
    scrambleCbHi (unscrambleCb hi lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  unfold unscrambleCb scrambleCbHi
  rcases hc with rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scrambleCbLo_unscramble (hi : BitVec 3) (lo : BitVec 5) :
    scrambleCbLo (unscrambleCb hi lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  unfold unscrambleCb scrambleCbLo
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

/-! ### 4.8: `C.LWSP` 6-bit `uimm[7:2]` scramble (`[5]`, `[4:2|7:6]`) -/

def scrambleLwspHi (u : BitVec 6) : BitVec 1 := u.extractLsb' 3 1
def scrambleLwspLo (u : BitVec 6) : BitVec 5 :=
  BitVec.cast (by decide) (u.extractLsb' 0 3 ++ u.extractLsb' 4 2)

def unscrambleLwsp (hi : BitVec 1) (lo : BitVec 5) : BitVec 6 :=
  BitVec.cast (by decide) (lo.extractLsb' 0 2 ++ hi ++ lo.extractLsb' 2 3)

theorem unscramble_scramble_lwsp (u : BitVec 6) :
    unscrambleLwsp (scrambleLwspHi u) (scrambleLwspLo u) = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  unfold unscrambleLwsp scrambleLwspHi scrambleLwspLo
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scrambleLwspHi_unscramble (hi : BitVec 1) (lo : BitVec 5) :
    scrambleLwspHi (unscrambleLwsp hi lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  have hc : i = 0 := by omega
  unfold unscrambleLwsp scrambleLwspHi
  rcases hc with rfl
  (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scrambleLwspLo_unscramble (hi : BitVec 1) (lo : BitVec 5) :
    scrambleLwspLo (unscrambleLwsp hi lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  unfold unscrambleLwsp scrambleLwspLo
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

/-! ### 4.9: `C.LDSP` 6-bit `uimm[8:3]` scramble (`[5]`, `[4:3|8:6]`) -/

def scrambleLdspHi (u : BitVec 6) : BitVec 1 := u.extractLsb' 2 1
def scrambleLdspLo (u : BitVec 6) : BitVec 5 :=
  BitVec.cast (by decide) (u.extractLsb' 0 2 ++ u.extractLsb' 3 3)

def unscrambleLdsp (hi : BitVec 1) (lo : BitVec 5) : BitVec 6 :=
  BitVec.cast (by decide) (lo.extractLsb' 0 3 ++ hi ++ lo.extractLsb' 3 2)

theorem unscramble_scramble_ldsp (u : BitVec 6) :
    unscrambleLdsp (scrambleLdspHi u) (scrambleLdspLo u) = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  unfold unscrambleLdsp scrambleLdspHi scrambleLdspLo
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scrambleLdspHi_unscramble (hi : BitVec 1) (lo : BitVec 5) :
    scrambleLdspHi (unscrambleLdsp hi lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  have hc : i = 0 := by omega
  unfold unscrambleLdsp scrambleLdspHi
  rcases hc with rfl
  (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scrambleLdspLo_unscramble (hi : BitVec 1) (lo : BitVec 5) :
    scrambleLdspLo (unscrambleLdsp hi lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  unfold unscrambleLdsp scrambleLdspLo
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

/-! ### 4.10: `C.SWSP` (`[5:2|7:6]`) & `C.SDSP` (`[5:3|8:6]`) 6-bit scrambles -/

def scrambleSwsp (u : BitVec 6) : BitVec 6 :=
  BitVec.cast (by decide) (u.extractLsb' 0 4 ++ u.extractLsb' 4 2)

def unscrambleSwsp (p : BitVec 6) : BitVec 6 :=
  BitVec.cast (by decide) (p.extractLsb' 0 2 ++ p.extractLsb' 2 4)

theorem unscramble_scramble_swsp (u : BitVec 6) :
    unscrambleSwsp (scrambleSwsp u) = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  unfold unscrambleSwsp scrambleSwsp
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scramble_unscramble_swsp (p : BitVec 6) :
    scrambleSwsp (unscrambleSwsp p) = p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  unfold unscrambleSwsp scrambleSwsp
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

def scrambleSdsp (u : BitVec 6) : BitVec 6 :=
  BitVec.cast (by decide) (u.extractLsb' 0 3 ++ u.extractLsb' 3 3)

def unscrambleSdsp (p : BitVec 6) : BitVec 6 :=
  BitVec.cast (by decide) (p.extractLsb' 0 3 ++ p.extractLsb' 3 3)

theorem unscramble_scramble_sdsp (u : BitVec 6) :
    unscrambleSdsp (scrambleSdsp u) = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  unfold unscrambleSdsp scrambleSdsp
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

theorem scramble_unscramble_sdsp (p : BitVec 6) :
    scrambleSdsp (unscrambleSdsp p) = p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  unfold unscrambleSdsp scrambleSdsp
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; simp)

/-! ============================================================================
    Section 5: Canonical RV64IC Instruction ADT, Validity Predicate, Encoder & Decoder
    ============================================================================ -/

/-- Canonical integer RISC-V 64 Compressed (RV64IC) instruction set (29 instructions
    across Quadrants 0, 1, and 2). Immediate operands store their unscrambled canonical
    architectural bitfields (`uimm[9:2]`, `uimm[6:2]`, `uimm[7:3]`, `imm[5:0]`,
    `nzimm[9:4]`, `nzimm[17:12]`, `imm[11:1]`, `imm[8:1]`, `uimm[7:2]`, `uimm[8:3]`). -/
inductive RvcInst where
  -- Quadrant 0 (op = 00): stack-relative add, loads, stores
  | cAddi4spn (rd' : Reg3) (nzuimm : BitVec 8)
  | cLw       (rd' : Reg3) (rs1' : Reg3) (uimm : BitVec 5)
  | cLd       (rd' : Reg3) (rs1' : Reg3) (uimm : BitVec 5)
  | cSw       (rs2' : Reg3) (rs1' : Reg3) (uimm : BitVec 5)
  | cSd       (rs2' : Reg3) (rs1' : Reg3) (uimm : BitVec 5)
  -- Quadrant 1 (op = 01): NOP, ALU immediates, shifts, reg-reg ALU, jump, branches
  | cNop
  | cAddi     (rd : Reg5) (nzimm : BitVec 6)
  | cAddiw    (rd : Reg5) (imm : BitVec 6)
  | cLi       (rd : Reg5) (imm : BitVec 6)
  | cAddi16sp (nzimm : BitVec 6)
  | cLui      (rd : Reg5) (nzimm : BitVec 6)
  | cSrli     (rd' : Reg3) (shamt : BitVec 6)
  | cSrai     (rd' : Reg3) (shamt : BitVec 6)
  | cAndi     (rd' : Reg3) (imm : BitVec 6)
  | cSub      (rd' : Reg3) (rs2' : Reg3)
  | cXor      (rd' : Reg3) (rs2' : Reg3)
  | cOr       (rd' : Reg3) (rs2' : Reg3)
  | cAnd      (rd' : Reg3) (rs2' : Reg3)
  | cSubw     (rd' : Reg3) (rs2' : Reg3)
  | cAddw     (rd' : Reg3) (rs2' : Reg3)
  | cJ        (imm : BitVec 11)
  | cBeqz     (rs1' : Reg3) (imm : BitVec 8)
  | cBnez     (rs1' : Reg3) (imm : BitVec 8)
  -- Quadrant 2 (op = 10): shift-left, SP loads, JR/MV/EBREAK/JALR/ADD, SP stores
  | cSlli     (rd : Reg5) (shamt : BitVec 6)
  | cLwsp     (rd : Reg5) (uimm : BitVec 6)
  | cLdsp     (rd : Reg5) (uimm : BitVec 6)
  | cJr       (rs1 : Reg5)
  | cMv       (rd : Reg5) (rs2 : Reg5)
  | cEbreak
  | cJalr     (rs1 : Reg5)
  | cAdd      (rd : Reg5) (rs2 : Reg5)
  | cSwsp     (rs2 : Reg5) (uimm : BitVec 6)
  | cSdsp     (rs2 : Reg5) (uimm : BitVec 6)
  deriving DecidableEq, Repr

/-- Architectural legality & canonicity predicate for RV64IC instructions.
    Excludes all illegal/reserved zero-immediate, zero-register, and non-canonical
    HINT operand combinations per the RISC-V Unprivileged ISA Specification. -/
def ValidInst : RvcInst → Prop
  | .cAddi4spn _ nzuimm => nzuimm ≠ 0#8
  | .cLw _ _ _          => True
  | .cLd _ _ _          => True
  | .cSw _ _ _          => True
  | .cSd _ _ _          => True
  | .cNop               => True
  | .cAddi rd nzimm     => rd ≠ 0#5 ∧ nzimm ≠ 0#6
  | .cAddiw rd _        => rd ≠ 0#5
  | .cLi rd _           => rd ≠ 0#5
  | .cAddi16sp nzimm    => nzimm ≠ 0#6
  | .cLui rd nzimm      => rd ≠ 0#5 ∧ rd ≠ 2#5 ∧ nzimm ≠ 0#6
  | .cSrli _ shamt      => shamt ≠ 0#6
  | .cSrai _ shamt      => shamt ≠ 0#6
  | .cAndi _ _          => True
  | .cSub _ _           => True
  | .cXor _ _           => True
  | .cOr _ _            => True
  | .cAnd _ _           => True
  | .cSubw _ _          => True
  | .cAddw _ _          => True
  | .cJ _               => True
  | .cBeqz _ _          => True
  | .cBnez _ _          => True
  | .cSlli rd shamt     => rd ≠ 0#5 ∧ shamt ≠ 0#6
  | .cLwsp rd _         => rd ≠ 0#5
  | .cLdsp rd _         => rd ≠ 0#5
  | .cJr rs1            => rs1 ≠ 0#5
  | .cMv rd rs2         => rd ≠ 0#5 ∧ rs2 ≠ 0#5
  | .cEbreak            => True
  | .cJalr rs1          => rs1 ≠ 0#5
  | .cAdd rd rs2        => rd ≠ 0#5 ∧ rs2 ≠ 0#5
  | .cSwsp _ _          => True
  | .cSdsp _ _          => True

/-- Canonical RV64IC 16-bit encoder. -/
def encode : RvcInst → Half16
  -- Quadrant 0 (`op = 00`)
  | .cAddi4spn rd' nzuimm =>
      pack16 0#3 (bodyCiw (scrambleAddi4spn nzuimm) rd') OP_Q0
  | .cLw rd' rs1' uimm =>
      pack16 2#3 (bodyClCs (scrambleLwHi uimm) rs1' (scrambleLwLo uimm) rd') OP_Q0
  | .cLd rd' rs1' uimm =>
      pack16 3#3 (bodyClCs (scrambleLdHi uimm) rs1' (scrambleLdLo uimm) rd') OP_Q0
  | .cSw rs2' rs1' uimm =>
      pack16 6#3 (bodyClCs (scrambleLwHi uimm) rs1' (scrambleLwLo uimm) rs2') OP_Q0
  | .cSd rs2' rs1' uimm =>
      pack16 7#3 (bodyClCs (scrambleLdHi uimm) rs1' (scrambleLdLo uimm) rs2') OP_Q0
  -- Quadrant 1 (`op = 01`)
  | .cNop =>
      pack16 0#3 (bodyCiCr 0#1 0#5 0#5) OP_Q1
  | .cAddi rd nzimm =>
      pack16 0#3 (bodyCiCr (ciSplitHi nzimm) rd (ciSplitLo nzimm)) OP_Q1
  | .cAddiw rd imm =>
      pack16 1#3 (bodyCiCr (ciSplitHi imm) rd (ciSplitLo imm)) OP_Q1
  | .cLi rd imm =>
      pack16 2#3 (bodyCiCr (ciSplitHi imm) rd (ciSplitLo imm)) OP_Q1
  | .cAddi16sp nzimm =>
      pack16 3#3 (bodyCiCr (scrambleAddi16spHi nzimm) REG_SP (scrambleAddi16spLo nzimm)) OP_Q1
  | .cLui rd nzimm =>
      pack16 3#3 (bodyCiCr (ciSplitHi nzimm) rd (ciSplitLo nzimm)) OP_Q1
  | .cSrli rd' shamt =>
      pack16 4#3 (bodyCbAlu (ciSplitHi shamt) 0#2 rd' (ciSplitLo shamt)) OP_Q1
  | .cSrai rd' shamt =>
      pack16 4#3 (bodyCbAlu (ciSplitHi shamt) 1#2 rd' (ciSplitLo shamt)) OP_Q1
  | .cAndi rd' imm =>
      pack16 4#3 (bodyCbAlu (ciSplitHi imm) 2#2 rd' (ciSplitLo imm)) OP_Q1
  | .cSub rd' rs2' =>
      pack16 4#3 (bodyCa 0#1 3#2 rd' 0#2 rs2') OP_Q1
  | .cXor rd' rs2' =>
      pack16 4#3 (bodyCa 0#1 3#2 rd' 1#2 rs2') OP_Q1
  | .cOr rd' rs2' =>
      pack16 4#3 (bodyCa 0#1 3#2 rd' 2#2 rs2') OP_Q1
  | .cAnd rd' rs2' =>
      pack16 4#3 (bodyCa 0#1 3#2 rd' 3#2 rs2') OP_Q1
  | .cSubw rd' rs2' =>
      pack16 4#3 (bodyCa 1#1 3#2 rd' 0#2 rs2') OP_Q1
  | .cAddw rd' rs2' =>
      pack16 4#3 (bodyCa 1#1 3#2 rd' 1#2 rs2') OP_Q1
  | .cJ imm =>
      pack16 5#3 (scrambleCj imm) OP_Q1
  | .cBeqz rs1' imm =>
      pack16 6#3 (bodyCb (scrambleCbHi imm) rs1' (scrambleCbLo imm)) OP_Q1
  | .cBnez rs1' imm =>
      pack16 7#3 (bodyCb (scrambleCbHi imm) rs1' (scrambleCbLo imm)) OP_Q1
  -- Quadrant 2 (`op = 10`)
  | .cSlli rd shamt =>
      pack16 0#3 (bodyCiCr (ciSplitHi shamt) rd (ciSplitLo shamt)) OP_Q2
  | .cLwsp rd uimm =>
      pack16 2#3 (bodyCiCr (scrambleLwspHi uimm) rd (scrambleLwspLo uimm)) OP_Q2
  | .cLdsp rd uimm =>
      pack16 3#3 (bodyCiCr (scrambleLdspHi uimm) rd (scrambleLdspLo uimm)) OP_Q2
  | .cJr rs1 =>
      pack16 4#3 (bodyCiCr 0#1 rs1 0#5) OP_Q2
  | .cMv rd rs2 =>
      pack16 4#3 (bodyCiCr 0#1 rd rs2) OP_Q2
  | .cEbreak =>
      pack16 4#3 (bodyCiCr 1#1 0#5 0#5) OP_Q2
  | .cJalr rs1 =>
      pack16 4#3 (bodyCiCr 1#1 rs1 0#5) OP_Q2
  | .cAdd rd rs2 =>
      pack16 4#3 (bodyCiCr 1#1 rd rs2) OP_Q2
  | .cSwsp rs2 uimm =>
      pack16 6#3 (bodyCss (scrambleSwsp uimm) rs2) OP_Q2
  | .cSdsp rs2 uimm =>
      pack16 7#3 (bodyCss (scrambleSdsp uimm) rs2) OP_Q2

/-- Fail-closed RV64IC 16-bit decoder: returns `some inst` iff `w` is a canonical
    architecturally valid RV64IC halfword, and `none` on all illegal, reserved,
    zero-immediate/zero-register, non-RVC (`op = 11`), and HINT encodings. -/
def decode (w : Half16) : Option RvcInst :=
  let op   := extractOp w
  let f3   := extractFunct3 w
  let body := extractBody w
  if op = OP_Q0 then
    if f3 = 0#3 then
      let nzuimm := unscrambleAddi4spn (ciwImm8 body)
      if nzuimm = 0#8 then none
      else some (.cAddi4spn (ciwRd' body) nzuimm)
    else if f3 = 2#3 then
      some (.cLw (clcsR2' body) (clcsRs1' body) (unscrambleLw (clcsImm3 body) (clcsImm2 body)))
    else if f3 = 3#3 then
      some (.cLd (clcsR2' body) (clcsRs1' body) (unscrambleLd (clcsImm3 body) (clcsImm2 body)))
    else if f3 = 6#3 then
      some (.cSw (clcsR2' body) (clcsRs1' body) (unscrambleLw (clcsImm3 body) (clcsImm2 body)))
    else if f3 = 7#3 then
      some (.cSd (clcsR2' body) (clcsRs1' body) (unscrambleLd (clcsImm3 body) (clcsImm2 body)))
    else none
  else if op = OP_Q1 then
    if f3 = 0#3 then
      let rd  := cicrRd body
      let imm := ciJoin (cicrBit12 body) (cicrImm5 body)
      if rd = 0#5 then
        if imm = 0#6 then some .cNop else none
      else
        if imm = 0#6 then none else some (.cAddi rd imm)
    else if f3 = 1#3 then
      let rd  := cicrRd body
      let imm := ciJoin (cicrBit12 body) (cicrImm5 body)
      if rd = 0#5 then none else some (.cAddiw rd imm)
    else if f3 = 2#3 then
      let rd  := cicrRd body
      let imm := ciJoin (cicrBit12 body) (cicrImm5 body)
      if rd = 0#5 then none else some (.cLi rd imm)
    else if f3 = 3#3 then
      let rd := cicrRd body
      if rd = 0#5 then none
      else if rd = REG_SP then
        let nzimm := unscrambleAddi16sp (cicrBit12 body) (cicrImm5 body)
        if nzimm = 0#6 then none else some (.cAddi16sp nzimm)
      else
        let nzimm := ciJoin (cicrBit12 body) (cicrImm5 body)
        if nzimm = 0#6 then none else some (.cLui rd nzimm)
    else if f3 = 4#3 then
      let f2 := caFunct2 body
      let rd' := caRd' body
      if f2 = 0#2 then
        let shamt := ciJoin (caBit12 body) (cbImm5 body)
        if shamt = 0#6 then none else some (.cSrli rd' shamt)
      else if f2 = 1#2 then
        let shamt := ciJoin (caBit12 body) (cbImm5 body)
        if shamt = 0#6 then none else some (.cSrai rd' shamt)
      else if f2 = 2#2 then
        some (.cAndi rd' (ciJoin (caBit12 body) (cbImm5 body)))
      else
        let b12  := caBit12 body
        let sub  := caSubop body
        let rs2' := caRs2' body
        if b12 = 0#1 then
          if sub = 0#2 then some (.cSub rd' rs2')
          else if sub = 1#2 then some (.cXor rd' rs2')
          else if sub = 2#2 then some (.cOr rd' rs2')
          else some (.cAnd rd' rs2')
        else
          if sub = 0#2 then some (.cSubw rd' rs2')
          else if sub = 1#2 then some (.cAddw rd' rs2')
          else none
    else if f3 = 5#3 then
      some (.cJ (unscrambleCj body))
    else if f3 = 6#3 then
      some (.cBeqz (cbRs1' body) (unscrambleCb (cbImm3 body) (cbImm5 body)))
    else
      some (.cBnez (cbRs1' body) (unscrambleCb (cbImm3 body) (cbImm5 body)))
  else if op = OP_Q2 then
    if f3 = 0#3 then
      let rd    := cicrRd body
      let shamt := ciJoin (cicrBit12 body) (cicrImm5 body)
      if rd = 0#5 then none
      else if shamt = 0#6 then none
      else some (.cSlli rd shamt)
    else if f3 = 2#3 then
      let rd := cicrRd body
      if rd = 0#5 then none
      else some (.cLwsp rd (unscrambleLwsp (cicrBit12 body) (cicrImm5 body)))
    else if f3 = 3#3 then
      let rd := cicrRd body
      if rd = 0#5 then none
      else some (.cLdsp rd (unscrambleLdsp (cicrBit12 body) (cicrImm5 body)))
    else if f3 = 4#3 then
      let b12 := cicrBit12 body
      let rs1 := cicrRd body
      let rs2 := cicrImm5 body
      if b12 = 0#1 then
        if rs2 = 0#5 then
          if rs1 = 0#5 then none else some (.cJr rs1)
        else
          if rs1 = 0#5 then none else some (.cMv rs1 rs2)
      else
        if rs2 = 0#5 then
          if rs1 = 0#5 then some .cEbreak else some (.cJalr rs1)
        else
          if rs1 = 0#5 then none else some (.cAdd rs1 rs2)
    else if f3 = 6#3 then
      some (.cSwsp (cssRs2 body) (unscrambleSwsp (cssImm6 body)))
    else if f3 = 7#3 then
      some (.cSdsp (cssRs2 body) (unscrambleSdsp (cssImm6 body)))
    else none
  else none

/-! ============================================================================
    Section 6: Core Bijectivity Proofs (Left-Inverse, Right-Inverse, Injectivity)
    ============================================================================ -/

/-- Left-inverse (encode-decode round-trip soundness):
    Every architecturally valid RV64IC instruction encodes to a 16-bit halfword
    that decodes back to the exact original instruction. -/
theorem decode_encode_sound (inst : RvcInst) (hValid : ValidInst inst) :
    decode (encode inst) = some inst := by
  cases inst with
  | cAddi4spn rd' nzuimm =>
      simp only [ValidInst] at hValid
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        ciwImm8_bodyCiw, ciwRd'_bodyCiw, unscramble_scramble_addi4spn, OP_Q0]
      simp [hValid]
  | cLw rd' rs1' uimm =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        clcsImm3_bodyClCs, clcsRs1'_bodyClCs, clcsImm2_bodyClCs, clcsR2'_bodyClCs,
        unscramble_scramble_lw, OP_Q0]
  | cLd rd' rs1' uimm =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        clcsImm3_bodyClCs, clcsRs1'_bodyClCs, clcsImm2_bodyClCs, clcsR2'_bodyClCs,
        unscramble_scramble_ld, OP_Q0]
  | cSw rs2' rs1' uimm =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        clcsImm3_bodyClCs, clcsRs1'_bodyClCs, clcsImm2_bodyClCs, clcsR2'_bodyClCs,
        unscramble_scramble_lw, OP_Q0]
  | cSd rs2' rs1' uimm =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        clcsImm3_bodyClCs, clcsRs1'_bodyClCs, clcsImm2_bodyClCs, clcsR2'_bodyClCs,
        unscramble_scramble_ld, OP_Q0]
  | cNop =>
      decide
  | cAddi rd nzimm =>
      rcases hValid with ⟨hRd, hImm⟩
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, ciJoin_split, OP_Q0, OP_Q1]
      simp [hRd, hImm]
  | cAddiw rd imm =>
      simp only [ValidInst] at hValid
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, ciJoin_split, OP_Q0, OP_Q1]
      simp [hValid]
  | cLi rd imm =>
      simp only [ValidInst] at hValid
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, ciJoin_split, OP_Q0, OP_Q1]
      simp [hValid]
  | cAddi16sp nzimm =>
      simp only [ValidInst] at hValid
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, unscramble_scramble_addi16sp,
        OP_Q0, OP_Q1, REG_SP]
      simp [hValid]
  | cLui rd nzimm =>
      rcases hValid with ⟨hRd0, hRd2, hImm⟩
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, ciJoin_split,
        OP_Q0, OP_Q1, REG_SP]
      simp [hRd0, hRd2, hImm]
  | cSrli rd' shamt =>
      simp only [ValidInst] at hValid
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        caBit12_bodyCbAlu, caFunct2_bodyCbAlu, caRd'_bodyCbAlu, cbImm5_bodyCbAlu,
        ciJoin_split, OP_Q0, OP_Q1]
      simp [hValid]
  | cSrai rd' shamt =>
      simp only [ValidInst] at hValid
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        caBit12_bodyCbAlu, caFunct2_bodyCbAlu, caRd'_bodyCbAlu, cbImm5_bodyCbAlu,
        ciJoin_split, OP_Q0, OP_Q1]
      simp [hValid]
  | cAndi rd' imm =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        caBit12_bodyCbAlu, caFunct2_bodyCbAlu, caRd'_bodyCbAlu, cbImm5_bodyCbAlu,
        ciJoin_split, OP_Q0, OP_Q1]
  | cSub rd' rs2' =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        caBit12_bodyCa, caFunct2_bodyCa, caRd'_bodyCa, caSubop_bodyCa, caRs2'_bodyCa,
        OP_Q0, OP_Q1]
  | cXor rd' rs2' =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        caBit12_bodyCa, caFunct2_bodyCa, caRd'_bodyCa, caSubop_bodyCa, caRs2'_bodyCa,
        OP_Q0, OP_Q1]
  | cOr rd' rs2' =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        caBit12_bodyCa, caFunct2_bodyCa, caRd'_bodyCa, caSubop_bodyCa, caRs2'_bodyCa,
        OP_Q0, OP_Q1]
  | cAnd rd' rs2' =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        caBit12_bodyCa, caFunct2_bodyCa, caRd'_bodyCa, caSubop_bodyCa, caRs2'_bodyCa,
        OP_Q0, OP_Q1]
  | cSubw rd' rs2' =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        caBit12_bodyCa, caFunct2_bodyCa, caRd'_bodyCa, caSubop_bodyCa, caRs2'_bodyCa,
        OP_Q0, OP_Q1]
  | cAddw rd' rs2' =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        caBit12_bodyCa, caFunct2_bodyCa, caRd'_bodyCa, caSubop_bodyCa, caRs2'_bodyCa,
        OP_Q0, OP_Q1]
  | cJ imm =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        unscramble_scramble_cj, OP_Q0, OP_Q1]
  | cBeqz rs1' imm =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cbImm3_bodyCb, cbRs1'_bodyCb, cbImm5_bodyCb, unscramble_scramble_cb, OP_Q0, OP_Q1]
  | cBnez rs1' imm =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cbImm3_bodyCb, cbRs1'_bodyCb, cbImm5_bodyCb, unscramble_scramble_cb, OP_Q0, OP_Q1]
  | cSlli rd shamt =>
      rcases hValid with ⟨hRd, hSh⟩
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, ciJoin_split,
        OP_Q0, OP_Q1, OP_Q2]
      simp [hRd, hSh]
  | cLwsp rd uimm =>
      simp only [ValidInst] at hValid
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, unscramble_scramble_lwsp,
        OP_Q0, OP_Q1, OP_Q2]
      simp [hValid]
  | cLdsp rd uimm =>
      simp only [ValidInst] at hValid
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, unscramble_scramble_ldsp,
        OP_Q0, OP_Q1, OP_Q2]
      simp [hValid]
  | cJr rs1 =>
      simp only [ValidInst] at hValid
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, OP_Q0, OP_Q1, OP_Q2]
      simp [hValid]
  | cMv rd rs2 =>
      rcases hValid with ⟨hRd, hRs2⟩
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, OP_Q0, OP_Q1, OP_Q2]
      simp [hRd, hRs2]
  | cEbreak =>
      decide
  | cJalr rs1 =>
      simp only [ValidInst] at hValid
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, OP_Q0, OP_Q1, OP_Q2]
      simp [hValid]
  | cAdd rd rs2 =>
      rcases hValid with ⟨hRd, hRs2⟩
      simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, OP_Q0, OP_Q1, OP_Q2]
      simp [hRd, hRs2]
  | cSwsp rs2 uimm =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cssImm6_bodyCss, cssRs2_bodyCss, unscramble_scramble_swsp, OP_Q0, OP_Q1, OP_Q2]
  | cSdsp rs2 uimm =>
      simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
        cssImm6_bodyCss, cssRs2_bodyCss, unscramble_scramble_sdsp, OP_Q0, OP_Q1, OP_Q2]

private theorem bit1_eq_one_of_ne_zero (b : BitVec 1) (h : b ≠ 0#1) : b = 1#1 := by
  have hlt : b.toNat < 2 := b.isLt
  have hne : b.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
  apply BitVec.eq_of_toNat_eq
  show b.toNat = 1
  omega

private theorem bit2_eq_three_of_ne (x : BitVec 2)
    (h0 : x ≠ 0#2) (h1 : x ≠ 1#2) (h2 : x ≠ 2#2) : x = 3#2 := by
  have hlt : x.toNat < 4 := x.isLt
  have hn0 : x.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  have hn1 : x.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
  have hn2 : x.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
  apply BitVec.eq_of_toNat_eq
  show x.toNat = 3
  omega

private theorem bit3_eq_seven_of_ne (x : BitVec 3)
    (h0 : x ≠ 0#3) (h1 : x ≠ 1#3) (h2 : x ≠ 2#3) (h3 : x ≠ 3#3)
    (h4 : x ≠ 4#3) (h5 : x ≠ 5#3) (h6 : x ≠ 6#3) : x = 7#3 := by
  have hlt : x.toNat < 8 := x.isLt
  have hn0 : x.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  have hn1 : x.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
  have hn2 : x.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
  have hn3 : x.toNat ≠ 3 := fun h => h3 (BitVec.eq_of_toNat_eq h)
  have hn4 : x.toNat ≠ 4 := fun h => h4 (BitVec.eq_of_toNat_eq h)
  have hn5 : x.toNat ≠ 5 := fun h => h5 (BitVec.eq_of_toNat_eq h)
  have hn6 : x.toNat ≠ 6 := fun h => h6 (BitVec.eq_of_toNat_eq h)
  apply BitVec.eq_of_toNat_eq
  show x.toNat = 7
  omega

/-- Right-inverse & validity preservation:
    Whenever `decode w = some inst`, re-encoding `inst` reconstructs the exact
    16-bit halfword `w` AND `inst` satisfies `ValidInst inst`. -/
theorem encode_decode_sound (w : Half16) (inst : RvcInst) (h : decode w = some inst) :
    encode inst = w ∧ ValidInst inst := by
  unfold decode at h
  dsimp only at h
  by_cases hOp0 : extractOp w = OP_Q0
  · -- Quadrant 0 (`op = OP_Q0`)
    simp only [hOp0, ↓reduceIte] at h
    split at h
    · -- f3 = 0 (C.ADDI4SPN)
      rename_i hF3
      split at h
      · cases h
      · rename_i hNz
        injection h with hEq; subst hEq
        refine ⟨?_, hNz⟩
        simp only [encode, scramble_unscramble_addi4spn, bodyCiw_extract]
        rw [← hF3, ← hOp0]; exact pack16_extract w
    · split at h
      · -- f3 = 2 (C.LW)
        rename_i _ hF3
        injection h with hEq; subst hEq
        refine ⟨?_, trivial⟩
        simp only [encode, scrambleLwHi_unscramble, scrambleLwLo_unscramble, bodyClCs_extract]
        rw [← hF3, ← hOp0]; exact pack16_extract w
      · split at h
        · -- f3 = 3 (C.LD)
          rename_i _ _ hF3
          injection h with hEq; subst hEq
          refine ⟨?_, trivial⟩
          simp only [encode, scrambleLdHi_unscramble, scrambleLdLo_unscramble, bodyClCs_extract]
          rw [← hF3, ← hOp0]; exact pack16_extract w
        · split at h
          · -- f3 = 6 (C.SW)
            rename_i _ _ _ hF3
            injection h with hEq; subst hEq
            refine ⟨?_, trivial⟩
            simp only [encode, scrambleLwHi_unscramble, scrambleLwLo_unscramble, bodyClCs_extract]
            rw [← hF3, ← hOp0]; exact pack16_extract w
          · split at h
            · -- f3 = 7 (C.SD)
              rename_i _ _ _ _ hF3
              injection h with hEq; subst hEq
              refine ⟨?_, trivial⟩
              simp only [encode, scrambleLdHi_unscramble, scrambleLdLo_unscramble, bodyClCs_extract]
              rw [← hF3, ← hOp0]; exact pack16_extract w
            · cases h
  · simp only [hOp0, ↓reduceIte] at h
    by_cases hOp1 : extractOp w = OP_Q1
    · -- Quadrant 1 (`op = OP_Q1`)
      simp only [hOp1, ↓reduceIte] at h
      by_cases hF0 : extractFunct3 w = 0#3
      · -- f3 = 0 (C.NOP / C.ADDI)
        simp only [hF0, ↓reduceIte] at h
        split at h
        · rename_i hRd0
          split at h
          · rename_i hImm0
            injection h with hEq; subst hEq
            refine ⟨?_, trivial⟩
            have hB12 : cicrBit12 (extractBody w) = 0#1 := by
              have h1 := congrArg ciSplitHi hImm0
              rw [ciSplitHi_join] at h1; exact h1
            have hI5 : cicrImm5 (extractBody w) = 0#5 := by
              have h1 := congrArg ciSplitLo hImm0
              rw [ciSplitLo_join] at h1; exact h1
            have hBody : bodyCiCr 0#1 0#5 0#5 = extractBody w := by
              have hEqB : bodyCiCr 0#1 0#5 0#5 =
                  bodyCiCr (cicrBit12 (extractBody w)) (cicrRd (extractBody w)) (cicrImm5 (extractBody w)) := by
                rw [hB12, hRd0, hI5]
              rw [hEqB, bodyCiCr_extract]
            simp only [encode, hBody]
            rw [← hF0, ← hOp1]; exact pack16_extract w
          · cases h
        · rename_i hRdNz
          split at h
          · cases h
          · rename_i hImmNz
            injection h with hEq; subst hEq
            refine ⟨?_, ⟨hRdNz, hImmNz⟩⟩
            simp only [encode, ciSplitHi_join, ciSplitLo_join, bodyCiCr_extract]
            rw [← hF0, ← hOp1]; exact pack16_extract w
      · simp only [hF0, ↓reduceIte] at h
        by_cases hF1 : extractFunct3 w = 1#3
        · -- f3 = 1 (C.ADDIW)
          simp only [hF1, ↓reduceIte] at h
          split at h
          · cases h
          · rename_i hRdNz
            injection h with hEq; subst hEq
            refine ⟨?_, hRdNz⟩
            simp only [encode, ciSplitHi_join, ciSplitLo_join, bodyCiCr_extract]
            rw [← hF1, ← hOp1]; exact pack16_extract w
        · simp only [hF1, ↓reduceIte] at h
          by_cases hF2 : extractFunct3 w = 2#3
          · -- f3 = 2 (C.LI)
            simp only [hF2, ↓reduceIte] at h
            split at h
            · cases h
            · rename_i hRdNz
              injection h with hEq; subst hEq
              refine ⟨?_, hRdNz⟩
              simp only [encode, ciSplitHi_join, ciSplitLo_join, bodyCiCr_extract]
              rw [← hF2, ← hOp1]; exact pack16_extract w
          · simp only [hF2, ↓reduceIte] at h
            by_cases hF3 : extractFunct3 w = 3#3
            · -- f3 = 3 (C.ADDI16SP / C.LUI)
              simp only [hF3, ↓reduceIte] at h
              split at h
              · cases h
              · rename_i hRd0
                split at h
                · rename_i hRdSp
                  split at h
                  · cases h
                  · rename_i hNz
                    injection h with hEq; subst hEq
                    refine ⟨?_, hNz⟩
                    simp only [encode, scrambleAddi16spHi_unscramble,
                      scrambleAddi16spLo_unscramble]
                    rw [← hRdSp, bodyCiCr_extract, ← hF3, ← hOp1]
                    exact pack16_extract w
                · rename_i hRdNeSp
                  split at h
                  · cases h
                  · rename_i hNz
                    injection h with hEq; subst hEq
                    refine ⟨?_, ⟨hRd0, hRdNeSp, hNz⟩⟩
                    simp only [encode, ciSplitHi_join, ciSplitLo_join, bodyCiCr_extract]
                    rw [← hF3, ← hOp1]; exact pack16_extract w
            · simp only [hF3, ↓reduceIte] at h
              by_cases hF4 : extractFunct3 w = 4#3
              · -- f3 = 4 (ALU: SRLI, SRAI, ANDI, SUB, XOR, OR, AND, SUBW, ADDW)
                simp only [hF4, ↓reduceIte] at h
                split at h
                · -- f2 = 0 (C.SRLI)
                  rename_i hFun2
                  split at h
                  · cases h
                  · rename_i hSh
                    injection h with hEq; subst hEq
                    refine ⟨?_, hSh⟩
                    simp only [encode, ciSplitHi_join, ciSplitLo_join]
                    rw [← hFun2, bodyCbAlu_extract, ← hF4, ← hOp1]
                    exact pack16_extract w
                · split at h
                  · -- f2 = 1 (C.SRAI)
                    rename_i _ hFun2
                    split at h
                    · cases h
                    · rename_i hSh
                      injection h with hEq; subst hEq
                      refine ⟨?_, hSh⟩
                      simp only [encode, ciSplitHi_join, ciSplitLo_join]
                      rw [← hFun2, bodyCbAlu_extract, ← hF4, ← hOp1]
                      exact pack16_extract w
                  · split at h
                    · -- f2 = 2 (C.ANDI)
                      rename_i _ _ hFun2
                      injection h with hEq; subst hEq
                      refine ⟨?_, trivial⟩
                      simp only [encode, ciSplitHi_join, ciSplitLo_join]
                      rw [← hFun2, bodyCbAlu_extract, ← hF4, ← hOp1]
                      exact pack16_extract w
                    · -- f2 = 3 (CA reg-reg ALU)
                      rename_i hF2_0 hF2_1 hF2_2
                      have hF2_3 : caFunct2 (extractBody w) = 3#2 :=
                        bit2_eq_three_of_ne _ hF2_0 hF2_1 hF2_2
                      split at h
                      · -- b12 = 0 (SUB / XOR / OR / AND)
                        rename_i hB12
                        split at h
                        · rename_i hSub
                          injection h with hEq; subst hEq
                          refine ⟨?_, trivial⟩
                          simp only [encode]
                          rw [← hB12, ← hF2_3, ← hSub, bodyCa_extract, ← hF4, ← hOp1]
                          exact pack16_extract w
                        · split at h
                          · rename_i _ hSub
                            injection h with hEq; subst hEq
                            refine ⟨?_, trivial⟩
                            simp only [encode]
                            rw [← hB12, ← hF2_3, ← hSub, bodyCa_extract, ← hF4, ← hOp1]
                            exact pack16_extract w
                          · split at h
                            · rename_i _ _ hSub
                              injection h with hEq; subst hEq
                              refine ⟨?_, trivial⟩
                              simp only [encode]
                              rw [← hB12, ← hF2_3, ← hSub, bodyCa_extract, ← hF4, ← hOp1]
                              exact pack16_extract w
                            · rename_i hS0 hS1 hS2
                              have hS3 : caSubop (extractBody w) = 3#2 :=
                                bit2_eq_three_of_ne _ hS0 hS1 hS2
                              injection h with hEq; subst hEq
                              refine ⟨?_, trivial⟩
                              have hBody : bodyCa 0#1 3#2 (caRd' (extractBody w)) 3#2 (caRs2' (extractBody w)) = extractBody w := by
                                have hEqB : bodyCa 0#1 3#2 (caRd' (extractBody w)) 3#2 (caRs2' (extractBody w)) =
                                    bodyCa (caBit12 (extractBody w)) (caFunct2 (extractBody w)) (caRd' (extractBody w))
                                      (caSubop (extractBody w)) (caRs2' (extractBody w)) := by
                                  rw [hB12, hF2_3, hS3]
                                rw [hEqB, bodyCa_extract]
                              simp only [encode, hBody]
                              rw [← hF4, ← hOp1]; exact pack16_extract w
                      · -- b12 = 1 (SUBW / ADDW)
                        rename_i hB12Ne
                        have hB12_1 : caBit12 (extractBody w) = 1#1 :=
                          bit1_eq_one_of_ne_zero _ hB12Ne
                        split at h
                        · rename_i hSub
                          injection h with hEq; subst hEq
                          refine ⟨?_, trivial⟩
                          simp only [encode]
                          rw [← hB12_1, ← hF2_3, ← hSub, bodyCa_extract, ← hF4, ← hOp1]
                          exact pack16_extract w
                        · split at h
                          · rename_i _ hSub
                            injection h with hEq; subst hEq
                            refine ⟨?_, trivial⟩
                            simp only [encode]
                            rw [← hB12_1, ← hF2_3, ← hSub, bodyCa_extract, ← hF4, ← hOp1]
                            exact pack16_extract w
                          · cases h
              · simp only [hF4, ↓reduceIte] at h
                by_cases hF5 : extractFunct3 w = 5#3
                · -- f3 = 5 (C.J)
                  simp only [hF5, ↓reduceIte] at h
                  injection h with hEq; subst hEq
                  refine ⟨?_, trivial⟩
                  simp only [encode, scramble_unscramble_cj]
                  rw [← hF5, ← hOp1]; exact pack16_extract w
                · simp only [hF5, ↓reduceIte] at h
                  by_cases hF6 : extractFunct3 w = 6#3
                  · -- f3 = 6 (C.BEQZ)
                    simp only [hF6, ↓reduceIte] at h
                    injection h with hEq; subst hEq
                    refine ⟨?_, trivial⟩
                    simp only [encode, scrambleCbHi_unscramble, scrambleCbLo_unscramble,
                      bodyCb_extract]
                    rw [← hF6, ← hOp1]; exact pack16_extract w
                  · -- f3 = 7 (C.BNEZ)
                    simp only [hF6, ↓reduceIte] at h
                    have hF7 : extractFunct3 w = 7#3 :=
                      bit3_eq_seven_of_ne _ hF0 hF1 hF2 hF3 hF4 hF5 hF6
                    injection h with hEq; subst hEq
                    refine ⟨?_, trivial⟩
                    simp only [encode, scrambleCbHi_unscramble, scrambleCbLo_unscramble,
                      bodyCb_extract]
                    rw [← hF7, ← hOp1]; exact pack16_extract w
    · simp only [hOp1, ↓reduceIte] at h
      by_cases hOp2 : extractOp w = OP_Q2
      · -- Quadrant 2 (`op = OP_Q2`)
        simp only [hOp2, ↓reduceIte] at h
        split at h
        · -- f3 = 0 (C.SLLI)
          rename_i hF3
          split at h
          · cases h
          · rename_i hRdNz
            split at h
            · cases h
            · rename_i hShNz
              injection h with hEq; subst hEq
              refine ⟨?_, ⟨hRdNz, hShNz⟩⟩
              simp only [encode, ciSplitHi_join, ciSplitLo_join, bodyCiCr_extract]
              rw [← hF3, ← hOp2]; exact pack16_extract w
        · split at h
          · -- f3 = 2 (C.LWSP)
            rename_i _ hF3
            split at h
            · cases h
            · rename_i hRdNz
              injection h with hEq; subst hEq
              refine ⟨?_, hRdNz⟩
              simp only [encode, scrambleLwspHi_unscramble, scrambleLwspLo_unscramble,
                bodyCiCr_extract]
              rw [← hF3, ← hOp2]; exact pack16_extract w
          · split at h
            · -- f3 = 3 (C.LDSP)
              rename_i _ _ hF3
              split at h
              · cases h
              · rename_i hRdNz
                injection h with hEq; subst hEq
                refine ⟨?_, hRdNz⟩
                simp only [encode, scrambleLdspHi_unscramble, scrambleLdspLo_unscramble,
                  bodyCiCr_extract]
                rw [← hF3, ← hOp2]; exact pack16_extract w
            · split at h
              · -- f3 = 4 (C.JR / C.MV / C.EBREAK / C.JALR / C.ADD)
                rename_i _ _ _ hF3
                split at h
                · rename_i hB12
                  split at h
                  · rename_i hRs2
                    split at h
                    · cases h
                    · rename_i hRs1Nz
                      injection h with hEq; subst hEq
                      refine ⟨?_, hRs1Nz⟩
                      simp only [encode]
                      rw [← hB12, ← hRs2, bodyCiCr_extract, ← hF3, ← hOp2]
                      exact pack16_extract w
                  · rename_i hRs2Nz
                    split at h
                    · cases h
                    · rename_i hRs1Nz
                      injection h with hEq; subst hEq
                      refine ⟨?_, ⟨hRs1Nz, hRs2Nz⟩⟩
                      simp only [encode]
                      rw [← hB12, bodyCiCr_extract, ← hF3, ← hOp2]
                      exact pack16_extract w
                · rename_i hB12Ne
                  have hB12_1 : cicrBit12 (extractBody w) = 1#1 :=
                    bit1_eq_one_of_ne_zero _ hB12Ne
                  split at h
                  · rename_i hRs2
                    split at h
                    · rename_i hRs1
                      injection h with hEq; subst hEq
                      refine ⟨?_, trivial⟩
                      have hBody : bodyCiCr 1#1 0#5 0#5 = extractBody w := by
                        have hEqB : bodyCiCr 1#1 0#5 0#5 =
                            bodyCiCr (cicrBit12 (extractBody w)) (cicrRd (extractBody w)) (cicrImm5 (extractBody w)) := by
                          rw [hB12_1, hRs1, hRs2]
                        rw [hEqB, bodyCiCr_extract]
                      simp only [encode, hBody]
                      rw [← hF3, ← hOp2]; exact pack16_extract w
                    · rename_i hRs1Nz
                      injection h with hEq; subst hEq
                      refine ⟨?_, hRs1Nz⟩
                      simp only [encode]
                      rw [← hB12_1, ← hRs2, bodyCiCr_extract, ← hF3, ← hOp2]
                      exact pack16_extract w
                  · rename_i hRs2Nz
                    split at h
                    · cases h
                    · rename_i hRs1Nz
                      injection h with hEq; subst hEq
                      refine ⟨?_, ⟨hRs1Nz, hRs2Nz⟩⟩
                      simp only [encode]
                      rw [← hB12_1, bodyCiCr_extract, ← hF3, ← hOp2]
                      exact pack16_extract w
              · split at h
                · -- f3 = 6 (C.SWSP)
                  rename_i _ _ _ _ hF3
                  injection h with hEq; subst hEq
                  refine ⟨?_, trivial⟩
                  simp only [encode, scramble_unscramble_swsp, bodyCss_extract]
                  rw [← hF3, ← hOp2]; exact pack16_extract w
                · split at h
                  · -- f3 = 7 (C.SDSP)
                    rename_i _ _ _ _ _ hF3
                    injection h with hEq; subst hEq
                    refine ⟨?_, trivial⟩
                    simp only [encode, scramble_unscramble_sdsp, bodyCss_extract]
                    rw [← hF3, ← hOp2]; exact pack16_extract w
                  · cases h
      · simp only [hOp2, ↓reduceIte] at h
        cases h

/-- Collision-free injectivity of `encode` over all architecturally valid RV64IC
    instructions. -/
theorem encode_injective_valid (i1 i2 : RvcInst)
    (h1 : ValidInst i1) (h2 : ValidInst i2) (heq : encode i1 = encode i2) :
    i1 = i2 := by
  have hd1 := decode_encode_sound i1 h1
  have hd2 := decode_encode_sound i2 h2
  rw [heq] at hd1
  rw [hd1] at hd2
  injection hd2

/-- Complete bijection theorem: `decode w = some inst` if and only if `inst` is
    architecturally valid and encodes to `w`. -/
theorem decode_iff_valid_encode (w : Half16) (inst : RvcInst) :
    decode w = some inst ↔ (ValidInst inst ∧ encode inst = w) := by
  constructor
  · intro h
    have ⟨he, hv⟩ := encode_decode_sound w inst h
    exact ⟨hv, he⟩
  · rintro ⟨hv, rfl⟩
    exact decode_encode_sound inst hv

/-! ============================================================================
    Section 7: Fail-Closed Rejection of Illegal, Reserved, Zero & Non-RVC Encodings
    ============================================================================ -/

/-- All-zero 16-bit halfword `0x0000` is permanently illegal in RISC-V RVC and
    rejected fail-closed. -/
theorem reject_all_zero_illegal : decode 0x0000#16 = none := rfl

/-- No valid RV64IC instruction ever encodes to the all-zero illegal halfword `0x0000`. -/
theorem valid_encode_ne_zero (inst : RvcInst) (hValid : ValidInst inst) :
    encode inst ≠ 0x0000#16 := by
  intro heq
  have hd := decode_encode_sound inst hValid
  rw [heq, reject_all_zero_illegal] at hd
  cases hd

/-- Any halfword with `op = 0b11` (32-bit or wider instruction) is rejected fail-closed. -/
theorem reject_non_rvc_op3 (w : Half16) (h : extractOp w = OP_NONRVC) :
    decode w = none := by
  unfold decode
  simp [h, OP_Q0, OP_Q1, OP_Q2, OP_NONRVC]

/-- Every valid RV64IC instruction has `op ≠ 0b11`. -/
theorem valid_encode_op_ne_nonrvc (inst : RvcInst) (hValid : ValidInst inst) :
    extractOp (encode inst) ≠ OP_NONRVC := by
  intro h
  have hd := decode_encode_sound inst hValid
  rw [reject_non_rvc_op3 (encode inst) h] at hd
  cases hd

/-- Q0 `C.ADDI4SPN` with `nzuimm = 0` is reserved/illegal for every `rd'` and rejected fail-closed. -/
theorem reject_addi4spn_zero_imm (rd' : Reg3) :
    decode (encode (.cAddi4spn rd' 0#8)) = none := by
  simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
    ciwImm8_bodyCiw, unscramble_scramble_addi4spn, OP_Q0]

/-- Q0 `funct3 = 0b100` is permanently reserved in RV64C and rejected fail-closed. -/
theorem reject_q0_reserved_funct3_4 (body : BitVec 11) :
    decode (pack16 4#3 body OP_Q0) = none := by
  simp [decode, extractOp_pack16, extractFunct3_pack16, OP_Q0]

/-- Q1 `C.ADDIW` with `rd = x0` is reserved and rejected fail-closed. -/
theorem reject_addiw_rd_zero (imm : BitVec 6) :
    decode (encode (.cAddiw 0#5 imm)) = none := by
  simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
    cicrRd_bodyCiCr, OP_Q0, OP_Q1]

/-- Q1 `C.ADDI16SP` with `nzimm = 0` is reserved and rejected fail-closed. -/
theorem reject_addi16sp_zero_imm :
    decode (encode (.cAddi16sp 0#6)) = none := by
  decide

/-- Q1 `C.LUI` with `nzimm = 0` is reserved for every `rd` and rejected fail-closed. -/
theorem reject_lui_zero_imm (rd : Reg5) :
    decode (encode (.cLui rd 0#6)) = none := by
  simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
    cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, ciJoin_split,
    OP_Q0, OP_Q1, REG_SP]
  by_cases h0 : rd = 0#5
  · simp [h0]
  · by_cases h2 : rd = 2#5
    · have hzero : unscrambleAddi16sp (ciSplitHi 0#6) (ciSplitLo 0#6) = 0#6 := rfl
      simp [h2, hzero]
    · simp [h0, h2]

/-- Q1 `C.ALU` (`funct3 = 100, funct2 = 11, bit12 = 1`) reserved sub-opcodes `10` and `11`
    are rejected fail-closed. -/
theorem reject_q1_alu_reserved_subops (rd' rs2' : Reg3) :
    decode (pack16 4#3 (bodyCa 1#1 3#2 rd' 2#2 rs2') OP_Q1) = none ∧
    decode (pack16 4#3 (bodyCa 1#1 3#2 rd' 3#2 rs2') OP_Q1) = none := by
  constructor <;>
    simp [decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
      caBit12_bodyCa, caFunct2_bodyCa, caSubop_bodyCa, OP_Q0, OP_Q1]

/-- Q2 `C.LWSP` and `C.LDSP` with `rd = x0` are reserved and rejected fail-closed. -/
theorem reject_lwsp_ldsp_rd_zero (uimm : BitVec 6) :
    decode (encode (.cLwsp 0#5 uimm)) = none ∧
    decode (encode (.cLdsp 0#5 uimm)) = none := by
  constructor <;>
    simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
      cicrRd_bodyCiCr, OP_Q0, OP_Q1, OP_Q2]

/-- Q2 `C.JR` with `rs1 = x0` (`0x8002`) is reserved and rejected fail-closed. -/
theorem reject_jr_rs1_zero :
    decode (encode (.cJr 0#5)) = none := rfl

/-- Non-canonical HINT encodings (`C.ADDI` with `rd = 0, imm ≠ 0` or `imm = 0`,
    `C.LI` with `rd = 0`, `C.SRLI`/`C.SRAI`/`C.SLLI` with `shamt = 0`,
    `C.SLLI`/`C.MV`/`C.ADD` with `rd = 0`) are all rejected fail-closed. -/
theorem reject_noncanonical_hints (rd : Reg5) (rd' : Reg3) (imm : BitVec 6) (rs2 : Reg5) :
    (imm ≠ 0#6 → decode (encode (.cAddi 0#5 imm)) = none) ∧
    (rd ≠ 0#5 → decode (encode (.cAddi rd 0#6)) = none) ∧
    decode (encode (.cLi 0#5 imm)) = none ∧
    decode (encode (.cSrli rd' 0#6)) = none ∧
    decode (encode (.cSrai rd' 0#6)) = none ∧
    decode (encode (.cSlli rd 0#6)) = none ∧
    decode (encode (.cSlli 0#5 imm)) = none ∧
    decode (encode (.cMv 0#5 rs2)) = none ∧
    (rs2 ≠ 0#5 → decode (encode (.cAdd 0#5 rs2)) = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hNz
    simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
      cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, ciJoin_split, OP_Q0, OP_Q1]
    simp [hNz]
  · intro hRd
    simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
      cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, ciJoin_split, OP_Q0, OP_Q1]
    simp [hRd]
  · simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
      cicrRd_bodyCiCr, OP_Q0, OP_Q1]
  · simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
      caBit12_bodyCbAlu, caFunct2_bodyCbAlu, cbImm5_bodyCbAlu, ciJoin_split, OP_Q0, OP_Q1]
  · simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
      caBit12_bodyCbAlu, caFunct2_bodyCbAlu, cbImm5_bodyCbAlu, ciJoin_split, OP_Q0, OP_Q1]
  · simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
      cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, ciJoin_split, OP_Q0, OP_Q1, OP_Q2]
    by_cases h0 : rd = 0#5 <;> simp [h0]
  · simp [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
      cicrRd_bodyCiCr, OP_Q0, OP_Q1, OP_Q2]
  · simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
      cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, OP_Q0, OP_Q1, OP_Q2]
    by_cases h0 : rs2 = 0#5 <;> simp [h0]
  · intro hRs2
    simp only [encode, decode, extractOp_pack16, extractFunct3_pack16, extractBody_pack16,
      cicrBit12_bodyCiCr, cicrRd_bodyCiCr, cicrImm5_bodyCiCr, OP_Q0, OP_Q1, OP_Q2]
    simp [hRs2]

/-! ============================================================================
    Section 8: Concrete ISA Golden Encoding Witnesses (Kernel `rfl` Checked)
    ============================================================================ -/

theorem witness_c_nop          : encode .cNop = 0x0001#16 := rfl
theorem witness_c_ebreak       : encode .cEbreak = 0x9002#16 := rfl
theorem witness_c_addi4spn_16  : encode (.cAddi4spn 0#3 4#8) = 0x0800#16 := rfl
theorem witness_c_lw_zero      : encode (.cLw 0#3 1#3 0#5) = 0x4080#16 := rfl
theorem witness_c_ld_16        : encode (.cLd 2#3 0#3 2#5) = 0x6808#16 := rfl
theorem witness_c_sw_4         : encode (.cSw 1#3 0#3 1#5) = 0xC044#16 := rfl
theorem witness_c_sd_24        : encode (.cSd 3#3 0#3 3#5) = 0xEC0C#16 := rfl
theorem witness_c_addi_1       : encode (.cAddi 10#5 1#6) = 0x0505#16 := rfl
theorem witness_c_addi_neg1    : encode (.cAddi 10#5 63#6) = 0x157D#16 := rfl
theorem witness_c_addi16sp_m16 : encode (.cAddi16sp 63#6) = 0x717D#16 := rfl
theorem witness_c_addi16sp_p16 : encode (.cAddi16sp 1#6) = 0x6141#16 := rfl
theorem witness_c_beqz_4       : encode (.cBeqz 0#3 2#8) = 0xC011#16 := rfl
theorem witness_c_bnez_neg2    : encode (.cBnez 1#3 255#8) = 0xFCFD#16 := rfl
theorem witness_c_jr_ra        : encode (.cJr 1#5) = 0x8082#16 := rfl
theorem witness_c_mv_a0_a1     : encode (.cMv 10#5 11#5) = 0x852E#16 := rfl
theorem witness_c_add_a0_a1    : encode (.cAdd 10#5 11#5) = 0x952E#16 := rfl
theorem witness_c_ldsp_ra_8    : encode (.cLdsp 1#5 1#6) = 0x60A2#16 := rfl
theorem witness_c_sdsp_ra_8    : encode (.cSdsp 1#5 1#6) = 0xE406#16 := rfl

/-! ============================================================================
    Section 9: Master Zero-Trust Soundness Theorem
    ============================================================================ -/

/-- Master RV64C (16-bit compressed extension) decode/encode bijectivity and
    fail-closed illegal/reserved zero-encoding rejection theorem. -/
theorem rv64_compressed_cext_decode_biject_master_sound :
    -- (1) Shift-OR hardware equivalence for 16-bit framing
    (∀ f3 body op, pack16 f3 body op = pack16ShiftOr f3 body op) ∧
    -- (2) Canonical encode -> decode round-trip for all valid RV64IC instructions
    (∀ inst, ValidInst inst → decode (encode inst) = some inst) ∧
    -- (3) Exact decode -> encode inverse & validity preservation
    (∀ w inst, decode w = some inst → encode inst = w ∧ ValidInst inst) ∧
    -- (4) Collision-free injectivity over all valid RV64IC instructions
    (∀ i1 i2, ValidInst i1 → ValidInst i2 → encode i1 = encode i2 → i1 = i2) ∧
    -- (5) Exact bijection characterization
    (∀ w inst, decode w = some inst ↔ (ValidInst inst ∧ encode inst = w)) ∧
    -- (6) Fail-closed rejection of illegal all-zero 0x0000 and non-RVC op=0b11
    (decode 0x0000#16 = none ∧
      (∀ inst, ValidInst inst → encode inst ≠ 0x0000#16) ∧
      (∀ w, extractOp w = OP_NONRVC → decode w = none)) ∧
    -- (7) Fail-closed rejection of reserved zero-immediate / zero-register / reserved opcode encodings
    ((∀ rd', decode (encode (.cAddi4spn rd' 0#8)) = none) ∧
      (∀ body, decode (pack16 4#3 body OP_Q0) = none) ∧
      (∀ imm, decode (encode (.cAddiw 0#5 imm)) = none) ∧
      decode (encode (.cAddi16sp 0#6)) = none ∧
      (∀ rd, decode (encode (.cLui rd 0#6)) = none) ∧
      (∀ rd' rs2', decode (pack16 4#3 (bodyCa 1#1 3#2 rd' 2#2 rs2') OP_Q1) = none ∧
                   decode (pack16 4#3 (bodyCa 1#1 3#2 rd' 3#2 rs2') OP_Q1) = none) ∧
      (∀ uimm, decode (encode (.cLwsp 0#5 uimm)) = none ∧
               decode (encode (.cLdsp 0#5 uimm)) = none) ∧
      decode (encode (.cJr 0#5)) = none) ∧
    -- (8) Compressed register mapping x8..x15 is injective and never aliases x0
    (∀ r', 8 ≤ (expandReg r').toNat ∧ (expandReg r').toNat ≤ 15 ∧ expandReg r' ≠ REG_ZERO) := by
  refine ⟨pack16_eq_shiftOr, decode_encode_sound, encode_decode_sound,
    encode_injective_valid, decode_iff_valid_encode, ?_, ?_, ?_⟩
  · exact ⟨reject_all_zero_illegal, valid_encode_ne_zero, reject_non_rvc_op3⟩
  · exact ⟨reject_addi4spn_zero_imm, reject_q0_reserved_funct3_4, reject_addiw_rd_zero,
      reject_addi16sp_zero_imm, reject_lui_zero_imm, reject_q1_alu_reserved_subops,
      reject_lwsp_ldsp_rd_zero, reject_jr_rs1_zero⟩
  · intro r'
    have ⟨hlo, hhi⟩ := expandReg_bounds r'
    exact ⟨hlo, hhi, expandReg_ne_zero r'⟩

end ZedVerify.Rv64CompressedCExtDecodeBijectSound

#print axioms ZedVerify.Rv64CompressedCExtDecodeBijectSound.rv64_compressed_cext_decode_biject_master_sound
