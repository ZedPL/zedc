/-
  Zero-Trust Lean 4.36 Proof: Codex B3 & B4 AArch64 64-Bit Immediate Materialization,
  Distinct Operand Register Preservation, and Fail-Closed Unknown Opcode Rejection
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexB3AArch64Imm64OpFailClosedSound.lean
  Source Reference:
    - zed/backend/arm64_full/lower_ops.zed (`emit_mov_imm64`, `emit_int_alu`, `emit_direct_simple_op`)
    - zed/backend/arm64_full/encode.zed (`encode_inst`, `MOVZ`/`MOVK`/`MOVN` bitfields)
    - zed/backend/arm64_full/decode.zed (`decode_word`, reserved `opc = 1` rejection)
    - zed/backend/arm64_full/lower.zed (`concat_unit_images`, fail-closed status propagation)

  Complete zero-trust formalization and machine-checked proofs covering:
    Part 1 — AArch64 64-Bit Architectural State, `XZR` Semantics, and `MOVZ`/`MOVK`/`MOVN` Bit Semantics
    Part 2 — Full 64-Bit Multi-Chunk Immediate Materialization (`emitMovImm64` & `emitMovImm64Full4`)
             with Exact Bit-for-Bit Reconstruction for Arbitrary `BitVec 64`, `Int64`, `-1`, `65536`,
             and 64-Bit Boundary Constants
    Part 3 — Exact 32-Bit AArch64 `MOVZ`/`MOVK`/`MOVN` Encoding & Decoding Bijectivity
    Part 4 — Distinct Operand Register Preservation (Single, Pair, Triple, and Binary ALU Lowering)
    Part 5 — Fail-Closed Unknown Opcode Rejection (`lowerIrInst`, `lowerIrBlock`, `concatImages`)
    Part 6 — Negative-Control Counterexample & Impossibility Theorems (B3 & B4 Bug Classes)
    Part 7 — Master Combined Soundness Theorem & Kernel Foundation Audit
-/

namespace ZedVerify.CodexB3AArch64Imm64OpFailClosedSound

/-!
## Part 1 — AArch64 64-Bit Architectural State & `MOVZ`/`MOVK`/`MOVN` Semantics
-/

/-- 5-bit AArch64 general-purpose register index (`0..30` = `X0..X30`, `31` = `XZR`). -/
abbrev RegIdx := Fin 32

/-- Architectural zero register `XZR` (`reg 31`). -/
def xzr : RegIdx := ⟨31, by decide⟩

/-- Scratch register `X16` (`IP0`), used as primary operand/materialization scratch in `lower_ops.zed`. -/
def x16 : RegIdx := ⟨16, by decide⟩

/-- Scratch register `X17` (`IP1`), used as secondary operand scratch in `lower_ops.zed`. -/
def x17 : RegIdx := ⟨17, by decide⟩

/-- Scratch register `X8`, used as third operand scratch for `SELECT`/`CSEL` in `lower_ops.zed`. -/
def x8 : RegIdx := ⟨8, by decide⟩

/-- Architectural `hw` 16-bit lane selector (`0..3`, corresponding to `LSL #0/#16/#32/#48`). -/
abbrev HwShift := Fin 4

/-- 64-bit GPR register file state. -/
abbrev RegFile := RegIdx → BitVec 64

/-- Architectural GPR read: reading `XZR` always yields `0#64`. -/
def readReg (rf : RegFile) (r : RegIdx) : BitVec 64 :=
  if r == xzr then 0#64 else rf r

/-- Architectural GPR write: writing `XZR` is discarded; writing any `r ≠ xzr` updates only `r`. -/
def writeReg (rf : RegFile) (r : RegIdx) (v : BitVec 64) : RegFile :=
  if r == xzr then rf else fun r' => if r' == r then v else rf r'

/-- Extract 16-bit unsigned chunk `hw` (`0..3`) from a 64-bit word. -/
def chunkAt (w : BitVec 64) (hw : HwShift) : BitVec 16 :=
  BitVec.setWidth 16 (w >>> (16 * hw.val))

/-- Place a 16-bit immediate into lane `hw` (`LSL #(16 * hw)`), zeroing all other lanes. -/
def placeChunk (imm16 : BitVec 16) (hw : HwShift) : BitVec 64 :=
  (BitVec.setWidth 64 imm16) <<< (16 * hw.val)

/-- 64-bit bitmask covering the 16-bit lane `hw`. -/
def laneMask (hw : HwShift) : BitVec 64 :=
  (BitVec.setWidth 64 (0xFFFF#16)) <<< (16 * hw.val)

/-- Architectural value produced by `MOVZ Xd, #imm16, LSL #(16 * hw)`. -/
def movzVal (imm16 : BitVec 16) (hw : HwShift) : BitVec 64 :=
  placeChunk imm16 hw

/-- Architectural value produced by `MOVN Xd, #imm16, LSL #(16 * hw)`. -/
def movnVal (imm16 : BitVec 16) (hw : HwShift) : BitVec 64 :=
  ~~~(placeChunk imm16 hw)

/-- Architectural value produced by `MOVK Xd, #imm16, LSL #(16 * hw)` given prior value `cur`. -/
def movkVal (cur : BitVec 64) (imm16 : BitVec 16) (hw : HwShift) : BitVec 64 :=
  (cur &&& ~~~(laneMask hw)) ||| placeChunk imm16 hw

/-- Core AArch64 64-bit instruction subset modeled for immediate materialization and ALU lowering. -/
inductive A64Inst where
  | movz (rd : RegIdx) (imm16 : BitVec 16) (hw : HwShift)
  | movk (rd : RegIdx) (imm16 : BitVec 16) (hw : HwShift)
  | movn (rd : RegIdx) (imm16 : BitVec 16) (hw : HwShift)
  | addReg (rd rn rm : RegIdx)
  | subReg (rd rn rm : RegIdx)
  | mulReg (rd rn rm : RegIdx)
  | andReg (rd rn rm : RegIdx)
  | orrReg (rd rn rm : RegIdx)
  | eorReg (rd rn rm : RegIdx)
  | movReg (rd rm : RegIdx)
  | nop
  deriving DecidableEq, Repr

/-- Destination register written by an instruction, if any (`none` for `nop`). -/
def A64Inst.dstReg : A64Inst → Option RegIdx
  | .movz rd _ _ => some rd
  | .movk rd _ _ => some rd
  | .movn rd _ _ => some rd
  | .addReg rd _ _ => some rd
  | .subReg rd _ _ => some rd
  | .mulReg rd _ _ => some rd
  | .andReg rd _ _ => some rd
  | .orrReg rd _ _ => some rd
  | .eorReg rd _ _ => some rd
  | .movReg rd _ => some rd
  | .nop => none

/-- Single-instruction architectural execution on `RegFile`. -/
def execInst (inst : A64Inst) (rf : RegFile) : RegFile :=
  match inst with
  | .movz rd imm16 hw => writeReg rf rd (movzVal imm16 hw)
  | .movk rd imm16 hw => writeReg rf rd (movkVal (readReg rf rd) imm16 hw)
  | .movn rd imm16 hw => writeReg rf rd (movnVal imm16 hw)
  | .addReg rd rn rm => writeReg rf rd (readReg rf rn + readReg rf rm)
  | .subReg rd rn rm => writeReg rf rd (readReg rf rn - readReg rf rm)
  | .mulReg rd rn rm => writeReg rf rd (readReg rf rn * readReg rf rm)
  | .andReg rd rn rm => writeReg rf rd (readReg rf rn &&& readReg rf rm)
  | .orrReg rd rn rm => writeReg rf rd (readReg rf rn ||| readReg rf rm)
  | .eorReg rd rn rm => writeReg rf rd (readReg rf rn ^^^ readReg rf rm)
  | .movReg rd rm => writeReg rf rd (readReg rf rm)
  | .nop => rf

/-- Sequential execution of an AArch64 instruction list. -/
def execSeq : List A64Inst → RegFile → RegFile
  | [], rf => rf
  | i :: is, rf => execSeq is (execInst i rf)

@[simp] theorem execSeq_nil (rf : RegFile) : execSeq [] rf = rf := rfl

@[simp] theorem execSeq_cons (i : A64Inst) (is : List A64Inst) (rf : RegFile) :
    execSeq (i :: is) rf = execSeq is (execInst i rf) := rfl

theorem execSeq_append (xs ys : List A64Inst) (rf : RegFile) :
    execSeq (xs ++ ys) rf = execSeq ys (execSeq xs rf) := by
  induction xs generalizing rf with
  | nil => rfl
  | cons x xs ih => simp [execSeq, ih]

theorem readReg_xzr (rf : RegFile) : readReg rf xzr = 0#64 := by
  simp [readReg]

theorem readReg_writeReg_self (rf : RegFile) (r : RegIdx) (v : BitVec 64) (hr : r ≠ xzr) :
    readReg (writeReg rf r v) r = v := by
  have hbeq : (r == xzr) = false := beq_false_of_ne hr
  simp [readReg, writeReg, hbeq]

theorem readReg_writeReg_ne (rf : RegFile) (r r' : RegIdx) (v : BitVec 64) (hne : r' ≠ r) :
    readReg (writeReg rf r v) r' = readReg rf r' := by
  by_cases hrx : r = xzr
  · subst hrx
    simp [writeReg]
  · have hbeq1 : (r == xzr) = false := beq_false_of_ne hrx
    have hbeq2 : (r' == r) = false := beq_false_of_ne hne
    by_cases hr'x : r' = xzr
    · subst hr'x
      simp [readReg]
    · have hbeq3 : (r' == xzr) = false := beq_false_of_ne hr'x
      simp [readReg, writeReg, hbeq1, hbeq2, hbeq3]

theorem execInst_preserves_ne_dst (inst : A64Inst) (rf : RegFile) (r : RegIdx)
    (h : inst.dstReg ≠ some r) :
    readReg (execInst inst rf) r = readReg rf r := by
  cases inst with
  | nop => rfl
  | movz rd _ _ | movk rd _ _ | movn rd _ _
  | addReg rd _ _ | subReg rd _ _ | mulReg rd _ _
  | andReg rd _ _ | orrReg rd _ _ | eorReg rd _ _ | movReg rd _ =>
    have hne : r ≠ rd := by
      intro heq
      subst heq
      exact h rfl
    exact readReg_writeReg_ne rf rd r _ hne

theorem execSeq_preserves_xzr (seq : List A64Inst) (rf : RegFile) :
    readReg (execSeq seq rf) xzr = 0#64 :=
  readReg_xzr (execSeq seq rf)

/-!
## Part 2 — Full 64-Bit `MOVZ`/`MOVK`/`MOVN` Multi-Chunk Immediate Materialization
-/

/-- Zed compiler's adaptive 1-to-4 instruction 64-bit immediate materializer
    (exact formal model of `emit_mov_imm64` in `zed/backend/arm64_full/lower_ops.zed`).
    - When upper 48 bits are all ones (`c1 = c2 = c3 = 0xFFFF`, i.e., signed `[-65536, -1]`),
      emits a single `MOVN rd, (c0 ^^^ 0xFFFF), LSL #0`.
    - Otherwise emits `MOVZ rd, c0, LSL #0` followed by `MOVK` for each non-zero upper chunk. -/
def emitMovImm64 (rd : RegIdx) (w : BitVec 64) : List A64Inst :=
  if chunkAt w ⟨1, by decide⟩ == 0xFFFF#16
      && chunkAt w ⟨2, by decide⟩ == 0xFFFF#16
      && chunkAt w ⟨3, by decide⟩ == 0xFFFF#16 then
    [.movn rd (chunkAt w ⟨0, by decide⟩ ^^^ 0xFFFF#16) ⟨0, by decide⟩]
  else
    [.movz rd (chunkAt w ⟨0, by decide⟩) ⟨0, by decide⟩]
      ++ (if chunkAt w ⟨1, by decide⟩ != 0#16 then [.movk rd (chunkAt w ⟨1, by decide⟩) ⟨1, by decide⟩] else [])
      ++ (if chunkAt w ⟨2, by decide⟩ != 0#16 then [.movk rd (chunkAt w ⟨2, by decide⟩) ⟨2, by decide⟩] else [])
      ++ (if chunkAt w ⟨3, by decide⟩ != 0#16 then [.movk rd (chunkAt w ⟨3, by decide⟩) ⟨3, by decide⟩] else [])

/-- Materialize an arbitrary signed 64-bit `Int64` using `emitMovImm64`. -/
def emitMovImm64Int64 (rd : RegIdx) (v : Int64) : List A64Inst :=
  emitMovImm64 rd v.toBitVec

/-- Unconditional 4-instruction `MOVZ + 3×MOVK` materializer
    (exact formal model of `interval_set.zed` and `intrinsics.zed`). -/
def emitMovImm64Full4 (rd : RegIdx) (w : BitVec 64) : List A64Inst :=
  [ .movz rd (chunkAt w ⟨0, by decide⟩) ⟨0, by decide⟩
  , .movk rd (chunkAt w ⟨1, by decide⟩) ⟨1, by decide⟩
  , .movk rd (chunkAt w ⟨2, by decide⟩) ⟨2, by decide⟩
  , .movk rd (chunkAt w ⟨3, by decide⟩) ⟨3, by decide⟩
  ]

/-! ### Bit-level lane lemmas -/

private theorem bv_getLsbD_ge_false {n : Nat} (x : BitVec n) (i : Nat) (hge : n ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hge))

private theorem getLsbD_placeChunk (imm16 : BitVec 16) (hw : HwShift) (i : Nat) (hi : i < 64) :
    (placeChunk imm16 hw).getLsbD i =
      if 16 * hw.val ≤ i ∧ i < 16 * hw.val + 16 then imm16.getLsbD (i - 16 * hw.val) else false := by
  simp only [placeChunk, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i < 16 * hw.val
  · have hnot : ¬ (16 * hw.val ≤ i ∧ i < 16 * hw.val + 16) := by omega
    simp [h1, hnot]
  · by_cases h2 : i - 16 * hw.val < 16
    · have hin : 16 * hw.val ≤ i ∧ i < 16 * hw.val + 16 := by omega
      have hlt64 : i - 16 * hw.val < 64 := by omega
      simp [hi, h1, hin, hlt64]
    · have hnot : ¬ (16 * hw.val ≤ i ∧ i < 16 * hw.val + 16) := by omega
      have hge16 : 16 ≤ i - 16 * hw.val := by omega
      have hfalse : imm16.getLsbD (i - 16 * hw.val) = false := bv_getLsbD_ge_false imm16 _ hge16
      simp [hi, h1, hnot, hfalse]

private theorem getLsbD_laneMask (hw : HwShift) (i : Nat) (hi : i < 64) :
    (laneMask hw).getLsbD i = decide (16 * hw.val ≤ i ∧ i < 16 * hw.val + 16) := by
  unfold laneMask
  have h := getLsbD_placeChunk (0xFFFF#16) hw i hi
  unfold placeChunk at h
  rw [h]
  by_cases hin : 16 * hw.val ≤ i ∧ i < 16 * hw.val + 16
  · have hlt : i - 16 * hw.val < 16 := by omega
    have hff : (0xFFFF#16).getLsbD (i - 16 * hw.val) = true := by
      have : 0xFFFF#16 = BitVec.allOnes 16 := by decide
      rw [this, BitVec.getLsbD_allOnes]
      simp [hlt]
    simp [hin, hff]
  · simp [hin]

private theorem getLsbD_chunkAt (w : BitVec 64) (hw : HwShift) (k : Nat) (hk : k < 16) :
    (chunkAt w hw).getLsbD k = w.getLsbD (16 * hw.val + k) := by
  simp only [chunkAt, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have hcomm : 16 * hw.val + k = k + 16 * hw.val := by omega
  simp [hk, hcomm]

/-- Theorem 1: `MOVK` preserves every bit outside the targeted 16-bit lane `[16*hw, 16*hw+16)`. -/
theorem movkVal_preserves_other_lanes (cur : BitVec 64) (imm16 : BitVec 16) (hw : HwShift)
    (i : Nat) (hi : i < 64) (hout : ¬ (16 * hw.val ≤ i ∧ i < 16 * hw.val + 16)) :
    (movkVal cur imm16 hw).getLsbD i = cur.getLsbD i := by
  simp only [movkVal, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  rw [getLsbD_laneMask hw i hi, getLsbD_placeChunk imm16 hw i hi]
  simp [hout]

/-- Theorem 2: `MOVK` writes `imm16` verbatim into the targeted 16-bit lane `hw`. -/
theorem movkVal_sets_target_lane (cur : BitVec 64) (imm16 : BitVec 16) (hw : HwShift) :
    chunkAt (movkVal cur imm16 hw) hw = imm16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_chunkAt _ hw k hk]
  have hi : 16 * hw.val + k < 64 := by have := hw.isLt; omega
  have hin : 16 * hw.val ≤ 16 * hw.val + k ∧ 16 * hw.val + k < 16 * hw.val + 16 := by omega
  simp only [movkVal, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  rw [getLsbD_laneMask hw _ hi, getLsbD_placeChunk imm16 hw _ hi]
  simp [hin]

/-- Theorem 3: Single-instruction `MOVN rd, (c0 ^^^ 0xFFFF), LSL #0` reconstructs any 64-bit word
    whose upper three 16-bit chunks are all `0xFFFF` (signed `[-65536, -1]`). -/
theorem movnVal_reconstructs_small_neg (w : BitVec 64)
    (h1 : chunkAt w ⟨1, by decide⟩ = 0xFFFF#16)
    (h2 : chunkAt w ⟨2, by decide⟩ = 0xFFFF#16)
    (h3 : chunkAt w ⟨3, by decide⟩ = 0xFFFF#16) :
    movnVal (chunkAt w ⟨0, by decide⟩ ^^^ 0xFFFF#16) ⟨0, by decide⟩ = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [movnVal, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  rw [getLsbD_placeChunk _ ⟨0, by decide⟩ i hi]
  by_cases hlt16 : i < 16
  · have hin : 16 * 0 ≤ i ∧ i < 16 * 0 + 16 := by omega
    simp only [hin, and_self, ↓reduceIte, Nat.mul_zero, Nat.sub_zero, BitVec.getLsbD_xor]
    rw [getLsbD_chunkAt w ⟨0, by decide⟩ i hlt16]
    have hff : (0xFFFF#16).getLsbD i = true := by
      have : 0xFFFF#16 = BitVec.allOnes 16 := by decide
      rw [this, BitVec.getLsbD_allOnes]
      simp [hlt16]
    simp [hff]
  · have hout : ¬ (16 * 0 ≤ i ∧ i < 16 * 0 + 16) := by omega
    simp only [hout, ↓reduceIte, Bool.not_false]
    have hffAll : ∀ k, k < 16 → (0xFFFF#16).getLsbD k = true := by
      intro k hk
      have : 0xFFFF#16 = BitVec.allOnes 16 := by decide
      rw [this, BitVec.getLsbD_allOnes]
      simp [hk]
    by_cases hlt32 : i < 32
    · have hk : i - 16 < 16 := by omega
      have hbit := congrArg (fun bv => bv.getLsbD (i - 16)) h1
      rw [getLsbD_chunkAt w ⟨1, by decide⟩ (i - 16) hk, hffAll (i - 16) hk] at hbit
      have heq : 16 * 1 + (i - 16) = i := by omega
      rw [heq] at hbit
      exact hbit.symm
    · by_cases hlt48 : i < 48
      · have hk : i - 32 < 16 := by omega
        have hbit := congrArg (fun bv => bv.getLsbD (i - 32)) h2
        rw [getLsbD_chunkAt w ⟨2, by decide⟩ (i - 32) hk, hffAll (i - 32) hk] at hbit
        have heq : 16 * 2 + (i - 32) = i := by omega
        rw [heq] at hbit
        exact hbit.symm
      · have hk : i - 48 < 16 := by omega
        have hbit := congrArg (fun bv => bv.getLsbD (i - 48)) h3
        rw [getLsbD_chunkAt w ⟨3, by decide⟩ (i - 48) hk, hffAll (i - 48) hk] at hbit
        have heq : 16 * 3 + (i - 48) = i := by omega
        rw [heq] at hbit
        exact hbit.symm

/-- Helper: `MOVK` with `0#16` on a word whose lane `hw` is already zero is a no-op. -/
private theorem movkVal_zero_of_zero_lane (cur : BitVec 64) (hw : HwShift)
    (hzero : ∀ i, i < 64 → 16 * hw.val ≤ i → i < 16 * hw.val + 16 → cur.getLsbD i = false) :
    movkVal cur 0#16 hw = cur := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hin : 16 * hw.val ≤ i ∧ i < 16 * hw.val + 16
  · simp only [movkVal, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
    rw [getLsbD_laneMask hw i hi, getLsbD_placeChunk 0#16 hw i hi]
    simp [hin, hzero i hi hin.1 hin.2]
  · exact movkVal_preserves_other_lanes cur 0#16 hw i hi hin

/-- Theorem 4: Full 4-lane `MOVZ` + `3×MOVK` value chain reconstructs any `w : BitVec 64` bit-for-bit. -/
theorem movz_movk_chain_reconstructs (w : BitVec 64) :
    movkVal
      (movkVal
        (movkVal
          (movzVal (chunkAt w ⟨0, by decide⟩) ⟨0, by decide⟩)
          (chunkAt w ⟨1, by decide⟩) ⟨1, by decide⟩)
        (chunkAt w ⟨2, by decide⟩) ⟨2, by decide⟩)
      (chunkAt w ⟨3, by decide⟩) ⟨3, by decide⟩ = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let v0 := movzVal (chunkAt w ⟨0, by decide⟩) ⟨0, by decide⟩
  let v1 := movkVal v0 (chunkAt w ⟨1, by decide⟩) ⟨1, by decide⟩
  let v2 := movkVal v1 (chunkAt w ⟨2, by decide⟩) ⟨2, by decide⟩
  change (movkVal v2 (chunkAt w ⟨3, by decide⟩) ⟨3, by decide⟩).getLsbD i = w.getLsbD i
  by_cases h0 : i < 16
  · rw [movkVal_preserves_other_lanes v2 _ ⟨3, by decide⟩ i hi (by show ¬ (16 * 3 ≤ i ∧ i < 16 * 3 + 16); omega)]
    rw [movkVal_preserves_other_lanes v1 _ ⟨2, by decide⟩ i hi (by show ¬ (16 * 2 ≤ i ∧ i < 16 * 2 + 16); omega)]
    rw [movkVal_preserves_other_lanes v0 _ ⟨1, by decide⟩ i hi (by show ¬ (16 * 1 ≤ i ∧ i < 16 * 1 + 16); omega)]
    simp only [v0, movzVal]
    rw [getLsbD_placeChunk _ ⟨0, by decide⟩ i hi]
    have hin : 16 * 0 ≤ i ∧ i < 16 * 0 + 16 := by omega
    simp only [hin, and_self, ↓reduceIte, Nat.mul_zero, Nat.sub_zero]
    rw [getLsbD_chunkAt w ⟨0, by decide⟩ i h0]
    simp
  · by_cases h1 : i < 32
    · rw [movkVal_preserves_other_lanes v2 _ ⟨3, by decide⟩ i hi (by show ¬ (16 * 3 ≤ i ∧ i < 16 * 3 + 16); omega)]
      rw [movkVal_preserves_other_lanes v1 _ ⟨2, by decide⟩ i hi (by show ¬ (16 * 2 ≤ i ∧ i < 16 * 2 + 16); omega)]
      have hk : i - 16 < 16 := by omega
      have hset := congrArg (fun bv => bv.getLsbD (i - 16))
        (movkVal_sets_target_lane v0 (chunkAt w ⟨1, by decide⟩) ⟨1, by decide⟩)
      rw [getLsbD_chunkAt _ ⟨1, by decide⟩ (i - 16) hk,
          getLsbD_chunkAt w ⟨1, by decide⟩ (i - 16) hk] at hset
      have heq : 16 * 1 + (i - 16) = i := by omega
      rw [heq] at hset
      exact hset
    · by_cases h2 : i < 48
      · rw [movkVal_preserves_other_lanes v2 _ ⟨3, by decide⟩ i hi (by show ¬ (16 * 3 ≤ i ∧ i < 16 * 3 + 16); omega)]
        have hk : i - 32 < 16 := by omega
        have hset := congrArg (fun bv => bv.getLsbD (i - 32))
          (movkVal_sets_target_lane v1 (chunkAt w ⟨2, by decide⟩) ⟨2, by decide⟩)
        rw [getLsbD_chunkAt _ ⟨2, by decide⟩ (i - 32) hk,
            getLsbD_chunkAt w ⟨2, by decide⟩ (i - 32) hk] at hset
        have heq : 16 * 2 + (i - 32) = i := by omega
        rw [heq] at hset
        exact hset
      · have hk : i - 48 < 16 := by omega
        have hset := congrArg (fun bv => bv.getLsbD (i - 48))
          (movkVal_sets_target_lane v2 (chunkAt w ⟨3, by decide⟩) ⟨3, by decide⟩)
        rw [getLsbD_chunkAt _ ⟨3, by decide⟩ (i - 48) hk,
            getLsbD_chunkAt w ⟨3, by decide⟩ (i - 48) hk] at hset
        have heq : 16 * 3 + (i - 48) = i := by omega
        rw [heq] at hset
        exact hset

/-- Helper: executing an optional `MOVK` instruction on `rd ≠ xzr`. -/
private theorem exec_opt_movk (rd : RegIdx) (hrd : rd ≠ xzr) (c : BitVec 16) (hw : HwShift)
    (rf : RegFile)
    (hzero : ∀ i, i < 64 → 16 * hw.val ≤ i → i < 16 * hw.val + 16 → (readReg rf rd).getLsbD i = false) :
    readReg (execSeq (if c != 0#16 then [.movk rd c hw] else []) rf) rd =
      movkVal (readReg rf rd) c hw := by
  by_cases hc : c = 0#16
  · subst hc
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, execSeq_nil]
    exact (movkVal_zero_of_zero_lane (readReg rf rd) hw hzero).symm
  · have hbne : (c != 0#16) = true := bne_iff_ne.mpr hc
    simp only [hbne, ↓reduceIte, execSeq_cons, execSeq_nil, execInst]
    exact readReg_writeReg_self rf rd _ hrd

/-- Theorem 5: Exact bit-for-bit reconstruction for arbitrary `BitVec 64` by `emitMovImm64`. -/
theorem emitMovImm64_sound_bitvec (rd : RegIdx) (hrd : rd ≠ xzr) (w : BitVec 64) (rf : RegFile) :
    readReg (execSeq (emitMovImm64 rd w) rf) rd = w := by
  unfold emitMovImm64
  by_cases hneg : (chunkAt w ⟨1, by decide⟩ == 0xFFFF#16
      && chunkAt w ⟨2, by decide⟩ == 0xFFFF#16
      && chunkAt w ⟨3, by decide⟩ == 0xFFFF#16) = true
  · simp only [hneg, ↓reduceIte, execSeq_cons, execSeq_nil, execInst]
    rw [readReg_writeReg_self rf rd _ hrd]
    simp only [Bool.and_eq_true, beq_iff_eq] at hneg
    exact movnVal_reconstructs_small_neg w hneg.1.1 hneg.1.2 hneg.2
  · have hneg' : (chunkAt w ⟨1, by decide⟩ == 0xFFFF#16
        && chunkAt w ⟨2, by decide⟩ == 0xFFFF#16
        && chunkAt w ⟨3, by decide⟩ == 0xFFFF#16) = false :=
      Bool.eq_false_iff.mpr hneg
    simp only [hneg', Bool.false_eq_true, ↓reduceIte, execSeq_append, execSeq_cons, execSeq_nil]
    have hrf0 : readReg (execInst (.movz rd (chunkAt w ⟨0, by decide⟩) ⟨0, by decide⟩) rf) rd =
        movzVal (chunkAt w ⟨0, by decide⟩) ⟨0, by decide⟩ :=
      readReg_writeReg_self rf rd _ hrd
    have hrf1 : readReg
        (execSeq (if chunkAt w ⟨1, by decide⟩ != 0#16 then [.movk rd (chunkAt w ⟨1, by decide⟩) ⟨1, by decide⟩] else [])
          (execInst (.movz rd (chunkAt w ⟨0, by decide⟩) ⟨0, by decide⟩) rf)) rd =
        movkVal (movzVal (chunkAt w ⟨0, by decide⟩) ⟨0, by decide⟩) (chunkAt w ⟨1, by decide⟩) ⟨1, by decide⟩ := by
      have h := exec_opt_movk rd hrd (chunkAt w ⟨1, by decide⟩) ⟨1, by decide⟩
        (execInst (.movz rd (chunkAt w ⟨0, by decide⟩) ⟨0, by decide⟩) rf) (by
          intro i hi hlo _
          rw [hrf0]
          simp only [movzVal]
          rw [getLsbD_placeChunk _ ⟨0, by decide⟩ i hi]
          have hlo' : 16 * 1 ≤ i := hlo
          have hnotlt : ¬ (i < 16) := by omega
          simp [hnotlt])
      rw [hrf0] at h
      exact h
    have hrf2 : readReg
        (execSeq (if chunkAt w ⟨2, by decide⟩ != 0#16 then [.movk rd (chunkAt w ⟨2, by decide⟩) ⟨2, by decide⟩] else [])
          (execSeq (if chunkAt w ⟨1, by decide⟩ != 0#16 then [.movk rd (chunkAt w ⟨1, by decide⟩) ⟨1, by decide⟩] else [])
            (execInst (.movz rd (chunkAt w ⟨0, by decide⟩) ⟨0, by decide⟩) rf))) rd =
        movkVal (movkVal (movzVal (chunkAt w ⟨0, by decide⟩) ⟨0, by decide⟩)
          (chunkAt w ⟨1, by decide⟩) ⟨1, by decide⟩) (chunkAt w ⟨2, by decide⟩) ⟨2, by decide⟩ := by
      have h := exec_opt_movk rd hrd (chunkAt w ⟨2, by decide⟩) ⟨2, by decide⟩ _ (by
        intro i hi hlo _
        rw [hrf1]
        have hlo' : 16 * 2 ≤ i := hlo
        rw [movkVal_preserves_other_lanes _ _ ⟨1, by decide⟩ i hi (by show ¬ (16 * 1 ≤ i ∧ i < 16 * 1 + 16); omega)]
        simp only [movzVal]
        rw [getLsbD_placeChunk _ ⟨0, by decide⟩ i hi]
        have hnotlt : ¬ (i < 16) := by omega
        simp [hnotlt])
      rw [hrf1] at h
      exact h
    have hrf3 := exec_opt_movk rd hrd (chunkAt w ⟨3, by decide⟩) ⟨3, by decide⟩
      (execSeq (if chunkAt w ⟨2, by decide⟩ != 0#16 then [.movk rd (chunkAt w ⟨2, by decide⟩) ⟨2, by decide⟩] else [])
        (execSeq (if chunkAt w ⟨1, by decide⟩ != 0#16 then [.movk rd (chunkAt w ⟨1, by decide⟩) ⟨1, by decide⟩] else [])
          (execInst (.movz rd (chunkAt w ⟨0, by decide⟩) ⟨0, by decide⟩) rf))) (by
        intro i hi hlo _
        rw [hrf2]
        have hlo' : 16 * 3 ≤ i := hlo
        rw [movkVal_preserves_other_lanes _ _ ⟨2, by decide⟩ i hi (by show ¬ (16 * 2 ≤ i ∧ i < 16 * 2 + 16); omega)]
        rw [movkVal_preserves_other_lanes _ _ ⟨1, by decide⟩ i hi (by show ¬ (16 * 1 ≤ i ∧ i < 16 * 1 + 16); omega)]
        simp only [movzVal]
        rw [getLsbD_placeChunk _ ⟨0, by decide⟩ i hi]
        have hnotlt : ¬ (i < 16) := by omega
        simp [hnotlt])
    rw [hrf2] at hrf3
    rw [hrf3]
    exact movz_movk_chain_reconstructs w

/-- Theorem 6: Exact bit-for-bit reconstruction for arbitrary signed `Int64`. -/
theorem emitMovImm64_sound_int64 (rd : RegIdx) (hrd : rd ≠ xzr) (v : Int64) (rf : RegFile) :
    Int64.ofBitVec (readReg (execSeq (emitMovImm64Int64 rd v) rf) rd) = v := by
  unfold emitMovImm64Int64
  rw [emitMovImm64_sound_bitvec rd hrd v.toBitVec rf]
  exact Int64.ofBitVec_toBitVec v

/-- Theorem 7: Unconditional 4-instruction `MOVZ + 3×MOVK` materializer is bit-for-bit exact. -/
theorem emitMovImm64Full4_sound (rd : RegIdx) (hrd : rd ≠ xzr) (w : BitVec 64) (rf : RegFile) :
    readReg (execSeq (emitMovImm64Full4 rd w) rf) rd = w := by
  simp only [emitMovImm64Full4, execSeq_cons, execSeq_nil, execInst]
  rw [readReg_writeReg_self _ rd _ hrd]
  rw [readReg_writeReg_self _ rd _ hrd]
  rw [readReg_writeReg_self _ rd _ hrd]
  rw [readReg_writeReg_self _ rd _ hrd]
  exact movz_movk_chain_reconstructs w

/-- Theorem 8: Instruction count bound — `emitMovImm64` always emits between 1 and 4 instructions. -/
theorem emitMovImm64_length_bounds (rd : RegIdx) (w : BitVec 64) :
    1 ≤ (emitMovImm64 rd w).length ∧ (emitMovImm64 rd w).length ≤ 4 := by
  unfold emitMovImm64
  by_cases hneg : (chunkAt w ⟨1, by decide⟩ == 0xFFFF#16
      && chunkAt w ⟨2, by decide⟩ == 0xFFFF#16
      && chunkAt w ⟨3, by decide⟩ == 0xFFFF#16) = true
  · simp only [hneg, ↓reduceIte, List.length_singleton]
    omega
  · have hneg' : (chunkAt w ⟨1, by decide⟩ == 0xFFFF#16
        && chunkAt w ⟨2, by decide⟩ == 0xFFFF#16
        && chunkAt w ⟨3, by decide⟩ == 0xFFFF#16) = false :=
      Bool.eq_false_iff.mpr hneg
    simp only [hneg', Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
    have h1 : (if chunkAt w ⟨1, by decide⟩ != 0#16 then [A64Inst.movk rd (chunkAt w ⟨1, by decide⟩) ⟨1, by decide⟩] else []).length ≤ 1 := by
      split <;> simp
    have h2 : (if chunkAt w ⟨2, by decide⟩ != 0#16 then [A64Inst.movk rd (chunkAt w ⟨2, by decide⟩) ⟨2, by decide⟩] else []).length ≤ 1 := by
      split <;> simp
    have h3 : (if chunkAt w ⟨3, by decide⟩ != 0#16 then [A64Inst.movk rd (chunkAt w ⟨3, by decide⟩) ⟨3, by decide⟩] else []).length ≤ 1 := by
      split <;> simp
    omega

/-- Theorem 9: Exact reconstruction and 1-instruction `MOVN` witness for `-1 : Int64`. -/
theorem emitMovImm64_neg1_exact (rd : RegIdx) (hrd : rd ≠ xzr) (rf : RegFile) :
    emitMovImm64Int64 rd (-1 : Int64) = [.movn rd 0#16 ⟨0, by decide⟩] ∧
    Int64.ofBitVec (readReg (execSeq (emitMovImm64Int64 rd (-1 : Int64)) rf) rd) = (-1 : Int64) := by
  refine ⟨?_, emitMovImm64_sound_int64 rd hrd (-1 : Int64) rf⟩
  unfold emitMovImm64Int64 emitMovImm64
  have hc0 : chunkAt (-1 : Int64).toBitVec ⟨0, by decide⟩ = 0xFFFF#16 := by decide
  have hc1 : chunkAt (-1 : Int64).toBitVec ⟨1, by decide⟩ = 0xFFFF#16 := by decide
  have hc2 : chunkAt (-1 : Int64).toBitVec ⟨2, by decide⟩ = 0xFFFF#16 := by decide
  have hc3 : chunkAt (-1 : Int64).toBitVec ⟨3, by decide⟩ = 0xFFFF#16 := by decide
  rw [hc0, hc1, hc2, hc3]
  rfl

/-- Theorem 10: Exact reconstruction and 2-instruction `MOVZ + MOVK` witness for `65536 : Int64`. -/
theorem emitMovImm64_65536_exact (rd : RegIdx) (hrd : rd ≠ xzr) (rf : RegFile) :
    emitMovImm64Int64 rd (65536 : Int64) =
      [.movz rd 0#16 ⟨0, by decide⟩, .movk rd 1#16 ⟨1, by decide⟩] ∧
    Int64.ofBitVec (readReg (execSeq (emitMovImm64Int64 rd (65536 : Int64)) rf) rd) = (65536 : Int64) := by
  refine ⟨?_, emitMovImm64_sound_int64 rd hrd (65536 : Int64) rf⟩
  unfold emitMovImm64Int64 emitMovImm64
  have hc0 : chunkAt (65536 : Int64).toBitVec ⟨0, by decide⟩ = 0#16 := by decide
  have hc1 : chunkAt (65536 : Int64).toBitVec ⟨1, by decide⟩ = 1#16 := by decide
  have hc2 : chunkAt (65536 : Int64).toBitVec ⟨2, by decide⟩ = 0#16 := by decide
  have hc3 : chunkAt (65536 : Int64).toBitVec ⟨3, by decide⟩ = 0#16 := by decide
  rw [hc0, hc1, hc2, hc3]
  rfl

/-- Theorem 11: Exact reconstruction for 64-bit boundary constants: `0`, `65535`, `-65536`,
    `-65537`, `Int64.minValue` (`-2^63`), and `Int64.maxValue` (`2^63 - 1`). -/
theorem emitMovImm64_boundary_values_exact (rd : RegIdx) (hrd : rd ≠ xzr) (rf : RegFile) :
    Int64.ofBitVec (readReg (execSeq (emitMovImm64Int64 rd 0) rf) rd) = 0 ∧
    Int64.ofBitVec (readReg (execSeq (emitMovImm64Int64 rd 65535) rf) rd) = 65535 ∧
    Int64.ofBitVec (readReg (execSeq (emitMovImm64Int64 rd (-65536)) rf) rd) = -65536 ∧
    Int64.ofBitVec (readReg (execSeq (emitMovImm64Int64 rd (-65537)) rf) rd) = -65537 ∧
    Int64.ofBitVec (readReg (execSeq (emitMovImm64Int64 rd Int64.minValue) rf) rd) = Int64.minValue ∧
    Int64.ofBitVec (readReg (execSeq (emitMovImm64Int64 rd Int64.maxValue) rf) rd) = Int64.maxValue := by
  exact ⟨ emitMovImm64_sound_int64 rd hrd 0 rf
        , emitMovImm64_sound_int64 rd hrd 65535 rf
        , emitMovImm64_sound_int64 rd hrd (-65536) rf
        , emitMovImm64_sound_int64 rd hrd (-65537) rf
        , emitMovImm64_sound_int64 rd hrd Int64.minValue rf
        , emitMovImm64_sound_int64 rd hrd Int64.maxValue rf ⟩

/-!
## Part 3 — Exact 32-Bit AArch64 `MOVZ`/`MOVK`/`MOVN` Encoding & Decoding Bijectivity
-/

/-- Pack a 64-bit AArch64 move-wide instruction word:
    - `[31]` = `sf = 1`
    - `[30:29]` = `opc` (`0` = `MOVN`, `2` = `MOVZ`, `3` = `MOVK`; `1` is reserved)
    - `[28:23]` = `0b100101` (`37`)
    - `[22:21]` = `hw` (`0..3`)
    - `[20:5]` = `imm16`
    - `[4:0]` = `rd` -/
def packMovWideWord (opc : BitVec 2) (hw : HwShift) (imm16 : BitVec 16) (rd : RegIdx) : BitVec 32 :=
  (BitVec.setWidth 32 (1#1) <<< 31)
    ||| (BitVec.setWidth 32 opc <<< 29)
    ||| (BitVec.setWidth 32 (37#6) <<< 23)
    ||| (BitVec.setWidth 32 (BitVec.ofNat 2 hw.val) <<< 21)
    ||| (BitVec.setWidth 32 imm16 <<< 5)
    ||| (BitVec.setWidth 32 (BitVec.ofNat 5 rd.val))

/-- Encode a `MOVZ`/`MOVK`/`MOVN` instruction into its exact 32-bit AArch64 machine word;
    returns `none` for non-move-wide instructions. -/
def encodeMovWide : A64Inst → Option (BitVec 32)
  | .movn rd imm16 hw => some (packMovWideWord 0#2 hw imm16 rd)
  | .movz rd imm16 hw => some (packMovWideWord 2#2 hw imm16 rd)
  | .movk rd imm16 hw => some (packMovWideWord 3#2 hw imm16 rd)
  | _ => none

/-- Helper decoding a move-wide instruction from already-extracted bitfields. -/
def decodeMovWideFields (sf : BitVec 1) (opc : BitVec 2) (fixed : BitVec 6)
    (hwBv : BitVec 2) (imm16 : BitVec 16) (rdBv : BitVec 5) : Option A64Inst :=
  if sf != 1#1 || fixed != 37#6 || opc == 1#2 then
    none
  else
    let hw : HwShift := ⟨hwBv.toNat, hwBv.isLt⟩
    let rd : RegIdx := ⟨rdBv.toNat, rdBv.isLt⟩
    if opc == 0#2 then some (.movn rd imm16 hw)
    else if opc == 2#2 then some (.movz rd imm16 hw)
    else some (.movk rd imm16 hw)

/-- Fail-closed 32-bit AArch64 move-wide decoder (exact model of `decode.zed`):
    rejects `sf ≠ 1`, fixed field `≠ 0b100101`, and reserved `opc = 1`. -/
def decodeMovWide (w : BitVec 32) : Option A64Inst :=
  decodeMovWideFields
    (BitVec.setWidth 1 (w >>> 31))
    (BitVec.setWidth 2 (w >>> 29))
    (BitVec.setWidth 6 (w >>> 23))
    (BitVec.setWidth 2 (w >>> 21))
    (BitVec.setWidth 16 (w >>> 5))
    (BitVec.setWidth 5 w)

/-- Bit extraction lemma for `packMovWideWord` at bit position `k < 32`. -/
private theorem getLsbD_packMovWideWord (opc : BitVec 2) (hw : HwShift) (imm16 : BitVec 16)
    (rd : RegIdx) (k : Nat) (hk : k < 32) :
    (packMovWideWord opc hw imm16 rd).getLsbD k =
      ((k == 31)
        || (decide (29 ≤ k ∧ k < 31) && opc.getLsbD (k - 29))
        || (decide (23 ≤ k ∧ k < 29) && (37#6).getLsbD (k - 23))
        || (decide (21 ≤ k ∧ k < 23) && (BitVec.ofNat 2 hw.val).getLsbD (k - 21))
        || (decide (5 ≤ k ∧ k < 21) && imm16.getLsbD (k - 5))
        || (decide (k < 5) && (BitVec.ofNat 5 rd.val).getLsbD k)) := by
  have hbit : ∀ {n : Nat} (x : BitVec n) (sh : Nat),
      ((BitVec.setWidth 32 x) <<< sh).getLsbD k =
        (decide (sh ≤ k ∧ k < sh + n) && x.getLsbD (k - sh)) := by
    intro n x sh
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h1 : k < sh
    · have hnot : ¬ (sh ≤ k ∧ k < sh + n) := by omega
      simp [h1, hnot]
    · by_cases h2 : k - sh < n
      · have hin : sh ≤ k ∧ k < sh + n := by omega
        have hlt32 : k - sh < 32 := by omega
        simp [hk, h1, hin, hlt32]
      · have hnot : ¬ (sh ≤ k ∧ k < sh + n) := by omega
        have hge : n ≤ k - sh := by omega
        have hfalse : x.getLsbD (k - sh) = false := bv_getLsbD_ge_false x _ hge
        simp [hk, h1, hnot, hfalse]
  simp only [packMovWideWord, BitVec.getLsbD_or]
  rw [hbit (1#1) 31, hbit opc 29, hbit (37#6) 23, hbit (BitVec.ofNat 2 hw.val) 21, hbit imm16 5]
  have hrd : (BitVec.setWidth 32 (BitVec.ofNat 5 rd.val)).getLsbD k =
      (decide (k < 5) && (BitVec.ofNat 5 rd.val).getLsbD k) := by
    simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    by_cases h5 : k < 5
    · simp [h5]
    · have hge : 5 ≤ k := by omega
      have hlt : rd.val < 2 ^ k := Nat.lt_of_lt_of_le rd.isLt (Nat.pow_le_pow_right (by decide : 2 > 0) hge)
      have hfalse : rd.val.testBit k = false := Nat.testBit_lt_two_pow hlt
      simp [h5, hfalse]
  rw [hrd]
  have h31 : (decide (31 ≤ k ∧ k < 31 + 1) && (1#1).getLsbD (k - 31)) = (k == 31) := by
    by_cases heq : k = 31
    · subst heq; decide
    · have hnot : ¬ (31 ≤ k ∧ k < 31 + 1) := by omega
      have hbeq : (k == 31) = false := beq_false_of_ne heq
      simp [hnot, hbeq]
  rw [h31]

private theorem unpack_sf (opc : BitVec 2) (hw : HwShift) (imm16 : BitVec 16) (rd : RegIdx) :
    BitVec.setWidth 1 (packMovWideWord opc hw imm16 rd >>> 31) = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  rw [getLsbD_packMovWideWord opc hw imm16 rd 31 (by omega)]
  simp

private theorem unpack_opc (opc : BitVec 2) (hw : HwShift) (imm16 : BitVec 16) (rd : RegIdx) :
    BitVec.setWidth 2 (packMovWideWord opc hw imm16 rd >>> 29) = opc := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  rw [getLsbD_packMovWideWord opc hw imm16 rd (29 + i) (by omega)]
  have hne31 : (29 + i == 31) = false := beq_false_of_ne (by omega)
  have h29 : 29 ≤ 29 + i ∧ 29 + i < 31 := by omega
  have hsub : 29 + i - 29 = i := by omega
  have h23 : ¬ (23 ≤ 29 + i ∧ 29 + i < 29) := by omega
  have h21 : ¬ (21 ≤ 29 + i ∧ 29 + i < 23) := by omega
  have h5 : ¬ (5 ≤ 29 + i ∧ 29 + i < 21) := by omega
  have h0 : ¬ (29 + i < 5) := by omega
  simp [hne31, h29, hsub, h23, h21, h5, h0]

private theorem unpack_fixed (opc : BitVec 2) (hw : HwShift) (imm16 : BitVec 16) (rd : RegIdx) :
    BitVec.setWidth 6 (packMovWideWord opc hw imm16 rd >>> 23) = 37#6 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  rw [getLsbD_packMovWideWord opc hw imm16 rd (23 + i) (by omega)]
  have hne31 : (23 + i == 31) = false := beq_false_of_ne (by omega)
  have h29 : ¬ (29 ≤ 23 + i ∧ 23 + i < 31) := by omega
  have h23 : 23 ≤ 23 + i ∧ 23 + i < 29 := by omega
  have hsub : 23 + i - 23 = i := by omega
  have h21 : ¬ (21 ≤ 23 + i ∧ 23 + i < 23) := by omega
  have h5 : ¬ (5 ≤ 23 + i ∧ 23 + i < 21) := by omega
  have h0 : ¬ (23 + i < 5) := by omega
  simp [hne31, h29, h23, hsub, h21, h5, h0]

private theorem unpack_hw (opc : BitVec 2) (hw : HwShift) (imm16 : BitVec 16) (rd : RegIdx) :
    BitVec.setWidth 2 (packMovWideWord opc hw imm16 rd >>> 21) = BitVec.ofNat 2 hw.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  rw [getLsbD_packMovWideWord opc hw imm16 rd (21 + i) (by omega)]
  have hne31 : (21 + i == 31) = false := beq_false_of_ne (by omega)
  have h29 : ¬ (29 ≤ 21 + i ∧ 21 + i < 31) := by omega
  have h23 : ¬ (23 ≤ 21 + i ∧ 21 + i < 29) := by omega
  have h21 : 21 ≤ 21 + i ∧ 21 + i < 23 := by omega
  have hsub : 21 + i - 21 = i := by omega
  have h5 : ¬ (5 ≤ 21 + i ∧ 21 + i < 21) := by omega
  have h0 : ¬ (21 + i < 5) := by omega
  simp [hne31, h29, h23, h21, hsub, h5, h0]

private theorem unpack_imm16 (opc : BitVec 2) (hw : HwShift) (imm16 : BitVec 16) (rd : RegIdx) :
    BitVec.setWidth 16 (packMovWideWord opc hw imm16 rd >>> 5) = imm16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  rw [getLsbD_packMovWideWord opc hw imm16 rd (5 + i) (by omega)]
  have hne31 : (5 + i == 31) = false := beq_false_of_ne (by omega)
  have h29 : ¬ (29 ≤ 5 + i ∧ 5 + i < 31) := by omega
  have h23 : ¬ (23 ≤ 5 + i ∧ 5 + i < 29) := by omega
  have h21 : ¬ (21 ≤ 5 + i ∧ 5 + i < 23) := by omega
  have h5 : 5 ≤ 5 + i ∧ 5 + i < 21 := by omega
  have hsub : 5 + i - 5 = i := by omega
  have h0 : ¬ (5 + i < 5) := by omega
  simp [hne31, h29, h23, h21, h5, hsub, h0]

private theorem unpack_rd (opc : BitVec 2) (hw : HwShift) (imm16 : BitVec 16) (rd : RegIdx) :
    BitVec.setWidth 5 (packMovWideWord opc hw imm16 rd) = BitVec.ofNat 5 rd.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [getLsbD_packMovWideWord opc hw imm16 rd i (by omega)]
  have hne31 : (i == 31) = false := beq_false_of_ne (by omega)
  have h29 : ¬ (29 ≤ i ∧ i < 31) := by omega
  have h23 : ¬ (23 ≤ i ∧ i < 29) := by omega
  have h21 : ¬ (21 ≤ i ∧ i < 23) := by omega
  have h5 : ¬ (5 ≤ i ∧ i < 21) := by omega
  simp [hne31, h29, h23, h21, h5, hi]

private theorem fin_of_bv2_eq (hw : HwShift) :
    (⟨(BitVec.ofNat 2 hw.val).toNat, (BitVec.ofNat 2 hw.val).isLt⟩ : HwShift) = hw := by
  apply Fin.ext
  simp

private theorem fin_of_bv5_eq (rd : RegIdx) :
    (⟨(BitVec.ofNat 5 rd.val).toNat, (BitVec.ofNat 5 rd.val).isLt⟩ : RegIdx) = rd := by
  apply Fin.ext
  simp

private theorem decodeMovWide_of_fields (w : BitVec 32) (opc : BitVec 2) (hw : HwShift)
    (imm16 : BitVec 16) (rd : RegIdx)
    (hsf : BitVec.setWidth 1 (w >>> 31) = 1#1)
    (hopc : BitVec.setWidth 2 (w >>> 29) = opc)
    (hfix : BitVec.setWidth 6 (w >>> 23) = 37#6)
    (hhw : BitVec.setWidth 2 (w >>> 21) = BitVec.ofNat 2 hw.val)
    (himm : BitVec.setWidth 16 (w >>> 5) = imm16)
    (hrd : BitVec.setWidth 5 w = BitVec.ofNat 5 rd.val) :
    decodeMovWide w =
      if opc == 1#2 then none
      else if opc == 0#2 then some (.movn rd imm16 hw)
      else if opc == 2#2 then some (.movz rd imm16 hw)
      else some (.movk rd imm16 hw) := by
  unfold decodeMovWide
  rw [hsf, hopc, hfix, hhw, himm, hrd]
  unfold decodeMovWideFields
  dsimp only
  rw [fin_of_bv2_eq hw, fin_of_bv5_eq rd]
  simp

/-- Theorem 12: Exact encode/decode round-trip bijectivity for `MOVZ`. -/
theorem decodeMovWide_encodeMovWide_movz (rd : RegIdx) (imm16 : BitVec 16) (hw : HwShift) :
    decodeMovWide (packMovWideWord 2#2 hw imm16 rd) = some (.movz rd imm16 hw) := by
  rw [decodeMovWide_of_fields _ 2#2 hw imm16 rd
    (unpack_sf _ _ _ _) (unpack_opc _ _ _ _) (unpack_fixed _ _ _ _)
    (unpack_hw _ _ _ _) (unpack_imm16 _ _ _ _) (unpack_rd _ _ _ _)]
  rfl

/-- Theorem 13: Exact encode/decode round-trip bijectivity for `MOVK`. -/
theorem decodeMovWide_encodeMovWide_movk (rd : RegIdx) (imm16 : BitVec 16) (hw : HwShift) :
    decodeMovWide (packMovWideWord 3#2 hw imm16 rd) = some (.movk rd imm16 hw) := by
  rw [decodeMovWide_of_fields _ 3#2 hw imm16 rd
    (unpack_sf _ _ _ _) (unpack_opc _ _ _ _) (unpack_fixed _ _ _ _)
    (unpack_hw _ _ _ _) (unpack_imm16 _ _ _ _) (unpack_rd _ _ _ _)]
  rfl

/-- Theorem 14: Exact encode/decode round-trip bijectivity for `MOVN`. -/
theorem decodeMovWide_encodeMovWide_movn (rd : RegIdx) (imm16 : BitVec 16) (hw : HwShift) :
    decodeMovWide (packMovWideWord 0#2 hw imm16 rd) = some (.movn rd imm16 hw) := by
  rw [decodeMovWide_of_fields _ 0#2 hw imm16 rd
    (unpack_sf _ _ _ _) (unpack_opc _ _ _ _) (unpack_fixed _ _ _ _)
    (unpack_hw _ _ _ _) (unpack_imm16 _ _ _ _) (unpack_rd _ _ _ _)]
  rfl

/-- Theorem 15: Every instruction emitted by `emitMovImm64` encodes to a 32-bit machine word
    that decodes back to the identical `A64Inst`. -/
theorem emitMovImm64_all_encodable_roundtrip (rd : RegIdx) (w : BitVec 64) :
    ∀ inst ∈ emitMovImm64 rd w,
      ∃ word : BitVec 32, encodeMovWide inst = some word ∧ decodeMovWide word = some inst := by
  intro inst hmem
  unfold emitMovImm64 at hmem
  by_cases hneg : (chunkAt w ⟨1, by decide⟩ == 0xFFFF#16
      && chunkAt w ⟨2, by decide⟩ == 0xFFFF#16
      && chunkAt w ⟨3, by decide⟩ == 0xFFFF#16) = true
  · simp only [hneg, ↓reduceIte, List.mem_singleton] at hmem
    subst hmem
    exact ⟨_, rfl, decodeMovWide_encodeMovWide_movn rd _ _⟩
  · have hneg' : (chunkAt w ⟨1, by decide⟩ == 0xFFFF#16
        && chunkAt w ⟨2, by decide⟩ == 0xFFFF#16
        && chunkAt w ⟨3, by decide⟩ == 0xFFFF#16) = false :=
      Bool.eq_false_iff.mpr hneg
    simp only [hneg', Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (((h0 | h1) | h2) | h3)
    · subst h0
      exact ⟨_, rfl, decodeMovWide_encodeMovWide_movz rd _ _⟩
    · split at h1
      · simp only [List.mem_singleton] at h1
        subst h1
        exact ⟨_, rfl, decodeMovWide_encodeMovWide_movk rd _ _⟩
      · simp at h1
    · split at h2
      · simp only [List.mem_singleton] at h2
        subst h2
        exact ⟨_, rfl, decodeMovWide_encodeMovWide_movk rd _ _⟩
      · simp at h2
    · split at h3
      · simp only [List.mem_singleton] at h3
        subst h3
        exact ⟨_, rfl, decodeMovWide_encodeMovWide_movk rd _ _⟩
      · simp at h3

/-!
## Part 4 — Distinct Operand Register Preservation (B3)
-/

/-- Helper: every instruction emitted by `emitMovImm64 rd w` has destination register `rd`. -/
theorem emitMovImm64_only_writes_rd (rd : RegIdx) (w : BitVec 64) :
    ∀ inst ∈ emitMovImm64 rd w, inst.dstReg = some rd := by
  intro inst hmem
  unfold emitMovImm64 at hmem
  by_cases hneg : (chunkAt w ⟨1, by decide⟩ == 0xFFFF#16
      && chunkAt w ⟨2, by decide⟩ == 0xFFFF#16
      && chunkAt w ⟨3, by decide⟩ == 0xFFFF#16) = true
  · simp only [hneg, ↓reduceIte, List.mem_singleton] at hmem
    subst hmem
    rfl
  · have hneg' : (chunkAt w ⟨1, by decide⟩ == 0xFFFF#16
        && chunkAt w ⟨2, by decide⟩ == 0xFFFF#16
        && chunkAt w ⟨3, by decide⟩ == 0xFFFF#16) = false :=
      Bool.eq_false_iff.mpr hneg
    simp only [hneg', Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (((h0 | h1) | h2) | h3)
    · subst h0; rfl
    · split at h1
      · simp only [List.mem_singleton] at h1; subst h1; rfl
      · simp at h1
    · split at h2
      · simp only [List.mem_singleton] at h2; subst h2; rfl
      · simp at h2
    · split at h3
      · simp only [List.mem_singleton] at h3; subst h3; rfl
      · simp at h3

/-- Helper: executing a sequence whose instructions never target `r` preserves `r`. -/
theorem execSeq_preserves_untouched (seq : List A64Inst) (rf : RegFile) (r : RegIdx)
    (h : ∀ inst ∈ seq, inst.dstReg ≠ some r) :
    readReg (execSeq seq rf) r = readReg rf r := by
  induction seq generalizing rf with
  | nil => rfl
  | cons x xs ih =>
    simp only [execSeq_cons]
    rw [ih (execInst x rf) (fun inst hmem => h inst (List.mem_cons_of_mem x hmem))]
    exact execInst_preserves_ne_dst x rf r (h x List.mem_cons_self)

/-- Theorem 16: Frame preservation — `emitMovImm64 rd w` preserves every register `r ≠ rd`. -/
theorem emitMovImm64_preserves_other_regs (rd : RegIdx) (w : BitVec 64) (rf : RegFile)
    (r : RegIdx) (hne : r ≠ rd) :
    readReg (execSeq (emitMovImm64 rd w) rf) r = readReg rf r := by
  apply execSeq_preserves_untouched
  intro inst hmem heq
  have hdst := emitMovImm64_only_writes_rd rd w inst hmem
  rw [hdst] at heq
  exact hne (Option.some.inj heq).symm

/-- Theorem 17: Full semantic equivalence between adaptive `emitMovImm64` and unconditional
    4-instruction `emitMovImm64Full4` across every register in `RegFile`. -/
theorem emitMovImm64_equiv_full4 (rd : RegIdx) (w : BitVec 64) (rf : RegFile) (r : RegIdx) :
    readReg (execSeq (emitMovImm64 rd w) rf) r = readReg (execSeq (emitMovImm64Full4 rd w) rf) r := by
  by_cases hr : r = rd
  · subst hr
    by_cases hxzr : r = xzr
    · subst hxzr
      simp [readReg_xzr]
    · rw [emitMovImm64_sound_bitvec r hxzr w rf, emitMovImm64Full4_sound r hxzr w rf]
  · rw [emitMovImm64_preserves_other_regs rd w rf r hr]
    symm
    apply execSeq_preserves_untouched
    intro inst hmem heq
    simp only [emitMovImm64Full4, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> exact hr (Option.some.inj heq).symm

/-- Materialize two 64-bit operands into registers `rA` and `rB` sequentially. -/
def emitPairImm64 (rA : RegIdx) (vA : BitVec 64) (rB : RegIdx) (vB : BitVec 64) : List A64Inst :=
  emitMovImm64 rA vA ++ emitMovImm64 rB vB

/-- Theorem 18: Distinct operand register preservation for two-operand materialization:
    when `rA ≠ rB` (and neither is `XZR`), materializing `vB` into `rB` preserves `vA` in `rA`
    and leaves every register `r ∉ {rA, rB}` untouched. -/
theorem emitPairImm64_distinct_preserves_both
    (rA rB : RegIdx) (hrA : rA ≠ xzr) (hrB : rB ≠ xzr) (hdiff : rA ≠ rB)
    (vA vB : BitVec 64) (rf : RegFile) :
    let rf' := execSeq (emitPairImm64 rA vA rB vB) rf
    readReg rf' rA = vA ∧
    readReg rf' rB = vB ∧
    (∀ r : RegIdx, r ≠ rA → r ≠ rB → readReg rf' r = readReg rf r) := by
  dsimp only [emitPairImm64]
  rw [execSeq_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [emitMovImm64_preserves_other_regs rB vB _ rA hdiff]
    exact emitMovImm64_sound_bitvec rA hrA vA rf
  · exact emitMovImm64_sound_bitvec rB hrB vB _
  · intro r hneA hneB
    rw [emitMovImm64_preserves_other_regs rB vB _ r hneB]
    exact emitMovImm64_preserves_other_regs rA vA rf r hneA

/-- Binary 64-bit integer ALU opcodes supported in direct-register AArch64 lowering. -/
inductive BinAluOp where
  | add
  | sub
  | mul
  | and
  | orr
  | eor
  deriving DecidableEq, Repr

/-- Mathematical 64-bit semantics of `BinAluOp`. -/
def evalBinAlu : BinAluOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .and, a, b => a &&& b
  | .orr, a, b => a ||| b
  | .eor, a, b => a ^^^ b

/-- Emit the single AArch64 register-register ALU instruction for `BinAluOp`. -/
def mkBinAluInst (op : BinAluOp) (rd rn rm : RegIdx) : A64Inst :=
  match op with
  | .add => .addReg rd rn rm
  | .sub => .subReg rd rn rm
  | .mul => .mulReg rd rn rm
  | .and => .andReg rd rn rm
  | .orr => .orrReg rd rn rm
  | .eor => .eorReg rd rn rm

/-- Materialize two 64-bit immediates into distinct operand registers `rA`, `rB` and execute `op` into `rd`. -/
def emitBinaryImmAlu (op : BinAluOp) (rd rA rB : RegIdx) (vA vB : BitVec 64) : List A64Inst :=
  emitPairImm64 rA vA rB vB ++ [mkBinAluInst op rd rA rB]

/-- Theorem 19: Distinct-operand binary ALU lowering computes the exact 64-bit result in `rd`
    and preserves every register outside `{rd, rA, rB}`. -/
theorem emitBinaryImmAlu_distinct_operand_sound
    (op : BinAluOp) (rd rA rB : RegIdx)
    (hrd : rd ≠ xzr) (hrA : rA ≠ xzr) (hrB : rB ≠ xzr) (hdiff : rA ≠ rB)
    (vA vB : BitVec 64) (rf : RegFile) :
    let rf' := execSeq (emitBinaryImmAlu op rd rA rB vA vB) rf
    readReg rf' rd = evalBinAlu op vA vB ∧
    (∀ r : RegIdx, r ≠ rd → r ≠ rA → r ≠ rB → readReg rf' r = readReg rf r) := by
  dsimp only [emitBinaryImmAlu]
  rw [execSeq_append]
  have hpair := emitPairImm64_distinct_preserves_both rA rB hrA hrB hdiff vA vB rf
  dsimp only at hpair
  refine ⟨?_, ?_⟩
  · cases op <;>
      simp only [mkBinAluInst, evalBinAlu, execSeq_cons, execSeq_nil, execInst] <;>
      rw [readReg_writeReg_self _ rd _ hrd, hpair.1, hpair.2.1]
  · intro r hneD hneA hneB
    have hstep : readReg (execSeq [mkBinAluInst op rd rA rB] (execSeq (emitPairImm64 rA vA rB vB) rf)) r =
        readReg (execSeq (emitPairImm64 rA vA rB vB) rf) r := by
      simp only [execSeq_cons, execSeq_nil]
      apply execInst_preserves_ne_dst
      cases op <;> simp [mkBinAluInst, A64Inst.dstReg, Ne.symm hneD]
    rw [hstep]
    exact hpair.2.2 r hneA hneB

/-- Materialize three 64-bit operands into distinct registers `(r0, r1, r2)`
    (models 3-operand `SELECT`/`CSEL` scratch assignment `x16`, `x17`, `x8` in `lower_ops.zed`). -/
def emitTripleImm64 (r0 r1 r2 : RegIdx) (v0 v1 v2 : BitVec 64) : List A64Inst :=
  emitMovImm64 r0 v0 ++ emitMovImm64 r1 v1 ++ emitMovImm64 r2 v2

/-- Theorem 20: Pairwise distinct 3-operand materialization preserves all three operand registers
    simultaneously and leaves all other registers untouched. -/
theorem emitTripleImm64_distinct_preserves_all
    (r0 r1 r2 : RegIdx) (hr0 : r0 ≠ xzr) (hr1 : r1 ≠ xzr) (hr2 : r2 ≠ xzr)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (v0 v1 v2 : BitVec 64) (rf : RegFile) :
    let rf' := execSeq (emitTripleImm64 r0 r1 r2 v0 v1 v2) rf
    readReg rf' r0 = v0 ∧
    readReg rf' r1 = v1 ∧
    readReg rf' r2 = v2 ∧
    (∀ r : RegIdx, r ≠ r0 → r ≠ r1 → r ≠ r2 → readReg rf' r = readReg rf r) := by
  dsimp only [emitTripleImm64]
  rw [execSeq_append, execSeq_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [emitMovImm64_preserves_other_regs r2 v2 _ r0 h02]
    rw [emitMovImm64_preserves_other_regs r1 v1 _ r0 h01]
    exact emitMovImm64_sound_bitvec r0 hr0 v0 rf
  · rw [emitMovImm64_preserves_other_regs r2 v2 _ r1 h12]
    exact emitMovImm64_sound_bitvec r1 hr1 v1 _
  · exact emitMovImm64_sound_bitvec r2 hr2 v2 _
  · intro r hne0 hne1 hne2
    rw [emitMovImm64_preserves_other_regs r2 v2 _ r hne2]
    rw [emitMovImm64_preserves_other_regs r1 v1 _ r hne1]
    exact emitMovImm64_preserves_other_regs r0 v0 rf r hne0

/-!
## Part 5 — Fail-Closed Unknown Opcode Rejection (B4)
-/

/-- Canonical IR opcode tag constants modeled after `zed/backend/arm64_full/ir_consts.zed`. -/
def IR_OP_NOP       : Int := 0
def IR_OP_CONST_I64 : Int := 1
def IR_OP_MOV       : Int := 2
def IR_OP_ADD       : Int := 5
def IR_OP_SUB       : Int := 6
def IR_OP_MUL       : Int := 11
def IR_OP_AND       : Int := 15
def IR_OP_ORR       : Int := 16
def IR_OP_EOR       : Int := 17

/-- Predicate identifying the exact supported IR opcode set. -/
def isKnownIrOp (op : Int) : Bool :=
  op == IR_OP_NOP
    || op == IR_OP_CONST_I64
    || op == IR_OP_MOV
    || op == IR_OP_ADD
    || op == IR_OP_SUB
    || op == IR_OP_MUL
    || op == IR_OP_AND
    || op == IR_OP_ORR
    || op == IR_OP_EOR

/-- Raw IR instruction passed into the AArch64 lowering dispatcher. -/
structure RawIrInst where
  op  : Int
  rd  : Nat
  rn  : Nat
  rm  : Nat
  imm : Int64
  deriving DecidableEq, Repr

/-- Explicit fail-closed lowering error union (zero silent fallback). -/
inductive LowerError where
  | unknownOpcode (op : Int)
  | invalidReg (reg : Nat)
  deriving DecidableEq, Repr

/-- Validate a general-purpose writable register index (`0..30`, rejecting `XZR = 31` and `≥ 32`). -/
def checkWritableReg (r : Nat) : Except LowerError RegIdx :=
  if h : r < 31 then
    Except.ok ⟨r, by omega⟩
  else
    Except.error (.invalidReg r)

/-- Validate a readable architectural register index (`0..31`). -/
def checkReadableReg (r : Nat) : Except LowerError RegIdx :=
  if h : r < 32 then
    Except.ok ⟨r, h⟩
  else
    Except.error (.invalidReg r)

/-- Fail-closed AArch64 IR instruction lowering dispatcher:
    1. Rejects any unknown opcode immediately with `Except.error (.unknownOpcode inst.op)`.
    2. Validates register bounds before emitting any machine instruction. -/
def lowerIrInst (inst : RawIrInst) : Except LowerError (List A64Inst) :=
  if inst.op == IR_OP_NOP then
    Except.ok [.nop]
  else if inst.op == IR_OP_CONST_I64 then
    match checkWritableReg inst.rd with
    | .error e => .error e
    | .ok rd => .ok (emitMovImm64Int64 rd inst.imm)
  else if inst.op == IR_OP_MOV then
    match checkWritableReg inst.rd, checkReadableReg inst.rm with
    | .ok rd, .ok rm => .ok [.movReg rd rm]
    | .error e, _ => .error e
    | _, .error e => .error e
  else if inst.op == IR_OP_ADD then
    match checkWritableReg inst.rd, checkReadableReg inst.rn, checkReadableReg inst.rm with
    | .ok rd, .ok rn, .ok rm => .ok [.addReg rd rn rm]
    | .error e, _, _ => .error e
    | _, .error e, _ => .error e
    | _, _, .error e => .error e
  else if inst.op == IR_OP_SUB then
    match checkWritableReg inst.rd, checkReadableReg inst.rn, checkReadableReg inst.rm with
    | .ok rd, .ok rn, .ok rm => .ok [.subReg rd rn rm]
    | .error e, _, _ => .error e
    | _, .error e, _ => .error e
    | _, _, .error e => .error e
  else if inst.op == IR_OP_MUL then
    match checkWritableReg inst.rd, checkReadableReg inst.rn, checkReadableReg inst.rm with
    | .ok rd, .ok rn, .ok rm => .ok [.mulReg rd rn rm]
    | .error e, _, _ => .error e
    | _, .error e, _ => .error e
    | _, _, .error e => .error e
  else if inst.op == IR_OP_AND then
    match checkWritableReg inst.rd, checkReadableReg inst.rn, checkReadableReg inst.rm with
    | .ok rd, .ok rn, .ok rm => .ok [.andReg rd rn rm]
    | .error e, _, _ => .error e
    | _, .error e, _ => .error e
    | _, _, .error e => .error e
  else if inst.op == IR_OP_ORR then
    match checkWritableReg inst.rd, checkReadableReg inst.rn, checkReadableReg inst.rm with
    | .ok rd, .ok rn, .ok rm => .ok [.orrReg rd rn rm]
    | .error e, _, _ => .error e
    | _, .error e, _ => .error e
    | _, _, .error e => .error e
  else if inst.op == IR_OP_EOR then
    match checkWritableReg inst.rd, checkReadableReg inst.rn, checkReadableReg inst.rm with
    | .ok rd, .ok rn, .ok rm => .ok [.eorReg rd rn rm]
    | .error e, _, _ => .error e
    | _, .error e, _ => .error e
    | _, _, .error e => .error e
  else
    Except.error (.unknownOpcode inst.op)

/-- Fail-closed lowering of an IR basic block / function body: all-or-nothing error propagation. -/
def lowerIrBlock : List RawIrInst → Except LowerError (List A64Inst)
  | [] => .ok []
  | i :: is =>
    match lowerIrInst i with
    | .error e => .error e
    | .ok ws =>
      match lowerIrBlock is with
      | .error e => .error e
      | .ok rest => .ok (ws ++ rest)

/-- Fail-closed unit image concatenation (models `concat_unit_images` in `lower.zed`). -/
def concatImages (a b : Except LowerError (List A64Inst)) : Except LowerError (List A64Inst) :=
  match a, b with
  | .ok xs, .ok ys => .ok (xs ++ ys)
  | .error e, _ => .error e
  | _, .error e => .error e

/-- Theorem 21: Any unknown IR opcode is rejected fail-closed with `Except.error (.unknownOpcode op)`. -/
theorem lowerIrInst_unknown_op_fails_closed (inst : RawIrInst) (hunk : isKnownIrOp inst.op = false) :
    lowerIrInst inst = Except.error (.unknownOpcode inst.op) := by
  simp only [isKnownIrOp, Bool.or_eq_false_iff] at hunk
  rcases hunk with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h5⟩, h6⟩, h11⟩, h15⟩, h16⟩, h17⟩
  simp [lowerIrInst, h0, h1, h2, h5, h6, h11, h15, h16, h17]

/-- Theorem 22: No unknown IR opcode can ever produce `Except.ok`. -/
theorem lowerIrInst_unknown_op_never_ok (inst : RawIrInst) (hunk : isKnownIrOp inst.op = false)
    (ws : List A64Inst) :
    lowerIrInst inst ≠ Except.ok ws := by
  rw [lowerIrInst_unknown_op_fails_closed inst hunk]
  intro h
  cases h

/-- Theorem 23: All-or-nothing block fail-closedness — if any instruction in `prog` has an unknown
    opcode, `lowerIrBlock prog` never succeeds (`≠ Except.ok ws`). -/
theorem lowerIrBlock_rejects_any_unknown_op (prog : List RawIrInst)
    (hbad : ∃ inst ∈ prog, isKnownIrOp inst.op = false) (ws : List A64Inst) :
    lowerIrBlock prog ≠ Except.ok ws := by
  induction prog generalizing ws with
  | nil =>
    rcases hbad with ⟨_, hmem, _⟩
    simp at hmem
  | cons x xs ih =>
    rcases hbad with ⟨inst, hmem, hunk⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · simp only [lowerIrBlock]
      rw [lowerIrInst_unknown_op_fails_closed inst hunk]
      intro h
      cases h
    · simp only [lowerIrBlock]
      cases hcur : lowerIrInst x with
      | error e =>
        intro h; cases h
      | ok ws0 =>
        cases hrest : lowerIrBlock xs with
        | error e =>
          intro h; cases h
        | ok ws1 =>
          exact False.elim (ih ⟨inst, htail, hunk⟩ ws1 hrest)

/-- Theorem 24: Soundness converse — if `lowerIrBlock prog = Except.ok ws`, then every instruction
    in `prog` has a known supported IR opcode. -/
theorem lowerIrBlock_ok_implies_all_known (prog : List RawIrInst) (ws : List A64Inst)
    (hok : lowerIrBlock prog = Except.ok ws) :
    ∀ inst ∈ prog, isKnownIrOp inst.op = true := by
  intro inst hmem
  cases hknown : isKnownIrOp inst.op with
  | true => rfl
  | false =>
    exact False.elim (lowerIrBlock_rejects_any_unknown_op prog ⟨inst, hmem, hknown⟩ ws hok)

/-- Theorem 25: Fail-closed error propagation in `concatImages` (left and right absorption). -/
theorem concatImages_fail_closed (e : LowerError) (a b : Except LowerError (List A64Inst)) :
    concatImages (.error e) b = .error e ∧
    (∀ xs, concatImages (.ok xs) (.error e) = .error e) ∧
    (∀ ws, a = .error e → concatImages a b ≠ .ok ws) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro xs; rfl
  · intro ws ha
    subst ha
    intro h
    cases h

/-- Theorem 26: End-to-end soundness for `IR_OP_CONST_I64` lowering: valid register index lowers
    to `Except.ok ws` whose execution materializes `imm` bit-for-bit and preserves all other regs. -/
theorem lowerIrInst_constI64_sound (rd : Nat) (hrd : rd < 31) (v : Int64) (rf : RegFile) :
    ∃ ws,
      lowerIrInst ⟨IR_OP_CONST_I64, rd, 0, 0, v⟩ = .ok ws ∧
      Int64.ofBitVec (readReg (execSeq ws rf) ⟨rd, by omega⟩) = v ∧
      (∀ r : RegIdx, r ≠ ⟨rd, by omega⟩ → readReg (execSeq ws rf) r = readReg rf r) := by
  refine ⟨emitMovImm64Int64 ⟨rd, by omega⟩ v, ?_, ?_, ?_⟩
  · simp [lowerIrInst, IR_OP_CONST_I64, IR_OP_NOP, checkWritableReg, hrd]
  · have hne : (⟨rd, by omega⟩ : RegIdx) ≠ xzr := by
      intro heq
      have hval := congrArg Fin.val heq
      simp [xzr] at hval
      omega
    exact emitMovImm64_sound_int64 ⟨rd, by omega⟩ hne v rf
  · intro r hne
    exact emitMovImm64_preserves_other_regs ⟨rd, by omega⟩ v.toBitVec rf r hne

/-- Theorem 27: End-to-end soundness for `IR_OP_ADD` lowering with valid registers. -/
theorem lowerIrInst_add_sound (rd rn rm : Nat) (hrd : rd < 31) (hrn : rn < 32) (hrm : rm < 32)
    (rf : RegFile) :
    ∃ ws,
      lowerIrInst ⟨IR_OP_ADD, rd, rn, rm, 0⟩ = .ok ws ∧
      readReg (execSeq ws rf) ⟨rd, by omega⟩ =
        readReg rf ⟨rn, hrn⟩ + readReg rf ⟨rm, hrm⟩ ∧
      (∀ r : RegIdx, r ≠ ⟨rd, by omega⟩ → readReg (execSeq ws rf) r = readReg rf r) := by
  refine ⟨[.addReg ⟨rd, by omega⟩ ⟨rn, hrn⟩ ⟨rm, hrm⟩], ?_, ?_, ?_⟩
  · simp [lowerIrInst, IR_OP_ADD, IR_OP_NOP, IR_OP_CONST_I64, IR_OP_MOV,
      checkWritableReg, checkReadableReg, hrd, hrn, hrm]
  · have hne : (⟨rd, by omega⟩ : RegIdx) ≠ xzr := by
      intro heq
      have hval := congrArg Fin.val heq
      simp [xzr] at hval
      omega
    simp only [execSeq_cons, execSeq_nil, execInst]
    exact readReg_writeReg_self rf ⟨rd, by omega⟩ _ hne
  · intro r hne
    simp only [execSeq_cons, execSeq_nil, execInst]
    exact readReg_writeReg_ne rf ⟨rd, by omega⟩ r _ hne

/-- Theorem 28: Invalid destination register (`rd ≥ 31`, including `XZR = 31`) fails closed. -/
theorem lowerIrInst_invalid_rd_fails_closed (rd : Nat) (hbad : ¬ (rd < 31)) (v : Int64) :
    lowerIrInst ⟨IR_OP_CONST_I64, rd, 0, 0, v⟩ = Except.error (.invalidReg rd) := by
  simp [lowerIrInst, IR_OP_CONST_I64, IR_OP_NOP, checkWritableReg, hbad]

/-!
## Part 6 — Negative-Control Counterexample & Impossibility Theorems (B3 & B4 Bug Classes)
-/

/-- Buggy B3 model 1: single 16-bit `MOVZ` materializer that truncates any immediate to low 16 bits. -/
def buggySingleMovzImm (rd : RegIdx) (v : Int64) : List A64Inst :=
  [.movz rd (chunkAt v.toBitVec ⟨0, by decide⟩) ⟨0, by decide⟩]

/-- Negative Control 1 (B3): Single-`MOVZ` truncation silently turns `65536` into `0`. -/
theorem neg_single_movz_truncates_65536 :
    let rf0 : RegFile := fun _ => 0#64
    Int64.ofBitVec (readReg (execSeq (buggySingleMovzImm x16 (65536 : Int64)) rf0) x16) = 0 ∧
    Int64.ofBitVec (readReg (execSeq (buggySingleMovzImm x16 (65536 : Int64)) rf0) x16) ≠ (65536 : Int64) := by
  decide

/-- Negative Control 2 (B3): Single-`MOVZ` truncation silently turns `-1` into `65535` instead of `-1`. -/
theorem neg_single_movz_truncates_neg1 :
    let rf0 : RegFile := fun _ => 0#64
    Int64.ofBitVec (readReg (execSeq (buggySingleMovzImm x16 (-1 : Int64)) rf0) x16) = 65535 ∧
    Int64.ofBitVec (readReg (execSeq (buggySingleMovzImm x16 (-1 : Int64)) rf0) x16) ≠ (-1 : Int64) := by
  decide

/-- Buggy B3 model 2: using `MOVZ` instead of `MOVK` for chunk 1 wipes out chunk 0. -/
def buggyMovzSecondChunk (rd : RegIdx) (w : BitVec 64) : List A64Inst :=
  [ .movz rd (chunkAt w ⟨0, by decide⟩) ⟨0, by decide⟩
  , .movz rd (chunkAt w ⟨1, by decide⟩) ⟨1, by decide⟩
  ]

/-- Negative Control 3 (B3): Emitting `MOVZ` for lane 1 clobbers lane 0 (`0x0001_0001` → `0x0001_0000`). -/
theorem neg_movz_second_chunk_clobbers_low :
    let rf0 : RegFile := fun _ => 0#64
    let target : BitVec 64 := 0x0000_0000_0001_0001#64
    readReg (execSeq (buggyMovzSecondChunk x16 target) rf0) x16 ≠ target := by
  decide

/-- Negative Control 4 (B3): Aliased operand registers (`rA = rB = x16`) clobber the left operand
    during binary ALU lowering (`10 + 20` computes `20 + 20 = 40 ≠ 30`). -/
theorem neg_aliased_operand_reg_clobbers_lhs :
    let rf0 : RegFile := fun _ => 0#64
    let rd : RegIdx := ⟨0, by decide⟩
    let rf' := execSeq (emitBinaryImmAlu .add rd x16 x16 10#64 20#64) rf0
    readReg rf' rd = 40#64 ∧ readReg rf' rd ≠ 30#64 := by
  decide

/-- Buggy B4 model: fail-open lowering that silently emits `NOP` on unknown opcodes. -/
def buggyFailOpenLowerIrInst (inst : RawIrInst) : Except LowerError (List A64Inst) :=
  match lowerIrInst inst with
  | .ok ws => .ok ws
  | .error (.unknownOpcode _) => .ok [.nop]
  | .error e => .error e

/-- Negative Control 5 (B4): Fail-open `NOP` emission silently accepts unknown opcode `999`,
    whereas verified `lowerIrInst` rejects it with `.error (.unknownOpcode 999)`. -/
theorem neg_silent_nop_on_unknown_op_violates_fail_closed :
    let badInst : RawIrInst := ⟨999, 0, 1, 2, 0⟩
    buggyFailOpenLowerIrInst badInst = .ok [.nop] ∧
    lowerIrInst badInst = .error (.unknownOpcode 999) := by
  exact ⟨rfl, rfl⟩

/-- Negative Control 6: Reserved AArch64 `MOV`-wide `opc = 1` bit pattern is rejected fail-closed. -/
theorem neg_reserved_mov_opc1_rejected (hw : HwShift) (imm16 : BitVec 16) (rd : RegIdx) :
    decodeMovWide (packMovWideWord 1#2 hw imm16 rd) = none := by
  rw [decodeMovWide_of_fields _ 1#2 hw imm16 rd
    (unpack_sf _ _ _ _) (unpack_opc _ _ _ _) (unpack_fixed _ _ _ _)
    (unpack_hw _ _ _ _) (unpack_imm16 _ _ _ _) (unpack_rd _ _ _ _)]
  rfl

/-- Negative Control 7: Impossibility of materializing any non-zero constant into `XZR`. -/
theorem neg_xzr_cannot_materialize_nonzero (w : BitVec 64) (hw : w ≠ 0#64) (rf : RegFile) :
    readReg (execSeq (emitMovImm64 xzr w) rf) xzr ≠ w := by
  rw [execSeq_preserves_xzr]
  exact hw.symm

/-!
## Part 7 — Master Combined Soundness Theorem & Kernel Foundation Audit
-/

/-- Theorem 29 (Master Theorem): Full Codex B3 & B4 AArch64 Immediate Materialization,
    Distinct Operand Register Preservation, Encoding Bijectivity, and Fail-Closed Opcode Rejection. -/
theorem codex_b3_b4_aarch64_imm64_op_fail_closed_sound :
    (∀ (rd : RegIdx) (_ : rd ≠ xzr) (v : Int64) (rf : RegFile),
      Int64.ofBitVec (readReg (execSeq (emitMovImm64Int64 rd v) rf) rd) = v) ∧
    (∀ (rd : RegIdx) (w : BitVec 64),
      ∀ inst ∈ emitMovImm64 rd w,
        ∃ word : BitVec 32, encodeMovWide inst = some word ∧ decodeMovWide word = some inst) ∧
    (∀ (op : BinAluOp) (rd rA rB : RegIdx)
      (_ : rd ≠ xzr) (_ : rA ≠ xzr) (_ : rB ≠ xzr) (_ : rA ≠ rB)
      (vA vB : BitVec 64) (rf : RegFile),
      let rf' := execSeq (emitBinaryImmAlu op rd rA rB vA vB) rf
      readReg rf' rd = evalBinAlu op vA vB ∧
      (∀ r : RegIdx, r ≠ rd → r ≠ rA → r ≠ rB → readReg rf' r = readReg rf r)) ∧
    (∀ (prog : List RawIrInst) (_ : ∃ inst ∈ prog, isKnownIrOp inst.op = false) (ws : List A64Inst),
      lowerIrBlock prog ≠ Except.ok ws) := by
  exact ⟨ emitMovImm64_sound_int64
        , emitMovImm64_all_encodable_roundtrip
        , emitBinaryImmAlu_distinct_operand_sound
        , lowerIrBlock_rejects_any_unknown_op ⟩

end ZedVerify.CodexB3AArch64Imm64OpFailClosedSound

/-! ### Kernel Foundation Verification (`#print axioms` on Main Theorems) -/
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.movkVal_preserves_other_lanes
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.movkVal_sets_target_lane
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.movnVal_reconstructs_small_neg
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.movz_movk_chain_reconstructs
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.emitMovImm64_sound_bitvec
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.emitMovImm64_sound_int64
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.emitMovImm64Full4_sound
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.emitMovImm64_length_bounds
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.emitMovImm64_neg1_exact
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.emitMovImm64_65536_exact
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.emitMovImm64_boundary_values_exact
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.decodeMovWide_encodeMovWide_movz
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.decodeMovWide_encodeMovWide_movk
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.decodeMovWide_encodeMovWide_movn
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.emitMovImm64_all_encodable_roundtrip
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.emitMovImm64_preserves_other_regs
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.emitMovImm64_equiv_full4
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.emitPairImm64_distinct_preserves_both
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.emitBinaryImmAlu_distinct_operand_sound
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.emitTripleImm64_distinct_preserves_all
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.lowerIrInst_unknown_op_fails_closed
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.lowerIrInst_unknown_op_never_ok
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.lowerIrBlock_rejects_any_unknown_op
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.lowerIrBlock_ok_implies_all_known
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.concatImages_fail_closed
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.lowerIrInst_constI64_sound
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.lowerIrInst_add_sound
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.lowerIrInst_invalid_rd_fails_closed
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.neg_single_movz_truncates_65536
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.neg_single_movz_truncates_neg1
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.neg_movz_second_chunk_clobbers_low
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.neg_aliased_operand_reg_clobbers_lhs
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.neg_silent_nop_on_unknown_op_violates_fail_closed
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.neg_reserved_mov_opc1_rejected
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.neg_xzr_cannot_materialize_nonzero
#print axioms ZedVerify.CodexB3AArch64Imm64OpFailClosedSound.codex_b3_b4_aarch64_imm64_op_fail_closed_sound
