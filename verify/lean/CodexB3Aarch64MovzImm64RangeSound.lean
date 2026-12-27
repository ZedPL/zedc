/-
  Wave 73 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/CodexB3Aarch64MovzImm64RangeSound.lean

  CODEX B3 — AArch64 64-Bit Immediate Materialization (`MOVZ` + `MOVK` / `MOVN`)
  and Zero Silent 16-Bit Truncation Soundness:

  Source Reference:
    - zed/backend/arm64_full/lower_ops.zed (`emit_mov_imm64`, `ew_k`)
    - zed/backend/arm64/interval_set.zed (`a64i_movz`, `a64i_movk`, 4-chunk emitter)
    - zed/backend/abi/inst_arm64.zed (`arm64_encode_word`, `ARM_OP`) -- MOVZ/MOVK range & hw shift checks

  Formalizes and machine-proves with zero trust (`--trust=0 -DwarningAsError=true`):
    1. AArch64 64-bit GPR architectural state (`RegIdx`, `XZR` semantics, `RegFile`),
       16-bit lane selector `HwShift` (`LSL #0 / #16 / #32 / #48`), chunk extraction
       (`chunk16`), chunk placement (`placeChunk`), and disjoint 16-bit lane masks.
    2. Move-Wide instruction semantics (`MOVZ`, `MOVK`, `MOVN`) and sequential
       register-file execution (`execInst`, `execProg`) with frame preservation,
       `XZR` immutability, and zero-lane `MOVK` elision invariants.
    3. Exact 64-bit reconstruction for every `w : BitVec 64` across all three
       CODEX B3 materializers:
         - `emitMovImm64Full4` (canonical 4-chunk `MOVZ` + 3×`MOVK`)
         - `emitMovImm64Compact` (zero-chunk-eliding `MOVZ` + nonzero `MOVK`s)
         - `emitMovImm64` (full `lower_ops.zed` fast-path `MOVN` + compact `MOVZ`/`MOVK`)
       proving bit-exact reconstruction, `1 ≤ len ≤ 4`, injectivity across all
       `2^64` bit patterns, and zero silent 16-bit truncation.
    4. Exact 32-bit AArch64 Move-Wide machine-word encoding (`encodeMoveWide`),
       fail-closed decoding (`decodeMoveWide` rejecting reserved `opc = 0b01` and
       invalid `sf`/fixed bits), bijective round-trip (`decode ∘ encode = some`),
       and checked integer range/shift gating (`encodeCheckedImm16`).
    5. Decidable fail-closed sequence verifier (`verifyMovImm64Seq`) tied directly
       to universal register-file soundness, plus master combined soundness theorem.
    6. Concrete boundary witnesses (`0`, `65535`, `65536`, `-1`, `-65536`, `-65537`,
       `INT64_MIN`, `INT64_MAX`, `0x0123_4567_89AB_CDEF`) and 5 negative-control
       counterexample theorems demonstrating B3 bug classes.
    7. Zero-trust kernel axiom audits via `#guard_msgs in #print axioms`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexB3Aarch64MovzImm64RangeSound.lean
-/

namespace ZedVerify.CodexB3Aarch64MovzImm64RangeSound

/-! ## Section 1: AArch64 64-Bit GPR State, 16-Bit Chunks & Lane Disjointness -/

/-- 5-bit AArch64 general-purpose register index (`0..30` = `X0..X30`, `31` = `XZR`). -/
abbrev RegIdx := Fin 32

/-- Architectural zero register `XZR` (`reg 31`). -/
def xzr : RegIdx := ⟨31, by decide⟩

/-- Common scratch registers used by AArch64 immediate materialization. -/
def x15 : RegIdx := ⟨15, by decide⟩
def x16 : RegIdx := ⟨16, by decide⟩
def x17 : RegIdx := ⟨17, by decide⟩

/-- Architectural `hw` 16-bit lane shift selector for 64-bit `MOVZ`/`MOVK`/`MOVN`. -/
inductive HwShift where
  | hw0  -- LSL #0  (bits [15:0],  hw = 0b00)
  | hw16 -- LSL #16 (bits [31:16], hw = 0b01)
  | hw32 -- LSL #32 (bits [47:32], hw = 0b10)
  | hw48 -- LSL #48 (bits [63:48], hw = 0b11)
  deriving DecidableEq, Repr

/-- Bit shift count in `{0, 16, 32, 48}` associated with each `HwShift`. -/
def HwShift.shiftAmt : HwShift → Nat
  | .hw0  => 0
  | .hw16 => 16
  | .hw32 => 32
  | .hw48 => 48

/-- 2-bit architectural `hw` field encoding (`0..3`). -/
def HwShift.toBits : HwShift → BitVec 2
  | .hw0  => 0#2
  | .hw16 => 1#2
  | .hw32 => 2#2
  | .hw48 => 3#2

/-- Decode a 2-bit architectural `hw` field into `HwShift`. -/
def HwShift.ofBits (b : BitVec 2) : HwShift :=
  match b.toNat with
  | 0 => .hw0
  | 1 => .hw16
  | 2 => .hw32
  | _ => .hw48

/-- Decode a valid AArch64 shift integer (`0, 16, 32, 48`) into `HwShift` (fail-closed). -/
def HwShift.ofShiftInt? : Int → Option HwShift
  | 0  => some .hw0
  | 16 => some .hw16
  | 32 => some .hw32
  | 48 => some .hw48
  | _  => none

theorem HwShift.ofBits_toBits (hw : HwShift) : HwShift.ofBits hw.toBits = hw := by
  cases hw <;> rfl

theorem HwShift.toBits_ofBits (b : BitVec 2) : (HwShift.ofBits b).toBits = b := by
  rcases b with ⟨⟨n, hn⟩⟩
  have h4 : n < 4 := hn
  match n, h4 with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- 64-bit GPR register file state. -/
abbrev RegFile := RegIdx → BitVec 64

/-- Architectural GPR read: reading `XZR` always yields `0#64`. -/
def readReg (rf : RegFile) (r : RegIdx) : BitVec 64 :=
  if r == xzr then 0#64 else rf r

/-- Architectural GPR write: writing `XZR` is discarded; writing `r ≠ xzr` updates only `r`. -/
def writeReg (rf : RegFile) (r : RegIdx) (v : BitVec 64) : RegFile :=
  if r == xzr then rf else fun r' => if r' == r then v else rf r'

theorem readReg_xzr (rf : RegFile) : readReg rf xzr = 0#64 := by
  simp [readReg]

theorem writeReg_xzr (rf : RegFile) (v : BitVec 64) : writeReg rf xzr v = rf := by
  simp [writeReg]

theorem readReg_writeReg_same (rf : RegFile) (r : RegIdx) (v : BitVec 64) (hr : r ≠ xzr) :
    readReg (writeReg rf r v) r = v := by
  have hne : (r == xzr) = false := beq_eq_false_iff_ne.mpr hr
  simp [readReg, writeReg, hne]

theorem readReg_writeReg_other (rf : RegFile) (r r' : RegIdx) (v : BitVec 64) (hne : r' ≠ r) :
    readReg (writeReg rf r v) r' = readReg rf r' := by
  unfold readReg writeReg
  by_cases hrz : r == xzr
  · simp [hrz]
  · by_cases hr'z : r' == xzr
    · simp [hr'z]
    · have hne_b : (r' == r) = false := beq_eq_false_iff_ne.mpr hne
      simp [hrz, hr'z, hne_b]

/-- Extract the 16-bit unsigned chunk at lane `hw` from a 64-bit immediate `w`. -/
def chunk16 (w : BitVec 64) (hw : HwShift) : BitVec 16 :=
  BitVec.setWidth 16 (w >>> hw.shiftAmt)

/-- Place a 16-bit immediate into lane `hw` (`LSL #(hw.shiftAmt)`), zeroing all other lanes. -/
def placeChunk (imm16 : BitVec 16) (hw : HwShift) : BitVec 64 :=
  (BitVec.setWidth 64 imm16) <<< hw.shiftAmt

/-- 64-bit bitmask covering the 16 bits of lane `hw`. -/
def laneMask (hw : HwShift) : BitVec 64 :=
  (BitVec.setWidth 64 (0xFFFF#16)) <<< hw.shiftAmt

/-- Bit-level characterization of `chunk16`. -/
theorem chunk16_getLsbD (w : BitVec 64) (hw : HwShift) (j : Nat) :
    (chunk16 w hw).getLsbD j = (decide (j < 16) && w.getLsbD (hw.shiftAmt + j)) := by
  unfold chunk16
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]

/-- Bit-level characterization of `placeChunk`. -/
theorem placeChunk_getLsbD (imm16 : BitVec 16) (hw : HwShift) (i : Nat) (hi : i < 64) :
    (placeChunk imm16 hw).getLsbD i =
      if hw.shiftAmt ≤ i ∧ i < hw.shiftAmt + 16 then
        imm16.getLsbD (i - hw.shiftAmt)
      else
        false := by
  unfold placeChunk
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hlo : hw.shiftAmt ≤ i
  · have hnlt : ¬ (i < hw.shiftAmt) := by omega
    by_cases hhi : i < hw.shiftAmt + 16
    · have h1 : i - hw.shiftAmt < 64 := by omega
      simp only [hi, hnlt, decide_false, Bool.not_false, Bool.true_and, h1, decide_true, hlo, hhi,
                 and_self, ite_true]
    · have hge : 16 ≤ i - hw.shiftAmt := by omega
      have h1 : i - hw.shiftAmt < 64 := by omega
      have hcond : ¬ (hw.shiftAmt ≤ i ∧ i < hw.shiftAmt + 16) := by omega
      have hzero : imm16.getLsbD (i - hw.shiftAmt) = false :=
        BitVec.getLsbD_of_ge imm16 (i - hw.shiftAmt) hge
      simp only [hi, hnlt, decide_false, Bool.not_false, Bool.true_and, h1, decide_true, hcond,
                 ite_false, hzero, Bool.and_false]
  · have hlt : i < hw.shiftAmt := by omega
    have hcond : ¬ (hw.shiftAmt ≤ i ∧ i < hw.shiftAmt + 16) := by omega
    simp only [hi, hlt, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, hcond, ite_false]

/-- Bit-level characterization of `laneMask`. -/
theorem laneMask_getLsbD (hw : HwShift) (i : Nat) (hi : i < 64) :
    (laneMask hw).getLsbD i = decide (hw.shiftAmt ≤ i ∧ i < hw.shiftAmt + 16) := by
  have hall : (0xFFFF#16 : BitVec 16) = BitVec.allOnes 16 := by decide
  change (placeChunk 0xFFFF#16 hw).getLsbD i = _
  rw [placeChunk_getLsbD 0xFFFF#16 hw i hi, hall]
  by_cases h : hw.shiftAmt ≤ i ∧ i < hw.shiftAmt + 16
  · have hsub : i - hw.shiftAmt < 16 := by omega
    simp only [h, and_self, ite_true, decide_true, BitVec.getLsbD_allOnes, hsub]
  · simp only [h, ite_false, decide_false]

/-- Exact four-chunk bitwise OR decomposition of any `w : BitVec 64`. -/
theorem reconstruct_four_chunks (w : BitVec 64) :
    placeChunk (chunk16 w .hw0) .hw0 |||
    placeChunk (chunk16 w .hw16) .hw16 |||
    placeChunk (chunk16 w .hw32) .hw32 |||
    placeChunk (chunk16 w .hw48) .hw48 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or,
             placeChunk_getLsbD _ .hw0 i hi,
             placeChunk_getLsbD _ .hw16 i hi,
             placeChunk_getLsbD _ .hw32 i hi,
             placeChunk_getLsbD _ .hw48 i hi,
             chunk16_getLsbD, HwShift.shiftAmt]
  by_cases h1 : i < 16
  · have h0 : 0 ≤ i ∧ i < 0 + 16 := by omega
    have hn16 : ¬ (16 ≤ i ∧ i < 16 + 16) := by omega
    have hn32 : ¬ (32 ≤ i ∧ i < 32 + 16) := by omega
    have hn48 : ¬ (48 ≤ i ∧ i < 48 + 16) := by omega
    simp only [h0, and_self, hn16, hn32, hn48, ite_true, ite_false, Nat.sub_zero, Nat.zero_add,
               decide_true, Bool.true_and, Bool.or_false]
  · by_cases h2 : i < 32
    · have hn0 : ¬ (0 ≤ i ∧ i < 0 + 16) := by omega
      have h16 : 16 ≤ i ∧ i < 16 + 16 := by omega
      have hsub : i - 16 < 16 := by omega
      have heq : 16 + (i - 16) = i := by omega
      have hn32 : ¬ (32 ≤ i ∧ i < 32 + 16) := by omega
      have hn48 : ¬ (48 ≤ i ∧ i < 48 + 16) := by omega
      simp only [hn0, h16, and_self, hn32, hn48, ite_true, ite_false, hsub, decide_true,
                 Bool.true_and, heq, Bool.false_or, Bool.or_false]
    · by_cases h3 : i < 48
      · have hn0 : ¬ (0 ≤ i ∧ i < 0 + 16) := by omega
        have hn16 : ¬ (16 ≤ i ∧ i < 16 + 16) := by omega
        have h32 : 32 ≤ i ∧ i < 32 + 16 := by omega
        have hsub : i - 32 < 16 := by omega
        have heq : 32 + (i - 32) = i := by omega
        have hn48 : ¬ (48 ≤ i ∧ i < 48 + 16) := by omega
        simp only [hn0, hn16, h32, and_self, hn48, ite_true, ite_false, hsub, decide_true,
                   Bool.true_and, heq, Bool.false_or, Bool.or_false]
      · have hn0 : ¬ (0 ≤ i ∧ i < 0 + 16) := by omega
        have hn16 : ¬ (16 ≤ i ∧ i < 16 + 16) := by omega
        have hn32 : ¬ (32 ≤ i ∧ i < 32 + 16) := by omega
        have h48 : 48 ≤ i ∧ i < 48 + 16 := by omega
        have hsub : i - 48 < 16 := by omega
        have heq : 48 + (i - 48) = i := by omega
        simp only [hn0, hn16, hn32, h48, and_self, ite_true, ite_false, hsub, decide_true,
                   Bool.true_and, heq, Bool.false_or]

/-- Distinct 16-bit lanes have zero bitwise overlap. -/
theorem placeChunk_disjoint (a b : BitVec 16) (hw1 hw2 : HwShift) (hne : hw1 ≠ hw2) :
    placeChunk a hw1 &&& placeChunk b hw2 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero,
             placeChunk_getLsbD _ hw1 i hi, placeChunk_getLsbD _ hw2 i hi]
  by_cases h1 : hw1.shiftAmt ≤ i ∧ i < hw1.shiftAmt + 16
  · have h2 : ¬ (hw2.shiftAmt ≤ i ∧ i < hw2.shiftAmt + 16) := by
      cases hw1 <;> cases hw2
      all_goals first | contradiction | (simp only [HwShift.shiftAmt] at *; omega)
    simp only [h2, ite_false, Bool.and_false]
  · simp only [h1, ite_false, Bool.false_and]

/-- Placing chunk `hw` inside its own lane mask is idempotent. -/
theorem placeChunk_and_laneMask (imm16 : BitVec 16) (hw : HwShift) :
    placeChunk imm16 hw &&& laneMask hw = placeChunk imm16 hw := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, placeChunk_getLsbD _ hw i hi, laneMask_getLsbD hw i hi]
  by_cases h : hw.shiftAmt ≤ i ∧ i < hw.shiftAmt + 16
  · simp only [h, and_self, ite_true, decide_true, Bool.and_true]
  · simp only [h, ite_false, decide_false, Bool.and_false]

/-- Extracting lane `hw` back out of `placeChunk imm16 hw` recovers `imm16` identically. -/
theorem chunk16_placeChunk_same (imm16 : BitVec 16) (hw : HwShift) :
    chunk16 (placeChunk imm16 hw) hw = imm16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [chunk16_getLsbD]
  have hlt64 : hw.shiftAmt + j < 64 := by cases hw <;> simp only [HwShift.shiftAmt] <;> omega
  rw [placeChunk_getLsbD imm16 hw (hw.shiftAmt + j) hlt64]
  have hr : hw.shiftAmt ≤ hw.shiftAmt + j ∧ hw.shiftAmt + j < hw.shiftAmt + 16 := by omega
  simp only [hj, decide_true, Bool.true_and, hr, and_self, ite_true, Nat.add_sub_cancel_left]

/-- Extracting any other lane `hw2 ≠ hw1` from `placeChunk imm16 hw1` yields `0#16`. -/
theorem chunk16_placeChunk_other (imm16 : BitVec 16) (hw1 hw2 : HwShift) (hne : hw1 ≠ hw2) :
    chunk16 (placeChunk imm16 hw1) hw2 = 0#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [chunk16_getLsbD, BitVec.getLsbD_zero]
  have hlt64 : hw2.shiftAmt + j < 64 := by cases hw2 <;> simp only [HwShift.shiftAmt] <;> omega
  rw [placeChunk_getLsbD imm16 hw1 (hw2.shiftAmt + j) hlt64]
  have hdisj : ¬ (hw1.shiftAmt ≤ hw2.shiftAmt + j ∧ hw2.shiftAmt + j < hw1.shiftAmt + 16) := by
    cases hw1 <;> cases hw2
    all_goals first | contradiction | (simp only [HwShift.shiftAmt]; omega)
  simp only [hj, decide_true, Bool.true_and, hdisj, ite_false]

/-- Two 64-bit words are equal if and only if all four 16-bit chunks agree. -/
theorem bitvec64_eq_iff_chunks_eq (a b : BitVec 64) :
    a = b ↔
      chunk16 a .hw0 = chunk16 b .hw0 ∧
      chunk16 a .hw16 = chunk16 b .hw16 ∧
      chunk16 a .hw32 = chunk16 b .hw32 ∧
      chunk16 a .hw48 = chunk16 b .hw48 := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    rw [← reconstruct_four_chunks a, ← reconstruct_four_chunks b, h0, h1, h2, h3]

/-! ## Section 2: Move-Wide Instruction Semantics (`MOVZ`, `MOVK`, `MOVN`) & Execution -/

/-- AArch64 64-bit Move-Wide opcodes. -/
inductive MoveWideOp where
  | movz -- Move wide with zero (`opc = 0b10`)
  | movk -- Move wide with keep (`opc = 0b11`)
  | movn -- Move wide with NOT  (`opc = 0b00`)
  deriving DecidableEq, Repr

/-- Decoded/IR representation of a 64-bit AArch64 Move-Wide instruction. -/
structure MoveWideInst where
  op    : MoveWideOp
  rd    : RegIdx
  imm16 : BitVec 16
  hw    : HwShift
  deriving DecidableEq, Repr

/-- Pure 64-bit register value semantics of a single Move-Wide instruction. -/
def evalMoveWideVal (op : MoveWideOp) (cur : BitVec 64) (imm16 : BitVec 16) (hw : HwShift) :
    BitVec 64 :=
  match op with
  | .movz => placeChunk imm16 hw
  | .movk => (cur &&& ~~~(laneMask hw)) ||| placeChunk imm16 hw
  | .movn => ~~~(placeChunk imm16 hw)

/-- Execute a single Move-Wide instruction on register file `rf`. -/
def execInst (rf : RegFile) (inst : MoveWideInst) : RegFile :=
  let cur := readReg rf inst.rd
  let next := evalMoveWideVal inst.op cur inst.imm16 inst.hw
  writeReg rf inst.rd next

/-- Execute a finite sequence of Move-Wide instructions in program order. -/
def execProg (rf : RegFile) (prog : List MoveWideInst) : RegFile :=
  prog.foldl execInst rf

theorem execProg_nil (rf : RegFile) : execProg rf [] = rf := rfl

theorem execProg_cons (rf : RegFile) (inst : MoveWideInst) (rest : List MoveWideInst) :
    execProg rf (inst :: rest) = execProg (execInst rf inst) rest := rfl

theorem execProg_append (rf : RegFile) (p1 p2 : List MoveWideInst) :
    execProg rf (p1 ++ p2) = execProg (execProg rf p1) p2 := by
  simp [execProg, List.foldl_append]

/-- Every instruction in `prog` targets destination register `rd`. -/
def allTargetReg (rd : RegIdx) (prog : List MoveWideInst) : Bool :=
  prog.all (fun inst => inst.rd == rd)

/-- Frame preservation: a Move-Wide sequence targeting only `rd` never modifies any `r ≠ rd`. -/
theorem execProg_preserves_other_regs (rf : RegFile) (rd r : RegIdx)
    (prog : List MoveWideInst) (hne : r ≠ rd) (htgt : allTargetReg rd prog = true) :
    readReg (execProg rf prog) r = readReg rf r := by
  induction prog generalizing rf with
  | nil => rfl
  | cons inst rest ih =>
    simp only [allTargetReg, List.all_cons, Bool.and_eq_true, beq_iff_eq] at htgt
    rcases htgt with ⟨hinst, hrest⟩
    rw [execProg_cons]
    have hrest_all : allTargetReg rd rest = true := by
      simpa [allTargetReg] using hrest
    rw [ih (execInst rf inst) hrest_all]
    unfold execInst
    rw [hinst]
    exact readReg_writeReg_other rf rd r _ hne

/-- `MOVK` at lane `hw` sets lane `hw` to `imm16` identically. -/
theorem chunk16_movk_same (cur : BitVec 64) (imm16 : BitVec 16) (hw : HwShift) :
    chunk16 (evalMoveWideVal .movk cur imm16 hw) hw = imm16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [chunk16_getLsbD]
  have hlt64 : hw.shiftAmt + j < 64 := by cases hw <;> simp only [HwShift.shiftAmt] <;> omega
  have hr : hw.shiftAmt ≤ hw.shiftAmt + j ∧ hw.shiftAmt + j < hw.shiftAmt + 16 := by omega
  simp only [evalMoveWideVal, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             laneMask_getLsbD hw _ hlt64, placeChunk_getLsbD imm16 hw _ hlt64,
             hlt64, hj, hr, and_self, decide_true, ite_true, Bool.true_and, Bool.not_true,
             Bool.and_false, Bool.false_or, Nat.add_sub_cancel_left]

/-- `MOVK` at lane `hw1` preserves every other lane `hw2 ≠ hw1` bit-for-bit. -/
theorem chunk16_movk_other (cur : BitVec 64) (imm16 : BitVec 16) (hw1 hw2 : HwShift)
    (hne : hw1 ≠ hw2) :
    chunk16 (evalMoveWideVal .movk cur imm16 hw1) hw2 = chunk16 cur hw2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [chunk16_getLsbD, chunk16_getLsbD]
  have hlt64 : hw2.shiftAmt + j < 64 := by cases hw2 <;> simp only [HwShift.shiftAmt] <;> omega
  have hdisj : ¬ (hw1.shiftAmt ≤ hw2.shiftAmt + j ∧ hw2.shiftAmt + j < hw1.shiftAmt + 16) := by
    cases hw1 <;> cases hw2
    all_goals first | contradiction | (simp only [HwShift.shiftAmt]; omega)
  simp only [evalMoveWideVal, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             laneMask_getLsbD hw1 _ hlt64, placeChunk_getLsbD imm16 hw1 _ hlt64,
             hlt64, hj, hdisj, decide_true, decide_false, ite_false, Bool.true_and,
             Bool.not_false, Bool.and_true, Bool.or_false]

/-- If lane `hw` of `cur` is already `0#16`, `MOVK` with `#0` at `hw` is a bit-exact no-op. -/
theorem movk_zero_noop (cur : BitVec 64) (hw : HwShift) (hz : chunk16 cur hw = 0#16) :
    evalMoveWideVal .movk cur 0#16 hw = cur := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [evalMoveWideVal, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             laneMask_getLsbD hw i hi, placeChunk_getLsbD 0#16 hw i hi, hi, decide_true,
             Bool.true_and]
  by_cases h : hw.shiftAmt ≤ i ∧ i < hw.shiftAmt + 16
  · have hsub : i - hw.shiftAmt < 16 := by omega
    have hbit := congrArg (fun x => x.getLsbD (i - hw.shiftAmt)) hz
    rw [chunk16_getLsbD, BitVec.getLsbD_zero] at hbit
    have heq : hw.shiftAmt + (i - hw.shiftAmt) = i := by omega
    simp only [hsub, decide_true, Bool.true_and, heq] at hbit
    simp only [h, and_self, decide_true, Bool.not_true, Bool.and_false, ite_true,
               BitVec.getLsbD_zero, Bool.or_false, hbit]
  · simp only [h, decide_false, Bool.not_false, Bool.and_true, ite_false, Bool.or_false]

/-- `MOVN` with `~~~c0` at `LSL #0` reconstructs any `w` whose upper 48 bits are all `1`s. -/
theorem movn_low16_exact (w : BitVec 64)
    (h1 : chunk16 w .hw16 = 0xFFFF#16)
    (h2 : chunk16 w .hw32 = 0xFFFF#16)
    (h3 : chunk16 w .hw48 = 0xFFFF#16) :
    evalMoveWideVal .movn 0#64 (~~~(chunk16 w .hw0)) .hw0 = w := by
  have hall : (0xFFFF#16 : BitVec 16) = BitVec.allOnes 16 := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [evalMoveWideVal, BitVec.getLsbD_not, placeChunk_getLsbD _ .hw0 i hi,
             HwShift.shiftAmt, hi, decide_true, Bool.true_and]
  by_cases h0 : i < 16
  · have hr0 : 0 ≤ i ∧ i < 0 + 16 := by omega
    simp only [hr0, and_self, ite_true, Nat.sub_zero, chunk16_getLsbD,
               HwShift.shiftAmt, decide_true, Bool.true_and, Nat.zero_add, Bool.not_not]
  · have hnr0 : ¬ (0 ≤ i ∧ i < 0 + 16) := by omega
    simp only [hnr0, ite_false, Bool.not_false]
    by_cases h16 : i < 32
    · have hsub : i - 16 < 16 := by omega
      have hbit := congrArg (fun x => x.getLsbD (i - 16)) h1
      rw [chunk16_getLsbD, hall, BitVec.getLsbD_allOnes] at hbit
      have heq : 16 + (i - 16) = i := by omega
      simp only [HwShift.shiftAmt, hsub, decide_true, Bool.true_and, heq] at hbit
      exact hbit.symm
    · by_cases h32 : i < 48
      · have hsub : i - 32 < 16 := by omega
        have hbit := congrArg (fun x => x.getLsbD (i - 32)) h2
        rw [chunk16_getLsbD, hall, BitVec.getLsbD_allOnes] at hbit
        have heq : 32 + (i - 32) = i := by omega
        simp only [HwShift.shiftAmt, hsub, decide_true, Bool.true_and, heq] at hbit
        exact hbit.symm
      · have hsub : i - 48 < 16 := by omega
        have hbit := congrArg (fun x => x.getLsbD (i - 48)) h3
        rw [chunk16_getLsbD, hall, BitVec.getLsbD_allOnes] at hbit
        have heq : 48 + (i - 48) = i := by omega
        simp only [HwShift.shiftAmt, hsub, decide_true, Bool.true_and, heq] at hbit
        exact hbit.symm

/-- Four-step `MOVZ` + `MOVK` (`0 / 16 / 32 / 48`) value algebra reconstructs any `w : BitVec 64`. -/
theorem movz_movk4_val_exact (w : BitVec 64) :
    let v0 := evalMoveWideVal .movz 0#64 (chunk16 w .hw0) .hw0
    let v1 := evalMoveWideVal .movk v0 (chunk16 w .hw16) .hw16
    let v2 := evalMoveWideVal .movk v1 (chunk16 w .hw32) .hw32
    let v3 := evalMoveWideVal .movk v2 (chunk16 w .hw48) .hw48
    v3 = w := by
  dsimp only
  rw [bitvec64_eq_iff_chunks_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [chunk16_movk_other _ _ .hw48 .hw0 (by decide),
        chunk16_movk_other _ _ .hw32 .hw0 (by decide),
        chunk16_movk_other _ _ .hw16 .hw0 (by decide)]
    exact chunk16_placeChunk_same (chunk16 w .hw0) .hw0
  · rw [chunk16_movk_other _ _ .hw48 .hw16 (by decide),
        chunk16_movk_other _ _ .hw32 .hw16 (by decide)]
    exact chunk16_movk_same _ (chunk16 w .hw16) .hw16
  · rw [chunk16_movk_other _ _ .hw48 .hw32 (by decide)]
    exact chunk16_movk_same _ (chunk16 w .hw32) .hw32
  · exact chunk16_movk_same _ (chunk16 w .hw48) .hw48

/-! ## Section 3: CODEX B3 64-Bit Immediate Materializers & Exact Reconstruction -/

/-- Helper mirroring `ew_k` in `zed/backend/arm64_full/lower_ops.zed`:
    append `MOVK rd, #c, LSL #hw` iff `c ≠ 0#16`. -/
def emitMovkIfNonZero (rd : RegIdx) (c : BitVec 16) (hw : HwShift) : List MoveWideInst :=
  if c == 0#16 then [] else [{ op := .movk, rd := rd, imm16 := c, hw := hw }]

/-- Canonical 4-instruction `MOVZ` + 3×`MOVK` materializer (mirrors `interval_set.zed`). -/
def emitMovImm64Full4 (rd : RegIdx) (w : BitVec 64) : List MoveWideInst :=
  [ { op := .movz, rd := rd, imm16 := chunk16 w .hw0,  hw := .hw0  }
  , { op := .movk, rd := rd, imm16 := chunk16 w .hw16, hw := .hw16 }
  , { op := .movk, rd := rd, imm16 := chunk16 w .hw32, hw := .hw32 }
  , { op := .movk, rd := rd, imm16 := chunk16 w .hw48, hw := .hw48 } ]

/-- Zero-eliding `MOVZ` + nonzero `MOVK` materializer (mirrors `lower_ops.zed` `else` branch). -/
def emitMovImm64Compact (rd : RegIdx) (w : BitVec 64) : List MoveWideInst :=
  [{ op := .movz, rd := rd, imm16 := chunk16 w .hw0, hw := .hw0 }] ++
  emitMovkIfNonZero rd (chunk16 w .hw16) .hw16 ++
  emitMovkIfNonZero rd (chunk16 w .hw32) .hw32 ++
  emitMovkIfNonZero rd (chunk16 w .hw48) .hw48

/-- Full CODEX B3 `emit_mov_imm64` materializer (mirrors `zed/backend/arm64_full/lower_ops.zed`):
    uses a single `MOVN` when the upper 48 bits are all ones (`[-65536, -1]`), and otherwise
    emits `MOVZ` at `LSL #0` followed by `MOVK` for every nonzero upper 16-bit chunk. -/
def emitMovImm64 (rd : RegIdx) (w : BitVec 64) : List MoveWideInst :=
  if chunk16 w .hw16 == 0xFFFF#16 && chunk16 w .hw32 == 0xFFFF#16 &&
     chunk16 w .hw48 == 0xFFFF#16 then
    [{ op := .movn, rd := rd, imm16 := ~~~(chunk16 w .hw0), hw := .hw0 }]
  else
    emitMovImm64Compact rd w

/-- Every instruction in `emitMovImm64Full4` targets `rd`. -/
theorem emitMovImm64Full4_targets (rd : RegIdx) (w : BitVec 64) :
    allTargetReg rd (emitMovImm64Full4 rd w) = true := by
  simp [allTargetReg, emitMovImm64Full4]

/-- Every instruction in `emitMovkIfNonZero` targets `rd`. -/
theorem emitMovkIfNonZero_targets (rd : RegIdx) (c : BitVec 16) (hw : HwShift) :
    allTargetReg rd (emitMovkIfNonZero rd c hw) = true := by
  unfold emitMovkIfNonZero allTargetReg
  split <;> simp

/-- Every instruction in `emitMovImm64Compact` targets `rd`. -/
theorem emitMovImm64Compact_targets (rd : RegIdx) (w : BitVec 64) :
    allTargetReg rd (emitMovImm64Compact rd w) = true := by
  simp only [emitMovImm64Compact, allTargetReg, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp
  · exact emitMovkIfNonZero_targets rd _ _
  · exact emitMovkIfNonZero_targets rd _ _
  · exact emitMovkIfNonZero_targets rd _ _

/-- Every instruction in `emitMovImm64` targets `rd`. -/
theorem emitMovImm64_targets (rd : RegIdx) (w : BitVec 64) :
    allTargetReg rd (emitMovImm64 rd w) = true := by
  unfold emitMovImm64
  by_cases hneg : chunk16 w .hw16 == 0xFFFF#16 && chunk16 w .hw32 == 0xFFFF#16 &&
                  chunk16 w .hw48 == 0xFFFF#16
  · simp [hneg, allTargetReg]
  · simp [hneg, emitMovImm64Compact_targets rd w]

/-- Exact 64-bit reconstruction for `emitMovImm64Full4` across all `w : BitVec 64`. -/
theorem emitMovImm64Full4_exact (rf : RegFile) (rd : RegIdx) (w : BitVec 64) (hrd : rd ≠ xzr) :
    readReg (execProg rf (emitMovImm64Full4 rd w)) rd = w := by
  simp only [emitMovImm64Full4, execProg_cons, execProg_nil, execInst]
  rw [readReg_writeReg_same _ rd _ hrd]
  rw [readReg_writeReg_same _ rd _ hrd]
  rw [readReg_writeReg_same _ rd _ hrd]
  rw [readReg_writeReg_same _ rd _ hrd]
  exact movz_movk4_val_exact w

/-- Executing `emitMovkIfNonZero` when lane `hw` is currently `0#16` is bit-identical to
    unconditionally executing `MOVK rd, #c, LSL #hw`. -/
theorem exec_emitMovkIfNonZero_eq_movk (rf : RegFile) (rd : RegIdx) (c : BitVec 16) (hw : HwShift)
    (hrd : rd ≠ xzr) (hz : chunk16 (readReg rf rd) hw = 0#16) :
    readReg (execProg rf (emitMovkIfNonZero rd c hw)) rd =
      evalMoveWideVal .movk (readReg rf rd) c hw := by
  unfold emitMovkIfNonZero
  by_cases hc : c == 0#16
  · have hc0 : c = 0#16 := beq_iff_eq.mp hc
    simp only [hc, ite_true, execProg_nil]
    rw [hc0, movk_zero_noop (readReg rf rd) hw hz]
  · have hcf : (c == 0#16) = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false, execProg_cons, execProg_nil, execInst]
    exact readReg_writeReg_same rf rd _ hrd

/-- Exact 64-bit reconstruction for `emitMovImm64Compact` across all `w : BitVec 64`. -/
theorem emitMovImm64Compact_exact (rf : RegFile) (rd : RegIdx) (w : BitVec 64) (hrd : rd ≠ xzr) :
    readReg (execProg rf (emitMovImm64Compact rd w)) rd = w := by
  unfold emitMovImm64Compact
  rw [execProg_append, execProg_append, execProg_append]
  let rf0 := execProg rf [{ op := .movz, rd := rd, imm16 := chunk16 w .hw0, hw := .hw0 }]
  have hrf0 : readReg rf0 rd = placeChunk (chunk16 w .hw0) .hw0 := by
    simp only [rf0, execProg_cons, execProg_nil, execInst, evalMoveWideVal]
    exact readReg_writeReg_same rf rd _ hrd
  have hz1 : chunk16 (readReg rf0 rd) .hw16 = 0#16 := by
    rw [hrf0]
    exact chunk16_placeChunk_other (chunk16 w .hw0) .hw0 .hw16 (by decide)
  let rf1 := execProg rf0 (emitMovkIfNonZero rd (chunk16 w .hw16) .hw16)
  have hrf1 : readReg rf1 rd = evalMoveWideVal .movk (readReg rf0 rd) (chunk16 w .hw16) .hw16 :=
    exec_emitMovkIfNonZero_eq_movk rf0 rd (chunk16 w .hw16) .hw16 hrd hz1
  have hz2 : chunk16 (readReg rf1 rd) .hw32 = 0#16 := by
    rw [hrf1, chunk16_movk_other _ _ .hw16 .hw32 (by decide), hrf0]
    exact chunk16_placeChunk_other (chunk16 w .hw0) .hw0 .hw32 (by decide)
  let rf2 := execProg rf1 (emitMovkIfNonZero rd (chunk16 w .hw32) .hw32)
  have hrf2 : readReg rf2 rd = evalMoveWideVal .movk (readReg rf1 rd) (chunk16 w .hw32) .hw32 :=
    exec_emitMovkIfNonZero_eq_movk rf1 rd (chunk16 w .hw32) .hw32 hrd hz2
  have hz3 : chunk16 (readReg rf2 rd) .hw48 = 0#16 := by
    rw [hrf2, chunk16_movk_other _ _ .hw32 .hw48 (by decide),
        hrf1, chunk16_movk_other _ _ .hw16 .hw48 (by decide), hrf0]
    exact chunk16_placeChunk_other (chunk16 w .hw0) .hw0 .hw48 (by decide)
  have hrf3 :
      readReg (execProg rf2 (emitMovkIfNonZero rd (chunk16 w .hw48) .hw48)) rd =
        evalMoveWideVal .movk (readReg rf2 rd) (chunk16 w .hw48) .hw48 :=
    exec_emitMovkIfNonZero_eq_movk rf2 rd (chunk16 w .hw48) .hw48 hrd hz3
  change readReg (execProg rf2 (emitMovkIfNonZero rd (chunk16 w .hw48) .hw48)) rd = w
  rw [hrf3, hrf2, hrf1, hrf0]
  exact movz_movk4_val_exact w

/-- Exact 64-bit reconstruction for the full CODEX B3 emitter `emitMovImm64` across all `w : BitVec 64`. -/
theorem emitMovImm64_exact (rf : RegFile) (rd : RegIdx) (w : BitVec 64) (hrd : rd ≠ xzr) :
    readReg (execProg rf (emitMovImm64 rd w)) rd = w := by
  unfold emitMovImm64
  by_cases hneg : chunk16 w .hw16 == 0xFFFF#16 && chunk16 w .hw32 == 0xFFFF#16 &&
                  chunk16 w .hw48 == 0xFFFF#16
  · simp only [hneg, ite_true, execProg_cons, execProg_nil, execInst]
    rw [readReg_writeReg_same rf rd _ hrd]
    simp only [Bool.and_eq_true, beq_iff_eq] at hneg
    rcases hneg with ⟨⟨h1, h2⟩, h3⟩
    exact movn_low16_exact w h1 h2 h3
  · have hnegf : (chunk16 w .hw16 == 0xFFFF#16 && chunk16 w .hw32 == 0xFFFF#16 &&
                  chunk16 w .hw48 == 0xFFFF#16) = false := Bool.eq_false_iff.mpr hneg
    simp only [hnegf, Bool.false_eq_true, ite_false]
    exact emitMovImm64Compact_exact rf rd w hrd

/-- Frame preservation for `emitMovImm64`: all registers `r ≠ rd` are untouched. -/
theorem emitMovImm64_preserves_other_regs (rf : RegFile) (rd r : RegIdx) (w : BitVec 64)
    (hne : r ≠ rd) :
    readReg (execProg rf (emitMovImm64 rd w)) r = readReg rf r :=
  execProg_preserves_other_regs rf rd r (emitMovImm64 rd w) hne (emitMovImm64_targets rd w)

/-- Instruction count invariant: `emitMovImm64` always emits between 1 and 4 instructions. -/
theorem emitMovImm64_length_bounds (rd : RegIdx) (w : BitVec 64) :
    1 ≤ (emitMovImm64 rd w).length ∧ (emitMovImm64 rd w).length ≤ 4 := by
  unfold emitMovImm64
  by_cases hneg : chunk16 w .hw16 == 0xFFFF#16 && chunk16 w .hw32 == 0xFFFF#16 &&
                  chunk16 w .hw48 == 0xFFFF#16
  · simp [hneg]
  · have hnegf : (chunk16 w .hw16 == 0xFFFF#16 && chunk16 w .hw32 == 0xFFFF#16 &&
                  chunk16 w .hw48 == 0xFFFF#16) = false := Bool.eq_false_iff.mpr hneg
    simp only [hnegf, Bool.false_eq_true, ite_false]
    unfold emitMovImm64Compact emitMovkIfNonZero
    by_cases h1 : chunk16 w .hw16 == 0#16 <;>
    by_cases h2 : chunk16 w .hw32 == 0#16 <;>
    by_cases h3 : chunk16 w .hw48 == 0#16 <;>
    simp [h1, h2, h3]

/-- Zero aliasing / injectivity across all `2^64` values:
    two 64-bit immediates materialize to the same value in `rd ≠ xzr` iff they are identical. -/
theorem emitMovImm64_injective (rf1 rf2 : RegFile) (rd : RegIdx) (w1 w2 : BitVec 64)
    (hrd : rd ≠ xzr)
    (heq : readReg (execProg rf1 (emitMovImm64 rd w1)) rd =
           readReg (execProg rf2 (emitMovImm64 rd w2)) rd) :
    w1 = w2 := by
  rw [emitMovImm64_exact rf1 rd w1 hrd, emitMovImm64_exact rf2 rd w2 hrd] at heq
  exact heq

/-- Naive single-`MOVZ` 16-bit truncation model (the CODEX B3 defect class). -/
def buggySingleMovz (rd : RegIdx) (w : BitVec 64) : List MoveWideInst :=
  [{ op := .movz, rd := rd, imm16 := chunk16 w .hw0, hw := .hw0 }]

/-- Zero silent 16-bit truncation theorem:
    for ANY `w : BitVec 64` whose upper 48 bits are nonzero (`w >>> 16 ≠ 0`),
    `emitMovImm64` reproduces `w` exactly and NEVER collapses to the truncated 16-bit `MOVZ` value. -/
theorem emitMovImm64_no_silent_truncation (rf : RegFile) (rd : RegIdx) (w : BitVec 64)
    (hrd : rd ≠ xzr) (hhi : w >>> 16 ≠ 0#64) :
    readReg (execProg rf (emitMovImm64 rd w)) rd = w ∧
    readReg (execProg rf (emitMovImm64 rd w)) rd ≠
      readReg (execProg rf (buggySingleMovz rd w)) rd := by
  have hexact := emitMovImm64_exact rf rd w hrd
  refine ⟨hexact, ?_⟩
  rw [hexact]
  simp only [buggySingleMovz, execProg_cons, execProg_nil, execInst, evalMoveWideVal]
  rw [readReg_writeReg_same rf rd _ hrd]
  intro htrunc
  apply hhi
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
  by_cases hlt : 16 + i < 64
  · have hbit := congrArg (fun x => x.getLsbD (16 + i)) htrunc
    rw [placeChunk_getLsbD (chunk16 w .hw0) .hw0 (16 + i) hlt] at hbit
    have hout : ¬ (0 ≤ 16 + i ∧ 16 + i < 0 + 16) := by omega
    simp only [HwShift.shiftAmt, hout, ite_false] at hbit
    exact hbit
  · exact BitVec.getLsbD_of_ge w (16 + i) (Nat.le_of_not_lt hlt)

/-! ## Section 4: AArch64 32-Bit Machine-Word Encoding, Decoding & Range Guards -/

/-- Architectural 32-bit base opcode words for 64-bit (`sf=1`) Move-Wide instructions
    (matches `zed/backend/abi/inst_consts.zed` and `zed/backend/arm64_full/encode.zed`). -/
def A64_BASE_MOVN : BitVec 32 := 0x92800000#32
def A64_BASE_MOVZ : BitVec 32 := 0xD2800000#32
def A64_BASE_MOVK : BitVec 32 := 0xF2800000#32

/-- Base 32-bit opcode word for each `MoveWideOp`. -/
def MoveWideOp.baseWord : MoveWideOp → BitVec 32
  | .movn => A64_BASE_MOVN
  | .movz => A64_BASE_MOVZ
  | .movk => A64_BASE_MOVK

/-- Encode a 64-bit AArch64 Move-Wide instruction into its exact 32-bit machine word:
    `[31]=1 (sf) | [30:29]=opc | [28:23]=100101 | [22:21]=hw | [20:5]=imm16 | [4:0]=rd`. -/
def encodeMoveWide (inst : MoveWideInst) : BitVec 32 :=
  inst.op.baseWord |||
  ((BitVec.setWidth 32 inst.hw.toBits) <<< 21) |||
  ((BitVec.setWidth 32 inst.imm16) <<< 5) |||
  (BitVec.setWidth 32 (BitVec.ofNat 5 inst.rd.val))

/-- Fail-closed 32-bit AArch64 Move-Wide decoder:
    verifies `sf = 1`, fixed bits `[28:23] = 0b100101`, and rejects reserved `opc = 0b01`. -/
def decodeMoveWide (word : BitVec 32) : Option MoveWideInst :=
  let top9 := word &&& 0xFF800000#32
  let op? : Option MoveWideOp :=
    if top9 == A64_BASE_MOVN then some .movn
    else if top9 == A64_BASE_MOVZ then some .movz
    else if top9 == A64_BASE_MOVK then some .movk
    else none
  match op? with
  | none => none
  | some op =>
    let hwBits : BitVec 2 := BitVec.setWidth 2 (word >>> 21)
    let imm16  : BitVec 16 := BitVec.setWidth 16 (word >>> 5)
    let rdNat  : Nat := (word &&& 0x1F#32).toNat
    if hlt : rdNat < 32 then
      some { op := op, rd := ⟨rdNat, hlt⟩, imm16 := imm16, hw := HwShift.ofBits hwBits }
    else
      none

/-- Bit-level helper: `op.baseWord` has zero bits below bit 23. -/
private theorem baseWord_low23_false (op : MoveWideOp) (i : Nat) (hi : i < 23) :
    op.baseWord.getLsbD i = false := by
  have hmask : ∀ k : Fin 23,
      ((0x92800000#32 : BitVec 32).getLsbD k.val = false ∧
       (0xD2800000#32 : BitVec 32).getLsbD k.val = false ∧
       (0xF2800000#32 : BitVec 32).getLsbD k.val = false) := by decide
  have hk := hmask ⟨i, hi⟩
  cases op
  · exact hk.2.1
  · exact hk.2.2
  · exact hk.1

/-- Bit-level helper: `0xFF800000#32` has bit `i` equal to `decide (23 ≤ i)`. -/
private theorem maskTop9_getLsbD (i : Nat) (hi : i < 32) :
    (0xFF800000#32 : BitVec 32).getLsbD i = decide (23 ≤ i) := by
  have h : ∀ k : Fin 32, (0xFF800000#32 : BitVec 32).getLsbD k.val = decide (23 ≤ k.val) := by
    decide
  exact h ⟨i, hi⟩

/-- Bit-level helper: `0x1F#32` has bit `i` equal to `decide (i < 5)`. -/
private theorem maskLow5_getLsbD (i : Nat) (hi : i < 32) :
    (0x1F#32 : BitVec 32).getLsbD i = decide (i < 5) := by
  have h : ∀ k : Fin 32, (0x1F#32 : BitVec 32).getLsbD k.val = decide (k.val < 5) := by
    decide
  exact h ⟨i, hi⟩

/-- Helper lemma: top 9 bits of `encodeMoveWide inst` equal `inst.op.baseWord`. -/
private theorem encodeMoveWide_top9 (op : MoveWideOp) (hw : HwShift) (imm16 : BitVec 16)
    (rd5 : BitVec 5) :
    ((op.baseWord |||
      ((BitVec.setWidth 32 hw.toBits) <<< 21) |||
      ((BitVec.setWidth 32 imm16) <<< 5) |||
      (BitVec.setWidth 32 rd5)) &&& 0xFF800000#32) = op.baseWord := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, maskTop9_getLsbD i hi]
  by_cases h23 : 23 ≤ i
  · have hhw : 2 ≤ i - 21 := by omega
    have himm : 16 ≤ i - 5 := by omega
    have hrd : 5 ≤ i := by omega
    simp only [h23, decide_true, Bool.and_true, BitVec.getLsbD_or,
               BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi,
               BitVec.getLsbD_of_ge hw.toBits _ hhw,
               BitVec.getLsbD_of_ge imm16 _ himm,
               BitVec.getLsbD_of_ge rd5 _ hrd,
               Bool.and_false, Bool.or_false]
  · have hlt23 : i < 23 := by omega
    simp only [h23, decide_false, Bool.and_false, baseWord_low23_false op i hlt23]

/-- Helper lemma: `hw` field extraction from `encodeMoveWide`. -/
private theorem encodeMoveWide_hw (op : MoveWideOp) (hw : HwShift) (imm16 : BitVec 16)
    (rd5 : BitVec 5) :
    BitVec.setWidth 2 ((op.baseWord |||
      ((BitVec.setWidth 32 hw.toBits) <<< 21) |||
      ((BitVec.setWidth 32 imm16) <<< 5) |||
      (BitVec.setWidth 32 rd5)) >>> 21) = hw.toBits := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hlt23 : 21 + j < 23 := by omega
  have hlt32 : 21 + j < 32 := by omega
  have himm : 16 ≤ (21 + j) - 5 := by omega
  have hrd : 5 ≤ 21 + j := by omega
  have hsub : (21 + j) - 21 = j := by omega
  have hj32 : j < 32 := by omega
  have hnlt21 : ¬ (21 + j < 21) := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
             BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and, hlt32, hsub, hj32,
             hnlt21, decide_false, Bool.not_false,
             baseWord_low23_false op (21 + j) hlt23,
             BitVec.getLsbD_of_ge imm16 _ himm,
             BitVec.getLsbD_of_ge rd5 _ hrd,
             Bool.and_false, Bool.false_or, Bool.or_false]

/-- Helper lemma: `imm16` field extraction from `encodeMoveWide`. -/
private theorem encodeMoveWide_imm16 (op : MoveWideOp) (hw : HwShift) (imm16 : BitVec 16)
    (rd5 : BitVec 5) :
    BitVec.setWidth 16 ((op.baseWord |||
      ((BitVec.setWidth 32 hw.toBits) <<< 21) |||
      ((BitVec.setWidth 32 imm16) <<< 5) |||
      (BitVec.setWidth 32 rd5)) >>> 5) = imm16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hlt23 : 5 + j < 23 := by omega
  have hlt32 : 5 + j < 32 := by omega
  have hlt21 : 5 + j < 21 := by omega
  have hnlt5 : ¬ (5 + j < 5) := by omega
  have hsub5 : (5 + j) - 5 = j := by omega
  have hrd : 5 ≤ 5 + j := by omega
  have hj32 : j < 32 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
             BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and, hlt32, hlt21, hnlt5,
             decide_false, Bool.not_true, Bool.not_false, hsub5, hj32,
             baseWord_low23_false op (5 + j) hlt23,
             BitVec.getLsbD_of_ge rd5 _ hrd,
             Bool.false_and, Bool.false_or, Bool.or_false]

/-- Helper lemma: `rd` field extraction from `encodeMoveWide`. -/
private theorem encodeMoveWide_rd (op : MoveWideOp) (hw : HwShift) (imm16 : BitVec 16)
    (rd5 : BitVec 5) :
    ((op.baseWord |||
      ((BitVec.setWidth 32 hw.toBits) <<< 21) |||
      ((BitVec.setWidth 32 imm16) <<< 5) |||
      (BitVec.setWidth 32 rd5)) &&& 0x1F#32) = BitVec.setWidth 32 rd5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, maskLow5_getLsbD i hi]
  by_cases h5 : i < 5
  · have hlt23 : i < 23 := by omega
    have hlt21 : i < 21 := by omega
    simp only [h5, decide_true, Bool.and_true, BitVec.getLsbD_or,
               BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, hlt21,
               Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or,
               baseWord_low23_false op i hlt23]
  · have hge5 : 5 ≤ i := by omega
    simp only [h5, decide_false, Bool.and_false, BitVec.getLsbD_setWidth, hi, decide_true,
               BitVec.getLsbD_of_ge rd5 i hge5]

/-- Exact encode-then-decode round-trip theorem for every Move-Wide instruction. -/
theorem decode_encode_roundtrip (inst : MoveWideInst) :
    decodeMoveWide (encodeMoveWide inst) = some inst := by
  rcases inst with ⟨op, rd, imm16, hw⟩
  unfold decodeMoveWide encodeMoveWide
  dsimp only
  rw [encodeMoveWide_top9, encodeMoveWide_hw, encodeMoveWide_imm16, encodeMoveWide_rd]
  have hval : (BitVec.setWidth 32 (BitVec.ofNat 5 rd.val)).toNat = rd.val := by
    have hr := rd.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hlt : (BitVec.setWidth 32 (BitVec.ofNat 5 rd.val)).toNat < 32 := by
    rw [hval]; exact rd.isLt
  have hrd_eq : (⟨(BitVec.setWidth 32 (BitVec.ofNat 5 rd.val)).toNat, hlt⟩ : RegIdx) = rd := by
    apply Fin.ext
    exact hval
  have hzn : (A64_BASE_MOVZ == A64_BASE_MOVN) = false := by decide
  have hkn : (A64_BASE_MOVK == A64_BASE_MOVN) = false := by decide
  have hkz : (A64_BASE_MOVK == A64_BASE_MOVZ) = false := by decide
  cases op
  · simp only [MoveWideOp.baseWord, hzn, Bool.false_eq_true, ite_false, beq_self_eq_true,
               ite_true, HwShift.ofBits_toBits, hlt, dite_true, hrd_eq]
  · simp only [MoveWideOp.baseWord, hkn, hkz, Bool.false_eq_true, ite_false, beq_self_eq_true,
               ite_true, HwShift.ofBits_toBits, hlt, dite_true, hrd_eq]
  · simp only [MoveWideOp.baseWord, beq_self_eq_true, ite_true,
               HwShift.ofBits_toBits, hlt, dite_true, hrd_eq]

/-- Injectivity of `encodeMoveWide`: distinct instructions always produce distinct 32-bit words. -/
theorem encodeMoveWide_injective (i1 i2 : MoveWideInst)
    (h : encodeMoveWide i1 = encodeMoveWide i2) : i1 = i2 := by
  have h1 := decode_encode_roundtrip i1
  have h2 := decode_encode_roundtrip i2
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- Fail-closed integer-range Move-Wide encoder mirroring `zed/backend/abi/inst_arm64.zed`:
    rejects out-of-range registers (`rd ∉ [0, 31]`), out-of-range 16-bit immediates
    (`imm ∉ [0, 65535]`), and invalid shift counts (`shift ∉ {0, 16, 32, 48}`). -/
def encodeCheckedImm16 (op : MoveWideOp) (rd : Int) (imm : Int) (shift : Int) :
    Option (BitVec 32) :=
  if h_rd : 0 ≤ rd ∧ rd < 32 then
    if 0 ≤ imm ∧ imm ≤ 65535 then
      match HwShift.ofShiftInt? shift with
      | none => none
      | some hw =>
        let rdFin : RegIdx := ⟨rd.toNat, by omega⟩
        let imm16 : BitVec 16 := BitVec.ofNat 16 imm.toNat
        some (encodeMoveWide { op := op, rd := rdFin, imm16 := imm16, hw := hw })
    else
      none
  else
    none

theorem encodeCheckedImm16_rejects_gt_u16 (op : MoveWideOp) (rd imm shift : Int)
    (hgt : imm > 65535) :
    encodeCheckedImm16 op rd imm shift = none := by
  unfold encodeCheckedImm16
  split
  · split
    · omega
    · rfl
  · rfl

theorem encodeCheckedImm16_rejects_neg (op : MoveWideOp) (rd imm shift : Int)
    (hneg : imm < 0) :
    encodeCheckedImm16 op rd imm shift = none := by
  unfold encodeCheckedImm16
  split
  · split
    · omega
    · rfl
  · rfl

theorem encodeCheckedImm16_rejects_bad_shift (op : MoveWideOp) (rd imm shift : Int)
    (h0 : shift ≠ 0) (h16 : shift ≠ 16) (h32 : shift ≠ 32) (h48 : shift ≠ 48) :
    encodeCheckedImm16 op rd imm shift = none := by
  unfold encodeCheckedImm16
  split
  · split
    · have hnone : HwShift.ofShiftInt? shift = none := by
        unfold HwShift.ofShiftInt?
        split <;> first | rfl | contradiction
      simp [hnone]
    · rfl
  · rfl

/-- Decode a list of 32-bit machine words fail-closed (`none` if any word fails decoding). -/
def decodeProg : List (BitVec 32) → Option (List MoveWideInst)
  | [] => some []
  | w :: ws =>
    match decodeMoveWide w, decodeProg ws with
    | some inst, some rest => some (inst :: rest)
    | _, _ => none

theorem decodeProg_map_encode (prog : List MoveWideInst) :
    decodeProg (prog.map encodeMoveWide) = some prog := by
  induction prog with
  | nil => rfl
  | cons inst rest ih =>
    simp [decodeProg, decode_encode_roundtrip, ih]

/-! ## Section 5: Fail-Closed Sequence Verifier & Master Combined Soundness -/

/-- Decidable fail-closed verifier for an AArch64 64-bit immediate materialization sequence.
    Checks:
      1. `rd ≠ xzr` (writing `XZR` can never materialize nonzero values)
      2. `1 ≤ prog.length ≤ 4` (bounded Move-Wide sequence)
      3. Every instruction targets `rd` (frame preservation)
      4. Executing `prog` from all-zeros (`0#64`) AND all-ones (`0xFFFF_FFFF_FFFF_FFFF#64`)
         both produce `target` (ensures independence from prior `rd` bits, catching
         missing `MOVZ`/`MOVN` initialization such as starting with `MOVK`). -/
def verifyMovImm64Seq (rd : RegIdx) (target : BitVec 64) (prog : List MoveWideInst) : Bool :=
  (rd != xzr) &&
  (1 ≤ prog.length) &&
  (prog.length ≤ 4) &&
  allTargetReg rd prog &&
  (readReg (execProg (fun _ => 0#64) prog) rd == target) &&
  (readReg (execProg (fun _ => 0xFFFFFFFFFFFFFFFF#64) prog) rd == target)

/-- Pure register-value fold over a Move-Wide instruction sequence targeting a single register. -/
private def evalSeqVal (prog : List MoveWideInst) (init : BitVec 64) : BitVec 64 :=
  prog.foldl (fun cur inst => evalMoveWideVal inst.op cur inst.imm16 inst.hw) init

private theorem evalSeqVal_cons (inst : MoveWideInst) (rest : List MoveWideInst) (init : BitVec 64) :
    evalSeqVal (inst :: rest) init =
      evalSeqVal rest (evalMoveWideVal inst.op init inst.imm16 inst.hw) := rfl

private theorem execProg_readReg_eq_evalSeqVal (rf : RegFile) (rd : RegIdx)
    (prog : List MoveWideInst) (hrd : rd ≠ xzr) (htgt : allTargetReg rd prog = true) :
    readReg (execProg rf prog) rd = evalSeqVal prog (readReg rf rd) := by
  induction prog generalizing rf with
  | nil => rfl
  | cons inst rest ih =>
    simp only [allTargetReg, List.all_cons, Bool.and_eq_true, beq_iff_eq] at htgt
    rcases htgt with ⟨hinst, hrest⟩
    have hrest_all : allTargetReg rd rest = true := by
      simpa [allTargetReg] using hrest
    rw [execProg_cons, ih (execInst rf inst) hrest_all, evalSeqVal_cons]
    simp only [execInst, hinst]
    rw [readReg_writeReg_same rf rd _ hrd]

/-- Per-bit characterization of `evalMoveWideVal`: each bit `i < 64` either overwrites with a
    constant bit or passes through `cur.getLsbD i`. -/
private theorem evalMoveWideVal_getLsbD_const_or_id (op : MoveWideOp) (imm16 : BitVec 16)
    (hw : HwShift) (i : Nat) :
    (∀ a b : BitVec 64,
      (evalMoveWideVal op a imm16 hw).getLsbD i = (evalMoveWideVal op b imm16 hw).getLsbD i) ∨
    (∀ a : BitVec 64,
      (evalMoveWideVal op a imm16 hw).getLsbD i = a.getLsbD i) := by
  cases op with
  | movz =>
    left; intro a b; rfl
  | movn =>
    left; intro a b; rfl
  | movk =>
    by_cases hmask : (laneMask hw).getLsbD i = true
    · left
      intro a b
      simp only [evalMoveWideVal, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
                 hmask, Bool.not_true, Bool.and_false]
    · right
      have hmaskf : (laneMask hw).getLsbD i = false := Bool.eq_false_iff.mpr hmask
      have hplacef : (placeChunk imm16 hw).getLsbD i = false := by
        have h := congrArg (fun x => x.getLsbD i) (placeChunk_and_laneMask imm16 hw)
        simp only [BitVec.getLsbD_and, hmaskf, Bool.and_false] at h
        exact h.symm
      intro a
      by_cases hi : i < 64
      · simp only [evalMoveWideVal, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
                   hi, decide_true, hmaskf, Bool.not_false, Bool.and_true,
                   hplacef, Bool.or_false]
      · have hge : 64 ≤ i := Nat.le_of_not_lt hi
        rw [BitVec.getLsbD_of_ge _ i hge, BitVec.getLsbD_of_ge a i hge]

/-- Per-bit constancy/pass-through extends inductively across any Move-Wide program. -/
private theorem evalSeqVal_getLsbD_const_or_id (prog : List MoveWideInst) (i : Nat) :
    (∀ a b : BitVec 64, (evalSeqVal prog a).getLsbD i = (evalSeqVal prog b).getLsbD i) ∨
    (∀ a : BitVec 64, (evalSeqVal prog a).getLsbD i = a.getLsbD i) := by
  induction prog with
  | nil =>
    right; intro a; rfl
  | cons inst rest ih =>
    rcases ih with hconst | hid
    · left
      intro a b
      rw [evalSeqVal_cons, evalSeqVal_cons]
      exact hconst _ _
    · rcases evalMoveWideVal_getLsbD_const_or_id inst.op inst.imm16 inst.hw i with hstep_c | hstep_id
      · left
        intro a b
        rw [evalSeqVal_cons, evalSeqVal_cons, hid, hid]
        exact hstep_c a b
      · right
        intro a
        rw [evalSeqVal_cons, hid]
        exact hstep_id a

/-- If `evalSeqVal prog` yields the same `target` on `0#64` and `0xFFFF_FFFF_FFFF_FFFF#64`,
    then it yields `target` on EVERY initial `BitVec 64` value. -/
private theorem evalSeqVal_const_of_zero_and_ones (prog : List MoveWideInst) (target : BitVec 64)
    (h0 : evalSeqVal prog 0#64 = target)
    (h1 : evalSeqVal prog 0xFFFFFFFFFFFFFFFF#64 = target) :
    ∀ init : BitVec 64, evalSeqVal prog init = target := by
  intro init
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases evalSeqVal_getLsbD_const_or_id prog i with hconst | hid
  · rw [hconst init 0#64, h0]
  · have hb0 : target.getLsbD i = false := by
      rw [← h0, hid 0#64]
      exact BitVec.getLsbD_zero
    have hb1 : target.getLsbD i = true := by
      rw [← h1, hid 0xFFFFFFFFFFFFFFFF#64]
      have hones : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 := by decide
      rw [hones, BitVec.getLsbD_allOnes]
      simp only [hi, decide_true]
    rw [hb0] at hb1
    contradiction

/-- Soundness of the decidable fail-closed verifier `verifyMovImm64Seq`:
    any sequence accepted by `verifyMovImm64Seq` reconstructs `target` for EVERY
    initial register file `rf` and preserves every register `r ≠ rd`. -/
theorem verifyMovImm64Seq_sound (rd : RegIdx) (target : BitVec 64) (prog : List MoveWideInst)
    (hv : verifyMovImm64Seq rd target prog = true) :
    (rd ≠ xzr) ∧
    (1 ≤ prog.length ∧ prog.length ≤ 4) ∧
    (∀ rf : RegFile, readReg (execProg rf prog) rd = target) ∧
    (∀ rf : RegFile, ∀ r : RegIdx, r ≠ rd → readReg (execProg rf prog) r = readReg rf r) := by
  unfold verifyMovImm64Seq at hv
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hrd, hmin⟩, hmax⟩, htgt⟩, hzero⟩, hones⟩
  have hzero_val : evalSeqVal prog 0#64 = target := by
    rw [execProg_readReg_eq_evalSeqVal _ rd prog hrd htgt] at hzero
    have hrz : readReg (fun _ => 0#64) rd = 0#64 := by
      simp [readReg, beq_eq_false_iff_ne.mpr hrd]
    rwa [hrz] at hzero
  have hones_val : evalSeqVal prog 0xFFFFFFFFFFFFFFFF#64 = target := by
    rw [execProg_readReg_eq_evalSeqVal _ rd prog hrd htgt] at hones
    have hro : readReg (fun _ => 0xFFFFFFFFFFFFFFFF#64) rd = 0xFFFFFFFFFFFFFFFF#64 := by
      simp [readReg, beq_eq_false_iff_ne.mpr hrd]
    rwa [hro] at hones
  refine ⟨hrd, ⟨hmin, hmax⟩, ?_, ?_⟩
  · intro rf
    rw [execProg_readReg_eq_evalSeqVal rf rd prog hrd htgt]
    exact evalSeqVal_const_of_zero_and_ones prog target hzero_val hones_val (readReg rf rd)
  · intro rf r hne
    exact execProg_preserves_other_regs rf rd r prog hne htgt

/-- Every sequence produced by `emitMovImm64 rd w` (`rd ≠ xzr`) passes `verifyMovImm64Seq`. -/
theorem emitMovImm64_passes_verifier (rd : RegIdx) (w : BitVec 64) (hrd : rd ≠ xzr) :
    verifyMovImm64Seq rd w (emitMovImm64 rd w) = true := by
  unfold verifyMovImm64Seq
  have ⟨hmin, hmax⟩ := emitMovImm64_length_bounds rd w
  have htgt := emitMovImm64_targets rd w
  have h0 := emitMovImm64_exact (fun _ => 0#64) rd w hrd
  have h1 := emitMovImm64_exact (fun _ => 0xFFFFFFFFFFFFFFFF#64) rd w hrd
  simp [hrd, hmin, hmax, htgt, h0, h1]

/-- Master CODEX B3 AArch64 64-Bit Immediate Materialization Soundness Theorem:
    For every destination register `rd ≠ xzr`, every 64-bit immediate `w : BitVec 64`,
    and every initial register file `rf : RegFile`, `emitMovImm64 rd w`:
      (1) reconstructs `w` bit-for-bit in `rd`;
      (2) preserves every other register `r ≠ rd`;
      (3) emits between 1 and 4 Move-Wide instructions;
      (4) encodes to 32-bit machine words that decode back identically;
      (5) passes the fail-closed verifier `verifyMovImm64Seq`;
      (6) never suffers silent 16-bit truncation when `w >>> 16 ≠ 0#64`. -/
theorem codex_b3_aarch64_movz_imm64_master_sound (rf : RegFile) (rd : RegIdx) (w : BitVec 64)
    (hrd : rd ≠ xzr) :
    let prog := emitMovImm64 rd w
    readReg (execProg rf prog) rd = w ∧
    (∀ r : RegIdx, r ≠ rd → readReg (execProg rf prog) r = readReg rf r) ∧
    (1 ≤ prog.length ∧ prog.length ≤ 4) ∧
    decodeProg (prog.map encodeMoveWide) = some prog ∧
    verifyMovImm64Seq rd w prog = true ∧
    (w >>> 16 ≠ 0#64 →
      readReg (execProg rf prog) rd ≠ readReg (execProg rf (buggySingleMovz rd w)) rd) := by
  dsimp only
  refine ⟨emitMovImm64_exact rf rd w hrd,
          fun r hne => emitMovImm64_preserves_other_regs rf rd r w hne,
          emitMovImm64_length_bounds rd w,
          decodeProg_map_encode (emitMovImm64 rd w),
          emitMovImm64_passes_verifier rd w hrd,
          fun hhi => (emitMovImm64_no_silent_truncation rf rd w hrd hhi).2⟩

/-! ## Section 6: Concrete Boundary Witnesses & Negative-Control Counterexamples -/

/-- Concrete boundary constants covering 16-bit edges, sign boundaries, and full 64-bit patterns. -/
def W_ZERO          : BitVec 64 := 0x0000000000000000#64
def W_U16_MAX       : BitVec 64 := 0x000000000000FFFF#64 -- 65535
def W_U16_OVERFLOW  : BitVec 64 := 0x0000000000010000#64 -- 65536 (first 16-bit overflow)
def W_NEG_ONE       : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64 -- -1
def W_NEG_65536     : BitVec 64 := 0xFFFFFFFFFFFF0000#64 -- -65536 (MOVN boundary)
def W_NEG_65537     : BitVec 64 := 0xFFFFFFFFFFFEFFFF#64 -- -65537 (exceeds single MOVN)
def W_INT64_MIN     : BitVec 64 := 0x8000000000000000#64 -- -2^63
def W_INT64_MAX     : BitVec 64 := 0x7FFFFFFFFFFFFFFF#64 -- 2^63 - 1
def W_ALL_LANES     : BitVec 64 := 0x0123456789ABCDEF#64

/-- Positive witness: all 9 critical 64-bit boundary constants pass `verifyMovImm64Seq`
    with optimal instruction counts (`MOVN` = 1, `65536` = 2, `INT64_MIN` = 2, full 4-lane = 4). -/
theorem witness_positive_boundary_constants :
    verifyMovImm64Seq x16 W_ZERO (emitMovImm64 x16 W_ZERO) = true ∧
    (emitMovImm64 x16 W_ZERO).length = 1 ∧
    verifyMovImm64Seq x16 W_U16_MAX (emitMovImm64 x16 W_U16_MAX) = true ∧
    (emitMovImm64 x16 W_U16_MAX).length = 1 ∧
    verifyMovImm64Seq x16 W_U16_OVERFLOW (emitMovImm64 x16 W_U16_OVERFLOW) = true ∧
    (emitMovImm64 x16 W_U16_OVERFLOW).length = 2 ∧
    verifyMovImm64Seq x16 W_NEG_ONE (emitMovImm64 x16 W_NEG_ONE) = true ∧
    (emitMovImm64 x16 W_NEG_ONE).length = 1 ∧
    verifyMovImm64Seq x16 W_NEG_65536 (emitMovImm64 x16 W_NEG_65536) = true ∧
    (emitMovImm64 x16 W_NEG_65536).length = 1 ∧
    verifyMovImm64Seq x16 W_NEG_65537 (emitMovImm64 x16 W_NEG_65537) = true ∧
    (emitMovImm64 x16 W_NEG_65537).length = 4 ∧
    verifyMovImm64Seq x16 W_INT64_MIN (emitMovImm64 x16 W_INT64_MIN) = true ∧
    (emitMovImm64 x16 W_INT64_MIN).length = 2 ∧
    verifyMovImm64Seq x16 W_INT64_MAX (emitMovImm64 x16 W_INT64_MAX) = true ∧
    (emitMovImm64 x16 W_INT64_MAX).length = 4 ∧
    verifyMovImm64Seq x16 W_ALL_LANES (emitMovImm64 x16 W_ALL_LANES) = true ∧
    (emitMovImm64 x16 W_ALL_LANES).length = 4 := by
  decide

/-- Negative Control 1 (B3 Defect Class — Silent 16-Bit Truncation on `65536`):
    A single `MOVZ X16, #(imm & 0xFFFF)` silently truncates `65536` (`0x10000#64`) to `0#64`
    and is rejected by `verifyMovImm64Seq`. -/
theorem control_neg1_single_movz_truncates_65536 :
    readReg (execProg (fun _ => 0#64) (buggySingleMovz x16 W_U16_OVERFLOW)) x16 = 0#64 ∧
    readReg (execProg (fun _ => 0#64) (buggySingleMovz x16 W_U16_OVERFLOW)) x16 ≠ W_U16_OVERFLOW ∧
    verifyMovImm64Seq x16 W_U16_OVERFLOW (buggySingleMovz x16 W_U16_OVERFLOW) = false := by
  decide

/-- Negative Control 2 (B3 Defect Class — Silent 16-Bit Truncation on `-1`):
    A single `MOVZ X16, #(imm & 0xFFFF)` collapses `-1` (`0xFFFF_FFFF_FFFF_FFFF#64`) to
    `65535` (`0x0000_0000_0000_FFFF#64`), dropping all upper 48 bits, and is rejected. -/
theorem control_neg2_single_movz_truncates_neg1 :
    readReg (execProg (fun _ => 0#64) (buggySingleMovz x16 W_NEG_ONE)) x16 = W_U16_MAX ∧
    readReg (execProg (fun _ => 0#64) (buggySingleMovz x16 W_NEG_ONE)) x16 ≠ W_NEG_ONE ∧
    verifyMovImm64Seq x16 W_NEG_ONE (buggySingleMovz x16 W_NEG_ONE) = false := by
  decide

/-- Negative Control 3 (Stale Upper Bits from Missing `MOVZ` Initialization):
    Starting with `MOVK X16, #0x002A, LSL #0` instead of `MOVZ` leaks stale upper bits
    from prior `X16 = 0xDEAD_BEEF_0000_0000#64` and is rejected by `verifyMovImm64Seq`. -/
def buggyMovkOnly : List MoveWideInst :=
  [{ op := .movk, rd := x16, imm16 := 0x002A#16, hw := .hw0 }]

theorem control_neg3_movk_without_movz_leaks_prior_reg :
    let staleRf : RegFile := fun _ => 0xDEADBEEF00000000#64
    readReg (execProg staleRf buggyMovkOnly) x16 = 0xDEADBEEF0000002A#64 ∧
    readReg (execProg staleRf buggyMovkOnly) x16 ≠ 0x000000000000002A#64 ∧
    verifyMovImm64Seq x16 0x000000000000002A#64 buggyMovkOnly = false := by
  decide

/-- Negative Control 4 (Using `MOVZ` Instead of `MOVK` on Upper Chunk Clobbers Low Bits):
    Emitting `MOVZ X16, #0x5678, LSL #0` followed by `MOVZ X16, #0x1234, LSL #16`
    wipes out the lower 16 bits, yielding `0x1234_0000#64 ≠ 0x1234_5678#64`, and is rejected. -/
def buggyDoubleMovz : List MoveWideInst :=
  [ { op := .movz, rd := x16, imm16 := 0x5678#16, hw := .hw0 }
  , { op := .movz, rd := x16, imm16 := 0x1234#16, hw := .hw16 } ]

theorem control_neg4_movz_on_upper_chunk_clobbers_lower :
    readReg (execProg (fun _ => 0#64) buggyDoubleMovz) x16 = 0x0000000012340000#64 ∧
    readReg (execProg (fun _ => 0#64) buggyDoubleMovz) x16 ≠ 0x0000000012345678#64 ∧
    verifyMovImm64Seq x16 0x0000000012345678#64 buggyDoubleMovz = false := by
  decide

/-- Negative Control 5 (Fail-Closed Encoder/Decoder Range & Reserved-Opcode Guards):
    `encodeCheckedImm16` rejects `imm = 65536`, `imm = -1`, `shift = 8`, and `rd = 32`;
    `decodeMoveWide` rejects reserved `opc = 0b01` (`0xB2800000#32`). -/
theorem control_neg5_checked_encoder_and_reserved_opc_rejected :
    encodeCheckedImm16 .movz 16 65536 0 = none ∧
    encodeCheckedImm16 .movz 16 (-1) 0 = none ∧
    encodeCheckedImm16 .movk 16 1 8 = none ∧
    encodeCheckedImm16 .movz 32 1 0 = none ∧
    decodeMoveWide 0xB2800000#32 = none := by
  decide

end ZedVerify.CodexB3Aarch64MovzImm64RangeSound

/-! ## Section 7: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.CodexB3Aarch64MovzImm64RangeSound.reconstruct_four_chunks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB3Aarch64MovzImm64RangeSound.reconstruct_four_chunks

/-- info: 'ZedVerify.CodexB3Aarch64MovzImm64RangeSound.emitMovImm64Full4_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB3Aarch64MovzImm64RangeSound.emitMovImm64Full4_exact

/-- info: 'ZedVerify.CodexB3Aarch64MovzImm64RangeSound.emitMovImm64Compact_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB3Aarch64MovzImm64RangeSound.emitMovImm64Compact_exact

/-- info: 'ZedVerify.CodexB3Aarch64MovzImm64RangeSound.emitMovImm64_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB3Aarch64MovzImm64RangeSound.emitMovImm64_exact

/-- info: 'ZedVerify.CodexB3Aarch64MovzImm64RangeSound.emitMovImm64_no_silent_truncation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB3Aarch64MovzImm64RangeSound.emitMovImm64_no_silent_truncation

/-- info: 'ZedVerify.CodexB3Aarch64MovzImm64RangeSound.decode_encode_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB3Aarch64MovzImm64RangeSound.decode_encode_roundtrip

/-- info: 'ZedVerify.CodexB3Aarch64MovzImm64RangeSound.verifyMovImm64Seq_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB3Aarch64MovzImm64RangeSound.verifyMovImm64Seq_sound

/-- info: 'ZedVerify.CodexB3Aarch64MovzImm64RangeSound.codex_b3_aarch64_movz_imm64_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB3Aarch64MovzImm64RangeSound.codex_b3_aarch64_movz_imm64_master_sound

/-- info: 'ZedVerify.CodexB3Aarch64MovzImm64RangeSound.control_neg1_single_movz_truncates_65536' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB3Aarch64MovzImm64RangeSound.control_neg1_single_movz_truncates_65536

/-- info: 'ZedVerify.CodexB3Aarch64MovzImm64RangeSound.control_neg3_movk_without_movz_leaks_prior_reg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB3Aarch64MovzImm64RangeSound.control_neg3_movk_without_movz_leaks_prior_reg
