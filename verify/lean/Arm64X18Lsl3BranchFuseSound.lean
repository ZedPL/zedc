/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs (#307):
  ARM64 (AArch64 / ARMv8-A) Platform Register `x18` Preservation (Darwin / Win64),
  `LDR`/`STR [xN, xM, LSL #3]` Scaled Address Encoding & Folding, and
  `CBZ`/`CBNZ` & `TBZ`/`TBNZ` Branch Fusion Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module:     verify/lean/Arm64X18Lsl3BranchFuseSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (0 `sorry`, 0 custom `axiom`, 0 `native_decide`,
  0 `unsafe`, 0 warnings) covering:

    Part 1 — AArch64 Machine Model, Register File, NZCV Flags, & Byte-Addressable Memory
      - `readGpr_xzr`, `readGpr_writeGpr_same`, `readGpr_writeGpr_ne`, `writeGpr_xzr`
      - `readFpr_writeFpr_same`, `readFpr_writeFpr_ne`
      - `load64_store64_same`, `load64_store64_disjoint`
      - `stateEqModNzcv_refl`, `stateEqModNzcv_symm`, `stateEqModNzcv_trans`

    Part 2 — Platform Register `x18` Preservation on Darwin & Win64 (`reserve_x18 = true`)
      - `darwin_reserves_x18`, `win64_reserves_x18`, `linux_does_not_reserve_x18`
      - `x18_not_allocatable_when_reserved`
      - `x18_not_allocatable_darwin`, `x18_not_allocatable_win64`
      - `allocator_choice_never_x18`
      - `scratch_regs_never_x18`
      - `hint_rejected_for_x18_when_reserved`
      - `stepInst_preserves_x18`
      - `execProg_preserves_x18`
      - `darwin_win64_execProg_preserves_x18`

    Part 3 — `LSL #3` Scaled Address Calculation, 32-Bit Encoding Round-Trip, & Folding
      - `shl3_eq_mul8`
      - `scaledAddrLsl3_eq_base_add_idx_mul_8`
      - `enc_dec_regLsl3_roundtrip`
      - `enc_ldr_x0_x10_x9_lsl3_exact`
      - `ldr_lsl3_computes_exact_addr`
      - `str_lsl3_stores_exact_addr`
      - `ldrD_lsl3_computes_exact_addr`, `strD_lsl3_stores_exact_addr`
      - `ldr_str_lsl3_roundtrip`
      - `add_lsl3_ldr_to_ldrLsl3_sound`
      - `lsl3_add_ldr_to_ldrLsl3_sound`
      - `add_lsl3_str_to_strLsl3_sound`

    Part 4 — `CBZ`/`CBNZ` & `TBZ`/`TBNZ` Branch Fusion & Encoding Soundness
      - `cmpZero_eq_iff_zero`, `cmpZero_ne_iff_nonzero`
      - `cmpZero_lt_iff_bit63`, `cmpZero_mi_iff_bit63`, `cmpZero_ge_iff_not_bit63`
      - `tstBit_z_iff_bit_false`, `tstBit_eq_iff_bit_zero`, `tstBit_ne_iff_bit_one`
      - `cmp_zero_beq_iff_cbz_sound`
      - `cmp_zero_bne_iff_cbnz_sound`
      - `tst_bit_beq_iff_tbz_sound`
      - `tst_bit_bne_iff_tbnz_sound`
      - `cmp_zero_blt_iff_tbnz63_sound`
      - `cmp_zero_bmi_iff_tbnz63_sound`
      - `cmp_zero_bge_iff_tbz63_sound`
      - `cbz_tbz_preserves_nzcv`
      - `enc_dec_cbz_roundtrip`, `enc_dec_tbz_roundtrip`

    Part 5 — Combined Preservation & Fail-Closed Negative-Control Counterexamples
      - `darwin_win64_lsl3_cbz_combined`
      - `neg_linux_allows_x18_allocation`
      - `neg_unguarded_x18_write_clobbers_x18`
      - `neg_lsl2_not_mul8`
      - `neg_live_nzcv_distinguishes_cmp_beq_from_cbz`
      - `neg_tbz_wrong_bit_diverges`
      - `neg_cbz_vs_cbnz_diverges`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Arm64X18Lsl3BranchFuseSound.lean
-/

namespace ZedVerify.Arm64X18Lsl3BranchFuseSound

/-! ## Part 1: AArch64 Machine Model, Register File, NZCV Flags, & Memory -/

/-- 64-bit architectural word. -/
abbrev Word := BitVec 64

/-- 32-bit AArch64 instruction encoding word. -/
abbrev InsnWord := BitVec 32

/-- 8-bit memory byte. -/
abbrev Byte := BitVec 8

/-- AArch64 general-purpose register index `0..31` (`31 = XZR`). -/
abbrev Gpr := Fin 32

/-- AArch64 SIMD/FP register index `0..31` (`d0..d31`). -/
abbrev Fpr := Fin 32

/-- Named architectural registers matching `zed/backend/abi/consts.zed`. -/
def x0  : Gpr := ⟨0,  by decide⟩
def x1  : Gpr := ⟨1,  by decide⟩
def x2  : Gpr := ⟨2,  by decide⟩
def x9  : Gpr := ⟨9,  by decide⟩
def x10 : Gpr := ⟨10, by decide⟩
def ip0 : Gpr := ⟨16, by decide⟩
def ip1 : Gpr := ⟨17, by decide⟩
def x18 : Gpr := ⟨18, by decide⟩
def fp  : Gpr := ⟨29, by decide⟩
def lr  : Gpr := ⟨30, by decide⟩
def xzr : Gpr := ⟨31, by decide⟩

/-- Base register operand for AArch64 loads/stores (`X0..X30` or `SP`). -/
inductive BaseReg where
  | gpr (r : Gpr)
  | sp
  deriving DecidableEq, Repr

/-- AArch64 PSTATE NZCV condition flags. -/
structure NzcvFlags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- AArch64 conditional branch predicates relevant to `CBZ`/`TBZ` fusion. -/
inductive BranchCond where
  | eq
  | ne
  | lt
  | ge
  | mi
  | pl
  deriving DecidableEq, Repr

/-- General-purpose register file. -/
abbrev RegFile := Gpr → Word

/-- Floating-point register file. -/
abbrev FprFile := Fpr → Word

/-- Byte-addressable 64-bit memory. -/
abbrev Mem := Word → Byte

/-- Read GPR (`XZR` always reads `0`). -/
def readGpr (rf : RegFile) (r : Gpr) : Word :=
  if r = xzr then 0#64 else rf r

/-- Write GPR (writes to `XZR` are architectural no-ops). -/
def writeGpr (rf : RegFile) (r : Gpr) (v : Word) : RegFile :=
  if r = xzr then rf else fun r' => if r' = r then v else rf r'

/-- Read FPR. -/
def readFpr (ff : FprFile) (d : Fpr) : Word := ff d

/-- Write FPR. -/
def writeFpr (ff : FprFile) (d : Fpr) (v : Word) : FprFile :=
  fun d' => if d' = d then v else ff d'

theorem readGpr_xzr (rf : RegFile) : readGpr rf xzr = 0#64 := by
  simp [readGpr]

theorem writeGpr_xzr (rf : RegFile) (v : Word) : writeGpr rf xzr v = rf := by
  simp [writeGpr]

theorem readGpr_writeGpr_same (rf : RegFile) (r : Gpr) (v : Word) (h : r ≠ xzr) :
    readGpr (writeGpr rf r v) r = v := by
  simp [readGpr, writeGpr, h]

theorem readGpr_writeGpr_ne (rf : RegFile) (r r' : Gpr) (v : Word) (h : r' ≠ r) :
    readGpr (writeGpr rf r v) r' = readGpr rf r' := by
  unfold readGpr writeGpr
  by_cases hxz : r = xzr
  · simp [hxz]
  · simp [hxz, h]

theorem readFpr_writeFpr_same (ff : FprFile) (d : Fpr) (v : Word) :
    readFpr (writeFpr ff d v) d = v := by
  simp [readFpr, writeFpr]

theorem readFpr_writeFpr_ne (ff : FprFile) (d d' : Fpr) (v : Word) (h : d' ≠ d) :
    readFpr (writeFpr ff d v) d' = readFpr ff d' := by
  simp [readFpr, writeFpr, h]

/-- Write a single byte to memory. -/
def storeByte (m : Mem) (addr : Word) (b : Byte) : Mem :=
  fun a => if a = addr then b else m a

/-- Extract byte `k` (little-endian, `0 ≤ k < 8`) from a 64-bit word. -/
def extractByte64 (v : Word) (k : Nat) : Byte :=
  (v >>> (8 * k)).truncate 8

/-- Little-endian 64-bit store of 8 consecutive bytes. -/
def store64 (m : Mem) (addr : Word) (v : Word) : Mem :=
  let m0 := storeByte m  (addr + 0#64) (extractByte64 v 0)
  let m1 := storeByte m0 (addr + 1#64) (extractByte64 v 1)
  let m2 := storeByte m1 (addr + 2#64) (extractByte64 v 2)
  let m3 := storeByte m2 (addr + 3#64) (extractByte64 v 3)
  let m4 := storeByte m3 (addr + 4#64) (extractByte64 v 4)
  let m5 := storeByte m4 (addr + 5#64) (extractByte64 v 5)
  let m6 := storeByte m5 (addr + 6#64) (extractByte64 v 6)
  storeByte m6 (addr + 7#64) (extractByte64 v 7)

/-- Little-endian 64-bit load of 8 consecutive bytes. -/
def load64 (m : Mem) (addr : Word) : Word :=
  let b0 : Word := (m (addr + 0#64)).zeroExtend 64
  let b1 : Word := ((m (addr + 1#64)).zeroExtend 64) <<< 8
  let b2 : Word := ((m (addr + 2#64)).zeroExtend 64) <<< 16
  let b3 : Word := ((m (addr + 3#64)).zeroExtend 64) <<< 24
  let b4 : Word := ((m (addr + 4#64)).zeroExtend 64) <<< 32
  let b5 : Word := ((m (addr + 5#64)).zeroExtend 64) <<< 40
  let b6 : Word := ((m (addr + 6#64)).zeroExtend 64) <<< 48
  let b7 : Word := ((m (addr + 7#64)).zeroExtend 64) <<< 56
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7

private theorem add_offset_ne (a : Word) (i j : Word) (h : i ≠ j) :
    a + i ≠ a + j := by
  intro heq
  apply h
  have h1 : (a + i) - a = (a + j) - a := congrArg (· - a) heq
  simpa using h1

private theorem byte_lane_getLsbD (v : Word) (k i : Nat) (hi : i < 64) :
    (((extractByte64 v k).zeroExtend 64) <<< (8 * k)).getLsbD i =
      (decide (8 * k ≤ i ∧ i < 8 * k + 8) && v.getLsbD i) := by
  simp only [extractByte64, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h1 : i < 8 * k
  · have hnot : ¬ (8 * k ≤ i ∧ i < 8 * k + 8) := by omega
    simp [h1, hnot]
  · have hlt64 : i - 8 * k < 64 := by omega
    by_cases h2 : i - 8 * k < 8
    · have hok : 8 * k ≤ i ∧ i < 8 * k + 8 := by omega
      have hadd : 8 * k + (i - 8 * k) = i := by omega
      simp [h1, hlt64, h2, hok, hadd]
    · have hnot : ¬ (8 * k ≤ i ∧ i < 8 * k + 8) := by omega
      simp [h1, hlt64, h2, hnot]

private theorem reassemble_bytes64 (v : Word) :
    let b0 : Word := (extractByte64 v 0).zeroExtend 64
    let b1 : Word := ((extractByte64 v 1).zeroExtend 64) <<< 8
    let b2 : Word := ((extractByte64 v 2).zeroExtend 64) <<< 16
    let b3 : Word := ((extractByte64 v 3).zeroExtend 64) <<< 24
    let b4 : Word := ((extractByte64 v 4).zeroExtend 64) <<< 32
    let b5 : Word := ((extractByte64 v 5).zeroExtend 64) <<< 40
    let b6 : Word := ((extractByte64 v 6).zeroExtend 64) <<< 48
    let b7 : Word := ((extractByte64 v 7).zeroExtend 64) <<< 56
    b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or]
  have h0 : ((extractByte64 v 0).zeroExtend 64).getLsbD i = (decide (0 ≤ i ∧ i < 8) && v.getLsbD i) := by
    have := byte_lane_getLsbD v 0 i hi
    simpa using this
  have h1 := byte_lane_getLsbD v 1 i hi
  have h2 := byte_lane_getLsbD v 2 i hi
  have h3 := byte_lane_getLsbD v 3 i hi
  have h4 := byte_lane_getLsbD v 4 i hi
  have h5 := byte_lane_getLsbD v 5 i hi
  have h6 := byte_lane_getLsbD v 6 i hi
  have h7 := byte_lane_getLsbD v 7 i hi
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by
    omega
  rcases hcases with c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 <;>
    (cases hv : v.getLsbD i <;> simp <;> omega)

theorem load64_store64_same (m : Mem) (addr v : Word) :
    load64 (store64 m addr v) addr = v := by
  unfold load64 store64 storeByte
  have hne : ∀ (i j : Word), i ≠ j → addr + i ≠ addr + j := fun i j h => add_offset_ne addr i j h
  have h01 : addr + 0#64 ≠ addr + 1#64 := hne 0#64 1#64 (by decide)
  have h02 : addr + 0#64 ≠ addr + 2#64 := hne 0#64 2#64 (by decide)
  have h03 : addr + 0#64 ≠ addr + 3#64 := hne 0#64 3#64 (by decide)
  have h04 : addr + 0#64 ≠ addr + 4#64 := hne 0#64 4#64 (by decide)
  have h05 : addr + 0#64 ≠ addr + 5#64 := hne 0#64 5#64 (by decide)
  have h06 : addr + 0#64 ≠ addr + 6#64 := hne 0#64 6#64 (by decide)
  have h07 : addr + 0#64 ≠ addr + 7#64 := hne 0#64 7#64 (by decide)
  have h12 : addr + 1#64 ≠ addr + 2#64 := hne 1#64 2#64 (by decide)
  have h13 : addr + 1#64 ≠ addr + 3#64 := hne 1#64 3#64 (by decide)
  have h14 : addr + 1#64 ≠ addr + 4#64 := hne 1#64 4#64 (by decide)
  have h15 : addr + 1#64 ≠ addr + 5#64 := hne 1#64 5#64 (by decide)
  have h16 : addr + 1#64 ≠ addr + 6#64 := hne 1#64 6#64 (by decide)
  have h17 : addr + 1#64 ≠ addr + 7#64 := hne 1#64 7#64 (by decide)
  have h23 : addr + 2#64 ≠ addr + 3#64 := hne 2#64 3#64 (by decide)
  have h24 : addr + 2#64 ≠ addr + 4#64 := hne 2#64 4#64 (by decide)
  have h25 : addr + 2#64 ≠ addr + 5#64 := hne 2#64 5#64 (by decide)
  have h26 : addr + 2#64 ≠ addr + 6#64 := hne 2#64 6#64 (by decide)
  have h27 : addr + 2#64 ≠ addr + 7#64 := hne 2#64 7#64 (by decide)
  have h34 : addr + 3#64 ≠ addr + 4#64 := hne 3#64 4#64 (by decide)
  have h35 : addr + 3#64 ≠ addr + 5#64 := hne 3#64 5#64 (by decide)
  have h36 : addr + 3#64 ≠ addr + 6#64 := hne 3#64 6#64 (by decide)
  have h37 : addr + 3#64 ≠ addr + 7#64 := hne 3#64 7#64 (by decide)
  have h45 : addr + 4#64 ≠ addr + 5#64 := hne 4#64 5#64 (by decide)
  have h46 : addr + 4#64 ≠ addr + 6#64 := hne 4#64 6#64 (by decide)
  have h47 : addr + 4#64 ≠ addr + 7#64 := hne 4#64 7#64 (by decide)
  have h56 : addr + 5#64 ≠ addr + 6#64 := hne 5#64 6#64 (by decide)
  have h57 : addr + 5#64 ≠ addr + 7#64 := hne 5#64 7#64 (by decide)
  have h67 : addr + 6#64 ≠ addr + 7#64 := hne 6#64 7#64 (by decide)
  simp only [h01, h02, h03, h04, h05, h06, h07, h12, h13, h14, h15, h16, h17,
             h23, h24, h25, h26, h27, h34, h35, h36, h37, h45, h46, h47,
             h56, h57, h67, ↓reduceIte]
  exact reassemble_bytes64 v

/-- Two 8-byte memory intervals `[a, a+8)` and `[b, b+8)` are byte-disjoint. -/
def noOverlap64 (a b : Word) : Prop :=
  ∀ (i j : Fin 8), a + BitVec.ofNat 64 i.val ≠ b + BitVec.ofNat 64 j.val

theorem load64_store64_disjoint (m : Mem) (a b v : Word) (h : noOverlap64 a b) :
    load64 (store64 m b v) a = load64 m a := by
  unfold load64 store64 storeByte
  have hne : ∀ (i j : Fin 8), a + BitVec.ofNat 64 i.val ≠ b + BitVec.ofNat 64 j.val := h
  have f : ∀ (i : Fin 8),
      (if a + BitVec.ofNat 64 i.val = b + 7#64 then extractByte64 v 7
       else if a + BitVec.ofNat 64 i.val = b + 6#64 then extractByte64 v 6
       else if a + BitVec.ofNat 64 i.val = b + 5#64 then extractByte64 v 5
       else if a + BitVec.ofNat 64 i.val = b + 4#64 then extractByte64 v 4
       else if a + BitVec.ofNat 64 i.val = b + 3#64 then extractByte64 v 3
       else if a + BitVec.ofNat 64 i.val = b + 2#64 then extractByte64 v 2
       else if a + BitVec.ofNat 64 i.val = b + 1#64 then extractByte64 v 1
       else if a + BitVec.ofNat 64 i.val = b + 0#64 then extractByte64 v 0
       else m (a + BitVec.ofNat 64 i.val)) = m (a + BitVec.ofNat 64 i.val) := by
    intro i
    have h0 : a + BitVec.ofNat 64 i.val ≠ b + 0#64 := hne i ⟨0, by decide⟩
    have h1 : a + BitVec.ofNat 64 i.val ≠ b + 1#64 := hne i ⟨1, by decide⟩
    have h2 : a + BitVec.ofNat 64 i.val ≠ b + 2#64 := hne i ⟨2, by decide⟩
    have h3 : a + BitVec.ofNat 64 i.val ≠ b + 3#64 := hne i ⟨3, by decide⟩
    have h4 : a + BitVec.ofNat 64 i.val ≠ b + 4#64 := hne i ⟨4, by decide⟩
    have h5 : a + BitVec.ofNat 64 i.val ≠ b + 5#64 := hne i ⟨5, by decide⟩
    have h6 : a + BitVec.ofNat 64 i.val ≠ b + 6#64 := hne i ⟨6, by decide⟩
    have h7 : a + BitVec.ofNat 64 i.val ≠ b + 7#64 := hne i ⟨7, by decide⟩
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
  have f0 := f ⟨0, by decide⟩
  have f1 := f ⟨1, by decide⟩
  have f2 := f ⟨2, by decide⟩
  have f3 := f ⟨3, by decide⟩
  have f4 := f ⟨4, by decide⟩
  have f5 := f ⟨5, by decide⟩
  have f6 := f ⟨6, by decide⟩
  have f7 := f ⟨7, by decide⟩
  simp only [f0, f1, f2, f3, f4, f5, f6, f7]

/-- Complete AArch64 architectural machine state. -/
structure MachineState where
  gprs : RegFile
  fprs : FprFile
  sp   : Word
  nzcv : NzcvFlags
  mem  : Mem
  pc   : Word

/-- Read a base register operand (`GPR` or `SP`). -/
def readBase (st : MachineState) (b : BaseReg) : Word :=
  match b with
  | .gpr r => readGpr st.gprs r
  | .sp    => st.sp

/-- State equivalence modulo dead NZCV flags (used for `CMP; B.cond` ↔ `CBZ`/`TBZ`). -/
def stateEqModNzcv (s1 s2 : MachineState) : Prop :=
  s1.gprs = s2.gprs ∧ s1.fprs = s2.fprs ∧ s1.sp = s2.sp ∧ s1.mem = s2.mem ∧ s1.pc = s2.pc

theorem stateEqModNzcv_refl (s : MachineState) : stateEqModNzcv s s :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem stateEqModNzcv_symm {s1 s2 : MachineState} (h : stateEqModNzcv s1 s2) :
    stateEqModNzcv s2 s1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

theorem stateEqModNzcv_trans {s1 s2 s3 : MachineState}
    (h12 : stateEqModNzcv s1 s2) (h23 : stateEqModNzcv s2 s3) :
    stateEqModNzcv s1 s3 :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, h12.2.2.1.trans h23.2.2.1,
   h12.2.2.2.1.trans h23.2.2.2.1, h12.2.2.2.2.trans h23.2.2.2.2⟩

/-- State equivalence modulo a set of dead temporary GPRs (used for `LSL #3` folding). -/
def stateEqModDeadRegs (dead : Gpr → Prop) (s1 s2 : MachineState) : Prop :=
  (∀ r, ¬ dead r → readGpr s1.gprs r = readGpr s2.gprs r) ∧
  s1.fprs = s2.fprs ∧ s1.sp = s2.sp ∧ s1.nzcv = s2.nzcv ∧ s1.mem = s2.mem

/-! ## AArch64 Instruction Set & Operational Semantics -/

/-- Exact 64-bit scaled address `base + (idx <<< 3)`. -/
def scaledAddrLsl3 (base idx : Word) : Word :=
  base + (idx <<< 3)

/-- Single-bit 64-bit mask `1 << b`. -/
def bitMask64 (b : Fin 64) : Word :=
  1#64 <<< b.val

/-- Exact AArch64 NZCV flags produced by `CMP x, #0` (`SUBS xzr, x, #0`). -/
def cmpZeroFlags (v : Word) : NzcvFlags :=
  { n := v.msb
    z := v == 0#64
    c := true   -- `v - 0` never borrows (NOT borrow = 1)
    v := false  -- `v - 0` never overflows signed 64-bit range
  }

/-- Exact AArch64 NZCV flags produced by `TST x, #(1 << b)` (`ANDS xzr, x, #(1 << b)`). -/
def tstBitFlags (v : Word) (b : Fin 64) : NzcvFlags :=
  let res := v &&& bitMask64 b
  { n := res.msb
    z := res == 0#64
    c := false
    v := false }

/-- Evaluate an AArch64 branch condition code against NZCV flags. -/
def evalCond (cond : BranchCond) (f : NzcvFlags) : Bool :=
  match cond with
  | .eq => f.z
  | .ne => !f.z
  | .lt => f.n != f.v
  | .ge => f.n == f.v
  | .mi => f.n
  | .pl => !f.n

/-- Core AArch64 instruction subset covering ALU, `LSL #3` memory ops, and `CBZ`/`TBZ` branches. -/
inductive Inst where
  | mov      (rd rn : Gpr)
  | movImm   (rd : Gpr) (imm : Word)
  | addReg   (rd rn rm : Gpr)
  | addLsl3  (rd rn rm : Gpr)
  | lslImm   (rd rn : Gpr) (sh : Fin 64)
  | ldrZero  (rt : Gpr) (rn : BaseReg)
  | strZero  (rt : Gpr) (rn : BaseReg)
  | ldrLsl3  (rt : Gpr) (rn : BaseReg) (rm : Gpr)
  | strLsl3  (rt : Gpr) (rn : BaseReg) (rm : Gpr)
  | ldrDLsl3 (dt : Fpr) (rn : BaseReg) (rm : Gpr)
  | strDLsl3 (dt : Fpr) (rn : BaseReg) (rm : Gpr)
  | cmpZero  (rn : Gpr)
  | tstBit   (rn : Gpr) (bit : Fin 64)
  | bCond    (cond : BranchCond) (target : Word)
  | cbz      (rt : Gpr) (target : Word)
  | cbnz     (rt : Gpr) (target : Word)
  | tbz      (rt : Gpr) (bit : Fin 64) (target : Word)
  | tbnz     (rt : Gpr) (bit : Fin 64) (target : Word)
  deriving DecidableEq, Repr

/-- Single-instruction deterministic operational semantics. -/
def stepInst (st : MachineState) (inst : Inst) : MachineState :=
  match inst with
  | .mov rd rn =>
      { st with gprs := writeGpr st.gprs rd (readGpr st.gprs rn), pc := st.pc + 4#64 }
  | .movImm rd imm =>
      { st with gprs := writeGpr st.gprs rd imm, pc := st.pc + 4#64 }
  | .addReg rd rn rm =>
      let v := readGpr st.gprs rn + readGpr st.gprs rm
      { st with gprs := writeGpr st.gprs rd v, pc := st.pc + 4#64 }
  | .addLsl3 rd rn rm =>
      let v := scaledAddrLsl3 (readGpr st.gprs rn) (readGpr st.gprs rm)
      { st with gprs := writeGpr st.gprs rd v, pc := st.pc + 4#64 }
  | .lslImm rd rn sh =>
      let v := readGpr st.gprs rn <<< sh.val
      { st with gprs := writeGpr st.gprs rd v, pc := st.pc + 4#64 }
  | .ldrZero rt rn =>
      let v := load64 st.mem (readBase st rn)
      { st with gprs := writeGpr st.gprs rt v, pc := st.pc + 4#64 }
  | .strZero rt rn =>
      let m' := store64 st.mem (readBase st rn) (readGpr st.gprs rt)
      { st with mem := m', pc := st.pc + 4#64 }
  | .ldrLsl3 rt rn rm =>
      let addr := scaledAddrLsl3 (readBase st rn) (readGpr st.gprs rm)
      let v := load64 st.mem addr
      { st with gprs := writeGpr st.gprs rt v, pc := st.pc + 4#64 }
  | .strLsl3 rt rn rm =>
      let addr := scaledAddrLsl3 (readBase st rn) (readGpr st.gprs rm)
      let m' := store64 st.mem addr (readGpr st.gprs rt)
      { st with mem := m', pc := st.pc + 4#64 }
  | .ldrDLsl3 dt rn rm =>
      let addr := scaledAddrLsl3 (readBase st rn) (readGpr st.gprs rm)
      let v := load64 st.mem addr
      { st with fprs := writeFpr st.fprs dt v, pc := st.pc + 4#64 }
  | .strDLsl3 dt rn rm =>
      let addr := scaledAddrLsl3 (readBase st rn) (readGpr st.gprs rm)
      let m' := store64 st.mem addr (readFpr st.fprs dt)
      { st with mem := m', pc := st.pc + 4#64 }
  | .cmpZero rn =>
      { st with nzcv := cmpZeroFlags (readGpr st.gprs rn), pc := st.pc + 4#64 }
  | .tstBit rn bit =>
      { st with nzcv := tstBitFlags (readGpr st.gprs rn) bit, pc := st.pc + 4#64 }
  | .bCond cond target =>
      let nextPc := if evalCond cond st.nzcv then target else st.pc + 4#64
      { st with pc := nextPc }
  | .cbz rt target =>
      let nextPc := if readGpr st.gprs rt == 0#64 then target else st.pc + 4#64
      { st with pc := nextPc }
  | .cbnz rt target =>
      let nextPc := if readGpr st.gprs rt != 0#64 then target else st.pc + 4#64
      { st with pc := nextPc }
  | .tbz rt bit target =>
      let nextPc := if !(readGpr st.gprs rt).getLsbD bit.val then target else st.pc + 4#64
      { st with pc := nextPc }
  | .tbnz rt bit target =>
      let nextPc := if (readGpr st.gprs rt).getLsbD bit.val then target else st.pc + 4#64
      { st with pc := nextPc }

/-- Sequential execution of a list of instructions. -/
def execProg (st : MachineState) : List Inst → MachineState
  | [] => st
  | i :: is => execProg (stepInst st i) is

theorem execProg_append (st : MachineState) (p1 p2 : List Inst) :
    execProg st (p1 ++ p2) = execProg (execProg st p1) p2 := by
  induction p1 generalizing st with
  | nil => rfl
  | cons i is ih => exact ih (stepInst st i)

/-! ## Part 2: Platform Register `x18` Preservation on Darwin & Win64 -/

/-- AArch64 ABI target operating systems. -/
inductive TargetOs where
  | linuxAarch64
  | darwinAarch64
  | win64Aarch64
  deriving DecidableEq, Repr

/-- Platform register `x18` reservation policy matching `zed/backend/abi/spec.zed`:
    `true` on `aarch64-macos` (Darwin) and `aarch64-windows` (Win64), `false` on Linux. -/
def reserve_x18 : TargetOs → Bool
  | .darwinAarch64 => true
  | .win64Aarch64  => true
  | .linuxAarch64  => false

/-- Architectural bitmask for a single GPR `r`. -/
def gprBit (r : Gpr) : BitVec 32 :=
  1#32 <<< r.val

/-- Reserved GPR bitmask derived from `TargetOs`: always reserves `fp` (x29), `lr` (x30),
    `xzr` (31), and reserves `x18` whenever `reserve_x18 os = true`. -/
def reservedGprMask (os : TargetOs) : BitVec 32 :=
  let base := gprBit fp ||| gprBit lr ||| gprBit xzr
  if reserve_x18 os then base ||| gprBit x18 else base

/-- Allocatable GPR mask `isa_regs & ~abi.reserved_regs` matching `zed/backend/abi/reg_model.zed`. -/
def allocatableGprMask (os : TargetOs) (isaMask : BitVec 32) : BitVec 32 :=
  isaMask &&& ~~~(reservedGprMask os)

/-- Whether GPR `r` is in the ABI-allocatable pool. -/
def isAllocatableGpr (os : TargetOs) (isaMask : BitVec 32) (r : Gpr) : Bool :=
  (allocatableGprMask os isaMask).getLsbD r.val

/-- Register coalescing / move-hint filter: accepts hint `r` iff `r` is allocatable. -/
def acceptRegHint (os : TargetOs) (isaMask : BitVec 32) (r : Gpr) : Bool :=
  isAllocatableGpr os isaMask r

theorem darwin_reserves_x18 : reserve_x18 .darwinAarch64 = true := rfl

theorem win64_reserves_x18 : reserve_x18 .win64Aarch64 = true := rfl

theorem linux_does_not_reserve_x18 : reserve_x18 .linuxAarch64 = false := rfl

theorem gprBit_getLsbD_self (r : Gpr) : (gprBit r).getLsbD r.val = true := by
  have hr : r.val < 32 := r.isLt
  simp [gprBit, hr]

theorem reservedGprMask_has_x18 (os : TargetOs) (h : reserve_x18 os = true) :
    (reservedGprMask os).getLsbD x18.val = true := by
  simp [reservedGprMask, h, gprBit_getLsbD_self]

/-- Whenever `reserve_x18 os = true`, `x18` is excluded from `allocatableGprMask`
    for EVERY ISA mask `isaMask`. -/
theorem x18_not_allocatable_when_reserved (os : TargetOs) (h : reserve_x18 os = true)
    (isaMask : BitVec 32) :
    isAllocatableGpr os isaMask x18 = false := by
  have hres := reservedGprMask_has_x18 os h
  simp only [isAllocatableGpr, allocatableGprMask, BitVec.getLsbD_and, BitVec.getLsbD_not, hres]
  simp

theorem x18_not_allocatable_darwin (isaMask : BitVec 32) :
    isAllocatableGpr .darwinAarch64 isaMask x18 = false :=
  x18_not_allocatable_when_reserved .darwinAarch64 rfl isaMask

theorem x18_not_allocatable_win64 (isaMask : BitVec 32) :
    isAllocatableGpr .win64Aarch64 isaMask x18 = false :=
  x18_not_allocatable_when_reserved .win64Aarch64 rfl isaMask

/-- Any register allocator whose choices come from the ABI-allocatable pool
    NEVER selects `x18` when `reserve_x18 os = true`. -/
theorem allocator_choice_never_x18 {Choice : Type} (os : TargetOs) (isaMask : BitVec 32)
    (alloc : Choice → Gpr)
    (hres : reserve_x18 os = true)
    (hvalid : ∀ c, isAllocatableGpr os isaMask (alloc c) = true) :
    ∀ c, alloc c ≠ x18 := by
  intro c heq
  have h1 := hvalid c
  rw [heq] at h1
  rw [x18_not_allocatable_when_reserved os hres isaMask] at h1
  exact Bool.false_ne_true h1

/-- Dedicated AArch64 intra-procedure scratch registers (`ip0 = x16`, `ip1 = x17`)
    are disjoint from `x18`. -/
theorem scratch_regs_never_x18 : ip0 ≠ x18 ∧ ip1 ≠ x18 := by
  decide

/-- Move-coalescing hints targeting `x18` are unconditionally rejected when `reserve_x18 = true`. -/
theorem hint_rejected_for_x18_when_reserved (os : TargetOs) (isaMask : BitVec 32)
    (hres : reserve_x18 os = true) :
    acceptRegHint os isaMask x18 = false :=
  x18_not_allocatable_when_reserved os hres isaMask

/-- Destination GPR written by an instruction (if any). -/
def instDestGpr : Inst → Option Gpr
  | .mov rd _          => some rd
  | .movImm rd _       => some rd
  | .addReg rd _ _     => some rd
  | .addLsl3 rd _ _    => some rd
  | .lslImm rd _ _     => some rd
  | .ldrZero rt _      => some rt
  | .ldrLsl3 rt _ _    => some rt
  | .strZero _ _       => none
  | .strLsl3 _ _ _     => none
  | .ldrDLsl3 _ _ _    => none
  | .strDLsl3 _ _ _    => none
  | .cmpZero _         => none
  | .tstBit _ _        => none
  | .bCond _ _         => none
  | .cbz _ _           => none
  | .cbnz _ _          => none
  | .tbz _ _ _         => none
  | .tbnz _ _ _        => none

/-- An instruction is ABI-compliant for `(os, isaMask)` if any GPR it writes is either
    allocatable in `allocatableGprMask os isaMask` or one of the two intra-procedure
    scratch registers `ip0`/`ip1` (or `xzr`, whose writes are no-ops). -/
def instAbiCompliant (os : TargetOs) (isaMask : BitVec 32) (inst : Inst) : Prop :=
  match instDestGpr inst with
  | none    => True
  | some rd => isAllocatableGpr os isaMask rd = true ∨ rd = ip0 ∨ rd = ip1 ∨ rd = xzr

/-- Under `reserve_x18 os = true`, no ABI-compliant instruction can have `x18` as destination. -/
theorem instAbiCompliant_dest_ne_x18 (os : TargetOs) (isaMask : BitVec 32) (inst : Inst)
    (hres : reserve_x18 os = true) (hcomp : instAbiCompliant os isaMask inst) :
    ∀ rd, instDestGpr inst = some rd → rd ≠ x18 := by
  intro rd hrd heq
  subst heq
  simp only [instAbiCompliant, hrd] at hcomp
  rcases hcomp with halloc | hip0 | hip1 | hxzr
  · rw [x18_not_allocatable_when_reserved os hres isaMask] at halloc
    exact Bool.false_ne_true halloc
  · exact (by decide : x18 ≠ ip0) hip0
  · exact (by decide : x18 ≠ ip1) hip1
  · exact (by decide : x18 ≠ xzr) hxzr

/-- Any single ABI-compliant instruction under `reserve_x18 os = true` strictly preserves `x18`. -/
theorem stepInst_preserves_x18 (os : TargetOs) (isaMask : BitVec 32)
    (st : MachineState) (inst : Inst)
    (hres : reserve_x18 os = true) (hcomp : instAbiCompliant os isaMask inst) :
    readGpr (stepInst st inst).gprs x18 = readGpr st.gprs x18 := by
  have hne : ∀ rd, instDestGpr inst = some rd → x18 ≠ rd := fun rd hrd h =>
    instAbiCompliant_dest_ne_x18 os isaMask inst hres hcomp rd hrd h.symm
  cases inst with
  | mov rd rn =>
      exact readGpr_writeGpr_ne _ rd x18 _ (hne rd rfl)
  | movImm rd imm =>
      exact readGpr_writeGpr_ne _ rd x18 _ (hne rd rfl)
  | addReg rd rn rm =>
      exact readGpr_writeGpr_ne _ rd x18 _ (hne rd rfl)
  | addLsl3 rd rn rm =>
      exact readGpr_writeGpr_ne _ rd x18 _ (hne rd rfl)
  | lslImm rd rn sh =>
      exact readGpr_writeGpr_ne _ rd x18 _ (hne rd rfl)
  | ldrZero rt rn =>
      exact readGpr_writeGpr_ne _ rt x18 _ (hne rt rfl)
  | ldrLsl3 rt rn rm =>
      exact readGpr_writeGpr_ne _ rt x18 _ (hne rt rfl)
  | strZero _ _      => rfl
  | strLsl3 _ _ _    => rfl
  | ldrDLsl3 _ _ _   => rfl
  | strDLsl3 _ _ _   => rfl
  | cmpZero _        => rfl
  | tstBit _ _       => rfl
  | bCond _ _        => rfl
  | cbz _ _          => rfl
  | cbnz _ _         => rfl
  | tbz _ _ _        => rfl
  | tbnz _ _ _       => rfl

/-- End-to-end induction: ANY program of ABI-compliant instructions under `reserve_x18 os = true`
    guarantees zero writes to `x18` across all allocator choices. -/
theorem execProg_preserves_x18 (os : TargetOs) (isaMask : BitVec 32)
    (st : MachineState) (prog : List Inst)
    (hres : reserve_x18 os = true)
    (hcomp : ∀ inst, inst ∈ prog → instAbiCompliant os isaMask inst) :
    readGpr (execProg st prog).gprs x18 = readGpr st.gprs x18 := by
  induction prog generalizing st with
  | nil => rfl
  | cons i is ih =>
      have hi : instAbiCompliant os isaMask i := hcomp i (List.Mem.head is)
      have his : ∀ inst, inst ∈ is → instAbiCompliant os isaMask inst :=
        fun inst hmem => hcomp inst (List.Mem.tail i hmem)
      rw [execProg, ih (stepInst st i) his, stepInst_preserves_x18 os isaMask st i hres hi]

/-- Explicit Darwin (`aarch64-macos`) and Win64 (`aarch64-windows`) specialization:
    every ABI-compliant program preserves `x18` identically. -/
theorem darwin_win64_execProg_preserves_x18 (os : TargetOs)
    (hos : os = .darwinAarch64 ∨ os = .win64Aarch64)
    (isaMask : BitVec 32) (st : MachineState) (prog : List Inst)
    (hcomp : ∀ inst, inst ∈ prog → instAbiCompliant os isaMask inst) :
    readGpr (execProg st prog).gprs x18 = readGpr st.gprs x18 := by
  have hres : reserve_x18 os = true := by
    rcases hos with rfl | rfl <;> rfl
  exact execProg_preserves_x18 os isaMask st prog hres hcomp

/-! ## Part 3: `LSL #3` Scaled Address Calculation, 32-Bit Encoding, & Folding -/

/-- Exact 64-bit arithmetic identity: `idx <<< 3 = idx * 8#64` for all 64-bit words `idx`. -/
theorem shl3_eq_mul8 (idx : Word) : (idx <<< 3) = idx * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- Exact scaled addressing theorem: `scaledAddrLsl3 base idx = base + idx * 8#64`. -/
theorem scaledAddrLsl3_eq_base_add_idx_mul_8 (base idx : Word) :
    scaledAddrLsl3 base idx = base + idx * 8#64 := by
  unfold scaledAddrLsl3
  rw [shl3_eq_mul8]

/-- Decoded fields of a 64-bit ARMv8-A `LDR`/`STR [xN, xM, LSL #3]` instruction word. -/
structure RegLsl3Fields where
  isLoad : Bool
  isFp   : Bool
  rt     : Gpr
  rn     : Gpr
  rm     : Gpr
  deriving DecidableEq, Repr

/-- Extract `w` bits starting at bit position `pos` from a 32-bit instruction word. -/
def extractBits32 (word : InsnWord) (pos width : Nat) : Nat :=
  (word.toNat / (2 ^ pos)) % (2 ^ width)

/-- 32-bit ARMv8-A encoding of 64-bit GPR (`isFp = false`) or FP (`isFp = true`)
    `LDR`/`STR [xN, xM, LSL #3]`, matching `enc_a64_reg_lsl3` in
    `zed/backend/arm64_full/arm64_opt_addr_index_helpers.zed`:
      - `[31:30]` = `0b11` (64-bit size)
      - `[29:27]` = `0b111` (load/store register)
      - `[26]`    = `V` (`isFp`)
      - `[25:24]` = `0b00`
      - `[23:22]` = `opc` (`0b01` load, `0b00` store)
      - `[21]`    = `1` (register offset)
      - `[20:16]` = `Rm` (index register, `0..30`)
      - `[15:10]` = `0b011110` (`option=011` LSL, `S=1` scale `#3`, fixed `10`)
      - `[9:5]`   = `Rn` (base register)
      - `[4:0]`   = `Rt` (target register) -/
def encRegLsl3Word (isLoad isFp : Bool) (rt rn rm : Gpr) : InsnWord :=
  let sizeField : Nat := 3 * 2 ^ 30
  let top3Field : Nat := 7 * 2 ^ 27
  let vField    : Nat := (if isFp then 1 else 0) * 2 ^ 26
  let opcField  : Nat := (if isLoad then 1 else 0) * 2 ^ 22
  let bit21     : Nat := 1 * 2 ^ 21
  let rmField   : Nat := rm.val * 2 ^ 16
  let optSField : Nat := 30 * 2 ^ 10
  let rnField   : Nat := rn.val * 2 ^ 5
  let rtField   : Nat := rt.val
  BitVec.ofNat 32 (sizeField + top3Field + vField + opcField + bit21 +
                   rmField + optSField + rnField + rtField)

/-- Validated encoder matching `enc_a64_reg_lsl3`: requires `rm.val < 31` (`ok_r30`). -/
def encRegLsl3 (isLoad isFp : Bool) (rt rn rm : Gpr) : Option InsnWord :=
  if rm.val < 31 then some (encRegLsl3Word isLoad isFp rt rn rm) else none

/-- 32-bit decoder matching `dec_a64_addr_index` for `#regLsl3`. -/
def decRegLsl3 (w : InsnWord) : Option RegLsl3Fields :=
  let top5   := extractBits32 w 27 5
  let modeHi := extractBits32 w 24 2
  let opc    := extractBits32 w 22 2
  let vBit   := extractBits32 w 26 1
  let bit21  := extractBits32 w 21 1
  let rmNat  := extractBits32 w 16 5
  let lo6    := extractBits32 w 10 6
  let rnNat  := extractBits32 w 5  5
  let rtNat  := extractBits32 w 0  5
  if top5 == 31 && modeHi == 0 && opc ≤ 1 && bit21 == 1 && lo6 == 30 && rmNat < 31 then
    if hrt : rtNat < 32 then
      if hrn : rnNat < 32 then
        if hrm : rmNat < 32 then
          some { isLoad := (opc == 1), isFp := (vBit == 1),
                 rt := ⟨rtNat, hrt⟩, rn := ⟨rnNat, hrn⟩, rm := ⟨rmNat, hrm⟩ }
        else none
      else none
    else none
  else none

/-- Exact encoding-decoding round-trip for 64-bit `LDR`/`STR [xN, xM, LSL #3]`. -/
theorem enc_dec_regLsl3_roundtrip (isLoad isFp : Bool) (rt rn rm : Gpr) (hrm : rm.val < 31) :
    decRegLsl3 (encRegLsl3Word isLoad isFp rt rn rm) =
      some { isLoad := isLoad, isFp := isFp, rt := rt, rn := rn, rm := rm } := by
  unfold decRegLsl3 encRegLsl3Word extractBits32
  have hrt := rt.isLt
  have hrn := rn.isLt
  have hrm32 := rm.isLt
  cases isLoad <;> cases isFp <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
  · have hb : 3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val < 2 ^ 32 := by omega
    simp only [Nat.mod_eq_of_lt hb,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 27 % 2 ^ 5 = 31 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 24 % 2 ^ 2 = 0 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 22 % 2 ^ 2 = 0 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 26 % 2 ^ 1 = 0 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 21 % 2 ^ 1 = 1 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 16 % 2 ^ 5 = rm.val by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 10 % 2 ^ 6 = 30 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 5 % 2 ^ 5 = rn.val by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 0 % 2 ^ 5 = rt.val by omega]
    simp [hrm, hrt, hrn, hrm32]
  · have hb : 3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val < 2 ^ 32 := by omega
    simp only [Nat.mod_eq_of_lt hb,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 27 % 2 ^ 5 = 31 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 24 % 2 ^ 2 = 0 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 22 % 2 ^ 2 = 0 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 26 % 2 ^ 1 = 1 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 21 % 2 ^ 1 = 1 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 16 % 2 ^ 5 = rm.val by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 10 % 2 ^ 6 = 30 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 5 % 2 ^ 5 = rn.val by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 0 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 0 % 2 ^ 5 = rt.val by omega]
    simp [hrm, hrt, hrn, hrm32]
  · have hb : 3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val < 2 ^ 32 := by omega
    simp only [Nat.mod_eq_of_lt hb,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 27 % 2 ^ 5 = 31 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 24 % 2 ^ 2 = 0 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 22 % 2 ^ 2 = 1 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 26 % 2 ^ 1 = 0 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 21 % 2 ^ 1 = 1 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 16 % 2 ^ 5 = rm.val by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 10 % 2 ^ 6 = 30 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 5 % 2 ^ 5 = rn.val by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 0 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 0 % 2 ^ 5 = rt.val by omega]
    simp [hrm, hrt, hrn, hrm32]
  · have hb : 3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val < 2 ^ 32 := by omega
    simp only [Nat.mod_eq_of_lt hb,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 27 % 2 ^ 5 = 31 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 24 % 2 ^ 2 = 0 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 22 % 2 ^ 2 = 1 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 26 % 2 ^ 1 = 1 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 21 % 2 ^ 1 = 1 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 16 % 2 ^ 5 = rm.val by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 10 % 2 ^ 6 = 30 by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 5 % 2 ^ 5 = rn.val by omega,
      show (3 * 2 ^ 30 + 7 * 2 ^ 27 + 1 * 2 ^ 26 + 1 * 2 ^ 22 + 1 * 2 ^ 21 +
        rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val) / 2 ^ 0 % 2 ^ 5 = rt.val by omega]
    simp [hrm, hrt, hrn, hrm32]

/-- Concrete bit-exact check matching `zed/backend/arm64/switch_lut.zed`:
    `LDR x0, [x10, x9, LSL #3]` = `0xF869_7940`. -/
theorem enc_ldr_x0_x10_x9_lsl3_exact :
    encRegLsl3Word true false x0 x10 x9 = 0xF8697940#32 := by
  decide

/-- `LDR rt, [rn, rm, LSL #3]` loads the exact 64-bit word at `base + idx * 8`. -/
theorem ldr_lsl3_computes_exact_addr (st : MachineState) (rt : Gpr) (rn : BaseReg) (rm : Gpr)
    (hrt : rt ≠ xzr) :
    readGpr (stepInst st (.ldrLsl3 rt rn rm)).gprs rt =
      load64 st.mem (readBase st rn + readGpr st.gprs rm * 8#64) := by
  simp only [stepInst, scaledAddrLsl3_eq_base_add_idx_mul_8]
  exact readGpr_writeGpr_same st.gprs rt _ hrt

/-- `STR rt, [rn, rm, LSL #3]` stores `readGpr st.gprs rt` at the exact address `base + idx * 8`. -/
theorem str_lsl3_stores_exact_addr (st : MachineState) (rt : Gpr) (rn : BaseReg) (rm : Gpr) :
    (stepInst st (.strLsl3 rt rn rm)).mem =
      store64 st.mem (readBase st rn + readGpr st.gprs rm * 8#64) (readGpr st.gprs rt) := by
  simp only [stepInst, scaledAddrLsl3_eq_base_add_idx_mul_8]

/-- 64-bit FP `LDR dT, [rn, rm, LSL #3]` loads from exact `base + idx * 8`. -/
theorem ldrD_lsl3_computes_exact_addr (st : MachineState) (dt : Fpr) (rn : BaseReg) (rm : Gpr) :
    readFpr (stepInst st (.ldrDLsl3 dt rn rm)).fprs dt =
      load64 st.mem (readBase st rn + readGpr st.gprs rm * 8#64) := by
  simp only [stepInst, scaledAddrLsl3_eq_base_add_idx_mul_8]
  exact readFpr_writeFpr_same st.fprs dt _

/-- 64-bit FP `STR dT, [rn, rm, LSL #3]` stores to exact `base + idx * 8`. -/
theorem strD_lsl3_stores_exact_addr (st : MachineState) (dt : Fpr) (rn : BaseReg) (rm : Gpr) :
    (stepInst st (.strDLsl3 dt rn rm)).mem =
      store64 st.mem (readBase st rn + readGpr st.gprs rm * 8#64) (readFpr st.fprs dt) := by
  simp only [stepInst, scaledAddrLsl3_eq_base_add_idx_mul_8]

/-- Store-then-load round-trip via `STR`/`LDR [rn, rm, LSL #3]` recovers the stored value. -/
theorem ldr_str_lsl3_roundtrip (st : MachineState) (rsrc rdst : Gpr) (rn : BaseReg) (rm : Gpr)
    (hrdst : rdst ≠ xzr) :
    readGpr (execProg st [.strLsl3 rsrc rn rm, .ldrLsl3 rdst rn rm]).gprs rdst =
      readGpr st.gprs rsrc := by
  simp only [execProg, stepInst, readBase]
  rw [readGpr_writeGpr_same _ rdst _ hrdst]
  exact load64_store64_same st.mem _ (readGpr st.gprs rsrc)

/-- 2-instruction `LSL #3` load folding soundness (`arm64_opt_addr_index.zed`):
    `[ADD tmp, xn, xm, LSL #3; LDR rt, [tmp]]` ≡ `[LDR rt, [xn, xm, LSL #3]]`
    on all live registers (modulo dead `tmp`), FP registers, SP, NZCV, and memory. -/
theorem add_lsl3_ldr_to_ldrLsl3_sound (st : MachineState) (tmp rt xn xm : Gpr)
    (htmp_nz : tmp ≠ xzr) :
    stateEqModDeadRegs (fun r => r = tmp ∧ r ≠ rt)
      (execProg st [.addLsl3 tmp xn xm, .ldrZero rt (.gpr tmp)])
      (execProg st [.ldrLsl3 rt (.gpr xn) xm]) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro r hlive
  simp only [execProg, stepInst, readBase, readGpr_writeGpr_same _ tmp _ htmp_nz]
  by_cases hrrt : r = rt
  · subst hrrt
    by_cases hrt_xz : r = xzr
    · simp [hrt_xz, readGpr_xzr]
    · simp [readGpr_writeGpr_same _ r _ hrt_xz]
  · have hrtmp : r ≠ tmp := fun h => hlive ⟨h, hrrt⟩
    rw [readGpr_writeGpr_ne _ rt r _ hrrt, readGpr_writeGpr_ne _ tmp r _ hrtmp,
        readGpr_writeGpr_ne _ rt r _ hrrt]

/-- 3-instruction `LSL #3` load folding soundness (`check_reg_lsl3_triple`):
    `[LSL ix, xm, #3; ADD tmp, xn, ix; LDR rt, [tmp]]` ≡ `[LDR rt, [xn, xm, LSL #3]]`
    when `ix ≠ xzr`, `tmp ≠ xzr`, `ix ≠ xn`, modulo dead `{ix, tmp}`. -/
theorem lsl3_add_ldr_to_ldrLsl3_sound (st : MachineState) (ix tmp rt xn xm : Gpr)
    (hix_nz : ix ≠ xzr) (htmp_nz : tmp ≠ xzr) (hix_xn : xn ≠ ix) :
    stateEqModDeadRegs (fun r => (r = ix ∨ r = tmp) ∧ r ≠ rt)
      (execProg st [.lslImm ix xm ⟨3, by decide⟩, .addReg tmp xn ix, .ldrZero rt (.gpr tmp)])
      (execProg st [.ldrLsl3 rt (.gpr xn) xm]) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro r hlive
  simp only [execProg, stepInst, readBase, scaledAddrLsl3,
             readGpr_writeGpr_same _ tmp _ htmp_nz,
             readGpr_writeGpr_same _ ix _ hix_nz,
             readGpr_writeGpr_ne _ ix xn _ hix_xn]
  by_cases hrrt : r = rt
  · subst hrrt
    by_cases hrt_xz : r = xzr
    · simp [hrt_xz, readGpr_xzr]
    · simp [readGpr_writeGpr_same _ r _ hrt_xz]
  · have hrix : r ≠ ix := fun h => hlive ⟨Or.inl h, hrrt⟩
    have hrtmp : r ≠ tmp := fun h => hlive ⟨Or.inr h, hrrt⟩
    rw [readGpr_writeGpr_ne _ rt r _ hrrt,
        readGpr_writeGpr_ne _ tmp r _ hrtmp,
        readGpr_writeGpr_ne _ ix r _ hrix,
        readGpr_writeGpr_ne _ rt r _ hrrt]

/-- 2-instruction `LSL #3` store folding soundness:
    `[ADD tmp, xn, xm, LSL #3; STR rt, [tmp]]` ≡ `[STR rt, [xn, xm, LSL #3]]`
    when `tmp ≠ xzr` and `rt ≠ tmp`, preserving exact memory and all live registers. -/
theorem add_lsl3_str_to_strLsl3_sound (st : MachineState) (tmp rt xn xm : Gpr)
    (htmp_nz : tmp ≠ xzr) (hrt_tmp : rt ≠ tmp) :
    stateEqModDeadRegs (fun r => r = tmp)
      (execProg st [.addLsl3 tmp xn xm, .strZero rt (.gpr tmp)])
      (execProg st [.strLsl3 rt (.gpr xn) xm]) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro r hne
    simp only [execProg, stepInst]
    exact readGpr_writeGpr_ne _ tmp r _ hne
  · simp only [execProg, stepInst, readBase,
               readGpr_writeGpr_same _ tmp _ htmp_nz,
               readGpr_writeGpr_ne _ tmp rt _ hrt_tmp]

/-! ## Part 4: `CBZ`/`CBNZ` & `TBZ`/`TBNZ` Branch Fusion & Encoding Soundness -/

theorem cmpZero_eq_iff_zero (v : Word) :
    evalCond .eq (cmpZeroFlags v) = (v == 0#64) := rfl

theorem cmpZero_ne_iff_nonzero (v : Word) :
    evalCond .ne (cmpZeroFlags v) = (v != 0#64) := by
  simp [evalCond, cmpZeroFlags, bne]

theorem cmpZero_lt_iff_bit63 (v : Word) :
    evalCond .lt (cmpZeroFlags v) = v.getLsbD 63 := by
  simp [evalCond, cmpZeroFlags, BitVec.msb_eq_getLsbD_last]

theorem cmpZero_mi_iff_bit63 (v : Word) :
    evalCond .mi (cmpZeroFlags v) = v.getLsbD 63 := by
  simp [evalCond, cmpZeroFlags, BitVec.msb_eq_getLsbD_last]

theorem cmpZero_ge_iff_not_bit63 (v : Word) :
    evalCond .ge (cmpZeroFlags v) = !(v.getLsbD 63) := by
  simp [evalCond, cmpZeroFlags, BitVec.msb_eq_getLsbD_last]

/-- Core bit-test equivalence for `TBZ`/`TBNZ`:
    `(v &&& (1 << b)) == 0` iff bit `b` of `v` is `false` (0). -/
theorem tstBit_z_iff_bit_false (v : Word) (b : Fin 64) :
    ((v &&& bitMask64 b) == 0#64) = !(v.getLsbD b.val) := by
  have hbit : ∀ i, i < 64 → (v &&& bitMask64 b).getLsbD i = (decide (i = b.val) && v.getLsbD i) := by
    intro i hi
    simp only [bitMask64, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    by_cases heq : i = b.val
    · subst heq
      simp [hi]
    · by_cases hle : b.val ≤ i
      · have hpos : i - b.val ≥ 1 := by omega
        have htb : Nat.testBit 1 (i - b.val) = false := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ (i - b.val) ≥ 2 := by
            have : 2 ^ 1 ≤ 2 ^ (i - b.val) := Nat.pow_le_pow_right (by decide) hpos
            omega
          have hdiv : 1 / 2 ^ (i - b.val) = 0 := Nat.div_eq_of_lt (by omega)
          simp [hdiv]
        simp [heq, htb]
      · simp [heq, hle]
  cases hvb : v.getLsbD b.val with
  | false =>
      have hzero : (v &&& bitMask64 b) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [hbit i hi]
        by_cases heq : i = b.val
        · subst heq
          simp only [decide_true, Bool.true_and, BitVec.getLsbD_zero]
          exact hvb
        · simp [heq]
      simp [hzero]
  | true =>
      have hne : (v &&& bitMask64 b) ≠ 0#64 := by
        intro heq
        have hb := congrArg (fun w => w.getLsbD b.val) heq
        rw [hbit b.val b.isLt, hvb] at hb
        simp at hb
      simp [hne]

theorem tstBit_eq_iff_bit_zero (v : Word) (b : Fin 64) :
    evalCond .eq (tstBitFlags v b) = !(v.getLsbD b.val) :=
  tstBit_z_iff_bit_false v b

theorem tstBit_ne_iff_bit_one (v : Word) (b : Fin 64) :
    evalCond .ne (tstBitFlags v b) = v.getLsbD b.val := by
  simp [evalCond, tstBitFlags, tstBit_z_iff_bit_false]

/-- Exact branch fusion equivalence: `CMP x, #0; B.EQ target` ↔ `CBZ x, target`.
    Both sequences produce identical taken/fallthrough target PC (adjusted by the 4-byte
    code-size reduction on fallthrough) and identical `(gprs, fprs, sp, mem)`. -/
theorem cmp_zero_beq_iff_cbz_sound (st : MachineState) (x : Gpr) (target : Word) :
    let sOrig := execProg st [.cmpZero x, .bCond .eq target]
    let sFused := execProg { st with pc := st.pc + 4#64 } [.cbz x target]
    stateEqModNzcv sOrig sFused := by
  simp only [execProg, stepInst, cmpZero_eq_iff_zero]
  exact stateEqModNzcv_refl _

/-- Exact branch fusion equivalence: `CMP x, #0; B.NE target` ↔ `CBNZ x, target`. -/
theorem cmp_zero_bne_iff_cbnz_sound (st : MachineState) (x : Gpr) (target : Word) :
    let sOrig := execProg st [.cmpZero x, .bCond .ne target]
    let sFused := execProg { st with pc := st.pc + 4#64 } [.cbnz x target]
    stateEqModNzcv sOrig sFused := by
  simp only [execProg, stepInst, cmpZero_ne_iff_nonzero]
  exact stateEqModNzcv_refl _

/-- Exact bit-test branch fusion equivalence: `TST x, #(1 << b); B.EQ target` ↔ `TBZ x, #b, target`. -/
theorem tst_bit_beq_iff_tbz_sound (st : MachineState) (x : Gpr) (b : Fin 64) (target : Word) :
    let sOrig := execProg st [.tstBit x b, .bCond .eq target]
    let sFused := execProg { st with pc := st.pc + 4#64 } [.tbz x b target]
    stateEqModNzcv sOrig sFused := by
  simp only [execProg, stepInst, tstBit_eq_iff_bit_zero]
  exact stateEqModNzcv_refl _

/-- Exact bit-test branch fusion equivalence: `TST x, #(1 << b); B.NE target` ↔ `TBNZ x, #b, target`. -/
theorem tst_bit_bne_iff_tbnz_sound (st : MachineState) (x : Gpr) (b : Fin 64) (target : Word) :
    let sOrig := execProg st [.tstBit x b, .bCond .ne target]
    let sFused := execProg { st with pc := st.pc + 4#64 } [.tbnz x b target]
    stateEqModNzcv sOrig sFused := by
  simp only [execProg, stepInst, tstBit_ne_iff_bit_one]
  exact stateEqModNzcv_refl _

/-- Sign-bit branch fusion (`arm64_opt_branch_csel.zed`): `CMP x, #0; B.LT target` ↔ `TBNZ x, #63, target`. -/
theorem cmp_zero_blt_iff_tbnz63_sound (st : MachineState) (x : Gpr) (target : Word) :
    let sOrig := execProg st [.cmpZero x, .bCond .lt target]
    let sFused := execProg { st with pc := st.pc + 4#64 } [.tbnz x ⟨63, by decide⟩ target]
    stateEqModNzcv sOrig sFused := by
  simp only [execProg, stepInst, cmpZero_lt_iff_bit63]
  exact stateEqModNzcv_refl _

/-- Sign-bit branch fusion: `CMP x, #0; B.MI target` ↔ `TBNZ x, #63, target`. -/
theorem cmp_zero_bmi_iff_tbnz63_sound (st : MachineState) (x : Gpr) (target : Word) :
    let sOrig := execProg st [.cmpZero x, .bCond .mi target]
    let sFused := execProg { st with pc := st.pc + 4#64 } [.tbnz x ⟨63, by decide⟩ target]
    stateEqModNzcv sOrig sFused := by
  simp only [execProg, stepInst, cmpZero_mi_iff_bit63]
  exact stateEqModNzcv_refl _

/-- Sign-bit branch fusion: `CMP x, #0; B.GE target` ↔ `TBZ x, #63, target`. -/
theorem cmp_zero_bge_iff_tbz63_sound (st : MachineState) (x : Gpr) (target : Word) :
    let sOrig := execProg st [.cmpZero x, .bCond .ge target]
    let sFused := execProg { st with pc := st.pc + 4#64 } [.tbz x ⟨63, by decide⟩ target]
    stateEqModNzcv sOrig sFused := by
  simp only [execProg, stepInst, cmpZero_ge_iff_not_bit63]
  exact stateEqModNzcv_refl _

/-- `CBZ`/`CBNZ`/`TBZ`/`TBNZ` never clobber NZCV condition flags. -/
theorem cbz_tbz_preserves_nzcv (st : MachineState) (x : Gpr) (b : Fin 64) (target : Word) :
    (stepInst st (.cbz x target)).nzcv = st.nzcv ∧
    (stepInst st (.cbnz x target)).nzcv = st.nzcv ∧
    (stepInst st (.tbz x b target)).nzcv = st.nzcv ∧
    (stepInst st (.tbnz x b target)).nzcv = st.nzcv :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 32-bit ARMv8-A encoding of 64-bit `CBZ` (`isNz = false`) / `CBNZ` (`isNz = true`)
    with 19-bit unsigned-encoded offset `imm19` (`0 ≤ imm19 < 2^19`). -/
def encCbzWord (isNz : Bool) (rt : Gpr) (imm19 : Fin (2 ^ 19)) : InsnWord :=
  let sfField  : Nat := 1 * 2 ^ 31
  let fixedHi  : Nat := 26 * 2 ^ 25 -- `0b011010` at bits `[30:25]`
  let opField  : Nat := (if isNz then 1 else 0) * 2 ^ 24
  let immField : Nat := imm19.val * 2 ^ 5
  BitVec.ofNat 32 (sfField + fixedHi + opField + immField + rt.val)

structure CbzFields where
  isNz  : Bool
  rt    : Gpr
  imm19 : Fin (2 ^ 19)
  deriving DecidableEq, Repr

def decCbzWord (w : InsnWord) : Option CbzFields :=
  let sf     := extractBits32 w 31 1
  let fixed  := extractBits32 w 25 6
  let op     := extractBits32 w 24 1
  let immNat := extractBits32 w 5 19
  let rtNat  := extractBits32 w 0 5
  if sf == 1 && fixed == 26 then
    if hrt : rtNat < 32 then
      if himm : immNat < 2 ^ 19 then
        some { isNz := (op == 1), rt := ⟨rtNat, hrt⟩, imm19 := ⟨immNat, himm⟩ }
      else none
    else none
  else none

theorem enc_dec_cbz_roundtrip (isNz : Bool) (rt : Gpr) (imm19 : Fin (2 ^ 19)) :
    decCbzWord (encCbzWord isNz rt imm19) =
      some { isNz := isNz, rt := rt, imm19 := imm19 } := by
  unfold decCbzWord encCbzWord extractBits32
  have hrt := rt.isLt
  have himm := imm19.isLt
  cases isNz <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
  · have hb : 1 * 2 ^ 31 + 26 * 2 ^ 25 + 0 * 2 ^ 24 + imm19.val * 2 ^ 5 + rt.val < 2 ^ 32 := by omega
    simp only [Nat.mod_eq_of_lt hb,
      show (1 * 2 ^ 31 + 26 * 2 ^ 25 + 0 * 2 ^ 24 + imm19.val * 2 ^ 5 + rt.val) / 2 ^ 31 % 2 ^ 1 = 1 by omega,
      show (1 * 2 ^ 31 + 26 * 2 ^ 25 + 0 * 2 ^ 24 + imm19.val * 2 ^ 5 + rt.val) / 2 ^ 25 % 2 ^ 6 = 26 by omega,
      show (1 * 2 ^ 31 + 26 * 2 ^ 25 + 0 * 2 ^ 24 + imm19.val * 2 ^ 5 + rt.val) / 2 ^ 24 % 2 ^ 1 = 0 by omega,
      show (1 * 2 ^ 31 + 26 * 2 ^ 25 + 0 * 2 ^ 24 + imm19.val * 2 ^ 5 + rt.val) / 2 ^ 5 % 2 ^ 19 = imm19.val by omega,
      show (1 * 2 ^ 31 + 26 * 2 ^ 25 + 0 * 2 ^ 24 + imm19.val * 2 ^ 5 + rt.val) / 2 ^ 0 % 2 ^ 5 = rt.val by omega]
    simp [hrt, himm]
  · have hb : 1 * 2 ^ 31 + 26 * 2 ^ 25 + 1 * 2 ^ 24 + imm19.val * 2 ^ 5 + rt.val < 2 ^ 32 := by omega
    simp only [Nat.mod_eq_of_lt hb,
      show (1 * 2 ^ 31 + 26 * 2 ^ 25 + 1 * 2 ^ 24 + imm19.val * 2 ^ 5 + rt.val) / 2 ^ 31 % 2 ^ 1 = 1 by omega,
      show (1 * 2 ^ 31 + 26 * 2 ^ 25 + 1 * 2 ^ 24 + imm19.val * 2 ^ 5 + rt.val) / 2 ^ 25 % 2 ^ 6 = 26 by omega,
      show (1 * 2 ^ 31 + 26 * 2 ^ 25 + 1 * 2 ^ 24 + imm19.val * 2 ^ 5 + rt.val) / 2 ^ 24 % 2 ^ 1 = 1 by omega,
      show (1 * 2 ^ 31 + 26 * 2 ^ 25 + 1 * 2 ^ 24 + imm19.val * 2 ^ 5 + rt.val) / 2 ^ 5 % 2 ^ 19 = imm19.val by omega,
      show (1 * 2 ^ 31 + 26 * 2 ^ 25 + 1 * 2 ^ 24 + imm19.val * 2 ^ 5 + rt.val) / 2 ^ 0 % 2 ^ 5 = rt.val by omega]
    simp [hrt, himm]

/-- 32-bit ARMv8-A encoding of `TBZ` (`isNz = false`) / `TBNZ` (`isNz = true`)
    with split bit index `b5 = bit / 32` (bit 31), `b40 = bit % 32` (bits `[23:19]`),
    and 14-bit offset `imm14` (bits `[18:5]`). -/
def encTbzWord (isNz : Bool) (rt : Gpr) (bit : Fin 64) (imm14 : Fin (2 ^ 14)) : InsnWord :=
  let b5Field  : Nat := (bit.val / 32) * 2 ^ 31
  let fixedHi  : Nat := 27 * 2 ^ 25 -- `0b011011` at bits `[30:25]`
  let opField  : Nat := (if isNz then 1 else 0) * 2 ^ 24
  let b40Field : Nat := (bit.val % 32) * 2 ^ 19
  let immField : Nat := imm14.val * 2 ^ 5
  BitVec.ofNat 32 (b5Field + fixedHi + opField + b40Field + immField + rt.val)

structure TbzFields where
  isNz  : Bool
  rt    : Gpr
  bit   : Fin 64
  imm14 : Fin (2 ^ 14)
  deriving DecidableEq, Repr

def decTbzWord (w : InsnWord) : Option TbzFields :=
  let b5     := extractBits32 w 31 1
  let fixed  := extractBits32 w 25 6
  let op     := extractBits32 w 24 1
  let b40    := extractBits32 w 19 5
  let immNat := extractBits32 w 5 14
  let rtNat  := extractBits32 w 0 5
  let bitNat := b5 * 32 + b40
  if fixed == 27 then
    if hrt : rtNat < 32 then
      if hbit : bitNat < 64 then
        if himm : immNat < 2 ^ 14 then
          some { isNz := (op == 1), rt := ⟨rtNat, hrt⟩, bit := ⟨bitNat, hbit⟩, imm14 := ⟨immNat, himm⟩ }
        else none
      else none
    else none
  else none

theorem enc_dec_tbz_roundtrip (isNz : Bool) (rt : Gpr) (bit : Fin 64) (imm14 : Fin (2 ^ 14)) :
    decTbzWord (encTbzWord isNz rt bit imm14) =
      some { isNz := isNz, rt := rt, bit := bit, imm14 := imm14 } := by
  unfold decTbzWord encTbzWord extractBits32
  have hrt := rt.isLt
  have hbit := bit.isLt
  have himm := imm14.isLt
  cases isNz <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
  · have hb : (bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 0 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val < 2 ^ 32 := by omega
    simp only [Nat.mod_eq_of_lt hb,
      show ((bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 0 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val) / 2 ^ 31 % 2 ^ 1 = bit.val / 32 by omega,
      show ((bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 0 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val) / 2 ^ 25 % 2 ^ 6 = 27 by omega,
      show ((bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 0 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val) / 2 ^ 24 % 2 ^ 1 = 0 by omega,
      show ((bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 0 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val) / 2 ^ 19 % 2 ^ 5 = bit.val % 32 by omega,
      show ((bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 0 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val) / 2 ^ 5 % 2 ^ 14 = imm14.val by omega,
      show ((bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 0 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val) / 2 ^ 0 % 2 ^ 5 = rt.val by omega,
      show bit.val / 32 * 32 + bit.val % 32 = bit.val by omega]
    simp [hrt, hbit, himm]
  · have hb : (bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 1 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val < 2 ^ 32 := by omega
    simp only [Nat.mod_eq_of_lt hb,
      show ((bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 1 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val) / 2 ^ 31 % 2 ^ 1 = bit.val / 32 by omega,
      show ((bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 1 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val) / 2 ^ 25 % 2 ^ 6 = 27 by omega,
      show ((bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 1 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val) / 2 ^ 24 % 2 ^ 1 = 1 by omega,
      show ((bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 1 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val) / 2 ^ 19 % 2 ^ 5 = bit.val % 32 by omega,
      show ((bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 1 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val) / 2 ^ 5 % 2 ^ 14 = imm14.val by omega,
      show ((bit.val / 32) * 2 ^ 31 + 27 * 2 ^ 25 + 1 * 2 ^ 24 +
        (bit.val % 32) * 2 ^ 19 + imm14.val * 2 ^ 5 + rt.val) / 2 ^ 0 % 2 ^ 5 = rt.val by omega,
      show bit.val / 32 * 32 + bit.val % 32 = bit.val by omega]
    simp [hrt, hbit, himm]

/-! ## Part 5: Combined End-to-End Theorem & Fail-Closed Negative-Control Counterexamples -/

/-- Combined end-to-end guarantee: on Darwin or Win64, a fused `LDR [xn, xm, LSL #3]; CBZ`
    sequence with ABI-compliant destination `rt` simultaneously:
      (1) preserves `x18` identically,
      (2) loads from exact `base + idx * 8`, and
      (3) takes the exact branch target iff the loaded value is zero. -/
theorem darwin_win64_lsl3_cbz_combined (os : TargetOs)
    (hos : os = .darwinAarch64 ∨ os = .win64Aarch64)
    (isaMask : BitVec 32) (st : MachineState) (rt : Gpr) (rn : BaseReg) (rm : Gpr) (target : Word)
    (halloc : isAllocatableGpr os isaMask rt = true)
    (hrt_nz : rt ≠ xzr) :
    let st' := execProg st [.ldrLsl3 rt rn rm, .cbz rt target]
    readGpr st'.gprs x18 = readGpr st.gprs x18 ∧
    readGpr st'.gprs rt = load64 st.mem (readBase st rn + readGpr st.gprs rm * 8#64) ∧
    st'.pc = (if load64 st.mem (readBase st rn + readGpr st.gprs rm * 8#64) == 0#64
              then target else st.pc + 8#64) := by
  have hcomp : ∀ inst, inst ∈ [.ldrLsl3 rt rn rm, .cbz rt target] →
      instAbiCompliant os isaMask inst := by
    intro inst hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact Or.inl halloc
    · trivial
  have hx18 := darwin_win64_execProg_preserves_x18 os hos isaMask st [.ldrLsl3 rt rn rm, .cbz rt target] hcomp
  refine ⟨hx18, ?_, ?_⟩
  · simp only [execProg, stepInst, scaledAddrLsl3_eq_base_add_idx_mul_8,
               readGpr_writeGpr_same _ rt _ hrt_nz]
  · simp only [execProg, stepInst, scaledAddrLsl3_eq_base_add_idx_mul_8,
               readGpr_writeGpr_same _ rt _ hrt_nz]
    have hpc : st.pc + 4#64 + 4#64 = st.pc + 8#64 := by bv_omega
    rw [hpc]

/-- Helper initial state for concrete negative-control counterexamples. -/
private def mkBaseState (rf : RegFile) (nzcv : NzcvFlags) : MachineState :=
  { gprs := rf
    fprs := fun _ => 0#64
    sp   := 0x1000#64
    nzcv := nzcv
    mem  := fun _ => 0#8
    pc   := 0x4000#64 }

/-- Negative control 1: On Linux (`reserve_x18 = false`), `x18` IS allocatable when present
    in `isaMask`, proving the `reserve_x18 = true` hypothesis is non-vacuous. -/
theorem neg_linux_allows_x18_allocation :
    isAllocatableGpr .linuxAarch64 0xFFFF_FFFF#32 x18 = true := by
  decide

/-- Negative control 2: An unguarded instruction writing `x18` DOES clobber `x18`,
    proving `instAbiCompliant` is essential. -/
theorem neg_unguarded_x18_write_clobbers_x18 :
    let st := mkBaseState (fun _ => 0x1111#64) ⟨false, false, false, false⟩
    readGpr (stepInst st (.movImm x18 0xDEAD#64)).gprs x18 ≠ readGpr st.gprs x18 := by
  decide

/-- Negative control 3: `LSL #2` (`* 4`) does NOT compute `base + idx * 8` (counterexample `idx = 1`). -/
theorem neg_lsl2_not_mul8 :
    ∃ (base idx : Word), base + (idx <<< 2) ≠ base + idx * 8#64 := by
  refine ⟨0x1000#64, 1#64, by decide⟩

/-- Negative control 4: When a following instruction observes NZCV, replacing
    `CMP x, #0; B.EQ` with `CBZ x` changes NZCV (`Z` flag differs on `x = 0` when initial `Z = false`),
    confirming why `arm64_opt_branch_csel.zed` guards fusion with `!fall_reads_nzcv`. -/
theorem neg_live_nzcv_distinguishes_cmp_beq_from_cbz :
    let st := mkBaseState (fun _ => 0#64) ⟨false, false, false, false⟩
    (execProg st [.cmpZero x0, .bCond .eq 0x5000#64]).nzcv ≠
    (execProg { st with pc := st.pc + 4#64 } [.cbz x0 0x5000#64]).nzcv := by
  decide

/-- Negative control 5: `TBZ` with bit `#0` vs bit `#1` diverges on `x0 = 1#64`. -/
theorem neg_tbz_wrong_bit_diverges :
    let st := mkBaseState (fun _ => 1#64) ⟨false, false, false, false⟩
    (stepInst st (.tbz x0 ⟨0, by decide⟩ 0x5000#64)).pc ≠
    (stepInst st (.tbz x0 ⟨1, by decide⟩ 0x5000#64)).pc := by
  decide

/-- Negative control 6: `CBZ` and `CBNZ` diverge on `x0 = 0#64`. -/
theorem neg_cbz_vs_cbnz_diverges :
    let st := mkBaseState (fun _ => 0#64) ⟨false, false, false, false⟩
    (stepInst st (.cbz x0 0x5000#64)).pc ≠
    (stepInst st (.cbnz x0 0x5000#64)).pc := by
  decide

end ZedVerify.Arm64X18Lsl3BranchFuseSound
