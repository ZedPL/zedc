/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  ARM64 (AArch64 / ARMv8-A) `LDP`/`STP` Load/Store Pair Fusion & Pre/Post-Indexed
  `[xN, #imm]!` / `[xN], #imm` Addressing Rewrite Soundness
  (Zero Aliasing, 16-Byte SP Alignment, Immediate Range/Alignment, & Overlap Safety)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module:     verify/lean/Arm64LdpStpAddrIndexSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (0 `sorry`, 0 custom `axiom`, 0 `native_decide`,
  0 `unsafe`, 0 warnings) covering:

    Part 1 — AArch64 Machine Model, Byte-Addressable Memory, Alignment, & Non-Overlap Algebra
      - `readGpr_xzr`, `readGpr_writeGpr_same`, `readGpr_writeGpr_ne`, `writeGpr_xzr`
      - `readFpr_writeFpr_same`, `readFpr_writeFpr_ne`
      - `readBase_writeGpr_of_baseNotReg`, `readBase_writeBase_same`
      - `adjacent_slots_noOverlap64`, `noOverlap64_symm`
      - `load64_store64_same`, `load64_store64_disjoint`, `store64_comm_disjoint`
      - `store64_adjacent_comm`, `load64_store64_adjacent_lo`, `load64_store64_adjacent_hi`
      - `spAligned_add_16_multiple`
      - `pair_imm7_encoding_roundtrip`

    Part 2 — AArch64 Instruction Set & Operational Semantics
      - `checkPairImm64_eq_ok_iff`, `execProg_append`

    Part 3 — `LDP`/`STP` Contiguous `±8` Pair Fusion Soundness (GPR & FP)
      - `str_pair_to_stp_sound`
      - `str_pair_rev_to_stp_sound`
      - `ldr_pair_to_ldp_sound`
      - `ldr_pair_rev_to_ldp_sound`
      - `strD_pair_to_stpD_sound`
      - `strD_pair_rev_to_stpD_sound`
      - `ldrD_pair_to_ldpD_sound`
      - `ldrD_pair_rev_to_ldpD_sound`
      - `stp_ldp_roundtrip_sound`

    Part 4 — Pre-Indexed `[xN, #imm]!` & Post-Indexed `[xN], #imm` Addressing Rewrites
      - `add_ldr_to_ldrPre_sound`
      - `add_str_to_strPre_sound`
      - `ldr_add_to_ldrPost_sound`
      - `str_add_to_strPost_sound`
      - `add_ldrD_to_ldrDPre_sound`
      - `add_strD_to_strDPre_sound`
      - `ldrD_add_to_ldrDPost_sound`
      - `strD_add_to_strDPost_sound`
      - `add_stp_to_stpPre_sound`
      - `add_ldp_to_ldpPre_sound`
      - `stp_add_to_stpPost_sound`
      - `ldp_add_to_ldpPost_sound`
      - `add_str_pair_to_stpPre_sound`
      - `add_ldr_pair_to_ldpPre_sound`
      - `str_pair_add_to_stpPost_sound`
      - `ldr_pair_add_to_ldpPost_sound`
      - `add_stpD_to_stpDPre_sound`
      - `ldpD_add_to_ldpDPost_sound`
      - `frame_stpPre_ldpPost_roundtrip_sound`

    Part 5 — Zero-Aliasing, Motion Across Disjoint Stores, & Alignment Preservation
      - `store_load_comm_disjoint_sound`
      - `ldr_pair_across_disjoint_store_sound`
      - `stp_preserves_disjoint_mem_sound`
      - `sp_alignment_preserved_stpPre`
      - `sp_alignment_preserved_ldpPost`

    Part 6 — Explicit Fail-Closed Negative-Control Counterexamples (12 theorems)
      - `neg_ldp_same_dest_unpredictable`
      - `neg_ldp_base_clobber_unsound`
      - `neg_ldp_rev_base_clobber_unsound`
      - `neg_stpPre_writeback_aliases_rt1_unpredictable`
      - `neg_stpPre_writeback_aliases_rt2_unpredictable`
      - `neg_ldpPost_writeback_aliases_rt1_unpredictable`
      - `neg_ldrPre_writeback_aliases_rt_unpredictable`
      - `neg_strPost_writeback_aliases_rt_unpredictable`
      - `neg_pair_offset_unaligned_traps`
      - `neg_pair_offset_out_of_range_traps`
      - `neg_sp_misaligned_traps`
      - `neg_overlapping_store_blocks_ldp_fusion`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Arm64LdpStpAddrIndexSound.lean
-/

namespace ZedVerify.Arm64LdpStpAddrIndexSound

/-! ============================================================================
    Part 1: AArch64 Machine Model, Byte Memory, Alignment & Non-Overlap Algebra
    ============================================================================ -/

/-- 64-bit architectural word (GPR value, FP double bits, or virtual address). -/
abbrev Word := BitVec 64

/-- 8-bit architectural byte. -/
abbrev Byte := BitVec 8

/-- General-purpose register index `0..31` (`31` = `XZR` when used as `Rt`/`Rt2`). -/
abbrev Gpr := Fin 32

/-- 64-bit floating-point / SIMD scalar register index `0..31` (`d0..d31`). -/
abbrev Fpr := Fin 32

/-- Architectural base register: `x0..x30` (GPR) or `sp` (register encoding 31). -/
inductive BaseReg where
  | gpr (r : Fin 31)
  | sp
  deriving DecidableEq, Repr

/-- Standard architectural register constants. -/
def x0  : Gpr := ⟨0,  by decide⟩
def x1  : Gpr := ⟨1,  by decide⟩
def x2  : Gpr := ⟨2,  by decide⟩
def x3  : Gpr := ⟨3,  by decide⟩
def x4  : Gpr := ⟨4,  by decide⟩
def x5  : Gpr := ⟨5,  by decide⟩
def x6  : Gpr := ⟨6,  by decide⟩
def fp  : Gpr := ⟨29, by decide⟩
def lr  : Gpr := ⟨30, by decide⟩
def xzr : Gpr := ⟨31, by decide⟩

/-- Convert a `Fin 31` base register index into its corresponding `Gpr`. -/
def fin31ToGpr (r : Fin 31) : Gpr := ⟨r.val, by omega⟩

/-- Predicate stating that `base` does NOT alias general-purpose register `rt`.
    `SP` is architecturally distinct from all `x0..x30` and `xzr`. -/
def baseNotReg (base : BaseReg) (rt : Gpr) : Bool :=
  match base with
  | .sp    => true
  | .gpr r => decide (fin31ToGpr r ≠ rt)

/-- Register file for `x0..x30` (with `xzr` hardwired to `0`). -/
abbrev GprFile := Gpr → Word

/-- Register file for `d0..d31`. -/
abbrev FprFile := Fpr → Word

/-- Byte-addressable flat 64-bit memory. -/
abbrev Mem := Word → Byte

/-- Read a GPR (`xzr` always reads `0#64`). -/
def readGpr (rf : GprFile) (r : Gpr) : Word :=
  if r = xzr then 0#64 else rf r

/-- Write a GPR (writes to `xzr` are architecturally discarded). -/
def writeGpr (rf : GprFile) (r : Gpr) (v : Word) : GprFile :=
  if r = xzr then rf else fun r' => if r' = r then v else rf r'

/-- Read an FP scalar register `d0..d31`. -/
def readFpr (ff : FprFile) (r : Fpr) : Word := ff r

/-- Write an FP scalar register `d0..d31`. -/
def writeFpr (ff : FprFile) (r : Fpr) (v : Word) : FprFile :=
  fun r' => if r' = r then v else ff r'

theorem readGpr_xzr (rf : GprFile) : readGpr rf xzr = 0#64 := by
  simp [readGpr]

theorem writeGpr_xzr (rf : GprFile) (v : Word) : writeGpr rf xzr v = rf := by
  simp [writeGpr]

theorem readGpr_writeGpr_same (rf : GprFile) (r : Gpr) (v : Word) (h : r ≠ xzr) :
    readGpr (writeGpr rf r v) r = v := by
  simp [readGpr, writeGpr, h]

theorem readGpr_writeGpr_ne (rf : GprFile) (r1 r2 : Gpr) (v : Word) (h : r2 ≠ r1) :
    readGpr (writeGpr rf r1 v) r2 = readGpr rf r2 := by
  unfold readGpr writeGpr
  by_cases h1 : r1 = xzr
  · simp [h1]
  · simp [h1, h]

theorem readFpr_writeFpr_same (ff : FprFile) (r : Fpr) (v : Word) :
    readFpr (writeFpr ff r v) r = v := by
  simp [readFpr, writeFpr]

theorem readFpr_writeFpr_ne (ff : FprFile) (r1 r2 : Fpr) (v : Word) (h : r2 ≠ r1) :
    readFpr (writeFpr ff r1 v) r2 = readFpr ff r2 := by
  simp [readFpr, writeFpr, h]

/-- Full AArch64 machine state relevant to `LDP`/`STP` and indexed addressing. -/
structure MachineState where
  gprs : GprFile
  fprs : FprFile
  sp   : Word
  mem  : Mem

/-- Read the effective 64-bit value of a `BaseReg`. -/
def readBase (st : MachineState) (b : BaseReg) : Word :=
  match b with
  | .sp    => st.sp
  | .gpr r => readGpr st.gprs (fin31ToGpr r)

/-- Write a 64-bit value to a `BaseReg`. -/
def writeBase (st : MachineState) (b : BaseReg) (v : Word) : MachineState :=
  match b with
  | .sp    => { st with sp := v }
  | .gpr r => { st with gprs := writeGpr st.gprs (fin31ToGpr r) v }

theorem fin31ToGpr_ne_xzr (r : Fin 31) : fin31ToGpr r ≠ xzr := by
  intro h
  have hv : r.val = 31 := congrArg Fin.val h
  omega

theorem readBase_writeBase_same (st : MachineState) (b : BaseReg) (v : Word) :
    readBase (writeBase st b v) b = v := by
  cases b with
  | sp => rfl
  | gpr r =>
    simp [readBase, writeBase, readGpr_writeGpr_same _ _ _ (fin31ToGpr_ne_xzr r)]

theorem readBase_writeGpr_of_baseNotReg (st : MachineState) (b : BaseReg) (rt : Gpr) (v : Word)
    (h : baseNotReg b rt = true) :
    readBase { st with gprs := writeGpr st.gprs rt v } b = readBase st b := by
  cases b with
  | sp => rfl
  | gpr r =>
    simp only [baseNotReg, decide_eq_true_eq] at h
    simp only [readBase]
    exact readGpr_writeGpr_ne st.gprs rt (fin31ToGpr r) v h

theorem readBase_with_mem (st : MachineState) (b : BaseReg) (m : Mem) :
    readBase { st with mem := m } b = readBase st b := by
  cases b <;> rfl

theorem readBase_with_fprs (st : MachineState) (b : BaseReg) (f : FprFile) :
    readBase { st with fprs := f } b = readBase st b := by
  cases b <;> rfl

/-- Convert a signed integer offset into its 64-bit two's complement `BitVec 64`. -/
def intToWord (i : Int) : Word := BitVec.ofInt 64 i

theorem intToWord_zero : intToWord 0 = 0#64 := by
  decide

theorem intToWord_add (a b : Int) :
    intToWord (a + b) = intToWord a + intToWord b := by
  unfold intToWord
  exact BitVec.ofInt_add (n := 64) (x := a) (y := b)

/-- AArch64 16-byte stack pointer alignment check (`SP[3:0] == 0`). -/
def spAligned (w : Word) : Bool :=
  (w &&& 15#64) == 0#64

/-- Check whether `base` requires SP alignment and satisfies it at address `addr`. -/
def baseAddrAligned (b : BaseReg) (addr : Word) : Bool :=
  match b with
  | .sp    => spAligned addr
  | .gpr _ => true

/-- Architectural traps modeled in zero-trust AArch64 semantics. -/
inductive Trap where
  | constrainedUnpredictable
  | spMisaligned
  | unalignedOffset
  | offsetOutOfRange
  deriving DecidableEq, Repr

/-- Execution result: normal updated state or architectural trap. -/
inductive ExecResult (α : Type) where
  | ok (val : α)
  | trapped (t : Trap)
  deriving DecidableEq, Repr

/-! ### Little-Endian 64-bit Memory Load/Store & Non-Overlap Algebra -/

/-- Extract byte `k` (`0 ≤ k < 8`) from a 64-bit word (little-endian). -/
def wordByte (v : Word) (k : Nat) : Byte :=
  v.extractLsb' (8 * k) 8

/-- Little-endian 64-bit memory load from address `addr`. -/
def load64 (m : Mem) (addr : Word) : Word :=
  m (addr + 7#64) ++ m (addr + 6#64) ++ m (addr + 5#64) ++ m (addr + 4#64) ++
  m (addr + 3#64) ++ m (addr + 2#64) ++ m (addr + 1#64) ++ m (addr + 0#64)

/-- Write a single byte to memory. -/
def storeByte (m : Mem) (addr : Word) (b : Byte) : Mem :=
  fun a => if a = addr then b else m a

/-- Little-endian 64-bit memory store of `v` at address `addr`. -/
def store64 (m : Mem) (addr : Word) (v : Word) : Mem :=
  let m0 := storeByte m  (addr + 0#64) (wordByte v 0)
  let m1 := storeByte m0 (addr + 1#64) (wordByte v 1)
  let m2 := storeByte m1 (addr + 2#64) (wordByte v 2)
  let m3 := storeByte m2 (addr + 3#64) (wordByte v 3)
  let m4 := storeByte m3 (addr + 4#64) (wordByte v 4)
  let m5 := storeByte m4 (addr + 5#64) (wordByte v 5)
  let m6 := storeByte m5 (addr + 6#64) (wordByte v 6)
  storeByte m6 (addr + 7#64) (wordByte v 7)

/-- Two byte ranges `[a1, a1 + w1)` and `[a2, a2 + w2)` in `BitVec 64` are disjoint. -/
def NoOverlap (a1 a2 : Word) (w1 w2 : Nat) : Prop :=
  ∀ i j : Nat, i < w1 → j < w2 →
    a1 + BitVec.ofNat 64 i ≠ a2 + BitVec.ofNat 64 j

/-- Disjointness of two 8-byte (64-bit) memory slots. -/
abbrev NoOverlap64 (a1 a2 : Word) : Prop := NoOverlap a1 a2 8 8

theorem noOverlap64_symm {a1 a2 : Word} (h : NoOverlap64 a1 a2) : NoOverlap64 a2 a1 := by
  intro i j hi hj heq
  exact h j i hj hi heq.symm

/-- Helper: distinct small byte offsets from the same base never collide mod `2^64`. -/
private theorem add_ofNat_ne_of_lt_16 (base : Word) (i j : Nat)
    (hi : i < 16) (hj : j < 16) (hne : i ≠ j) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro heq
  have h1 : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
    have := congrArg (fun x => x - base) heq
    simpa using this
  have h2 : (BitVec.ofNat 64 i).toNat = (BitVec.ofNat 64 j).toNat := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  have hm1 : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  have hm2 : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
  omega

/-- Adjacent 8-byte slots `[base, base+8)` and `[base+8, base+16)` NEVER overlap
    in 64-bit modular arithmetic. -/
theorem adjacent_slots_noOverlap64 (base : Word) : NoOverlap64 base (base + 8#64) := by
  intro i j hi hj heq
  have hrew : base + 8#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (8 + j) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hrew] at heq
  exact add_ofNat_ne_of_lt_16 base i (8 + j) (by omega) (by omega) (by omega) heq

/-- Recombining the 8 little-endian bytes of a 64-bit word yields the exact original word. -/
theorem reassemble_wordByte (v : Word) :
    wordByte v 7 ++ wordByte v 6 ++ wordByte v 5 ++ wordByte v 4 ++
    wordByte v 3 ++ wordByte v 2 ++ wordByte v 1 ++ wordByte v 0 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold wordByte
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · have hc : i - 8 < 8 := by omega
      have hs : 8 + (i - 8) = i := by omega
      simp [h8, hc, hs]
    · by_cases h24 : i < 24
      · have hc1 : ¬ (i - 8 < 8) := by omega
        have hc2 : i - 8 - 8 < 8 := by omega
        have hs : 16 + (i - 8 - 8) = i := by omega
        simp [h8, hc1, hc2, hs]
      · by_cases h32 : i < 32
        · have hc1 : ¬ (i - 8 < 8) := by omega
          have hc2 : ¬ (i - 8 - 8 < 8) := by omega
          have hc3 : i - 8 - 8 - 8 < 8 := by omega
          have hs : 24 + (i - 8 - 8 - 8) = i := by omega
          simp [h8, hc1, hc2, hc3, hs]
        · by_cases h40 : i < 40
          · have hc1 : ¬ (i - 8 < 8) := by omega
            have hc2 : ¬ (i - 8 - 8 < 8) := by omega
            have hc3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
            have hc4 : i - 8 - 8 - 8 - 8 < 8 := by omega
            have hs : 32 + (i - 8 - 8 - 8 - 8) = i := by omega
            simp [h8, hc1, hc2, hc3, hc4, hs]
          · by_cases h48 : i < 48
            · have hc1 : ¬ (i - 8 < 8) := by omega
              have hc2 : ¬ (i - 8 - 8 < 8) := by omega
              have hc3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
              have hc4 : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
              have hc5 : i - 8 - 8 - 8 - 8 - 8 < 8 := by omega
              have hs : 40 + (i - 8 - 8 - 8 - 8 - 8) = i := by omega
              simp [h8, hc1, hc2, hc3, hc4, hc5, hs]
            · by_cases h56 : i < 56
              · have hc1 : ¬ (i - 8 < 8) := by omega
                have hc2 : ¬ (i - 8 - 8 < 8) := by omega
                have hc3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
                have hc4 : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
                have hc5 : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have hc6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                have hs : 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                simp [h8, hc1, hc2, hc3, hc4, hc5, hc6, hs]
              · have hc1 : ¬ (i - 8 < 8) := by omega
                have hc2 : ¬ (i - 8 - 8 < 8) := by omega
                have hc3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
                have hc4 : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
                have hc5 : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have hc6 : ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have hc7 : i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                have hs : 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                simp [h8, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hs]

/-- Helper: reading an address outside `[addr, addr + 8)` is unchanged by `store64`. -/
theorem store64_read_outside (m : Mem) (addr a : Word) (v : Word)
    (h : ∀ k : Nat, k < 8 → a ≠ addr + BitVec.ofNat 64 k) :
    store64 m addr v a = m a := by
  unfold store64 storeByte
  have h0 : a ≠ addr := by simpa [BitVec.add_zero] using h 0 (by omega)
  have h1 : a ≠ addr + 1#64 := h 1 (by omega)
  have h2 : a ≠ addr + 2#64 := h 2 (by omega)
  have h3 : a ≠ addr + 3#64 := h 3 (by omega)
  have h4 : a ≠ addr + 4#64 := h 4 (by omega)
  have h5 : a ≠ addr + 5#64 := h 5 (by omega)
  have h6 : a ≠ addr + 6#64 := h 6 (by omega)
  have h7 : a ≠ addr + 7#64 := h 7 (by omega)
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Read-after-write at the same 64-bit address returns the exact stored word. -/
theorem load64_store64_same (m : Mem) (addr v : Word) :
    load64 (store64 m addr v) addr = v := by
  have hne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := fun i j hi hj h =>
    add_ofNat_ne_of_lt_16 addr i j (by omega) (by omega) h
  unfold load64 store64 storeByte
  have h01 := hne 0 1 (by omega) (by omega) (by omega)
  have h02 := hne 0 2 (by omega) (by omega) (by omega)
  have h03 := hne 0 3 (by omega) (by omega) (by omega)
  have h04 := hne 0 4 (by omega) (by omega) (by omega)
  have h05 := hne 0 5 (by omega) (by omega) (by omega)
  have h06 := hne 0 6 (by omega) (by omega) (by omega)
  have h07 := hne 0 7 (by omega) (by omega) (by omega)
  have h12 := hne 1 2 (by omega) (by omega) (by omega)
  have h13 := hne 1 3 (by omega) (by omega) (by omega)
  have h14 := hne 1 4 (by omega) (by omega) (by omega)
  have h15 := hne 1 5 (by omega) (by omega) (by omega)
  have h16 := hne 1 6 (by omega) (by omega) (by omega)
  have h17 := hne 1 7 (by omega) (by omega) (by omega)
  have h23 := hne 2 3 (by omega) (by omega) (by omega)
  have h24 := hne 2 4 (by omega) (by omega) (by omega)
  have h25 := hne 2 5 (by omega) (by omega) (by omega)
  have h26 := hne 2 6 (by omega) (by omega) (by omega)
  have h27 := hne 2 7 (by omega) (by omega) (by omega)
  have h34 := hne 3 4 (by omega) (by omega) (by omega)
  have h35 := hne 3 5 (by omega) (by omega) (by omega)
  have h36 := hne 3 6 (by omega) (by omega) (by omega)
  have h37 := hne 3 7 (by omega) (by omega) (by omega)
  have h45 := hne 4 5 (by omega) (by omega) (by omega)
  have h46 := hne 4 6 (by omega) (by omega) (by omega)
  have h47 := hne 4 7 (by omega) (by omega) (by omega)
  have h56 := hne 5 6 (by omega) (by omega) (by omega)
  have h57 := hne 5 7 (by omega) (by omega) (by omega)
  have h67 := hne 6 7 (by omega) (by omega) (by omega)
  simp only [h01, h02, h03, h04, h05, h06, h07,
             h12, h13, h14, h15, h16, h17,
             h23, h24, h25, h26, h27,
             h34, h35, h36, h37,
             h45, h46, h47,
             h56, h57, h67, ↓reduceIte]
  exact reassemble_wordByte v

/-- Zero-aliasing read-after-write: a 64-bit load at `a2` is completely unaffected
    by a 64-bit store at a non-overlapping address `a1`. -/
theorem load64_store64_disjoint (m : Mem) (a1 a2 v : Word) (h : NoOverlap64 a1 a2) :
    load64 (store64 m a1 v) a2 = load64 m a2 := by
  unfold load64
  have hbyte : ∀ j : Nat, j < 8 → store64 m a1 v (a2 + BitVec.ofNat 64 j) = m (a2 + BitVec.ofNat 64 j) := by
    intro j hj
    exact store64_read_outside m a1 (a2 + BitVec.ofNat 64 j) v (fun k hk heq => h k j hk hj heq.symm)
  rw [hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

/-- Commutativity of two single-byte stores to distinct addresses. -/
private theorem storeByte_comm (m : Mem) (a1 a2 : Word) (b1 b2 : Byte) (h : a1 ≠ a2) :
    storeByte (storeByte m a1 b1) a2 b2 = storeByte (storeByte m a2 b2) a1 b1 := by
  funext a
  unfold storeByte
  by_cases h1 : a = a1
  · subst h1
    simp [h]
  · simp [h1]

/-- Helper: a single byte store outside `[a1, a1+8)` commutes with `store64 m a1 v`. -/
private theorem storeByte_store64_comm (m : Mem) (a1 a2 : Word) (v : Word) (b : Byte)
    (h : ∀ k : Nat, k < 8 → a1 + BitVec.ofNat 64 k ≠ a2) :
    storeByte (store64 m a1 v) a2 b = store64 (storeByte m a2 b) a1 v := by
  unfold store64
  rw [storeByte_comm _ (a1 + 7#64) a2 _ _ (h 7 (by omega))]
  rw [storeByte_comm _ (a1 + 6#64) a2 _ _ (h 6 (by omega))]
  rw [storeByte_comm _ (a1 + 5#64) a2 _ _ (h 5 (by omega))]
  rw [storeByte_comm _ (a1 + 4#64) a2 _ _ (h 4 (by omega))]
  rw [storeByte_comm _ (a1 + 3#64) a2 _ _ (h 3 (by omega))]
  rw [storeByte_comm _ (a1 + 2#64) a2 _ _ (h 2 (by omega))]
  rw [storeByte_comm _ (a1 + 1#64) a2 _ _ (h 1 (by omega))]
  rw [storeByte_comm _ (a1 + 0#64) a2 _ _ (h 0 (by omega))]

/-- Disjoint 64-bit stores commute identically in byte-addressable memory. -/
theorem store64_comm_disjoint (m : Mem) (a1 a2 v1 v2 : Word) (h : NoOverlap64 a1 a2) :
    store64 (store64 m a1 v1) a2 v2 = store64 (store64 m a2 v2) a1 v1 := by
  change
    storeByte (storeByte (storeByte (storeByte (storeByte (storeByte (storeByte (storeByte
      (store64 m a1 v1)
      (a2 + 0#64) (wordByte v2 0))
      (a2 + 1#64) (wordByte v2 1))
      (a2 + 2#64) (wordByte v2 2))
      (a2 + 3#64) (wordByte v2 3))
      (a2 + 4#64) (wordByte v2 4))
      (a2 + 5#64) (wordByte v2 5))
      (a2 + 6#64) (wordByte v2 6))
      (a2 + 7#64) (wordByte v2 7) =
    store64 (store64 m a2 v2) a1 v1
  rw [storeByte_store64_comm _ a1 (a2 + 0#64) v1 _ (fun k hk => h k 0 hk (by omega))]
  rw [storeByte_store64_comm _ a1 (a2 + 1#64) v1 _ (fun k hk => h k 1 hk (by omega))]
  rw [storeByte_store64_comm _ a1 (a2 + 2#64) v1 _ (fun k hk => h k 2 hk (by omega))]
  rw [storeByte_store64_comm _ a1 (a2 + 3#64) v1 _ (fun k hk => h k 3 hk (by omega))]
  rw [storeByte_store64_comm _ a1 (a2 + 4#64) v1 _ (fun k hk => h k 4 hk (by omega))]
  rw [storeByte_store64_comm _ a1 (a2 + 5#64) v1 _ (fun k hk => h k 5 hk (by omega))]
  rw [storeByte_store64_comm _ a1 (a2 + 6#64) v1 _ (fun k hk => h k 6 hk (by omega))]
  rw [storeByte_store64_comm _ a1 (a2 + 7#64) v1 _ (fun k hk => h k 7 hk (by omega))]
  rfl

/-- Adjacent 64-bit stores at `base` and `base + 8` commute unconditionally. -/
theorem store64_adjacent_comm (m : Mem) (base v1 v2 : Word) :
    store64 (store64 m base v1) (base + 8#64) v2 =
    store64 (store64 m (base + 8#64) v2) base v1 :=
  store64_comm_disjoint m base (base + 8#64) v1 v2 (adjacent_slots_noOverlap64 base)

/-- Loading `[base]` after storing `[base+8]` is unchanged. -/
theorem load64_store64_adjacent_lo (m : Mem) (base v : Word) :
    load64 (store64 m (base + 8#64) v) base = load64 m base :=
  load64_store64_disjoint m (base + 8#64) base v (noOverlap64_symm (adjacent_slots_noOverlap64 base))

/-- Loading `[base+8]` after storing `[base]` is unchanged. -/
theorem load64_store64_adjacent_hi (m : Mem) (base v : Word) :
    load64 (store64 m base v) (base + 8#64) = load64 m (base + 8#64) :=
  load64_store64_disjoint m base (base + 8#64) v (adjacent_slots_noOverlap64 base)

/-! ### Immediate Range, Alignment & 7-Bit Scaled Encoding Predicates -/

/-- Exact AArch64 64-bit `LDP`/`STP` signed 7-bit scaled offset range (`[-512, 504]`, step 8). -/
def validPairImm64 (imm : Int) : Bool :=
  decide (-512 ≤ imm ∧ imm ≤ 504 ∧ imm % 8 = 0)

/-- Exact AArch64 single-register pre/post-indexed 9-bit signed immediate (`[-256, 255]`). -/
def validSingleIndexImm (imm : Int) : Bool :=
  decide (-256 ≤ imm ∧ imm ≤ 255)

/-- Encode a valid `LDP`/`STP` 64-bit offset into its 7-bit signed field `imm7 ∈ [-64, 63]`. -/
def encodePairImm7 (imm : Int) : Int := imm / 8

/-- Decode a 7-bit signed `imm7` field back to its byte offset. -/
def decodePairImm7 (imm7 : Int) : Int := imm7 * 8

/-- Bijective round-trip between `validPairImm64` and signed 7-bit `imm7 ∈ [-64, 63]`. -/
theorem pair_imm7_encoding_roundtrip (imm : Int) (h : validPairImm64 imm = true) :
    decodePairImm7 (encodePairImm7 imm) = imm ∧
    -64 ≤ encodePairImm7 imm ∧ encodePairImm7 imm ≤ 63 := by
  simp only [validPairImm64, decide_eq_true_eq] at h
  unfold decodePairImm7 encodePairImm7
  omega

private theorem spAligned_iff_mod16 (w : Word) :
    spAligned w = true ↔ w.toNat % 16 = 0 := by
  unfold spAligned
  rw [beq_iff_eq]
  have hand : ∀ n : Nat, n &&& 15 = n % 16 := by
    intro n
    simpa using Nat.and_two_pow_sub_one_eq_mod n 4
  constructor
  · intro h
    have htn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at htn
    rw [hand] at htn
    exact htn
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [hand]
    exact h

/-- Adding any multiple of 16 bytes to a 16-byte aligned `SP` preserves 16-byte alignment. -/
theorem spAligned_add_16_multiple (sp : Word) (imm : Int)
    (hsp : spAligned sp = true) (h16 : imm % 16 = 0) :
    spAligned (sp + intToWord imm) = true := by
  rw [spAligned_iff_mod16] at hsp ⊢
  simp only [BitVec.toNat_add, intToWord, BitVec.toNat_ofInt]
  have himm_mod : (imm % (2 ^ 64 : Int)).toNat % 16 = 0 := by
    have h1 : (16 : Int) ∣ imm := Int.dvd_of_emod_eq_zero h16
    have h2 : (16 : Int) ∣ (2 ^ 64 : Int) := by decide
    have h3 : imm % (2 ^ 64 : Int) = imm - (2 ^ 64 : Int) * (imm / (2 ^ 64 : Int)) := by
      omega
    have hdiv : (16 : Int) ∣ imm % (2 ^ 64 : Int) := by
      rw [h3]
      exact Int.dvd_sub h1 (Int.dvd_mul_of_dvd_left h2)
    have hnonneg : 0 ≤ imm % (2 ^ 64 : Int) := Int.emod_nonneg imm (by decide)
    omega
  omega

/-! ============================================================================
    Part 2: AArch64 Instruction Set & Operational Semantics
    ============================================================================ -/

/-- AArch64 instruction subset covering single/pair GPR & FP loads/stores
    (signed/unsigned offset, pre-indexed `[xN, #imm]!`, post-indexed `[xN], #imm`)
    and base-register immediate updates. -/
inductive ArmInst where
  -- Single 64-bit GPR loads/stores
  | ldrOff     (rt : Gpr) (base : BaseReg) (off : Int)
  | strOff     (rt : Gpr) (base : BaseReg) (off : Int)
  | ldrPre     (rt : Gpr) (base : BaseReg) (imm : Int)
  | ldrPost    (rt : Gpr) (base : BaseReg) (imm : Int)
  | strPre     (rt : Gpr) (base : BaseReg) (imm : Int)
  | strPost    (rt : Gpr) (base : BaseReg) (imm : Int)
  -- Single 64-bit FP (`D`) loads/stores
  | ldrDOff    (dt : Fpr) (base : BaseReg) (off : Int)
  | strDOff    (dt : Fpr) (base : BaseReg) (off : Int)
  | ldrDPre    (dt : Fpr) (base : BaseReg) (imm : Int)
  | ldrDPost   (dt : Fpr) (base : BaseReg) (imm : Int)
  | strDPre    (dt : Fpr) (base : BaseReg) (imm : Int)
  | strDPost   (dt : Fpr) (base : BaseReg) (imm : Int)
  -- 64-bit GPR Pair loads/stores
  | ldpOff     (rt1 rt2 : Gpr) (base : BaseReg) (off : Int)
  | stpOff     (rt1 rt2 : Gpr) (base : BaseReg) (off : Int)
  | ldpPre     (rt1 rt2 : Gpr) (base : BaseReg) (imm : Int)
  | ldpPost    (rt1 rt2 : Gpr) (base : BaseReg) (imm : Int)
  | stpPre     (rt1 rt2 : Gpr) (base : BaseReg) (imm : Int)
  | stpPost    (rt1 rt2 : Gpr) (base : BaseReg) (imm : Int)
  -- 64-bit FP (`D`) Pair loads/stores
  | ldpDOff    (dt1 dt2 : Fpr) (base : BaseReg) (off : Int)
  | stpDOff    (dt1 dt2 : Fpr) (base : BaseReg) (off : Int)
  | ldpDPre    (dt1 dt2 : Fpr) (base : BaseReg) (imm : Int)
  | ldpDPost   (dt1 dt2 : Fpr) (base : BaseReg) (imm : Int)
  | stpDPre    (dt1 dt2 : Fpr) (base : BaseReg) (imm : Int)
  | stpDPost   (dt1 dt2 : Fpr) (base : BaseReg) (imm : Int)
  -- Base-register immediate add/sub (`add base, base, #imm` / `sub base, base, #(-imm)`)
  | addBaseImm (base : BaseReg) (imm : Int)

/-- Validate `LDP`/`STP` 64-bit immediate, distinguishing unaligned vs. out-of-range traps. -/
def checkPairImm64 (imm : Int) : ExecResult Unit :=
  if imm % 8 ≠ 0 then .trapped .unalignedOffset
  else if imm < -512 ∨ imm > 504 then .trapped .offsetOutOfRange
  else .ok ()

theorem checkPairImm64_eq_ok_iff (imm : Int) :
    checkPairImm64 imm = .ok () ↔ validPairImm64 imm = true := by
  unfold checkPairImm64 validPairImm64
  constructor
  · intro h
    by_cases h1 : imm % 8 ≠ 0
    · simp [h1] at h
    · by_cases h2 : imm < -512 ∨ imm > 504
      · simp [h1, h2] at h
      · simp only [decide_eq_true_eq]
        omega
  · intro h
    simp only [decide_eq_true_eq] at h
    have h1 : ¬ (imm % 8 ≠ 0) := by omega
    have h2 : ¬ (imm < -512 ∨ imm > 504) := by omega
    simp [h1, h2]

/-- Single-step AArch64 operational semantics enforcing:
    1. ARMv8-A CONSTRAINED UNPREDICTABLE guards:
       - `LDP` (GPR or FP) with `rt1 == rt2` traps `.constrainedUnpredictable`.
       - Writeback GPR `LDR`/`STR` (`pre`/`post`) with `base == .gpr rt` traps `.constrainedUnpredictable`.
       - Writeback GPR `LDP`/`STP` (`pre`/`post`) with `base == .gpr rt1` or `base == .gpr rt2` traps `.constrainedUnpredictable`.
    2. 16-byte `SP` alignment check on memory accesses through `SP`.
    3. Immediate alignment and range checks (`[-512, 504]` step 8 for pairs, `[-256, 255]` for single indexed). -/
def stepInst (st : MachineState) (inst : ArmInst) : ExecResult MachineState :=
  match inst with
  | .ldrOff rt base off =>
    let bval := readBase st base
    if !baseAddrAligned base bval then .trapped .spMisaligned
    else
      let addr := bval + intToWord off
      .ok { st with gprs := writeGpr st.gprs rt (load64 st.mem addr) }

  | .strOff rt base off =>
    let bval := readBase st base
    if !baseAddrAligned base bval then .trapped .spMisaligned
    else
      let addr := bval + intToWord off
      .ok { st with mem := store64 st.mem addr (readGpr st.gprs rt) }

  | .ldrPre rt base imm =>
    if !validSingleIndexImm imm then .trapped .offsetOutOfRange
    else if !baseNotReg base rt then .trapped .constrainedUnpredictable
    else
      let addr := readBase st base + intToWord imm
      if !baseAddrAligned base addr then .trapped .spMisaligned
      else
        let st1 := writeBase st base addr
        .ok { st1 with gprs := writeGpr st1.gprs rt (load64 st.mem addr) }

  | .ldrPost rt base imm =>
    if !validSingleIndexImm imm then .trapped .offsetOutOfRange
    else if !baseNotReg base rt then .trapped .constrainedUnpredictable
    else
      let bval := readBase st base
      if !baseAddrAligned base bval then .trapped .spMisaligned
      else
        let st1 := { st with gprs := writeGpr st.gprs rt (load64 st.mem bval) }
        .ok (writeBase st1 base (bval + intToWord imm))

  | .strPre rt base imm =>
    if !validSingleIndexImm imm then .trapped .offsetOutOfRange
    else if !baseNotReg base rt then .trapped .constrainedUnpredictable
    else
      let addr := readBase st base + intToWord imm
      if !baseAddrAligned base addr then .trapped .spMisaligned
      else
        let st1 := writeBase st base addr
        .ok { st1 with mem := store64 st.mem addr (readGpr st.gprs rt) }

  | .strPost rt base imm =>
    if !validSingleIndexImm imm then .trapped .offsetOutOfRange
    else if !baseNotReg base rt then .trapped .constrainedUnpredictable
    else
      let bval := readBase st base
      if !baseAddrAligned base bval then .trapped .spMisaligned
      else
        let st1 := { st with mem := store64 st.mem bval (readGpr st.gprs rt) }
        .ok (writeBase st1 base (bval + intToWord imm))

  | .ldrDOff dt base off =>
    let bval := readBase st base
    if !baseAddrAligned base bval then .trapped .spMisaligned
    else
      let addr := bval + intToWord off
      .ok { st with fprs := writeFpr st.fprs dt (load64 st.mem addr) }

  | .strDOff dt base off =>
    let bval := readBase st base
    if !baseAddrAligned base bval then .trapped .spMisaligned
    else
      let addr := bval + intToWord off
      .ok { st with mem := store64 st.mem addr (readFpr st.fprs dt) }

  | .ldrDPre dt base imm =>
    if !validSingleIndexImm imm then .trapped .offsetOutOfRange
    else
      let addr := readBase st base + intToWord imm
      if !baseAddrAligned base addr then .trapped .spMisaligned
      else
        let st1 := writeBase st base addr
        .ok { st1 with fprs := writeFpr st1.fprs dt (load64 st.mem addr) }

  | .ldrDPost dt base imm =>
    if !validSingleIndexImm imm then .trapped .offsetOutOfRange
    else
      let bval := readBase st base
      if !baseAddrAligned base bval then .trapped .spMisaligned
      else
        let st1 := { st with fprs := writeFpr st.fprs dt (load64 st.mem bval) }
        .ok (writeBase st1 base (bval + intToWord imm))

  | .strDPre dt base imm =>
    if !validSingleIndexImm imm then .trapped .offsetOutOfRange
    else
      let addr := readBase st base + intToWord imm
      if !baseAddrAligned base addr then .trapped .spMisaligned
      else
        let st1 := writeBase st base addr
        .ok { st1 with mem := store64 st.mem addr (readFpr st.fprs dt) }

  | .strDPost dt base imm =>
    if !validSingleIndexImm imm then .trapped .offsetOutOfRange
    else
      let bval := readBase st base
      if !baseAddrAligned base bval then .trapped .spMisaligned
      else
        let st1 := { st with mem := store64 st.mem bval (readFpr st.fprs dt) }
        .ok (writeBase st1 base (bval + intToWord imm))

  | .ldpOff rt1 rt2 base off =>
    match checkPairImm64 off with
    | .trapped t => .trapped t
    | .ok () =>
      if rt1 = rt2 then .trapped .constrainedUnpredictable
      else
        let bval := readBase st base
        if !baseAddrAligned base bval then .trapped .spMisaligned
        else
          let addr := bval + intToWord off
          let v1 := load64 st.mem addr
          let v2 := load64 st.mem (addr + 8#64)
          let g1 := writeGpr st.gprs rt1 v1
          let g2 := writeGpr g1 rt2 v2
          .ok { st with gprs := g2 }

  | .stpOff rt1 rt2 base off =>
    match checkPairImm64 off with
    | .trapped t => .trapped t
    | .ok () =>
      let bval := readBase st base
      if !baseAddrAligned base bval then .trapped .spMisaligned
      else
        let addr := bval + intToWord off
        let m1 := store64 st.mem addr (readGpr st.gprs rt1)
        let m2 := store64 m1 (addr + 8#64) (readGpr st.gprs rt2)
        .ok { st with mem := m2 }

  | .ldpPre rt1 rt2 base imm =>
    match checkPairImm64 imm with
    | .trapped t => .trapped t
    | .ok () =>
      if rt1 = rt2 then .trapped .constrainedUnpredictable
      else if !baseNotReg base rt1 || !baseNotReg base rt2 then .trapped .constrainedUnpredictable
      else
        let addr := readBase st base + intToWord imm
        if !baseAddrAligned base addr then .trapped .spMisaligned
        else
          let v1 := load64 st.mem addr
          let v2 := load64 st.mem (addr + 8#64)
          let st1 := writeBase st base addr
          let g1 := writeGpr st1.gprs rt1 v1
          let g2 := writeGpr g1 rt2 v2
          .ok { st1 with gprs := g2 }

  | .ldpPost rt1 rt2 base imm =>
    match checkPairImm64 imm with
    | .trapped t => .trapped t
    | .ok () =>
      if rt1 = rt2 then .trapped .constrainedUnpredictable
      else if !baseNotReg base rt1 || !baseNotReg base rt2 then .trapped .constrainedUnpredictable
      else
        let bval := readBase st base
        if !baseAddrAligned base bval then .trapped .spMisaligned
        else
          let v1 := load64 st.mem bval
          let v2 := load64 st.mem (bval + 8#64)
          let g1 := writeGpr st.gprs rt1 v1
          let g2 := writeGpr g1 rt2 v2
          let st1 := { st with gprs := g2 }
          .ok (writeBase st1 base (bval + intToWord imm))

  | .stpPre rt1 rt2 base imm =>
    match checkPairImm64 imm with
    | .trapped t => .trapped t
    | .ok () =>
      if !baseNotReg base rt1 || !baseNotReg base rt2 then .trapped .constrainedUnpredictable
      else
        let addr := readBase st base + intToWord imm
        if !baseAddrAligned base addr then .trapped .spMisaligned
        else
          let m1 := store64 st.mem addr (readGpr st.gprs rt1)
          let m2 := store64 m1 (addr + 8#64) (readGpr st.gprs rt2)
          let st1 := writeBase st base addr
          .ok { st1 with mem := m2 }

  | .stpPost rt1 rt2 base imm =>
    match checkPairImm64 imm with
    | .trapped t => .trapped t
    | .ok () =>
      if !baseNotReg base rt1 || !baseNotReg base rt2 then .trapped .constrainedUnpredictable
      else
        let bval := readBase st base
        if !baseAddrAligned base bval then .trapped .spMisaligned
        else
          let m1 := store64 st.mem bval (readGpr st.gprs rt1)
          let m2 := store64 m1 (bval + 8#64) (readGpr st.gprs rt2)
          let st1 := { st with mem := m2 }
          .ok (writeBase st1 base (bval + intToWord imm))

  | .ldpDOff dt1 dt2 base off =>
    match checkPairImm64 off with
    | .trapped t => .trapped t
    | .ok () =>
      if dt1 = dt2 then .trapped .constrainedUnpredictable
      else
        let bval := readBase st base
        if !baseAddrAligned base bval then .trapped .spMisaligned
        else
          let addr := bval + intToWord off
          let v1 := load64 st.mem addr
          let v2 := load64 st.mem (addr + 8#64)
          let f1 := writeFpr st.fprs dt1 v1
          let f2 := writeFpr f1 dt2 v2
          .ok { st with fprs := f2 }

  | .stpDOff dt1 dt2 base off =>
    match checkPairImm64 off with
    | .trapped t => .trapped t
    | .ok () =>
      let bval := readBase st base
      if !baseAddrAligned base bval then .trapped .spMisaligned
      else
        let addr := bval + intToWord off
        let m1 := store64 st.mem addr (readFpr st.fprs dt1)
        let m2 := store64 m1 (addr + 8#64) (readFpr st.fprs dt2)
        .ok { st with mem := m2 }

  | .ldpDPre dt1 dt2 base imm =>
    match checkPairImm64 imm with
    | .trapped t => .trapped t
    | .ok () =>
      if dt1 = dt2 then .trapped .constrainedUnpredictable
      else
        let addr := readBase st base + intToWord imm
        if !baseAddrAligned base addr then .trapped .spMisaligned
        else
          let v1 := load64 st.mem addr
          let v2 := load64 st.mem (addr + 8#64)
          let st1 := writeBase st base addr
          let f1 := writeFpr st1.fprs dt1 v1
          let f2 := writeFpr f1 dt2 v2
          .ok { st1 with fprs := f2 }

  | .ldpDPost dt1 dt2 base imm =>
    match checkPairImm64 imm with
    | .trapped t => .trapped t
    | .ok () =>
      if dt1 = dt2 then .trapped .constrainedUnpredictable
      else
        let bval := readBase st base
        if !baseAddrAligned base bval then .trapped .spMisaligned
        else
          let v1 := load64 st.mem bval
          let v2 := load64 st.mem (bval + 8#64)
          let f1 := writeFpr st.fprs dt1 v1
          let f2 := writeFpr f1 dt2 v2
          let st1 := { st with fprs := f2 }
          .ok (writeBase st1 base (bval + intToWord imm))

  | .stpDPre dt1 dt2 base imm =>
    match checkPairImm64 imm with
    | .trapped t => .trapped t
    | .ok () =>
      let addr := readBase st base + intToWord imm
      if !baseAddrAligned base addr then .trapped .spMisaligned
      else
        let m1 := store64 st.mem addr (readFpr st.fprs dt1)
        let m2 := store64 m1 (addr + 8#64) (readFpr st.fprs dt2)
        let st1 := writeBase st base addr
        .ok { st1 with mem := m2 }

  | .stpDPost dt1 dt2 base imm =>
    match checkPairImm64 imm with
    | .trapped t => .trapped t
    | .ok () =>
      let bval := readBase st base
      if !baseAddrAligned base bval then .trapped .spMisaligned
      else
        let m1 := store64 st.mem bval (readFpr st.fprs dt1)
        let m2 := store64 m1 (bval + 8#64) (readFpr st.fprs dt2)
        let st1 := { st with mem := m2 }
        .ok (writeBase st1 base (bval + intToWord imm))

  | .addBaseImm base imm =>
    .ok (writeBase st base (readBase st base + intToWord imm))

/-- Execute a straight-line sequence of AArch64 instructions, short-circuiting on trap. -/
def execProg (st : MachineState) : List ArmInst → ExecResult MachineState
  | [] => .ok st
  | i :: is =>
    match stepInst st i with
    | .trapped t => .trapped t
    | .ok st' => execProg st' is

theorem execProg_append (st : MachineState) (p1 p2 : List ArmInst) :
    execProg st (p1 ++ p2) =
    match execProg st p1 with
    | .trapped t => .trapped t
    | .ok st' => execProg st' p2 := by
  induction p1 generalizing st with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append, execProg]
    cases stepInst st i with
    | trapped t => rfl
    | ok st' => exact ih st'

private theorem addr_off_plus_8 (bval : Word) (off : Int) :
    bval + intToWord (off + 8) = bval + intToWord off + 8#64 := by
  rw [intToWord_add, BitVec.add_assoc]
  rfl

private theorem writeGpr_comm_ne (rf : GprFile) (r1 r2 : Gpr) (v1 v2 : Word) (h : r1 ≠ r2) :
    writeGpr (writeGpr rf r1 v1) r2 v2 = writeGpr (writeGpr rf r2 v2) r1 v1 := by
  funext r
  unfold writeGpr
  by_cases h1 : r1 = xzr <;> by_cases h2 : r2 = xzr
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte]
    by_cases hr1 : r = r1
    · subst hr1
      simp [h]
    · simp [hr1]

private theorem writeFpr_comm_ne (ff : FprFile) (d1 d2 : Fpr) (v1 v2 : Word) (h : d1 ≠ d2) :
    writeFpr (writeFpr ff d1 v1) d2 v2 = writeFpr (writeFpr ff d2 v2) d1 v1 := by
  funext d
  unfold writeFpr
  by_cases hd1 : d = d1
  · subst hd1
    simp [h]
  · simp [hd1]

/-! ============================================================================
    Part 3: `LDP`/`STP` Contiguous `±8` Pair Fusion Soundness (GPR & FP)
    ============================================================================ -/

/-- Theorem 3.1: Forward GPR `str` pair fusion (`str rt1, [base, #off]; str rt2, [base, #off+8]`
    -> `stp rt1, rt2, [base, #off]`). Sound for ALL `rt1, rt2` (including `rt1 = rt2`). -/
theorem str_pair_to_stp_sound (st : MachineState) (rt1 rt2 : Gpr) (base : BaseReg) (off : Int)
    (hoff : validPairImm64 off = true) :
    execProg st [.strOff rt1 base off, .strOff rt2 base (off + 8)] =
    execProg st [.stpOff rt1 rt2 base off] := by
  have hchk : checkPairImm64 off = .ok () := (checkPairImm64_eq_ok_iff off).mpr hoff
  simp only [execProg, stepInst, hchk]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [readBase_with_mem, halign, Bool.not_true, Bool.false_eq_true, ↓reduceIte, addr_off_plus_8]

/-- Theorem 3.2: Reverse GPR `str` pair fusion (`str rt2, [base, #off+8]; str rt1, [base, #off]`
    -> `stp rt1, rt2, [base, #off]`). Sound by byte-level non-overlap of adjacent 8-byte slots. -/
theorem str_pair_rev_to_stp_sound (st : MachineState) (rt1 rt2 : Gpr) (base : BaseReg) (off : Int)
    (hoff : validPairImm64 off = true) :
    execProg st [.strOff rt2 base (off + 8), .strOff rt1 base off] =
    execProg st [.stpOff rt1 rt2 base off] := by
  have hchk : checkPairImm64 off = .ok () := (checkPairImm64_eq_ok_iff off).mpr hoff
  simp only [execProg, stepInst, hchk]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [readBase_with_mem, halign, Bool.not_true, Bool.false_eq_true, ↓reduceIte, addr_off_plus_8]
    congr 2
    exact (store64_adjacent_comm st.mem (readBase st base + intToWord off) (readGpr st.gprs rt1) (readGpr st.gprs rt2)).symm

/-- Theorem 3.3: Forward GPR `ldr` pair fusion (`ldr rt1, [base, #off]; ldr rt2, [base, #off+8]`
    -> `ldp rt1, rt2, [base, #off]`) under ARMv8-A guards (`rt1 ≠ rt2`, `baseNotReg base rt1`). -/
theorem ldr_pair_to_ldp_sound (st : MachineState) (rt1 rt2 : Gpr) (base : BaseReg) (off : Int)
    (hoff : validPairImm64 off = true)
    (hne : rt1 ≠ rt2)
    (hnb : baseNotReg base rt1 = true) :
    execProg st [.ldrOff rt1 base off, .ldrOff rt2 base (off + 8)] =
    execProg st [.ldpOff rt1 rt2 base off] := by
  have hchk : checkPairImm64 off = .ok () := (checkPairImm64_eq_ok_iff off).mpr hoff
  simp only [execProg, stepInst, hchk, hne, ↓reduceIte]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hbase_eq := readBase_writeGpr_of_baseNotReg st base rt1 (load64 st.mem (readBase st base + intToWord off)) hnb
    simp only [hbase_eq, halign, Bool.not_true, Bool.false_eq_true, ↓reduceIte, addr_off_plus_8]

/-- Theorem 3.4: Reverse GPR `ldr` pair fusion (`ldr rt2, [base, #off+8]; ldr rt1, [base, #off]`
    -> `ldp rt1, rt2, [base, #off]`) under ARMv8-A guards (`rt1 ≠ rt2`, `baseNotReg base rt2`). -/
theorem ldr_pair_rev_to_ldp_sound (st : MachineState) (rt1 rt2 : Gpr) (base : BaseReg) (off : Int)
    (hoff : validPairImm64 off = true)
    (hne : rt1 ≠ rt2)
    (hnb : baseNotReg base rt2 = true) :
    execProg st [.ldrOff rt2 base (off + 8), .ldrOff rt1 base off] =
    execProg st [.ldpOff rt1 rt2 base off] := by
  have hchk : checkPairImm64 off = .ok () := (checkPairImm64_eq_ok_iff off).mpr hoff
  simp only [execProg, stepInst, hchk, hne, ↓reduceIte]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [readBase_writeGpr_of_baseNotReg st base rt2 _ hnb]
    simp only [halign, Bool.not_true, Bool.false_eq_true, ↓reduceIte, addr_off_plus_8]
    congr 2
    exact writeGpr_comm_ne st.gprs rt2 rt1 _ _ hne.symm

/-- Theorem 3.5: Forward FP (`D`) `str` pair fusion (`str dt1, [base, #off]; str dt2, [base, #off+8]`
    -> `stp dt1, dt2, [base, #off]`). -/
theorem strD_pair_to_stpD_sound (st : MachineState) (dt1 dt2 : Fpr) (base : BaseReg) (off : Int)
    (hoff : validPairImm64 off = true) :
    execProg st [.strDOff dt1 base off, .strDOff dt2 base (off + 8)] =
    execProg st [.stpDOff dt1 dt2 base off] := by
  have hchk : checkPairImm64 off = .ok () := (checkPairImm64_eq_ok_iff off).mpr hoff
  simp only [execProg, stepInst, hchk]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [readBase_with_mem, halign, Bool.not_true, Bool.false_eq_true, ↓reduceIte, addr_off_plus_8]

/-- Theorem 3.6: Reverse FP (`D`) `str` pair fusion. -/
theorem strD_pair_rev_to_stpD_sound (st : MachineState) (dt1 dt2 : Fpr) (base : BaseReg) (off : Int)
    (hoff : validPairImm64 off = true) :
    execProg st [.strDOff dt2 base (off + 8), .strDOff dt1 base off] =
    execProg st [.stpDOff dt1 dt2 base off] := by
  have hchk : checkPairImm64 off = .ok () := (checkPairImm64_eq_ok_iff off).mpr hoff
  simp only [execProg, stepInst, hchk]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [readBase_with_mem, halign, Bool.not_true, Bool.false_eq_true, ↓reduceIte, addr_off_plus_8]
    congr 2
    exact (store64_adjacent_comm st.mem (readBase st base + intToWord off) (readFpr st.fprs dt1) (readFpr st.fprs dt2)).symm

/-- Theorem 3.7: Forward FP (`D`) `ldr` pair fusion (only requires `dt1 ≠ dt2`; FP register file
    is architecturally disjoint from GPR/SP base registers). -/
theorem ldrD_pair_to_ldpD_sound (st : MachineState) (dt1 dt2 : Fpr) (base : BaseReg) (off : Int)
    (hoff : validPairImm64 off = true) (hne : dt1 ≠ dt2) :
    execProg st [.ldrDOff dt1 base off, .ldrDOff dt2 base (off + 8)] =
    execProg st [.ldpDOff dt1 dt2 base off] := by
  have hchk : checkPairImm64 off = .ok () := (checkPairImm64_eq_ok_iff off).mpr hoff
  simp only [execProg, stepInst, hchk, hne, ↓reduceIte]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [readBase_with_fprs, halign, Bool.not_true, Bool.false_eq_true, ↓reduceIte, addr_off_plus_8]

/-- Theorem 3.8: Reverse FP (`D`) `ldr` pair fusion. -/
theorem ldrD_pair_rev_to_ldpD_sound (st : MachineState) (dt1 dt2 : Fpr) (base : BaseReg) (off : Int)
    (hoff : validPairImm64 off = true) (hne : dt1 ≠ dt2) :
    execProg st [.ldrDOff dt2 base (off + 8), .ldrDOff dt1 base off] =
    execProg st [.ldpDOff dt1 dt2 base off] := by
  have hchk : checkPairImm64 off = .ok () := (checkPairImm64_eq_ok_iff off).mpr hoff
  simp only [execProg, stepInst, hchk, hne, ↓reduceIte]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [readBase_with_fprs, halign, Bool.not_true, Bool.false_eq_true, ↓reduceIte, addr_off_plus_8]
    congr 2
    exact writeFpr_comm_ne st.fprs dt2 dt1 _ _ hne.symm

/-- Theorem 3.9: `stp` followed by `ldp` at the same base and offset round-trips both 64-bit words. -/
theorem stp_ldp_roundtrip_sound (st : MachineState) (s1 s2 d1 d2 : Gpr) (base : BaseReg) (off : Int)
    (hoff : validPairImm64 off = true)
    (halign : baseAddrAligned base (readBase st base) = true)
    (hne : d1 ≠ d2) (hd1 : d1 ≠ xzr) (hd2 : d2 ≠ xzr) :
    match execProg st [.stpOff s1 s2 base off, .ldpOff d1 d2 base off] with
    | .ok st' => readGpr st'.gprs d1 = readGpr st.gprs s1 ∧ readGpr st'.gprs d2 = readGpr st.gprs s2
    | .trapped _ => False := by
  have hchk : checkPairImm64 off = .ok () := (checkPairImm64_eq_ok_iff off).mpr hoff
  simp only [execProg, stepInst, hchk, readBase_with_mem, halign, hne, Bool.not_true,
             Bool.false_eq_true, ↓reduceIte]
  constructor
  · rw [readGpr_writeGpr_ne _ d2 d1 _ hne, readGpr_writeGpr_same _ d1 _ hd1]
    rw [load64_store64_adjacent_lo, load64_store64_same]
  · rw [readGpr_writeGpr_same _ d2 _ hd2, load64_store64_same]

/-! ============================================================================
    Part 4: Pre-Indexed `[xN, #imm]!` & Post-Indexed `[xN], #imm` Rewrites
    ============================================================================ -/

/-- Theorem 4.1: `add base, base, #imm; ldr rt, [base, #0]` = `ldr rt, [base, #imm]!`. -/
theorem add_ldr_to_ldrPre_sound (st : MachineState) (rt : Gpr) (base : BaseReg) (imm : Int)
    (himm : validSingleIndexImm imm = true)
    (hnb : baseNotReg base rt = true) :
    execProg st [.addBaseImm base imm, .ldrOff rt base 0] =
    execProg st [.ldrPre rt base imm] := by
  simp only [execProg, stepInst, himm, hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             readBase_writeBase_same, intToWord_zero, BitVec.add_zero]
  cases halign : baseAddrAligned base (readBase st base + intToWord imm)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hmem : (writeBase st base (readBase st base + intToWord imm)).mem = st.mem := by
      cases base <;> rfl
    rw [hmem]

/-- Theorem 4.2: `add base, base, #imm; str rt, [base, #0]` = `str rt, [base, #imm]!`. -/
theorem add_str_to_strPre_sound (st : MachineState) (rt : Gpr) (base : BaseReg) (imm : Int)
    (himm : validSingleIndexImm imm = true)
    (hnb : baseNotReg base rt = true) :
    execProg st [.addBaseImm base imm, .strOff rt base 0] =
    execProg st [.strPre rt base imm] := by
  simp only [execProg, stepInst, himm, hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             readBase_writeBase_same, intToWord_zero, BitVec.add_zero]
  cases halign : baseAddrAligned base (readBase st base + intToWord imm)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hmem : (writeBase st base (readBase st base + intToWord imm)).mem = st.mem := by
      cases base <;> rfl
    have hgpr : readGpr (writeBase st base (readBase st base + intToWord imm)).gprs rt = readGpr st.gprs rt := by
      cases base with
      | sp => rfl
      | gpr r =>
        simp only [baseNotReg, decide_eq_true_eq] at hnb
        exact readGpr_writeGpr_ne st.gprs (fin31ToGpr r) rt _ hnb.symm
    rw [hmem, hgpr]

/-- Theorem 4.3: `ldr rt, [base, #0]; add base, base, #imm` = `ldr rt, [base], #imm`. -/
theorem ldr_add_to_ldrPost_sound (st : MachineState) (rt : Gpr) (base : BaseReg) (imm : Int)
    (himm : validSingleIndexImm imm = true)
    (hnb : baseNotReg base rt = true) :
    execProg st [.ldrOff rt base 0, .addBaseImm base imm] =
    execProg st [.ldrPost rt base imm] := by
  simp only [execProg, stepInst, himm, hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             intToWord_zero, BitVec.add_zero]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [readBase_writeGpr_of_baseNotReg st base rt _ hnb]

/-- Theorem 4.4: `str rt, [base, #0]; add base, base, #imm` = `str rt, [base], #imm`. -/
theorem str_add_to_strPost_sound (st : MachineState) (rt : Gpr) (base : BaseReg) (imm : Int)
    (himm : validSingleIndexImm imm = true)
    (hnb : baseNotReg base rt = true) :
    execProg st [.strOff rt base 0, .addBaseImm base imm] =
    execProg st [.strPost rt base imm] := by
  simp only [execProg, stepInst, himm, hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             intToWord_zero, BitVec.add_zero]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [readBase_with_mem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Theorem 4.5: FP single pre-indexed load rewrite (`add base, base, #imm; ldr dt, [base, #0]`
    = `ldr dt, [base, #imm]!`). -/
theorem add_ldrD_to_ldrDPre_sound (st : MachineState) (dt : Fpr) (base : BaseReg) (imm : Int)
    (himm : validSingleIndexImm imm = true) :
    execProg st [.addBaseImm base imm, .ldrDOff dt base 0] =
    execProg st [.ldrDPre dt base imm] := by
  simp only [execProg, stepInst, himm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             readBase_writeBase_same, intToWord_zero, BitVec.add_zero]
  cases halign : baseAddrAligned base (readBase st base + intToWord imm)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hmem : (writeBase st base (readBase st base + intToWord imm)).mem = st.mem := by
      cases base <;> rfl
    rw [hmem]

/-- Theorem 4.6: FP single pre-indexed store rewrite. -/
theorem add_strD_to_strDPre_sound (st : MachineState) (dt : Fpr) (base : BaseReg) (imm : Int)
    (himm : validSingleIndexImm imm = true) :
    execProg st [.addBaseImm base imm, .strDOff dt base 0] =
    execProg st [.strDPre dt base imm] := by
  simp only [execProg, stepInst, himm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             readBase_writeBase_same, intToWord_zero, BitVec.add_zero]
  cases halign : baseAddrAligned base (readBase st base + intToWord imm)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hmem : (writeBase st base (readBase st base + intToWord imm)).mem = st.mem := by
      cases base <;> rfl
    have hfpr : (writeBase st base (readBase st base + intToWord imm)).fprs = st.fprs := by
      cases base <;> rfl
    rw [hmem, hfpr]

/-- Theorem 4.7: FP single post-indexed load rewrite. -/
theorem ldrD_add_to_ldrDPost_sound (st : MachineState) (dt : Fpr) (base : BaseReg) (imm : Int)
    (himm : validSingleIndexImm imm = true) :
    execProg st [.ldrDOff dt base 0, .addBaseImm base imm] =
    execProg st [.ldrDPost dt base imm] := by
  simp only [execProg, stepInst, himm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             intToWord_zero, BitVec.add_zero]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [readBase_with_fprs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Theorem 4.8: FP single post-indexed store rewrite. -/
theorem strD_add_to_strDPost_sound (st : MachineState) (dt : Fpr) (base : BaseReg) (imm : Int)
    (himm : validSingleIndexImm imm = true) :
    execProg st [.strDOff dt base 0, .addBaseImm base imm] =
    execProg st [.strDPost dt base imm] := by
  simp only [execProg, stepInst, himm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             intToWord_zero, BitVec.add_zero]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [readBase_with_mem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Theorem 4.9: Pre-indexed GPR pair store rewrite:
    `add base, base, #imm; stp rt1, rt2, [base, #0]` = `stp rt1, rt2, [base, #imm]!`. -/
theorem add_stp_to_stpPre_sound (st : MachineState) (rt1 rt2 : Gpr) (base : BaseReg) (imm : Int)
    (himm : validPairImm64 imm = true)
    (hnb1 : baseNotReg base rt1 = true)
    (hnb2 : baseNotReg base rt2 = true) :
    execProg st [.addBaseImm base imm, .stpOff rt1 rt2 base 0] =
    execProg st [.stpPre rt1 rt2 base imm] := by
  have hchk : checkPairImm64 imm = .ok () := (checkPairImm64_eq_ok_iff imm).mpr himm
  have hchk0 : checkPairImm64 0 = .ok () := by decide
  simp only [execProg, stepInst, hchk, hchk0, hnb1, hnb2, Bool.not_true, Bool.or_self,
             Bool.false_eq_true, ↓reduceIte, readBase_writeBase_same, intToWord_zero, BitVec.add_zero]
  cases halign : baseAddrAligned base (readBase st base + intToWord imm)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hmem : (writeBase st base (readBase st base + intToWord imm)).mem = st.mem := by
      cases base <;> rfl
    have hg1 : readGpr (writeBase st base (readBase st base + intToWord imm)).gprs rt1 = readGpr st.gprs rt1 := by
      cases base with
      | sp => rfl
      | gpr r =>
        simp only [baseNotReg, decide_eq_true_eq] at hnb1
        exact readGpr_writeGpr_ne st.gprs (fin31ToGpr r) rt1 _ hnb1.symm
    have hg2 : readGpr (writeBase st base (readBase st base + intToWord imm)).gprs rt2 = readGpr st.gprs rt2 := by
      cases base with
      | sp => rfl
      | gpr r =>
        simp only [baseNotReg, decide_eq_true_eq] at hnb2
        exact readGpr_writeGpr_ne st.gprs (fin31ToGpr r) rt2 _ hnb2.symm
    rw [hmem, hg1, hg2]

/-- Theorem 4.10: Pre-indexed GPR pair load rewrite:
    `add base, base, #imm; ldp rt1, rt2, [base, #0]` = `ldp rt1, rt2, [base, #imm]!`. -/
theorem add_ldp_to_ldpPre_sound (st : MachineState) (rt1 rt2 : Gpr) (base : BaseReg) (imm : Int)
    (himm : validPairImm64 imm = true)
    (hne : rt1 ≠ rt2)
    (hnb1 : baseNotReg base rt1 = true)
    (hnb2 : baseNotReg base rt2 = true) :
    execProg st [.addBaseImm base imm, .ldpOff rt1 rt2 base 0] =
    execProg st [.ldpPre rt1 rt2 base imm] := by
  have hchk : checkPairImm64 imm = .ok () := (checkPairImm64_eq_ok_iff imm).mpr himm
  have hchk0 : checkPairImm64 0 = .ok () := by decide
  simp only [execProg, stepInst, hchk, hchk0, hne, hnb1, hnb2, Bool.not_true, Bool.or_self,
             Bool.false_eq_true, ↓reduceIte, readBase_writeBase_same, intToWord_zero, BitVec.add_zero]
  cases halign : baseAddrAligned base (readBase st base + intToWord imm)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hmem : (writeBase st base (readBase st base + intToWord imm)).mem = st.mem := by
      cases base <;> rfl
    rw [hmem]

/-- Theorem 4.11: Post-indexed GPR pair store rewrite:
    `stp rt1, rt2, [base, #0]; add base, base, #imm` = `stp rt1, rt2, [base], #imm`. -/
theorem stp_add_to_stpPost_sound (st : MachineState) (rt1 rt2 : Gpr) (base : BaseReg) (imm : Int)
    (himm : validPairImm64 imm = true)
    (hnb1 : baseNotReg base rt1 = true)
    (hnb2 : baseNotReg base rt2 = true) :
    execProg st [.stpOff rt1 rt2 base 0, .addBaseImm base imm] =
    execProg st [.stpPost rt1 rt2 base imm] := by
  have hchk : checkPairImm64 imm = .ok () := (checkPairImm64_eq_ok_iff imm).mpr himm
  have hchk0 : checkPairImm64 0 = .ok () := by decide
  simp only [execProg, stepInst, hchk, hchk0, hnb1, hnb2, Bool.not_true, Bool.or_self,
             Bool.false_eq_true, ↓reduceIte, intToWord_zero, BitVec.add_zero]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [readBase_with_mem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Theorem 4.12: Post-indexed GPR pair load rewrite:
    `ldp rt1, rt2, [base, #0]; add base, base, #imm` = `ldp rt1, rt2, [base], #imm`. -/
theorem ldp_add_to_ldpPost_sound (st : MachineState) (rt1 rt2 : Gpr) (base : BaseReg) (imm : Int)
    (himm : validPairImm64 imm = true)
    (hne : rt1 ≠ rt2)
    (hnb1 : baseNotReg base rt1 = true)
    (hnb2 : baseNotReg base rt2 = true) :
    execProg st [.ldpOff rt1 rt2 base 0, .addBaseImm base imm] =
    execProg st [.ldpPost rt1 rt2 base imm] := by
  have hchk : checkPairImm64 imm = .ok () := (checkPairImm64_eq_ok_iff imm).mpr himm
  have hchk0 : checkPairImm64 0 = .ok () := by decide
  simp only [execProg, stepInst, hchk, hchk0, hne, hnb1, hnb2, Bool.not_true, Bool.or_self,
             Bool.false_eq_true, ↓reduceIte, intToWord_zero, BitVec.add_zero]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1 := readBase_writeGpr_of_baseNotReg st base rt1 (load64 st.mem (readBase st base)) hnb1
    have h2 := readBase_writeGpr_of_baseNotReg { st with gprs := writeGpr st.gprs rt1 (load64 st.mem (readBase st base)) } base rt2 (load64 st.mem (readBase st base + 8#64)) hnb2
    have hbase_eq : readBase { st with gprs := writeGpr (writeGpr st.gprs rt1 (load64 st.mem (readBase st base))) rt2 (load64 st.mem (readBase st base + 8#64)) } base = readBase st base := by
      simpa [h1] using h2
    rw [hbase_eq]

/-- Theorem 4.13: Composed 3-instruction pre-indexed pair store fusion:
    `add base, base, #imm; str rt1, [base, #0]; str rt2, [base, #8]`
    = `stp rt1, rt2, [base, #imm]!`. -/
theorem add_str_pair_to_stpPre_sound (st : MachineState) (rt1 rt2 : Gpr) (base : BaseReg) (imm : Int)
    (himm : validPairImm64 imm = true)
    (hnb1 : baseNotReg base rt1 = true)
    (hnb2 : baseNotReg base rt2 = true) :
    execProg st [.addBaseImm base imm, .strOff rt1 base 0, .strOff rt2 base 8] =
    execProg st [.stpPre rt1 rt2 base imm] := by
  have h1 : execProg st ([.addBaseImm base imm] ++ [.strOff rt1 base 0, .strOff rt2 base 8]) =
            execProg st ([.addBaseImm base imm] ++ [.stpOff rt1 rt2 base 0]) := by
    rw [execProg_append, execProg_append]
    cases hstep : execProg st [.addBaseImm base imm] with
    | trapped t => rfl
    | ok st' =>
      exact str_pair_to_stp_sound st' rt1 rt2 base 0 (by decide)
  exact h1.trans (add_stp_to_stpPre_sound st rt1 rt2 base imm himm hnb1 hnb2)

/-- Theorem 4.14: Composed 3-instruction pre-indexed pair load fusion:
    `add base, base, #imm; ldr rt1, [base, #0]; ldr rt2, [base, #8]`
    = `ldp rt1, rt2, [base, #imm]!`. -/
theorem add_ldr_pair_to_ldpPre_sound (st : MachineState) (rt1 rt2 : Gpr) (base : BaseReg) (imm : Int)
    (himm : validPairImm64 imm = true)
    (hne : rt1 ≠ rt2)
    (hnb1 : baseNotReg base rt1 = true)
    (hnb2 : baseNotReg base rt2 = true) :
    execProg st [.addBaseImm base imm, .ldrOff rt1 base 0, .ldrOff rt2 base 8] =
    execProg st [.ldpPre rt1 rt2 base imm] := by
  have h1 : execProg st ([.addBaseImm base imm] ++ [.ldrOff rt1 base 0, .ldrOff rt2 base 8]) =
            execProg st ([.addBaseImm base imm] ++ [.ldpOff rt1 rt2 base 0]) := by
    rw [execProg_append, execProg_append]
    cases hstep : execProg st [.addBaseImm base imm] with
    | trapped t => rfl
    | ok st' =>
      exact ldr_pair_to_ldp_sound st' rt1 rt2 base 0 (by decide) hne hnb1
  exact h1.trans (add_ldp_to_ldpPre_sound st rt1 rt2 base imm himm hne hnb1 hnb2)

/-- Theorem 4.15: Composed 3-instruction post-indexed pair store fusion:
    `str rt1, [base, #0]; str rt2, [base, #8]; add base, base, #imm`
    = `stp rt1, rt2, [base], #imm`. -/
theorem str_pair_add_to_stpPost_sound (st : MachineState) (rt1 rt2 : Gpr) (base : BaseReg) (imm : Int)
    (himm : validPairImm64 imm = true)
    (hnb1 : baseNotReg base rt1 = true)
    (hnb2 : baseNotReg base rt2 = true) :
    execProg st [.strOff rt1 base 0, .strOff rt2 base 8, .addBaseImm base imm] =
    execProg st [.stpPost rt1 rt2 base imm] := by
  have hp : execProg st [.strOff rt1 base 0, .strOff rt2 base 8] =
            execProg st [.stpOff rt1 rt2 base 0] :=
    str_pair_to_stp_sound st rt1 rt2 base 0 (by decide)
  have h1 : execProg st ([.strOff rt1 base 0, .strOff rt2 base 8] ++ [.addBaseImm base imm]) =
            execProg st ([.stpOff rt1 rt2 base 0] ++ [.addBaseImm base imm]) := by
    rw [execProg_append, execProg_append, hp]
  exact h1.trans (stp_add_to_stpPost_sound st rt1 rt2 base imm himm hnb1 hnb2)

/-- Theorem 4.16: Composed 3-instruction post-indexed pair load fusion:
    `ldr rt1, [base, #0]; ldr rt2, [base, #8]; add base, base, #imm`
    = `ldp rt1, rt2, [base], #imm`. -/
theorem ldr_pair_add_to_ldpPost_sound (st : MachineState) (rt1 rt2 : Gpr) (base : BaseReg) (imm : Int)
    (himm : validPairImm64 imm = true)
    (hne : rt1 ≠ rt2)
    (hnb1 : baseNotReg base rt1 = true)
    (hnb2 : baseNotReg base rt2 = true) :
    execProg st [.ldrOff rt1 base 0, .ldrOff rt2 base 8, .addBaseImm base imm] =
    execProg st [.ldpPost rt1 rt2 base imm] := by
  have hp : execProg st [.ldrOff rt1 base 0, .ldrOff rt2 base 8] =
            execProg st [.ldpOff rt1 rt2 base 0] :=
    ldr_pair_to_ldp_sound st rt1 rt2 base 0 (by decide) hne hnb1
  have h1 : execProg st ([.ldrOff rt1 base 0, .ldrOff rt2 base 8] ++ [.addBaseImm base imm]) =
            execProg st ([.ldpOff rt1 rt2 base 0] ++ [.addBaseImm base imm]) := by
    rw [execProg_append, execProg_append, hp]
  exact h1.trans (ldp_add_to_ldpPost_sound st rt1 rt2 base imm himm hne hnb1 hnb2)

/-- Theorem 4.17: FP pre-indexed pair store rewrite (`add base, base, #imm; stp dt1, dt2, [base, #0]`
    = `stp dt1, dt2, [base, #imm]!`). -/
theorem add_stpD_to_stpDPre_sound (st : MachineState) (dt1 dt2 : Fpr) (base : BaseReg) (imm : Int)
    (himm : validPairImm64 imm = true) :
    execProg st [.addBaseImm base imm, .stpDOff dt1 dt2 base 0] =
    execProg st [.stpDPre dt1 dt2 base imm] := by
  have hchk : checkPairImm64 imm = .ok () := (checkPairImm64_eq_ok_iff imm).mpr himm
  have hchk0 : checkPairImm64 0 = .ok () := by decide
  simp only [execProg, stepInst, hchk, hchk0, readBase_writeBase_same, intToWord_zero, BitVec.add_zero]
  cases halign : baseAddrAligned base (readBase st base + intToWord imm)
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hmem : (writeBase st base (readBase st base + intToWord imm)).mem = st.mem := by
      cases base <;> rfl
    have hfpr : (writeBase st base (readBase st base + intToWord imm)).fprs = st.fprs := by
      cases base <;> rfl
    rw [hmem, hfpr]

/-- Theorem 4.18: FP post-indexed pair load rewrite (`ldp dt1, dt2, [base, #0]; add base, base, #imm`
    = `ldp dt1, dt2, [base], #imm`). -/
theorem ldpD_add_to_ldpDPost_sound (st : MachineState) (dt1 dt2 : Fpr) (base : BaseReg) (imm : Int)
    (himm : validPairImm64 imm = true) (hne : dt1 ≠ dt2) :
    execProg st [.ldpDOff dt1 dt2 base 0, .addBaseImm base imm] =
    execProg st [.ldpDPost dt1 dt2 base imm] := by
  have hchk : checkPairImm64 imm = .ok () := (checkPairImm64_eq_ok_iff imm).mpr himm
  have hchk0 : checkPairImm64 0 = .ok () := by decide
  simp only [execProg, stepInst, hchk, hchk0, hne, intToWord_zero, BitVec.add_zero, ↓reduceIte]
  cases halign : baseAddrAligned base (readBase st base)
  · simp
  · simp only [readBase_with_fprs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Theorem 4.19a: General AArch64 prologue/epilogue stack frame round-trip for ANY
    16-byte aligned frame size `k` (`-k` and `k` in `[-512, 504]`):
    `stp fp, lr, [sp, #-k]!; ldp fp, lr, [sp], #k` restores `fp`, `lr`, and `sp`
    identically while preserving 16-byte stack alignment. -/
theorem frame_stpPre_ldpPost_roundtrip_general (st : MachineState) (k : Int)
    (hneg : validPairImm64 (-k) = true)
    (hpos : validPairImm64 k = true)
    (h16 : (-k) % 16 = 0)
    (hsp : spAligned st.sp = true) :
    match execProg st [.stpPre fp lr .sp (-k), .ldpPost fp lr .sp k] with
    | .ok st' =>
      readGpr st'.gprs fp = readGpr st.gprs fp ∧
      readGpr st'.gprs lr = readGpr st.gprs lr ∧
      st'.sp = st.sp ∧
      spAligned st'.sp = true
    | .trapped _ => False := by
  have hsp_pre : spAligned (st.sp + intToWord (-k)) = true :=
    spAligned_add_16_multiple st.sp (-k) hsp h16
  have hchk_neg : checkPairImm64 (-k) = .ok () := (checkPairImm64_eq_ok_iff (-k)).mpr hneg
  have hchk_pos : checkPairImm64 k = .ok () := (checkPairImm64_eq_ok_iff k).mpr hpos
  have hfp_ne_lr : fp ≠ lr := by decide
  have hfp_ne_xzr : fp ≠ xzr := by decide
  have hlr_ne_xzr : lr ≠ xzr := by decide
  simp only [execProg, stepInst, hchk_neg, hchk_pos, hfp_ne_lr, baseNotReg, readBase, writeBase,
             baseAddrAligned, hsp_pre, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hsp_back : st.sp + intToWord (-k) + intToWord k = st.sp := by
    rw [BitVec.add_assoc, ← intToWord_add]
    have hz : -k + k = 0 := by omega
    rw [hz, intToWord_zero, BitVec.add_zero]
  refine ⟨?_, ?_, hsp_back, ?_⟩
  · rw [readGpr_writeGpr_ne _ lr fp _ hfp_ne_lr, readGpr_writeGpr_same _ fp _ hfp_ne_xzr]
    rw [load64_store64_adjacent_lo, load64_store64_same]
  · rw [readGpr_writeGpr_same _ lr _ hlr_ne_xzr, load64_store64_same]
  · rw [hsp_back]
    exact hsp

/-- Theorem 4.19b: Standard 16-byte AArch64 prologue/epilogue stack frame round-trip:
    `stp fp, lr, [sp, #-16]!; ldp fp, lr, [sp], #16`. -/
theorem frame_stpPre_ldpPost_roundtrip_sound (st : MachineState)
    (hsp : spAligned st.sp = true) :
    match execProg st [.stpPre fp lr .sp (-16), .ldpPost fp lr .sp 16] with
    | .ok st' =>
      readGpr st'.gprs fp = readGpr st.gprs fp ∧
      readGpr st'.gprs lr = readGpr st.gprs lr ∧
      st'.sp = st.sp ∧
      spAligned st'.sp = true
    | .trapped _ => False :=
  frame_stpPre_ldpPost_roundtrip_general st 16 (by decide) (by decide) (by decide) hsp

/-! ============================================================================
    Part 5: Zero-Aliasing, Motion Across Disjoint Stores & Alignment Safety
    ============================================================================ -/

/-- Theorem 5.1: A store and a load to provably non-overlapping 64-bit addresses commute
    when the load's destination does not alias the store's source or base register. -/
theorem store_load_comm_disjoint_sound (st : MachineState)
    (rs rl : Gpr) (bs bl : BaseReg) (os ol : Int)
    (halignS : baseAddrAligned bs (readBase st bs) = true)
    (halignL : baseAddrAligned bl (readBase st bl) = true)
    (hdisj : NoOverlap64 (readBase st bs + intToWord os) (readBase st bl + intToWord ol))
    (hrne : rs ≠ rl)
    (hnbs : baseNotReg bs rl = true) :
    execProg st [.strOff rs bs os, .ldrOff rl bl ol] =
    execProg st [.ldrOff rl bl ol, .strOff rs bs os] := by
  simp only [execProg, stepInst, readBase_with_mem, halignS, halignL, Bool.not_true,
             Bool.false_eq_true, ↓reduceIte]
  have hbs_gpr := readBase_writeGpr_of_baseNotReg st bs rl (load64 st.mem (readBase st bl + intToWord ol)) hnbs
  simp only [hbs_gpr, halignS, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [load64_store64_disjoint _ _ _ _ hdisj]
  rw [readGpr_writeGpr_ne st.gprs rl rs _ hrne]

/-- Theorem 5.2: Pair fusion across an intervening non-overlapping store:
    `ldr rt1, [base, #off]; str rs, [baseS, #offS]; ldr rt2, [base, #off+8]`
    = `str rs, [baseS, #offS]; ldp rt1, rt2, [base, #off]`
    under zero-aliasing (`NoOverlap64` between the store and the first load slot) and
    register non-aliasing guards. -/
theorem ldr_pair_across_disjoint_store_sound (st : MachineState)
    (rt1 rt2 rs : Gpr) (base baseS : BaseReg) (off offS : Int)
    (hoff : validPairImm64 off = true)
    (halignB : baseAddrAligned base (readBase st base) = true)
    (halignS : baseAddrAligned baseS (readBase st baseS) = true)
    (hdisj : NoOverlap64 (readBase st baseS + intToWord offS) (readBase st base + intToWord off))
    (hne : rt1 ≠ rt2)
    (hrs : rs ≠ rt1)
    (hnbB : baseNotReg base rt1 = true)
    (hnbS : baseNotReg baseS rt1 = true) :
    execProg st [.ldrOff rt1 base off, .strOff rs baseS offS, .ldrOff rt2 base (off + 8)] =
    execProg st [.strOff rs baseS offS, .ldpOff rt1 rt2 base off] := by
  have h1 : execProg st ([.ldrOff rt1 base off, .strOff rs baseS offS] ++ [.ldrOff rt2 base (off + 8)]) =
            execProg st ([.strOff rs baseS offS, .ldrOff rt1 base off] ++ [.ldrOff rt2 base (off + 8)]) := by
    rw [execProg_append, execProg_append]
    rw [(store_load_comm_disjoint_sound st rs rt1 baseS base offS off halignS halignB hdisj hrs hnbS).symm]
  have h2 : execProg st ([.strOff rs baseS offS] ++ [.ldrOff rt1 base off, .ldrOff rt2 base (off + 8)]) =
            execProg st ([.strOff rs baseS offS] ++ [.ldpOff rt1 rt2 base off]) := by
    rw [execProg_append, execProg_append]
    cases hstep : execProg st [.strOff rs baseS offS] with
    | trapped t => rfl
    | ok st' => exact ldr_pair_to_ldp_sound st' rt1 rt2 base off hoff hne hnbB
  simpa using h1.trans h2

/-- Theorem 5.3: `STP` to `[base+off, base+off+16)` preserves any 8-byte memory word
    disjoint from both 8-byte halves of the pair. -/
theorem stp_preserves_disjoint_mem_sound (st : MachineState)
    (rt1 rt2 : Gpr) (base : BaseReg) (off : Int) (other : Word)
    (hoff : validPairImm64 off = true)
    (halign : baseAddrAligned base (readBase st base) = true)
    (hd1 : NoOverlap64 (readBase st base + intToWord off) other)
    (hd2 : NoOverlap64 (readBase st base + intToWord off + 8#64) other) :
    match stepInst st (.stpOff rt1 rt2 base off) with
    | .ok st' => load64 st'.mem other = load64 st.mem other
    | .trapped _ => False := by
  have hchk : checkPairImm64 off = .ok () := (checkPairImm64_eq_ok_iff off).mpr hoff
  simp only [stepInst, hchk, halign, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [load64_store64_disjoint _ _ _ _ hd2, load64_store64_disjoint _ _ _ _ hd1]

/-- Theorem 5.4: Pre-indexed `stpPre` on `SP` with 16-byte aligned immediate preserves
    16-byte `SP` alignment. -/
theorem sp_alignment_preserved_stpPre (st : MachineState) (rt1 rt2 : Gpr) (imm : Int)
    (himm : validPairImm64 imm = true)
    (h16 : imm % 16 = 0)
    (hsp : spAligned st.sp = true) :
    match stepInst st (.stpPre rt1 rt2 .sp imm) with
    | .ok st' => spAligned st'.sp = true
    | .trapped _ => False := by
  have hchk : checkPairImm64 imm = .ok () := (checkPairImm64_eq_ok_iff imm).mpr himm
  have hsp' := spAligned_add_16_multiple st.sp imm hsp h16
  simp only [stepInst, hchk, baseNotReg, readBase, writeBase, baseAddrAligned, hsp',
             Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- Theorem 5.5: Post-indexed `ldpPost` on `SP` with 16-byte aligned immediate preserves
    16-byte `SP` alignment. -/
theorem sp_alignment_preserved_ldpPost (st : MachineState) (rt1 rt2 : Gpr) (imm : Int)
    (himm : validPairImm64 imm = true)
    (h16 : imm % 16 = 0)
    (hne : rt1 ≠ rt2)
    (hsp : spAligned st.sp = true) :
    match stepInst st (.ldpPost rt1 rt2 .sp imm) with
    | .ok st' => spAligned st'.sp = true
    | .trapped _ => False := by
  have hchk : checkPairImm64 imm = .ok () := (checkPairImm64_eq_ok_iff imm).mpr himm
  have hsp' := spAligned_add_16_multiple st.sp imm hsp h16
  simp only [stepInst, hchk, hne, baseNotReg, readBase, writeBase, baseAddrAligned, hsp,
             Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact hsp'

/-! ============================================================================
    Part 6: Fail-Closed Negative-Control Counterexamples (12 theorems)
    ============================================================================ -/

private def mkTestState (gprs : GprFile) (sp : Word) (mem : Mem) : MachineState :=
  { gprs := gprs, fprs := fun _ => 0#64, sp := sp, mem := mem }

private def baseX1 : BaseReg := .gpr ⟨1, by decide⟩
private def baseX5 : BaseReg := .gpr ⟨5, by decide⟩

private theorem noOverlap64_of_toNat_sep {a1 a2 : Word}
    (h1 : a1.toNat + 8 ≤ a2.toNat) (h2 : a2.toNat + 8 < 2 ^ 64) :
    NoOverlap64 a1 a2 := by
  intro i j hi hj heq
  have htn := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
  have hm1 : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  have hm2 : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
  rw [hm1, hm2] at htn
  omega

/-- Negative Control 1: Coalescing `ldr x1, [sp, #0]; ldr x1, [sp, #8]` into
    `ldp x1, x1, [sp, #0]` is UNSOUND (`ldp` with `rt1 = rt2` is CONSTRAINED UNPREDICTABLE). -/
theorem neg_ldp_same_dest_unpredictable :
    ∃ st : MachineState,
      (∃ st', execProg st [.ldrOff x1 .sp 0, .ldrOff x1 .sp 8] = .ok st') ∧
      execProg st [.ldpOff x1 x1 .sp 0] = .trapped .constrainedUnpredictable := by
  let st := mkTestState (fun _ => 0#64) 0x1000#64 (fun _ => 0#8)
  refine ⟨st, ?_, ?_⟩
  · have hsp : spAligned 0x1000#64 = true := by decide
    simp [execProg, stepInst, st, mkTestState, readBase, baseAddrAligned, hsp]
  · have hchk : checkPairImm64 0 = .ok () := by decide
    simp [execProg, stepInst, hchk]

/-- Negative Control 2: Forward `ldr` pair fusion when the first load clobbers `base`
    (`ldr x1, [x1, #0]; ldr x2, [x1, #8]` vs `ldp x1, x2, [x1, #0]`) is UNSOUND. -/
theorem neg_ldp_base_clobber_unsound :
    ∃ st : MachineState,
      execProg st [.ldrOff x1 baseX1 0, .ldrOff x2 baseX1 8] ≠
      execProg st [.ldpOff x1 x2 baseX1 0] := by
  let m0 : Mem := fun _ => 0#8
  let m1 := store64 m0 0x100#64 0x200#64
  let m2 := store64 m1 0x108#64 0xAAAA#64
  let m3 := store64 m2 0x208#64 0xBBBB#64
  let rf : GprFile := fun r => if r = x1 then 0x100#64 else 0#64
  let st := mkTestState rf 0x1000#64 m3
  refine ⟨st, ?_⟩
  intro heq
  have hchk : checkPairImm64 0 = .ok () := by decide
  have hne12 : x1 ≠ x2 := by decide
  have h1ne : x1 ≠ xzr := by decide
  have h2ne : x2 ≠ xzr := by decide
  have hbase0 : readBase st baseX1 = 0x100#64 := by decide
  have hd_208_100 : NoOverlap64 0x208#64 0x100#64 :=
    noOverlap64_symm (noOverlap64_of_toNat_sep (by decide) (by decide))
  have hd_108_100 : NoOverlap64 0x108#64 0x100#64 :=
    noOverlap64_symm (noOverlap64_of_toNat_sep (by decide) (by decide))
  have hd_208_108 : NoOverlap64 0x208#64 0x108#64 :=
    noOverlap64_symm (noOverlap64_of_toNat_sep (by decide) (by decide))
  have hload100 : load64 m3 0x100#64 = 0x200#64 := by
    dsimp only [m3, m2, m1]
    rw [load64_store64_disjoint _ _ _ _ hd_208_100,
        load64_store64_disjoint _ _ _ _ hd_108_100,
        load64_store64_same]
  have hload108 : load64 m3 0x108#64 = 0xAAAA#64 := by
    dsimp only [m3, m2]
    rw [load64_store64_disjoint _ _ _ _ hd_208_108, load64_store64_same]
  have hload208 : load64 m3 0x208#64 = 0xBBBB#64 := by
    dsimp only [m3]
    exact load64_store64_same _ _ _
  have hbase1 : readBase { st with gprs := writeGpr st.gprs x1 0x200#64 } baseX1 = 0x200#64 := by
    change readGpr (writeGpr st.gprs x1 0x200#64) x1 = 0x200#64
    exact readGpr_writeGpr_same _ x1 _ h1ne
  have ha1 : (0x200#64 : Word) + intToWord 8 = 0x208#64 := by decide
  have ha2 : (0x100#64 : Word) + 8#64 = 0x108#64 := by decide
  have hst1 : stepInst st (.ldrOff x1 baseX1 0) = .ok { st with gprs := writeGpr st.gprs x1 0x200#64 } := by
    simp only [stepInst, baseX1, baseAddrAligned, intToWord_zero, BitVec.add_zero,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change ExecResult.ok { st with gprs := writeGpr st.gprs x1 (load64 m3 (readBase st baseX1)) } = _
    rw [hbase0, hload100]
  have hst2 : stepInst { st with gprs := writeGpr st.gprs x1 0x200#64 } (.ldrOff x2 baseX1 8) =
      .ok { st with gprs := writeGpr (writeGpr st.gprs x1 0x200#64) x2 0xBBBB#64 } := by
    simp only [stepInst, baseX1, baseAddrAligned,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change ExecResult.ok { st with gprs := writeGpr (writeGpr st.gprs x1 0x200#64) x2 (load64 m3 (readBase { st with gprs := writeGpr st.gprs x1 0x200#64 } baseX1 + intToWord 8)) } = _
    rw [hbase1, ha1, hload208]
  have hldp : stepInst st (.ldpOff x1 x2 baseX1 0) =
      .ok { st with gprs := writeGpr (writeGpr st.gprs x1 0x200#64) x2 0xAAAA#64 } := by
    simp only [stepInst, hchk, hne12, baseX1, baseAddrAligned, intToWord_zero, BitVec.add_zero,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change ExecResult.ok { st with gprs := writeGpr (writeGpr st.gprs x1 (load64 m3 (readBase st baseX1))) x2 (load64 m3 (readBase st baseX1 + 8#64)) } = _
    rw [hbase0, ha2, hload100, hload108]
  simp only [execProg, hst1, hst2, hldp] at heq
  injection heq with hst
  have hx2 := congrArg (fun s => readGpr s.gprs x2) hst
  rw [readGpr_writeGpr_same _ x2 _ h2ne, readGpr_writeGpr_same _ x2 _ h2ne] at hx2
  exact (by decide : (0xBBBB#64 : Word) ≠ 0xAAAA#64) hx2

/-- Negative Control 3: Reverse `ldr` pair fusion when the first load clobbers `base`
    (`ldr x1, [x1, #8]; ldr x2, [x1, #0]` vs `ldp x2, x1, [x1, #0]`) is UNSOUND. -/
theorem neg_ldp_rev_base_clobber_unsound :
    ∃ st : MachineState,
      execProg st [.ldrOff x1 baseX1 8, .ldrOff x2 baseX1 0] ≠
      execProg st [.ldpOff x2 x1 baseX1 0] := by
  let m0 : Mem := fun _ => 0#8
  let m1 := store64 m0 0x108#64 0x200#64
  let m2 := store64 m1 0x100#64 0xAAAA#64
  let m3 := store64 m2 0x200#64 0xBBBB#64
  let rf : GprFile := fun r => if r = x1 then 0x100#64 else 0#64
  let st := mkTestState rf 0x1000#64 m3
  refine ⟨st, ?_⟩
  intro heq
  have hchk : checkPairImm64 0 = .ok () := by decide
  have hne21 : x2 ≠ x1 := by decide
  have h1ne : x1 ≠ xzr := by decide
  have h2ne : x2 ≠ xzr := by decide
  have hbase0 : readBase st baseX1 = 0x100#64 := by decide
  have hd_200_108 : NoOverlap64 0x200#64 0x108#64 :=
    noOverlap64_symm (noOverlap64_of_toNat_sep (by decide) (by decide))
  have hd_100_108 : NoOverlap64 0x100#64 0x108#64 :=
    noOverlap64_of_toNat_sep (by decide) (by decide)
  have hd_200_100 : NoOverlap64 0x200#64 0x100#64 :=
    noOverlap64_symm (noOverlap64_of_toNat_sep (by decide) (by decide))
  have hload108 : load64 m3 0x108#64 = 0x200#64 := by
    dsimp only [m3, m2, m1]
    rw [load64_store64_disjoint _ _ _ _ hd_200_108,
        load64_store64_disjoint _ _ _ _ hd_100_108,
        load64_store64_same]
  have hload100 : load64 m3 0x100#64 = 0xAAAA#64 := by
    dsimp only [m3, m2]
    rw [load64_store64_disjoint _ _ _ _ hd_200_100, load64_store64_same]
  have hload200 : load64 m3 0x200#64 = 0xBBBB#64 := by
    dsimp only [m3]
    exact load64_store64_same _ _ _
  have hbase1 : readBase { st with gprs := writeGpr st.gprs x1 0x200#64 } baseX1 = 0x200#64 := by
    change readGpr (writeGpr st.gprs x1 0x200#64) x1 = 0x200#64
    exact readGpr_writeGpr_same _ x1 _ h1ne
  have ha1 : (0x100#64 : Word) + intToWord 8 = 0x108#64 := by decide
  have ha2 : (0x100#64 : Word) + 8#64 = 0x108#64 := by decide
  have hst1 : stepInst st (.ldrOff x1 baseX1 8) = .ok { st with gprs := writeGpr st.gprs x1 0x200#64 } := by
    simp only [stepInst, baseX1, baseAddrAligned,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change ExecResult.ok { st with gprs := writeGpr st.gprs x1 (load64 m3 (readBase st baseX1 + intToWord 8)) } = _
    rw [hbase0, ha1, hload108]
  have hst2 : stepInst { st with gprs := writeGpr st.gprs x1 0x200#64 } (.ldrOff x2 baseX1 0) =
      .ok { st with gprs := writeGpr (writeGpr st.gprs x1 0x200#64) x2 0xBBBB#64 } := by
    simp only [stepInst, baseX1, baseAddrAligned, intToWord_zero, BitVec.add_zero,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change ExecResult.ok { st with gprs := writeGpr (writeGpr st.gprs x1 0x200#64) x2 (load64 m3 (readBase { st with gprs := writeGpr st.gprs x1 0x200#64 } baseX1)) } = _
    rw [hbase1, hload200]
  have hldp : stepInst st (.ldpOff x2 x1 baseX1 0) =
      .ok { st with gprs := writeGpr (writeGpr st.gprs x2 0xAAAA#64) x1 0x200#64 } := by
    simp only [stepInst, hchk, hne21, baseX1, baseAddrAligned, intToWord_zero, BitVec.add_zero,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change ExecResult.ok { st with gprs := writeGpr (writeGpr st.gprs x2 (load64 m3 (readBase st baseX1))) x1 (load64 m3 (readBase st baseX1 + 8#64)) } = _
    rw [hbase0, ha2, hload100, hload108]
  simp only [execProg, hst1, hst2, hldp] at heq
  injection heq with hst
  have hx2 := congrArg (fun s => readGpr s.gprs x2) hst
  rw [readGpr_writeGpr_same _ x2 _ h2ne,
      readGpr_writeGpr_ne _ x1 x2 _ hne21,
      readGpr_writeGpr_same _ x2 _ h2ne] at hx2
  exact (by decide : (0xBBBB#64 : Word) ≠ 0xAAAA#64) hx2

/-- Negative Control 4: Pre-indexed `stp x5, x6, [x5, #-16]!` where `rt1` aliases base `x5`
    is CONSTRAINED UNPREDICTABLE (ARMv8-A C6.2.288), whereas `add x5, x5, #-16; stp x5, x6, [x5, #0]`
    is well-defined. -/
theorem neg_stpPre_writeback_aliases_rt1_unpredictable :
    ∃ st : MachineState,
      (∃ st', execProg st [.addBaseImm baseX5 (-16), .stpOff x5 x6 baseX5 0] = .ok st') ∧
      execProg st [.stpPre x5 x6 baseX5 (-16)] = .trapped .constrainedUnpredictable := by
  let st := mkTestState (fun r => if r = x5 then 0x1000#64 else 0#64) 0x2000#64 (fun _ => 0#8)
  refine ⟨st, ?_, ?_⟩
  · have hchk0 : checkPairImm64 0 = .ok () := by decide
    simp [execProg, stepInst, hchk0, baseX5, baseAddrAligned]
  · have hchk : checkPairImm64 (-16) = .ok () := by decide
    have hnb : baseNotReg baseX5 x5 = false := by decide
    simp [execProg, stepInst, hchk, hnb]

/-- Negative Control 5: Pre-indexed `stp x6, x5, [x5, #-16]!` where `rt2` aliases base `x5`
    is CONSTRAINED UNPREDICTABLE. -/
theorem neg_stpPre_writeback_aliases_rt2_unpredictable :
    ∃ st : MachineState,
      (∃ st', execProg st [.addBaseImm baseX5 (-16), .stpOff x6 x5 baseX5 0] = .ok st') ∧
      execProg st [.stpPre x6 x5 baseX5 (-16)] = .trapped .constrainedUnpredictable := by
  let st := mkTestState (fun r => if r = x5 then 0x1000#64 else 0#64) 0x2000#64 (fun _ => 0#8)
  refine ⟨st, ?_, ?_⟩
  · have hchk0 : checkPairImm64 0 = .ok () := by decide
    simp [execProg, stepInst, hchk0, baseX5, baseAddrAligned]
  · have hchk : checkPairImm64 (-16) = .ok () := by decide
    have hnb : baseNotReg baseX5 x5 = false := by decide
    simp [execProg, stepInst, hchk, hnb]

/-- Negative Control 6: Post-indexed `ldp x5, x6, [x5], #16` where `rt1` aliases base `x5`
    is CONSTRAINED UNPREDICTABLE (ARMv8-A C6.2.153). -/
theorem neg_ldpPost_writeback_aliases_rt1_unpredictable :
    ∃ st : MachineState,
      (∃ st', execProg st [.ldpOff x5 x6 baseX5 0, .addBaseImm baseX5 16] = .ok st') ∧
      execProg st [.ldpPost x5 x6 baseX5 16] = .trapped .constrainedUnpredictable := by
  let st := mkTestState (fun r => if r = x5 then 0x1000#64 else 0#64) 0x2000#64 (fun _ => 0#8)
  refine ⟨st, ?_, ?_⟩
  · have hchk0 : checkPairImm64 0 = .ok () := by decide
    have hne : x5 ≠ x6 := by decide
    simp [execProg, stepInst, hchk0, hne, baseX5, baseAddrAligned]
  · have hchk : checkPairImm64 16 = .ok () := by decide
    have hne : x5 ≠ x6 := by decide
    have hnb : baseNotReg baseX5 x5 = false := by decide
    simp [execProg, stepInst, hchk, hne, hnb]

/-- Negative Control 7: Pre-indexed `ldr x5, [x5, #8]!` where `rt` aliases base `x5`
    is CONSTRAINED UNPREDICTABLE (ARMv8-A C6.2.131). -/
theorem neg_ldrPre_writeback_aliases_rt_unpredictable :
    ∃ st : MachineState,
      (∃ st', execProg st [.addBaseImm baseX5 8, .ldrOff x5 baseX5 0] = .ok st') ∧
      execProg st [.ldrPre x5 baseX5 8] = .trapped .constrainedUnpredictable := by
  let st := mkTestState (fun r => if r = x5 then 0x1000#64 else 0#64) 0x2000#64 (fun _ => 0#8)
  refine ⟨st, ?_, ?_⟩
  · simp [execProg, stepInst, baseX5, baseAddrAligned]
  · have himm : validSingleIndexImm 8 = true := by decide
    have hnb : baseNotReg baseX5 x5 = false := by decide
    simp [execProg, stepInst, himm, hnb]

/-- Negative Control 8: Post-indexed `str x5, [x5], #8` where `rt` aliases base `x5`
    is CONSTRAINED UNPREDICTABLE (ARMv8-A C6.2.257). -/
theorem neg_strPost_writeback_aliases_rt_unpredictable :
    ∃ st : MachineState,
      (∃ st', execProg st [.strOff x5 baseX5 0, .addBaseImm baseX5 8] = .ok st') ∧
      execProg st [.strPost x5 baseX5 8] = .trapped .constrainedUnpredictable := by
  let st := mkTestState (fun r => if r = x5 then 0x1000#64 else 0#64) 0x2000#64 (fun _ => 0#8)
  refine ⟨st, ?_, ?_⟩
  · simp [execProg, stepInst, baseX5, baseAddrAligned]
  · have himm : validSingleIndexImm 8 = true := by decide
    have hnb : baseNotReg baseX5 x5 = false := by decide
    simp [execProg, stepInst, himm, hnb]

/-- Negative Control 9: `STP` with an unaligned offset (`off = 4`, not a multiple of 8)
    fails closed with `.unalignedOffset`. -/
theorem neg_pair_offset_unaligned_traps :
    ∃ st : MachineState,
      stepInst st (.stpOff x1 x2 .sp 4) = .trapped .unalignedOffset := by
  let st := mkTestState (fun _ => 0#64) 0x1000#64 (fun _ => 0#8)
  refine ⟨st, ?_⟩
  have hchk : checkPairImm64 4 = .trapped .unalignedOffset := by decide
  simp [stepInst, hchk]

/-- Negative Control 10: `STP` with an out-of-range offset (`off = 512` or `off = -520`)
    fails closed with `.offsetOutOfRange`. -/
theorem neg_pair_offset_out_of_range_traps :
    ∃ st : MachineState,
      stepInst st (.stpOff x1 x2 .sp 512) = .trapped .offsetOutOfRange ∧
      stepInst st (.stpOff x1 x2 .sp (-520)) = .trapped .offsetOutOfRange := by
  let st := mkTestState (fun _ => 0#64) 0x1000#64 (fun _ => 0#8)
  refine ⟨st, ?_, ?_⟩
  · have hchk : checkPairImm64 512 = .trapped .offsetOutOfRange := by decide
    simp [stepInst, hchk]
  · have hchk : checkPairImm64 (-520) = .trapped .offsetOutOfRange := by decide
    simp [stepInst, hchk]

/-- Negative Control 11: Pre-indexed `stp fp, lr, [sp, #-8]!` from a 16-byte aligned `SP`
    violates 16-byte `SP` alignment and traps `.spMisaligned`. -/
theorem neg_sp_misaligned_traps :
    ∃ st : MachineState,
      spAligned st.sp = true ∧
      stepInst st (.stpPre fp lr .sp (-8)) = .trapped .spMisaligned := by
  let st := mkTestState (fun _ => 0#64) 0x1000#64 (fun _ => 0#8)
  refine ⟨st, by decide, ?_⟩
  have hchk : checkPairImm64 (-8) = .ok () := by decide
  have hmis : spAligned (0x1000#64 + intToWord (-8)) = false := by decide
  simp [stepInst, st, mkTestState, hchk, baseNotReg, readBase, baseAddrAligned, hmis]

/-- Negative Control 12: Hoisting an overlapping intervening store across `ldrOff` to fuse
    an `LDP` pair is UNSOUND (load reads the newly stored value instead of the original). -/
theorem neg_overlapping_store_blocks_ldp_fusion :
    ∃ st : MachineState,
      execProg st [.ldrOff x1 .sp 0, .strOff x3 .sp 0, .ldrOff x2 .sp 8] ≠
      execProg st [.strOff x3 .sp 0, .ldpOff x1 x2 .sp 0] := by
  let m0 : Mem := fun _ => 0#8
  let m1 := store64 m0 0x1000#64 0x1111#64
  let m2 := store64 m1 (0x1000#64 + 8#64) 0x2222#64
  let rf : GprFile := fun r => if r = x3 then 0x9999#64 else 0#64
  let st := mkTestState rf 0x1000#64 m2
  refine ⟨st, ?_⟩
  intro heq
  have hchk : checkPairImm64 0 = .ok () := by decide
  have hsp : spAligned 0x1000#64 = true := by decide
  have hne12 : x1 ≠ x2 := by decide
  have h1ne : x1 ≠ xzr := by decide
  have h3ne1 : x3 ≠ x1 := by decide
  have hload_orig : load64 m2 0x1000#64 = 0x1111#64 := by
    dsimp only [m2, m1]
    rw [load64_store64_adjacent_lo, load64_store64_same]
  have hread_x3 : readGpr rf x3 = 0x9999#64 := by decide
  have hread_x3_after : readGpr (writeGpr rf x1 0x1111#64) x3 = 0x9999#64 := by
    rw [readGpr_writeGpr_ne _ x1 x3 _ h3ne1, hread_x3]
  let m3 := store64 m2 0x1000#64 0x9999#64
  have hl1 : stepInst st (.ldrOff x1 .sp 0) = .ok { st with gprs := writeGpr rf x1 0x1111#64 } := by
    simp only [stepInst, st, mkTestState, readBase, baseAddrAligned, hsp, intToWord_zero,
               BitVec.add_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hload_orig]
  have hl2 : stepInst { st with gprs := writeGpr rf x1 0x1111#64 } (.strOff x3 .sp 0) =
      .ok { st with gprs := writeGpr rf x1 0x1111#64, mem := m3 } := by
    simp only [stepInst, st, mkTestState, readBase, baseAddrAligned, hsp, intToWord_zero,
               BitVec.add_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hread_x3_after, m3]
  have hl3 : stepInst { st with gprs := writeGpr rf x1 0x1111#64, mem := m3 } (.ldrOff x2 .sp 8) =
      .ok { st with gprs := writeGpr (writeGpr rf x1 0x1111#64) x2 (load64 m3 (0x1000#64 + intToWord 8)), mem := m3 } := by
    simp only [stepInst, st, mkTestState, readBase, baseAddrAligned, hsp,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hr1 : stepInst st (.strOff x3 .sp 0) = .ok { st with mem := m3 } := by
    simp only [stepInst, st, mkTestState, readBase, baseAddrAligned, hsp, intToWord_zero,
               BitVec.add_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hread_x3, m3]
  have hload_new : load64 m3 0x1000#64 = 0x9999#64 := by
    dsimp only [m3]
    exact load64_store64_same _ _ _
  have hr2 : stepInst { st with mem := m3 } (.ldpOff x1 x2 .sp 0) =
      .ok { st with gprs := writeGpr (writeGpr rf x1 0x9999#64) x2 (load64 m3 (0x1000#64 + 8#64)), mem := m3 } := by
    simp only [stepInst, st, mkTestState, hchk, hne12, readBase, baseAddrAligned, hsp,
               intToWord_zero, BitVec.add_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hload_new]
  simp only [execProg, hl1, hl2, hl3, hr1, hr2] at heq
  injection heq with hst
  have hx1 := congrArg (fun s => readGpr s.gprs x1) hst
  rw [readGpr_writeGpr_ne _ x2 x1 _ hne12, readGpr_writeGpr_same _ x1 _ h1ne] at hx1
  rw [readGpr_writeGpr_ne _ x2 x1 _ hne12, readGpr_writeGpr_same _ x1 _ h1ne] at hx1
  exact (by decide : (0x1111#64 : Word) ≠ 0x9999#64) hx1

end ZedVerify.Arm64LdpStpAddrIndexSound
