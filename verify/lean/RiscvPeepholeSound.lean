/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  RISC-V RV64GC / Zba / Zbb Machine-Code Peephole Optimizations
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/RiscvPeepholeSound.lean

  Complete zero-import, zero-trust formal proofs covering four RISC-V RV64GC/Zba/Zbb
  machine-code peephole pillars plus three explicit fail-closed negative-control
  counterexample theorems:

    Part 1 — `addi rd, rs, 0` Self-Noop & `mv rd, rd` Elision
      - `addi_zero_eq_mv`
      - `addi_zero_self_noop`
      - `addi_x0_noop`
      - `mv_self_elision`
      - `addi_zero_self_elision`

    Part 2 — Zba Shift-and-Add Fusion (`slli t, rs, k; add rd, base, t` -> `sh1add`/`sh2add`/`sh3add`)
      - `zba_sh1add_fusion_sound`
      - `zba_sh2add_fusion_sound`
      - `zba_sh3add_fusion_sound`
      - `zba_shkadd_comm_fusion_sound`

    Part 3 — Zbb Bitwise-Complement Fusion (`xor/or/and` + `not` -> `xnor`/`orn`/`andn`)
             & `slt; bne x0` -> `blt` Branch Fusion
      - `bv64_xor_allOnes_eq_not`
      - `xori_neg1_eq_not`
      - `bv64_xor_not_right`
      - `zbb_andn_fusion_sound`
      - `zbb_orn_fusion_sound`
      - `zbb_xnor_not_xor_fusion_sound`
      - `zbb_xnor_xor_not_fusion_sound`
      - `slt_bne_x0_blt_fusion_sound`
      - `sltu_bne_x0_bltu_fusion_sound`

    Part 4 — `sd` + `ld` Same-Slot Forwarding Under Non-Aliasing Intervening Stores
      - `load64_store64_same`
      - `load64_store64_disjoint`
      - `sd_ld_forwarding_sound`
      - `sd_ld_adjacent_forwarding_sound`
      - `sd_ld_same_reg_elision_sound`

    Part 5 — Explicit Fail-Closed Negative Controls
      - `neg_sh2add_shift4_unsound`
      - `neg_sh1add_live_temp_unsound`
      - `neg_sd_ld_aliased_store_unsound`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/RiscvPeepholeSound.lean
-/

namespace ZedVerify.RiscvPeepholeSound

/-! ============================================================================
    Section 0: RV64GC + Zba + Zbb Machine Model (64-bit `BitVec 64` Semantics)
    ============================================================================ -/

/-- Architectural RV64 integer register (`x0`..`x31`). -/
abbrev Reg := Fin 32

/-- 64-bit machine word (`XLEN = 64`). -/
abbrev Word := BitVec 64

/-- 8-bit memory byte. -/
abbrev Byte := BitVec 8

/-- Register file mapping architectural registers to 64-bit words. -/
abbrev RegFile := Reg → Word

/-- Byte-addressed 64-bit linear memory. -/
abbrev Mem := Word → Byte

/-- Hardwired zero register `x0` and concrete registers for counterexamples. -/
def x0 : Reg := ⟨0, by decide⟩
def x1 : Reg := ⟨1, by decide⟩
def x2 : Reg := ⟨2, by decide⟩
def x3 : Reg := ⟨3, by decide⟩
def x4 : Reg := ⟨4, by decide⟩

/-- Architectural register read: `x0` always reads as `0#64`. -/
def readReg (rf : RegFile) (r : Reg) : Word :=
  if r = x0 then 0#64 else rf r

/-- Architectural register write: writes to `x0` are discarded. -/
def writeReg (rf : RegFile) (r : Reg) (v : Word) : RegFile :=
  if r = x0 then rf else fun r' => if r' = r then v else rf r'

theorem readReg_x0 (rf : RegFile) : readReg rf x0 = 0#64 := by
  simp [readReg]

theorem writeReg_x0 (rf : RegFile) (v : Word) : writeReg rf x0 v = rf := by
  simp [writeReg]

theorem readReg_writeReg_self (rf : RegFile) (r : Reg) (v : Word) (h : r ≠ x0) :
    readReg (writeReg rf r v) r = v := by
  simp [readReg, writeReg, h]

theorem readReg_writeReg_ne (rf : RegFile) (r r' : Reg) (v : Word) (h : r' ≠ r) :
    readReg (writeReg rf r v) r' = readReg rf r' := by
  by_cases hx : r = x0
  · simp [writeReg, hx]
  · by_cases hx' : r' = x0
    · simp [readReg, hx']
    · simp [readReg, writeReg, hx, hx', h]

theorem readReg_writeReg_same (rf : RegFile) (r : Reg) (v : Word) :
    readReg (writeReg rf r v) r = if r = x0 then 0#64 else v := by
  by_cases hx : r = x0
  · subst hx; simp [readReg]
  · simp [readReg, writeReg, hx]

theorem writeReg_readReg_self (rf : RegFile) (r : Reg) :
    writeReg rf r (readReg rf r) = rf := by
  by_cases hx : r = x0
  · subst hx; simp [writeReg]
  · funext r'
    simp only [writeReg, readReg, hx, ↓reduceIte]
    split
    · rename_i h; subst h; rfl
    · rfl

/-- Single-byte store to byte-addressed memory. -/
def writeByte (m : Mem) (addr : Word) (b : Byte) : Mem :=
  fun a => if a = addr then b else m a

/-- Little-endian 64-bit doubleword store (`sd`) writing 8 consecutive bytes. -/
def store64 (m : Mem) (addr : Word) (v : Word) : Mem :=
  let m0 := writeByte m  (addr + 0#64) (v.extractLsb' 0  8)
  let m1 := writeByte m0 (addr + 1#64) (v.extractLsb' 8  8)
  let m2 := writeByte m1 (addr + 2#64) (v.extractLsb' 16 8)
  let m3 := writeByte m2 (addr + 3#64) (v.extractLsb' 24 8)
  let m4 := writeByte m3 (addr + 4#64) (v.extractLsb' 32 8)
  let m5 := writeByte m4 (addr + 5#64) (v.extractLsb' 40 8)
  let m6 := writeByte m5 (addr + 6#64) (v.extractLsb' 48 8)
  writeByte m6 (addr + 7#64) (v.extractLsb' 56 8)

/-- Little-endian 64-bit doubleword load (`ld`) reading 8 consecutive bytes. -/
def load64 (m : Mem) (addr : Word) : Word :=
  m (addr + 7#64) ++ m (addr + 6#64) ++ m (addr + 5#64) ++ m (addr + 4#64) ++
  m (addr + 3#64) ++ m (addr + 2#64) ++ m (addr + 1#64) ++ m (addr + 0#64)

/-- Non-overlapping 8-byte memory slots `[a1, a1+8)` and `[a2, a2+8)` modulo `2^64`. -/
def NoOverlap64 (a1 a2 : Word) : Prop :=
  ∀ i j : Fin 8, a1 + BitVec.ofNat 64 i.val ≠ a2 + BitVec.ofNat 64 j.val

private theorem bv64_add_offset_ne (addr : Word) {i j : Nat} (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := by
  intro h
  have hval := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hval
  have ha : addr.toNat < 2 ^ 64 := addr.isLt
  have hmod_i : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  have hmod_j : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
  rw [hmod_i, hmod_j] at hval
  omega

private theorem store64_read_byte (m : Mem) (addr v : Word) (k : Fin 8) :
    store64 m addr v (addr + BitVec.ofNat 64 k.val) = v.extractLsb' (8 * k.val) 8 := by
  rcases k with ⟨k, hk⟩
  have h01 : addr + 0#64 ≠ addr + 1#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h02 : addr + 0#64 ≠ addr + 2#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h03 : addr + 0#64 ≠ addr + 3#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h04 : addr + 0#64 ≠ addr + 4#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h05 : addr + 0#64 ≠ addr + 5#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h06 : addr + 0#64 ≠ addr + 6#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h07 : addr + 0#64 ≠ addr + 7#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h12 : addr + 1#64 ≠ addr + 2#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h13 : addr + 1#64 ≠ addr + 3#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h14 : addr + 1#64 ≠ addr + 4#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h15 : addr + 1#64 ≠ addr + 5#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h16 : addr + 1#64 ≠ addr + 6#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h17 : addr + 1#64 ≠ addr + 7#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h23 : addr + 2#64 ≠ addr + 3#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h24 : addr + 2#64 ≠ addr + 4#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h25 : addr + 2#64 ≠ addr + 5#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h26 : addr + 2#64 ≠ addr + 6#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h27 : addr + 2#64 ≠ addr + 7#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h34 : addr + 3#64 ≠ addr + 4#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h35 : addr + 3#64 ≠ addr + 5#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h36 : addr + 3#64 ≠ addr + 6#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h37 : addr + 3#64 ≠ addr + 7#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h45 : addr + 4#64 ≠ addr + 5#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h46 : addr + 4#64 ≠ addr + 6#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h47 : addr + 4#64 ≠ addr + 7#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h56 : addr + 5#64 ≠ addr + 6#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h57 : addr + 5#64 ≠ addr + 7#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  have h67 : addr + 6#64 ≠ addr + 7#64 := bv64_add_offset_ne addr (by omega) (by omega) (by omega)
  match k with
  | 0 => simp only [store64, writeByte, h01, h02, h03, h04, h05, h06, h07, ↓reduceIte]
  | 1 => simp only [store64, writeByte, h12, h13, h14, h15, h16, h17, ↓reduceIte]
  | 2 => simp only [store64, writeByte, h23, h24, h25, h26, h27, ↓reduceIte]
  | 3 => simp only [store64, writeByte, h34, h35, h36, h37, ↓reduceIte]
  | 4 => simp only [store64, writeByte, h45, h46, h47, ↓reduceIte]
  | 5 => simp only [store64, writeByte, h56, h57, ↓reduceIte]
  | 6 => simp only [store64, writeByte, h67, ↓reduceIte]
  | 7 => simp only [store64, writeByte, ↓reduceIte]

/-- **Memory Round-Trip Theorem (`load64_store64_same`)**:
    Loading 64 bits from the exact address written by `store64` recovers the stored `BitVec 64`. -/
theorem load64_store64_same (m : Mem) (addr v : Word) :
    load64 (store64 m addr v) addr = v := by
  unfold load64
  have b0 : store64 m addr v (addr + 0#64) = v.extractLsb' 0  8 := store64_read_byte m addr v ⟨0, by decide⟩
  have b1 : store64 m addr v (addr + 1#64) = v.extractLsb' 8  8 := store64_read_byte m addr v ⟨1, by decide⟩
  have b2 : store64 m addr v (addr + 2#64) = v.extractLsb' 16 8 := store64_read_byte m addr v ⟨2, by decide⟩
  have b3 : store64 m addr v (addr + 3#64) = v.extractLsb' 24 8 := store64_read_byte m addr v ⟨3, by decide⟩
  have b4 : store64 m addr v (addr + 4#64) = v.extractLsb' 32 8 := store64_read_byte m addr v ⟨4, by decide⟩
  have b5 : store64 m addr v (addr + 5#64) = v.extractLsb' 40 8 := store64_read_byte m addr v ⟨5, by decide⟩
  have b6 : store64 m addr v (addr + 6#64) = v.extractLsb' 48 8 := store64_read_byte m addr v ⟨6, by decide⟩
  have b7 : store64 m addr v (addr + 7#64) = v.extractLsb' 56 8 := store64_read_byte m addr v ⟨7, by decide⟩
  rw [b0, b1, b2, b3, b4, b5, b6, b7]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · have hc : i - 8 < 8 := by omega
      have hsum : 8 + (i - 8) = i := by omega
      simp [h8, hc, hsum]
    · by_cases h24 : i < 24
      · have hc1 : ¬ (i - 8 < 8) := by omega
        have hc2 : i - 8 - 8 < 8 := by omega
        have hsum : 16 + (i - 8 - 8) = i := by omega
        simp [h8, hc1, hc2, hsum]
      · by_cases h32 : i < 32
        · have hc1 : ¬ (i - 8 < 8) := by omega
          have hc2 : ¬ (i - 8 - 8 < 8) := by omega
          have hc3 : i - 8 - 8 - 8 < 8 := by omega
          have hsum : 24 + (i - 8 - 8 - 8) = i := by omega
          simp [h8, hc1, hc2, hc3, hsum]
        · by_cases h40 : i < 40
          · have hc1 : ¬ (i - 8 < 8) := by omega
            have hc2 : ¬ (i - 8 - 8 < 8) := by omega
            have hc3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
            have hc4 : i - 8 - 8 - 8 - 8 < 8 := by omega
            have hsum : 32 + (i - 8 - 8 - 8 - 8) = i := by omega
            simp [h8, hc1, hc2, hc3, hc4, hsum]
          · by_cases h48 : i < 48
            · have hc1 : ¬ (i - 8 < 8) := by omega
              have hc2 : ¬ (i - 8 - 8 < 8) := by omega
              have hc3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
              have hc4 : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
              have hc5 : i - 8 - 8 - 8 - 8 - 8 < 8 := by omega
              have hsum : 40 + (i - 8 - 8 - 8 - 8 - 8) = i := by omega
              simp [h8, hc1, hc2, hc3, hc4, hc5, hsum]
            · by_cases h56 : i < 56
              · have hc1 : ¬ (i - 8 < 8) := by omega
                have hc2 : ¬ (i - 8 - 8 < 8) := by omega
                have hc3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
                have hc4 : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
                have hc5 : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have hc6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                have hsum : 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                simp [h8, hc1, hc2, hc3, hc4, hc5, hc6, hsum]
              · have hc1 : ¬ (i - 8 < 8) := by omega
                have hc2 : ¬ (i - 8 - 8 < 8) := by omega
                have hc3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
                have hc4 : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
                have hc5 : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have hc6 : ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have hc7 : i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                have hsum : 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                simp [h8, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hsum]

private theorem store64_read_disjoint_byte (m : Mem) (a1 a2 v : Word)
    (h : NoOverlap64 a1 a2) (k : Fin 8) :
    store64 m a2 v (a1 + BitVec.ofNat 64 k.val) = m (a1 + BitVec.ofNat 64 k.val) := by
  have h0 : a1 + BitVec.ofNat 64 k.val ≠ a2 + 0#64 := h k ⟨0, by decide⟩
  have h1 : a1 + BitVec.ofNat 64 k.val ≠ a2 + 1#64 := h k ⟨1, by decide⟩
  have h2 : a1 + BitVec.ofNat 64 k.val ≠ a2 + 2#64 := h k ⟨2, by decide⟩
  have h3 : a1 + BitVec.ofNat 64 k.val ≠ a2 + 3#64 := h k ⟨3, by decide⟩
  have h4 : a1 + BitVec.ofNat 64 k.val ≠ a2 + 4#64 := h k ⟨4, by decide⟩
  have h5 : a1 + BitVec.ofNat 64 k.val ≠ a2 + 5#64 := h k ⟨5, by decide⟩
  have h6 : a1 + BitVec.ofNat 64 k.val ≠ a2 + 6#64 := h k ⟨6, by decide⟩
  have h7 : a1 + BitVec.ofNat 64 k.val ≠ a2 + 7#64 := h k ⟨7, by decide⟩
  simp only [store64, writeByte, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

/-- **Memory Disjoint-Store Preservation (`load64_store64_disjoint`)**:
    A 64-bit store to a non-overlapping slot `a2` leaves `load64` at `a1` unchanged. -/
theorem load64_store64_disjoint (m : Mem) (a1 a2 v : Word) (h : NoOverlap64 a1 a2) :
    load64 (store64 m a2 v) a1 = load64 m a1 := by
  unfold load64
  have b0 := store64_read_disjoint_byte m a1 a2 v h ⟨0, by decide⟩
  have b1 := store64_read_disjoint_byte m a1 a2 v h ⟨1, by decide⟩
  have b2 := store64_read_disjoint_byte m a1 a2 v h ⟨2, by decide⟩
  have b3 := store64_read_disjoint_byte m a1 a2 v h ⟨3, by decide⟩
  have b4 := store64_read_disjoint_byte m a1 a2 v h ⟨4, by decide⟩
  have b5 := store64_read_disjoint_byte m a1 a2 v h ⟨5, by decide⟩
  have b6 := store64_read_disjoint_byte m a1 a2 v h ⟨6, by decide⟩
  have b7 := store64_read_disjoint_byte m a1 a2 v h ⟨7, by decide⟩
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

/-- RV64GC + Zba + Zbb machine state (registers + byte-addressed memory). -/
structure MachineState where
  regs : RegFile
  mem  : Mem

/-- Observational equivalence on a set of live registers plus full memory equality. -/
def EquivOn (live : Reg → Prop) (s1 s2 : MachineState) : Prop :=
  (∀ r, live r → readReg s1.regs r = readReg s2.regs r) ∧ s1.mem = s2.mem

/-- RV64I + Zba + Zbb straight-line machine instructions modeled in this proof. -/
inductive Instr where
  | addi   (rd rs : Reg) (imm : Word)
  | mv     (rd rs : Reg)
  | slli   (rd rs : Reg) (shamt : Nat)
  | add    (rd rs1 rs2 : Reg)
  | sh1add (rd rs1 rs2 : Reg)
  | sh2add (rd rs1 rs2 : Reg)
  | sh3add (rd rs1 rs2 : Reg)
  | not    (rd rs : Reg)
  | xori   (rd rs : Reg) (imm : Word)
  | and    (rd rs1 rs2 : Reg)
  | or     (rd rs1 rs2 : Reg)
  | xor    (rd rs1 rs2 : Reg)
  | andn   (rd rs1 rs2 : Reg)
  | orn    (rd rs1 rs2 : Reg)
  | xnor   (rd rs1 rs2 : Reg)
  | slt    (rd rs1 rs2 : Reg)
  | sltu   (rd rs1 rs2 : Reg)
  | sd     (src base : Reg) (off : Word)
  | ld     (dst base : Reg) (off : Word)
  deriving DecidableEq, Repr

/-- Exact RV64GC / Zba / Zbb single-instruction semantics over `BitVec 64`. -/
def execInstr (i : Instr) (s : MachineState) : MachineState :=
  match i with
  | .addi rd rs imm =>
      { s with regs := writeReg s.regs rd (readReg s.regs rs + imm) }
  | .mv rd rs =>
      { s with regs := writeReg s.regs rd (readReg s.regs rs) }
  | .slli rd rs shamt =>
      { s with regs := writeReg s.regs rd (readReg s.regs rs <<< (shamt % 64)) }
  | .add rd rs1 rs2 =>
      { s with regs := writeReg s.regs rd (readReg s.regs rs1 + readReg s.regs rs2) }
  | .sh1add rd rs1 rs2 =>
      { s with regs := writeReg s.regs rd (readReg s.regs rs2 + (readReg s.regs rs1 <<< 1)) }
  | .sh2add rd rs1 rs2 =>
      { s with regs := writeReg s.regs rd (readReg s.regs rs2 + (readReg s.regs rs1 <<< 2)) }
  | .sh3add rd rs1 rs2 =>
      { s with regs := writeReg s.regs rd (readReg s.regs rs2 + (readReg s.regs rs1 <<< 3)) }
  | .not rd rs =>
      { s with regs := writeReg s.regs rd (~~~ (readReg s.regs rs)) }
  | .xori rd rs imm =>
      { s with regs := writeReg s.regs rd (readReg s.regs rs ^^^ imm) }
  | .and rd rs1 rs2 =>
      { s with regs := writeReg s.regs rd (readReg s.regs rs1 &&& readReg s.regs rs2) }
  | .or rd rs1 rs2 =>
      { s with regs := writeReg s.regs rd (readReg s.regs rs1 ||| readReg s.regs rs2) }
  | .xor rd rs1 rs2 =>
      { s with regs := writeReg s.regs rd (readReg s.regs rs1 ^^^ readReg s.regs rs2) }
  | .andn rd rs1 rs2 =>
      { s with regs := writeReg s.regs rd (readReg s.regs rs1 &&& (~~~ (readReg s.regs rs2))) }
  | .orn rd rs1 rs2 =>
      { s with regs := writeReg s.regs rd (readReg s.regs rs1 ||| (~~~ (readReg s.regs rs2))) }
  | .xnor rd rs1 rs2 =>
      { s with regs := writeReg s.regs rd (~~~ (readReg s.regs rs1 ^^^ readReg s.regs rs2)) }
  | .slt rd rs1 rs2 =>
      let v : Word := if (readReg s.regs rs1).slt (readReg s.regs rs2) then 1#64 else 0#64
      { s with regs := writeReg s.regs rd v }
  | .sltu rd rs1 rs2 =>
      let v : Word := if (readReg s.regs rs1).ult (readReg s.regs rs2) then 1#64 else 0#64
      { s with regs := writeReg s.regs rd v }
  | .sd src base off =>
      let addr := readReg s.regs base + off
      { s with mem := store64 s.mem addr (readReg s.regs src) }
  | .ld dst base off =>
      let addr := readReg s.regs base + off
      { s with regs := writeReg s.regs dst (load64 s.mem addr) }

/-- Sequential execution of a straight-line instruction list. -/
def execProg : List Instr → MachineState → MachineState
  | [], s => s
  | i :: rest, s => execProg rest (execInstr i s)

theorem execProg_append (p1 p2 : List Instr) (s : MachineState) :
    execProg (p1 ++ p2) s = execProg p2 (execProg p1 s) := by
  induction p1 generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih (execInstr i s)

/-! ============================================================================
    Part 1: `addi rd, rs, 0` Self-Noop & `mv rd, rd` Elision
    ============================================================================ -/

/-- **Theorem 1a (`addi_zero_eq_mv`)**:
    `addi rd, rs, 0` is semantically identical to the RV64I pseudoinstruction `mv rd, rs`. -/
theorem addi_zero_eq_mv (rd rs : Reg) (s : MachineState) :
    execInstr (.addi rd rs 0#64) s = execInstr (.mv rd rs) s := by
  simp [execInstr]

/-- **Theorem 1b (`addi_zero_self_noop`)**:
    `addi rd, rd, 0` is an exact machine-state noop for every register `rd` (including `x0`). -/
theorem addi_zero_self_noop (rd : Reg) (s : MachineState) :
    execInstr (.addi rd rd 0#64) s = s := by
  cases s with
  | mk regs mem =>
    simp [execInstr, writeReg_readReg_self]

/-- **Theorem 1c (`addi_x0_noop`)**:
    Any `addi x0, rs, imm` is an exact machine-state noop because `x0` is hardwired to zero. -/
theorem addi_x0_noop (rs : Reg) (imm : Word) (s : MachineState) :
    execInstr (.addi x0 rs imm) s = s := by
  cases s with
  | mk regs mem =>
    simp [execInstr, writeReg_x0]

/-- **Theorem 1d (`mv_self_elision`)**:
    Eliding `mv rd, rd` anywhere inside a straight-line instruction sequence preserves
    the exact final machine state (all registers and memory). -/
theorem mv_self_elision (pre post : List Instr) (rd : Reg) (s : MachineState) :
    execProg (pre ++ [.mv rd rd] ++ post) s = execProg (pre ++ post) s := by
  rw [execProg_append, execProg_append, execProg_append]
  have hnoop : execProg [.mv rd rd] (execProg pre s) = execProg pre s := by
    cases hst : execProg pre s with
    | mk regs mem =>
      simp [execProg, execInstr, writeReg_readReg_self]
  rw [hnoop]

/-- **Theorem 1e (`addi_zero_self_elision`)**:
    Eliding `addi rd, rd, 0` anywhere inside a straight-line instruction sequence preserves
    the exact final machine state (all registers and memory). -/
theorem addi_zero_self_elision (pre post : List Instr) (rd : Reg) (s : MachineState) :
    execProg (pre ++ [.addi rd rd 0#64] ++ post) s = execProg (pre ++ post) s := by
  rw [execProg_append, execProg_append, execProg_append]
  have hnoop : execProg [.addi rd rd 0#64] (execProg pre s) = execProg pre s := by
    simp [execProg, addi_zero_self_noop]
  rw [hnoop]

/-! ============================================================================
    Part 2: Zba Shift-and-Add Fusion (`slli t, rs, k; add rd, base, t` -> `sh{1,2,3}add`)
    ============================================================================ -/

private theorem zba_shift_add_core
    (rd rs base t : Reg) (k : Nat) (hk : k < 64)
    (ht0 : t ≠ x0) (htb : t ≠ base)
    (live : Reg → Prop) (hdead : t = rd ∨ ¬ live t)
    (s : MachineState) :
    EquivOn live
      (execProg [.slli t rs k, .add rd base t] s)
      { s with regs := writeReg s.regs rd (readReg s.regs base + (readReg s.regs rs <<< k)) } := by
  have hkmod : k % 64 = k := Nat.mod_eq_of_lt hk
  constructor
  · intro r hr
    simp only [execProg, execInstr, hkmod]
    have hbase : readReg (writeReg s.regs t (readReg s.regs rs <<< k)) base = readReg s.regs base :=
      readReg_writeReg_ne s.regs t base _ (Ne.symm htb)
    have htval : readReg (writeReg s.regs t (readReg s.regs rs <<< k)) t = readReg s.regs rs <<< k :=
      readReg_writeReg_self s.regs t _ ht0
    rw [hbase, htval]
    by_cases hrd : r = rd
    · subst hrd
      simp only [readReg_writeReg_same]
    · rw [readReg_writeReg_ne _ rd r _ hrd]
      rw [readReg_writeReg_ne _ rd r _ hrd]
      have hrt : r ≠ t := by
        intro hEq
        subst hEq
        cases hdead with
        | inl htrd => exact hrd htrd
        | inr hnl => exact hnl hr
      exact readReg_writeReg_ne s.regs t r _ hrt
  · simp [execProg, execInstr]

/-- **Theorem 2a (`zba_sh1add_fusion_sound`)**:
    Fusing `slli t, rs, 1; add rd, base, t` into Zba `sh1add rd, rs, base` is sound
    under `BitVec 64` semantics whenever `t ≠ x0`, `t ≠ base`, and `t` is either `rd` or dead. -/
theorem zba_sh1add_fusion_sound
    (rd rs base t : Reg) (ht0 : t ≠ x0) (htb : t ≠ base)
    (live : Reg → Prop) (hdead : t = rd ∨ ¬ live t)
    (s : MachineState) :
    EquivOn live
      (execProg [.slli t rs 1, .add rd base t] s)
      (execProg [.sh1add rd rs base] s) := by
  simpa [execProg, execInstr] using
    zba_shift_add_core rd rs base t 1 (by decide) ht0 htb live hdead s

/-- **Theorem 2b (`zba_sh2add_fusion_sound`)**:
    Fusing `slli t, rs, 2; add rd, base, t` into Zba `sh2add rd, rs, base` is sound
    under `BitVec 64` semantics whenever `t ≠ x0`, `t ≠ base`, and `t` is either `rd` or dead. -/
theorem zba_sh2add_fusion_sound
    (rd rs base t : Reg) (ht0 : t ≠ x0) (htb : t ≠ base)
    (live : Reg → Prop) (hdead : t = rd ∨ ¬ live t)
    (s : MachineState) :
    EquivOn live
      (execProg [.slli t rs 2, .add rd base t] s)
      (execProg [.sh2add rd rs base] s) := by
  simpa [execProg, execInstr] using
    zba_shift_add_core rd rs base t 2 (by decide) ht0 htb live hdead s

/-- **Theorem 2c (`zba_sh3add_fusion_sound`)**:
    Fusing `slli t, rs, 3; add rd, base, t` into Zba `sh3add rd, rs, base` is sound
    under `BitVec 64` semantics whenever `t ≠ x0`, `t ≠ base`, and `t` is either `rd` or dead. -/
theorem zba_sh3add_fusion_sound
    (rd rs base t : Reg) (ht0 : t ≠ x0) (htb : t ≠ base)
    (live : Reg → Prop) (hdead : t = rd ∨ ¬ live t)
    (s : MachineState) :
    EquivOn live
      (execProg [.slli t rs 3, .add rd base t] s)
      (execProg [.sh3add rd rs base] s) := by
  simpa [execProg, execInstr] using
    zba_shift_add_core rd rs base t 3 (by decide) ht0 htb live hdead s

/-- Helper mapping Zba shift amount `k ∈ {1, 2, 3}` to `sh1add`/`sh2add`/`sh3add`. -/
def zbaShiftAddInstr (k : Nat) (rd rs base : Reg) : Instr :=
  match k with
  | 1 => .sh1add rd rs base
  | 2 => .sh2add rd rs base
  | _ => .sh3add rd rs base

/-- **Theorem 2d (`zba_shkadd_comm_fusion_sound`)**:
    Commuted operand order `slli t, rs, k; add rd, t, base` fuses soundly into
    `sh{1,2,3}add rd, rs, base` for `k ∈ {1, 2, 3}` via `BitVec.add_comm`. -/
theorem zba_shkadd_comm_fusion_sound
    (rd rs base t : Reg) (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 3)
    (ht0 : t ≠ x0) (htb : t ≠ base)
    (live : Reg → Prop) (hdead : t = rd ∨ ¬ live t)
    (s : MachineState) :
    EquivOn live
      (execProg [.slli t rs k, .add rd t base] s)
      (execProg [zbaShiftAddInstr k rd rs base] s) := by
  have hcomm :
      execProg [.slli t rs k, .add rd t base] s =
      execProg [.slli t rs k, .add rd base t] s := by
    simp [execProg, execInstr, BitVec.add_comm]
  rw [hcomm]
  rcases hk with rfl | rfl | rfl
  · exact zba_sh1add_fusion_sound rd rs base t ht0 htb live hdead s
  · exact zba_sh2add_fusion_sound rd rs base t ht0 htb live hdead s
  · exact zba_sh3add_fusion_sound rd rs base t ht0 htb live hdead s

/-! ============================================================================
    Part 3: Zbb Bitwise-Complement Fusion (`andn`/`orn`/`xnor`) & `slt; bne x0` -> `blt`
    ============================================================================ -/

/-- **Theorem 3a (`bv64_xor_allOnes_eq_not`)**:
    XORing any 64-bit word with `BitVec.allOnes 64` (`-1#64`) equals bitwise NOT. -/
theorem bv64_xor_allOnes_eq_not (x : Word) : x ^^^ BitVec.allOnes 64 = ~~~x :=
  BitVec.xor_allOnes

/-- **Theorem 3b (`xori_neg1_eq_not`)**:
    RV64I `xori rd, rs, -1` is semantically identical to `not rd, rs`. -/
theorem xori_neg1_eq_not (rd rs : Reg) (s : MachineState) :
    execInstr (.xori rd rs (-1#64)) s = execInstr (.not rd rs) s := by
  have hneg1 : (-1#64 : Word) = BitVec.allOnes 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  simp only [execInstr, hneg1, BitVec.xor_allOnes]

/-- **Theorem 3c (`bv64_xor_not_right`)**:
    In `BitVec 64`, `x ^^^ (~~~y) = ~~~(x ^^^ y)`. -/
theorem bv64_xor_not_right (x y : Word) : x ^^^ (~~~y) = ~~~(x ^^^ y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- **Theorem 3d (`zbb_andn_fusion_sound`)**:
    Fusing `not t, rs2; and rd, rs1, t` into Zbb `andn rd, rs1, rs2` is sound
    whenever `t ≠ x0`, `t ≠ rs1`, and `t` is either `rd` or dead. -/
theorem zbb_andn_fusion_sound
    (rd rs1 rs2 t : Reg) (ht0 : t ≠ x0) (ht1 : t ≠ rs1)
    (live : Reg → Prop) (hdead : t = rd ∨ ¬ live t)
    (s : MachineState) :
    EquivOn live
      (execProg [.not t rs2, .and rd rs1 t] s)
      (execProg [.andn rd rs1 rs2] s) := by
  constructor
  · intro r hr
    simp only [execProg, execInstr]
    have hrs1 : readReg (writeReg s.regs t (~~~readReg s.regs rs2)) rs1 = readReg s.regs rs1 :=
      readReg_writeReg_ne s.regs t rs1 _ (Ne.symm ht1)
    have htval : readReg (writeReg s.regs t (~~~readReg s.regs rs2)) t = ~~~readReg s.regs rs2 :=
      readReg_writeReg_self s.regs t _ ht0
    rw [hrs1, htval]
    by_cases hrd : r = rd
    · subst hrd; simp only [readReg_writeReg_same]
    · rw [readReg_writeReg_ne _ rd r _ hrd, readReg_writeReg_ne _ rd r _ hrd]
      have hrt : r ≠ t := by
        intro hEq; subst hEq
        cases hdead with
        | inl htrd => exact hrd htrd
        | inr hnl => exact hnl hr
      exact readReg_writeReg_ne s.regs t r _ hrt
  · simp [execProg, execInstr]

/-- **Theorem 3e (`zbb_orn_fusion_sound`)**:
    Fusing `not t, rs2; or rd, rs1, t` into Zbb `orn rd, rs1, rs2` is sound
    whenever `t ≠ x0`, `t ≠ rs1`, and `t` is either `rd` or dead. -/
theorem zbb_orn_fusion_sound
    (rd rs1 rs2 t : Reg) (ht0 : t ≠ x0) (ht1 : t ≠ rs1)
    (live : Reg → Prop) (hdead : t = rd ∨ ¬ live t)
    (s : MachineState) :
    EquivOn live
      (execProg [.not t rs2, .or rd rs1 t] s)
      (execProg [.orn rd rs1 rs2] s) := by
  constructor
  · intro r hr
    simp only [execProg, execInstr]
    have hrs1 : readReg (writeReg s.regs t (~~~readReg s.regs rs2)) rs1 = readReg s.regs rs1 :=
      readReg_writeReg_ne s.regs t rs1 _ (Ne.symm ht1)
    have htval : readReg (writeReg s.regs t (~~~readReg s.regs rs2)) t = ~~~readReg s.regs rs2 :=
      readReg_writeReg_self s.regs t _ ht0
    rw [hrs1, htval]
    by_cases hrd : r = rd
    · subst hrd; simp only [readReg_writeReg_same]
    · rw [readReg_writeReg_ne _ rd r _ hrd, readReg_writeReg_ne _ rd r _ hrd]
      have hrt : r ≠ t := by
        intro hEq; subst hEq
        cases hdead with
        | inl htrd => exact hrd htrd
        | inr hnl => exact hnl hr
      exact readReg_writeReg_ne s.regs t r _ hrt
  · simp [execProg, execInstr]

/-- **Theorem 3f (`zbb_xnor_not_xor_fusion_sound`)**:
    Fusing `not t, rs2; xor rd, rs1, t` into Zbb `xnor rd, rs1, rs2` is sound
    whenever `t ≠ x0`, `t ≠ rs1`, and `t` is either `rd` or dead. -/
theorem zbb_xnor_not_xor_fusion_sound
    (rd rs1 rs2 t : Reg) (ht0 : t ≠ x0) (ht1 : t ≠ rs1)
    (live : Reg → Prop) (hdead : t = rd ∨ ¬ live t)
    (s : MachineState) :
    EquivOn live
      (execProg [.not t rs2, .xor rd rs1 t] s)
      (execProg [.xnor rd rs1 rs2] s) := by
  constructor
  · intro r hr
    simp only [execProg, execInstr]
    have hrs1 : readReg (writeReg s.regs t (~~~readReg s.regs rs2)) rs1 = readReg s.regs rs1 :=
      readReg_writeReg_ne s.regs t rs1 _ (Ne.symm ht1)
    have htval : readReg (writeReg s.regs t (~~~readReg s.regs rs2)) t = ~~~readReg s.regs rs2 :=
      readReg_writeReg_self s.regs t _ ht0
    rw [hrs1, htval, bv64_xor_not_right]
    by_cases hrd : r = rd
    · subst hrd; simp only [readReg_writeReg_same]
    · rw [readReg_writeReg_ne _ rd r _ hrd, readReg_writeReg_ne _ rd r _ hrd]
      have hrt : r ≠ t := by
        intro hEq; subst hEq
        cases hdead with
        | inl htrd => exact hrd htrd
        | inr hnl => exact hnl hr
      exact readReg_writeReg_ne s.regs t r _ hrt
  · simp [execProg, execInstr]

/-- **Theorem 3g (`zbb_xnor_xor_not_fusion_sound`)**:
    Fusing `xor t, rs1, rs2; not rd, t` into Zbb `xnor rd, rs1, rs2` is sound
    whenever `t ≠ x0` and `t` is either `rd` or dead. -/
theorem zbb_xnor_xor_not_fusion_sound
    (rd rs1 rs2 t : Reg) (ht0 : t ≠ x0)
    (live : Reg → Prop) (hdead : t = rd ∨ ¬ live t)
    (s : MachineState) :
    EquivOn live
      (execProg [.xor t rs1 rs2, .not rd t] s)
      (execProg [.xnor rd rs1 rs2] s) := by
  constructor
  · intro r hr
    simp only [execProg, execInstr]
    have htval :
        readReg (writeReg s.regs t (readReg s.regs rs1 ^^^ readReg s.regs rs2)) t =
        readReg s.regs rs1 ^^^ readReg s.regs rs2 :=
      readReg_writeReg_self s.regs t _ ht0
    rw [htval]
    by_cases hrd : r = rd
    · subst hrd; simp only [readReg_writeReg_same]
    · rw [readReg_writeReg_ne _ rd r _ hrd, readReg_writeReg_ne _ rd r _ hrd]
      have hrt : r ≠ t := by
        intro hEq; subst hEq
        cases hdead with
        | inl htrd => exact hrd htrd
        | inr hnl => exact hnl hr
      exact readReg_writeReg_ne s.regs t r _ hrt
  · simp [execProg, execInstr]

/-- Conditional branch terminators for RV64I branch fusion. -/
inductive BranchTerm where
  | bne  (rs1 rs2 : Reg) (target : Word)
  | beq  (rs1 rs2 : Reg) (target : Word)
  | blt  (rs1 rs2 : Reg) (target : Word)
  | bltu (rs1 rs2 : Reg) (target : Word)
  deriving DecidableEq, Repr

/-- Outcome of executing a straight-line prefix followed by a conditional branch terminator. -/
structure BranchOutcome where
  state  : MachineState
  taken  : Bool
  nextPc : Word

/-- Execute a conditional branch terminator with explicit fallthrough PC. -/
def execBranch (b : BranchTerm) (fallthrough : Word) (s : MachineState) : BranchOutcome :=
  let taken : Bool :=
    match b with
    | .bne  r1 r2 _ => decide (readReg s.regs r1 ≠ readReg s.regs r2)
    | .beq  r1 r2 _ => decide (readReg s.regs r1 = readReg s.regs r2)
    | .blt  r1 r2 _ => (readReg s.regs r1).slt (readReg s.regs r2)
    | .bltu r1 r2 _ => (readReg s.regs r1).ult (readReg s.regs r2)
  let target : Word :=
    match b with
    | .bne _ _ tgt | .beq _ _ tgt | .blt _ _ tgt | .bltu _ _ tgt => tgt
  { state := s, taken := taken, nextPc := if taken then target else fallthrough }

/-- Execute a basic block (straight-line prefix + branch terminator). -/
def execBlock (body : List Instr) (term : BranchTerm) (fallthrough : Word) (s : MachineState) :
    BranchOutcome :=
  execBranch term fallthrough (execProg body s)

/-- **Theorem 3h (`slt_bne_x0_blt_fusion_sound`)**:
    Fusing `slt t, rs1, rs2; bne t, x0, target` into `blt rs1, rs2, target` preserves
    the exact branch decision, next PC, memory, and all live registers whenever `t ≠ x0`
    and `t` is dead after the branch. -/
theorem slt_bne_x0_blt_fusion_sound
    (t rs1 rs2 : Reg) (target fallthrough : Word)
    (ht0 : t ≠ x0) (live : Reg → Prop) (hdead : ¬ live t)
    (s : MachineState) :
    let o1 := execBlock [.slt t rs1 rs2] (.bne t x0 target) fallthrough s
    let o2 := execBlock [] (.blt rs1 rs2 target) fallthrough s
    o1.taken = o2.taken ∧ o1.nextPc = o2.nextPc ∧ EquivOn live o1.state o2.state := by
  have h1ne0 : (1#64 : Word) ≠ 0#64 := by decide
  have htval :
      readReg (writeReg s.regs t (if (readReg s.regs rs1).slt (readReg s.regs rs2) then 1#64 else 0#64)) t =
      (if (readReg s.regs rs1).slt (readReg s.regs rs2) then 1#64 else 0#64) :=
    readReg_writeReg_self s.regs t _ ht0
  have htaken :
      decide (readReg (writeReg s.regs t
        (if (readReg s.regs rs1).slt (readReg s.regs rs2) then 1#64 else 0#64)) t ≠
        readReg (writeReg s.regs t
        (if (readReg s.regs rs1).slt (readReg s.regs rs2) then 1#64 else 0#64)) x0) =
      (readReg s.regs rs1).slt (readReg s.regs rs2) := by
    rw [htval, readReg_x0]
    cases (readReg s.regs rs1).slt (readReg s.regs rs2)
    · simp
    · simp [h1ne0]
  refine ⟨?_, ?_, ?_⟩
  · simp only [execBlock, execBranch, execProg, execInstr]
    exact htaken
  · exact congrArg (fun b => if b then target else fallthrough) htaken
  · constructor
    · intro r hr
      simp only [execBlock, execBranch, execProg, execInstr]
      have hrt : r ≠ t := fun hEq => hdead (hEq ▸ hr)
      exact readReg_writeReg_ne s.regs t r _ hrt
    · simp [execBlock, execBranch, execProg, execInstr]

/-- **Theorem 3i (`sltu_bne_x0_bltu_fusion_sound`)**:
    Unsigned counterpart: fusing `sltu t, rs1, rs2; bne t, x0, target` into `bltu rs1, rs2, target`
    preserves branch decision, next PC, memory, and all live registers when `t ≠ x0` and `t` is dead. -/
theorem sltu_bne_x0_bltu_fusion_sound
    (t rs1 rs2 : Reg) (target fallthrough : Word)
    (ht0 : t ≠ x0) (live : Reg → Prop) (hdead : ¬ live t)
    (s : MachineState) :
    let o1 := execBlock [.sltu t rs1 rs2] (.bne t x0 target) fallthrough s
    let o2 := execBlock [] (.bltu rs1 rs2 target) fallthrough s
    o1.taken = o2.taken ∧ o1.nextPc = o2.nextPc ∧ EquivOn live o1.state o2.state := by
  have h1ne0 : (1#64 : Word) ≠ 0#64 := by decide
  have htval :
      readReg (writeReg s.regs t (if (readReg s.regs rs1).ult (readReg s.regs rs2) then 1#64 else 0#64)) t =
      (if (readReg s.regs rs1).ult (readReg s.regs rs2) then 1#64 else 0#64) :=
    readReg_writeReg_self s.regs t _ ht0
  have htaken :
      decide (readReg (writeReg s.regs t
        (if (readReg s.regs rs1).ult (readReg s.regs rs2) then 1#64 else 0#64)) t ≠
        readReg (writeReg s.regs t
        (if (readReg s.regs rs1).ult (readReg s.regs rs2) then 1#64 else 0#64)) x0) =
      (readReg s.regs rs1).ult (readReg s.regs rs2) := by
    rw [htval, readReg_x0]
    cases (readReg s.regs rs1).ult (readReg s.regs rs2)
    · simp
    · simp [h1ne0]
  refine ⟨?_, ?_, ?_⟩
  · simp only [execBlock, execBranch, execProg, execInstr]
    exact htaken
  · exact congrArg (fun b => if b then target else fallthrough) htaken
  · constructor
    · intro r hr
      simp only [execBlock, execBranch, execProg, execInstr]
      have hrt : r ≠ t := fun hEq => hdead (hEq ▸ hr)
      exact readReg_writeReg_ne s.regs t r _ hrt
    · simp [execBlock, execBranch, execProg, execInstr]

/-! ============================================================================
    Part 4: `sd` + `ld` Same-Slot Forwarding Under Non-Aliasing Intervening Stores
    ============================================================================ -/

/-- Destination register written by an instruction (`none` for stores). -/
def instrWritesReg : Instr → Option Reg
  | .addi rd _ _     => some rd
  | .mv rd _         => some rd
  | .slli rd _ _     => some rd
  | .add rd _ _      => some rd
  | .sh1add rd _ _   => some rd
  | .sh2add rd _ _   => some rd
  | .sh3add rd _ _   => some rd
  | .not rd _        => some rd
  | .xori rd _ _     => some rd
  | .and rd _ _      => some rd
  | .or rd _ _       => some rd
  | .xor rd _ _      => some rd
  | .andn rd _ _     => some rd
  | .orn rd _ _      => some rd
  | .xnor rd _ _     => some rd
  | .slt rd _ _      => some rd
  | .sltu rd _ _     => some rd
  | .sd _ _ _        => none
  | .ld dst _ _      => some dst

/-- No instruction in `mid` writes register `r`. -/
def NoClobber (r : Reg) (mid : List Instr) : Prop :=
  ∀ i ∈ mid, instrWritesReg i ≠ some r

/-- Every intervening store executed during `mid` is non-overlapping with `[addr, addr + 8)`. -/
def NoAliasExec (addr : Word) : List Instr → MachineState → Prop
  | [], _ => True
  | i :: rest, s =>
      (match i with
       | .sd _ b off => NoOverlap64 addr (readReg s.regs b + off)
       | _ => True) ∧
      NoAliasExec addr rest (execInstr i s)

private theorem execInstr_preserves_reg_of_ne (i : Instr) (r : Reg) (s : MachineState)
    (h : instrWritesReg i ≠ some r) :
    readReg (execInstr i s).regs r = readReg s.regs r := by
  cases i with
  | sd _ _ _ => rfl
  | addi rd _ _ | mv rd _ | slli rd _ _ | add rd _ _ | sh1add rd _ _
  | sh2add rd _ _ | sh3add rd _ _ | not rd _ | xori rd _ _ | and rd _ _
  | or rd _ _ | xor rd _ _ | andn rd _ _ | orn rd _ _ | xnor rd _ _
  | slt rd _ _ | sltu rd _ _ | ld rd _ _ =>
      have hne : r ≠ rd := by
        intro hEq
        apply h
        simp [instrWritesReg, hEq]
      exact readReg_writeReg_ne s.regs rd r _ hne

private theorem execProg_preserves_reg_of_noClobber (mid : List Instr) (r : Reg) (s : MachineState)
    (h : NoClobber r mid) :
    readReg (execProg mid s).regs r = readReg s.regs r := by
  induction mid generalizing s with
  | nil => rfl
  | cons i rest ih =>
      have hi : instrWritesReg i ≠ some r := h i (List.Mem.head rest)
      have hrest : NoClobber r rest := fun j hj => h j (List.Mem.tail i hj)
      rw [execProg, ih (execInstr i s) hrest, execInstr_preserves_reg_of_ne i r s hi]

private theorem execInstr_preserves_load64 (i : Instr) (addr : Word) (s : MachineState)
    (h : match i with | .sd _ b off => NoOverlap64 addr (readReg s.regs b + off) | _ => True) :
    load64 (execInstr i s).mem addr = load64 s.mem addr := by
  cases i with
  | sd src base off =>
      exact load64_store64_disjoint s.mem addr (readReg s.regs base + off) (readReg s.regs src) h
  | addi _ _ _ | mv _ _ | slli _ _ _ | add _ _ _ | sh1add _ _ _
  | sh2add _ _ _ | sh3add _ _ _ | not _ _ | xori _ _ _ | and _ _ _
  | or _ _ _ | xor _ _ _ | andn _ _ _ | orn _ _ _ | xnor _ _ _
  | slt _ _ _ | sltu _ _ _ | ld _ _ _ =>
      rfl

private theorem execProg_preserves_load64_of_noAlias (mid : List Instr) (addr : Word) (s : MachineState)
    (h : NoAliasExec addr mid s) :
    load64 (execProg mid s).mem addr = load64 s.mem addr := by
  induction mid generalizing s with
  | nil => rfl
  | cons i rest ih =>
      rcases h with ⟨hi, hrest⟩
      rw [execProg, ih (execInstr i s) hrest, execInstr_preserves_load64 i addr s hi]

/-- **Theorem 4a (`sd_ld_forwarding_sound`)**:
    Forwarding `sd src, off(base); mid; ld dst, off(base)` to
    `sd src, off(base); mid; mv dst, src` preserves the exact final machine state
    (all 32 registers and full byte-addressed memory) whenever `mid` does not clobber
    `base` or `src` and no intervening store in `mid` aliases `[base + off, base + off + 8)`. -/
theorem sd_ld_forwarding_sound
    (src base dst : Reg) (off : Word) (mid : List Instr) (s : MachineState)
    (hBase : NoClobber base mid)
    (hSrc  : NoClobber src mid)
    (hNoAlias : NoAliasExec (readReg s.regs base + off) mid (execInstr (.sd src base off) s)) :
    execProg ([.sd src base off] ++ mid ++ [.ld dst base off]) s =
    execProg ([.sd src base off] ++ mid ++ [.mv dst src]) s := by
  rw [execProg_append, execProg_append, execProg_append, execProg_append]
  have hs1 : execProg [.sd src base off] s = execInstr (.sd src base off) s := rfl
  rw [hs1]
  have hBaseEq : readReg (execProg mid (execInstr (.sd src base off) s)).regs base = readReg s.regs base := by
    have h1 := execProg_preserves_reg_of_noClobber mid base (execInstr (.sd src base off) s) hBase
    simpa [execInstr] using h1
  have hSrcEq : readReg (execProg mid (execInstr (.sd src base off) s)).regs src = readReg s.regs src := by
    have h1 := execProg_preserves_reg_of_noClobber mid src (execInstr (.sd src base off) s) hSrc
    simpa [execInstr] using h1
  have hMemEq :
      load64 (execProg mid (execInstr (.sd src base off) s)).mem (readReg s.regs base + off) =
      readReg s.regs src := by
    have h1 := execProg_preserves_load64_of_noAlias mid (readReg s.regs base + off) (execInstr (.sd src base off) s) hNoAlias
    rw [h1]
    simp only [execInstr]
    exact load64_store64_same s.mem (readReg s.regs base + off) (readReg s.regs src)
  generalize execProg mid (execInstr (.sd src base off) s) = s2 at hBaseEq hSrcEq hMemEq ⊢
  simp only [execProg, execInstr, hBaseEq, hSrcEq, hMemEq]

/-- **Theorem 4b (`sd_ld_adjacent_forwarding_sound`)**:
    Adjacent same-slot `sd src, off(base); ld dst, off(base)` unconditionally forwards
    to `sd src, off(base); mv dst, src`. -/
theorem sd_ld_adjacent_forwarding_sound
    (src base dst : Reg) (off : Word) (s : MachineState) :
    execProg [.sd src base off, .ld dst base off] s =
    execProg [.sd src base off, .mv dst src] s := by
  exact sd_ld_forwarding_sound src base dst off [] s
    (fun _ h => nomatch h) (fun _ h => nomatch h) trivial

/-- **Theorem 4c (`sd_ld_same_reg_elision_sound`)**:
    Adjacent same-slot, same-register `sd src, off(base); ld src, off(base)` elides
    the redundant load completely to `sd src, off(base)`. -/
theorem sd_ld_same_reg_elision_sound
    (src base : Reg) (off : Word) (s : MachineState) :
    execProg [.sd src base off, .ld src base off] s =
    execProg [.sd src base off] s := by
  rw [sd_ld_adjacent_forwarding_sound]
  have h := mv_self_elision [.sd src base off] [] src s
  simpa using h

/-! ============================================================================
    Part 5: Explicit Fail-Closed Negative Controls (3 Counterexamples)
    ============================================================================ -/

/-- Zero-initialized base memory for concrete counterexamples. -/
def zeroMem : Mem := fun _ => 0#8

/-- **Negative Control 1 (`neg_sh2add_shift4_unsound`)**:
    Fusing `slli x3, x1, 4; add x4, x2, x3` into `sh2add x4, x1, x2` (shift `k = 4 ≠ 2`)
    is UNSOUND: with `x1 = 1`, `x2 = 0`, the original computes `16#64` while `sh2add`
    computes `4#64`. -/
theorem neg_sh2add_shift4_unsound :
    let rf0 : RegFile := fun r => if r = x1 then 1#64 else 0#64
    let s0 : MachineState := { regs := rf0, mem := zeroMem }
    let orig := execProg [.slli x3 x1 4, .add x4 x2 x3] s0
    let bad  := execProg [.sh2add x4 x1 x2] s0
    readReg orig.regs x4 = 16#64 ∧
    readReg bad.regs x4 = 4#64 ∧
    readReg orig.regs x4 ≠ readReg bad.regs x4 := by
  dsimp only
  have h1 : readReg (execProg [.slli x3 x1 4, .add x4 x2 x3]
      { regs := fun r => if r = x1 then 1#64 else 0#64, mem := zeroMem }).regs x4 = 16#64 := by
    simp [execProg, execInstr, readReg, writeReg, x0, x1, x2, x3, x4]
  have h2 : readReg (execProg [.sh2add x4 x1 x2]
      { regs := fun r => if r = x1 then 1#64 else 0#64, mem := zeroMem }).regs x4 = 4#64 := by
    simp [execProg, execInstr, readReg, writeReg, x0, x1, x2, x4]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  decide

/-- **Negative Control 2 (`neg_sh1add_live_temp_unsound`)**:
    Fusing `slli x3, x1, 1; add x4, x2, x3` into `sh1add x4, x1, x2` when intermediate
    register `x3` is LIVE after the sequence (`live := fun r => r = x3 ∨ r = x4`) is UNSOUND:
    although `x4` agrees (`17#64`), live register `x3` is `10#64` in the original versus
    `99#64` in the fused sequence! -/
theorem neg_sh1add_live_temp_unsound :
    let rf0 : RegFile := fun r =>
      if r = x1 then 5#64 else if r = x2 then 7#64 else if r = x3 then 99#64 else 0#64
    let s0 : MachineState := { regs := rf0, mem := zeroMem }
    let orig := execProg [.slli x3 x1 1, .add x4 x2 x3] s0
    let bad  := execProg [.sh1add x4 x1 x2] s0
    let live : Reg → Prop := fun r => r = x3 ∨ r = x4
    readReg orig.regs x4 = 17#64 ∧
    readReg bad.regs x4 = 17#64 ∧
    readReg orig.regs x3 = 10#64 ∧
    readReg bad.regs x3 = 99#64 ∧
    ¬ EquivOn live orig bad := by
  dsimp only
  have hx4o : readReg (execProg [.slli x3 x1 1, .add x4 x2 x3]
      { regs := fun r => if r = x1 then 5#64 else if r = x2 then 7#64 else if r = x3 then 99#64 else 0#64,
        mem := zeroMem }).regs x4 = 17#64 := by
    simp [execProg, execInstr, readReg, writeReg, x0, x1, x2, x3, x4]
  have hx4b : readReg (execProg [.sh1add x4 x1 x2]
      { regs := fun r => if r = x1 then 5#64 else if r = x2 then 7#64 else if r = x3 then 99#64 else 0#64,
        mem := zeroMem }).regs x4 = 17#64 := by
    simp [execProg, execInstr, readReg, writeReg, x0, x1, x2, x3, x4]
  have hx3o : readReg (execProg [.slli x3 x1 1, .add x4 x2 x3]
      { regs := fun r => if r = x1 then 5#64 else if r = x2 then 7#64 else if r = x3 then 99#64 else 0#64,
        mem := zeroMem }).regs x3 = 10#64 := by
    simp [execProg, execInstr, readReg, writeReg, x0, x1, x2, x3, x4]
  have hx3b : readReg (execProg [.sh1add x4 x1 x2]
      { regs := fun r => if r = x1 then 5#64 else if r = x2 then 7#64 else if r = x3 then 99#64 else 0#64,
        mem := zeroMem }).regs x3 = 99#64 := by
    simp [execProg, execInstr, readReg, writeReg, x0, x1, x2, x3, x4]
  refine ⟨hx4o, hx4b, hx3o, hx3b, ?_⟩
  intro hEq
  have hx3 := hEq.1 x3 (Or.inl rfl)
  rw [hx3o, hx3b] at hx3
  exact (by decide : (10#64 : Word) ≠ 99#64) hx3

/-- **Negative Control 3 (`neg_sd_ld_aliased_store_unsound`)**:
    Forwarding `sd x1, 0(x2); sd x3, 0(x2); ld x4, 0(x2)` to
    `sd x1, 0(x2); sd x3, 0(x2); mv x4, x1` across an aliased intervening store `sd x3, 0(x2)`
    is UNSOUND: the original loads `x3 = 0xAABBCCDDEEFF0011#64` into `x4`, whereas
    unsound forwarding copies stale `x1 = 0x1122334455667788#64` into `x4`. -/
theorem neg_sd_ld_aliased_store_unsound :
    let v1 : Word := 0x1122334455667788#64
    let v3 : Word := 0xAABBCCDDEEFF0011#64
    let rf0 : RegFile := fun r =>
      if r = x1 then v1 else if r = x2 then 0x1000#64 else if r = x3 then v3 else 0#64
    let s0 : MachineState := { regs := rf0, mem := zeroMem }
    let orig := execProg [.sd x1 x2 0#64, .sd x3 x2 0#64, .ld x4 x2 0#64] s0
    let bad  := execProg [.sd x1 x2 0#64, .sd x3 x2 0#64, .mv x4 x1] s0
    readReg orig.regs x4 = v3 ∧
    readReg bad.regs x4 = v1 ∧
    readReg orig.regs x4 ≠ readReg bad.regs x4 := by
  dsimp only
  have horig : readReg (execProg [.sd x1 x2 0#64, .sd x3 x2 0#64, .ld x4 x2 0#64]
      { regs := fun r => if r = x1 then 0x1122334455667788#64 else if r = x2 then 0x1000#64 else if r = x3 then 0xAABBCCDDEEFF0011#64 else 0#64,
        mem := zeroMem }).regs x4 = 0xAABBCCDDEEFF0011#64 := by
    simp only [execProg, execInstr, load64_store64_same]
    simp [readReg, writeReg, x0, x1, x2, x3, x4]
  have hbad : readReg (execProg [.sd x1 x2 0#64, .sd x3 x2 0#64, .mv x4 x1]
      { regs := fun r => if r = x1 then 0x1122334455667788#64 else if r = x2 then 0x1000#64 else if r = x3 then 0xAABBCCDDEEFF0011#64 else 0#64,
        mem := zeroMem }).regs x4 = 0x1122334455667788#64 := by
    simp [execProg, execInstr, readReg, writeReg, x0, x1, x2, x3, x4]
  refine ⟨horig, hbad, ?_⟩
  rw [horig, hbad]
  decide

/-! ============================================================================
    Section 6: Zero-Trust Axiom Guards (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.RiscvPeepholeSound.addi_zero_eq_mv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.addi_zero_eq_mv

/--
info: 'ZedVerify.RiscvPeepholeSound.addi_zero_self_noop' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.addi_zero_self_noop

/--
info: 'ZedVerify.RiscvPeepholeSound.addi_x0_noop' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.addi_x0_noop

/--
info: 'ZedVerify.RiscvPeepholeSound.mv_self_elision' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.mv_self_elision

/--
info: 'ZedVerify.RiscvPeepholeSound.addi_zero_self_elision' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.addi_zero_self_elision

/--
info: 'ZedVerify.RiscvPeepholeSound.zba_sh1add_fusion_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.zba_sh1add_fusion_sound

/--
info: 'ZedVerify.RiscvPeepholeSound.zba_sh2add_fusion_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.zba_sh2add_fusion_sound

/--
info: 'ZedVerify.RiscvPeepholeSound.zba_sh3add_fusion_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.zba_sh3add_fusion_sound

/--
info: 'ZedVerify.RiscvPeepholeSound.zba_shkadd_comm_fusion_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.zba_shkadd_comm_fusion_sound

/--
info: 'ZedVerify.RiscvPeepholeSound.bv64_xor_allOnes_eq_not' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.bv64_xor_allOnes_eq_not

/--
info: 'ZedVerify.RiscvPeepholeSound.xori_neg1_eq_not' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.xori_neg1_eq_not

/--
info: 'ZedVerify.RiscvPeepholeSound.bv64_xor_not_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.bv64_xor_not_right

/--
info: 'ZedVerify.RiscvPeepholeSound.zbb_andn_fusion_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.zbb_andn_fusion_sound

/--
info: 'ZedVerify.RiscvPeepholeSound.zbb_orn_fusion_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.zbb_orn_fusion_sound

/--
info: 'ZedVerify.RiscvPeepholeSound.zbb_xnor_not_xor_fusion_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.zbb_xnor_not_xor_fusion_sound

/--
info: 'ZedVerify.RiscvPeepholeSound.zbb_xnor_xor_not_fusion_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.zbb_xnor_xor_not_fusion_sound

/--
info: 'ZedVerify.RiscvPeepholeSound.slt_bne_x0_blt_fusion_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.slt_bne_x0_blt_fusion_sound

/--
info: 'ZedVerify.RiscvPeepholeSound.sltu_bne_x0_bltu_fusion_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.sltu_bne_x0_bltu_fusion_sound

/--
info: 'ZedVerify.RiscvPeepholeSound.load64_store64_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.load64_store64_same

/--
info: 'ZedVerify.RiscvPeepholeSound.load64_store64_disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.load64_store64_disjoint

/--
info: 'ZedVerify.RiscvPeepholeSound.sd_ld_forwarding_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.sd_ld_forwarding_sound

/--
info: 'ZedVerify.RiscvPeepholeSound.sd_ld_adjacent_forwarding_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.sd_ld_adjacent_forwarding_sound

/--
info: 'ZedVerify.RiscvPeepholeSound.sd_ld_same_reg_elision_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.sd_ld_same_reg_elision_sound

/--
info: 'ZedVerify.RiscvPeepholeSound.neg_sh2add_shift4_unsound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.neg_sh2add_shift4_unsound

/--
info: 'ZedVerify.RiscvPeepholeSound.neg_sh1add_live_temp_unsound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.neg_sh1add_live_temp_unsound

/--
info: 'ZedVerify.RiscvPeepholeSound.neg_sd_ld_aliased_store_unsound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RiscvPeepholeSound.neg_sd_ld_aliased_store_unsound

end ZedVerify.RiscvPeepholeSound
