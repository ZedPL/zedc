/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  AArch64 (ARMv8-A) Peephole Optimizations & ARMv8.4-DIT `@cryptosafe` Guards
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Arm64PeepholeMaddSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (no holes, no custom assumptions, no compiler shortcuts)
  covering four AArch64 machine-code peephole pillars plus 13 explicit fail-closed
  negative-control counterexample theorems:

    Part 1 — `mul+add -> madd` / `mul+sub -> msub` (with `@cryptosafe` & overflow-flag guards)
      - `mul_add_to_madd_sound`
      - `mul_add_comm_to_madd_sound`
      - `mul_sub_to_msub_sound`
      - `mul_adds_to_madd_dead_flags_sound`
      - `mul_subs_to_msub_dead_flags_sound`
      - `madd_xzr_eq_mul`
      - `msub_xzr_eq_mneg`
      - `madd_cryptosafe_dit_trace_preserved`
      - `guarded_madd_peephole_sound`

    Part 2 — Shifted-Operand Fusion (`lsl`/`lsr`/`asr` + ALU/Bitwise & Constant Multiply)
      - `shift_add_fusion_sound`
      - `shift_add_comm_fusion_sound`
      - `shift_sub_fusion_sound`
      - `shift_and_fusion_sound`
      - `shift_orr_fusion_sound`
      - `shift_eor_fusion_sound`
      - `shift_bic_fusion_sound`
      - `shift_orn_fusion_sound`
      - `shift_eon_fusion_sound`
      - `add_self_eq_lsl1_sound`
      - `mul_const3_add_lsl1_sound`
      - `mul_const5_add_lsl2_sound`
      - `mul_const9_add_lsl3_sound`

    Part 3 — `ldp` / `stp` Pair Coalescing (with ARMv8-A CONSTRAINED UNPREDICTABLE Guards)
      - `adjacent_slots_noOverlap64`
      - `load64_store64_same`
      - `load64_store64_disjoint`
      - `store64_comm_disjoint`
      - `str_pair_to_stp_sound`
      - `str_pair_rev_to_stp_sound`
      - `ldr_pair_to_ldp_sound`
      - `ldr_pair_rev_to_ldp_sound`
      - `stp_ldp_roundtrip_sound`
      - `pair_offset_guard_valid`

    Part 4 — `csel` / `cset` If-Conversion & ARMv8.4-DIT `@cryptosafe` Branchless Idioms
      - `evalCond_invertCond`
      - `cmpFlags_eq_iff`, `cmpFlags_lt_iff`, `cmpFlags_ge_iff`, `cmpFlags_gt_iff`, `cmpFlags_le_iff`
      - `diamond_if_convert_csel_sound`
      - `diamond_if_convert_csel_branchless_dit`
      - `csel_invert_cond_sound`
      - `triangle_if_convert_csel_sound`
      - `dual_dest_if_convert_csel_sound`
      - `diamond_bool_if_convert_cset_sound`
      - `cset_eq_csinc_xzr_invert`
      - `cset_invert_cond_xor_one`
      - `dit_min_cmp_csel_sound`
      - `dit_max_cmp_csel_sound`
      - `dit_abs_cmp_csneg_sound`
      - `dit_cond_inc_cmp_csinc_sound`

    Part 5 — Explicit Fail-Closed Negative-Control Counterexamples (13 theorems)
      - `neg_madd_live_flags_unsound`
      - `neg_madd_checked_overflow_unsound`
      - `neg_madd_live_temp_unsound`
      - `neg_madd_temp_aliases_ra_unsound`
      - `neg_msub_noncomm_unsound`
      - `neg_shift_sub_comm_unsound`
      - `neg_shift_alias_rn_unsound`
      - `neg_shift_lsr_vs_asr_unsound`
      - `neg_ldp_same_dest_unpredictable`
      - `neg_ldp_clobbered_base_unsound`
      - `neg_csel_trapping_arm_unsound`
      - `neg_csel_flag_clobber_unsound`
      - `neg_cset_uninverted_csinc_unsound`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Arm64PeepholeMaddSound.lean
-/

namespace ZedVerify.Arm64PeepholeMaddSound

/-! ============================================================================
    Section 0: AArch64 (ARMv8-A 64-bit) Machine Model (`BitVec 64` Semantics)
    ============================================================================ -/

/-- Architectural AArch64 integer register index (`0..30` = `x0..x30`, `31` = `xzr`). -/
abbrev Reg := Fin 32

/-- 64-bit machine word (`X` register width). -/
abbrev Word := BitVec 64

/-- 8-bit memory byte. -/
abbrev Byte := BitVec 8

/-- 6-bit AArch64 shift immediate (`imm6 ∈ 0..63`). -/
abbrev Shift6 := Fin 64

/-- Register file mapping architectural GPRs to 64-bit words. -/
abbrev RegFile := Reg → Word

/-- Byte-addressed 64-bit linear memory. -/
abbrev Mem := Word → Byte

/-- Concrete architectural registers for lemmas and counterexamples. -/
def x0  : Reg := ⟨0, by decide⟩
def x1  : Reg := ⟨1, by decide⟩
def x2  : Reg := ⟨2, by decide⟩
def x3  : Reg := ⟨3, by decide⟩
def x4  : Reg := ⟨4, by decide⟩
def x5  : Reg := ⟨5, by decide⟩
def x16 : Reg := ⟨16, by decide⟩
def x17 : Reg := ⟨17, by decide⟩
def x29 : Reg := ⟨29, by decide⟩
def x30 : Reg := ⟨30, by decide⟩
def xzr : Reg := ⟨31, by decide⟩

/-- Architectural GPR read: `xzr` (`31`) always reads as `0#64`. -/
def readReg (rf : RegFile) (r : Reg) : Word :=
  if r = xzr then 0#64 else rf r

/-- Architectural GPR write: writes to `xzr` (`31`) are discarded. -/
def writeReg (rf : RegFile) (r : Reg) (v : Word) : RegFile :=
  if r = xzr then rf else fun r' => if r' = r then v else rf r'

theorem readReg_xzr (rf : RegFile) : readReg rf xzr = 0#64 := by
  simp [readReg]

theorem writeReg_xzr (rf : RegFile) (v : Word) : writeReg rf xzr v = rf := by
  simp [writeReg]

theorem readReg_writeReg_self (rf : RegFile) (r : Reg) (v : Word) (h : r ≠ xzr) :
    readReg (writeReg rf r v) r = v := by
  simp [readReg, writeReg, h]

theorem readReg_writeReg_ne (rf : RegFile) (r r' : Reg) (v : Word) (h : r' ≠ r) :
    readReg (writeReg rf r v) r' = readReg rf r' := by
  by_cases hx : r = xzr
  · simp [writeReg, hx]
  · by_cases hx' : r' = xzr
    · simp [readReg, hx']
    · simp [readReg, writeReg, hx, hx', h]

theorem readReg_writeReg_same (rf : RegFile) (r : Reg) (v : Word) :
    readReg (writeReg rf r v) r = if r = xzr then 0#64 else v := by
  by_cases hx : r = xzr
  · subst hx; simp [readReg]
  · simp [readReg, writeReg, hx]

theorem writeReg_readReg_self (rf : RegFile) (r : Reg) :
    writeReg rf r (readReg rf r) = rf := by
  by_cases hx : r = xzr
  · subst hx; simp [writeReg]
  · funext r'
    simp only [writeReg, readReg, hx, ↓reduceIte]
    split
    · rename_i h; subst h; rfl
    · rfl

theorem writeReg_overwrite (rf : RegFile) (r : Reg) (v1 v2 : Word) :
    writeReg (writeReg rf r v1) r v2 = writeReg rf r v2 := by
  by_cases hx : r = xzr
  · simp [writeReg, hx]
  · funext r'
    simp only [writeReg, hx, ↓reduceIte]
    by_cases hr : r' = r <;> simp [hr]

theorem writeReg_comm (rf : RegFile) (r1 r2 : Reg) (v1 v2 : Word) (hne : r1 ≠ r2) :
    writeReg (writeReg rf r1 v1) r2 v2 = writeReg (writeReg rf r2 v2) r1 v1 := by
  by_cases h1 : r1 = xzr
  · simp [writeReg, h1]
  · by_cases h2 : r2 = xzr
    · simp [writeReg, h2]
    · funext r'
      simp only [writeReg, h1, h2, ↓reduceIte]
      by_cases e1 : r' = r1
      · subst e1
        simp [hne]
      · by_cases e2 : r' = r2
        · subst e2
          simp [Ne.symm hne]
        · simp [e1, e2]

/-- AArch64 PSTATE condition flags (`NZCV`). -/
structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- Default zeroed PSTATE flags. -/
def zeroFlags : Flags := ⟨false, false, false, false⟩

/-- AArch64 4-bit condition codes (`EQ..LE`). -/
inductive Cond where
  | eq | ne | cs | cc | mi | pl | vs | vc | hi | ls | ge | lt | gt | le
  deriving DecidableEq, Repr

/-- ARMv8-A `ConditionHolds` predicate on PSTATE `NZCV`. -/
def evalCond (c : Cond) (f : Flags) : Bool :=
  match c with
  | .eq => f.z
  | .ne => !f.z
  | .cs => f.c
  | .cc => !f.c
  | .mi => f.n
  | .pl => !f.n
  | .vs => f.v
  | .vc => !f.v
  | .hi => f.c && !f.z
  | .ls => !f.c || f.z
  | .ge => f.n == f.v
  | .lt => f.n != f.v
  | .gt => !f.z && (f.n == f.v)
  | .le => f.z || (f.n != f.v)

/-- ARMv8-A architectural condition-code inversion (flipping LSB of 4-bit encoding). -/
def invertCond (c : Cond) : Cond :=
  match c with
  | .eq => .ne
  | .ne => .eq
  | .cs => .cc
  | .cc => .cs
  | .mi => .pl
  | .pl => .mi
  | .vs => .vc
  | .vc => .vs
  | .hi => .ls
  | .ls => .hi
  | .ge => .lt
  | .lt => .ge
  | .gt => .le
  | .le => .gt

theorem evalCond_invertCond (c : Cond) (f : Flags) :
    evalCond (invertCond c) f = !evalCond c f := by
  cases c <;> cases f <;> simp [evalCond, invertCond] <;>
    rename_i n z cv v <;> cases n <;> cases z <;> cases cv <;> cases v <;> rfl

theorem invertCond_involutive (c : Cond) : invertCond (invertCond c) = c := by
  cases c <;> rfl

/-- Exact 64-bit AArch64 `ADDS` NZCV flag computation (`a + b`). -/
def addFlags (a b : Word) : Flags :=
  let r := a + b
  let sa := a.msb
  let sb := b.msb
  let sr := r.msb
  { n := sr
    z := decide (r = 0#64)
    c := decide (a.toNat + b.toNat ≥ 2 ^ 64)
    v := (sa == sb) && (sr != sa) }

/-- Exact 64-bit AArch64 `SUBS` / `CMP` NZCV flag computation (`a - b = a + ~b + 1`). -/
def subFlags (a b : Word) : Flags :=
  let r := a - b
  let sa := a.msb
  let sb := b.msb
  let sr := r.msb
  { n := sr
    z := decide (r = 0#64)
    c := decide (a.toNat ≥ b.toNat)
    v := (sa != sb) && (sr != sa) }

/-- Exact signed 64-bit multiplication overflow predicate (`a.toInt * b.toInt` outside `[-2^63, 2^63-1]`). -/
def mulSignedOverflows (a b : Word) : Bool :=
  let prod : Int := a.toInt * b.toInt
  decide (prod < -(2 ^ 63 : Int) ∨ prod ≥ (2 ^ 63 : Int))

/-- Exact signed 64-bit addition overflow predicate. -/
def addSignedOverflows (a b : Word) : Bool :=
  (addFlags a b).v

/-- Exact signed 64-bit subtraction overflow predicate. -/
def subSignedOverflows (a b : Word) : Bool :=
  (subFlags a b).v

/-- AArch64 shifted-register shift kind (`LSL`, `LSR`, `ASR`). -/
inductive ShiftKind where
  | lsl
  | lsr
  | asr
  deriving DecidableEq, Repr

/-- Exact 64-bit AArch64 shifted-register evaluation. -/
def applyShift (sk : ShiftKind) (x : Word) (k : Shift6) : Word :=
  match sk with
  | .lsl => x <<< k.val
  | .lsr => x >>> k.val
  | .asr => x.sshiftRight k.val

/-- Base register for AArch64 load/store addressing (`SP` or GPR `x0..x30`). -/
inductive BaseReg where
  | sp
  | gpr (r : Reg)
  deriving DecidableEq, Repr

/-- Single-byte store to byte-addressed memory. -/
def writeByte (m : Mem) (addr : Word) (b : Byte) : Mem :=
  fun a => if a = addr then b else m a

/-- Little-endian 64-bit doubleword store (`STR`) writing 8 consecutive bytes. -/
def store64 (m : Mem) (addr : Word) (v : Word) : Mem :=
  let m0 := writeByte m  (addr + 0#64) (v.extractLsb' 0  8)
  let m1 := writeByte m0 (addr + 1#64) (v.extractLsb' 8  8)
  let m2 := writeByte m1 (addr + 2#64) (v.extractLsb' 16 8)
  let m3 := writeByte m2 (addr + 3#64) (v.extractLsb' 24 8)
  let m4 := writeByte m3 (addr + 4#64) (v.extractLsb' 32 8)
  let m5 := writeByte m4 (addr + 5#64) (v.extractLsb' 40 8)
  let m6 := writeByte m5 (addr + 6#64) (v.extractLsb' 48 8)
  writeByte m6 (addr + 7#64) (v.extractLsb' 56 8)

/-- Little-endian 64-bit doubleword load (`LDR`) reading 8 consecutive bytes. -/
def load64 (m : Mem) (addr : Word) : Word :=
  m (addr + 7#64) ++ m (addr + 6#64) ++ m (addr + 5#64) ++ m (addr + 4#64) ++
  m (addr + 3#64) ++ m (addr + 2#64) ++ m (addr + 1#64) ++ m (addr + 0#64)

/-- Non-overlapping 8-byte memory slots `[a1, a1+8)` and `[a2, a2+8)` modulo `2^64`. -/
def NoOverlap64 (a1 a2 : Word) : Prop :=
  ∀ i j : Fin 8, a1 + BitVec.ofNat 64 i.val ≠ a2 + BitVec.ofNat 64 j.val

private theorem bv64_add_offset_ne (addr : Word) {i j : Nat}
    (hi : i < 16) (hj : j < 16) (hne : i ≠ j) :
    addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := by
  intro h
  have hval := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hval
  have ha : addr.toNat < 2 ^ 64 := addr.isLt
  have hmi : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  have hmj : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
  rw [hmi, hmj] at hval
  omega

/-- Adjacent 8-byte slots `[addr, addr+8)` and `[addr+8, addr+16)` never overlap modulo `2^64`. -/
theorem adjacent_slots_noOverlap64 (addr : Word) : NoOverlap64 addr (addr + 8#64) := by
  intro i j h
  have h1 : addr + 8#64 + BitVec.ofNat 64 j.val = addr + BitVec.ofNat 64 (8 + j.val) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have ha : addr.toNat < 2 ^ 64 := addr.isLt
    have hj : j.val < 8 := j.isLt
    have h8 : (8 : Nat) % 2 ^ 64 = 8 := by decide
    have hjm : j.val % 2 ^ 64 = j.val := Nat.mod_eq_of_lt (by omega)
    have h8j : (8 + j.val) % 2 ^ 64 = 8 + j.val := Nat.mod_eq_of_lt (by omega)
    rw [h8, hjm, h8j]
    omega
  rw [h1] at h
  exact bv64_add_offset_ne addr (by omega) (by omega) (by omega) h

private theorem store64_read_byte (m : Mem) (addr v : Word) (k : Fin 8) :
    store64 m addr v (addr + BitVec.ofNat 64 k.val) = v.extractLsb' (8 * k.val) 8 := by
  rcases k with ⟨k, hk⟩
  have hne : ∀ {a b : Nat}, a < 8 → b < 8 → a ≠ b →
      addr + BitVec.ofNat 64 a ≠ addr + BitVec.ofNat 64 b :=
    fun ha hb hab => bv64_add_offset_ne addr (by omega) (by omega) hab
  have h01 := hne (a := 0) (b := 1) (by omega) (by omega) (by omega)
  have h02 := hne (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have h03 := hne (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have h04 := hne (a := 0) (b := 4) (by omega) (by omega) (by omega)
  have h05 := hne (a := 0) (b := 5) (by omega) (by omega) (by omega)
  have h06 := hne (a := 0) (b := 6) (by omega) (by omega) (by omega)
  have h07 := hne (a := 0) (b := 7) (by omega) (by omega) (by omega)
  have h12 := hne (a := 1) (b := 2) (by omega) (by omega) (by omega)
  have h13 := hne (a := 1) (b := 3) (by omega) (by omega) (by omega)
  have h14 := hne (a := 1) (b := 4) (by omega) (by omega) (by omega)
  have h15 := hne (a := 1) (b := 5) (by omega) (by omega) (by omega)
  have h16 := hne (a := 1) (b := 6) (by omega) (by omega) (by omega)
  have h17 := hne (a := 1) (b := 7) (by omega) (by omega) (by omega)
  have h23 := hne (a := 2) (b := 3) (by omega) (by omega) (by omega)
  have h24 := hne (a := 2) (b := 4) (by omega) (by omega) (by omega)
  have h25 := hne (a := 2) (b := 5) (by omega) (by omega) (by omega)
  have h26 := hne (a := 2) (b := 6) (by omega) (by omega) (by omega)
  have h27 := hne (a := 2) (b := 7) (by omega) (by omega) (by omega)
  have h34 := hne (a := 3) (b := 4) (by omega) (by omega) (by omega)
  have h35 := hne (a := 3) (b := 5) (by omega) (by omega) (by omega)
  have h36 := hne (a := 3) (b := 6) (by omega) (by omega) (by omega)
  have h37 := hne (a := 3) (b := 7) (by omega) (by omega) (by omega)
  have h45 := hne (a := 4) (b := 5) (by omega) (by omega) (by omega)
  have h46 := hne (a := 4) (b := 6) (by omega) (by omega) (by omega)
  have h47 := hne (a := 4) (b := 7) (by omega) (by omega) (by omega)
  have h56 := hne (a := 5) (b := 6) (by omega) (by omega) (by omega)
  have h57 := hne (a := 5) (b := 7) (by omega) (by omega) (by omega)
  have h67 := hne (a := 6) (b := 7) (by omega) (by omega) (by omega)
  match k with
  | 0 => simp only [store64, writeByte, h01, h02, h03, h04, h05, h06, h07, ↓reduceIte]
  | 1 => simp only [store64, writeByte, h12, h13, h14, h15, h16, h17, ↓reduceIte]
  | 2 => simp only [store64, writeByte, h23, h24, h25, h26, h27, ↓reduceIte]
  | 3 => simp only [store64, writeByte, h34, h35, h36, h37, ↓reduceIte]
  | 4 => simp only [store64, writeByte, h45, h46, h47, ↓reduceIte]
  | 5 => simp only [store64, writeByte, h56, h57, ↓reduceIte]
  | 6 => simp only [store64, writeByte, h67, ↓reduceIte]
  | 7 => simp only [store64, writeByte, ↓reduceIte]

private theorem store64_read_other (m : Mem) (addr v a : Word)
    (h : ∀ k : Fin 8, a ≠ addr + BitVec.ofNat 64 k.val) :
    store64 m addr v a = m a := by
  have h0 : a ≠ addr + 0#64 := h ⟨0, by decide⟩
  have h1 : a ≠ addr + 1#64 := h ⟨1, by decide⟩
  have h2 : a ≠ addr + 2#64 := h ⟨2, by decide⟩
  have h3 : a ≠ addr + 3#64 := h ⟨3, by decide⟩
  have h4 : a ≠ addr + 4#64 := h ⟨4, by decide⟩
  have h5 : a ≠ addr + 5#64 := h ⟨5, by decide⟩
  have h6 : a ≠ addr + 6#64 := h ⟨6, by decide⟩
  have h7 : a ≠ addr + 7#64 := h ⟨7, by decide⟩
  simp only [store64, writeByte, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

private theorem reassemble_bv64 (v : Word) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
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

/-- Loading 64 bits from the exact address just stored returns the stored 64-bit word. -/
theorem load64_store64_same (m : Mem) (addr v : Word) :
    load64 (store64 m addr v) addr = v := by
  unfold load64
  rw [store64_read_byte m addr v ⟨7, by decide⟩,
      store64_read_byte m addr v ⟨6, by decide⟩,
      store64_read_byte m addr v ⟨5, by decide⟩,
      store64_read_byte m addr v ⟨4, by decide⟩,
      store64_read_byte m addr v ⟨3, by decide⟩,
      store64_read_byte m addr v ⟨2, by decide⟩,
      store64_read_byte m addr v ⟨1, by decide⟩,
      store64_read_byte m addr v ⟨0, by decide⟩]
  exact reassemble_bv64 v

/-- Loading 64 bits from a non-overlapping slot is unaffected by a store to another slot. -/
theorem load64_store64_disjoint (m : Mem) (a1 a2 v : Word) (h : NoOverlap64 a1 a2) :
    load64 (store64 m a2 v) a1 = load64 m a1 := by
  unfold load64
  have hr : ∀ i : Fin 8, store64 m a2 v (a1 + BitVec.ofNat 64 i.val) = m (a1 + BitVec.ofNat 64 i.val) :=
    fun i => store64_read_other m a2 v (a1 + BitVec.ofNat 64 i.val) (fun j => h i j)
  rw [hr ⟨7, by decide⟩, hr ⟨6, by decide⟩, hr ⟨5, by decide⟩, hr ⟨4, by decide⟩,
      hr ⟨3, by decide⟩, hr ⟨2, by decide⟩, hr ⟨1, by decide⟩, hr ⟨0, by decide⟩]

/-- Stores to non-overlapping 8-byte slots commute on the entire byte-addressed memory. -/
theorem store64_comm_disjoint (m : Mem) (a1 a2 v1 v2 : Word) (h : NoOverlap64 a1 a2) :
    store64 (store64 m a1 v1) a2 v2 = store64 (store64 m a2 v2) a1 v1 := by
  funext a
  by_cases h1 : ∃ i : Fin 8, a = a1 + BitVec.ofNat 64 i.val
  · rcases h1 with ⟨i, rfl⟩
    have hnot2 : ∀ j : Fin 8, a1 + BitVec.ofNat 64 i.val ≠ a2 + BitVec.ofNat 64 j.val :=
      fun j => h i j
    rw [store64_read_other _ a2 v2 _ hnot2, store64_read_byte, store64_read_byte]
  · have hnot1 : ∀ i : Fin 8, a ≠ a1 + BitVec.ofNat 64 i.val := fun i hi => h1 ⟨i, hi⟩
    by_cases h2 : ∃ j : Fin 8, a = a2 + BitVec.ofNat 64 j.val
    · rcases h2 with ⟨j, rfl⟩
      rw [store64_read_byte, store64_read_other _ a1 v1 _ hnot1, store64_read_byte]
    · have hnot2 : ∀ j : Fin 8, a ≠ a2 + BitVec.ofNat 64 j.val := fun j hj => h2 ⟨j, hj⟩
      rw [store64_read_other _ a2 v2 _ hnot2, store64_read_other _ a1 v1 _ hnot1,
          store64_read_other _ a1 v1 _ hnot1, store64_read_other _ a2 v2 _ hnot2]

/-- Architectural trap / exception reasons modeled for fail-closed verification. -/
inductive TrapReason where
  | overflowTrap
  | unpredictablePair
  | divByZeroTrap
  deriving DecidableEq, Repr

/-- Constant-time (ARMv8.4-DIT) observable branch trace. -/
inductive BranchTrace where
  | branchless
  | branched (taken : Bool)
  deriving DecidableEq, Repr

/-- Full AArch64 architectural state. -/
structure MachineState where
  regs  : RegFile
  sp    : Word
  flags : Flags
  mem   : Mem
  trace : BranchTrace

/-- Execution result: either a normal architectural state or an architectural trap. -/
inductive ExecResult where
  | ok (st : MachineState)
  | trapped (reason : TrapReason)

/-- Read a load/store base address (`SP` or GPR `rn`). -/
def readBase (st : MachineState) (b : BaseReg) : Word :=
  match b with
  | .sp    => st.sp
  | .gpr r => readReg st.regs r

/-- Sign-extend an `Int` offset to a 64-bit two's-complement `BitVec 64`. -/
def offToWord (off : Int) : Word :=
  BitVec.ofInt 64 off

/-- AArch64 `LDP`/`STP` signed 7-bit scaled immediate offset legality (`[-512, 504]`, 8-byte aligned). -/
def validPairOffset (off : Int) : Bool :=
  decide (-512 ≤ off ∧ off ≤ 504 ∧ off % 8 = 0)

/-- AArch64 instruction subset covering all 4 peephole optimization pillars. -/
inductive A64Inst where
  | mul        (rd rn rm : Reg)
  | mulChecked (rd rn rm : Reg)
  | add        (rd rn rm : Reg)
  | adds       (rd rn rm : Reg)
  | addChecked (rd rn rm : Reg)
  | sub        (rd rn rm : Reg)
  | subs       (rd rn rm : Reg)
  | subChecked (rd rn rm : Reg)
  | madd       (rd rn rm ra : Reg)
  | msub       (rd rn rm ra : Reg)
  | shift      (sk : ShiftKind) (rd rm : Reg) (k : Shift6)
  | addShifted (rd rn rm : Reg) (sk : ShiftKind) (k : Shift6)
  | subShifted (rd rn rm : Reg) (sk : ShiftKind) (k : Shift6)
  | andReg     (rd rn rm : Reg)
  | orrReg     (rd rn rm : Reg)
  | eorReg     (rd rn rm : Reg)
  | mvnReg     (rd rm : Reg)
  | andShifted (rd rn rm : Reg) (sk : ShiftKind) (k : Shift6)
  | orrShifted (rd rn rm : Reg) (sk : ShiftKind) (k : Shift6)
  | eorShifted (rd rn rm : Reg) (sk : ShiftKind) (k : Shift6)
  | bicShifted (rd rn rm : Reg) (sk : ShiftKind) (k : Shift6)
  | ornShifted (rd rn rm : Reg) (sk : ShiftKind) (k : Shift6)
  | eonShifted (rd rn rm : Reg) (sk : ShiftKind) (k : Shift6)
  | strOff     (rt : Reg) (base : BaseReg) (off : Int)
  | ldrOff     (rt : Reg) (base : BaseReg) (off : Int)
  | stpOff     (rt1 rt2 : Reg) (base : BaseReg) (off : Int)
  | ldpOff     (rt1 rt2 : Reg) (base : BaseReg) (off : Int)
  | cmp        (rn rm : Reg)
  | cmpZero    (rn : Reg)
  | csel       (rd rn rm : Reg) (c : Cond)
  | cset       (rd : Reg) (c : Cond)
  | csinc      (rd rn rm : Reg) (c : Cond)
  | csneg      (rd rn rm : Reg) (c : Cond)
  | wipe       (r : Reg)
  deriving DecidableEq, Repr

/-- Exact single-instruction AArch64 small-step semantics. -/
def stepInst (st : MachineState) (ins : A64Inst) : ExecResult :=
  match ins with
  | .mul rd rn rm =>
      let v := readReg st.regs rn * readReg st.regs rm
      .ok { st with regs := writeReg st.regs rd v }
  | .mulChecked rd rn rm =>
      let a := readReg st.regs rn
      let b := readReg st.regs rm
      if mulSignedOverflows a b then .trapped .overflowTrap
      else .ok { st with regs := writeReg st.regs rd (a * b) }
  | .add rd rn rm =>
      let v := readReg st.regs rn + readReg st.regs rm
      .ok { st with regs := writeReg st.regs rd v }
  | .adds rd rn rm =>
      let a := readReg st.regs rn
      let b := readReg st.regs rm
      .ok { st with regs := writeReg st.regs rd (a + b), flags := addFlags a b }
  | .addChecked rd rn rm =>
      let a := readReg st.regs rn
      let b := readReg st.regs rm
      if addSignedOverflows a b then .trapped .overflowTrap
      else .ok { st with regs := writeReg st.regs rd (a + b), flags := addFlags a b }
  | .sub rd rn rm =>
      let v := readReg st.regs rn - readReg st.regs rm
      .ok { st with regs := writeReg st.regs rd v }
  | .subs rd rn rm =>
      let a := readReg st.regs rn
      let b := readReg st.regs rm
      .ok { st with regs := writeReg st.regs rd (a - b), flags := subFlags a b }
  | .subChecked rd rn rm =>
      let a := readReg st.regs rn
      let b := readReg st.regs rm
      if subSignedOverflows a b then .trapped .overflowTrap
      else .ok { st with regs := writeReg st.regs rd (a - b), flags := subFlags a b }
  | .madd rd rn rm ra =>
      let v := readReg st.regs ra + readReg st.regs rn * readReg st.regs rm
      .ok { st with regs := writeReg st.regs rd v }
  | .msub rd rn rm ra =>
      let v := readReg st.regs ra - readReg st.regs rn * readReg st.regs rm
      .ok { st with regs := writeReg st.regs rd v }
  | .shift sk rd rm k =>
      let v := applyShift sk (readReg st.regs rm) k
      .ok { st with regs := writeReg st.regs rd v }
  | .addShifted rd rn rm sk k =>
      let v := readReg st.regs rn + applyShift sk (readReg st.regs rm) k
      .ok { st with regs := writeReg st.regs rd v }
  | .subShifted rd rn rm sk k =>
      let v := readReg st.regs rn - applyShift sk (readReg st.regs rm) k
      .ok { st with regs := writeReg st.regs rd v }
  | .andReg rd rn rm =>
      let v := readReg st.regs rn &&& readReg st.regs rm
      .ok { st with regs := writeReg st.regs rd v }
  | .orrReg rd rn rm =>
      let v := readReg st.regs rn ||| readReg st.regs rm
      .ok { st with regs := writeReg st.regs rd v }
  | .eorReg rd rn rm =>
      let v := readReg st.regs rn ^^^ readReg st.regs rm
      .ok { st with regs := writeReg st.regs rd v }
  | .mvnReg rd rm =>
      let v := ~~~(readReg st.regs rm)
      .ok { st with regs := writeReg st.regs rd v }
  | .andShifted rd rn rm sk k =>
      let v := readReg st.regs rn &&& applyShift sk (readReg st.regs rm) k
      .ok { st with regs := writeReg st.regs rd v }
  | .orrShifted rd rn rm sk k =>
      let v := readReg st.regs rn ||| applyShift sk (readReg st.regs rm) k
      .ok { st with regs := writeReg st.regs rd v }
  | .eorShifted rd rn rm sk k =>
      let v := readReg st.regs rn ^^^ applyShift sk (readReg st.regs rm) k
      .ok { st with regs := writeReg st.regs rd v }
  | .bicShifted rd rn rm sk k =>
      let v := readReg st.regs rn &&& ~~~(applyShift sk (readReg st.regs rm) k)
      .ok { st with regs := writeReg st.regs rd v }
  | .ornShifted rd rn rm sk k =>
      let v := readReg st.regs rn ||| ~~~(applyShift sk (readReg st.regs rm) k)
      .ok { st with regs := writeReg st.regs rd v }
  | .eonShifted rd rn rm sk k =>
      let v := readReg st.regs rn ^^^ ~~~(applyShift sk (readReg st.regs rm) k)
      .ok { st with regs := writeReg st.regs rd v }
  | .strOff rt base off =>
      let addr := readBase st base + offToWord off
      .ok { st with mem := store64 st.mem addr (readReg st.regs rt) }
  | .ldrOff rt base off =>
      let addr := readBase st base + offToWord off
      .ok { st with regs := writeReg st.regs rt (load64 st.mem addr) }
  | .stpOff rt1 rt2 base off =>
      if !validPairOffset off then .trapped .unpredictablePair
      else
        let addr := readBase st base + offToWord off
        let m1 := store64 st.mem addr (readReg st.regs rt1)
        let m2 := store64 m1 (addr + 8#64) (readReg st.regs rt2)
        .ok { st with mem := m2 }
  | .ldpOff rt1 rt2 base off =>
      -- ARMv8-A C6.2.153: LDP with rt1 == rt2 is CONSTRAINED UNPREDICTABLE.
      if !validPairOffset off || rt1 = rt2 then .trapped .unpredictablePair
      else
        let addr := readBase st base + offToWord off
        let v1 := load64 st.mem addr
        let v2 := load64 st.mem (addr + 8#64)
        .ok { st with regs := writeReg (writeReg st.regs rt1 v1) rt2 v2 }
  | .cmp rn rm =>
      .ok { st with flags := subFlags (readReg st.regs rn) (readReg st.regs rm) }
  | .cmpZero rn =>
      .ok { st with flags := subFlags (readReg st.regs rn) 0#64 }
  | .csel rd rn rm c =>
      let v := if evalCond c st.flags then readReg st.regs rn else readReg st.regs rm
      .ok { st with regs := writeReg st.regs rd v }
  | .cset rd c =>
      let v := if evalCond c st.flags then 1#64 else 0#64
      .ok { st with regs := writeReg st.regs rd v }
  | .csinc rd rn rm c =>
      let v := if evalCond c st.flags then readReg st.regs rn else readReg st.regs rm + 1#64
      .ok { st with regs := writeReg st.regs rd v }
  | .csneg rd rn rm c =>
      let v := if evalCond c st.flags then readReg st.regs rn else -(readReg st.regs rm)
      .ok { st with regs := writeReg st.regs rd v }
  | .wipe r =>
      .ok { st with regs := writeReg st.regs r 0#64 }

/-- Execute a finite instruction sequence in small-step order, propagating traps. -/
def execProg (st : MachineState) : List A64Inst → ExecResult
  | [] => .ok st
  | i :: is =>
      match stepInst st i with
      | .ok st' => execProg st' is
      | .trapped reason => .trapped reason

/-- Observational equivalence of two machine states on live registers, optional live flags,
    stack pointer, full memory, and constant-time branch trace. -/
def StateEqOn (liveRegs : Reg → Bool) (flagsLive : Bool) (s1 s2 : MachineState) : Prop :=
  (∀ r, liveRegs r = true → readReg s1.regs r = readReg s2.regs r) ∧
  s1.sp = s2.sp ∧
  (flagsLive = true → s1.flags = s2.flags) ∧
  s1.mem = s2.mem ∧
  s1.trace = s2.trace

/-- Lift observational equivalence to `ExecResult` (traps must match identically). -/
def ResultEqOn (liveRegs : Reg → Bool) (flagsLive : Bool) (r1 r2 : ExecResult) : Prop :=
  match r1, r2 with
  | .ok s1, .ok s2 => StateEqOn liveRegs flagsLive s1 s2
  | .trapped t1, .trapped t2 => t1 = t2
  | _, _ => False

theorem StateEqOn_refl (liveRegs : Reg → Bool) (flagsLive : Bool) (s : MachineState) :
    StateEqOn liveRegs flagsLive s s :=
  ⟨fun _ _ => rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem ResultEqOn_refl (liveRegs : Reg → Bool) (flagsLive : Bool) (r : ExecResult) :
    ResultEqOn liveRegs flagsLive r r := by
  cases r with
  | ok s => exact StateEqOn_refl liveRegs flagsLive s
  | trapped _ => rfl

/-- Helper: `offToWord (off + 8) = offToWord off + 8#64` in `BitVec 64`. -/
theorem offToWord_add8 (off : Int) : offToWord (off + 8) = offToWord off + 8#64 := by
  unfold offToWord
  change BitVec.ofInt 64 (off + 8) = BitVec.ofInt 64 off + BitVec.ofInt 64 8
  rw [BitVec.ofInt_add]

/-! ============================================================================
    Part 1: `mul + add -> madd` and `mul + sub -> msub`
            (with `@cryptosafe` & Overflow-Flag Guards)
    ============================================================================ -/

/-- Guard policy for AArch64 `mul + add -> madd` and `mul + sub -> msub` fusion. -/
structure MaddGuard where
  isCryptoSafe    : Bool
  flagsLive       : Bool
  checkedOverflow : Bool
  hasWipeBarrier  : Bool
  deriving DecidableEq, Repr

/-- Exact soundness guard for fusing `mul t, rn, rm; add/sub rd, ra, t` into `madd/msub rd, rn, rm, ra`:
    - Must not be overflow-checked (`!checkedOverflow`, since `madd`/`msub` wraps mod `2^64` without trapping)
    - Must not cross an `@cryptosafe` `IR_WIPE` barrier on `t` (`!hasWipeBarrier`)
    - Must not discard live PSTATE `NZCV` flags when the original `add`/`sub` was flag-setting
    - Intermediate product register `t` must not alias `ra` (`t ≠ ra`) and must not be `xzr`
    - Intermediate product register `t` must be dead after `rd` (`liveRegs t = false ∨ t = rd`). -/
def maddFusionSafe (g : MaddGuard) (liveRegs : Reg → Bool) (setsFlags : Bool)
    (t rd ra : Reg) : Bool :=
  !g.checkedOverflow &&
  !g.hasWipeBarrier &&
  !(setsFlags && g.flagsLive) &&
  decide (t ≠ xzr) &&
  decide (t ≠ ra) &&
  (!liveRegs t || decide (t = rd))

private theorem two_step_reg_fusion_helper
    (st : MachineState) (liveRegs : Reg → Bool) (flagsLive : Bool)
    (t rd : Reg) (vt vout : Word) (fl1 : Flags)
    (hfl : flagsLive = true → fl1 = st.flags)
    (ht_dead : liveRegs t = false ∨ t = rd) :
    StateEqOn liveRegs flagsLive
      { st with regs := writeReg (writeReg st.regs t vt) rd vout, flags := fl1 }
      { st with regs := writeReg st.regs rd vout } := by
  refine ⟨?_, rfl, hfl, rfl, rfl⟩
  intro r hr
  by_cases hrd : r = rd
  · subst hrd
    rw [readReg_writeReg_same, readReg_writeReg_same]
  · rw [readReg_writeReg_ne _ rd r _ hrd, readReg_writeReg_ne _ rd r _ hrd]
    have hrt : r ≠ t := by
      intro heq
      subst heq
      rcases ht_dead with hd | hd
      · rw [hd] at hr; cases hr
      · exact hrd hd
    exact readReg_writeReg_ne st.regs t r _ hrt

/-- Theorem 1.1: `mul t, rn, rm; add rd, ra, t` is observationally equivalent to
    `madd rd, rn, rm, ra` on all live registers, NZCV flags, SP, memory, and branch trace. -/
theorem mul_add_to_madd_sound
    (st : MachineState) (liveRegs : Reg → Bool) (flagsLive : Bool)
    (t rd rn rm ra : Reg)
    (ht_nz : t ≠ xzr)
    (ht_ra : t ≠ ra)
    (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs flagsLive
      (execProg st [.mul t rn rm, .add rd ra t])
      (execProg st [.madd rd rn rm ra]) := by
  simp only [execProg, stepInst, ResultEqOn]
  have hra := readReg_writeReg_ne st.regs t ra (readReg st.regs rn * readReg st.regs rm) (Ne.symm ht_ra)
  have ht  := readReg_writeReg_self st.regs t (readReg st.regs rn * readReg st.regs rm) ht_nz
  rw [hra, ht]
  exact two_step_reg_fusion_helper st liveRegs flagsLive t rd _ _ st.flags (fun _ => rfl) ht_dead

/-- Theorem 1.2: Commutative `mul t, rn, rm; add rd, t, ra` -> `madd rd, rn, rm, ra`. -/
theorem mul_add_comm_to_madd_sound
    (st : MachineState) (liveRegs : Reg → Bool) (flagsLive : Bool)
    (t rd rn rm ra : Reg)
    (ht_nz : t ≠ xzr)
    (ht_ra : t ≠ ra)
    (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs flagsLive
      (execProg st [.mul t rn rm, .add rd t ra])
      (execProg st [.madd rd rn rm ra]) := by
  simp only [execProg, stepInst, ResultEqOn]
  have hra := readReg_writeReg_ne st.regs t ra (readReg st.regs rn * readReg st.regs rm) (Ne.symm ht_ra)
  have ht  := readReg_writeReg_self st.regs t (readReg st.regs rn * readReg st.regs rm) ht_nz
  rw [hra, ht, BitVec.add_comm]
  exact two_step_reg_fusion_helper st liveRegs flagsLive t rd _ _ st.flags (fun _ => rfl) ht_dead

/-- Theorem 1.3: `mul t, rn, rm; sub rd, ra, t` is observationally equivalent to
    `msub rd, rn, rm, ra`. -/
theorem mul_sub_to_msub_sound
    (st : MachineState) (liveRegs : Reg → Bool) (flagsLive : Bool)
    (t rd rn rm ra : Reg)
    (ht_nz : t ≠ xzr)
    (ht_ra : t ≠ ra)
    (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs flagsLive
      (execProg st [.mul t rn rm, .sub rd ra t])
      (execProg st [.msub rd rn rm ra]) := by
  simp only [execProg, stepInst, ResultEqOn]
  have hra := readReg_writeReg_ne st.regs t ra (readReg st.regs rn * readReg st.regs rm) (Ne.symm ht_ra)
  have ht  := readReg_writeReg_self st.regs t (readReg st.regs rn * readReg st.regs rm) ht_nz
  rw [hra, ht]
  exact two_step_reg_fusion_helper st liveRegs flagsLive t rd _ _ st.flags (fun _ => rfl) ht_dead

/-- Theorem 1.4: Flag-setting `mul t, rn, rm; adds rd, ra, t` -> `madd rd, rn, rm, ra` is sound
    ONLY when PSTATE `NZCV` flags are dead (`flagsLive = false`). -/
theorem mul_adds_to_madd_dead_flags_sound
    (st : MachineState) (liveRegs : Reg → Bool)
    (t rd rn rm ra : Reg)
    (ht_nz : t ≠ xzr)
    (ht_ra : t ≠ ra)
    (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs false
      (execProg st [.mul t rn rm, .adds rd ra t])
      (execProg st [.madd rd rn rm ra]) := by
  simp only [execProg, stepInst, ResultEqOn]
  have hra := readReg_writeReg_ne st.regs t ra (readReg st.regs rn * readReg st.regs rm) (Ne.symm ht_ra)
  have ht  := readReg_writeReg_self st.regs t (readReg st.regs rn * readReg st.regs rm) ht_nz
  rw [hra, ht]
  exact two_step_reg_fusion_helper st liveRegs false t rd _ _ _ (fun h => by cases h) ht_dead

/-- Theorem 1.5: Flag-setting `mul t, rn, rm; subs rd, ra, t` -> `msub rd, rn, rm, ra` is sound
    when PSTATE `NZCV` flags are dead (`flagsLive = false`). -/
theorem mul_subs_to_msub_dead_flags_sound
    (st : MachineState) (liveRegs : Reg → Bool)
    (t rd rn rm ra : Reg)
    (ht_nz : t ≠ xzr)
    (ht_ra : t ≠ ra)
    (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs false
      (execProg st [.mul t rn rm, .subs rd ra t])
      (execProg st [.msub rd rn rm ra]) := by
  simp only [execProg, stepInst, ResultEqOn]
  have hra := readReg_writeReg_ne st.regs t ra (readReg st.regs rn * readReg st.regs rm) (Ne.symm ht_ra)
  have ht  := readReg_writeReg_self st.regs t (readReg st.regs rn * readReg st.regs rm) ht_nz
  rw [hra, ht]
  exact two_step_reg_fusion_helper st liveRegs false t rd _ _ _ (fun h => by cases h) ht_dead

/-- Theorem 1.6: ARMv8-A architectural alias `MUL rd, rn, rm` ≡ `MADD rd, rn, rm, XZR`. -/
theorem madd_xzr_eq_mul (st : MachineState) (rd rn rm : Reg) :
    stepInst st (.madd rd rn rm xzr) = stepInst st (.mul rd rn rm) := by
  simp [stepInst, readReg_xzr]

/-- Theorem 1.7: ARMv8-A architectural alias `MNEG rd, rn, rm` (`MSUB rd, rn, rm, XZR`)
    computes `-(rn * rm)` modulo `2^64`. -/
theorem msub_xzr_eq_mneg (st : MachineState) (rd rn rm : Reg) (hrd : rd ≠ xzr) :
    match stepInst st (.msub rd rn rm xzr) with
    | .ok st' => readReg st'.regs rd = -(readReg st.regs rn * readReg st.regs rm)
    | .trapped _ => False := by
  simp [stepInst, readReg_xzr, readReg_writeReg_self, hrd]

/-- Theorem 1.8: Under `@cryptosafe` (ARMv8.4-DIT), `madd` and `msub` preserve branchless
    execution trace and never trap. -/
theorem madd_cryptosafe_dit_trace_preserved (st : MachineState) (rd rn rm ra : Reg)
    (htrace : st.trace = .branchless) :
    (match stepInst st (.madd rd rn rm ra) with
     | .ok st' => st'.trace = .branchless
     | .trapped _ => False) ∧
    (match stepInst st (.msub rd rn rm ra) with
     | .ok st' => st'.trace = .branchless
     | .trapped _ => False) := by
  simp [stepInst, htrace]

/-- Executable guarded peephole rewriter for `mul + add/adds -> madd` and `mul + sub/subs -> msub`. -/
def peepholeMaddPair (g : MaddGuard) (liveRegs : Reg → Bool)
    (i1 i2 : A64Inst) : List A64Inst :=
  match i1, i2 with
  | .mul t rn rm, .add rd ra t' =>
      if t' = t && maddFusionSafe g liveRegs false t rd ra then [.madd rd rn rm ra]
      else if ra = t && maddFusionSafe g liveRegs false t rd t' then [.madd rd rn rm t']
      else [i1, i2]
  | .mul t rn rm, .adds rd ra t' =>
      if t' = t && maddFusionSafe g liveRegs true t rd ra then [.madd rd rn rm ra]
      else [i1, i2]
  | .mul t rn rm, .sub rd ra t' =>
      if t' = t && maddFusionSafe g liveRegs false t rd ra then [.msub rd rn rm ra]
      else [i1, i2]
  | .mul t rn rm, .subs rd ra t' =>
      if t' = t && maddFusionSafe g liveRegs true t rd ra then [.msub rd rn rm ra]
      else [i1, i2]
  | _, _ => [i1, i2]

private theorem extract_madd_guard {g : MaddGuard} {liveRegs : Reg → Bool} {sf : Bool}
    {t rd ra : Reg} (h : maddFusionSafe g liveRegs sf t rd ra = true) :
    (sf = true → g.flagsLive = false) ∧ t ≠ xzr ∧ t ≠ ra ∧ (liveRegs t = false ∨ t = rd) := by
  unfold maddFusionSafe at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨_, _⟩, hfl⟩, hnz⟩, hra⟩, hdead⟩
  refine ⟨?_, hnz, hra, hdead⟩
  intro hsf
  rw [hsf] at hfl
  simpa using hfl

/-- Theorem 1.9: End-to-end soundness of the guarded `peepholeMaddPair` rewriter for all
    instruction pairs, guard settings (`@cryptosafe`, overflow flags, wipe barriers), and states. -/
theorem guarded_madd_peephole_sound (g : MaddGuard) (liveRegs : Reg → Bool)
    (st : MachineState) (i1 i2 : A64Inst) :
    ResultEqOn liveRegs g.flagsLive
      (execProg st [i1, i2])
      (execProg st (peepholeMaddPair g liveRegs i1 i2)) := by
  cases i1 <;> cases i2 <;> simp only [peepholeMaddPair]
  all_goals try exact ResultEqOn_refl liveRegs g.flagsLive _
  · -- mul + add
    rename_i t rn rm rd ra t'
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨ht', hg⟩
      subst ht'
      rcases extract_madd_guard hg with ⟨_, hnz, hra, hdead⟩
      exact mul_add_to_madd_sound st liveRegs g.flagsLive t' rd rn rm ra hnz hra hdead
    · split
      · rename_i h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        rcases h2 with ⟨hra', hg⟩
        subst hra'
        rcases extract_madd_guard hg with ⟨_, hnz, hra, hdead⟩
        exact mul_add_comm_to_madd_sound st liveRegs g.flagsLive ra rd rn rm t' hnz hra hdead
      · exact ResultEqOn_refl liveRegs g.flagsLive _
  · -- mul + adds
    rename_i t rn rm rd ra t'
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨ht', hg⟩
      subst ht'
      rcases extract_madd_guard hg with ⟨hfl, hnz, hra, hdead⟩
      have hfl0 : g.flagsLive = false := hfl rfl
      rw [hfl0]
      exact mul_adds_to_madd_dead_flags_sound st liveRegs t' rd rn rm ra hnz hra hdead
    · exact ResultEqOn_refl liveRegs g.flagsLive _
  · -- mul + sub
    rename_i t rn rm rd ra t'
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨ht', hg⟩
      subst ht'
      rcases extract_madd_guard hg with ⟨_, hnz, hra, hdead⟩
      exact mul_sub_to_msub_sound st liveRegs g.flagsLive t' rd rn rm ra hnz hra hdead
    · exact ResultEqOn_refl liveRegs g.flagsLive _
  · -- mul + subs
    rename_i t rn rm rd ra t'
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨ht', hg⟩
      subst ht'
      rcases extract_madd_guard hg with ⟨hfl, hnz, hra, hdead⟩
      have hfl0 : g.flagsLive = false := hfl rfl
      rw [hfl0]
      exact mul_subs_to_msub_dead_flags_sound st liveRegs t' rd rn rm ra hnz hra hdead
    · exact ResultEqOn_refl liveRegs g.flagsLive _

/-! ============================================================================
    Part 2: Shifted-Operand Fusion (`LSL`/`LSR`/`ASR` + ALU / Bitwise / Mul-Const)
    ============================================================================ -/

/-- Theorem 2.1: `shift sk t, rm, #k; add rd, rn, t` -> `add rd, rn, rm, sk #k`. -/
theorem shift_add_fusion_sound
    (st : MachineState) (liveRegs : Reg → Bool) (flagsLive : Bool)
    (sk : ShiftKind) (t rd rn rm : Reg) (k : Shift6)
    (ht_nz : t ≠ xzr) (ht_rn : t ≠ rn) (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs flagsLive
      (execProg st [.shift sk t rm k, .add rd rn t])
      (execProg st [.addShifted rd rn rm sk k]) := by
  simp only [execProg, stepInst, ResultEqOn]
  have hrn := readReg_writeReg_ne st.regs t rn (applyShift sk (readReg st.regs rm) k) (Ne.symm ht_rn)
  have ht  := readReg_writeReg_self st.regs t (applyShift sk (readReg st.regs rm) k) ht_nz
  rw [hrn, ht]
  exact two_step_reg_fusion_helper st liveRegs flagsLive t rd _ _ st.flags (fun _ => rfl) ht_dead

/-- Theorem 2.2: Commutative `shift sk t, rm, #k; add rd, t, rn` -> `add rd, rn, rm, sk #k`. -/
theorem shift_add_comm_fusion_sound
    (st : MachineState) (liveRegs : Reg → Bool) (flagsLive : Bool)
    (sk : ShiftKind) (t rd rn rm : Reg) (k : Shift6)
    (ht_nz : t ≠ xzr) (ht_rn : t ≠ rn) (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs flagsLive
      (execProg st [.shift sk t rm k, .add rd t rn])
      (execProg st [.addShifted rd rn rm sk k]) := by
  simp only [execProg, stepInst, ResultEqOn]
  have hrn := readReg_writeReg_ne st.regs t rn (applyShift sk (readReg st.regs rm) k) (Ne.symm ht_rn)
  have ht  := readReg_writeReg_self st.regs t (applyShift sk (readReg st.regs rm) k) ht_nz
  rw [hrn, ht, BitVec.add_comm]
  exact two_step_reg_fusion_helper st liveRegs flagsLive t rd _ _ st.flags (fun _ => rfl) ht_dead

/-- Theorem 2.3: `shift sk t, rm, #k; sub rd, rn, t` -> `sub rd, rn, rm, sk #k`. -/
theorem shift_sub_fusion_sound
    (st : MachineState) (liveRegs : Reg → Bool) (flagsLive : Bool)
    (sk : ShiftKind) (t rd rn rm : Reg) (k : Shift6)
    (ht_nz : t ≠ xzr) (ht_rn : t ≠ rn) (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs flagsLive
      (execProg st [.shift sk t rm k, .sub rd rn t])
      (execProg st [.subShifted rd rn rm sk k]) := by
  simp only [execProg, stepInst, ResultEqOn]
  have hrn := readReg_writeReg_ne st.regs t rn (applyShift sk (readReg st.regs rm) k) (Ne.symm ht_rn)
  have ht  := readReg_writeReg_self st.regs t (applyShift sk (readReg st.regs rm) k) ht_nz
  rw [hrn, ht]
  exact two_step_reg_fusion_helper st liveRegs flagsLive t rd _ _ st.flags (fun _ => rfl) ht_dead

/-- Theorem 2.4: `shift sk t, rm, #k; and rd, rn, t` -> `and rd, rn, rm, sk #k`. -/
theorem shift_and_fusion_sound
    (st : MachineState) (liveRegs : Reg → Bool) (flagsLive : Bool)
    (sk : ShiftKind) (t rd rn rm : Reg) (k : Shift6)
    (ht_nz : t ≠ xzr) (ht_rn : t ≠ rn) (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs flagsLive
      (execProg st [.shift sk t rm k, .andReg rd rn t])
      (execProg st [.andShifted rd rn rm sk k]) := by
  simp only [execProg, stepInst, ResultEqOn]
  have hrn := readReg_writeReg_ne st.regs t rn (applyShift sk (readReg st.regs rm) k) (Ne.symm ht_rn)
  have ht  := readReg_writeReg_self st.regs t (applyShift sk (readReg st.regs rm) k) ht_nz
  rw [hrn, ht]
  exact two_step_reg_fusion_helper st liveRegs flagsLive t rd _ _ st.flags (fun _ => rfl) ht_dead

/-- Theorem 2.5: `shift sk t, rm, #k; orr rd, rn, t` -> `orr rd, rn, rm, sk #k`. -/
theorem shift_orr_fusion_sound
    (st : MachineState) (liveRegs : Reg → Bool) (flagsLive : Bool)
    (sk : ShiftKind) (t rd rn rm : Reg) (k : Shift6)
    (ht_nz : t ≠ xzr) (ht_rn : t ≠ rn) (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs flagsLive
      (execProg st [.shift sk t rm k, .orrReg rd rn t])
      (execProg st [.orrShifted rd rn rm sk k]) := by
  simp only [execProg, stepInst, ResultEqOn]
  have hrn := readReg_writeReg_ne st.regs t rn (applyShift sk (readReg st.regs rm) k) (Ne.symm ht_rn)
  have ht  := readReg_writeReg_self st.regs t (applyShift sk (readReg st.regs rm) k) ht_nz
  rw [hrn, ht]
  exact two_step_reg_fusion_helper st liveRegs flagsLive t rd _ _ st.flags (fun _ => rfl) ht_dead

/-- Theorem 2.6: `shift sk t, rm, #k; eor rd, rn, t` -> `eor rd, rn, rm, sk #k`. -/
theorem shift_eor_fusion_sound
    (st : MachineState) (liveRegs : Reg → Bool) (flagsLive : Bool)
    (sk : ShiftKind) (t rd rn rm : Reg) (k : Shift6)
    (ht_nz : t ≠ xzr) (ht_rn : t ≠ rn) (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs flagsLive
      (execProg st [.shift sk t rm k, .eorReg rd rn t])
      (execProg st [.eorShifted rd rn rm sk k]) := by
  simp only [execProg, stepInst, ResultEqOn]
  have hrn := readReg_writeReg_ne st.regs t rn (applyShift sk (readReg st.regs rm) k) (Ne.symm ht_rn)
  have ht  := readReg_writeReg_self st.regs t (applyShift sk (readReg st.regs rm) k) ht_nz
  rw [hrn, ht]
  exact two_step_reg_fusion_helper st liveRegs flagsLive t rd _ _ st.flags (fun _ => rfl) ht_dead

/-- Theorem 2.7: Inverted-operand bitwise fusion (`mvn t, rm; and rd, rn, t` -> `bic rd, rn, rm, lsl #0`). -/
theorem shift_bic_fusion_sound
    (st : MachineState) (liveRegs : Reg → Bool) (flagsLive : Bool)
    (t rd rn rm : Reg)
    (ht_nz : t ≠ xzr) (ht_rn : t ≠ rn) (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs flagsLive
      (execProg st [.mvnReg t rm, .andReg rd rn t])
      (execProg st [.bicShifted rd rn rm .lsl ⟨0, by decide⟩]) := by
  simp only [execProg, stepInst, ResultEqOn, applyShift]
  have hrn := readReg_writeReg_ne st.regs t rn (~~~readReg st.regs rm) (Ne.symm ht_rn)
  have ht  := readReg_writeReg_self st.regs t (~~~readReg st.regs rm) ht_nz
  have hsh : readReg st.regs rm <<< 0 = readReg st.regs rm := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hrn, ht, hsh]
  exact two_step_reg_fusion_helper st liveRegs flagsLive t rd _ _ st.flags (fun _ => rfl) ht_dead

/-- Theorem 2.8: Inverted-operand `mvn t, rm; orr rd, rn, t` -> `orn rd, rn, rm, lsl #0`. -/
theorem shift_orn_fusion_sound
    (st : MachineState) (liveRegs : Reg → Bool) (flagsLive : Bool)
    (t rd rn rm : Reg)
    (ht_nz : t ≠ xzr) (ht_rn : t ≠ rn) (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs flagsLive
      (execProg st [.mvnReg t rm, .orrReg rd rn t])
      (execProg st [.ornShifted rd rn rm .lsl ⟨0, by decide⟩]) := by
  simp only [execProg, stepInst, ResultEqOn, applyShift]
  have hrn := readReg_writeReg_ne st.regs t rn (~~~readReg st.regs rm) (Ne.symm ht_rn)
  have ht  := readReg_writeReg_self st.regs t (~~~readReg st.regs rm) ht_nz
  have hsh : readReg st.regs rm <<< 0 = readReg st.regs rm := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hrn, ht, hsh]
  exact two_step_reg_fusion_helper st liveRegs flagsLive t rd _ _ st.flags (fun _ => rfl) ht_dead

/-- Theorem 2.9: Inverted-operand `mvn t, rm; eor rd, rn, t` -> `eon rd, rn, rm, lsl #0`. -/
theorem shift_eon_fusion_sound
    (st : MachineState) (liveRegs : Reg → Bool) (flagsLive : Bool)
    (t rd rn rm : Reg)
    (ht_nz : t ≠ xzr) (ht_rn : t ≠ rn) (ht_dead : liveRegs t = false ∨ t = rd) :
    ResultEqOn liveRegs flagsLive
      (execProg st [.mvnReg t rm, .eorReg rd rn t])
      (execProg st [.eonShifted rd rn rm .lsl ⟨0, by decide⟩]) := by
  simp only [execProg, stepInst, ResultEqOn, applyShift]
  have hrn := readReg_writeReg_ne st.regs t rn (~~~readReg st.regs rm) (Ne.symm ht_rn)
  have ht  := readReg_writeReg_self st.regs t (~~~readReg st.regs rm) ht_nz
  have hsh : readReg st.regs rm <<< 0 = readReg st.regs rm := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hrn, ht, hsh]
  exact two_step_reg_fusion_helper st liveRegs flagsLive t rd _ _ st.flags (fun _ => rfl) ht_dead

/-- Theorem 2.10: `add rd, rn, rn` ≡ `lsl rd, rn, #1` (`x + x = x <<< 1` in `BitVec 64`). -/
theorem add_self_eq_lsl1_sound (st : MachineState) (rd rn : Reg) :
    stepInst st (.add rd rn rn) = stepInst st (.shift .lsl rd rn ⟨1, by decide⟩) := by
  simp only [stepInst, applyShift]
  have hv : readReg st.regs rn + readReg st.regs rn = readReg st.regs rn <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft]
    omega
  rw [hv]

/-- Theorem 2.11: Strength-reduced constant multiply `x * 3` -> `add rd, x, x, lsl #1`
    (from `arm64_lower_mul_const`). -/
theorem mul_const3_add_lsl1_sound (x : Word) :
    x * 3#64 = x + applyShift .lsl x ⟨1, by decide⟩ := by
  apply BitVec.eq_of_toNat_eq
  simp only [applyShift, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft,
             BitVec.toNat_ofNat]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have h3 : (3 : Nat) % 2 ^ 64 = 3 := by decide
  rw [h3]
  omega

/-- Theorem 2.12: Strength-reduced constant multiply `x * 5` -> `add rd, x, x, lsl #2`. -/
theorem mul_const5_add_lsl2_sound (x : Word) :
    x * 5#64 = x + applyShift .lsl x ⟨2, by decide⟩ := by
  apply BitVec.eq_of_toNat_eq
  simp only [applyShift, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft,
             BitVec.toNat_ofNat]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have h5 : (5 : Nat) % 2 ^ 64 = 5 := by decide
  rw [h5]
  omega

/-- Theorem 2.13: Strength-reduced constant multiply `x * 9` -> `add rd, x, x, lsl #3`. -/
theorem mul_const9_add_lsl3_sound (x : Word) :
    x * 9#64 = x + applyShift .lsl x ⟨3, by decide⟩ := by
  apply BitVec.eq_of_toNat_eq
  simp only [applyShift, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft,
             BitVec.toNat_ofNat]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have h9 : (9 : Nat) % 2 ^ 64 = 9 := by decide
  rw [h9]
  omega

/-! ============================================================================
    Part 3: `ldp` / `stp` Pair Coalescing (with ARMv8-A Unpredictable Guards)
    ============================================================================ -/

/-- Theorem 3.1: Forward store-pair coalescing `str rt1, [base, #off]; str rt2, [base, #(off+8)]`
    -> `stp rt1, rt2, [base, #off]` (sound for ALL `rt1, rt2`, including `rt1 = rt2`). -/
theorem str_pair_to_stp_sound
    (st : MachineState) (rt1 rt2 : Reg) (base : BaseReg) (off : Int)
    (hoff : validPairOffset off = true) :
    execProg st [.strOff rt1 base off, .strOff rt2 base (off + 8)] =
    execProg st [.stpOff rt1 rt2 base off] := by
  simp only [execProg, stepInst, hoff, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hbase : readBase { st with mem := store64 st.mem (readBase st base + offToWord off) (readReg st.regs rt1) } base =
      readBase st base := by
    cases base <;> rfl
  rw [hbase, offToWord_add8, BitVec.add_assoc]

/-- Theorem 3.2: Reverse store-pair coalescing `str rt2, [base, #(off+8)]; str rt1, [base, #off]`
    -> `stp rt1, rt2, [base, #off]` (sound by disjointness of adjacent 8-byte slots). -/
theorem str_pair_rev_to_stp_sound
    (st : MachineState) (rt1 rt2 : Reg) (base : BaseReg) (off : Int)
    (hoff : validPairOffset off = true) :
    execProg st [.strOff rt2 base (off + 8), .strOff rt1 base off] =
    execProg st [.stpOff rt1 rt2 base off] := by
  simp only [execProg, stepInst, hoff, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hbase : readBase { st with mem := store64 st.mem (readBase st base + offToWord (off + 8)) (readReg st.regs rt2) } base =
      readBase st base := by
    cases base <;> rfl
  rw [hbase, offToWord_add8, ← BitVec.add_assoc]
  congr 1
  congr 1
  exact (store64_comm_disjoint st.mem
    (readBase st base + offToWord off)
    (readBase st base + offToWord off + 8#64)
    (readReg st.regs rt1) (readReg st.regs rt2)
    (adjacent_slots_noOverlap64 (readBase st base + offToWord off))).symm

/-- Theorem 3.3: Forward load-pair coalescing `ldr rt1, [base, #off]; ldr rt2, [base, #(off+8)]`
    -> `ldp rt1, rt2, [base, #off]` under ARMv8-A guards (`rt1 ≠ rt2` and `base ≠ gpr rt1`). -/
theorem ldr_pair_to_ldp_sound
    (st : MachineState) (rt1 rt2 : Reg) (base : BaseReg) (off : Int)
    (hoff : validPairOffset off = true)
    (hne : rt1 ≠ rt2)
    (hbase_nc : base ≠ .gpr rt1) :
    execProg st [.ldrOff rt1 base off, .ldrOff rt2 base (off + 8)] =
    execProg st [.ldpOff rt1 rt2 base off] := by
  simp only [execProg, stepInst, hoff, hne, Bool.not_true, decide_false, Bool.or_self,
             Bool.false_eq_true, ↓reduceIte]
  have hbase : readBase { st with regs := writeReg st.regs rt1 (load64 st.mem (readBase st base + offToWord off)) } base =
      readBase st base := by
    cases base with
    | sp => rfl
    | gpr rb =>
        have hrb : rb ≠ rt1 := fun h => hbase_nc (by rw [h])
        exact readReg_writeReg_ne st.regs rt1 rb _ hrb
  rw [hbase, offToWord_add8, BitVec.add_assoc]

/-- Theorem 3.4: Reverse load-pair coalescing `ldr rt2, [base, #(off+8)]; ldr rt1, [base, #off]`
    -> `ldp rt1, rt2, [base, #off]` under ARMv8-A guards (`rt1 ≠ rt2` and `base ≠ gpr rt2`). -/
theorem ldr_pair_rev_to_ldp_sound
    (st : MachineState) (rt1 rt2 : Reg) (base : BaseReg) (off : Int)
    (hoff : validPairOffset off = true)
    (hne : rt1 ≠ rt2)
    (hbase_nc : base ≠ .gpr rt2) :
    execProg st [.ldrOff rt2 base (off + 8), .ldrOff rt1 base off] =
    execProg st [.ldpOff rt1 rt2 base off] := by
  simp only [execProg, stepInst, hoff, hne, Bool.not_true, decide_false, Bool.or_self,
             Bool.false_eq_true, ↓reduceIte]
  have hbase : readBase { st with regs := writeReg st.regs rt2 (load64 st.mem (readBase st base + offToWord (off + 8))) } base =
      readBase st base := by
    cases base with
    | sp => rfl
    | gpr rb =>
        have hrb : rb ≠ rt2 := fun h => hbase_nc (by rw [h])
        exact readReg_writeReg_ne st.regs rt2 rb _ hrb
  rw [hbase, offToWord_add8, BitVec.add_assoc]
  congr 1
  congr 1
  exact writeReg_comm st.regs rt2 rt1 _ _ (Ne.symm hne)

/-- Theorem 3.5: `stp` followed by `ldp` to the same base and offset round-trips both 64-bit
    register values bit-for-bit. -/
theorem stp_ldp_roundtrip_sound
    (st : MachineState) (s1 s2 d1 d2 : Reg) (base : BaseReg) (off : Int)
    (hoff : validPairOffset off = true)
    (hd_ne : d1 ≠ d2) (hd1_nz : d1 ≠ xzr) (hd2_nz : d2 ≠ xzr) :
    match execProg st [.stpOff s1 s2 base off, .ldpOff d1 d2 base off] with
    | .ok st' =>
        readReg st'.regs d1 = readReg st.regs s1 ∧
        readReg st'.regs d2 = readReg st.regs s2
    | .trapped _ => False := by
  simp only [execProg, stepInst, hoff, hd_ne, Bool.not_true, decide_false, Bool.or_self,
             Bool.false_eq_true, ↓reduceIte]
  let addr := readBase st base + offToWord off
  let m2 := store64 (store64 st.mem addr (readReg st.regs s1)) (addr + 8#64) (readReg st.regs s2)
  have hbase : readBase { st with mem := m2 } base = readBase st base := by
    cases base <;> rfl
  change readReg (writeReg (writeReg st.regs d1 (load64 m2 (readBase { st with mem := m2 } base + offToWord off))) d2
      (load64 m2 (readBase { st with mem := m2 } base + offToWord off + 8#64))) d1 = readReg st.regs s1 ∧
    readReg (writeReg (writeReg st.regs d1 (load64 m2 (readBase { st with mem := m2 } base + offToWord off))) d2
      (load64 m2 (readBase { st with mem := m2 } base + offToWord off + 8#64))) d2 = readReg st.regs s2
  rw [hbase]
  have hload1 : load64 m2 addr = readReg st.regs s1 := by
    rw [load64_store64_disjoint _ addr (addr + 8#64) _ (adjacent_slots_noOverlap64 addr)]
    exact load64_store64_same st.mem addr (readReg st.regs s1)
  have hload2 : load64 m2 (addr + 8#64) = readReg st.regs s2 :=
    load64_store64_same _ (addr + 8#64) (readReg st.regs s2)
  change readReg (writeReg (writeReg st.regs d1 (load64 m2 addr)) d2 (load64 m2 (addr + 8#64))) d1 = readReg st.regs s1 ∧
    readReg (writeReg (writeReg st.regs d1 (load64 m2 addr)) d2 (load64 m2 (addr + 8#64))) d2 = readReg st.regs s2
  rw [hload1, hload2]
  constructor
  · rw [readReg_writeReg_ne _ d2 d1 _ hd_ne, readReg_writeReg_self _ d1 _ hd1_nz]
  · exact readReg_writeReg_self _ d2 _ hd2_nz

/-- Theorem 3.6: Valid `stp`/`ldp` immediate range check examples (`-512`, `0`, `16`, `504` pass;
    `4` and `512` fail). -/
theorem pair_offset_guard_valid :
    validPairOffset (-512) = true ∧
    validPairOffset 0 = true ∧
    validPairOffset 16 = true ∧
    validPairOffset 504 = true ∧
    validPairOffset 4 = false ∧
    validPairOffset 512 = false ∧
    validPairOffset (-520) = false := by
  decide

/-! ============================================================================
    Part 4: `csel` / `cset` If-Conversion & ARMv8.4-DIT `@cryptosafe` Idioms
    ============================================================================ -/

/-- Branching diamond CFG semantics: `b.cond L_then; rd := rm; b L_join; L_then: rd := rn; L_join:`.
    Records the secret-dependent branch outcome in `trace`. -/
def execBranchDiamond (st : MachineState) (c : Cond) (rd rn rm : Reg) : MachineState :=
  if evalCond c st.flags then
    { st with regs := writeReg st.regs rd (readReg st.regs rn), trace := .branched true }
  else
    { st with regs := writeReg st.regs rd (readReg st.regs rm), trace := .branched false }

/-- Branching triangle CFG semantics: `b.!cond L_join; rd := rn; L_join:`. -/
def execBranchTriangle (st : MachineState) (c : Cond) (rd rn : Reg) : MachineState :=
  if evalCond c st.flags then
    { st with regs := writeReg st.regs rd (readReg st.regs rn), trace := .branched true }
  else
    { st with trace := .branched false }

/-- Branching dual-dest diamond CFG semantics (`if c then x := v1 else y := v2`,
    matching `arm64_full/clever_opt.zed`). -/
def execBranchDualDiamond (st : MachineState) (c : Cond) (x v1 y v2 : Reg) : MachineState :=
  if evalCond c st.flags then
    { st with regs := writeReg st.regs x (readReg st.regs v1), trace := .branched true }
  else
    { st with regs := writeReg st.regs y (readReg st.regs v2), trace := .branched false }

/-- Branching boolean materialization CFG: `if c then rd := 1 else rd := 0`. -/
def execBranchBool (st : MachineState) (c : Cond) (rd : Reg) : MachineState :=
  if evalCond c st.flags then
    { st with regs := writeReg st.regs rd 1#64, trace := .branched true }
  else
    { st with regs := writeReg st.regs rd 0#64, trace := .branched false }

/-- Value-level state equivalence (ignoring branch trace, since if-conversion strictly
    improves constant-time security by replacing `.branched` with `.branchless`). -/
def ValueStateEq (s1 s2 : MachineState) : Prop :=
  (∀ r, readReg s1.regs r = readReg s2.regs r) ∧
  s1.sp = s2.sp ∧
  s1.flags = s2.flags ∧
  s1.mem = s2.mem

/-- Theorem 4.1: Diamond CFG if-conversion (`if c then rd := rn else rd := rm` -> `csel rd, rn, rm, c`)
    preserves every architectural register, SP, NZCV flags, and memory bit-for-bit. -/
theorem diamond_if_convert_csel_sound (st : MachineState) (c : Cond) (rd rn rm : Reg) :
    match stepInst st (.csel rd rn rm c) with
    | .ok st' => ValueStateEq (execBranchDiamond st c rd rn rm) st'
    | .trapped _ => False := by
  unfold execBranchDiamond stepInst ValueStateEq
  cases h : evalCond c st.flags <;> simp [h]

/-- Theorem 4.2: Under `@cryptosafe` (ARMv8.4-DIT), `csel` eliminates the secret-dependent
    branch trace while preserving `.branchless`. -/
theorem diamond_if_convert_csel_branchless_dit (st : MachineState) (c : Cond) (rd rn rm : Reg)
    (htrace : st.trace = .branchless) :
    match stepInst st (.csel rd rn rm c) with
    | .ok st' => st'.trace = .branchless
    | .trapped _ => False := by
  simp [stepInst, htrace]

/-- Theorem 4.3: Swapping `csel` operands with inverted condition is bit-for-bit identical. -/
theorem csel_invert_cond_sound (st : MachineState) (rd rn rm : Reg) (c : Cond) :
    stepInst st (.csel rd rn rm c) = stepInst st (.csel rd rm rn (invertCond c)) := by
  simp only [stepInst, evalCond_invertCond]
  cases evalCond c st.flags <;> rfl

/-- Theorem 4.4: Triangle CFG if-conversion (`if c then rd := rn else nop` -> `csel rd, rn, rd, c`). -/
theorem triangle_if_convert_csel_sound (st : MachineState) (c : Cond) (rd rn : Reg) :
    match stepInst st (.csel rd rn rd c) with
    | .ok st' => ValueStateEq (execBranchTriangle st c rd rn) st'
    | .trapped _ => False := by
  unfold execBranchTriangle stepInst ValueStateEq
  cases h : evalCond c st.flags <;> simp [h, writeReg_readReg_self]

/-- Theorem 4.5: Dual-dest diamond if-conversion (`if c then x := v1 else y := v2` ->
    `csel x, v1, x, c; csel y, v2, y, invertCond c`), matching `arm64_full/clever_opt.zed`. -/
theorem dual_dest_if_convert_csel_sound
    (st : MachineState) (c : Cond) (x v1 y v2 : Reg) :
    match execProg st [.csel x v1 x c, .csel y v2 y (invertCond c)] with
    | .ok st' => ValueStateEq (execBranchDualDiamond st c x v1 y v2) st'
    | .trapped _ => False := by
  cases h : evalCond c st.flags <;>
    simp [execBranchDualDiamond, execProg, stepInst, ValueStateEq, h, evalCond_invertCond, writeReg_readReg_self]

/-- Theorem 4.6: Boolean materialization if-conversion (`if c then rd := 1 else rd := 0` -> `cset rd, c`). -/
theorem diamond_bool_if_convert_cset_sound (st : MachineState) (c : Cond) (rd : Reg) :
    match stepInst st (.cset rd c) with
    | .ok st' => ValueStateEq (execBranchBool st c rd) st'
    | .trapped _ => False := by
  unfold execBranchBool stepInst ValueStateEq
  cases h : evalCond c st.flags <;> simp [h]

/-- Theorem 4.7: ARMv8-A architectural alias `CSET rd, c` ≡ `CSINC rd, XZR, XZR, invertCond c`. -/
theorem cset_eq_csinc_xzr_invert (st : MachineState) (rd : Reg) (c : Cond) :
    stepInst st (.cset rd c) = stepInst st (.csinc rd xzr xzr (invertCond c)) := by
  simp only [stepInst, readReg_xzr, evalCond_invertCond]
  cases evalCond c st.flags <;> simp

/-- Theorem 4.8: Inverted `cset` equals `cset ^^^ 1#64`. -/
theorem cset_invert_cond_xor_one (st : MachineState) (rd : Reg) (c : Cond) (hrd : rd ≠ xzr) :
    match stepInst st (.cset rd c), stepInst st (.cset rd (invertCond c)) with
    | .ok s1, .ok s2 => readReg s2.regs rd = readReg s1.regs rd ^^^ 1#64
    | _, _ => False := by
  simp only [stepInst, evalCond_invertCond]
  rw [readReg_writeReg_self _ rd _ hrd, readReg_writeReg_self _ rd _ hrd]
  cases evalCond c st.flags <;> decide

/-! ### Exact AArch64 `CMP` (`SUBS`) NZCV Flag Correspondences for ARMv8.4-DIT Idioms -/

/-- Exact `BitVec 64` `Z` flag lemma: `(subFlags a b).z = true ↔ a = b`. -/
theorem cmpFlags_eq_iff (a b : Word) :
    evalCond .eq (subFlags a b) = decide (a = b) := by
  simp only [evalCond, subFlags]
  by_cases h : a = b
  · subst h; simp
  · have hsub : a - b ≠ 0#64 := by
      intro h0
      apply h
      apply BitVec.eq_of_toNat_eq
      have h0n := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h0n
      have ha : a.toNat < 2 ^ 64 := a.isLt
      have hb : b.toNat < 2 ^ 64 := b.isLt
      omega
    simp [h, hsub]

/-- Helper: `msb` of a 64-bit word is `true` iff `toInt < 0`. -/
private theorem msb_iff_toInt_neg (x : Word) : x.msb = decide (x.toInt < 0) := by
  rw [BitVec.msb_eq_decide]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases h : 2 * x.toNat < 2 ^ 64
  · simp only [h, ↓reduceIte]
    have hlt : ¬ (2 ^ 63 ≤ x.toNat) := by omega
    have hpos : ¬ ((x.toNat : Int) < 0) := by omega
    simp [hlt, hpos]
  · simp only [h, ↓reduceIte]
    have hge : 2 ^ 63 ≤ x.toNat := by omega
    simp only [hge, decide_true]
    exact (decide_eq_true (by omega)).symm

/-- Exact ARMv8-A signed-less-than flag lemma: `N ≠ V` after `SUBS a, b` iff `a.slt b`! -/
theorem cmpFlags_lt_iff (a b : Word) :
    evalCond .lt (subFlags a b) = a.slt b := by
  simp only [evalCond, subFlags, BitVec.slt_eq_decide]
  rw [msb_iff_toInt_neg a, msb_iff_toInt_neg b, msb_iff_toInt_neg (a - b)]
  have ha_lo : -(2 ^ 63 : Int) ≤ a.toInt := BitVec.le_toInt a
  have ha_hi : a.toInt < 2 ^ 63 := @BitVec.toInt_lt 64 a
  have hb_lo : -(2 ^ 63 : Int) ≤ b.toInt := BitVec.le_toInt b
  have hb_hi : b.toInt < 2 ^ 63 := @BitVec.toInt_lt 64 b
  have hsub : (a - b).toInt = (a.toInt - b.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
  have hpow : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
  by_cases hlow : a.toInt - b.toInt < -(2 ^ 63 : Int)
  · -- Negative underflow: `(a - b).toInt = a.toInt - b.toInt + 2^64 ≥ 0`, `a < 0`, `b ≥ 0`, `a < b`.
    have hwrap : (a - b).toInt = a.toInt - b.toInt + 2 ^ 64 := by
      rw [hsub, Int.bmod_def, hpow]
      have h1 : (a.toInt - b.toInt + 2 ^ 64) % (2 ^ 64 : Int) = a.toInt - b.toInt + 2 ^ 64 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have hmod : (a.toInt - b.toInt) % (2 ^ 64 : Int) = a.toInt - b.toInt + 2 ^ 64 := by
        have := Int.add_emod_right (a.toInt - b.toInt) (2 ^ 64 : Int)
        rw [← this, h1]
      rw [hmod]
      split <;> omega
    have ha_neg : a.toInt < 0 := by omega
    have hb_nn  : ¬ (b.toInt < 0) := by omega
    have hab    : a.toInt < b.toInt := by omega
    simp [ha_neg, hb_nn, hab]
  · by_cases hhigh : a.toInt - b.toInt ≥ (2 ^ 63 : Int)
    · -- Positive overflow: `(a - b).toInt = a.toInt - b.toInt - 2^64 < 0`, `a ≥ 0`, `b < 0`, `¬(a < b)`.
      have hwrap : (a - b).toInt = a.toInt - b.toInt - 2 ^ 64 := by
        rw [hsub, Int.bmod_def, hpow]
        have hmod : (a.toInt - b.toInt) % (2 ^ 64 : Int) = a.toInt - b.toInt :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod]
        split <;> omega
      have ha_nn  : ¬ (a.toInt < 0) := by omega
      have hb_neg : b.toInt < 0 := by omega
      have hab    : ¬ (a.toInt < b.toInt) := by omega
      simp [ha_nn, hb_neg, hab]
    · -- No signed overflow: `(a - b).toInt = a.toInt - b.toInt`, so `V = false` and `N = decide (a < b)`.
      have hnow : (a - b).toInt = a.toInt - b.toInt := by
        rw [hsub, Int.bmod_def, hpow]
        by_cases hneg : a.toInt - b.toInt < 0
        · have h1 : (a.toInt - b.toInt + 2 ^ 64) % (2 ^ 64 : Int) = a.toInt - b.toInt + 2 ^ 64 :=
            Int.emod_eq_of_lt (by omega) (by omega)
          have hmod : (a.toInt - b.toInt) % (2 ^ 64 : Int) = a.toInt - b.toInt + 2 ^ 64 := by
            have := Int.add_emod_right (a.toInt - b.toInt) (2 ^ 64 : Int)
            rw [← this, h1]
          rw [hmod]
          split <;> omega
        · have hmod : (a.toInt - b.toInt) % (2 ^ 64 : Int) = a.toInt - b.toInt :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod]
          split <;> omega
      rw [hnow]
      by_cases hab : a.toInt < b.toInt
      · have hr_neg : a.toInt - b.toInt < 0 := by omega
        by_cases ha_neg : a.toInt < 0 <;> by_cases hb_neg : b.toInt < 0 <;>
          simp [hab, hr_neg, ha_neg, hb_neg]
        omega
      · have hr_nn : ¬ (a.toInt - b.toInt < 0) := by omega
        by_cases ha_neg : a.toInt < 0 <;> by_cases hb_neg : b.toInt < 0 <;>
          simp [hab, hr_nn, ha_neg, hb_neg]
        omega

/-- Exact ARMv8-A signed `GE` flag lemma (`cmp a, b` -> `¬ a.slt b`). -/
theorem cmpFlags_ge_iff (a b : Word) :
    evalCond .ge (subFlags a b) = !a.slt b := by
  have h := evalCond_invertCond .lt (subFlags a b)
  simp only [invertCond] at h
  rw [h, cmpFlags_lt_iff]

/-- Exact ARMv8-A signed `GT` flag lemma (`cmp a, b` -> `b.slt a`). -/
theorem cmpFlags_gt_iff (a b : Word) :
    evalCond .gt (subFlags a b) = b.slt a := by
  have hne : evalCond .ne (subFlags a b) = !decide (a = b) := by
    have h := evalCond_invertCond .eq (subFlags a b)
    simp only [invertCond] at h
    rw [h, cmpFlags_eq_iff]
  have hge := cmpFlags_ge_iff a b
  have hgt : evalCond .gt (subFlags a b) = (evalCond .ne (subFlags a b) && evalCond .ge (subFlags a b)) := by
    simp [evalCond]
  rw [hgt, hne, hge]
  simp only [BitVec.slt_eq_decide]
  by_cases heq : a = b
  · subst heq; simp
  · have hneq_int : a.toInt ≠ b.toInt := fun hi => heq (BitVec.eq_of_toInt_eq hi)
    by_cases hlt : a.toInt < b.toInt
    · have hgt' : ¬ (b.toInt < a.toInt) := by omega
      simp [heq, hlt, hgt']
    · have hgt' : b.toInt < a.toInt := by omega
      simp [heq, hlt, hgt']

/-- Exact ARMv8-A signed `LE` flag lemma (`cmp a, b` -> `!b.slt a`). -/
theorem cmpFlags_le_iff (a b : Word) :
    evalCond .le (subFlags a b) = !b.slt a := by
  have h := evalCond_invertCond .gt (subFlags a b)
  simp only [invertCond] at h
  rw [h, cmpFlags_gt_iff]

/-- Theorem 4.9: ARMv8.4-DIT `@cryptosafe` branchless signed minimum
    (`cmp ra, rb; csel rd, ra, rb, lt` -> `if ra.slt rb then ra else rb`). -/
theorem dit_min_cmp_csel_sound (st : MachineState) (rd ra rb : Reg) (hrd : rd ≠ xzr) :
    match execProg st [.cmp ra rb, .csel rd ra rb .lt] with
    | .ok st' =>
        readReg st'.regs rd =
          (if (readReg st.regs ra).slt (readReg st.regs rb) then readReg st.regs ra else readReg st.regs rb) ∧
        st'.trace = st.trace
    | .trapped _ => False := by
  simp only [execProg, stepInst, cmpFlags_lt_iff]
  rw [readReg_writeReg_self _ rd _ hrd]
  exact ⟨rfl, trivial⟩

/-- Theorem 4.10: ARMv8.4-DIT `@cryptosafe` branchless signed maximum
    (`cmp ra, rb; csel rd, ra, rb, gt` -> `if rb.slt ra then ra else rb`). -/
theorem dit_max_cmp_csel_sound (st : MachineState) (rd ra rb : Reg) (hrd : rd ≠ xzr) :
    match execProg st [.cmp ra rb, .csel rd ra rb .gt] with
    | .ok st' =>
        readReg st'.regs rd =
          (if (readReg st.regs rb).slt (readReg st.regs ra) then readReg st.regs ra else readReg st.regs rb) ∧
        st'.trace = st.trace
    | .trapped _ => False := by
  simp only [execProg, stepInst, cmpFlags_gt_iff]
  rw [readReg_writeReg_self _ rd _ hrd]
  exact ⟨rfl, trivial⟩

/-- Theorem 4.11: ARMv8.4-DIT `@cryptosafe` branchless signed `abs`
    (`cmp rx, #0; csneg rd, rx, rx, ge` -> `if rx.slt 0#64 then -rx else rx`),
    matching `arm64_lower_dit_abs` in `superopt.zed` / `superopt_peephole.zed`. -/
theorem dit_abs_cmp_csneg_sound (st : MachineState) (rd rx : Reg) (hrd : rd ≠ xzr) :
    match execProg st [.cmpZero rx, .csneg rd rx rx .ge] with
    | .ok st' =>
        readReg st'.regs rd =
          (if (readReg st.regs rx).slt 0#64 then -(readReg st.regs rx) else readReg st.regs rx) ∧
        st'.trace = st.trace
    | .trapped _ => False := by
  simp only [execProg, stepInst, cmpFlags_ge_iff]
  rw [readReg_writeReg_self _ rd _ hrd]
  cases (readReg st.regs rx).slt 0#64 <;> simp

/-- Theorem 4.12: ARMv8.4-DIT `@cryptosafe` branchless conditional increment
    (`cmp rc, #0; csinc rd, rv, rv, eq` -> `if rc ≠ 0#64 then rv + 1#64 else rv`),
    matching `arm64_lower_dit_cond_inc` in `superopt.zed` / `superopt_peephole.zed`. -/
theorem dit_cond_inc_cmp_csinc_sound (st : MachineState) (rd rc rv : Reg) (hrd : rd ≠ xzr) :
    match execProg st [.cmpZero rc, .csinc rd rv rv .eq] with
    | .ok st' =>
        readReg st'.regs rd =
          (if readReg st.regs rc ≠ 0#64 then readReg st.regs rv + 1#64 else readReg st.regs rv) ∧
        st'.trace = st.trace
    | .trapped _ => False := by
  simp only [execProg, stepInst, cmpFlags_eq_iff]
  rw [readReg_writeReg_self _ rd _ hrd]
  by_cases h : readReg st.regs rc = 0#64 <;> simp [h]

/-! ============================================================================
    Part 5: Explicit Fail-Closed Negative-Control Counterexamples (13 Theorems)
    ============================================================================ -/

private def emptyMem : Mem := fun _ => 0#8

private def mkState (rf : RegFile) (fl : Flags := zeroFlags) (m : Mem := emptyMem) : MachineState :=
  { regs := rf, sp := 0x1000#64, flags := fl, mem := m, trace := .branchless }

/-- Negative Control 1: Fusing `mul + adds` -> `madd` when NZCV flags are live is UNSOUND.
    Here `x2 = 0, x3 = 0, x4 = 0`, so `adds` sets `Z = true`, whereas `madd` leaves `Z = false`. -/
theorem neg_madd_live_flags_unsound :
    ∃ st : MachineState,
      ¬ ResultEqOn (fun _ => true) true
          (execProg st [.mul x1 x2 x3, .adds x1 x4 x1])
          (execProg st [.madd x1 x2 x3 x4]) := by
  let st := mkState (fun _ => 0#64) zeroFlags
  refine ⟨st, ?_⟩
  simp only [execProg, stepInst, ResultEqOn, StateEqOn, st, mkState, zeroFlags]
  intro ⟨_, _, hfl, _, _⟩
  have hz := congrArg Flags.z (hfl trivial)
  simp [addFlags, readReg, writeReg, x1, x2, x3, x4, xzr] at hz

/-- Negative Control 2: Fusing overflow-checked `mulChecked + add` -> `madd` is UNSOUND.
    For `x2 = 2^32, x3 = 2^32`, `mulChecked` traps with `.overflowTrap`, whereas `madd` succeeds. -/
theorem neg_madd_checked_overflow_unsound :
    ∃ st : MachineState,
      ¬ ResultEqOn (fun _ => true) false
          (execProg st [.mulChecked x1 x2 x3, .add x1 x4 x1])
          (execProg st [.madd x1 x2 x3 x4]) := by
  let big : Word := 0x100000000#64
  let rf : RegFile := fun r => if r = x2 ∨ r = x3 then big else 0#64
  let st := mkState rf
  refine ⟨st, ?_⟩
  have hov : mulSignedOverflows big big = true := by decide
  simp [execProg, stepInst, ResultEqOn, st, mkState, rf, readReg, x1, x2, x3, x4, xzr, hov]

/-- Negative Control 3: Fusing `mul t, rn, rm; add rd, ra, t` -> `madd rd, rn, rm, ra` when
    intermediate register `t` is live out (`t ≠ rd`) is UNSOUND: `t` retains its stale value. -/
theorem neg_madd_live_temp_unsound :
    ∃ st : MachineState,
      ¬ ResultEqOn (fun _ => true) false
          (execProg st [.mul x1 x2 x3, .add x5 x4 x1])
          (execProg st [.madd x5 x2 x3 x4]) := by
  let rf : RegFile := fun r => if r = x2 then 3#64 else if r = x3 then 4#64 else 0#64
  let st := mkState rf
  refine ⟨st, ?_⟩
  simp only [execProg, stepInst, ResultEqOn, StateEqOn, st, mkState]
  intro ⟨hreg, _, _, _, _⟩
  have hx1 := hreg x1 trivial
  simp [rf, readReg, writeReg, x1, x2, x3, x5, xzr] at hx1

/-- Negative Control 4: Fusing `mul t, rn, rm; add rd, ra, t` -> `madd rd, rn, rm, ra` when
    `t = ra` is UNSOUND: `mul` clobbers `ra` before `add` reads it (`2*(3*4) = 24 ≠ 1 + 12 = 13`). -/
theorem neg_madd_temp_aliases_ra_unsound :
    ∃ st : MachineState,
      ¬ ResultEqOn (fun r => decide (r = x5)) false
          (execProg st [.mul x1 x2 x3, .add x5 x1 x1])
          (execProg st [.madd x5 x2 x3 x1]) := by
  let rf : RegFile := fun r =>
    if r = x1 then 1#64 else if r = x2 then 3#64 else if r = x3 then 4#64 else 0#64
  let st := mkState rf
  refine ⟨st, ?_⟩
  simp only [execProg, stepInst, ResultEqOn, StateEqOn, st, mkState]
  intro ⟨hreg, _, _, _, _⟩
  have hx5 := hreg x5 (by decide)
  simp [rf, readReg, writeReg, x1, x2, x3, x5, xzr] at hx5

/-- Negative Control 5: Non-commutative `mul t, rn, rm; sub rd, t, ra` -> `msub rd, rn, rm, ra`
    is UNSOUND (`(3*4) - 5 = 7 ≠ 5 - (3*4) = -7`). -/
theorem neg_msub_noncomm_unsound :
    ∃ st : MachineState,
      ¬ ResultEqOn (fun r => decide (r = x1)) false
          (execProg st [.mul x1 x2 x3, .sub x1 x1 x4])
          (execProg st [.msub x1 x2 x3 x4]) := by
  let rf : RegFile := fun r =>
    if r = x2 then 3#64 else if r = x3 then 4#64 else if r = x4 then 5#64 else 0#64
  let st := mkState rf
  refine ⟨st, ?_⟩
  simp only [execProg, stepInst, ResultEqOn, StateEqOn, st, mkState]
  intro ⟨hreg, _, _, _, _⟩
  have hx1 := hreg x1 (by decide)
  simp [rf, readReg, writeReg, x1, x2, x3, x4, xzr] at hx1

/-- Negative Control 6: Non-commutative `lsl t, rm, #1; sub rd, t, rn` -> `sub rd, rn, rm, lsl #1`
    is UNSOUND (`(5 << 1) - 2 = 8 ≠ 2 - (5 << 1) = -8`). -/
theorem neg_shift_sub_comm_unsound :
    ∃ st : MachineState,
      ¬ ResultEqOn (fun r => decide (r = x1)) false
          (execProg st [.shift .lsl x1 x3 ⟨1, by decide⟩, .sub x1 x1 x2])
          (execProg st [.subShifted x1 x2 x3 .lsl ⟨1, by decide⟩]) := by
  let rf : RegFile := fun r => if r = x2 then 2#64 else if r = x3 then 5#64 else 0#64
  let st := mkState rf
  refine ⟨st, ?_⟩
  simp only [execProg, stepInst, ResultEqOn, StateEqOn, st, mkState]
  intro ⟨hreg, _, _, _, _⟩
  have hx1 := hreg x1 (by decide)
  simp [rf, readReg, writeReg, applyShift, x1, x2, x3, xzr] at hx1

/-- Negative Control 7: Shifted-operand fusion when `t = rn` is UNSOUND:
    `lsl x1, x2, #1; add x3, x1, x1` computes `2*(3 << 1) = 12 ≠ 1 + (3 << 1) = 7`. -/
theorem neg_shift_alias_rn_unsound :
    ∃ st : MachineState,
      ¬ ResultEqOn (fun r => decide (r = x3)) false
          (execProg st [.shift .lsl x1 x2 ⟨1, by decide⟩, .add x3 x1 x1])
          (execProg st [.addShifted x3 x1 x2 .lsl ⟨1, by decide⟩]) := by
  let rf : RegFile := fun r => if r = x1 then 1#64 else if r = x2 then 3#64 else 0#64
  let st := mkState rf
  refine ⟨st, ?_⟩
  simp only [execProg, stepInst, ResultEqOn, StateEqOn, st, mkState]
  intro ⟨hreg, _, _, _, _⟩
  have hx3 := hreg x3 (by decide)
  simp [rf, readReg, writeReg, applyShift, x1, x2, x3, xzr] at hx3

/-- Negative Control 8: Fusing arithmetic shift `asr` into logical shift `lsr` is UNSOUND
    for negative `BitVec 64` values (`(-2) >>>_a 1 = -1 ≠ (-2) >>>_l 1 = 2^63 - 1`). -/
theorem neg_shift_lsr_vs_asr_unsound :
    ∃ st : MachineState,
      ¬ ResultEqOn (fun r => decide (r = x1)) false
          (execProg st [.shift .asr x1 x3 ⟨1, by decide⟩, .add x1 x2 x1])
          (execProg st [.addShifted x1 x2 x3 .lsr ⟨1, by decide⟩]) := by
  let rf : RegFile := fun r => if r = x3 then (0xFFFFFFFFFFFFFFFE#64) else 0#64
  let st := mkState rf
  refine ⟨st, ?_⟩
  simp only [execProg, stepInst, ResultEqOn, StateEqOn, st, mkState]
  intro ⟨hreg, _, _, _, _⟩
  have hx1 := hreg x1 (by decide)
  simp [rf, readReg, writeReg, applyShift, x1, x2, x3, xzr] at hx1

/-- Negative Control 9: Coalescing `ldr x1, [sp, #0]; ldr x1, [sp, #8]` into `ldp x1, x1, [sp, #0]`
    is UNSOUND: ARMv8-A C6.2.153 makes `LDP` with `rt1 == rt2` CONSTRAINED UNPREDICTABLE. -/
theorem neg_ldp_same_dest_unpredictable :
    ∃ st : MachineState,
      ¬ ResultEqOn (fun _ => true) false
          (execProg st [.ldrOff x1 .sp 0, .ldrOff x1 .sp 8])
          (execProg st [.ldpOff x1 x1 .sp 0]) := by
  let st := mkState (fun _ => 0#64)
  refine ⟨st, ?_⟩
  simp [execProg, stepInst, ResultEqOn, validPairOffset, st, mkState]

/-- Negative Control 10: Coalescing `ldr x1, [x1, #0]; ldr x2, [x1, #8]` into `ldp x1, x2, [x1, #0]`
    is UNSOUND: the first `ldr` overwrites base register `x1` before the second `ldr` uses it! -/
theorem neg_ldp_clobbered_base_unsound :
    ∃ st : MachineState,
      ¬ ResultEqOn (fun r => decide (r = x2)) false
          (execProg st [.ldrOff x1 (.gpr x1) 0, .ldrOff x2 (.gpr x1) 8])
          (execProg st [.ldpOff x1 x2 (.gpr x1) 0]) := by
  -- Memory: [0x100] = 0x200, [0x108] = 0xAAAA, [0x208] = 0xBBBB.
  -- Sequential ldrs: x1 := 0x200, then x2 := mem[0x208] = 0xBBBB.
  -- Coalesced ldp:   x1 := 0x200, x2 := mem[0x108] = 0xAAAA.
  let m0 := store64 emptyMem 0x100#64 0x200#64
  let m1 := store64 m0 0x108#64 0xAAAA#64
  let m2 := store64 m1 0x208#64 0xBBBB#64
  let rf : RegFile := fun r => if r = x1 then 0x100#64 else 0#64
  let st := mkState rf zeroFlags m2
  refine ⟨st, ?_⟩
  have hne : x1 ≠ x2 := by decide
  simp only [execProg, stepInst, ResultEqOn, StateEqOn, validPairOffset, hne, decide_false,
             Bool.false_eq_true, st, mkState]
  intro ⟨hreg, _, _, _, _⟩
  have hx2 := hreg x2 (by decide)
  have hcheck :
      readReg
        (writeReg (writeReg rf x1 (load64 m2 (readReg rf x1 + offToWord 0))) x2
          (load64 m2 (readReg (writeReg rf x1 (load64 m2 (readReg rf x1 + offToWord 0))) x1 + offToWord 8)))
        x2 ≠
      readReg
        (writeReg (writeReg rf x1 (load64 m2 (readReg rf x1 + offToWord 0))) x2
          (load64 m2 (readReg rf x1 + offToWord 0 + 8#64)))
        x2 := by
    decide
  exact hcheck hx2

/-- Negative Control 11: Eager if-conversion into `csel` when the untaken arm can trap
    (e.g., signed overflow trap or division by zero) is UNSOUND: branching skips the trap,
    whereas speculative evaluation before `csel` traps. -/
theorem neg_csel_trapping_arm_unsound :
    ∃ (st : MachineState) (cond : Cond),
      evalCond cond st.flags = true ∧
      -- Untaken arm traps on `mulChecked` overflow:
      (execProg st [.mulChecked x1 x2 x3, .csel x4 x5 x1 cond] = .trapped .overflowTrap) ∧
      -- Taken arm alone succeeds without trapping:
      (∃ st', execProg st [.add x4 x5 xzr] = .ok st') := by
  let big : Word := 0x100000000#64
  let rf : RegFile := fun r => if r = x2 ∨ r = x3 then big else if r = x5 then 42#64 else 0#64
  let fl : Flags := { n := false, z := true, c := false, v := false }
  let st := mkState rf fl
  refine ⟨st, .eq, rfl, ?_, ?_⟩
  · have hov : mulSignedOverflows big big = true := by decide
    simp [execProg, stepInst, st, mkState, rf, readReg, x2, x3, xzr, hov]
  · exact ⟨_, rfl⟩

/-- Negative Control 12: Clobbering NZCV flags between `cmp` and `csel` (e.g., via `subs`)
    makes `csel` select the wrong operand. -/
theorem neg_csel_flag_clobber_unsound :
    ∃ st : MachineState,
      ¬ ResultEqOn (fun r => decide (r = x4)) false
          (execProg st [.cmp x1 x2, .subs x3 x3 x3, .csel x4 x1 x2 .ne])
          (execProg st [.cmp x1 x2, .csel x4 x1 x2 .ne]) := by
  -- x1 = 10, x2 = 20 (so `cmp x1, x2` sets Z=0 -> NE is true -> selects x1=10).
  -- Intervening `subs x3, x3, x3` sets Z=1 -> NE becomes false -> selects x2=20!
  let rf : RegFile := fun r => if r = x1 then 10#64 else if r = x2 then 20#64 else 0#64
  let st := mkState rf
  refine ⟨st, ?_⟩
  simp only [execProg, stepInst, ResultEqOn, StateEqOn, st, mkState]
  intro ⟨hreg, _, _, _, _⟩
  have hx4 := hreg x4 (by decide)
  have hneq :
      readReg
        (writeReg (writeReg rf x3 (readReg rf x3 - readReg rf x3)) x4
          (if evalCond .ne (subFlags (readReg rf x3) (readReg rf x3)) = true
           then readReg (writeReg rf x3 (readReg rf x3 - readReg rf x3)) x1
           else readReg (writeReg rf x3 (readReg rf x3 - readReg rf x3)) x2))
        x4 ≠
      readReg
        (writeReg rf x4
          (if evalCond .ne (subFlags (readReg rf x1) (readReg rf x2)) = true
           then readReg rf x1 else readReg rf x2))
        x4 := by
    decide
  exact hneq hx4

/-- Negative Control 13: Lowering `cset rd, c` to `csinc rd, xzr, xzr, c` (forgetting to
    invert condition `c`) is UNSOUND: produces `0` when `c` holds and `1` when `c` fails. -/
theorem neg_cset_uninverted_csinc_unsound :
    ∃ st : MachineState,
      stepInst st (.cset x1 .eq) ≠ stepInst st (.csinc x1 xzr xzr .eq) := by
  let fl : Flags := { n := false, z := true, c := false, v := false }
  let st := mkState (fun _ => 0#64) fl
  refine ⟨st, ?_⟩
  intro h
  simp only [stepInst, evalCond, readReg_xzr, st, mkState, fl, ↓reduceIte] at h
  injection h with hst
  have hreg := congrArg (fun s => readReg s.regs x1) hst
  simp [readReg, writeReg, x1, xzr] at hreg

end ZedVerify.Arm64PeepholeMaddSound
