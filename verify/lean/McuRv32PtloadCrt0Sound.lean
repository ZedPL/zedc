/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  RV32 ELF32 `PT_LOAD` Congruence Padding, `rv32_crt0` Aligned Word + Byte-Tail `.data` Copy,
  and RV32 psABI Register Reservation (`gp`/`tp`) & 16-Byte Stack Frame Alignment
  (Audit #20 P0-3 / P0-4)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/McuRv32PtloadCrt0Sound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Architectural Constants & ELF32 `PT_LOAD` Congruence Padding Algebra
      - `ptloadPad_lt`, `ptloadPad_eq_zero_iff`, `paddedOffset_congruent`,
        `paddedOffset_ge`, `paddedOffset_minimal`
      - `paddedOffset_mod4_eq`, `paddedOffset_word_aligned`, `data_lma_word_aligned`

    Part 2 — ELF32 Dual-`PT_LOAD` Segment Layout & Disjointness
      - `rxPhdr_spec_valid`, `rwPhdr_spec_valid`, `rwPhdr_file_disjoint_from_rx`,
        `rwPhdr_lma_aligned4`, `rwPhdr_vma_aligned4`

    Part 3 — Strict-Alignment RV32 Memory Semantics & `rv32_crt0` Word + Byte-Tail Copy (P0-3)
      - `strictLw` (`mcause = 4` on unaligned, OOB guard), `strictSw` (`mcause = 6`),
        `strictLbu`, `strictSb`
      - `crt0CopyWordsAux_sound`, `crt0CopyTailAux_sound`, `crt0CopyData_sound`
        (ZERO `mcause = 4` unaligned `LW` traps, ZERO out-of-bounds over-reads past `.data`,
        exact byte-for-byte Flash→SRAM equivalence, exact outside-region frame preservation)
      - `crt0ZeroBss_sound` (aligned word + byte-tail `.bss` zeroing soundness)

    Part 4 — RV32 psABI Register Allocator Reservation & 16-Byte Stack Alignment (P0-4)
      - `allocatable_never_gp`, `allocatable_never_tp`, `allocatable_never_zero_ra_sp`,
        `allocatable_disjoint_reserved`
      - `rv32Align16_mod16`, `rv32Align16_ge`, `rv32Align16_lt_add16`
      - `stepBodyInst_preserves_gp_tp_sp`, `execBody_preserves_gp_tp_sp`
      - `execFrame_preserves_gp_tp_and_sp16`, `execNestedFrames_preserves_gp_tp_and_sp16`

    Part 5 — Constructive Negative-Control Counterexamples (Strict Necessity of Each Fix)
      - `neg_unpadded_ptload_violates_congruence_and_traps_mcause4`
      - `neg_rounded_word_loop_overreads_past_data`
      - `neg_min_alloc_reg_3_clobbers_gp_and_tp`
      - `neg_mod4_frame_violates_sp_align16`

    Part 6 — Master End-to-End Soundness Theorem & Executable Target Witnesses

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/McuRv32PtloadCrt0Sound.lean
-/

namespace ZedVerify.McuRv32PtloadCrt0Sound

/-! ============================================================================
    Part 1: Architectural Constants & ELF32 `PT_LOAD` Congruence Padding Algebra
    ============================================================================ -/

/-- ELF32 and RV32 architectural constants matching `zed/backend/mcu_rv32/elf_static_link.zed`,
    `zed/backend/mcu_rv32/rv32_crt0.zed`, `zed/backend/mcu_rv32/isa.zed`, and
    `zed/backend/mcu/codegen.zed`. -/
def EHDR_SIZE : Nat := 52
def PHDR_SIZE : Nat := 32
def PHDR_COUNT : Nat := 2
def HDR_ALIGNED : Nat := 128
def PT_LOAD : Nat := 1
def PF_RX : Nat := 5
def PF_RW : Nat := 6
def WORD_BYTES : Nat := 4
def STACK_ALIGN : Nat := 16
def PHDR_ALIGN_16 : Nat := 16
def PHDR_ALIGN_4096 : Nat := 4096

/-- RISC-V privileged architecture `mcause` exception codes. -/
def MCAUSE_LOAD_MISALIGNED : Nat := 4
def MCAUSE_STORE_MISALIGNED : Nat := 6

/-- RISC-V RV32 psABI architectural register indices (`x0..x31`). -/
def REG_ZERO : Nat := 0
def REG_RA : Nat := 1
def REG_SP : Nat := 2
def REG_GP : Nat := 3
def REG_TP : Nat := 4
def MIN_ALLOC_REG : Nat := 5
def MAX_RV32E_REG : Nat := 15
def MAX_RV32I_REG : Nat := 31

/-- Minimal non-negative padding bytes required after `rawOff` so that the resulting
    file offset `p_offset = rawOff + ptloadPad rawOff vaddr pAlign` satisfies the ELF32
    `PT_LOAD` congruence requirement `p_offset % p_align = p_vaddr % p_align`. -/
def ptloadPad (rawOff vaddr pAlign : Nat) : Nat :=
  if pAlign == 0 then 0 else (pAlign + vaddr % pAlign - rawOff % pAlign) % pAlign

/-- Padded ELF32 segment file offset `p_offset`. -/
def paddedOffset (rawOff vaddr pAlign : Nat) : Nat :=
  rawOff + ptloadPad rawOff vaddr pAlign

/-- For any positive alignment `pAlign`, `ptloadPad` is strictly less than `pAlign`. -/
theorem ptloadPad_lt (rawOff vaddr pAlign : Nat) (ha : pAlign > 0) :
    ptloadPad rawOff vaddr pAlign < pAlign := by
  have hne : (pAlign == 0) = false := by
    cases pAlign with
    | zero => omega
    | succ _ => rfl
  simp only [ptloadPad, hne, Bool.false_eq_true, ↓reduceIte]
  exact Nat.mod_lt _ ha

/-- `paddedOffset` never shrinks the file offset. -/
theorem paddedOffset_ge (rawOff vaddr pAlign : Nat) :
    rawOff ≤ paddedOffset rawOff vaddr pAlign :=
  Nat.le_add_right rawOff (ptloadPad rawOff vaddr pAlign)

/-- Core ELF32 `PT_LOAD` congruence theorem: for any `pAlign > 0`,
    `paddedOffset rawOff vaddr pAlign % pAlign = vaddr % pAlign`. -/
theorem paddedOffset_congruent (rawOff vaddr pAlign : Nat) (ha : pAlign > 0) :
    paddedOffset rawOff vaddr pAlign % pAlign = vaddr % pAlign := by
  have hne : (pAlign == 0) = false := by
    cases pAlign with
    | zero => omega
    | succ _ => rfl
  simp only [paddedOffset, ptloadPad, hne, Bool.false_eq_true, ↓reduceIte]
  have hr : rawOff % pAlign < pAlign := Nat.mod_lt rawOff ha
  have hv : vaddr % pAlign < pAlign := Nat.mod_lt vaddr ha
  have h1 : (rawOff + (pAlign + vaddr % pAlign - rawOff % pAlign) % pAlign) % pAlign =
      (rawOff % pAlign + (pAlign + vaddr % pAlign - rawOff % pAlign)) % pAlign := by
    calc (rawOff + (pAlign + vaddr % pAlign - rawOff % pAlign) % pAlign) % pAlign
        = (rawOff % pAlign + (pAlign + vaddr % pAlign - rawOff % pAlign) % pAlign % pAlign) % pAlign :=
          Nat.add_mod _ _ _
      _ = (rawOff % pAlign + (pAlign + vaddr % pAlign - rawOff % pAlign) % pAlign) % pAlign := by
          rw [Nat.mod_mod]
      _ = (rawOff % pAlign % pAlign + (pAlign + vaddr % pAlign - rawOff % pAlign) % pAlign) % pAlign := by
          rw [Nat.mod_mod]
      _ = (rawOff % pAlign + (pAlign + vaddr % pAlign - rawOff % pAlign)) % pAlign := by
          rw [← Nat.add_mod]
  rw [h1]
  have h2 : rawOff % pAlign + (pAlign + vaddr % pAlign - rawOff % pAlign) =
      pAlign + vaddr % pAlign := by omega
  rw [h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hv]

/-- `ptloadPad` is zero if and only if `rawOff` is already congruent to `vaddr` mod `pAlign`. -/
theorem ptloadPad_eq_zero_iff (rawOff vaddr pAlign : Nat) (ha : pAlign > 0) :
    ptloadPad rawOff vaddr pAlign = 0 ↔ rawOff % pAlign = vaddr % pAlign := by
  have hne : (pAlign == 0) = false := by
    cases pAlign with
    | zero => omega
    | succ _ => rfl
  simp only [ptloadPad, hne, Bool.false_eq_true, ↓reduceIte]
  have hr : rawOff % pAlign < pAlign := Nat.mod_lt rawOff ha
  have hv : vaddr % pAlign < pAlign := Nat.mod_lt vaddr ha
  constructor
  · intro h
    have hdiv : pAlign ∣ (pAlign + vaddr % pAlign - rawOff % pAlign) := Nat.dvd_of_mod_eq_zero h
    rcases hdiv with ⟨q, hq⟩
    cases q with
    | zero =>
      simp only [Nat.mul_zero] at hq
      omega
    | succ q' =>
      cases q' with
      | zero =>
        simp only [Nat.zero_add, Nat.mul_one] at hq
        omega
      | succ q'' =>
        have hmul : pAlign * (q'' + 1 + 1) = pAlign * q'' + pAlign + pAlign := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
  · intro h
    rw [h]
    have hsub : pAlign + vaddr % pAlign - vaddr % pAlign = pAlign := by omega
    rw [hsub, Nat.mod_self]

/-- `ptloadPad` is strictly minimal: no smaller non-negative padding establishes congruence. -/
theorem paddedOffset_minimal (rawOff vaddr pAlign : Nat) (ha : pAlign > 0) :
    ∀ k, k < ptloadPad rawOff vaddr pAlign → (rawOff + k) % pAlign ≠ vaddr % pAlign := by
  intro k hk heq
  have hne : (pAlign == 0) = false := by
    cases pAlign with
    | zero => omega
    | succ _ => rfl
  simp only [ptloadPad, hne, Bool.false_eq_true, ↓reduceIte] at hk
  have hr : rawOff % pAlign < pAlign := Nat.mod_lt rawOff ha
  have hv : vaddr % pAlign < pAlign := Nat.mod_lt vaddr ha
  have hpadLt : (pAlign + vaddr % pAlign - rawOff % pAlign) % pAlign < pAlign := Nat.mod_lt _ ha
  have hkLt : k < pAlign := Nat.lt_trans hk hpadLt
  have hmod : (rawOff % pAlign + k) % pAlign = vaddr % pAlign := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hkLt] at heq
    exact heq
  by_cases hsum : rawOff % pAlign + k < pAlign
  · rw [Nat.mod_eq_of_lt hsum] at hmod
    have hdiff : pAlign + vaddr % pAlign - rawOff % pAlign = pAlign + k := by omega
    rw [hdiff, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hkLt] at hk
    omega
  · have hsum2 : rawOff % pAlign + k - pAlign < pAlign := by omega
    have hsub : (rawOff % pAlign + k) % pAlign = rawOff % pAlign + k - pAlign := by
      have hrewrite : rawOff % pAlign + k = pAlign + (rawOff % pAlign + k - pAlign) := by omega
      calc (rawOff % pAlign + k) % pAlign
          = (pAlign + (rawOff % pAlign + k - pAlign)) % pAlign := by rw [← hrewrite]
        _ = (pAlign % pAlign + (rawOff % pAlign + k - pAlign) % pAlign) % pAlign := Nat.add_mod _ _ _
        _ = (rawOff % pAlign + k - pAlign) % pAlign := by rw [Nat.mod_self, Nat.zero_add, Nat.mod_mod]
        _ = rawOff % pAlign + k - pAlign := Nat.mod_eq_of_lt hsum2
    rw [hsub] at hmod
    have hdiff : pAlign + vaddr % pAlign - rawOff % pAlign = k := by omega
    rw [hdiff, Nat.mod_eq_of_lt hkLt] at hk
    omega

/-- Congruence modulo `pAlign` implies congruence modulo `4` whenever `4 ∣ pAlign`. -/
theorem mod_eq_of_dvd_mod_eq {a b d m : Nat} (hd : d ∣ m) (heq : a % m = b % m) :
    a % d = b % d := by
  rcases hd with ⟨k, rfl⟩
  have ha : (a % (d * k)) % d = a % d := Nat.mod_mul_right_mod a d k
  have hb : (b % (d * k)) % d = b % d := Nat.mod_mul_right_mod b d k
  rw [← ha, ← hb, heq]

/-- Whenever `4 ∣ pAlign` and `pAlign > 0`, `paddedOffset` preserves alignment modulo 4. -/
theorem paddedOffset_mod4_eq (rawOff vaddr pAlign : Nat) (h4 : 4 ∣ pAlign) (ha : pAlign > 0) :
    paddedOffset rawOff vaddr pAlign % 4 = vaddr % 4 :=
  mod_eq_of_dvd_mod_eq h4 (paddedOffset_congruent rawOff vaddr pAlign ha)

/-- Whenever `4 ∣ pAlign`, `pAlign > 0`, and `vaddr % 4 = 0`, `paddedOffset` is 4-byte aligned. -/
theorem paddedOffset_word_aligned (rawOff vaddr pAlign : Nat)
    (h4 : 4 ∣ pAlign) (ha : pAlign > 0) (hv4 : vaddr % 4 = 0) :
    paddedOffset rawOff vaddr pAlign % 4 = 0 := by
  rw [paddedOffset_mod4_eq rawOff vaddr pAlign h4 ha, hv4]

/-- Consequently, `data_lma = flashBase + paddedOffset rawOff sramBase pAlign` is 4-byte aligned
    whenever `flashBase % 4 = 0`, `sramBase % 4 = 0`, `4 ∣ pAlign`, and `pAlign > 0`. -/
theorem data_lma_word_aligned (flashBase sramBase rawOff pAlign : Nat)
    (hf4 : flashBase % 4 = 0) (hs4 : sramBase % 4 = 0)
    (h4 : 4 ∣ pAlign) (ha : pAlign > 0) :
    (flashBase + paddedOffset rawOff sramBase pAlign) % 4 = 0 := by
  rw [Nat.add_mod, hf4, paddedOffset_word_aligned rawOff sramBase pAlign h4 ha hs4]

/-! ============================================================================
    Part 2: ELF32 Dual-`PT_LOAD` Segment Layout & Disjointness
    ============================================================================ -/

/-- Model of a 32-byte ELF32 `PT_LOAD` program header entry. -/
structure PtLoadPhdr where
  pType   : Nat
  pOffset : Nat
  pVaddr  : Nat
  pPaddr  : Nat
  pFilesz : Nat
  pMemsz  : Nat
  pFlags  : Nat
  pAlign  : Nat
  deriving Repr, DecidableEq

/-- ELF32 `PT_LOAD` structural validity predicate (SysV gABI §5):
    `p_type = PT_LOAD`, `p_align > 0`, `p_offset % p_align = p_vaddr % p_align`,
    and `p_filesz ≤ p_memsz`. -/
def ptLoadSpecValid (ph : PtLoadPhdr) : Prop :=
  ph.pType = PT_LOAD ∧
  ph.pAlign > 0 ∧
  ph.pOffset % ph.pAlign = ph.pVaddr % ph.pAlign ∧
  ph.pFilesz ≤ ph.pMemsz

/-- Complete dual-`PT_LOAD` ELF32 layout for an RV32 MCU firmware image. -/
structure Elf32McuLayout where
  rxPhdr   : PtLoadPhdr
  rwPhdr   : PtLoadPhdr
  padBytes : Nat
  deriving Repr, DecidableEq

/-- Constructs the congruence-padded dual-`PT_LOAD` ELF32 layout:
    - Segment 0 (Flash RX): `p_offset = 0`, `p_vaddr = p_paddr = flashBase`, `p_filesz = rxFilesz`
    - Segment 1 (SRAM RW): `p_offset = paddedOffset rxFilesz sramBase pAlign`,
      `p_vaddr = sramBase`, `p_paddr = flashBase + p_offset` (Flash LMA),
      `p_filesz = dataLen`, `p_memsz = dataLen + bssBytes`. -/
def buildElf32McuLayout
    (flashBase sramBase rxFilesz dataLen bssBytes pAlign : Nat) : Elf32McuLayout :=
  let pad := ptloadPad rxFilesz sramBase pAlign
  let dataOff := rxFilesz + pad
  let dataLma := flashBase + dataOff
  let rx : PtLoadPhdr := {
    pType   := PT_LOAD
    pOffset := 0
    pVaddr  := flashBase
    pPaddr  := flashBase
    pFilesz := rxFilesz
    pMemsz  := rxFilesz
    pFlags  := PF_RX
    pAlign  := pAlign
  }
  let rw : PtLoadPhdr := {
    pType   := PT_LOAD
    pOffset := dataOff
    pVaddr  := sramBase
    pPaddr  := dataLma
    pFilesz := dataLen
    pMemsz  := dataLen + bssBytes
    pFlags  := PF_RW
    pAlign  := pAlign
  }
  { rxPhdr := rx, rwPhdr := rw, padBytes := pad }

/-- Flash RX `PT_LOAD` segment satisfies the ELF32 spec when `flashBase % pAlign = 0`. -/
theorem rxPhdr_spec_valid (flashBase sramBase rxFilesz dataLen bssBytes pAlign : Nat)
    (ha : pAlign > 0) (hfAlign : flashBase % pAlign = 0) :
    ptLoadSpecValid (buildElf32McuLayout flashBase sramBase rxFilesz dataLen bssBytes pAlign).rxPhdr := by
  refine ⟨rfl, ha, ?_, Nat.le_refl _⟩
  simp [buildElf32McuLayout, hfAlign]

/-- SRAM RW `PT_LOAD` segment ALWAYS satisfies the ELF32 spec for any `pAlign > 0`,
    regardless of the unpadded `rxFilesz` (`.text` + `.rodata` length). -/
theorem rwPhdr_spec_valid (flashBase sramBase rxFilesz dataLen bssBytes pAlign : Nat)
    (ha : pAlign > 0) :
    ptLoadSpecValid (buildElf32McuLayout flashBase sramBase rxFilesz dataLen bssBytes pAlign).rwPhdr := by
  refine ⟨rfl, ha, ?_, Nat.le_add_right dataLen bssBytes⟩
  exact paddedOffset_congruent rxFilesz sramBase pAlign ha

/-- The RX and RW file extents in the ELF32 image are strictly non-overlapping. -/
theorem rwPhdr_file_disjoint_from_rx (flashBase sramBase rxFilesz dataLen bssBytes pAlign : Nat) :
    let layout := buildElf32McuLayout flashBase sramBase rxFilesz dataLen bssBytes pAlign
    layout.rxPhdr.pOffset + layout.rxPhdr.pFilesz ≤ layout.rwPhdr.pOffset := by
  simp only [buildElf32McuLayout, Nat.zero_add]
  exact Nat.le_add_right rxFilesz _

/-- The RW segment's Flash LMA (`p_paddr`) is 4-byte aligned whenever `flashBase`, `sramBase`,
    and `pAlign` are 4-byte aligned (`pAlign > 0`). -/
theorem rwPhdr_lma_aligned4 (flashBase sramBase rxFilesz dataLen bssBytes pAlign : Nat)
    (hf4 : flashBase % 4 = 0) (hs4 : sramBase % 4 = 0)
    (h4 : 4 ∣ pAlign) (ha : pAlign > 0) :
    (buildElf32McuLayout flashBase sramBase rxFilesz dataLen bssBytes pAlign).rwPhdr.pPaddr % 4 = 0 :=
  data_lma_word_aligned flashBase sramBase rxFilesz pAlign hf4 hs4 h4 ha

/-- The RW segment's SRAM VMA (`p_vaddr`) is 4-byte aligned whenever `sramBase % 4 = 0`. -/
theorem rwPhdr_vma_aligned4 (flashBase sramBase rxFilesz dataLen bssBytes pAlign : Nat)
    (hs4 : sramBase % 4 = 0) :
    (buildElf32McuLayout flashBase sramBase rxFilesz dataLen bssBytes pAlign).rwPhdr.pVaddr % 4 = 0 :=
  hs4

/-! ============================================================================
    Part 3: Strict-Alignment RV32 Memory Semantics & `rv32_crt0` Copy Soundness
    (Audit #20 P0-3)
    ============================================================================ -/

/-- Byte-addressable memory image (`address → byte`). -/
abbrev ByteMem := Nat → Nat

/-- Write one byte at `addr` in `m`. -/
def writeByte (m : ByteMem) (addr val : Nat) : ByteMem :=
  fun a => if a = addr then val else m a

/-- Write a 4-byte little-endian word `(b0, b1, b2, b3)` at `addr..addr+3`. -/
def writeWord4 (m : ByteMem) (addr b0 b1 b2 b3 : Nat) : ByteMem :=
  writeByte (writeByte (writeByte (writeByte m addr b0) (addr + 1) b1) (addr + 2) b2) (addr + 3) b3

/-- Hardware trap kinds for strict RV32I/E cores (no hardware misaligned-access support)
    plus memory-bounds violation traps for `.data`/`.bss` region safety. -/
inductive Rv32MemTrap where
  | loadMisaligned   -- mcause = 4 (Load address misaligned)
  | storeMisaligned  -- mcause = 6 (Store/AMO address misaligned)
  | outOfBoundsRead  -- read past end of `.data` Flash LMA image
  | outOfBoundsWrite -- write past end of `.data`/`.bss` SRAM region
  deriving Repr, DecidableEq

/-- Maps architectural alignment traps to their RISC-V `mcause` exception code. -/
def trapMcause : Rv32MemTrap → Nat
  | .loadMisaligned   => MCAUSE_LOAD_MISALIGNED
  | .storeMisaligned  => MCAUSE_STORE_MISALIGNED
  | .outOfBoundsRead  => 5  -- Load access fault
  | .outOfBoundsWrite => 7  -- Store/AMO access fault

/-- Strict RV32I `LW` semantics with alignment (`addr % 4 = 0`, else `mcause = 4`)
    and `.data` LMA bounds check (`[lmaBase, lmaBase + dataLen)`). -/
def strictLw (flash : ByteMem) (lmaBase dataLen addr : Nat) :
    Except Rv32MemTrap (Nat × Nat × Nat × Nat) :=
  if addr % 4 != 0 then
    .error .loadMisaligned
  else if addr < lmaBase || addr + 4 > lmaBase + dataLen then
    .error .outOfBoundsRead
  else
    .ok (flash addr, flash (addr + 1), flash (addr + 2), flash (addr + 3))

/-- Strict RV32I `SW` semantics with alignment (`addr % 4 = 0`, else `mcause = 6`)
    and SRAM bounds check (`[vmaBase, vmaBase + regionLen)`). -/
def strictSw (sram : ByteMem) (vmaBase regionLen addr : Nat) (w : Nat × Nat × Nat × Nat) :
    Except Rv32MemTrap ByteMem :=
  if addr % 4 != 0 then
    .error .storeMisaligned
  else if addr < vmaBase || addr + 4 > vmaBase + regionLen then
    .error .outOfBoundsWrite
  else
    .ok (writeWord4 sram addr w.1 w.2.1 w.2.2.1 w.2.2.2)

/-- Strict RV32I `LBU` semantics (1-byte load: always naturally aligned, never `mcause = 4`,
    checked against `[lmaBase, lmaBase + dataLen)`). -/
def strictLbu (flash : ByteMem) (lmaBase dataLen addr : Nat) : Except Rv32MemTrap Nat :=
  if addr < lmaBase || addr ≥ lmaBase + dataLen then
    .error .outOfBoundsRead
  else
    .ok (flash addr)

/-- Strict RV32I `SB` semantics (1-byte store: always naturally aligned, never `mcause = 6`,
    checked against `[vmaBase, vmaBase + regionLen)`). -/
def strictSb (sram : ByteMem) (vmaBase regionLen addr val : Nat) : Except Rv32MemTrap ByteMem :=
  if addr < vmaBase || addr ≥ vmaBase + regionLen then
    .error .outOfBoundsWrite
  else
    .ok (writeByte sram addr val)

/-- Phase 1 of `rv32_crt0` `.data` copy: copies `nWords` aligned 4-byte words via `LW`/`SW`
    starting at `lmaBase` → `vmaBase`. -/
def crt0CopyWordsAux (flash sram : ByteMem) (lmaBase vmaBase dataLen : Nat) :
    Nat → Except Rv32MemTrap ByteMem
  | 0 => .ok sram
  | k + 1 => do
    let s1 ← crt0CopyWordsAux flash sram lmaBase vmaBase dataLen k
    let off := 4 * k
    let w ← strictLw flash lmaBase dataLen (lmaBase + off)
    strictSw s1 vmaBase dataLen (vmaBase + off) w

/-- Phase 2 of `rv32_crt0` `.data` copy: copies `nTail` trailing bytes (`dataLen % 4 < 4`)
    starting at offset `startOff` via `LBU`/`SB`. -/
def crt0CopyTailAux (flash sram : ByteMem) (lmaBase vmaBase dataLen startOff : Nat) :
    Nat → Except Rv32MemTrap ByteMem
  | 0 => .ok sram
  | j + 1 => do
    let s1 ← crt0CopyTailAux flash sram lmaBase vmaBase dataLen startOff j
    let off := startOff + j
    let b ← strictLbu flash lmaBase dataLen (lmaBase + off)
    strictSb s1 vmaBase dataLen (vmaBase + off) b

/-- Complete `rv32_crt0` `.data` copy: aligned 4-byte word loop (`dataLen / 4` words)
    followed by exact byte tail loop (`dataLen % 4` bytes). -/
def crt0CopyData (flash sram : ByteMem) (lmaBase vmaBase dataLen : Nat) :
    Except Rv32MemTrap ByteMem := do
  let nWords := dataLen / 4
  let wordBytes := 4 * nWords
  let tailBytes := dataLen % 4
  let s1 ← crt0CopyWordsAux flash sram lmaBase vmaBase dataLen nWords
  crt0CopyTailAux flash s1 lmaBase vmaBase dataLen wordBytes tailBytes

/-- Exact partition identity: `4 * (dataLen / 4) + dataLen % 4 = dataLen`. -/
theorem word_tail_partition (dataLen : Nat) :
    4 * (dataLen / 4) + dataLen % 4 = dataLen :=
  Nat.div_add_mod dataLen 4

/-- Helper: `writeWord4` sets each of the 4 bytes at `addr..addr+3` and preserves all others. -/
theorem writeWord4_read (m : ByteMem) (addr b0 b1 b2 b3 a : Nat) :
    writeWord4 m addr b0 b1 b2 b3 a =
      if a = addr + 3 then b3
      else if a = addr + 2 then b2
      else if a = addr + 1 then b1
      else if a = addr then b0
      else m a := by
  simp [writeWord4, writeByte]

/-- Phase 1 (`crt0CopyWordsAux`) never traps and copies bytes `[0, 4*n)` exactly when
    `lmaBase % 4 = 0`, `vmaBase % 4 = 0`, and `4 * n ≤ dataLen`. -/
theorem crt0CopyWordsAux_sound (flash sram : ByteMem) (lmaBase vmaBase dataLen n : Nat)
    (hl4 : lmaBase % 4 = 0) (hv4 : vmaBase % 4 = 0) (hbound : 4 * n ≤ dataLen) :
    ∃ s', crt0CopyWordsAux flash sram lmaBase vmaBase dataLen n = .ok s' ∧
      (∀ i, i < 4 * n → s' (vmaBase + i) = flash (lmaBase + i)) ∧
      (∀ a, a < vmaBase ∨ a ≥ vmaBase + 4 * n → s' a = sram a) := by
  induction n with
  | zero =>
    refine ⟨sram, rfl, ?_, ?_⟩
    · intro i hi; omega
    · intro a _; rfl
  | succ k ih =>
    have hbk : 4 * k ≤ dataLen := by omega
    rcases ih hbk with ⟨s1, hs1, hcopy1, hframe1⟩
    have hlw : strictLw flash lmaBase dataLen (lmaBase + 4 * k) =
        .ok (flash (lmaBase + 4 * k), flash (lmaBase + 4 * k + 1),
             flash (lmaBase + 4 * k + 2), flash (lmaBase + 4 * k + 3)) := by
      unfold strictLw
      have h2 : (lmaBase + 4 * k < lmaBase || lmaBase + 4 * k + 4 > lmaBase + dataLen) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp [hl4, h2]
    let w := (flash (lmaBase + 4 * k), flash (lmaBase + 4 * k + 1),
              flash (lmaBase + 4 * k + 2), flash (lmaBase + 4 * k + 3))
    let s2 := writeWord4 s1 (vmaBase + 4 * k) w.1 w.2.1 w.2.2.1 w.2.2.2
    have hsw : strictSw s1 vmaBase dataLen (vmaBase + 4 * k) w = .ok s2 := by
      unfold strictSw
      have h2 : (vmaBase + 4 * k < vmaBase || vmaBase + 4 * k + 4 > vmaBase + dataLen) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp [hv4, h2, s2]
    refine ⟨s2, ?_, ?_, ?_⟩
    · simp only [crt0CopyWordsAux, bind, Except.bind, hs1, hlw]
      exact hsw
    · intro i hi
      by_cases hlt : i < 4 * k
      · have hne0 : vmaBase + i ≠ vmaBase + 4 * k := by omega
        have hne1 : vmaBase + i ≠ vmaBase + 4 * k + 1 := by omega
        have hne2 : vmaBase + i ≠ vmaBase + 4 * k + 2 := by omega
        have hne3 : vmaBase + i ≠ vmaBase + 4 * k + 3 := by omega
        simp only [s2, writeWord4_read, hne3, hne2, hne1, hne0, ↓reduceIte]
        exact hcopy1 i hlt
      · have hrem : i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3 := by omega
        rcases hrem with rfl | rfl | rfl | rfl
        · simp [s2, w, writeWord4_read]
        · have heq1 : vmaBase + (4 * k + 1) = vmaBase + 4 * k + 1 := by omega
          have hl1 : lmaBase + (4 * k + 1) = lmaBase + 4 * k + 1 := by omega
          simp [s2, w, writeWord4_read, heq1, hl1]
        · have heq2 : vmaBase + (4 * k + 2) = vmaBase + 4 * k + 2 := by omega
          have hl2 : lmaBase + (4 * k + 2) = lmaBase + 4 * k + 2 := by omega
          simp [s2, w, writeWord4_read, heq2, hl2]
        · have heq3 : vmaBase + (4 * k + 3) = vmaBase + 4 * k + 3 := by omega
          have hl3 : lmaBase + (4 * k + 3) = lmaBase + 4 * k + 3 := by omega
          simp [s2, w, writeWord4_read, heq3, hl3]
    · intro a ha
      have hne0 : a ≠ vmaBase + 4 * k := by omega
      have hne1 : a ≠ vmaBase + 4 * k + 1 := by omega
      have hne2 : a ≠ vmaBase + 4 * k + 2 := by omega
      have hne3 : a ≠ vmaBase + 4 * k + 3 := by omega
      simp only [s2, writeWord4_read, hne3, hne2, hne1, hne0, ↓reduceIte]
      apply hframe1
      omega

/-- Phase 2 (`crt0CopyTailAux`) never traps (ZERO `mcause = 4`, ZERO OOB) and copies
    bytes `[startOff, startOff + m)` exactly when `startOff + m ≤ dataLen`. -/
theorem crt0CopyTailAux_sound (flash sram : ByteMem) (lmaBase vmaBase dataLen startOff m : Nat)
    (hbound : startOff + m ≤ dataLen) :
    ∃ s', crt0CopyTailAux flash sram lmaBase vmaBase dataLen startOff m = .ok s' ∧
      (∀ j, j < m → s' (vmaBase + (startOff + j)) = flash (lmaBase + (startOff + j))) ∧
      (∀ a, a < vmaBase + startOff ∨ a ≥ vmaBase + startOff + m → s' a = sram a) := by
  induction m with
  | zero =>
    refine ⟨sram, rfl, ?_, ?_⟩
    · intro j hj; omega
    · intro a _; rfl
  | succ k ih =>
    have hbk : startOff + k ≤ dataLen := by omega
    rcases ih hbk with ⟨s1, hs1, hcopy1, hframe1⟩
    have hlbu : strictLbu flash lmaBase dataLen (lmaBase + (startOff + k)) =
        .ok (flash (lmaBase + (startOff + k))) := by
      unfold strictLbu
      have hlt : startOff + k < dataLen := by omega
      simp [hlt]
    let s2 := writeByte s1 (vmaBase + (startOff + k)) (flash (lmaBase + (startOff + k)))
    have hsb : strictSb s1 vmaBase dataLen (vmaBase + (startOff + k))
        (flash (lmaBase + (startOff + k))) = .ok s2 := by
      unfold strictSb
      have hlt : startOff + k < dataLen := by omega
      simp [hlt, s2]
    refine ⟨s2, ?_, ?_, ?_⟩
    · simp only [crt0CopyTailAux, bind, Except.bind, hs1, hlbu, hsb]
    · intro j hj
      by_cases hlt : j < k
      · have hne : vmaBase + (startOff + j) ≠ vmaBase + (startOff + k) := by omega
        simp only [s2, writeByte, hne, ↓reduceIte]
        exact hcopy1 j hlt
      · have heq : j = k := by omega
        subst heq
        simp [s2, writeByte]
    · intro a ha
      have hne : a ≠ vmaBase + (startOff + k) := by omega
      simp only [s2, writeByte, hne, ↓reduceIte]
      apply hframe1
      omega

/-- **Master P0-3 Theorem**: Given ELF32 `PT_LOAD`-padded `layout`, `rv32_crt0`'s word + byte-tail
    `.data` copy (`crt0CopyData`) NEVER traps (ZERO `mcause = 4` unaligned `LW`, ZERO `mcause = 6`
    unaligned `SW`, ZERO out-of-bounds over-reads/over-writes past `.data`), copies every byte
    `i < dataLen` identically from Flash LMA to SRAM VMA, and leaves all SRAM outside
    `[sramBase, sramBase + dataLen)` completely untouched. -/
theorem crt0CopyData_sound
    (flash sram : ByteMem)
    (flashBase sramBase rxFilesz dataLen bssBytes pAlign : Nat)
    (hf4 : flashBase % 4 = 0) (hs4 : sramBase % 4 = 0)
    (h4 : 4 ∣ pAlign) (ha : pAlign > 0) :
    let layout := buildElf32McuLayout flashBase sramBase rxFilesz dataLen bssBytes pAlign
    ∃ s', crt0CopyData flash sram layout.rwPhdr.pPaddr layout.rwPhdr.pVaddr dataLen = .ok s' ∧
      (∀ i, i < dataLen → s' (sramBase + i) = flash (layout.rwPhdr.pPaddr + i)) ∧
      (∀ a, a < sramBase ∨ a ≥ sramBase + dataLen → s' a = sram a) := by
  intro layout
  have hl4 : layout.rwPhdr.pPaddr % 4 = 0 :=
    rwPhdr_lma_aligned4 flashBase sramBase rxFilesz dataLen bssBytes pAlign hf4 hs4 h4 ha
  have hv4 : layout.rwPhdr.pVaddr % 4 = 0 := hs4
  have hpart : 4 * (dataLen / 4) + dataLen % 4 = dataLen := word_tail_partition dataLen
  have hwBound : 4 * (dataLen / 4) ≤ dataLen := by omega
  rcases crt0CopyWordsAux_sound flash sram layout.rwPhdr.pPaddr layout.rwPhdr.pVaddr
      dataLen (dataLen / 4) hl4 hv4 hwBound with ⟨s1, hs1, hcopy1, hframe1⟩
  rcases crt0CopyTailAux_sound flash s1 layout.rwPhdr.pPaddr layout.rwPhdr.pVaddr
      dataLen (4 * (dataLen / 4)) (dataLen % 4) (Nat.le_of_eq hpart) with ⟨s2, hs2, hcopy2, hframe2⟩
  refine ⟨s2, ?_, ?_, ?_⟩
  · simp only [crt0CopyData, bind, Except.bind, hs1, hs2]
  · intro i hi
    have hvEq : layout.rwPhdr.pVaddr = sramBase := rfl
    by_cases hlt : i < 4 * (dataLen / 4)
    · have hkeep : s2 (sramBase + i) = s1 (sramBase + i) := by
        apply hframe2
        rw [hvEq]; omega
      rw [hkeep]
      have hc := hcopy1 i hlt
      rw [hvEq] at hc
      exact hc
    · have hj : i - 4 * (dataLen / 4) < dataLen % 4 := by omega
      have hidx : 4 * (dataLen / 4) + (i - 4 * (dataLen / 4)) = i := by omega
      have hc := hcopy2 (i - 4 * (dataLen / 4)) hj
      rw [hvEq, hidx] at hc
      exact hc
  · intro a haOut
    have hvEq : layout.rwPhdr.pVaddr = sramBase := rfl
    have h2 : s2 a = s1 a := by
      apply hframe2
      rw [hvEq]; omega
    have h1 : s1 a = sram a := by
      apply hframe1
      rw [hvEq]; omega
    rw [h2, h1]

/-- Phase 1 of `rv32_crt0` `.bss` zeroing: zeroes `nWords` aligned 4-byte words via `SW x0`. -/
def crt0ZeroWordsAux (sram : ByteMem) (bssBase bssLen : Nat) :
    Nat → Except Rv32MemTrap ByteMem
  | 0 => .ok sram
  | k + 1 => do
    let s1 ← crt0ZeroWordsAux sram bssBase bssLen k
    strictSw s1 bssBase bssLen (bssBase + 4 * k) (0, 0, 0, 0)

/-- Phase 2 of `rv32_crt0` `.bss` zeroing: zeroes `nTail` trailing bytes via `SB x0`. -/
def crt0ZeroTailAux (sram : ByteMem) (bssBase bssLen startOff : Nat) :
    Nat → Except Rv32MemTrap ByteMem
  | 0 => .ok sram
  | j + 1 => do
    let s1 ← crt0ZeroTailAux sram bssBase bssLen startOff j
    strictSb s1 bssBase bssLen (bssBase + (startOff + j)) 0

/-- Complete `rv32_crt0` `.bss` zeroing: word loop + exact byte tail. -/
def crt0ZeroBss (sram : ByteMem) (bssBase bssLen : Nat) : Except Rv32MemTrap ByteMem := do
  let s1 ← crt0ZeroWordsAux sram bssBase bssLen (bssLen / 4)
  crt0ZeroTailAux s1 bssBase bssLen (4 * (bssLen / 4)) (bssLen % 4)

/-- Word-zeroing phase of `.bss` never traps and zeroes `[0, 4*n)` when `bssBase % 4 = 0`. -/
theorem crt0ZeroWordsAux_sound (sram : ByteMem) (bssBase bssLen n : Nat)
    (hb4 : bssBase % 4 = 0) (hbound : 4 * n ≤ bssLen) :
    ∃ s', crt0ZeroWordsAux sram bssBase bssLen n = .ok s' ∧
      (∀ i, i < 4 * n → s' (bssBase + i) = 0) ∧
      (∀ a, a < bssBase ∨ a ≥ bssBase + 4 * n → s' a = sram a) := by
  induction n with
  | zero =>
    refine ⟨sram, rfl, ?_, ?_⟩
    · intro i hi; omega
    · intro a _; rfl
  | succ k ih =>
    rcases ih (by omega) with ⟨s1, hs1, hz1, hf1⟩
    let s2 := writeWord4 s1 (bssBase + 4 * k) 0 0 0 0
    have hsw : strictSw s1 bssBase bssLen (bssBase + 4 * k) (0, 0, 0, 0) = .ok s2 := by
      unfold strictSw
      have h2 : (bssBase + 4 * k < bssBase || bssBase + 4 * k + 4 > bssBase + bssLen) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp [hb4, h2, s2]
    refine ⟨s2, ?_, ?_, ?_⟩
    · simp only [crt0ZeroWordsAux, bind, Except.bind, hs1, hsw]
    · intro i hi
      by_cases hlt : i < 4 * k
      · have hne0 : bssBase + i ≠ bssBase + 4 * k := by omega
        have hne1 : bssBase + i ≠ bssBase + 4 * k + 1 := by omega
        have hne2 : bssBase + i ≠ bssBase + 4 * k + 2 := by omega
        have hne3 : bssBase + i ≠ bssBase + 4 * k + 3 := by omega
        simp only [s2, writeWord4_read, hne3, hne2, hne1, hne0, ↓reduceIte]
        exact hz1 i hlt
      · have hrem : i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3 := by omega
        rcases hrem with rfl | rfl | rfl | rfl <;> simp [s2, writeWord4_read] <;> omega
    · intro a ha
      have hne0 : a ≠ bssBase + 4 * k := by omega
      have hne1 : a ≠ bssBase + 4 * k + 1 := by omega
      have hne2 : a ≠ bssBase + 4 * k + 2 := by omega
      have hne3 : a ≠ bssBase + 4 * k + 3 := by omega
      simp only [s2, writeWord4_read, hne3, hne2, hne1, hne0, ↓reduceIte]
      exact hf1 a (by omega)

/-- Byte-tail zeroing phase of `.bss` never traps and zeroes `[startOff, startOff + m)`. -/
theorem crt0ZeroTailAux_sound (sram : ByteMem) (bssBase bssLen startOff m : Nat)
    (hbound : startOff + m ≤ bssLen) :
    ∃ s', crt0ZeroTailAux sram bssBase bssLen startOff m = .ok s' ∧
      (∀ j, j < m → s' (bssBase + (startOff + j)) = 0) ∧
      (∀ a, a < bssBase + startOff ∨ a ≥ bssBase + startOff + m → s' a = sram a) := by
  induction m with
  | zero =>
    refine ⟨sram, rfl, ?_, ?_⟩
    · intro j hj; omega
    · intro a _; rfl
  | succ k ih =>
    rcases ih (by omega) with ⟨s1, hs1, hz1, hf1⟩
    let s2 := writeByte s1 (bssBase + (startOff + k)) 0
    have hsb : strictSb s1 bssBase bssLen (bssBase + (startOff + k)) 0 = .ok s2 := by
      unfold strictSb
      have hlt : startOff + k < bssLen := by omega
      simp [hlt, s2]
    refine ⟨s2, ?_, ?_, ?_⟩
    · simp only [crt0ZeroTailAux, bind, Except.bind, hs1, hsb]
    · intro j hj
      by_cases hlt : j < k
      · have hne : bssBase + (startOff + j) ≠ bssBase + (startOff + k) := by omega
        simp only [s2, writeByte, hne, ↓reduceIte]
        exact hz1 j hlt
      · have heq : j = k := by omega
        subst heq; simp [s2, writeByte]
    · intro a ha
      have hne : a ≠ bssBase + (startOff + k) := by omega
      simp only [s2, writeByte, hne, ↓reduceIte]
      exact hf1 a (by omega)

/-- End-to-end `.bss` zeroing soundness: ZERO traps, exact zeroing of `[bssBase, bssBase + bssLen)`,
    and exact preservation of all SRAM outside `.bss`. -/
theorem crt0ZeroBss_sound (sram : ByteMem) (bssBase bssLen : Nat) (hb4 : bssBase % 4 = 0) :
    ∃ s', crt0ZeroBss sram bssBase bssLen = .ok s' ∧
      (∀ i, i < bssLen → s' (bssBase + i) = 0) ∧
      (∀ a, a < bssBase ∨ a ≥ bssBase + bssLen → s' a = sram a) := by
  have hpart : 4 * (bssLen / 4) + bssLen % 4 = bssLen := word_tail_partition bssLen
  rcases crt0ZeroWordsAux_sound sram bssBase bssLen (bssLen / 4) hb4 (by omega) with ⟨s1, hs1, hz1, hf1⟩
  rcases crt0ZeroTailAux_sound s1 bssBase bssLen (4 * (bssLen / 4)) (bssLen % 4)
      (Nat.le_of_eq hpart) with ⟨s2, hs2, hz2, hf2⟩
  refine ⟨s2, ?_, ?_, ?_⟩
  · simp only [crt0ZeroBss, bind, Except.bind, hs1, hs2]
  · intro i hi
    by_cases hlt : i < 4 * (bssLen / 4)
    · rw [hf2 (bssBase + i) (by omega)]
      exact hz1 i hlt
    · have hj : i - 4 * (bssLen / 4) < bssLen % 4 := by omega
      have hidx : 4 * (bssLen / 4) + (i - 4 * (bssLen / 4)) = i := by omega
      have hz := hz2 (i - 4 * (bssLen / 4)) hj
      rw [hidx] at hz
      exact hz
  · intro a ha
    rw [hf2 a (by omega), hf1 a (by omega)]

/-! ============================================================================
    Part 4: RV32 psABI Register Allocator Reservation (`gp`/`tp`) &
            16-Byte Stack Frame Alignment (`sp % 16 = 0`) (Audit #20 P0-4)
    ============================================================================ -/

/-- Supported RV32 register-file profiles (`RV32I` = 32 GPRs, `RV32E` = 16 GPRs). -/
inductive Rv32RegProfile where
  | rv32i
  | rv32e
  deriving Repr, DecidableEq

/-- Maximum architectural GPR index for a given RV32 profile. -/
def Rv32RegProfile.maxReg : Rv32RegProfile → Nat
  | .rv32i => MAX_RV32I_REG
  | .rv32e => MAX_RV32E_REG

/-- RV32 psABI reserved register predicate: `x0 (zero)`, `x1 (ra)`, `x2 (sp)`,
    `x3 (gp)`, and `x4 (tp)` are strictly reserved and never allocatable as general
    destination registers. -/
def isReservedReg (r : Nat) : Bool :=
  r < MIN_ALLOC_REG

/-- RV32 psABI allocatable register predicate: `5 ≤ r ≤ prof.maxReg`. -/
def isAllocatableReg (prof : Rv32RegProfile) (r : Nat) : Bool :=
  MIN_ALLOC_REG ≤ r && r ≤ prof.maxReg

/-- `x3 (gp)` and `x4 (tp)` are reserved registers. -/
theorem reserved_includes_gp_tp :
    isReservedReg REG_GP = true ∧ isReservedReg REG_TP = true := by
  decide

/-- An allocatable register is NEVER `x3 (gp)`. -/
theorem allocatable_never_gp (prof : Rv32RegProfile) (r : Nat)
    (h : isAllocatableReg prof r = true) : r ≠ REG_GP := by
  unfold isAllocatableReg MIN_ALLOC_REG at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold REG_GP
  omega

/-- An allocatable register is NEVER `x4 (tp)`. -/
theorem allocatable_never_tp (prof : Rv32RegProfile) (r : Nat)
    (h : isAllocatableReg prof r = true) : r ≠ REG_TP := by
  unfold isAllocatableReg MIN_ALLOC_REG at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold REG_TP
  omega

/-- An allocatable register is NEVER `x2 (sp)`, `x1 (ra)`, or `x0 (zero)`. -/
theorem allocatable_never_zero_ra_sp (prof : Rv32RegProfile) (r : Nat)
    (h : isAllocatableReg prof r = true) :
    r ≠ REG_ZERO ∧ r ≠ REG_RA ∧ r ≠ REG_SP := by
  unfold isAllocatableReg MIN_ALLOC_REG at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold REG_ZERO REG_RA REG_SP
  omega

/-- Allocatable and reserved register sets are strictly disjoint. -/
theorem allocatable_disjoint_reserved (prof : Rv32RegProfile) (r : Nat)
    (h : isAllocatableReg prof r = true) : isReservedReg r = false := by
  simp only [isAllocatableReg, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [isReservedReg, decide_eq_false_iff_not]
  omega

/-- Rounds a non-negative byte size up to the nearest 16-byte RV32 psABI stack boundary. -/
def rv32Align16 (bytes : Nat) : Nat :=
  if bytes % STACK_ALIGN == 0 then bytes else bytes + (STACK_ALIGN - bytes % STACK_ALIGN)

/-- `rv32Align16` always produces a multiple of 16. -/
theorem rv32Align16_mod16 (bytes : Nat) : rv32Align16 bytes % 16 = 0 := by
  unfold rv32Align16 STACK_ALIGN
  by_cases h : bytes % 16 = 0
  · simp [h]
  · have hne : (bytes % 16 == 0) = false := by simp [h]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    omega

/-- `rv32Align16` never shrinks the requested frame size. -/
theorem rv32Align16_ge (bytes : Nat) : bytes ≤ rv32Align16 bytes := by
  unfold rv32Align16 STACK_ALIGN
  by_cases h : bytes % 16 = 0
  · simp [h]
  · have hne : (bytes % 16 == 0) = false := by simp [h]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    omega

/-- `rv32Align16` adds strictly fewer than 16 padding bytes. -/
theorem rv32Align16_lt_add16 (bytes : Nat) : rv32Align16 bytes < bytes + 16 := by
  unfold rv32Align16 STACK_ALIGN
  by_cases h : bytes % 16 = 0
  · simp [h]
  · have hne : (bytes % 16 == 0) = false := by simp [h]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    omega

/-- RV32 machine state for function-frame register and stack-pointer verification. -/
structure Rv32CpuState where
  regs : Nat → Int
  sp   : Nat
  mem  : Nat → Int

/-- Update architectural GPR `rd` (writing `x0` is a hardware no-op). -/
def setReg (st : Rv32CpuState) (rd : Nat) (v : Int) : Rv32CpuState :=
  if rd == REG_ZERO then st
  else { st with regs := fun r => if r = rd then v else st.regs r }

/-- Update stack word at `addr` in memory. -/
def setMemWord (st : Rv32CpuState) (addr : Nat) (v : Int) : Rv32CpuState :=
  { st with mem := fun a => if a = addr then v else st.mem a }

/-- Body instructions emitted by the RV32 MCU code generator (`zed/backend/mcu/codegen.zed`). -/
inductive Rv32BodyInst where
  | alu        (rd rs1 rs2 : Nat) (fn : Int → Int → Int)
  | aluImm     (rd rs1 : Nat) (imm : Int) (fn : Int → Int → Int)
  | loadFrame  (rd slotWord : Nat)
  | storeFrame (rs2 slotWord : Nat)

/-- Register allocator + frame-slot legality check for an RV32 body instruction:
    every destination register `rd` MUST satisfy `isAllocatableReg prof rd` (`≥ 5`),
    and every frame slot access MUST lie within `[0, frameBytes)` on a 4-byte word boundary. -/
def validBodyInst (prof : Rv32RegProfile) (frameBytes : Nat) : Rv32BodyInst → Bool
  | .alu rd rs1 rs2 _      => isAllocatableReg prof rd && rs1 ≤ prof.maxReg && rs2 ≤ prof.maxReg
  | .aluImm rd rs1 _ _     => isAllocatableReg prof rd && rs1 ≤ prof.maxReg
  | .loadFrame rd slot     => isAllocatableReg prof rd && (slot * WORD_BYTES + WORD_BYTES ≤ frameBytes)
  | .storeFrame rs2 slot   => rs2 ≤ prof.maxReg && (slot * WORD_BYTES + WORD_BYTES ≤ frameBytes)

/-- Single-step operational semantics of an RV32 body instruction. -/
def stepBodyInst (st : Rv32CpuState) : Rv32BodyInst → Rv32CpuState
  | .alu rd rs1 rs2 fn     => setReg st rd (fn (st.regs rs1) (st.regs rs2))
  | .aluImm rd rs1 imm fn  => setReg st rd (fn (st.regs rs1) imm)
  | .loadFrame rd slot     => setReg st rd (st.mem (st.sp + slot * WORD_BYTES))
  | .storeFrame rs2 slot   => setMemWord st (st.sp + slot * WORD_BYTES) (st.regs rs2)

/-- Multi-step execution of a sequence of RV32 body instructions. -/
def execBody (st : Rv32CpuState) : List Rv32BodyInst → Rv32CpuState
  | [] => st
  | inst :: rest => execBody (stepBodyInst st inst) rest

/-- Every valid RV32 body instruction preserves `x3 (gp)`, `x4 (tp)`, and `sp`. -/
theorem stepBodyInst_preserves_gp_tp_sp (prof : Rv32RegProfile) (frameBytes : Nat)
    (st : Rv32CpuState) (inst : Rv32BodyInst)
    (hv : validBodyInst prof frameBytes inst = true) :
    let st' := stepBodyInst st inst
    st'.regs REG_GP = st.regs REG_GP ∧
    st'.regs REG_TP = st.regs REG_TP ∧
    st'.sp = st.sp := by
  cases inst with
  | alu rd rs1 rs2 fn =>
    simp only [validBodyInst, Bool.and_eq_true] at hv
    have hgp : rd ≠ REG_GP := allocatable_never_gp prof rd hv.1.1
    have htp : rd ≠ REG_TP := allocatable_never_tp prof rd hv.1.1
    have hzr : rd ≠ REG_ZERO := (allocatable_never_zero_ra_sp prof rd hv.1.1).1
    have hzrB : (rd == REG_ZERO) = false := by simp [hzr]
    simp [stepBodyInst, setReg, hzrB, Ne.symm hgp, Ne.symm htp]
  | aluImm rd rs1 imm fn =>
    simp only [validBodyInst, Bool.and_eq_true] at hv
    have hgp : rd ≠ REG_GP := allocatable_never_gp prof rd hv.1
    have htp : rd ≠ REG_TP := allocatable_never_tp prof rd hv.1
    have hzr : rd ≠ REG_ZERO := (allocatable_never_zero_ra_sp prof rd hv.1).1
    have hzrB : (rd == REG_ZERO) = false := by simp [hzr]
    simp [stepBodyInst, setReg, hzrB, Ne.symm hgp, Ne.symm htp]
  | loadFrame rd slot =>
    simp only [validBodyInst, Bool.and_eq_true] at hv
    have hgp : rd ≠ REG_GP := allocatable_never_gp prof rd hv.1
    have htp : rd ≠ REG_TP := allocatable_never_tp prof rd hv.1
    have hzr : rd ≠ REG_ZERO := (allocatable_never_zero_ra_sp prof rd hv.1).1
    have hzrB : (rd == REG_ZERO) = false := by simp [hzr]
    simp [stepBodyInst, setReg, hzrB, Ne.symm hgp, Ne.symm htp]
  | storeFrame rs2 slot =>
    simp [stepBodyInst, setMemWord]

/-- Any sequence of valid RV32 body instructions preserves `x3 (gp)`, `x4 (tp)`, and `sp`. -/
theorem execBody_preserves_gp_tp_sp (prof : Rv32RegProfile) (frameBytes : Nat)
    (body : List Rv32BodyInst) (st : Rv32CpuState)
    (hvalid : ∀ inst ∈ body, validBodyInst prof frameBytes inst = true) :
    let st' := execBody st body
    st'.regs REG_GP = st.regs REG_GP ∧
    st'.regs REG_TP = st.regs REG_TP ∧
    st'.sp = st.sp := by
  induction body generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons inst rest ih =>
    have h1 := stepBodyInst_preserves_gp_tp_sp prof frameBytes st inst
      (hvalid inst List.mem_cons_self)
    have h2 := ih (stepBodyInst st inst) (fun x hx => hvalid x (List.mem_cons_of_mem inst hx))
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Model of a complete RV32 psABI function frame (prologue `ADDI sp, sp, -frameBytes`,
    body execution, epilogue `ADDI sp, sp, +frameBytes`). -/
structure Rv32Frame where
  rawFrameBytes : Nat
  body          : List Rv32BodyInst

/-- Effective 16-byte aligned frame size for an `Rv32Frame`. -/
def Rv32Frame.alignedBytes (f : Rv32Frame) : Nat :=
  rv32Align16 f.rawFrameBytes

/-- Execute a single RV32 function frame: prologue lowers `sp` by `f.alignedBytes`,
    runs `f.body`, and epilogue restores `sp` by `+f.alignedBytes`. -/
def execFrame (f : Rv32Frame) (st : Rv32CpuState) : Rv32CpuState :=
  let fb := f.alignedBytes
  let stPrologue : Rv32CpuState := { st with sp := st.sp - fb }
  let stBody := execBody stPrologue f.body
  { stBody with sp := stBody.sp + fb }

/-- Execute a nested call chain of RV32 function frames (each callee executes inside
    its caller's active prologue frame before the caller's epilogue restores `sp`). -/
def execNestedFrames : List Rv32Frame → Rv32CpuState → Rv32CpuState
  | [], st => st
  | f :: callees, st =>
    let fb := f.alignedBytes
    let stPro := { st with sp := st.sp - fb }
    let stAfterBody := execBody stPro f.body
    let stAfterCallees := execNestedFrames callees stAfterBody
    { stAfterCallees with sp := stAfterCallees.sp + fb }

/-- Total stack depth consumed by a nested call chain. -/
def totalStackDepth : List Rv32Frame → Nat
  | [] => 0
  | f :: rest => f.alignedBytes + totalStackDepth rest

/-- **Single-Frame P0-4 Theorem**: For any valid RV32 frame with sufficient stack headroom
    (`f.alignedBytes ≤ st.sp`) and 16-byte aligned entry `sp % 16 = 0`:
    1. Prologue `sp` satisfies `sp_pro % 16 = 0`.
    2. Epilogue `sp` is restored (`st'.sp = st.sp`) and satisfies `st'.sp % 16 = 0`.
    3. `x3 (gp)` and `x4 (tp)` are NEVER clobbered. -/
theorem execFrame_preserves_gp_tp_and_sp16 (prof : Rv32RegProfile) (f : Rv32Frame)
    (st : Rv32CpuState)
    (hsp16 : st.sp % 16 = 0)
    (hhead : f.alignedBytes ≤ st.sp)
    (hvalid : ∀ inst ∈ f.body, validBodyInst prof f.alignedBytes inst = true) :
    (st.sp - f.alignedBytes) % 16 = 0 ∧
    (execFrame f st).sp = st.sp ∧
    (execFrame f st).sp % 16 = 0 ∧
    (execFrame f st).regs REG_GP = st.regs REG_GP ∧
    (execFrame f st).regs REG_TP = st.regs REG_TP := by
  have hfb16 : f.alignedBytes % 16 = 0 := rv32Align16_mod16 f.rawFrameBytes
  have hpro16 : (st.sp - f.alignedBytes) % 16 = 0 := by omega
  let stPro : Rv32CpuState := { st with sp := st.sp - f.alignedBytes }
  have hbody := execBody_preserves_gp_tp_sp prof f.alignedBytes f.body stPro hvalid
  have hspExit : (execFrame f st).sp = st.sp := by
    simp only [execFrame]
    change (execBody stPro f.body).sp + f.alignedBytes = st.sp
    rw [hbody.2.2]
    exact Nat.sub_add_cancel hhead
  refine ⟨hpro16, hspExit, ?_, ?_, ?_⟩
  · rw [hspExit]; exact hsp16
  · exact hbody.1
  · exact hbody.2.1

/-- **Nested Call-Chain P0-4 Theorem**: Across an arbitrary call chain of valid RV32 frames,
    starting from 16-byte aligned `sp_init` with `totalStackDepth frames ≤ st.sp`,
    `sp % 16 = 0` holds across every frame prologue/body/epilogue, `sp` is exactly restored
    on return, and `x3 (gp)` and `x4 (tp)` are NEVER clobbered. -/
theorem execNestedFrames_preserves_gp_tp_and_sp16 (prof : Rv32RegProfile)
    (frames : List Rv32Frame) (st : Rv32CpuState)
    (hsp16 : st.sp % 16 = 0)
    (hhead : totalStackDepth frames ≤ st.sp)
    (hvalid : ∀ f ∈ frames, ∀ inst ∈ f.body, validBodyInst prof f.alignedBytes inst = true) :
    (execNestedFrames frames st).sp = st.sp ∧
    (execNestedFrames frames st).sp % 16 = 0 ∧
    (execNestedFrames frames st).regs REG_GP = st.regs REG_GP ∧
    (execNestedFrames frames st).regs REG_TP = st.regs REG_TP := by
  induction frames generalizing st with
  | nil =>
    exact ⟨rfl, hsp16, rfl, rfl⟩
  | cons f rest ih =>
    simp only [totalStackDepth] at hhead
    have hfb16 : f.alignedBytes % 16 = 0 := rv32Align16_mod16 f.rawFrameBytes
    have hpro16 : (st.sp - f.alignedBytes) % 16 = 0 := by omega
    let stPro : Rv32CpuState := { st with sp := st.sp - f.alignedBytes }
    have hfValid : ∀ inst ∈ f.body, validBodyInst prof f.alignedBytes inst = true :=
      hvalid f List.mem_cons_self
    have hbody := execBody_preserves_gp_tp_sp prof f.alignedBytes f.body stPro hfValid
    let stAfterBody := execBody stPro f.body
    have hspAfterBody : stAfterBody.sp = st.sp - f.alignedBytes := hbody.2.2
    have hspAfterBody16 : stAfterBody.sp % 16 = 0 := by rw [hspAfterBody]; exact hpro16
    have hrestHead : totalStackDepth rest ≤ stAfterBody.sp := by rw [hspAfterBody]; omega
    have hrestValid : ∀ g ∈ rest, ∀ inst ∈ g.body, validBodyInst prof g.alignedBytes inst = true :=
      fun g hg => hvalid g (List.mem_cons_of_mem f hg)
    have hcallees := ih stAfterBody hspAfterBody16 hrestHead hrestValid
    have hspFinal : (execNestedFrames (f :: rest) st).sp = st.sp := by
      simp only [execNestedFrames]
      change (execNestedFrames rest stAfterBody).sp + f.alignedBytes = st.sp
      rw [hcallees.1, hspAfterBody]
      omega
    refine ⟨hspFinal, ?_, ?_, ?_⟩
    · rw [hspFinal]; exact hsp16
    · exact hcallees.2.2.1.trans hbody.1
    · exact hcallees.2.2.2.trans hbody.2.1

/-- `sp_init` computed as `floor16(sramBase + sramBytes)` always satisfies `sp_init % 16 = 0`. -/
def floor16 (n : Nat) : Nat := (n / 16) * 16

theorem floor16_mod16 (n : Nat) : floor16 n % 16 = 0 := by
  unfold floor16
  omega

theorem floor16_le (n : Nat) : floor16 n ≤ n := by
  unfold floor16
  omega

/-! ============================================================================
    Part 5: Constructive Negative-Control Counterexamples
    (Proving Strict Necessity of Each Audit #20 P0-3 / P0-4 Fix)
    ============================================================================ -/

/-- Negative control 1 (P0-3 unpadded `PT_LOAD` → `mcause = 4`):
    Without `PT_LOAD` congruence padding, `rxFilesz = 238` (`128 + 108 + 2`),
    `flashBase = 0x08000000`, `sramBase = 0x20000000`, `pAlign = 16` violates
    `p_offset % p_align = p_vaddr % p_align` (`238 % 16 = 14 ≠ 0`) AND causes
    `strictLw` at `data_lma = 0x080000EE` to trap with `loadMisaligned` (`mcause = 4`). -/
theorem neg_unpadded_ptload_violates_congruence_and_traps_mcause4 :
    let rxFilesz := 238
    let flashBase := 0x08000000
    let sramBase := 0x20000000
    let unpaddedLma := flashBase + rxFilesz
    rxFilesz % PHDR_ALIGN_16 ≠ sramBase % PHDR_ALIGN_16 ∧
    strictLw (fun _ => 0) unpaddedLma 8 unpaddedLma = .error .loadMisaligned ∧
    trapMcause .loadMisaligned = 4 :=
  ⟨by decide, rfl, rfl⟩

/-- Negative control 2 (P0-3 rounded-up word loop → OOB over-read past `.data`):
    When `dataLen = 5` is rounded up to `8` bytes (`2` words), the second `LW` at
    `lma + 4` attempts to read `[lma + 4, lma + 8)` past `lma + 5`, trapping with
    `outOfBoundsRead`. -/
theorem neg_rounded_word_loop_overreads_past_data :
    let lma := 0x08000100
    let dataLen := 5
    strictLw (fun _ => 0) lma dataLen (lma + 4) = .error .outOfBoundsRead :=
  rfl

/-- Negative control 3 (P0-4 legacy `min_alloc_reg = 3` clobbers `x3 (gp)` and `x4 (tp)`):
    If an allocator permits `rd = 3 (gp)` or `rd = 4 (tp)`, executing an ALU write
    clobbers the global/thread pointer. -/
theorem neg_min_alloc_reg_3_clobbers_gp_and_tp :
    let st0 : Rv32CpuState := { regs := fun r => if r = REG_GP then 0x20000800
                                                 else if r = REG_TP then 0x20000100
                                                 else 0,
                                sp := 0x20004000, mem := fun _ => 0 }
    let stGp := stepBodyInst st0 (.aluImm REG_GP REG_ZERO 42 (· + ·))
    let stTp := stepBodyInst st0 (.aluImm REG_TP REG_ZERO 99 (· + ·))
    stGp.regs REG_GP ≠ st0.regs REG_GP ∧ stTp.regs REG_TP ≠ st0.regs REG_TP := by
  decide

/-- Negative control 4 (P0-4 legacy 4-byte frame check violates `sp % 16 = 0`):
    A 4-byte frame (`4 % 4 = 0`, `4 % 16 ≠ 0`) lowers `sp = 0x20004000` to
    `0x20003FFC`, which violates `sp % 16 = 0`. -/
theorem neg_mod4_frame_violates_sp_align16 :
    let sp0 := 0x20004000
    let badFrame := 4
    sp0 % 16 = 0 ∧ badFrame % 4 = 0 ∧ (sp0 - badFrame) % 16 ≠ 0 := by
  decide

/-! ============================================================================
    Part 6: Master End-to-End Soundness Theorem & Executable Target Witnesses
    ============================================================================ -/

/-- **Master End-to-End Theorem (Audit #20 P0-3 & P0-4)**:
    For any RV32 MCU target with 4-byte aligned `flashBase` and `sramBase`, `flashBase % pAlign = 0`,
    `4 ∣ pAlign`, `pAlign > 0`, arbitrary `.text`/`.rodata` length `rxFilesz`, arbitrary `.data`
    length `dataLen` (including non-multiple-of-4 sizes), and any valid nested RV32 function call
    chain starting from `sp_init = floor16 (sramBase + sramBytes)`:
    1. Both ELF32 `PT_LOAD` headers satisfy `p_offset % p_align = p_vaddr % p_align` and are
       file-disjoint.
    2. `rv32_crt0` word + byte-tail `.data` copy succeeds with ZERO `mcause = 4` unaligned `LW`
       traps, ZERO `mcause = 6` unaligned `SW` traps, ZERO out-of-bounds over-reads past `.data`,
       and exact byte-for-byte Flash→SRAM fidelity.
    3. Across all nested RV32 function frames, `sp % 16 = 0` holds and `x3 (gp)` / `x4 (tp)` are
       never clobbered. -/
theorem mcu_rv32_ptload_crt0_psabi_master_sound
    (prof : Rv32RegProfile)
    (flash sram : ByteMem)
    (flashBase sramBase sramBytes rxFilesz dataLen bssBytes pAlign : Nat)
    (frames : List Rv32Frame)
    (regs0 : Nat → Int) (mem0 : Nat → Int)
    (hf4 : flashBase % 4 = 0) (hs4 : sramBase % 4 = 0)
    (hfAlign : flashBase % pAlign = 0)
    (h4 : 4 ∣ pAlign) (ha : pAlign > 0)
    (hhead : totalStackDepth frames ≤ floor16 (sramBase + sramBytes))
    (hvalid : ∀ f ∈ frames, ∀ inst ∈ f.body, validBodyInst prof f.alignedBytes inst = true) :
    let layout := buildElf32McuLayout flashBase sramBase rxFilesz dataLen bssBytes pAlign
    let st0 : Rv32CpuState := { regs := regs0, sp := floor16 (sramBase + sramBytes), mem := mem0 }
    ptLoadSpecValid layout.rxPhdr ∧
    ptLoadSpecValid layout.rwPhdr ∧
    layout.rxPhdr.pOffset + layout.rxPhdr.pFilesz ≤ layout.rwPhdr.pOffset ∧
    (∃ s', crt0CopyData flash sram layout.rwPhdr.pPaddr layout.rwPhdr.pVaddr dataLen = .ok s' ∧
      (∀ i, i < dataLen → s' (sramBase + i) = flash (layout.rwPhdr.pPaddr + i)) ∧
      (∀ a, a < sramBase ∨ a ≥ sramBase + dataLen → s' a = sram a)) ∧
    ((execNestedFrames frames st0).sp = st0.sp ∧
     (execNestedFrames frames st0).sp % 16 = 0 ∧
     (execNestedFrames frames st0).regs REG_GP = st0.regs REG_GP ∧
     (execNestedFrames frames st0).regs REG_TP = st0.regs REG_TP) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rxPhdr_spec_valid flashBase sramBase rxFilesz dataLen bssBytes pAlign ha hfAlign
  · exact rwPhdr_spec_valid flashBase sramBase rxFilesz dataLen bssBytes pAlign ha
  · exact rwPhdr_file_disjoint_from_rx flashBase sramBase rxFilesz dataLen bssBytes pAlign
  · exact crt0CopyData_sound flash sram flashBase sramBase rxFilesz dataLen bssBytes pAlign
      hf4 hs4 h4 ha
  · exact execNestedFrames_preserves_gp_tp_and_sp16 prof frames
      { regs := regs0, sp := floor16 (sramBase + sramBytes), mem := mem0 }
      (floor16_mod16 (sramBase + sramBytes)) hhead hvalid

/-- Executable witness: ESP32-C3 (`flash = 0x42000000`, `sram = 0x3FC80000`),
    unaligned `rxFilesz = 238`, odd `dataLen = 7` (`1` word + `3`-byte tail), `pAlign = 16`. -/
theorem witness_esp32c3_odd_data :
    let layout := buildElf32McuLayout 0x42000000 0x3FC80000 238 7 12 16
    layout.padBytes = 2 ∧
    layout.rwPhdr.pOffset = 240 ∧
    layout.rwPhdr.pOffset % 16 = layout.rwPhdr.pVaddr % 16 ∧
    layout.rwPhdr.pPaddr % 4 = 0 := by
  decide

/-- Executable witness: RP2350 Hazard3 (`flash = 0x10000000`, `sram = 0x20000000`),
    unaligned `rxFilesz = 241`, `dataLen = 5` (`1` word + `1`-byte tail), `pAlign = 4096`. -/
theorem witness_rp2350_page_aligned_ptload :
    let layout := buildElf32McuLayout 0x10000000 0x20000000 241 5 16 4096
    layout.rwPhdr.pOffset = 4096 ∧
    layout.rwPhdr.pOffset % 4096 = layout.rwPhdr.pVaddr % 4096 ∧
    layout.rwPhdr.pPaddr % 4 = 0 := by
  decide

/-- Executable witness: CH32V003 RV32E (`flash = 0x08000000`, `sram = 0x20000000`, 2 KiB SRAM),
    `sp_init = floor16 (0x20000000 + 2048)` is 16-byte aligned and `x3`/`x4` are rejected. -/
theorem witness_ch32v003_rv32e_abi :
    floor16 (0x20000000 + 2048) % 16 = 0 ∧
    isAllocatableReg .rv32e REG_GP = false ∧
    isAllocatableReg .rv32e REG_TP = false ∧
    isAllocatableReg .rv32e 5 = true ∧
    isAllocatableReg .rv32e 15 = true ∧
    isAllocatableReg .rv32e 16 = false := by
  decide

end ZedVerify.McuRv32PtloadCrt0Sound
