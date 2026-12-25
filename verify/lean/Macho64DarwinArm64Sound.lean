/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Darwin ARM64 Mach-O `x18` Platform Register Reservation,
  `ADRP` (`PAGE21`) + `ADD` (`PAGEOFF12`) Page Reconstruction, and
  `B`/`BL` (`BRANCH26`) 4-Byte Aligned Signed 28-Bit Range Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Macho64DarwinArm64Sound.lean
  Mirrors:
    - zed/backend/arm64_full/arm64_opt_regalloc_31.zed
        (`RegAlloc31Config.reserve_x18`, `gpr_no_x18_budget = 28`,
         `validPhysReg` check `p >= 0 && p <= 28 && !(cfg.reserve_x18 && p == 18)`)
    - zed/backend/arm64_full/arm64_opt_regalloc_31_helpers.zed
        (`gpr31_slot_to_phys`, `RA31_K[#gpr_no_x18_budget]`, `RA31_K[#gpr_max_budget]`)
    - zed/backend/arm64_full/encode.zed
        (`enc_sel_mov_adr` for `ADRP` `immlo[30:29]` / `immhi[23:5]`,
         `ADD` immediate `imm12[21:10]`, `B`/`BL` `imm26[25:0]`)
    - zed/backend/arm64_full/lower_ctrl.zed
        (`apply_fixups` for `FX_KIND[#adrp]`, `FX_KIND[#add12]`, `FX_KIND[#b]`)
    - zed/backend/arm64_full/obj_emit.zed & zed/backend/arm64/macho64.zed
        (`MH_MAGIC_64 = 0xFEEDFACF`, `CPU_TYPE_ARM64 = 0x0100000C`,
         `ARM64_RELOC_BRANCH26`, `ARM64_RELOC_PAGE21`, `ARM64_RELOC_PAGEOFF12`,
         `ARM64_RELOC_ADDEND`, `arm64_patch_bl26`, `macho_addends_valid`)

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization (pure total definitions and standard-kernel proofs
  only: zero `sorry`, zero `axiom`, zero `native_decide`, zero `unsafe`, zero warnings):

    Part 1 — Darwin AArch64 Architectural Model & Mach-O 64 Relocation Encoding
    Part 2 — `x18` Platform Register Immutability Under Allocation Pool Exclusion
    Part 3 — `ADRP` (`PAGE21`) + `ADD` (`PAGEOFF12`) Exact 4096-Byte Page
             Reconstruction Within `±4 GiB` (Algebraic `Int`, 32-Bit Encoding
             Round-Trip, and 64-Bit `BitVec 64` Hardware Semantics)
    Part 4 — `B`/`BL` (`BRANCH26`) 4-Byte Aligned Signed 28-Bit Range Soundness
             (Word/Byte Equivalence, 32-Bit Encoding Round-Trip, 64-Bit Hardware
             Semantics, and Fail-Closed `arm64_patch_bl26` Guard)
    Part 5 — Explicit Fail-Closed Negative-Control Counterexample Theorems
    Part 6 — Kernel-Checked Executable Positive Witnesses (`by decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Macho64DarwinArm64Sound.lean
-/

namespace ZedVerify.Macho64DarwinArm64Sound

/-! ============================================================================
    Part 1: Darwin AArch64 Architectural Model & Mach-O 64 Relocation Encoding
    ============================================================================ -/

/-- AArch64 64-bit architectural general-purpose register index (`0..30`, `31 = sp/xzr`). -/
abbrev Reg := Fin 32

/-- 64-bit architectural virtual address or integer register word. -/
abbrev Word64 := BitVec 64

/-- 32-bit AArch64 fixed-width instruction word. -/
abbrev Word32 := BitVec 32

/-- Architectural register constants. -/
def x0   : Reg := ⟨0,  by decide⟩
def x1   : Reg := ⟨1,  by decide⟩
def x7   : Reg := ⟨7,  by decide⟩
def x8   : Reg := ⟨8,  by decide⟩
def x9   : Reg := ⟨9,  by decide⟩
def x15  : Reg := ⟨15, by decide⟩
def x16  : Reg := ⟨16, by decide⟩
def x17  : Reg := ⟨17, by decide⟩
/-- Darwin Apple Silicon reserved platform register `x18` (must never be clobbered). -/
def x18  : Reg := ⟨18, by decide⟩
def x19  : Reg := ⟨19, by decide⟩
def x28  : Reg := ⟨28, by decide⟩
/-- Frame pointer `x29` (`fp`). -/
def fp   : Reg := ⟨29, by decide⟩
/-- Link register `x30` (`lr`). -/
def lr   : Reg := ⟨30, by decide⟩
/-- Stack pointer / zero register encoding `31` (`sp`/`xzr`). -/
def spZr : Reg := ⟨31, by decide⟩

/-- Mach-O 64-bit header magic (`MH_MAGIC_64 = 0xFEEDFACF`). -/
def MH_MAGIC_64 : Nat := 0xFEEDFACF

/-- Mach-O `CPU_TYPE_ARM64 = 0x0100000C`. -/
def CPU_TYPE_ARM64 : Nat := 0x0100000C

/-- Mach-O ARM64 relocation type codes (`<mach-o/arm64/reloc.h>`). -/
inductive MachoArm64RelocType where
  | branch26  -- `ARM64_RELOC_BRANCH26 = 2`
  | page21    -- `ARM64_RELOC_PAGE21 = 3`
  | pageoff12 -- `ARM64_RELOC_PAGEOFF12 = 4`
  | addend    -- `ARM64_RELOC_ADDEND = 10`
  deriving DecidableEq, Repr

/-- Numeric Mach-O `r_type` field (`bits [31:28]` of `relocation_info` high word). -/
def MachoArm64RelocType.code : MachoArm64RelocType → Nat
  | .branch26  => 2
  | .page21    => 3
  | .pageoff12 => 4
  | .addend    => 10

/-- Structured Mach-O 64-bit `relocation_info` second 32-bit word fields. -/
structure MachoRelocWord where
  symOrAddend : Nat    -- `bits [23:0]` (24-bit symbol index or signed 24-bit addend)
  pcrel       : Bool   -- `bit 24`
  length      : Nat    -- `bits [26:25]` (`2` means `2^2 = 4` bytes)
  extern      : Bool   -- `bit 27`
  rtype       : Nat    -- `bits [31:28]`
  deriving DecidableEq, Repr

/-- Packs the high 32-bit word of a Mach-O `relocation_info` entry (little-endian bitfields). -/
def packMachoRelocWord (r : MachoRelocWord) : Nat :=
  (r.symOrAddend % (2 ^ 24))
    + (if r.pcrel then 1 else 0) * (2 ^ 24)
    + (r.length % 4) * (2 ^ 25)
    + (if r.extern then 1 else 0) * (2 ^ 27)
    + (r.rtype % 16) * (2 ^ 28)

/-- Extracts `r_symbolnum` / `addend24` (`bits [23:0]`). -/
def unpackRelocSymOrAddend (w : Nat) : Nat := w % (2 ^ 24)

/-- Extracts `r_pcrel` (`bit 24`). -/
def unpackRelocPcrel (w : Nat) : Bool := (w / (2 ^ 24)) % 2 == 1

/-- Extracts `r_length` (`bits [26:25]`). -/
def unpackRelocLength (w : Nat) : Nat := (w / (2 ^ 25)) % 4

/-- Extracts `r_extern` (`bit 27`). -/
def unpackRelocExtern (w : Nat) : Bool := (w / (2 ^ 27)) % 2 == 1

/-- Extracts `r_type` (`bits [31:28]`). -/
def unpackRelocType (w : Nat) : Nat := (w / (2 ^ 28)) % 16

/-- Exact Mach-O high-word flag constants from `zed/backend/arm64_full/obj_emit.zed`. -/
def MACHO_RFLAGS_BRANCH26  : Nat := 754974720   -- `0x2D000000`
def MACHO_RFLAGS_PAGE21    : Nat := 1023410176  -- `0x3D000000`
def MACHO_RFLAGS_PAGEOFF12 : Nat := 1275068416  -- `0x4C000000`
def MACHO_RFLAGS_ADDEND    : Nat := 2751463424  -- `0xA4000000`

/-- Exact Mach-O signed 24-bit `ARM64_RELOC_ADDEND` bounds (`[-2^23, 2^23 - 1]`). -/
def MACHO_ADDEND_MIN : Int := -8388608
def MACHO_ADDEND_MAX : Int := 8388607

/-- Predicate matching `macho_addends_valid` in `zed/backend/arm64_full/obj_emit.zed`. -/
def machoAddendValid (a : Int) : Bool :=
  decide (MACHO_ADDEND_MIN ≤ a ∧ a ≤ MACHO_ADDEND_MAX)

/-- Round-trip theorem: `packMachoRelocWord` faithfully encodes all five fields
    whenever `symOrAddend < 2^24`, `length < 4`, and `rtype < 16`. -/
theorem packMachoRelocWord_roundtrip (r : MachoRelocWord)
    (hsym : r.symOrAddend < 2 ^ 24) (hlen : r.length < 4) (htyp : r.rtype < 16) :
    unpackRelocSymOrAddend (packMachoRelocWord r) = r.symOrAddend ∧
    unpackRelocPcrel (packMachoRelocWord r) = r.pcrel ∧
    unpackRelocLength (packMachoRelocWord r) = r.length ∧
    unpackRelocExtern (packMachoRelocWord r) = r.extern ∧
    unpackRelocType (packMachoRelocWord r) = r.rtype := by
  rcases r with ⟨sym, pc, len, ext, typ⟩
  dsimp only at hsym hlen htyp
  unfold packMachoRelocWord unpackRelocSymOrAddend unpackRelocPcrel
         unpackRelocLength unpackRelocExtern unpackRelocType
  cases pc <;> cases ext <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · omega
    · first | (simp only [beq_iff_eq]; omega) | (simp only [beq_eq_false_iff_ne]; omega)
    · omega
    · first | (simp only [beq_iff_eq]; omega) | (simp only [beq_eq_false_iff_ne]; omega)
    · omega

/-- The decimal constants in `zed/backend/arm64_full/obj_emit.zed` match the exact
    Apple Mach-O ARM64 `relocation_info` bitfields. -/
theorem obj_emit_macho_flags_exact :
    packMachoRelocWord ⟨0, true,  2, true,  MachoArm64RelocType.branch26.code⟩  = MACHO_RFLAGS_BRANCH26  ∧
    packMachoRelocWord ⟨0, true,  2, true,  MachoArm64RelocType.page21.code⟩    = MACHO_RFLAGS_PAGE21    ∧
    packMachoRelocWord ⟨0, false, 2, true,  MachoArm64RelocType.pageoff12.code⟩ = MACHO_RFLAGS_PAGEOFF12 ∧
    packMachoRelocWord ⟨0, false, 2, false, MachoArm64RelocType.addend.code⟩    = MACHO_RFLAGS_ADDEND := by
  decide

/-! ============================================================================
    Part 2: `x18` Platform Register Immutability Under Allocation Pool Exclusion
    ============================================================================ -/

/-- Exact model of `gpr31_slot_to_phys` in `zed/backend/arm64_full/arm64_opt_regalloc_31_helpers.zed`.
    Slots `0..9`  -> `x19..x28` (AAPCS64 callee-saved)
    Slots `10..16` -> `x9..x15`  (caller-saved non-arg)
    Slots `17..24` -> `x0..x7`   (argument/result)
    Slot  `25`    -> `x8`        (indirect result)
    Slot  `26`    -> `x16`       (IP0)
    Slot  `27`    -> `x17`       (IP1)
    Slot  `28`    -> `x18`       (Darwin reserved platform register) -/
def gpr31SlotToPhys (slot : Nat) : Option Reg :=
  if h0 : slot < 10 then
    some ⟨19 + slot, by omega⟩
  else if h1 : slot < 17 then
    some ⟨9 + (slot - 10), by omega⟩
  else if h2 : slot < 25 then
    some ⟨slot - 17, by omega⟩
  else if slot = 25 then
    some x8
  else if slot = 26 then
    some x16
  else if slot = 27 then
    some x17
  else if slot = 28 then
    some x18
  else
    none

/-- Register allocator platform configuration (`RegAlloc31Config.reserve_x18`). -/
structure RegAllocConfig where
  reserve_x18 : Bool
  deriving DecidableEq, Repr

/-- Darwin ARM64 register allocator configuration: `x18` is strictly reserved. -/
def darwinConfig : RegAllocConfig := { reserve_x18 := true }

/-- Non-Darwin (e.g. Linux ARM64) configuration: `x18` is available in slot 28. -/
def linuxConfig : RegAllocConfig := { reserve_x18 := false }

/-- GPR pool size budget (`RA31_K[#gpr_no_x18_budget] = 28` vs `RA31_K[#gpr_max_budget] = 29`). -/
def gprBudget (cfg : RegAllocConfig) : Nat :=
  if cfg.reserve_x18 then 28 else 29

/-- Enumerates the physical GPRs in the allocation pool for `cfg`. -/
def allocPool (cfg : RegAllocConfig) : List Reg :=
  (List.range (gprBudget cfg)).filterMap gpr31SlotToPhys

/-- Exact mirror of the verifier predicate in `zed/backend/arm64_full/arm64_opt_regalloc_31.zed:453`:
    `p >= 0 && p <= 28 && !(cfg.reserve_x18 && p == A64_REG[#x18])`. -/
def validPhysReg (cfg : RegAllocConfig) (r : Reg) : Bool :=
  decide (r.val ≤ 28) && !(cfg.reserve_x18 && decide (r = x18))

/-- Helper: every slot `< 28` maps to a register `≠ x18`. -/
theorem gpr31SlotToPhys_ne_x18_of_lt_28 (slot : Nat) (h : slot < 28) :
    gpr31SlotToPhys slot ≠ some x18 := by
  unfold gpr31SlotToPhys x18
  by_cases h0 : slot < 10
  · simp only [h0, ↓reduceDIte, ne_eq, Option.some.injEq, Fin.mk.injEq]; omega
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : slot < 17
    · simp only [h1, ↓reduceDIte, ne_eq, Option.some.injEq, Fin.mk.injEq]; omega
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : slot < 25
      · simp only [h2, ↓reduceDIte, ne_eq, Option.some.injEq, Fin.mk.injEq]; omega
      · simp only [h2, ↓reduceDIte]
        by_cases h25 : slot = 25
        · simp [h25, x8]
        · by_cases h26 : slot = 26
          · simp [h26, x16]
          · by_cases h27 : slot = 27
            · simp [h27, x17]
            · omega

/-- Every slot `< 28` produces a valid physical register satisfying `validPhysReg darwinConfig`. -/
theorem gpr31SlotToPhys_valid_darwin (slot : Nat) (h : slot < 28) :
    ∃ r, gpr31SlotToPhys slot = some r ∧ validPhysReg darwinConfig r = true := by
  unfold gpr31SlotToPhys validPhysReg darwinConfig x18
  by_cases h0 : slot < 10
  · refine ⟨⟨19 + slot, by omega⟩, by simp [h0], ?_⟩
    simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
               decide_eq_false_iff_not, Fin.mk.injEq]
    omega
  · by_cases h1 : slot < 17
    · refine ⟨⟨9 + (slot - 10), by omega⟩, by simp [h0, h1], ?_⟩
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                 decide_eq_false_iff_not, Fin.mk.injEq]
      omega
    · by_cases h2 : slot < 25
      · refine ⟨⟨slot - 17, by omega⟩, by simp [h0, h1, h2], ?_⟩
        simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                   decide_eq_false_iff_not, Fin.mk.injEq]
        omega
      · by_cases h25 : slot = 25
        · exact ⟨x8, by simp [h25], by decide⟩
        · by_cases h26 : slot = 26
          · exact ⟨x16, by simp [h26], by decide⟩
          · have h27 : slot = 27 := by omega
            exact ⟨x17, by simp [h27], by decide⟩

/-- Slot 28 maps specifically to `x18`. -/
theorem gpr31SlotToPhys_28 : gpr31SlotToPhys 28 = some x18 := by
  decide

/-- Inverse slot lookup on physical registers `0..28`, proving `gpr31SlotToPhys` injectivity cleanly. -/
def physToGpr31Slot (r : Reg) : Nat :=
  if 19 ≤ r.val ∧ r.val ≤ 28 then r.val - 19
  else if 9 ≤ r.val ∧ r.val ≤ 15 then (r.val - 9) + 10
  else if r.val ≤ 7 then r.val + 17
  else if r.val = 8 then 25
  else if r.val = 16 then 26
  else if r.val = 17 then 27
  else if r.val = 18 then 28
  else 29

/-- Left-inverse property of `physToGpr31Slot` on `[0, 29)`. -/
theorem physToGpr31Slot_left_inv (s : Nat) (hs : s < 29) (r : Reg)
    (heq : gpr31SlotToPhys s = some r) : physToGpr31Slot r = s := by
  unfold gpr31SlotToPhys at heq
  by_cases h0 : s < 10
  · simp only [h0, ↓reduceDIte, Option.some.injEq] at heq
    subst heq; unfold physToGpr31Slot; dsimp only
    have hc : 19 ≤ 19 + s ∧ 19 + s ≤ 28 := by omega
    simp only [hc, and_self, ↓reduceIte]; omega
  · simp only [h0, ↓reduceDIte] at heq
    by_cases h1 : s < 17
    · simp only [h1, ↓reduceDIte, Option.some.injEq] at heq
      subst heq; unfold physToGpr31Slot; dsimp only
      have hc1 : ¬(19 ≤ 9 + (s - 10) ∧ 9 + (s - 10) ≤ 28) := by omega
      have hc2 : 9 ≤ 9 + (s - 10) ∧ 9 + (s - 10) ≤ 15 := by omega
      simp only [hc1, hc2, and_self, ↓reduceIte]; omega
    · simp only [h1, ↓reduceDIte] at heq
      by_cases h2 : s < 25
      · simp only [h2, ↓reduceDIte, Option.some.injEq] at heq
        subst heq; unfold physToGpr31Slot; dsimp only
        have hc1 : ¬(19 ≤ s - 17 ∧ s - 17 ≤ 28) := by omega
        have hc2 : ¬(9 ≤ s - 17 ∧ s - 17 ≤ 15) := by omega
        have hc3 : s - 17 ≤ 7 := by omega
        simp only [hc1, hc2, hc3, ↓reduceIte]; omega
      · simp only [h2, ↓reduceDIte] at heq
        by_cases h25 : s = 25
        · simp only [h25, ↓reduceIte, Option.some.injEq] at heq
          subst heq; rw [h25]; decide
        · simp only [h25, ↓reduceIte] at heq
          by_cases h26 : s = 26
          · simp only [h26, ↓reduceIte, Option.some.injEq] at heq
            subst heq; rw [h26]; decide
          · simp only [h26, ↓reduceIte] at heq
            by_cases h27 : s = 27
            · simp only [h27, ↓reduceIte, Option.some.injEq] at heq
              subst heq; rw [h27]; decide
            · have h28 : s = 28 := by omega
              rw [h28] at heq
              simp only [show ¬(28 = 27) by decide, ↓reduceIte, Option.some.injEq] at heq
              subst heq; rw [h28]; decide

/-- `gpr31SlotToPhys` is injective on `[0, 29)`: distinct slots never alias the same GPR. -/
theorem gpr31SlotToPhys_injective (s1 s2 : Nat) (h1 : s1 < 29) (h2 : s2 < 29) (r : Reg)
    (hs1 : gpr31SlotToPhys s1 = some r) (hs2 : gpr31SlotToPhys s2 = some r) :
    s1 = s2 := by
  have i1 := physToGpr31Slot_left_inv s1 h1 r hs1
  have i2 := physToGpr31Slot_left_inv s2 h2 r hs2
  omega

/-- Core Pool Exclusion Theorem: when `reserve_x18 = true`, `x18` is NOT in `allocPool cfg`. -/
theorem x18_not_mem_allocPool_of_reserve (cfg : RegAllocConfig) (hres : cfg.reserve_x18 = true) :
    x18 ∉ allocPool cfg := by
  unfold allocPool gprBudget
  rw [hres]
  simp only [↓reduceIte, List.mem_filterMap, List.mem_range, not_exists, not_and]
  intro slot hlt heq
  exact gpr31SlotToPhys_ne_x18_of_lt_28 slot hlt heq

/-- Corollary for `darwinConfig`: `x18 ∉ allocPool darwinConfig`. -/
theorem x18_not_mem_darwin_pool : x18 ∉ allocPool darwinConfig :=
  x18_not_mem_allocPool_of_reserve darwinConfig rfl

/-- Exact pool cardinality under Darwin: 28 allocatable GPRs (`x0..x17`, `x19..x28`). -/
theorem darwin_pool_length : (allocPool darwinConfig).length = 28 := by
  decide

/-- Every register in `allocPool cfg` satisfies `validPhysReg cfg`. -/
theorem mem_allocPool_validPhysReg (cfg : RegAllocConfig) (r : Reg) (hmem : r ∈ allocPool cfg) :
    validPhysReg cfg r = true := by
  unfold allocPool gprBudget at hmem
  cases hres : cfg.reserve_x18
  · rw [hres] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, List.mem_range] at hmem
    rcases hmem with ⟨slot, hlt, heq⟩
    unfold validPhysReg
    rw [hres]
    simp only [Bool.false_and, Bool.not_false, Bool.and_true, decide_eq_true_eq]
    by_cases h28 : slot < 28
    · have hv := gpr31SlotToPhys_valid_darwin slot h28
      rcases hv with ⟨r', heq', hv'⟩
      rw [heq] at heq'
      simp only [Option.some.injEq] at heq'
      subst heq'
      unfold validPhysReg darwinConfig at hv'
      simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hv'
      exact hv'.1
    · have hs28 : slot = 28 := by omega
      rw [hs28, gpr31SlotToPhys_28] at heq
      simp only [Option.some.injEq] at heq
      subst heq
      decide
  · rw [hres] at hmem
    simp only [↓reduceIte, List.mem_filterMap, List.mem_range] at hmem
    rcases hmem with ⟨slot, hlt, heq⟩
    have hv := gpr31SlotToPhys_valid_darwin slot hlt
    rcases hv with ⟨r', heq', hv'⟩
    rw [heq] at heq'
    simp only [Option.some.injEq] at heq'
    subst heq'
    unfold validPhysReg darwinConfig at hv'
    unfold validPhysReg
    rw [hres]
    exact hv'

/-- Operational AArch64 architectural state (GPR file, PC, 64-bit word memory). -/
structure MachState where
  regs : Reg → Word64
  pc   : Word64
  mem  : Word64 → Word64

/-- Register file update (writes to `spZr = 31` in GPR ALU context are architectural writes
    to `xzr` and leave all registers `0..30` unchanged). -/
def writeReg (regs : Reg → Word64) (rd : Reg) (v : Word64) : Reg → Word64 :=
  if rd = spZr then regs else fun r => if r = rd then v else regs r

/-- Writing to any register `rd ≠ r` preserves `r`. -/
theorem writeReg_preserves_ne (regs : Reg → Word64) (rd r : Reg) (v : Word64) (hne : r ≠ rd) :
    writeReg regs rd v r = regs r := by
  unfold writeReg
  by_cases h1 : rd = spZr
  · simp [h1]
  · simp [h1, hne]

/-- Core Darwin AArch64 machine instruction subset relevant to Mach-O codegen and regalloc. -/
inductive ArmInst where
  | movImm     (rd : Reg) (imm : Word64)
  | addReg     (rd rn rm : Reg)
  | addImm12   (rd rn : Reg) (imm12 : Nat)
  | adrp       (rd : Reg) (pageDelta : Int)
  | ldr        (rd rn : Reg) (off : Word64)
  | str        (rt rn : Reg) (off : Word64)
  | branch     (deltaWords : Int)
  | branchLink (deltaWords : Int)
  | nop
  deriving DecidableEq, Repr

/-- Destination GPR written by an instruction, if any (`BL` implicitly writes `lr = x30`). -/
def ArmInst.writtenReg : ArmInst → Option Reg
  | .movImm rd _     => some rd
  | .addReg rd _ _   => some rd
  | .addImm12 rd _ _ => some rd
  | .adrp rd _       => some rd
  | .ldr rd _ _      => some rd
  | .str _ _ _       => none
  | .branch _        => none
  | .branchLink _    => some lr
  | .nop             => none

/-- Single-step operational semantics of `ArmInst` on `MachState`. -/
def execInst (st : MachState) : ArmInst → MachState
  | .movImm rd imm =>
      { st with regs := writeReg st.regs rd imm, pc := st.pc + 4#64 }
  | .addReg rd rn rm =>
      { st with regs := writeReg st.regs rd (st.regs rn + st.regs rm), pc := st.pc + 4#64 }
  | .addImm12 rd rn imm12 =>
      { st with regs := writeReg st.regs rd (st.regs rn + BitVec.ofNat 64 (imm12 % 4096)),
                pc := st.pc + 4#64 }
  | .adrp rd pageDelta =>
      let pageBase := st.pc &&& ~~~(0xFFF#64)
      let res := pageBase + BitVec.ofInt 64 (pageDelta * 4096)
      { st with regs := writeReg st.regs rd res, pc := st.pc + 4#64 }
  | .ldr rd rn off =>
      { st with regs := writeReg st.regs rd (st.mem (st.regs rn + off)), pc := st.pc + 4#64 }
  | .str rt rn off =>
      let addr := st.regs rn + off
      let mem' := fun a => if a = addr then st.regs rt else st.mem a
      { st with mem := mem', pc := st.pc + 4#64 }
  | .branch deltaWords =>
      { st with pc := st.pc + BitVec.ofInt 64 (deltaWords * 4) }
  | .branchLink deltaWords =>
      { st with regs := writeReg st.regs lr (st.pc + 4#64),
                pc := st.pc + BitVec.ofInt 64 (deltaWords * 4) }
  | .nop =>
      { st with pc := st.pc + 4#64 }

/-- Multi-step execution of a finite instruction sequence. -/
def execProg (st : MachState) : List ArmInst → MachState
  | [] => st
  | i :: is => execProg (execInst st i) is

/-- An instruction respects allocation pool `pool` iff any explicit destination GPR it writes
    belongs to `pool` (implicit `lr = x30` writes by `BL` are architectural link updates). -/
def instRespectsPool (pool : List Reg) : ArmInst → Prop
  | .movImm rd _     => rd ∈ pool
  | .addReg rd _ _   => rd ∈ pool
  | .addImm12 rd _ _ => rd ∈ pool
  | .adrp rd _       => rd ∈ pool
  | .ldr rd _ _      => rd ∈ pool
  | .str _ _ _       => True
  | .branch _        => True
  | .branchLink _    => True
  | .nop             => True

/-- `lr` (`x30`) is distinct from `x18`. -/
theorem lr_ne_x18 : x18 ≠ lr := by decide

/-- Single-step `x18` immutability: if `x18 ∉ pool` and `instRespectsPool pool inst`,
    then executing `inst` leaves `st.regs x18` strictly unchanged. -/
theorem execInst_preserves_x18 (pool : List Reg) (hno18 : x18 ∉ pool)
    (st : MachState) (inst : ArmInst) (hresp : instRespectsPool pool inst) :
    (execInst st inst).regs x18 = st.regs x18 := by
  cases inst with
  | movImm rd imm =>
      exact writeReg_preserves_ne st.regs rd x18 imm (fun h => hno18 (h ▸ hresp))
  | addReg rd rn rm =>
      exact writeReg_preserves_ne st.regs rd x18 _ (fun h => hno18 (h ▸ hresp))
  | addImm12 rd rn imm12 =>
      exact writeReg_preserves_ne st.regs rd x18 _ (fun h => hno18 (h ▸ hresp))
  | adrp rd pageDelta =>
      exact writeReg_preserves_ne st.regs rd x18 _ (fun h => hno18 (h ▸ hresp))
  | ldr rd rn off =>
      exact writeReg_preserves_ne st.regs rd x18 _ (fun h => hno18 (h ▸ hresp))
  | str rt rn off => rfl
  | branch deltaWords => rfl
  | branchLink deltaWords =>
      exact writeReg_preserves_ne st.regs lr x18 (st.pc + 4#64) lr_ne_x18
  | nop => rfl

/-- Multi-step `x18` immutability: executing ANY program whose instructions respect `pool`
    with `x18 ∉ pool` preserves `x18` identically from start to finish. -/
theorem execProg_preserves_x18 (pool : List Reg) (hno18 : x18 ∉ pool)
    (prog : List ArmInst) (hresp : ∀ i ∈ prog, instRespectsPool pool i)
    (st : MachState) :
    (execProg st prog).regs x18 = st.regs x18 := by
  induction prog generalizing st with
  | nil => rfl
  | cons i is ih =>
      have hi : instRespectsPool pool i := hresp i (List.mem_cons_self ..)
      have his : ∀ j ∈ is, instRespectsPool pool j :=
        fun j hj => hresp j (List.mem_cons_of_mem i hj)
      calc (execProg st (i :: is)).regs x18
          = (execProg (execInst st i) is).regs x18 := rfl
        _ = (execInst st i).regs x18 := ih his (execInst st i)
        _ = st.regs x18 := execInst_preserves_x18 pool hno18 st i hi

/-- Main Theorem 1 (Darwin `x18` Immutability):
    Under `darwinConfig` (`reserve_x18 = true`), any program whose destination registers
    are allocated from `allocPool darwinConfig` leaves `x18` strictly immutable. -/
theorem darwin_regalloc_x18_immutable
    (prog : List ArmInst)
    (hresp : ∀ i ∈ prog, instRespectsPool (allocPool darwinConfig) i)
    (st : MachState) :
    (execProg st prog).regs x18 = st.regs x18 :=
  execProg_preserves_x18 (allocPool darwinConfig) x18_not_mem_darwin_pool prog hresp st

/-- Verifier-Gated `x18` Immutability:
    If every written register in `prog` passes `validPhysReg darwinConfig` (or is `lr` via `BL`),
    then `x18` is strictly preserved across execution. -/
theorem darwin_verifier_x18_immutable
    (prog : List ArmInst)
    (hver : ∀ i ∈ prog, match i.writtenReg with
      | none => True
      | some r => validPhysReg darwinConfig r = true ∨ r = lr)
    (st : MachState) :
    (execProg st prog).regs x18 = st.regs x18 := by
  induction prog generalizing st with
  | nil => rfl
  | cons i is ih =>
      have hi := hver i (List.mem_cons_self ..)
      have his : ∀ j ∈ is, match j.writtenReg with
          | none => True
          | some r => validPhysReg darwinConfig r = true ∨ r = lr :=
        fun j hj => hver j (List.mem_cons_of_mem i hj)
      have hne_of_ok : ∀ r : Reg, validPhysReg darwinConfig r = true ∨ r = lr → x18 ≠ r := by
        intro r hr heq
        subst heq
        rcases hr with hv | hlr
        · simp [validPhysReg, darwinConfig] at hv
        · exact lr_ne_x18 hlr
      have hstep : (execInst st i).regs x18 = st.regs x18 := by
        cases i with
        | movImm rd imm => exact writeReg_preserves_ne st.regs rd x18 imm (hne_of_ok rd hi)
        | addReg rd rn rm => exact writeReg_preserves_ne st.regs rd x18 _ (hne_of_ok rd hi)
        | addImm12 rd rn imm12 => exact writeReg_preserves_ne st.regs rd x18 _ (hne_of_ok rd hi)
        | adrp rd pageDelta => exact writeReg_preserves_ne st.regs rd x18 _ (hne_of_ok rd hi)
        | ldr rd rn off => exact writeReg_preserves_ne st.regs rd x18 _ (hne_of_ok rd hi)
        | str rt rn off => rfl
        | branch deltaWords => rfl
        | branchLink deltaWords => exact writeReg_preserves_ne st.regs lr x18 (st.pc + 4#64) lr_ne_x18
        | nop => rfl
      calc (execProg st (i :: is)).regs x18
          = (execProg (execInst st i) is).regs x18 := rfl
        _ = (execInst st i).regs x18 := ih his (execInst st i)
        _ = st.regs x18 := hstep

/-! ============================================================================
    Part 3: `ADRP` (`PAGE21`) + `ADD` (`PAGEOFF12`) Exact 4096-Byte Page
            Reconstruction Within `±4 GiB`
    ============================================================================ -/

/-- AArch64 `ADRP` page granularity (`4096 = 2^12` bytes). -/
def PAGE_SIZE : Int := 4096

/-- Signed 21-bit `ADRP` page-delta bounds (`[-2^20, 2^20 - 1]` pages = `[-4 GiB, +4 GiB - 4 KiB]`). -/
def ADRP_MIN_PAGES : Int := -1048576
def ADRP_MAX_PAGES : Int := 1048575

/-- 4096-byte aligned page base of an integer address (`floor(addr / 4096) * 4096`). -/
def pageBaseInt (addr : Int) : Int :=
  (addr / PAGE_SIZE) * PAGE_SIZE

/-- 12-bit page offset of an integer address (`addr mod 4096 ∈ [0, 4095]`). -/
def pageOffInt (addr : Int) : Int :=
  addr % PAGE_SIZE

/-- Signed page delta between `pc` and `target` (`target/4096 - pc/4096`). -/
def pageDeltaInt (pc target : Int) : Int :=
  target / PAGE_SIZE - pc / PAGE_SIZE

/-- Predicate: signed 21-bit `PAGE21` page delta is in architectural range `[-2^20, 2^20 - 1]`. -/
def inPage21Range (d : Int) : Prop :=
  ADRP_MIN_PAGES ≤ d ∧ d ≤ ADRP_MAX_PAGES

/-- Exact decomposition of any integer address into 4096-byte page base + 12-bit page offset. -/
theorem pageBase_add_pageOff (addr : Int) :
    pageBaseInt addr + pageOffInt addr = addr := by
  unfold pageBaseInt pageOffInt PAGE_SIZE
  omega

/-- The 12-bit page offset always lies in `[0, 4095]`. -/
theorem pageOff_bounds (addr : Int) :
    0 ≤ pageOffInt addr ∧ pageOffInt addr < 4096 := by
  unfold pageOffInt PAGE_SIZE
  omega

/-- Exact algebraic `ADRP` (`PAGE21`) + `ADD` (`PAGEOFF12`) reconstruction over `Int`. -/
theorem adrp_add_reconstruct_int (pc target : Int) :
    (pageBaseInt pc + pageDeltaInt pc target * PAGE_SIZE) + pageOffInt target = target := by
  unfold pageBaseInt pageDeltaInt pageOffInt PAGE_SIZE
  omega

/-- Exact `±4 GiB` page-base range characterization:
    `inPage21Range (pageDeltaInt pc target)` holds iff the page-aligned distance
    `pageBaseInt target - pageBaseInt pc` lies in `[-4 GiB, +4 GiB - 4 KiB]`. -/
theorem inPage21Range_iff_pageBase_diff (pc target : Int) :
    inPage21Range (pageDeltaInt pc target) ↔
      (-4294967296 ≤ pageBaseInt target - pageBaseInt pc ∧
       pageBaseInt target - pageBaseInt pc ≤ 4294963200) := by
  unfold inPage21Range ADRP_MIN_PAGES ADRP_MAX_PAGES pageDeltaInt pageBaseInt PAGE_SIZE
  omega

/-- Sufficient byte-distance `±4 GiB` guard:
    Whenever `-(4 GiB - 4 KiB) ≤ target - pc ≤ +(4 GiB - 4 KiB)` (specifically
    `-4294963200 ≤ target - pc ∧ target - pc ≤ 4294963200`), `pageDeltaInt pc target`
    is guaranteed to fit in signed 21-bit `PAGE21` regardless of sub-page alignment. -/
theorem inPage21Range_of_byte_diff (pc target : Int)
    (hlo : -4294963200 ≤ target - pc) (hhi : target - pc ≤ 4294963200) :
    inPage21Range (pageDeltaInt pc target) := by
  unfold inPage21Range ADRP_MIN_PAGES ADRP_MAX_PAGES pageDeltaInt PAGE_SIZE
  omega

/-- Exact 32-bit AArch64 `ADRP` instruction encoder mirroring `zed/backend/arm64_full/encode.zed:319-331`:
    - bit 31: `op = 1` (`ADRP`)
    - bits `[30:29]`: `immlo` = low 2 bits of two's-complement 21-bit `imm21`
    - bits `[28:24]`: `10000` (`16`)
    - bits `[23:5]`:  `immhi` = upper 19 bits of two's-complement 21-bit `imm21`
    - bits `[4:0]`:   `rd` -/
def encodeAdrpWord (rd : Reg) (imm21 : Int) : Nat :=
  let u : Nat := (imm21 % (2 ^ 21)).toNat
  let immlo : Nat := u % 4
  let immhi : Nat := u / 4
  (1 * (2 ^ 31))
    + (immlo * (2 ^ 29))
    + (16 * (2 ^ 24))
    + (immhi * (2 ^ 5))
    + rd.val

/-- Encodes `ADRP` as a 32-bit `BitVec 32`. -/
def encodeAdrp (rd : Reg) (imm21 : Int) : Word32 :=
  BitVec.ofNat 32 (encodeAdrpWord rd imm21)

/-- Decodes the signed 21-bit `imm21` field from a 32-bit AArch64 `ADRP` word
    (`immlo = w[30:29]`, `immhi = w[23:5]`, sign-extended from 21 bits). -/
def decodeAdrpImm21 (w : Word32) : Int :=
  let n := w.toNat
  let immlo := (n / (2 ^ 29)) % 4
  let immhi := (n / (2 ^ 5)) % (2 ^ 19)
  let u : Nat := immhi * 4 + immlo
  if u < 2 ^ 20 then (u : Int) else (u : Int) - (2 ^ 21 : Int)

/-- Decodes the destination register `rd = w[4:0]` from an `ADRP` word. -/
def decodeAdrpRd (w : Word32) : Reg :=
  ⟨w.toNat % 32, by omega⟩

/-- The raw `encodeAdrpWord` value is strictly less than `2^32`. -/
theorem encodeAdrpWord_lt (rd : Reg) (imm21 : Int) :
    encodeAdrpWord rd imm21 < 2 ^ 32 := by
  unfold encodeAdrpWord
  dsimp only
  have hmod : 0 ≤ imm21 % (2 ^ 21 : Int) ∧ imm21 % (2 ^ 21 : Int) < 2 ^ 21 := by omega
  have hu : (imm21 % (2 ^ 21 : Int)).toNat < 2 ^ 21 := by omega
  have hrd : rd.val < 32 := rd.isLt
  omega

/-- Bit-Exact `ADRP` Immediate Round-Trip Theorem:
    For EVERY destination register `rd` and EVERY signed 21-bit page delta
    `d ∈ [-1048576, 1048575]`, decoding `encodeAdrp rd d` recovers `d` bit-exactly. -/
theorem decodeAdrpImm21_encodeAdrp (rd : Reg) (d : Int) (hr : inPage21Range d) :
    decodeAdrpImm21 (encodeAdrp rd d) = d := by
  unfold decodeAdrpImm21 encodeAdrp
  dsimp only
  have hlt := encodeAdrpWord_lt rd d
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold encodeAdrpWord
  dsimp only
  unfold inPage21Range ADRP_MIN_PAGES ADRP_MAX_PAGES at hr
  have hrd : rd.val < 32 := rd.isLt
  have hmod : 0 ≤ d % (2 ^ 21 : Int) ∧ d % (2 ^ 21 : Int) < 2 ^ 21 := by omega
  have hu : (d % (2 ^ 21 : Int)).toNat < 2 ^ 21 := by omega
  generalize hu_eq : (d % (2 ^ 21 : Int)).toNat = u at hu ⊢
  have hhi : (1 * 2 ^ 31 + u % 4 * 2 ^ 29 + 16 * 2 ^ 24 + u / 4 * 2 ^ 5 + rd.val) / 2 ^ 5 % 2 ^ 19 = u / 4 := by
    omega
  have hlo_div : (1 * 2 ^ 31 + u % 4 * 2 ^ 29 + 16 * 2 ^ 24 + u / 4 * 2 ^ 5 + rd.val) / 2 ^ 29 = 4 + u % 4 := by
    omega
  have hlo : (1 * 2 ^ 31 + u % 4 * 2 ^ 29 + 16 * 2 ^ 24 + u / 4 * 2 ^ 5 + rd.val) / 2 ^ 29 % 4 = u % 4 := by
    rw [hlo_div]; omega
  rw [hhi, hlo]
  have hrecomb : u / 4 * 4 + u % 4 = u := by omega
  rw [hrecomb]
  by_cases hsign : u < 2 ^ 20
  · simp only [hsign, ↓reduceIte]; omega
  · simp only [hsign, ↓reduceIte]; omega

/-- Bit-Exact `ADRP` Destination Register Round-Trip Theorem. -/
theorem decodeAdrpRd_encodeAdrp (rd : Reg) (d : Int) :
    decodeAdrpRd (encodeAdrp rd d) = rd := by
  apply Fin.ext
  unfold decodeAdrpRd encodeAdrp
  dsimp only
  have hlt := encodeAdrpWord_lt rd d
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold encodeAdrpWord
  dsimp only
  have hrd : rd.val < 32 := rd.isLt
  omega

/-- Exact 32-bit AArch64 `ADD Xd, Xn, #imm12` (`sh = 0`) encoder (`PAGEOFF12`):
    `0x91000000 | (imm12 << 10) | (rn << 5) | rd`. -/
def encodeAddImm12Word (rd rn : Reg) (imm12 : Nat) : Nat :=
  0x91000000 + (imm12 % 4096) * (2 ^ 10) + rn.val * (2 ^ 5) + rd.val

/-- Encodes `ADD Xd, Xn, #imm12` as a 32-bit `BitVec 32`. -/
def encodeAddImm12 (rd rn : Reg) (imm12 : Nat) : Word32 :=
  BitVec.ofNat 32 (encodeAddImm12Word rd rn imm12)

/-- Decodes the unsigned 12-bit immediate `imm12 = w[21:10]` from `ADD (immediate)`. -/
def decodeAddImm12 (w : Word32) : Nat :=
  (w.toNat / (2 ^ 10)) % 4096

/-- `encodeAddImm12Word` is strictly less than `2^32`. -/
theorem encodeAddImm12Word_lt (rd rn : Reg) (imm12 : Nat) :
    encodeAddImm12Word rd rn imm12 < 2 ^ 32 := by
  unfold encodeAddImm12Word
  have hrd := rd.isLt
  have hrn := rn.isLt
  omega

/-- Bit-Exact `ADD` (`PAGEOFF12`) Immediate Round-Trip Theorem:
    For every `imm12 < 4096`, decoding `encodeAddImm12 rd rn imm12` recovers `imm12`. -/
theorem decodeAddImm12_encodeAddImm12 (rd rn : Reg) (imm12 : Nat) (h : imm12 < 4096) :
    decodeAddImm12 (encodeAddImm12 rd rn imm12) = imm12 := by
  unfold decodeAddImm12 encodeAddImm12
  have hlt := encodeAddImm12Word_lt rd rn imm12
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold encodeAddImm12Word
  have hrd := rd.isLt
  have hrn := rn.isLt
  omega

/-- Hardware 64-bit semantics of executing an encoded `ADRP` instruction at `pc`:
    `(pc & ~0xFFF) + signExtend64(imm21 << 12)`. -/
def execAdrp64 (pc : Word64) (w : Word32) : Word64 :=
  (pc &&& ~~~(0xFFF#64)) + BitVec.ofInt 64 (decodeAdrpImm21 w * 4096)

/-- Hardware 64-bit semantics of executing an encoded `ADD Xd, Xn, #imm12` on `base`. -/
def execAddImm12_64 (base : Word64) (w : Word32) : Word64 :=
  base + BitVec.ofNat 64 (decodeAddImm12 w)

/-- Helper: bit `i` of `0xFFF#64` is `true` iff `i < 12`. -/
theorem getLsbD_fff64 (i : Nat) : (0xFFF#64).getLsbD i = decide (i < 12) := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < 12
  · have h64 : i < 64 := by omega
    simp only [h64, decide_true, Bool.true_and, hi]
    have htb : Nat.testBit 0xFFF i = true := by
      have : ∀ k : Fin 12, Nat.testBit 0xFFF k.val = true := by decide
      exact this ⟨i, hi⟩
    exact htb
  · simp only [hi, decide_false]
    have htb : Nat.testBit 0xFFF i = false := by
      apply Nat.testBit_lt_two_pow
      have h12 : 4096 ≤ 2 ^ i := by
        calc 4096 = 2 ^ 12 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp [htb]

/-- Bitwise clearing of the low 12 bits equals `(pc >>> 12) <<< 12` in `BitVec 64`. -/
theorem bv64_and_not_fff_eq_shift (pc : Word64) :
    pc &&& ~~~(0xFFF#64) = (pc >>> 12) <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_fff64,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h12 : i < 12
  · simp [hi, h12]
  · have hsub : 12 + (i - 12) = i := by omega
    simp [hi, h12, hsub]

/-- Bitwise clearing of the low 12 bits equals `(pc.toNat / 4096) * 4096` in `BitVec 64`. -/
theorem bv64_and_not_fff_toNat (pc : Word64) :
    (pc &&& ~~~(0xFFF#64)).toNat = (pc.toNat / 4096) * 4096 := by
  rw [bv64_and_not_fff_eq_shift]
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  have hpc : pc.toNat < 2 ^ 64 := pc.isLt
  have hshr : pc.toNat >>> 12 = pc.toNat / 4096 := by
    rw [Nat.shiftRight_eq_div_pow]
  have hshl : (pc.toNat / 4096) <<< 12 = (pc.toNat / 4096) * 4096 := by
    rw [Nat.shiftLeft_eq]
  rw [hshr, hshl]
  omega

/-- Main Theorem 2 (Exact 64-Bit `ADRP` + `ADD` Page Reconstruction Within `±4 GiB`):
    For ANY 64-bit `pc` and ANY 64-bit `target` whose page delta
    `d = (target.toNat : Int) / 4096 - (pc.toNat : Int) / 4096` lies in `[-2^20, 2^20 - 1]`
    (i.e. within `±4 GiB`), encoding `ADRP rd, d` (`PAGE21`) followed by
    `ADD rd, rd, (target.toNat % 4096)` (`PAGEOFF12`) and executing both on 64-bit
    hardware reconstructs `target` **bit-exactly**. -/
theorem adrp_add_exact_reconstruction_64 (rd : Reg) (pc target : Word64)
    (hrange : inPage21Range (pageDeltaInt (pc.toNat : Int) (target.toNat : Int))) :
    let d := pageDeltaInt (pc.toNat : Int) (target.toNat : Int)
    let wAdrp := encodeAdrp rd d
    let wAdd  := encodeAddImm12 rd rd (target.toNat % 4096)
    execAddImm12_64 (execAdrp64 pc wAdrp) wAdd = target := by
  intro d wAdrp wAdd
  unfold execAddImm12_64 execAdrp64
  have hdecAdrp : decodeAdrpImm21 wAdrp = d := decodeAdrpImm21_encodeAdrp rd d hrange
  have hdecAdd : decodeAddImm12 wAdd = target.toNat % 4096 :=
    decodeAddImm12_encodeAddImm12 rd rd (target.toNat % 4096) (Nat.mod_lt _ (by decide))
  rw [hdecAdrp, hdecAdd]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv64_and_not_fff_toNat, BitVec.toNat_ofNat]
  rw [BitVec.toNat_ofInt]
  have hpc_lt : pc.toNat < 2 ^ 64 := pc.isLt
  have htgt_lt : target.toNat < 2 ^ 64 := target.isLt
  have hmod_off : target.toNat % 4096 % 2 ^ 64 = target.toNat % 4096 := by omega
  rw [hmod_off]
  have hd_eq : d = (target.toNat : Int) / 4096 - (pc.toNat : Int) / 4096 := rfl
  have h_int :
      (((pc.toNat / 4096 * 4096 : Nat) : Int) + (d * 4096) % (2 ^ 64 : Int) +
       ((target.toNat % 4096 : Nat) : Int)) % (2 ^ 64 : Int) = (target.toNat : Int) := by
    have h1 : (((pc.toNat / 4096 * 4096 : Nat) : Int) + d * 4096 +
               ((target.toNat % 4096 : Nat) : Int)) = (target.toNat : Int) := by
      rw [hd_eq]; omega
    have h2 : (((pc.toNat / 4096 * 4096 : Nat) : Int) + (d * 4096) % (2 ^ 64 : Int) +
               ((target.toNat % 4096 : Nat) : Int)) % (2 ^ 64 : Int) =
              (((pc.toNat / 4096 * 4096 : Nat) : Int) + d * 4096 +
               ((target.toNat % 4096 : Nat) : Int)) % (2 ^ 64 : Int) := by
      omega
    rw [h2, h1]
    omega
  omega

/-- End-to-end `MachState` theorem combining `ADRP` + `ADD` exact address reconstruction
    with Darwin `x18` immutability when `rd ≠ x18` (and `rd ≠ spZr`). -/
theorem execProg_adrp_add_reconstruct_and_preserve_x18
    (rd : Reg) (hrd_ne_x18 : x18 ≠ rd) (hrd_ne_sp : rd ≠ spZr)
    (st : MachState) (target : Word64)
    (hrange : inPage21Range (pageDeltaInt (st.pc.toNat : Int) (target.toNat : Int))) :
    let d := pageDeltaInt (st.pc.toNat : Int) (target.toNat : Int)
    let st' := execProg st [.adrp rd d, .addImm12 rd rd (target.toNat % 4096)]
    st'.regs rd = target ∧ st'.regs x18 = st.regs x18 := by
  intro d st'
  have hreconst := adrp_add_exact_reconstruction_64 rd st.pc target hrange
  have hdecAdrp := decodeAdrpImm21_encodeAdrp rd d hrange
  have hdecAdd := decodeAddImm12_encodeAddImm12 rd rd (target.toNat % 4096) (Nat.mod_lt _ (by decide))
  dsimp only [execAddImm12_64, execAdrp64] at hreconst
  rw [hdecAdrp, hdecAdd] at hreconst
  constructor
  · dsimp only [st', execProg, execInst, writeReg]
    simp only [hrd_ne_sp, ↓reduceIte, Nat.mod_mod]
    exact hreconst
  · dsimp only [st', execProg, execInst]
    rw [writeReg_preserves_ne _ rd x18 _ hrd_ne_x18,
        writeReg_preserves_ne _ rd x18 _ hrd_ne_x18]

/-- Mach-O `ARM64_RELOC_ADDEND` + `PAGE21`/`PAGEOFF12` composition:
    Targeting `sym + addend` with a valid 24-bit Mach-O addend reconstructs `eff = sym + addend`
    exactly whenever `eff`'s page is within `±4 GiB` of `pc`. -/
theorem macho_addend_adrp_add_reconstruct (pc sym addend : Int)
    (_hadd : machoAddendValid addend = true)
    (hrange : inPage21Range (pageDeltaInt pc (sym + addend))) :
    let eff := sym + addend
    inPage21Range (pageDeltaInt pc eff) ∧
    (pageBaseInt pc + pageDeltaInt pc eff * PAGE_SIZE) + pageOffInt eff = eff := by
  exact ⟨hrange, adrp_add_reconstruct_int pc (sym + addend)⟩

/-! ============================================================================
    Part 4: `B`/`BL` (`BRANCH26`) 4-Byte Aligned Signed 28-Bit Range Soundness
    ============================================================================ -/

/-- AArch64 fixed instruction width in bytes (`4`). -/
def INSN_BYTES : Int := 4

/-- Signed 26-bit word displacement bounds (`[-2^25, 2^25 - 1]` instructions). -/
def BRANCH26_MIN_WORDS : Int := -33554432
def BRANCH26_MAX_WORDS : Int := 33554431

/-- Exact 4-byte aligned signed 28-bit byte displacement bounds (`[-2^27, 2^27 - 4]` = `[-128 MiB, +128 MiB - 4]`). -/
def BRANCH26_MIN_BYTES : Int := -134217728
def BRANCH26_MAX_BYTES : Int := 134217724

/-- AArch64 `B` (`0x14000000`) and `BL` (`0x94000000`) opcode bases. -/
def A64_B_BASE  : Nat := 0x14000000
def A64_BL_BASE : Nat := 0x94000000

/-- Predicate: signed 26-bit instruction-word displacement is in range `[-2^25, 2^25 - 1]`. -/
def inBranch26WordRange (deltaWords : Int) : Prop :=
  BRANCH26_MIN_WORDS ≤ deltaWords ∧ deltaWords ≤ BRANCH26_MAX_WORDS

/-- Predicate: 4-byte aligned byte displacement is in signed 28-bit range `[-128 MiB, +128 MiB - 4]`. -/
def inBranch26ByteRange (deltaBytes : Int) : Prop :=
  deltaBytes % 4 = 0 ∧ BRANCH26_MIN_BYTES ≤ deltaBytes ∧ deltaBytes ≤ BRANCH26_MAX_BYTES

/-- Exact equivalence between 4-byte aligned signed 28-bit byte range and signed 26-bit word range. -/
theorem branch26_byte_word_equiv (pc target : Int)
    (hpc : pc % 4 = 0) (htgt : target % 4 = 0) :
    ((target - pc) / 4) * 4 = target - pc ∧
    (inBranch26WordRange ((target - pc) / 4) ↔ inBranch26ByteRange (target - pc)) := by
  unfold inBranch26WordRange inBranch26ByteRange
  unfold BRANCH26_MIN_WORDS BRANCH26_MAX_WORDS BRANCH26_MIN_BYTES BRANCH26_MAX_BYTES
  omega

/-- Exact 32-bit AArch64 `B` / `BL` (`BRANCH26`) encoder mirroring `macho64.zed:85`:
    `base + (deltaWords mod 2^26)` where `base = 0x94000000` (`BL`) or `0x14000000` (`B`). -/
def encodeBranch26Word (isLink : Bool) (deltaWords : Int) : Nat :=
  let base := if isLink then A64_BL_BASE else A64_B_BASE
  base + (deltaWords % (67108864 : Int)).toNat

/-- Encodes `B` or `BL` as a 32-bit `BitVec 32`. -/
def encodeBranch26 (isLink : Bool) (deltaWords : Int) : Word32 :=
  BitVec.ofNat 32 (encodeBranch26Word isLink deltaWords)

/-- Decodes the signed 26-bit instruction-word displacement from `B`/`BL` (`imm26 = w[25:0]`). -/
def decodeBranch26Words (w : Word32) : Int :=
  let u : Nat := w.toNat % (2 ^ 26)
  if u < 2 ^ 25 then (u : Int) else (u : Int) - (2 ^ 26 : Int)

/-- Decodes whether a `BRANCH26` instruction word is `BL` (`bit 31 = 1`) vs `B` (`bit 31 = 0`). -/
def decodeBranch26IsLink (w : Word32) : Bool :=
  (w.toNat / (2 ^ 31)) % 2 == 1

/-- `encodeBranch26Word` is strictly less than `2^32`. -/
theorem encodeBranch26Word_lt (isLink : Bool) (deltaWords : Int) :
    encodeBranch26Word isLink deltaWords < 2 ^ 32 := by
  unfold encodeBranch26Word A64_BL_BASE A64_B_BASE
  dsimp only
  have hmod : 0 ≤ deltaWords % (67108864 : Int) ∧ deltaWords % (67108864 : Int) < 67108864 := by omega
  have hu : (deltaWords % (67108864 : Int)).toNat < 67108864 := by omega
  cases isLink <;> simp <;> omega

/-- Bit-Exact `BRANCH26` Immediate Round-Trip Theorem:
    For BOTH `B` and `BL` and EVERY `w ∈ [-33554432, 33554431]`,
    decoding `encodeBranch26 isLink w` recovers `w` bit-exactly. -/
theorem decodeBranch26Words_encodeBranch26 (isLink : Bool) (w : Int)
    (hr : inBranch26WordRange w) :
    decodeBranch26Words (encodeBranch26 isLink w) = w := by
  unfold decodeBranch26Words encodeBranch26
  have hlt := encodeBranch26Word_lt isLink w
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold encodeBranch26Word A64_BL_BASE A64_B_BASE
  unfold inBranch26WordRange BRANCH26_MIN_WORDS BRANCH26_MAX_WORDS at hr
  dsimp only
  have hmod : 0 ≤ w % (67108864 : Int) ∧ w % (67108864 : Int) < 67108864 := by omega
  have hu : (w % (67108864 : Int)).toNat < 67108864 := by omega
  generalize hu_eq : (w % (67108864 : Int)).toNat = u at hu ⊢
  cases isLink
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hrem : (0x14000000 + u) % 2 ^ 26 = u := by omega
    rw [hrem]
    by_cases hs : u < 2 ^ 25
    · simp only [hs, ↓reduceIte]; omega
    · simp only [hs, ↓reduceIte]; omega
  · simp only [↓reduceIte]
    have hrem : (0x94000000 + u) % 2 ^ 26 = u := by omega
    rw [hrem]
    by_cases hs : u < 2 ^ 25
    · simp only [hs, ↓reduceIte]; omega
    · simp only [hs, ↓reduceIte]; omega

/-- `B` (`0x14000000`) and `BL` (`0x94000000`) link-bit discrimination is exact. -/
theorem decodeBranch26IsLink_encodeBranch26 (isLink : Bool) (w : Int) :
    decodeBranch26IsLink (encodeBranch26 isLink w) = isLink := by
  unfold decodeBranch26IsLink encodeBranch26
  have hlt := encodeBranch26Word_lt isLink w
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold encodeBranch26Word A64_BL_BASE A64_B_BASE
  dsimp only
  have hmod : 0 ≤ w % (67108864 : Int) ∧ w % (67108864 : Int) < 67108864 := by omega
  have hu : (w % (67108864 : Int)).toNat < 67108864 := by omega
  cases isLink <;> simp <;> omega

/-- Hardware 64-bit target address computation for an encoded `B`/`BL` instruction at `pc`:
    `pc + signExtend64(imm26 << 2)`. -/
def execBranch26_64 (pc : Word64) (w : Word32) : Word64 :=
  pc + BitVec.ofInt 64 (decodeBranch26Words w * 4)

/-- Main Theorem 3 (Exact 64-Bit `B`/`BL` (`BRANCH26`) Target Reconstruction):
    For ANY 4-byte aligned 64-bit `pc` and `target` whose signed byte displacement
    `target - pc` lies in the 4-byte aligned signed 28-bit range `[-134217728, 134217724]`
    (`[-128 MiB, +128 MiB - 4]`), encoding `B` or `BL` with `(target - pc) / 4` and
    executing it at `pc` jumps to `target` **bit-exactly**. -/
theorem branch26_exact_target_64 (isLink : Bool) (pc target : Word64)
    (hrange : inBranch26ByteRange ((target.toNat : Int) - (pc.toNat : Int))) :
    let deltaWords := ((target.toNat : Int) - (pc.toNat : Int)) / 4
    let w := encodeBranch26 isLink deltaWords
    execBranch26_64 pc w = target := by
  intro deltaWords w
  unfold execBranch26_64
  have hwr : inBranch26WordRange deltaWords := by
    unfold inBranch26WordRange BRANCH26_MIN_WORDS BRANCH26_MAX_WORDS
    unfold inBranch26ByteRange BRANCH26_MIN_BYTES BRANCH26_MAX_BYTES at hrange
    dsimp only [deltaWords]
    omega
  have hdec : decodeBranch26Words w = deltaWords :=
    decodeBranch26Words_encodeBranch26 isLink deltaWords hwr
  rw [hdec]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  have hpc_lt : pc.toNat < 2 ^ 64 := pc.isLt
  have htgt_lt : target.toNat < 2 ^ 64 := target.isLt
  have hmul : deltaWords * 4 = (target.toNat : Int) - (pc.toNat : Int) := by
    unfold inBranch26ByteRange at hrange
    dsimp only [deltaWords]
    omega
  rw [hmul]
  have h_int :
      ((pc.toNat : Int) + ((target.toNat : Int) - (pc.toNat : Int)) % (2 ^ 64 : Int)) % (2 ^ 64 : Int) =
      (target.toNat : Int) := by
    omega
  omega

/-- Operational `BL` soundness: sets `pc' = target`, `lr' = pc + 4`, and preserves `x18`. -/
theorem execInst_bl_sound (st : MachState) (target : Word64)
    (hrange : inBranch26ByteRange ((target.toNat : Int) - (st.pc.toNat : Int))) :
    let deltaWords := ((target.toNat : Int) - (st.pc.toNat : Int)) / 4
    let st' := execInst st (.branchLink deltaWords)
    st'.pc = target ∧ st'.regs lr = st.pc + 4#64 ∧ st'.regs x18 = st.regs x18 := by
  intro deltaWords st'
  have ht := branch26_exact_target_64 true st.pc target hrange
  have hwr : inBranch26WordRange deltaWords := by
    unfold inBranch26WordRange BRANCH26_MIN_WORDS BRANCH26_MAX_WORDS
    unfold inBranch26ByteRange BRANCH26_MIN_BYTES BRANCH26_MAX_BYTES at hrange
    dsimp only [deltaWords]
    omega
  have hdec := decodeBranch26Words_encodeBranch26 true deltaWords hwr
  dsimp only [execBranch26_64] at ht
  rw [hdec] at ht
  refine ⟨ht, ?_, ?_⟩
  · dsimp only [st', execInst, writeReg]
    have hlr_ne_sp : lr ≠ spZr := by decide
    simp only [hlr_ne_sp, ↓reduceIte]
  · exact writeReg_preserves_ne st.regs lr x18 (st.pc + 4#64) lr_ne_x18

/-- Operational `B` soundness: sets `pc' = target`, preserves `lr`, and preserves `x18`. -/
theorem execInst_b_sound (st : MachState) (target : Word64)
    (hrange : inBranch26ByteRange ((target.toNat : Int) - (st.pc.toNat : Int))) :
    let deltaWords := ((target.toNat : Int) - (st.pc.toNat : Int)) / 4
    let st' := execInst st (.branch deltaWords)
    st'.pc = target ∧ st'.regs lr = st.regs lr ∧ st'.regs x18 = st.regs x18 := by
  intro deltaWords st'
  have ht := branch26_exact_target_64 false st.pc target hrange
  have hwr : inBranch26WordRange deltaWords := by
    unfold inBranch26WordRange BRANCH26_MIN_WORDS BRANCH26_MAX_WORDS
    unfold inBranch26ByteRange BRANCH26_MIN_BYTES BRANCH26_MAX_BYTES at hrange
    dsimp only [deltaWords]
    omega
  have hdec := decodeBranch26Words_encodeBranch26 false deltaWords hwr
  dsimp only [execBranch26_64] at ht
  rw [hdec] at ht
  exact ⟨ht, rfl, rfl⟩

/-- Exact model of the fail-closed guard in `arm64_patch_bl26` (`zed/backend/arm64/macho64.zed:78-84`). -/
def patchBl26Guard (codeLen relocOff targetOff : Int) : Bool :=
  let delta := (targetOff - relocOff) / 4
  decide (0 ≤ relocOff ∧ relocOff + 4 ≤ codeLen ∧
          relocOff % 4 = 0 ∧ targetOff % 4 = 0 ∧
          BRANCH26_MIN_WORDS ≤ delta ∧ delta ≤ BRANCH26_MAX_WORDS)

/-- Fail-Closed `arm64_patch_bl26` Soundness Theorem:
    Whenever `patchBl26Guard` accepts, the patch site is in-bounds and 4-byte aligned,
    the displacement is in the exact signed 28-bit 4-byte-aligned range, and the patched
    `BL` word decodes back to `targetOff`. -/
theorem patchBl26Guard_sound (codeLen relocOff targetOff : Int)
    (hok : patchBl26Guard codeLen relocOff targetOff = true) :
    0 ≤ relocOff ∧ relocOff + 4 ≤ codeLen ∧
    inBranch26ByteRange (targetOff - relocOff) ∧
    relocOff + decodeBranch26Words (encodeBranch26 true ((targetOff - relocOff) / 4)) * 4 = targetOff := by
  unfold patchBl26Guard at hok
  simp only [decide_eq_true_eq] at hok
  rcases hok with ⟨h0, hlen, hralign, htalign, hmin, hmax⟩
  have hwr : inBranch26WordRange ((targetOff - relocOff) / 4) := ⟨hmin, hmax⟩
  have heq := branch26_byte_word_equiv relocOff targetOff hralign htalign
  have hbr : inBranch26ByteRange (targetOff - relocOff) := heq.2.mp hwr
  have hdec := decodeBranch26Words_encodeBranch26 true ((targetOff - relocOff) / 4) hwr
  refine ⟨h0, hlen, hbr, ?_⟩
  rw [hdec, heq.1]
  omega

/-! ============================================================================
    Part 5: Explicit Fail-Closed Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- Counterexample 1: Without `reserve_x18 = true` (`linuxConfig`), `x18` IS in the
    allocation pool (slot 28) and an instruction writing `x18` mutates `x18`. -/
theorem neg_ctrl_linux_pool_can_clobber_x18 :
    x18 ∈ allocPool linuxConfig ∧
    ∃ st : MachState,
      (execInst st (.movImm x18 0xDEAD#64)).regs x18 ≠ st.regs x18 := by
  constructor
  · decide
  · refine ⟨⟨fun _ => 0#64, 0#64, fun _ => 0#64⟩, ?_⟩
    decide

/-- Counterexample 2: `PAGE21` positive overflow (`d = 2^20 = 1048576`) wraps to `-1048576`
    (`-4 GiB` error), proving the upper bound `2^20 - 1` is tight and necessary. -/
theorem neg_ctrl_page21_pos_overflow :
    ¬ inPage21Range 1048576 ∧
    decodeAdrpImm21 (encodeAdrp x0 1048576) = -1048576 := by
  constructor
  · unfold inPage21Range ADRP_MAX_PAGES; omega
  · decide

/-- Counterexample 3: `PAGE21` negative underflow (`d = -2^20 - 1 = -1048577`) wraps to `+1048575`,
    proving the lower bound `-2^20` is tight and necessary. -/
theorem neg_ctrl_page21_neg_underflow :
    ¬ inPage21Range (-1048577) ∧
    decodeAdrpImm21 (encodeAdrp x0 (-1048577)) = 1048575 := by
  constructor
  · unfold inPage21Range ADRP_MIN_PAGES; omega
  · decide

/-- Counterexample 4: `PAGEOFF12` overflow (`imm12 = 4096`) truncates to `0`, losing the page offset. -/
theorem neg_ctrl_pageoff12_overflow :
    decodeAddImm12 (encodeAddImm12 x0 x0 4096) = 0 := by
  decide

/-- Counterexample 5: `BRANCH26` misaligned target (`targetOff = 2`) is rejected by `patchBl26Guard`. -/
theorem neg_ctrl_branch26_misaligned_rejected :
    patchBl26Guard 64 0 2 = false ∧ ¬ inBranch26ByteRange 2 := by
  constructor
  · decide
  · unfold inBranch26ByteRange; omega

/-- Counterexample 6: `BRANCH26` positive overflow (`+128 MiB = 134217728` bytes = `2^25` words)
    is rejected by `patchBl26Guard` and wraps to `-33554432` words if encoded unguarded. -/
theorem neg_ctrl_branch26_pos_overflow :
    patchBl26Guard 200000000 0 134217728 = false ∧
    decodeBranch26Words (encodeBranch26 true 33554432) = -33554432 := by
  constructor
  · decide
  · decide

/-- Counterexample 7: `BRANCH26` negative underflow (`-128 MiB - 4 = -134217732` bytes = `-2^25 - 1` words)
    is rejected by `patchBl26Guard` and wraps to `+33554431` words if encoded unguarded. -/
theorem neg_ctrl_branch26_neg_underflow :
    patchBl26Guard 200000000 134217732 0 = false ∧
    decodeBranch26Words (encodeBranch26 true (-33554433)) = 33554431 := by
  constructor
  · decide
  · decide

/-- Counterexample 8: Out-of-range Mach-O 24-bit addends (`+2^23` and `-2^23 - 1`) are rejected. -/
theorem neg_ctrl_macho_addend_overflow :
    machoAddendValid 8388608 = false ∧ machoAddendValid (-8388609) = false := by
  decide

/-! ============================================================================
    Part 6: Kernel-Checked Executable Positive Witnesses (`by decide`)
    ============================================================================ -/

/-- Witness 1: All 28 Darwin allocation slots exclude `x18` and have exact count 28. -/
theorem witness_darwin_pool_excludes_x18 :
    x18 ∉ allocPool darwinConfig ∧ (allocPool darwinConfig).length = 28 := by
  decide

/-- Witness 2: `ADRP` + `ADD` exact 64-bit reconstruction for forward, backward,
    max-positive (`+4 GiB - 4 KiB`), and max-negative (`-4 GiB`) displacements. -/
theorem witness_adrp_add_64_extremes :
    let pc : Word64 := 0x0000000100004014#64
    let tFwd : Word64 := 0x0000000100008ABC#64
    let tBwd : Word64 := 0x0000000100000123#64
    let tMax : Word64 := 0x0000000200003FFF#64
    let tMin : Word64 := 0x0000000000004000#64
    execAddImm12_64 (execAdrp64 pc (encodeAdrp x16 (pageDeltaInt pc.toNat tFwd.toNat)))
      (encodeAddImm12 x16 x16 (tFwd.toNat % 4096)) = tFwd ∧
    execAddImm12_64 (execAdrp64 pc (encodeAdrp x16 (pageDeltaInt pc.toNat tBwd.toNat)))
      (encodeAddImm12 x16 x16 (tBwd.toNat % 4096)) = tBwd ∧
    execAddImm12_64 (execAdrp64 pc (encodeAdrp x16 (pageDeltaInt pc.toNat tMax.toNat)))
      (encodeAddImm12 x16 x16 (tMax.toNat % 4096)) = tMax ∧
    execAddImm12_64 (execAdrp64 pc (encodeAdrp x16 (pageDeltaInt pc.toNat tMin.toNat)))
      (encodeAddImm12 x16 x16 (tMin.toNat % 4096)) = tMin := by
  decide

/-- Witness 3: `B` and `BL` exact 64-bit target reconstruction at `0`, `+128 MiB - 4`,
    and `-128 MiB`, plus `patchBl26Guard` acceptance. -/
theorem witness_branch26_64_extremes :
    let pc : Word64 := 0x0000000108000000#64
    let tZero : Word64 := pc
    let tMax  : Word64 := 0x000000010FFFFFFC#64
    let tMin  : Word64 := 0x0000000100000000#64
    execBranch26_64 pc (encodeBranch26 true  0) = tZero ∧
    execBranch26_64 pc (encodeBranch26 true  33554431) = tMax ∧
    execBranch26_64 pc (encodeBranch26 false (-33554432)) = tMin ∧
    patchBl26Guard 200000000 0 134217724 = true ∧
    patchBl26Guard 200000000 134217728 0 = true := by
  decide

/-- Witness 4: Mach-O 64 magic, CPU type, and signed 24-bit addend boundary checks. -/
theorem witness_macho_header_and_addends :
    MH_MAGIC_64 = 4277009103 ∧
    CPU_TYPE_ARM64 = 16777228 ∧
    machoAddendValid (-8388608) = true ∧
    machoAddendValid 0 = true ∧
    machoAddendValid 8388607 = true := by
  decide

end ZedVerify.Macho64DarwinArm64Sound
