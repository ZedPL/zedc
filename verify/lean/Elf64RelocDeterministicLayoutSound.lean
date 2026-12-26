/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  ELF64 Relocatable Object Deterministic Section Layout, Symbol Table Ordering,
  and Signed 32-Bit `R_X86_64_PC32` Relocation Bounds Soundness
  (`zed/backend/x64_full/elf64.zed`, `zed/backend/x64_full/elf64_consts.zed`,
   `zed/backend/x64_full/bytes_util.zed`, `zed/backend/link/reloc_apply.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Elf64RelocDeterministicLayoutSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `partial`) covering:

    Part 1 — Alignment Arithmetic & Deterministic ELF64 Section Layout
      - `alignPad`, `alignUp` with exact divisibility, minimality, monotonicity,
        idempotence, and power-of-2 bitmask equivalence (`bytes_util.align_pad`)
      - `Elf64LayoutInput`, `Elf64SectionLayout`, `computeSectionLayout`
        mirroring `emit_elf_validated` in `zed/backend/x64_full/elf64.zed`
      - Exact alignment of `.text` (16), `.rodata` (16), `.rela.text` (8),
        `.symtab` (8), and section header table (8)
      - Strict non-overlapping section intervals, exact file size accounting,
        and layout determinism

    Part 2 — Multi-Function Unit Composition (`composeUnits`)
      - 16-byte NOP-padded function composition mirroring `compose_units`
      - Every function entry 16-byte aligned and pairwise non-overlapping
      - Shifted relocation offsets stay strictly in-bounds and preserve
        intra-unit relative displacements (translation invariance)

    Part 3 — ELF64 Symbol Table Ordering (`STB_LOCAL` before `STB_GLOBAL`)
      - Exact `sh_info = firstGlobal = 2 + roSyms.length` boundary
      - System V ELF64 ABI §4.4 partition: all indices `< firstGlobal` are
        `STB_LOCAL` and all indices `≥ firstGlobal` are `STB_GLOBAL`
      - Relocation symbol index mapping (`-1 ↦ 1` `.rodata`, `rs ↦ firstGlobal + rs`)
        resolves to the exact expected section/function/external symbol

    Part 4 — Little-Endian Signed 32-Bit Codec & `R_X86_64_PC32` Bounds Soundness
      - Exact two's-complement 4-byte little-endian `encodeI32LE` / `decodeI32LE`
        round-trip over `[-2^31, 2^31 - 1]`
      - In-place `patchI32` length preservation, exact read-back, and frame
        preservation for all bytes outside `[off, off + 4)`
      - `applyPc32Reloc` (`S + A - P` with `fitsI32` and bounds check):
        exact target preservation (`nextRIP + disp = symAddr` for `A = -4`),
        position independence for intra-section targets, and fail-closed
        rejection on `i32` overflow/underflow or out-of-bounds offset
      - Multi-relocation patching (`applyPc32Relocs`) over pairwise-disjoint
        4-byte windows preserving all jump/call targets and opcode bytes

    Part 5 — Master End-to-End Composition Theorem
      - `elf64_reloc_deterministic_layout_master`

    Part 6 — Counterexample / Negative-Control Theorems (`¬ ...`)
      - Unaligned `.rela.text` breaks `.symtab` 8-byte alignment
      - Local symbol placed after a global symbol violates `sh_info` partition
      - Unchecked `R_X86_64_PC32` overflow (`+2^31`) wraps to `-2^31` (wrong target)
      - Unchecked `R_X86_64_PC32` underflow (`-2^31 - 1`) wraps to `+2^31 - 1`
      - Overlapping 4-byte relocation windows corrupt prior patched displacement
      - Missing `-4` PC-relative addend on x86-64 `call rel32` misses target by +4

    Part 7 — Kernel-Checked Executable Witnesses & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Elf64RelocDeterministicLayoutSound.lean
-/

namespace ZedVerify.Elf64RelocDeterministicLayoutSound

/-! ============================================================================
    Part 1: Alignment Arithmetic & Deterministic ELF64 Section Layout
    ============================================================================ -/

/-- Exact System V ELF64 `EM_X86_64` header/record constants matching
    `zed/backend/x64_full/elf64_consts.zed` and `zed/backend/x64_full/elf64.zed`. -/
def ELF_EHDR_SIZE : Nat := 64
def ELF_SHDR_SIZE : Nat := 64
def ELF_SYM_SIZE : Nat := 24
def ELF_RELA_SIZE : Nat := 24
def ELF_NUM_SECTIONS : Nat := 8
def ELF_TEXT_ALIGN : Nat := 16
def ELF_TABLE_ALIGN : Nat := 8
def ELF_FIXED_LOCAL_SYMS : Nat := 2
def ELF_SYM_RODATA_SEC : Nat := 1

/-- Section header indices (`SHN_*`). -/
def SHN_UNDEF : Nat := 0
def SHN_TEXT : Nat := 1
def SHN_RODATA : Nat := 2

/-- x86-64 ELF64 relocation type codes. -/
def R_X86_64_64 : Nat := 1
def R_X86_64_PC32 : Nat := 2
def R_X86_64_PLT32 : Nat := 4

/-- x86-64 single-byte `NOP` opcode (`0x90 = 144`) used for inter-function alignment padding. -/
def OPC_NOP : Nat := 144

/-- Padding bytes needed to advance `len` to the next multiple of `align`. -/
def alignPad (len align : Nat) : Nat :=
  if len % align = 0 then 0 else align - len % align

/-- Next offset `≥ len` aligned to a multiple of `align`. -/
def alignUp (len align : Nat) : Nat :=
  len + alignPad len align

theorem alignPad_lt (len align : Nat) (halign : 0 < align) :
    alignPad len align < align := by
  unfold alignPad
  split
  · exact halign
  · have hmod : len % align < align := Nat.mod_lt len halign
    omega

theorem alignUp_ge (len align : Nat) : len ≤ alignUp len align := by
  unfold alignUp
  omega

theorem alignUp_dvd (len align : Nat) (halign : 0 < align) :
    align ∣ alignUp len align := by
  unfold alignUp alignPad
  split
  · rename_i hzero
    rw [Nat.add_zero]
    exact Nat.dvd_of_mod_eq_zero hzero
  · rename_i hne
    have hmod : len % align < align := Nat.mod_lt len halign
    have hdiv := Nat.div_add_mod len align
    refine ⟨len / align + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem alignUp_minimal (len align k : Nat) (halign : 0 < align)
    (hdvd : align ∣ k) (hle : len ≤ k) :
    alignUp len align ≤ k := by
  obtain ⟨q, rfl⟩ := hdvd
  unfold alignUp alignPad
  split
  · omega
  · rename_i hne
    have hmod : len % align < align := Nat.mod_lt len halign
    have hdiv := Nat.div_add_mod len align
    have hq_gt : len / align < q := by
      cases Nat.lt_or_ge (len / align) q with
      | inl hlt => exact hlt
      | inr hge =>
          have hmul : align * q ≤ align * (len / align) := Nat.mul_le_mul_left align hge
          omega
    have hmul : align * (len / align + 1) ≤ align * q := Nat.mul_le_mul_left align hq_gt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

theorem alignUp_idempotent (len align : Nat) (halign : 0 < align) :
    alignUp (alignUp len align) align = alignUp len align := by
  have hdvd : align ∣ alignUp len align := alignUp_dvd len align halign
  have hmod : alignUp len align % align = 0 := Nat.mod_eq_zero_of_dvd hdvd
  show alignUp len align + alignPad (alignUp len align) align = alignUp len align
  simp [alignPad, hmod]

theorem alignUp_mono (a b align : Nat) (halign : 0 < align) (hab : a ≤ b) :
    alignUp a align ≤ alignUp b align :=
  alignUp_minimal a align (alignUp b align) halign
    (alignUp_dvd b align halign) (Nat.le_trans hab (alignUp_ge b align))

/-- Equivalence of `bytes_util.align_pad` (`bitAnd(len, align - 1)`) with `alignPad`
    for power-of-2 alignments `2^k` (covering `ELF_TEXT_ALIGN = 16` and `ELF_TABLE_ALIGN = 8`). -/
theorem alignPad_pow2_bitand (len k : Nat) :
    (if (len &&& (2 ^ k - 1)) = 0 then 0 else 2 ^ k - (len &&& (2 ^ k - 1))) =
    alignPad len (2 ^ k) := by
  have hland : (len &&& (2 ^ k - 1)) = len % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod len k
  unfold alignPad
  rw [hland]

theorem alignPad_16_bitand (len : Nat) :
    (if (len &&& 15) = 0 then 0 else 16 - (len &&& 15)) = alignPad len ELF_TEXT_ALIGN :=
  alignPad_pow2_bitand len 4

theorem alignPad_8_bitand (len : Nat) :
    (if (len &&& 7) = 0 then 0 else 8 - (len &&& 7)) = alignPad len ELF_TABLE_ALIGN :=
  alignPad_pow2_bitand len 3

/-- Input section sizes for `emit_elf_validated` in `zed/backend/x64_full/elf64.zed`. -/
structure Elf64LayoutInput where
  codeLen : Nat
  rodataLen : Nat
  relocCount : Nat
  roSymCount : Nat
  fnCount : Nat
  extCount : Nat
  strtabLen : Nat
  shstrLen : Nat
  deriving DecidableEq, Repr

/-- Computed ELF64 relocatable object file offsets and sizes. -/
structure Elf64SectionLayout where
  firstGlobal : Nat
  symCount : Nat
  textOff : Nat
  textPad : Nat
  roOff : Nat
  roPad : Nat
  relaOff : Nat
  relaSz : Nat
  symOff : Nat
  symSz : Nat
  strOff : Nat
  shstrOff : Nat
  shdrPad : Nat
  shdrOff : Nat
  totalFileSize : Nat
  deriving DecidableEq, Repr

/-- Exact deterministic layout computation mirroring lines 410–424 of `elf64.zed`. -/
def computeSectionLayout (inp : Elf64LayoutInput) : Elf64SectionLayout :=
  let firstGlobal := ELF_FIXED_LOCAL_SYMS + inp.roSymCount
  let symCount := firstGlobal + inp.fnCount + inp.extCount
  let textOff := ELF_EHDR_SIZE
  let textPad := alignPad (textOff + inp.codeLen) ELF_TEXT_ALIGN
  let roOff := textOff + inp.codeLen + textPad
  let roPad := alignPad (roOff + inp.rodataLen) ELF_TABLE_ALIGN
  let relaOff := roOff + inp.rodataLen + roPad
  let relaSz := inp.relocCount * ELF_RELA_SIZE
  let symOff := relaOff + relaSz
  let symSz := symCount * ELF_SYM_SIZE
  let strOff := symOff + symSz
  let shstrOff := strOff + inp.strtabLen
  let shdrPad := alignPad (shstrOff + inp.shstrLen) ELF_TABLE_ALIGN
  let shdrOff := shstrOff + inp.shstrLen + shdrPad
  let totalFileSize := shdrOff + ELF_NUM_SECTIONS * ELF_SHDR_SIZE
  { firstGlobal, symCount, textOff, textPad, roOff, roPad,
    relaOff, relaSz, symOff, symSz, strOff, shstrOff,
    shdrPad, shdrOff, totalFileSize }

/-- Every aligned ELF64 section (`.text`, `.rodata`, `.rela.text`, `.symtab`,
    and the section header table) satisfies its exact System V ABI alignment. -/
theorem layout_all_sections_aligned (inp : Elf64LayoutInput) :
    let L := computeSectionLayout inp
    ELF_TEXT_ALIGN ∣ L.textOff ∧
    ELF_TEXT_ALIGN ∣ L.roOff ∧
    ELF_TABLE_ALIGN ∣ L.relaOff ∧
    ELF_TABLE_ALIGN ∣ L.symOff ∧
    ELF_TABLE_ALIGN ∣ L.shdrOff := by
  dsimp only [computeSectionLayout]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨4, rfl⟩
  · exact alignUp_dvd (ELF_EHDR_SIZE + inp.codeLen) ELF_TEXT_ALIGN (by decide)
  · exact alignUp_dvd _ ELF_TABLE_ALIGN (by decide)
  · have h1 : ELF_TABLE_ALIGN ∣
        (ELF_EHDR_SIZE + inp.codeLen + alignPad (ELF_EHDR_SIZE + inp.codeLen) ELF_TEXT_ALIGN +
          inp.rodataLen +
          alignPad (ELF_EHDR_SIZE + inp.codeLen +
            alignPad (ELF_EHDR_SIZE + inp.codeLen) ELF_TEXT_ALIGN + inp.rodataLen)
            ELF_TABLE_ALIGN) :=
      alignUp_dvd _ ELF_TABLE_ALIGN (by decide)
    have h2 : ELF_TABLE_ALIGN ∣ inp.relocCount * ELF_RELA_SIZE := by
      refine ⟨inp.relocCount * 3, ?_⟩
      unfold ELF_TABLE_ALIGN ELF_RELA_SIZE
      omega
    exact Nat.dvd_add h1 h2
  · exact alignUp_dvd _ ELF_TABLE_ALIGN (by decide)

/-- All emitted sections occupy strictly non-overlapping, monotonically ordered
    file byte intervals within `[0, totalFileSize)`. -/
theorem layout_non_overlapping (inp : Elf64LayoutInput) :
    let L := computeSectionLayout inp
    ELF_EHDR_SIZE ≤ L.textOff ∧
    L.textOff + inp.codeLen ≤ L.roOff ∧
    L.roOff + inp.rodataLen ≤ L.relaOff ∧
    L.relaOff + L.relaSz ≤ L.symOff ∧
    L.symOff + L.symSz ≤ L.strOff ∧
    L.strOff + inp.strtabLen ≤ L.shstrOff ∧
    L.shstrOff + inp.shstrLen ≤ L.shdrOff ∧
    L.shdrOff + ELF_NUM_SECTIONS * ELF_SHDR_SIZE = L.totalFileSize := by
  dsimp only [computeSectionLayout]
  omega

/-- Exact file-size accounting: the sum of all 10 concatenated chunks in
    `emit_elf_validated` equals `totalFileSize`. -/
theorem layout_total_size_exact (inp : Elf64LayoutInput) :
    let L := computeSectionLayout inp
    ELF_EHDR_SIZE + inp.codeLen + L.textPad + inp.rodataLen + L.roPad +
      L.relaSz + L.symSz + inp.strtabLen + inp.shstrLen + L.shdrPad +
      ELF_NUM_SECTIONS * ELF_SHDR_SIZE = L.totalFileSize := by
  rfl

/-- Section layout computation is a pure deterministic function of `Elf64LayoutInput`. -/
theorem layout_deterministic (inp1 inp2 : Elf64LayoutInput) (h : inp1 = inp2) :
    computeSectionLayout inp1 = computeSectionLayout inp2 := by
  rw [h]

/-! ============================================================================
    Part 2: Multi-Function Unit Composition (`composeUnits`)
    ============================================================================ -/

/-- A single relocation record attached to a unit or composed `.text` section. -/
structure RelocEntry where
  off : Nat
  kind : Nat
  sym : Int
  addend : Int
  deriving DecidableEq, Repr

/-- A single compiled function unit before composition (`UnitImage` in `elf64.zed`). -/
structure UnitCode where
  code : List Nat
  relocs : List RelocEntry
  deriving DecidableEq, Repr

/-- Output of composing multiple `UnitCode`s into one 16-byte-aligned `.text` section. -/
structure ComposedText where
  code : List Nat
  fnOffs : List Nat
  fnLens : List Nat
  relocs : List RelocEntry
  deriving DecidableEq, Repr

/-- Shifts every relocation in a unit by `baseOff`. -/
def shiftRelocs (baseOff : Nat) (rs : List RelocEntry) : List RelocEntry :=
  rs.map (fun r => { r with off := baseOff + r.off })

/-- Tail-recursive composition loop mirroring `compose_units` in `elf64.zed`. -/
def composeUnitsGo (units : List UnitCode) (accCode : List Nat)
    (accOffs accLens : List Nat) (accRelocs : List RelocEntry) : ComposedText :=
  match units with
  | [] =>
      { code := accCode
        fnOffs := accOffs
        fnLens := accLens
        relocs := accRelocs }
  | u :: rest =>
      let pad := alignPad accCode.length ELF_TEXT_ALIGN
      let foff := accCode.length + pad
      let nextCode := accCode ++ List.replicate pad OPC_NOP ++ u.code
      composeUnitsGo rest nextCode
        (accOffs ++ [foff])
        (accLens ++ [u.code.length])
        (accRelocs ++ shiftRelocs foff u.relocs)

/-- Composes a list of function units into one 16-byte-aligned `.text` section. -/
def composeUnits (units : List UnitCode) : ComposedText :=
  composeUnitsGo units [] [] [] []

/-- Invariant predicate on the accumulator of `composeUnitsGo`. -/
def ComposeAccInv (accCode : List Nat) (accOffs accLens : List Nat)
    (accRelocs : List RelocEntry) : Prop :=
  accOffs.length = accLens.length ∧
  (∀ i, (h : i < accOffs.length) → ELF_TEXT_ALIGN ∣ accOffs[i]) ∧
  (∀ i, (h1 : i < accOffs.length) → (h2 : i < accLens.length) →
    accOffs[i] + accLens[i] ≤ accCode.length) ∧
  (∀ i j, i < j → (hi : i < accOffs.length) → (hil : i < accLens.length) →
    (hj : j < accOffs.length) → accOffs[i] + accLens[i] ≤ accOffs[j]) ∧
  (∀ r ∈ accRelocs, r.off + 4 ≤ accCode.length)

/-- Every internal relocation in a unit fits inside `[0, u.code.length)`. -/
def UnitRelocsInBounds (u : UnitCode) : Prop :=
  ∀ r ∈ u.relocs, r.off + 4 ≤ u.code.length

theorem composeUnitsGo_preserves_inv (units : List UnitCode)
    (hunits : ∀ u ∈ units, UnitRelocsInBounds u)
    (accCode : List Nat) (accOffs accLens : List Nat) (accRelocs : List RelocEntry)
    (hinv : ComposeAccInv accCode accOffs accLens accRelocs) :
    let res := composeUnitsGo units accCode accOffs accLens accRelocs
    ComposeAccInv res.code res.fnOffs res.fnLens res.relocs := by
  induction units generalizing accCode accOffs accLens accRelocs with
  | nil =>
      simpa [composeUnitsGo] using hinv
  | cons u rest ih =>
      simp only [composeUnitsGo]
      have hu : UnitRelocsInBounds u := hunits u (List.mem_cons_self ..)
      have hrest : ∀ u' ∈ rest, UnitRelocsInBounds u' :=
        fun u' hm => hunits u' (List.mem_cons_of_mem u hm)
      obtain ⟨hlen, halign, hbounds, hnonov, hrel⟩ := hinv
      let pad := alignPad accCode.length ELF_TEXT_ALIGN
      let foff := accCode.length + pad
      let nextCode := accCode ++ List.replicate pad OPC_NOP ++ u.code
      have hnextLen : nextCode.length = foff + u.code.length := by
        simp [nextCode, foff, List.length_append, List.length_replicate]
        omega
      have hfoff_ge : accCode.length ≤ foff := by omega
      have hfoff_dvd : ELF_TEXT_ALIGN ∣ foff :=
        alignUp_dvd accCode.length ELF_TEXT_ALIGN (by decide)
      apply ih hrest nextCode (accOffs ++ [foff]) (accLens ++ [u.code.length])
        (accRelocs ++ shiftRelocs foff u.relocs)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · intro i hi
        have hi' : i < accOffs.length + 1 := by simpa using hi
        by_cases hlt : i < accOffs.length
        · rw [List.getElem_append_left hlt]
          exact halign i hlt
        · have heq : i = accOffs.length := by omega
          subst heq
          simp [hfoff_dvd]
      · intro i hi hil
        have hi' : i < accOffs.length + 1 := by simpa using hi
        by_cases hlt : i < accOffs.length
        · have hlt2 : i < accLens.length := by omega
          rw [List.getElem_append_left hlt, List.getElem_append_left hlt2]
          have hb := hbounds i hlt hlt2
          omega
        · have heq : i = accOffs.length := by omega
          subst heq
          have heq2 : accOffs.length = accLens.length := hlen
          simp [List.getElem_append_right, heq2, hnextLen]
      · intro i j hij hi hil hj
        have hj' : j < accOffs.length + 1 := by simpa using hj
        by_cases hjlt : j < accOffs.length
        · have hilt : i < accOffs.length := by omega
          have hillt : i < accLens.length := by omega
          rw [List.getElem_append_left hilt, List.getElem_append_left hillt,
              List.getElem_append_left hjlt]
          exact hnonov i j hij hilt hillt hjlt
        · have hjeq : j = accOffs.length := by omega
          subst hjeq
          have hilt : i < accOffs.length := by omega
          have hillt : i < accLens.length := by omega
          rw [List.getElem_append_left hilt, List.getElem_append_left hillt]
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
                     List.getElem_cons_zero]
          have hb := hbounds i hilt hillt
          omega
      · intro r hr
        rw [List.mem_append] at hr
        cases hr with
        | inl h1 =>
            have hb := hrel r h1
            omega
        | inr h2 =>
            unfold shiftRelocs at h2
            rw [List.mem_map] at h2
            obtain ⟨r0, hr0, rfl⟩ := h2
            have hb := hu r0 hr0
            dsimp only
            omega

/-- Every function composed by `composeUnits` is 16-byte aligned, pairwise
    non-overlapping, within `.text` bounds, and every shifted relocation stays
    strictly within `[0, composed.code.length)`. -/
theorem composeUnits_sound (units : List UnitCode)
    (hunits : ∀ u ∈ units, UnitRelocsInBounds u) :
    let res := composeUnits units
    ComposeAccInv res.code res.fnOffs res.fnLens res.relocs := by
  apply composeUnitsGo_preserves_inv units hunits [] [] [] []
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp at hi
  · intro i hi; simp at hi
  · intro i j _ hi; simp at hi
  · intro r hr; simp at hr

/-- Intra-unit relative displacement is invariant under shifting both target and
    relocation site by `baseOff`. -/
theorem shift_preserves_intra_unit_disp (baseOff targetOff relocOff : Nat) (addend : Int) :
    ((baseOff + targetOff : Nat) : Int) + addend - ((baseOff + relocOff : Nat) : Int) =
    (targetOff : Int) + addend - (relocOff : Int) := by
  omega

/-! ============================================================================
    Part 3: ELF64 Symbol Table Ordering (`STB_LOCAL` before `STB_GLOBAL`)
    ============================================================================ -/

/-- ELF64 symbol binding (`STB_LOCAL = 0`, `STB_GLOBAL = 1`). -/
inductive SymBind where
  | local_
  | global_
  deriving DecidableEq, Repr

/-- ELF64 symbol type (`STT_NOTYPE = 0`, `STT_OBJECT = 1`, `STT_FUNC = 2`, `STT_SECTION = 3`). -/
inductive SymType where
  | notype
  | object
  | func
  | section
  deriving DecidableEq, Repr

/-- `ELF64_ST_INFO(bind, type) = (bind << 4) + type`, matching `SYM_INFO` in `elf64_consts.zed`. -/
def encodeStInfo (b : SymBind) (t : SymType) : Nat :=
  let bVal := match b with | .local_ => 0 | .global_ => 1
  let tVal := match t with | .notype => 0 | .object => 1 | .func => 2 | .section => 3
  bVal * 16 + tVal

theorem encodeStInfo_constants :
    encodeStInfo .local_ .section = 3 ∧
    encodeStInfo .local_ .object = 1 ∧
    encodeStInfo .global_ .notype = 16 ∧
    encodeStInfo .global_ .func = 18 := by
  decide

/-- An ELF64 symbol table entry (`Elf64_Sym`). -/
structure Elf64Sym where
  nameOff : Nat
  bind : SymBind
  stype : SymType
  shndx : Nat
  value : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- Input specification for building `.symtab` matching `emit_rela_and_syms` in `elf64.zed`. -/
structure SymSpec where
  nameOff : Nat
  off : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Local prefix of `.symtab`: NULL, `.rodata` section, and local `.rodata` objects. -/
def buildLocalSyms (roSyms : List SymSpec) : List Elf64Sym :=
  let symNull : Elf64Sym :=
    { nameOff := 0, bind := .local_, stype := .notype, shndx := SHN_UNDEF, value := 0, size := 0 }
  let symRodataSec : Elf64Sym :=
    { nameOff := 0, bind := .local_, stype := .section, shndx := SHN_RODATA, value := 0, size := 0 }
  let localObjs := roSyms.map fun s =>
    { nameOff := s.nameOff, bind := .local_, stype := .object,
      shndx := SHN_RODATA, value := s.off, size := s.len : Elf64Sym }
  [symNull, symRodataSec] ++ localObjs

/-- Global function entries of `.symtab`. -/
def buildGlobalFnSyms (fnSyms : List SymSpec) : List Elf64Sym :=
  fnSyms.map fun s =>
    { nameOff := s.nameOff, bind := .global_, stype := .func,
      shndx := SHN_TEXT, value := s.off, size := s.len : Elf64Sym }

/-- Global external entries of `.symtab`. -/
def buildGlobalExtSyms (extNameOffs : List Nat) : List Elf64Sym :=
  extNameOffs.map fun noff =>
    { nameOff := noff, bind := .global_, stype := .notype,
      shndx := SHN_UNDEF, value := 0, size := 0 : Elf64Sym }

/-- Canonical `.symtab` builder mirroring `emit_rela_and_syms` in `elf64.zed`. -/
def buildSymtab (roSyms fnSyms : List SymSpec) (extNameOffs : List Nat) : List Elf64Sym :=
  buildLocalSyms roSyms ++ (buildGlobalFnSyms fnSyms ++ buildGlobalExtSyms extNameOffs)

/-- Exact `sh_info` field of `.symtab` (index of first non-local symbol). -/
def symtabFirstGlobal (roSyms : List SymSpec) : Nat :=
  ELF_FIXED_LOCAL_SYMS + roSyms.length

/-- ELF64 System V ABI §4.4 symbol table ordering invariant:
    all local symbols precede `sh_info`, and all global symbols are at `≥ sh_info`. -/
def SymtabWellOrdered (syms : List Elf64Sym) (shInfo : Nat) : Prop :=
  shInfo ≤ syms.length ∧
  (∀ i, (h : i < syms.length) → i < shInfo → syms[i].bind = .local_) ∧
  (∀ i, (h : i < syms.length) → shInfo ≤ i → syms[i].bind = .global_)

theorem buildLocalSyms_length (roSyms : List SymSpec) :
    (buildLocalSyms roSyms).length = symtabFirstGlobal roSyms := by
  simp [buildLocalSyms, symtabFirstGlobal, ELF_FIXED_LOCAL_SYMS]
  omega

theorem buildSymtab_length (roSyms fnSyms : List SymSpec) (extNameOffs : List Nat) :
    (buildSymtab roSyms fnSyms extNameOffs).length =
      symtabFirstGlobal roSyms + fnSyms.length + extNameOffs.length := by
  simp [buildSymtab, buildLocalSyms_length, buildGlobalFnSyms, buildGlobalExtSyms]
  omega

/-- `buildSymtab` satisfies the exact System V ELF64 ABI §4.4 `STB_LOCAL` before
    `STB_GLOBAL` partition invariant with `sh_info = symtabFirstGlobal roSyms`. -/
theorem buildSymtab_well_ordered (roSyms fnSyms : List SymSpec) (extNameOffs : List Nat) :
    SymtabWellOrdered (buildSymtab roSyms fnSyms extNameOffs) (symtabFirstGlobal roSyms) := by
  unfold buildSymtab
  have hlocLen : (buildLocalSyms roSyms).length = symtabFirstGlobal roSyms :=
    buildLocalSyms_length roSyms
  refine ⟨?_, ?_, ?_⟩
  · simp [hlocLen]
  · intro i hi hlt
    have hi_loc : i < (buildLocalSyms roSyms).length := by omega
    rw [List.getElem_append_left hi_loc]
    have hmem : (buildLocalSyms roSyms)[i] ∈ buildLocalSyms roSyms := List.getElem_mem hi_loc
    have hloc_all : ∀ x ∈ buildLocalSyms roSyms, x.bind = .local_ := by
      intro x hx
      simp only [buildLocalSyms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                 List.mem_map] at hx
      rcases hx with (rfl | rfl) | ⟨s, _, rfl⟩ <;> rfl
    exact hloc_all _ hmem
  · intro i hi hge
    have hi_ge : (buildLocalSyms roSyms).length ≤ i := by omega
    rw [List.getElem_append_right hi_ge]
    have hidx : i - (buildLocalSyms roSyms).length <
        (buildGlobalFnSyms fnSyms ++ buildGlobalExtSyms extNameOffs).length := by
      rw [List.length_append] at hi
      omega
    have hmem := List.getElem_mem hidx
    have hglob_all : ∀ x ∈ buildGlobalFnSyms fnSyms ++ buildGlobalExtSyms extNameOffs,
        x.bind = .global_ := by
      intro x hx
      simp only [buildGlobalFnSyms, buildGlobalExtSyms, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨s, _, rfl⟩ | ⟨n, _, rfl⟩ <;> rfl
    exact hglob_all _ hmem

/-- Relocation symbol index mapping matching line 295 of `zed/backend/x64_full/elf64.zed`:
    `rs = -1` maps to `ELF_SYM_RODATA_SEC = 1`; non-negative `rs` maps to `firstGlobal + rs`. -/
def mapRelocSymIndex (firstGlobal : Nat) (rs : Int) : Nat :=
  if rs = -1 then ELF_SYM_RODATA_SEC else firstGlobal + rs.toNat

/-- Mapping `rs = -1` always resolves to the local `.rodata` section symbol at index 1. -/
theorem mapRelocSymIndex_rodata (roSyms fnSyms : List SymSpec) (extNameOffs : List Nat) :
    let syms := buildSymtab roSyms fnSyms extNameOffs
    let idx := mapRelocSymIndex (symtabFirstGlobal roSyms) (-1)
    ∃ h : idx < syms.length,
      syms[idx].bind = .local_ ∧ syms[idx].stype = .section ∧
      syms[idx].shndx = SHN_RODATA ∧ syms[idx].value = 0 := by
  have hidx : mapRelocSymIndex (symtabFirstGlobal roSyms) (-1) = 1 := rfl
  have hlen : 1 < (buildSymtab roSyms fnSyms extNameOffs).length := by
    rw [buildSymtab_length, symtabFirstGlobal, ELF_FIXED_LOCAL_SYMS]
    omega
  refine ⟨by rw [hidx]; exact hlen, ?_⟩
  simp [hidx, buildSymtab, buildLocalSyms]

/-- Mapping a function index `0 ≤ k < fnSyms.length` resolves to the exact global
    function symbol in `.text` with value `fnSyms[k].off` and size `fnSyms[k].len`. -/
theorem mapRelocSymIndex_fn (roSyms fnSyms : List SymSpec) (extNameOffs : List Nat)
    (k : Nat) (hk : k < fnSyms.length) :
    let syms := buildSymtab roSyms fnSyms extNameOffs
    let idx := mapRelocSymIndex (symtabFirstGlobal roSyms) (k : Int)
    ∃ h : idx < syms.length,
      syms[idx].bind = .global_ ∧ syms[idx].stype = .func ∧
      syms[idx].shndx = SHN_TEXT ∧ syms[idx].value = fnSyms[k].off ∧
      syms[idx].size = fnSyms[k].len := by
  have hne : (k : Int) ≠ -1 := by omega
  have hidx : mapRelocSymIndex (symtabFirstGlobal roSyms) (k : Int) =
      symtabFirstGlobal roSyms + k := by
    unfold mapRelocSymIndex
    simp [hne]
  have hlen : symtabFirstGlobal roSyms + k < (buildSymtab roSyms fnSyms extNameOffs).length := by
    rw [buildSymtab_length]
    omega
  refine ⟨by rw [hidx]; exact hlen, ?_⟩
  simp only [hidx]
  have hlocLen : (buildLocalSyms roSyms).length = symtabFirstGlobal roSyms :=
    buildLocalSyms_length roSyms
  have hge : (buildLocalSyms roSyms).length ≤ symtabFirstGlobal roSyms + k := by omega
  have hsub : symtabFirstGlobal roSyms + k - (buildLocalSyms roSyms).length = k := by omega
  have hk_fn : k < (buildGlobalFnSyms fnSyms).length := by
    simp [buildGlobalFnSyms, hk]
  simp only [buildSymtab]
  rw [List.getElem_append_right hge]
  simp only [hsub]
  rw [List.getElem_append_left hk_fn]
  simp [buildGlobalFnSyms]

/-! ============================================================================
    Part 4: Little-Endian Signed 32-Bit Codec & `R_X86_64_PC32` Bounds Soundness
    ============================================================================ -/

/-- Exact signed 32-bit integer bounds matching `bytes_util.I32_MIN` / `I32_MAX`. -/
def I32_MIN : Int := -(2 ^ 31)
def I32_MAX : Int := 2 ^ 31 - 1
def U32_MOD : Int := 2 ^ 32
def U32_MOD_NAT : Nat := 2 ^ 32

/-- Decidable signed 32-bit range check matching `bytes_util.fits_i32`. -/
def fitsI32 (v : Int) : Bool :=
  decide (I32_MIN ≤ v ∧ v ≤ I32_MAX)

theorem fitsI32_iff (v : Int) :
    fitsI32 v = true ↔ I32_MIN ≤ v ∧ v ≤ I32_MAX := by
  unfold fitsI32
  exact decide_eq_true_iff

/-- Two's-complement 32-bit unsigned representation of an integer `v` (`v mod 2^32`). -/
def toU32Nat (v : Int) : Nat :=
  (v % U32_MOD).toNat

theorem toU32Nat_lt (v : Int) : toU32Nat v < U32_MOD_NAT := by
  unfold toU32Nat U32_MOD U32_MOD_NAT
  have h1 : 0 ≤ v % (2 ^ 32 : Int) := Int.emod_nonneg v (by decide)
  have h2 : v % (2 ^ 32 : Int) < (2 ^ 32 : Int) := Int.emod_lt_of_pos v (by decide)
  omega

/-- Exact 4-byte little-endian encoding of a 32-bit two's-complement integer. -/
def encodeI32LE (v : Int) : List Nat :=
  let u := toU32Nat v
  [u % 256, (u / 256) % 256, (u / 65536) % 256, (u / 16777216) % 256]

/-- Exact 4-byte little-endian unsigned decoding. -/
def decodeU32LEBytes (b0 b1 b2 b3 : Nat) : Nat :=
  (b0 % 256) + (b1 % 256) * 256 + (b2 % 256) * 65536 + (b3 % 256) * 16777216

/-- Exact 4-byte little-endian signed 32-bit decoding matching `bytes_util.read_i32_le`. -/
def decodeI32LEBytes (b0 b1 b2 b3 : Nat) : Int :=
  let u := decodeU32LEBytes b0 b1 b2 b3
  if (b3 % 256) ≥ 128 then (u : Int) - U32_MOD else (u : Int)

theorem encodeI32LE_length (v : Int) : (encodeI32LE v).length = 4 := rfl

theorem encodeI32LE_bytes_valid (v : Int) :
    ∀ b ∈ encodeI32LE v, b < 256 := by
  intro b hb
  simp only [encodeI32LE, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> exact Nat.mod_lt _ (by decide)

/-- Little-endian 4-byte base-256 reconstruction identity for any `u < 2^32`. -/
theorem decodeU32LEBytes_roundtrip (u : Nat) (hu : u < U32_MOD_NAT) :
    decodeU32LEBytes (u % 256) ((u / 256) % 256) ((u / 65536) % 256) ((u / 16777216) % 256) = u := by
  unfold decodeU32LEBytes U32_MOD_NAT at *
  have h0 : u % 256 < 256 := Nat.mod_lt _ (by decide)
  have h1 : (u / 256) % 256 < 256 := Nat.mod_lt _ (by decide)
  have h2 : (u / 65536) % 256 < 256 := Nat.mod_lt _ (by decide)
  have h3 : (u / 16777216) % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  omega

/-- Exact signed 32-bit little-endian round-trip: for every `v ∈ [-2^31, 2^31 - 1]`,
    encoding `v` to 4 little-endian bytes and decoding back yields `v` exactly. -/
theorem decodeI32LE_encodeI32LE (v : Int) (hlo : I32_MIN ≤ v) (hhi : v ≤ I32_MAX) :
    let u := toU32Nat v
    decodeI32LEBytes (u % 256) ((u / 256) % 256) ((u / 65536) % 256) ((u / 16777216) % 256) = v := by
  dsimp only [decodeI32LEBytes]
  have hu_lt : toU32Nat v < U32_MOD_NAT := toU32Nat_lt v
  rw [decodeU32LEBytes_roundtrip (toU32Nat v) hu_lt]
  have hmod_b3 : (toU32Nat v / 16777216) % 256 = toU32Nat v / 16777216 := by
    apply Nat.mod_eq_of_lt
    unfold U32_MOD_NAT at hu_lt
    omega
  rw [hmod_b3]
  unfold toU32Nat I32_MIN I32_MAX U32_MOD at *
  by_cases hnonneg : 0 ≤ v
  · have heq : v % (2 ^ 32 : Int) = v := Int.emod_eq_of_lt hnonneg (by omega)
    rw [heq]
    split <;> omega
  · have hneg : v < 0 := by omega
    have hadd_nn : 0 ≤ v + (2 ^ 32 : Int) := by omega
    have hadd_lt : v + (2 ^ 32 : Int) < (2 ^ 32 : Int) := by omega
    have heq : v % (2 ^ 32 : Int) = v + (2 ^ 32 : Int) := by
      have h1 : (v + (2 ^ 32 : Int)) % (2 ^ 32 : Int) = v % (2 ^ 32 : Int) := by
        rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
      rw [← h1]
      exact Int.emod_eq_of_lt hadd_nn hadd_lt
    rw [heq]
    split <;> omega

/-- In-place 4-byte little-endian patch at byte offset `off` in `buf`,
    mirroring `bytes_util.patch_i32`. -/
def patchI32 (buf : List Nat) (off : Nat) (v : Int) : List Nat :=
  let u := toU32Nat v
  let b0 := buf.set off (u % 256)
  let b1 := b0.set (off + 1) ((u / 256) % 256)
  let b2 := b1.set (off + 2) ((u / 65536) % 256)
  b2.set (off + 3) ((u / 16777216) % 256)

/-- Reads a signed 32-bit little-endian integer at byte offset `off` in `buf`,
    mirroring `bytes_util.read_i32_le`. -/
def readI32LE (buf : List Nat) (off : Nat) : Int :=
  decodeI32LEBytes
    (buf.getD off 0)
    (buf.getD (off + 1) 0)
    (buf.getD (off + 2) 0)
    (buf.getD (off + 3) 0)

theorem patchI32_length (buf : List Nat) (off : Nat) (v : Int) :
    (patchI32 buf off v).length = buf.length := by
  simp [patchI32]

/-- Frame preservation: patching 4 bytes at `off` leaves every byte outside
    `[off, off + 4)` strictly untouched. -/
theorem patchI32_frame (buf : List Nat) (off j : Nat) (v : Int)
    (hdisj : j < off ∨ off + 4 ≤ j) :
    (patchI32 buf off v)[j]? = buf[j]? := by
  unfold patchI32
  dsimp only
  have hne0 : off ≠ j := by omega
  have hne1 : off + 1 ≠ j := by omega
  have hne2 : off + 2 ≠ j := by omega
  have hne3 : off + 3 ≠ j := by omega
  rw [List.getElem?_set_ne hne3, List.getElem?_set_ne hne2,
      List.getElem?_set_ne hne1, List.getElem?_set_ne hne0]

theorem patchI32_getD_frame (buf : List Nat) (off j : Nat) (v : Int)
    (hdisj : j < off ∨ off + 4 ≤ j) :
    (patchI32 buf off v).getD j 0 = buf.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, patchI32_frame buf off j v hdisj]

/-- Reading back at `off` immediately after `patchI32` recovers `v` exactly
    whenever `off + 4 ≤ buf.length` and `v ∈ [-2^31, 2^31 - 1]`. -/
theorem readI32LE_patchI32 (buf : List Nat) (off : Nat) (v : Int)
    (hbounds : off + 4 ≤ buf.length) (hlo : I32_MIN ≤ v) (hhi : v ≤ I32_MAX) :
    readI32LE (patchI32 buf off v) off = v := by
  unfold readI32LE patchI32
  dsimp only
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (by omega : off + 3 ≠ off),
      List.getElem?_set_ne (by omega : off + 2 ≠ off),
      List.getElem?_set_ne (by omega : off + 1 ≠ off),
      List.getElem?_set_self (by omega : off < buf.length)]
  rw [List.getElem?_set_ne (by omega : off + 3 ≠ off + 1),
      List.getElem?_set_ne (by omega : off + 2 ≠ off + 1),
      List.getElem?_set_self (by simp; omega)]
  rw [List.getElem?_set_ne (by omega : off + 3 ≠ off + 2),
      List.getElem?_set_self (by simp; omega)]
  rw [List.getElem?_set_self (by simp; omega)]
  simp only [Option.getD_some]
  exact decodeI32LE_encodeI32LE v hlo hhi

/-- Frame preservation for `readI32LE`: patching a disjoint 4-byte window at `off1`
    preserves the decoded signed 32-bit value at `off2`. -/
theorem readI32LE_patchI32_disjoint (buf : List Nat) (off1 off2 : Nat) (v : Int)
    (hdisj : off1 + 4 ≤ off2 ∨ off2 + 4 ≤ off1) :
    readI32LE (patchI32 buf off1 v) off2 = readI32LE buf off2 := by
  unfold readI32LE
  rw [patchI32_getD_frame buf off1 off2 v (by omega),
      patchI32_getD_frame buf off1 (off2 + 1) v (by omega),
      patchI32_getD_frame buf off1 (off2 + 2) v (by omega),
      patchI32_getD_frame buf off1 (off2 + 3) v (by omega)]

/-- Checked `R_X86_64_PC32` relocation application (`S + A - P`) mirroring
    `unit_patch_rel32` (`elf64.zed`) and `reloc_patch` (`reloc_apply.zed`). -/
def applyPc32Reloc (buf : List Nat) (textBase : Int) (relocOff : Nat)
    (symAddr addend : Int) : Option (List Nat) :=
  let p : Int := textBase + (relocOff : Int)
  let disp : Int := symAddr + addend - p
  if relocOff + 4 ≤ buf.length ∧ fitsI32 disp = true then
    some (patchI32 buf relocOff disp)
  else
    none

/-- Exact `R_X86_64_PC32` target preservation theorem:
    whenever `applyPc32Reloc` succeeds, the patched 4-byte displacement decodes
    to `disp` satisfying `P + disp = S + A`. -/
theorem pc32_reloc_preserves_exact_offset
    (buf buf' : List Nat) (textBase symAddr addend : Int) (relocOff : Nat)
    (hok : applyPc32Reloc buf textBase relocOff symAddr addend = some buf') :
    buf'.length = buf.length ∧
    readI32LE buf' relocOff = symAddr + addend - (textBase + (relocOff : Int)) ∧
    (textBase + (relocOff : Int)) + readI32LE buf' relocOff = symAddr + addend := by
  unfold applyPc32Reloc at hok
  dsimp only at hok
  split at hok
  · rename_i hcond
    injection hok with hbuf
    subst hbuf
    obtain ⟨hbounds, hfits⟩ := hcond
    obtain ⟨hlo, hhi⟩ := (fitsI32_iff _).1 hfits
    have hread : readI32LE (patchI32 buf relocOff (symAddr + addend - (textBase + relocOff)))
        relocOff = symAddr + addend - (textBase + (relocOff : Int)) :=
      readI32LE_patchI32 buf relocOff _ hbounds hlo hhi
    refine ⟨patchI32_length buf relocOff _, hread, ?_⟩
    rw [hread]
    omega
  · cases hok

/-- Corollary for x86-64 `call rel32` (`E8 <disp32>`) and `jmp rel32` (`E9 <disp32>`),
    where the ELF64 addend is `A = -4` and the CPU executes `RIP_next + disp32`
    with `RIP_next = P + 4`: the resolved jump/call lands on `symAddr` exactly. -/
theorem pc32_call_jmp_lands_exact_target
    (buf buf' : List Nat) (textBase symAddr : Int) (relocOff : Nat)
    (hok : applyPc32Reloc buf textBase relocOff symAddr (-4) = some buf') :
    let nextRip : Int := textBase + (relocOff : Int) + 4
    nextRip + readI32LE buf' relocOff = symAddr := by
  obtain ⟨_, hread, _⟩ := pc32_reloc_preserves_exact_offset buf buf' textBase symAddr (-4) relocOff hok
  dsimp only
  rw [hread]
  omega

/-- Position independence: for an intra-section `.text` target (`symAddr = textBase + targetOff`),
    `applyPc32Reloc` produces the exact same bytes regardless of `textBase`. -/
theorem pc32_intra_section_position_independent
    (buf : List Nat) (textBase1 textBase2 : Int) (relocOff targetOff : Nat) (addend : Int) :
    applyPc32Reloc buf textBase1 relocOff (textBase1 + (targetOff : Int)) addend =
    applyPc32Reloc buf textBase2 relocOff (textBase2 + (targetOff : Int)) addend := by
  unfold applyPc32Reloc
  have hdisp :
      (textBase1 + (targetOff : Int)) + addend - (textBase1 + (relocOff : Int)) =
      (textBase2 + (targetOff : Int)) + addend - (textBase2 + (relocOff : Int)) := by
    omega
  simp [hdisp]

/-- Fail-closed overflow soundness: any displacement outside `[-2^31, 2^31 - 1]`
    is rejected (`none`) rather than silently truncated. -/
theorem pc32_reloc_fail_closed_overflow
    (buf : List Nat) (textBase symAddr addend : Int) (relocOff : Nat)
    (hovf : symAddr + addend - (textBase + (relocOff : Int)) < I32_MIN ∨
            I32_MAX < symAddr + addend - (textBase + (relocOff : Int))) :
    applyPc32Reloc buf textBase relocOff symAddr addend = none := by
  unfold applyPc32Reloc
  dsimp only
  split
  · rename_i hcond
    obtain ⟨_, hfits⟩ := hcond
    obtain ⟨hlo, hhi⟩ := (fitsI32_iff _).1 hfits
    omega
  · rfl

/-- Fail-closed out-of-bounds soundness: any patch extending past `buf.length`
    is rejected (`none`). -/
theorem pc32_reloc_fail_closed_oob
    (buf : List Nat) (textBase symAddr addend : Int) (relocOff : Nat)
    (hoob : buf.length < relocOff + 4) :
    applyPc32Reloc buf textBase relocOff symAddr addend = none := by
  unfold applyPc32Reloc
  dsimp only
  split
  · rename_i hcond
    omega
  · rfl

/-- A resolved `R_X86_64_PC32` relocation site ready for patching. -/
structure ResolvedPc32Site where
  relocOff : Nat
  symAddr : Int
  addend : Int
  deriving DecidableEq, Repr

/-- Two 4-byte relocation windows are non-overlapping. -/
def DisjointWindow (off1 off2 : Nat) : Prop :=
  off1 + 4 ≤ off2 ∨ off2 + 4 ≤ off1

/-- Pairwise non-overlapping 4-byte relocation windows across a list of sites. -/
def PairwiseDisjointSites : List ResolvedPc32Site → Prop
  | [] => True
  | s :: rest =>
      (∀ s' ∈ rest, DisjointWindow s.relocOff s'.relocOff) ∧
      PairwiseDisjointSites rest

/-- Sequential application of a list of resolved `R_X86_64_PC32` relocations. -/
def applyPc32Relocs (buf : List Nat) (textBase : Int) :
    List ResolvedPc32Site → Option (List Nat)
  | [] => some buf
  | s :: rest =>
      match applyPc32Reloc buf textBase s.relocOff s.symAddr s.addend with
      | none => none
      | some buf1 => applyPc32Relocs buf1 textBase rest

theorem applyPc32Relocs_length (sites : List ResolvedPc32Site)
    (buf buf' : List Nat) (textBase : Int)
    (hok : applyPc32Relocs buf textBase sites = some buf') :
    buf'.length = buf.length := by
  induction sites generalizing buf with
  | nil =>
      simp only [applyPc32Relocs, Option.some.injEq] at hok
      rw [hok]
  | cons s rest ih =>
      simp only [applyPc32Relocs] at hok
      cases hstep : applyPc32Reloc buf textBase s.relocOff s.symAddr s.addend with
      | none => rw [hstep] at hok; cases hok
      | some buf1 =>
          rw [hstep] at hok
          have h1 := (pc32_reloc_preserves_exact_offset buf buf1 textBase s.symAddr s.addend s.relocOff hstep).1
          have h2 := ih buf1 hok
          omega

/-- Frame preservation across all sites: any byte index `j` outside every site's
    4-byte patch window `[s.relocOff, s.relocOff + 4)` is strictly unchanged. -/
theorem applyPc32Relocs_preserves_opcodes (sites : List ResolvedPc32Site)
    (buf buf' : List Nat) (textBase : Int) (j : Nat)
    (hok : applyPc32Relocs buf textBase sites = some buf')
    (houtside : ∀ s ∈ sites, j < s.relocOff ∨ s.relocOff + 4 ≤ j) :
    buf'[j]? = buf[j]? := by
  induction sites generalizing buf with
  | nil =>
      simp only [applyPc32Relocs, Option.some.injEq] at hok
      rw [hok]
  | cons s rest ih =>
      simp only [applyPc32Relocs] at hok
      cases hstep : applyPc32Reloc buf textBase s.relocOff s.symAddr s.addend with
      | none => rw [hstep] at hok; cases hok
      | some buf1 =>
          rw [hstep] at hok
          have hs_out := houtside s (List.mem_cons_self ..)
          have hrest_out : ∀ s' ∈ rest, j < s'.relocOff ∨ s'.relocOff + 4 ≤ j :=
            fun s' hm => houtside s' (List.mem_cons_of_mem s hm)
          have h1 : buf1[j]? = buf[j]? := by
            unfold applyPc32Reloc at hstep
            dsimp only at hstep
            split at hstep
            · injection hstep with hbuf1
              subst hbuf1
              exact patchI32_frame buf s.relocOff j _ hs_out
            · cases hstep
          have h2 : buf'[j]? = buf1[j]? := ih buf1 hok hrest_out
          rw [h2, h1]

/-- Helper: patching `rest` leaves a window `off` disjoint from all sites in `rest` unchanged. -/
theorem applyPc32Relocs_preserves_disjoint_window (sites : List ResolvedPc32Site)
    (buf buf' : List Nat) (textBase : Int) (off : Nat)
    (hok : applyPc32Relocs buf textBase sites = some buf')
    (hdisj : ∀ s ∈ sites, DisjointWindow off s.relocOff) :
    readI32LE buf' off = readI32LE buf off := by
  unfold readI32LE
  have hget : ∀ k, k < 4 → buf'.getD (off + k) 0 = buf.getD (off + k) 0 := by
    intro k hk
    simp only [List.getD_eq_getElem?_getD]
    have hEq := applyPc32Relocs_preserves_opcodes sites buf buf' textBase (off + k) hok (by
      intro s hs
      have hd := hdisj s hs
      unfold DisjointWindow at hd
      omega)
    rw [hEq]
  have h0 := hget 0 (by decide)
  have h1 := hget 1 (by decide)
  have h2 := hget 2 (by decide)
  have h3 := hget 3 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]

/-- Multi-site `R_X86_64_PC32` soundness theorem:
    when all relocation sites have pairwise-disjoint 4-byte windows and
    `applyPc32Relocs` succeeds, EVERY site's decoded displacement satisfies
    `(textBase + s.relocOff) + readI32LE buf' s.relocOff = s.symAddr + s.addend`. -/
theorem applyPc32Relocs_preserves_all_targets (sites : List ResolvedPc32Site)
    (buf buf' : List Nat) (textBase : Int)
    (hdisj : PairwiseDisjointSites sites)
    (hok : applyPc32Relocs buf textBase sites = some buf') :
    ∀ s ∈ sites,
      readI32LE buf' s.relocOff = s.symAddr + s.addend - (textBase + (s.relocOff : Int)) ∧
      (textBase + (s.relocOff : Int)) + readI32LE buf' s.relocOff = s.symAddr + s.addend := by
  induction sites generalizing buf with
  | nil =>
      intro s hs
      cases hs
  | cons s0 rest ih =>
      obtain ⟨hdisj0, hdisjRest⟩ := hdisj
      simp only [applyPc32Relocs] at hok
      cases hstep : applyPc32Reloc buf textBase s0.relocOff s0.symAddr s0.addend with
      | none => rw [hstep] at hok; cases hok
      | some buf1 =>
          rw [hstep] at hok
          intro s hs
          cases hs with
          | head =>
              have h0 := pc32_reloc_preserves_exact_offset buf buf1 textBase
                s0.symAddr s0.addend s0.relocOff hstep
              have hpres := applyPc32Relocs_preserves_disjoint_window rest buf1 buf'
                textBase s0.relocOff hok hdisj0
              rw [hpres]
              exact ⟨h0.2.1, h0.2.2⟩
          | tail _ hmem =>
              exact ih buf1 hdisjRest hok s hmem

/-- Multi-site `R_X86_64_PC32` patching is deterministic. -/
theorem applyPc32Relocs_deterministic (buf1 buf2 : List Nat) (tb1 tb2 : Int)
    (s1 s2 : List ResolvedPc32Site) (hb : buf1 = buf2) (ht : tb1 = tb2) (hs : s1 = s2) :
    applyPc32Relocs buf1 tb1 s1 = applyPc32Relocs buf2 tb2 s2 := by
  rw [hb, ht, hs]

/-! ============================================================================
    Part 5: Master End-to-End Composition Theorem
    ============================================================================ -/

/-- Master zero-trust soundness theorem unifying:
    1. Deterministic ELF64 section alignment (`.text` 16B, `.rodata` 16B,
       `.rela.text` 8B, `.symtab` 8B, section header table 8B) and strict
       non-overlapping file layout;
    2. Deterministic multi-function unit composition (`composeUnits`) with
       16-byte aligned non-overlapping function entries and in-bounds relocations;
    3. System V ELF64 ABI §4.4 symbol table ordering (`STB_LOCAL` strictly before
       `STB_GLOBAL` at exact `sh_info = 2 + roSyms.length`);
    4. Exact multi-site `R_X86_64_PC32` relocation patching preserving every
       `call`/`jmp` target offset (`nextRIP + disp = symAddr` for `addend = -4`)
       and all non-relocation opcode bytes deterministically. -/
theorem elf64_reloc_deterministic_layout_master
    (layoutInp : Elf64LayoutInput)
    (units : List UnitCode)
    (hunits : ∀ u ∈ units, UnitRelocsInBounds u)
    (roSyms fnSyms : List SymSpec) (extNameOffs : List Nat)
    (sites : List ResolvedPc32Site)
    (hdisj : PairwiseDisjointSites sites)
    (textBase : Int) (buf buf' : List Nat)
    (hpatch : applyPc32Relocs buf textBase sites = some buf') :
    let L := computeSectionLayout layoutInp
    let C := composeUnits units
    let S := buildSymtab roSyms fnSyms extNameOffs
    (ELF_TEXT_ALIGN ∣ L.textOff ∧
     ELF_TEXT_ALIGN ∣ L.roOff ∧
     ELF_TABLE_ALIGN ∣ L.relaOff ∧
     ELF_TABLE_ALIGN ∣ L.symOff ∧
     ELF_TABLE_ALIGN ∣ L.shdrOff) ∧
    (L.textOff + layoutInp.codeLen ≤ L.roOff ∧
     L.roOff + layoutInp.rodataLen ≤ L.relaOff ∧
     L.relaOff + L.relaSz ≤ L.symOff ∧
     L.symOff + L.symSz ≤ L.strOff ∧
     L.shdrOff + ELF_NUM_SECTIONS * ELF_SHDR_SIZE = L.totalFileSize) ∧
    ComposeAccInv C.code C.fnOffs C.fnLens C.relocs ∧
    SymtabWellOrdered S (symtabFirstGlobal roSyms) ∧
    buf'.length = buf.length ∧
    (∀ s ∈ sites,
      (textBase + (s.relocOff : Int)) + readI32LE buf' s.relocOff = s.symAddr + s.addend) ∧
    (∀ j, (∀ s ∈ sites, j < s.relocOff ∨ s.relocOff + 4 ≤ j) → buf'[j]? = buf[j]?) := by
  have hAlign := layout_all_sections_aligned layoutInp
  have hNonOv := layout_non_overlapping layoutInp
  have hComp := composeUnits_sound units hunits
  have hSym := buildSymtab_well_ordered roSyms fnSyms extNameOffs
  have hLen := applyPc32Relocs_length sites buf buf' textBase hpatch
  have hTgt := applyPc32Relocs_preserves_all_targets sites buf buf' textBase hdisj hpatch
  refine ⟨hAlign, ?_, hComp, hSym, hLen, ?_, ?_⟩
  · exact ⟨hNonOv.2.1, hNonOv.2.2.1, hNonOv.2.2.2.1, hNonOv.2.2.2.2.1, hNonOv.2.2.2.2.2.2.2⟩
  · intro s hs
    exact (hTgt s hs).2
  · intro j hout
    exact applyPc32Relocs_preserves_opcodes sites buf buf' textBase j hpatch hout

/-! ============================================================================
    Part 6: Counterexample / Negative-Control Theorems (`¬ ...`)
    ============================================================================ -/

/-- Negative control 1: Omitting `roPad` before `.rela.text` leaves `.rela.text`
    at an unaligned offset (`83`), which breaks `.symtab` 8-byte alignment even
    though every `Elf64_Rela` entry is 24 bytes (a multiple of 8). -/
theorem counterexample_unaligned_rela_breaks_symtab_align :
    ¬ (ELF_TABLE_ALIGN ∣ (83 + 2 * ELF_RELA_SIZE)) := by
  decide

/-- Negative control 2: Placing a `STB_LOCAL` symbol after a `STB_GLOBAL` symbol
    violates the System V ELF64 ABI §4.4 `SymtabWellOrdered` invariant for every
    possible `sh_info` value. -/
theorem counterexample_local_after_global_violates_sh_info :
    let badSyms : List Elf64Sym :=
      [ { nameOff := 0, bind := .local_, stype := .notype, shndx := 0, value := 0, size := 0 },
        { nameOff := 1, bind := .global_, stype := .func, shndx := 1, value := 0, size := 16 },
        { nameOff := 5, bind := .local_, stype := .object, shndx := 2, value := 0, size := 8 } ]
    ∀ shInfo, ¬ SymtabWellOrdered badSyms shInfo := by
  intro badSyms shInfo ⟨_, hloc, hglob⟩
  by_cases h : shInfo ≤ 1
  · have hg := hglob 2 (by decide) (by omega)
    simp [badSyms] at hg
  · have hl := hloc 1 (by decide) (by omega)
    simp [badSyms] at hl

/-- Negative control 3: Without `fitsI32`, an `R_X86_64_PC32` displacement of
    `+2^31` (`2147483648 = I32_MAX + 1`) wraps in 32-bit two's complement to
    `-2^31` (`-2147483648`), landing `4 GiB` away from the target. -/
theorem counterexample_pc32_overflow_wraps_wrong_target :
    let disp : Int := 2147483648
    let buf := patchI32 [0xE8, 0, 0, 0, 0] 1 disp
    readI32LE buf 1 = -2147483648 ∧ readI32LE buf 1 ≠ disp := by
  decide

/-- Negative control 4: Without `fitsI32`, an `R_X86_64_PC32` underflow of
    `-2^31 - 1` (`-2147483649 = I32_MIN - 1`) wraps to `+2^31 - 1` (`2147483647`). -/
theorem counterexample_pc32_underflow_wraps_wrong_target :
    let disp : Int := -2147483649
    let buf := patchI32 [0xE8, 0, 0, 0, 0] 1 disp
    readI32LE buf 1 = 2147483647 ∧ readI32LE buf 1 ≠ disp := by
  decide

/-- Negative control 5: Overlapping 4-byte relocation windows (`off1 = 1`, `off2 = 3`)
    corrupt the first relocation's patched displacement. -/
theorem counterexample_overlapping_relocs_corrupt_target :
    let buf0 : List Nat := [0xE8, 0, 0, 0, 0, 0, 0, 0]
    let buf1 := patchI32 buf0 1 0x11223344
    let buf2 := patchI32 buf1 3 0x00000055
    readI32LE buf1 1 = 0x11223344 ∧ readI32LE buf2 1 ≠ 0x11223344 := by
  decide

/-- Negative control 6: Using `addend = 0` instead of `addend = -4` on a 5-byte
    x86-64 `call rel32` (`E8 <disp32>`) at `textBase = 0x401000`, `relocOff = 1`,
    targeting `symAddr = 0x401020`, lands 4 bytes past the target (`0x401024`). -/
theorem counterexample_wrong_addend_misses_target :
    let textBase : Int := 0x401000
    let relocOff : Nat := 1
    let symAddr : Int := 0x401020
    let nextRip : Int := textBase + (relocOff : Int) + 4
    ∃ buf', applyPc32Reloc [0xE8, 0, 0, 0, 0] textBase relocOff symAddr 0 = some buf' ∧
      nextRip + readI32LE buf' relocOff ≠ symAddr := by
  refine ⟨patchI32 [0xE8, 0, 0, 0, 0] 1 0x1F, ?_, ?_⟩
  · decide
  · decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Witness 1: Full ELF64 section layout for a 2-function module with `.rodata`
    and 3 relocations satisfies exact alignment and file size. -/
theorem witness_elf64_layout :
    let inp : Elf64LayoutInput :=
      { codeLen := 37, rodataLen := 19, relocCount := 3,
        roSymCount := 2, fnCount := 2, extCount := 1,
        strtabLen := 45, shstrLen := 68 }
    let L := computeSectionLayout inp
    L.textOff = 64 ∧ L.roOff = 112 ∧ L.relaOff = 136 ∧
    L.symOff = 208 ∧ L.strOff = 376 ∧ L.shstrOff = 421 ∧
    L.shdrOff = 496 ∧ L.totalFileSize = 1008 := by
  decide

/-- Witness 2: Forward and backward x86-64 `call rel32` (`E8 <disp32>`, `addend = -4`)
    patching in a single `.text` buffer preserves both exact targets and opcodes. -/
theorem witness_two_site_pc32_call_patch :
    let buf0 : List Nat := [0xE8, 0, 0, 0, 0, 0x90, 0xE8, 0, 0, 0, 0, 0xC3]
    let textBase : Int := 0x401000
    let sites : List ResolvedPc32Site :=
      [ { relocOff := 1, symAddr := 0x401040, addend := -4 },
        { relocOff := 7, symAddr := 0x400FC0, addend := -4 } ]
    ∃ buf', applyPc32Relocs buf0 textBase sites = some buf' ∧
        buf'[0]? = some 0xE8 ∧
        buf'[5]? = some 0x90 ∧
        buf'[6]? = some 0xE8 ∧
        buf'[11]? = some 0xC3 ∧
        (textBase + 1 + 4) + readI32LE buf' 1 = 0x401040 ∧
        (textBase + 7 + 4) + readI32LE buf' 7 = 0x400FC0 := by
  refine ⟨patchI32 (patchI32 [0xE8, 0, 0, 0, 0, 0x90, 0xE8, 0, 0, 0, 0, 0xC3] 1 0x3B) 7 (-0x4B),
          ?_, ?_⟩
  · decide
  · decide

/-- Witness 3: `applyPc32Reloc` rejects an overflow displacement fail-closed (`none`). -/
theorem witness_pc32_overflow_rejected :
    applyPc32Reloc [0xE8, 0, 0, 0, 0] 0x401000 1 (0x401000 + 2147483653) (-4) = none := by
  decide

end ZedVerify.Elf64RelocDeterministicLayoutSound

#print axioms ZedVerify.Elf64RelocDeterministicLayoutSound.elf64_reloc_deterministic_layout_master
