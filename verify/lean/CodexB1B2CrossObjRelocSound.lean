/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex B1 & B2 — Cross-Platform Relocatable Object Tables (ELF64 / Mach-O 64 / Windows COFF),
  Actual `.text`/`.rodata`/`.data` Linking Preservation, and Fail-Closed Output-Kind Rejection
  (`zed/selfhost/zedc_full/target_emit_obj.zed`,
   `zed/selfhost/zedc_full/target_emit_pe.zed`,
   `zed/selfhost/zedc_full/target_dispatch_link.zed`,
   `zed/selfhost/zedc_full/target_container_audit.zed`,
   `zed/selfhost/zedc_full/target_dispatch.zed`,
   `zed/selfhost/zedc_full/target_types.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexB1B2CrossObjRelocSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Codex B2 — Non-Empty Relocatable Object Tables (ELF64, Mach-O 64, Windows COFF)**:
       - ELF64 `ET_REL` objects emitted by `emitRelocElf64Obj` always carry `e_type = ET_REL (1)`,
         `e_shnum = 5`, `e_shstrndx = 4`, a non-empty 3-entry (72-byte) `.symtab` (`sh_link = 3`,
         `sh_info = 2`, `sh_entsize = 24`), a non-empty NUL-delimited `.strtab`, a non-empty
         NUL-terminated `.shstrtab`, aligned non-overlapping section ranges, and exact `.text`
         payload preservation.
       - Mach-O 64 `MH_OBJECT` objects emitted by `emitMachO64Obj` always carry `filetype = 1`,
         `ncmds = 2` (`LC_SEGMENT_64` + `LC_SYMTAB`), `sizeofcmds = 176`, a non-empty 1-entry
         symbol table (`nsyms = 1`), an 8-byte-aligned non-empty string table (`strtabBytes >= 8`),
         and strictly ZERO `LC_CODE_SIGNATURE` load commands (never an executable or stub
         CodeDirectory).
       - Windows COFF `.obj` objects emitted by `emitCoffObj` always carry
         `SizeOfOptionalHeader = 0`, `NumberOfSections = 1`, `NumberOfSymbols = 1`, a non-empty
         COFF string table (`strtabBytes >= 4`), 4-byte-aligned symbol table offset, and exact
         `.text` payload preservation.
       - All three container auditors (`auditElf64Obj`, `auditMachO64Obj`, `auditCoffObj`) accept
         every well-formed emitted relocatable object for its target machine/CPU.

    2. **Codex B1 — Actual `.text`/`.rodata`/`.data` Linking Preservation & Relocation Soundness**:
       - `buildNativeUnitWithSections` preserves the caller's actual `.text` payload in atom 1,
         preserves non-empty `.rodata` and `.data` as rooted section atoms, and validates every
         relocation against existing non-empty target sections (failing closed on unknown or
         empty target sections).
       - `linkNativeImage` fails closed on empty `.text` payloads (never silently synthesizing
         a hardcoded exit-code stub), preserves `.text`, `.rodata`, and `.data` verbatim, maps
         distinct `.text` payloads to distinct linked executable `.text` payloads, matches the
         corresponding ELF64 `.o` `.text` payload byte-for-byte, and allows `.rodata` payloads
         containing literal `".debug_info"` bytes under `strip = true` because DWARF hygiene
         inspects section header names rather than `.rodata` payload bytes.

    3. **Codex B1/B2 — Fail-Closed Output-Kind Rejection & Negative-Control Counterexamples**:
       - `validateTargetArtifactCombo` and `emitTargetArtifact` enforce an exact, fail-closed
         `(FullTarget, ArtifactKind)` compatibility matrix across all 16 targets and 7 artifact
         kinds, rejecting invalid output kinds with `.unsupportedCombination` before lowering or
         linking.
       - Six constructive negative-control counterexamples prove that omitting any B1/B2 guard
         admits the exact bug class (empty `.symtab` / `ET_EXEC` masquerading as `.o`,
         `LC_CODE_SIGNATURE` inside `MH_OBJECT`, PE32+ `SizeOfOptionalHeader = 240` masquerading
         as COFF `.obj`, silent empty-code stub synthesis, dangling `.rodata` relocations, and
         unvalidated output-kind fallthrough), whereas the verified rules reject every one.
-/

namespace ZedVerify.CodexB1B2CrossObjRelocSound

/-! ============================================================================
    Part 1: Alignment Arithmetic & Multi-Target / Output-Kind Taxonomy
    ============================================================================ -/

/-- Aligns `v` upward to the next multiple of `a` (identity when `a = 0`). -/
def alignUp (v a : Nat) : Nat :=
  if a = 0 then v else ((v + a - 1) / a) * a

/-- Zero-padding bytes required to reach `alignUp v a`. -/
def padTo (v a : Nat) : Nat :=
  alignUp v a - v

/-- **Theorem 1 (`alignUp_ge`)**: For any positive alignment `a > 0`, `v ≤ alignUp v a`. -/
theorem alignUp_ge (v a : Nat) (ha : a > 0) : v ≤ alignUp v a := by
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp [alignUp, hne]
  have h1 : v + a - 1 < ((v + a - 1) / a + 1) * a := by
    have hmod := Nat.mod_lt (v + a - 1) ha
    have hdiv := Nat.div_add_mod (v + a - 1) a
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((v + a - 1) / a) a]
    omega
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- **Theorem 2 (`alignUp_dvd`)**: For any positive alignment `a > 0`, `a` divides `alignUp v a`. -/
theorem alignUp_dvd (v a : Nat) (ha : a > 0) : a ∣ alignUp v a := by
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp [alignUp, hne]
  exact Nat.dvd_mul_left a ((v + a - 1) / a)

/-- **Theorem 3 (`alignUp_eq_add_padTo`)**: Adding `padTo v a` to `v` equals `alignUp v a`. -/
theorem alignUp_eq_add_padTo (v a : Nat) (ha : a > 0) : v + padTo v a = alignUp v a := by
  have hle := alignUp_ge v a ha
  simp [padTo]
  omega

/-- Unified 16-target catalog mirroring `zed/selfhost/zedc_full/target_types.zed`. -/
inductive FullTarget where
  | x64LinuxElf
  | x64MacosMacho
  | x64WindowsPe
  | arm64LinuxElf
  | arm64MacosMacho
  | arm64WindowsPe
  | riscv64LinuxElf
  | wasm32Wasi
  | wasm32Standalone
  | gpuCuda
  | gpuSpirv
  | hdlSystemVerilog
  | hdlFirrtl
  | mcuCortexM0
  | mcuCortexM4NoFpu
  | mcuRv32imac
  deriving Repr, DecidableEq

/-- Output artifact kind mirroring `ArtifactKind` in `target_types.zed`. -/
inductive ArtifactKind where
  | objectBytes
  | linkedExecutable
  | wasmBinary
  | wasmWat
  | gpuSource
  | hdlSource
  | mcuImage
  deriving Repr, DecidableEq

/-- Owning codegen backend family mirroring `FullCodegenBackendFamily`. -/
inductive BackendFamily where
  | x64Full
  | arm64Full
  | riscv64Full
  | wasmFull
  | gpuFull
  | hdlFull
  | mcuFull
  deriving Repr, DecidableEq

/-- Fail-closed error taxonomy mirroring `TargetDispatchError`. -/
inductive TargetDispatchError where
  | unknownTarget (msg : String)
  | unsupportedCombination (targetSlug : String) (kindName : String)
  | cryptosafeRejected (msg : String)
  | missingEntryFunc (msg : String)
  | lowerFailed (msg : String)
  | verifyFailed (msg : String)
  | linkFailed (msg : String)
  deriving Repr, DecidableEq

/-- Canonical target slug matching `TARGET_SLUG`. -/
def targetSlug : FullTarget → String
  | .x64LinuxElf      => "x86_64-linux"
  | .x64MacosMacho    => "x86_64-macos"
  | .x64WindowsPe     => "x86_64-windows"
  | .arm64LinuxElf    => "aarch64-linux"
  | .arm64MacosMacho  => "aarch64-macos"
  | .arm64WindowsPe   => "aarch64-windows"
  | .riscv64LinuxElf  => "riscv64-linux"
  | .wasm32Wasi       => "wasm32-wasi"
  | .wasm32Standalone => "wasm32-standalone"
  | .gpuCuda          => "gpu-cuda"
  | .gpuSpirv         => "gpu-spirv"
  | .hdlSystemVerilog => "hdl-sv"
  | .hdlFirrtl        => "hdl-firrtl"
  | .mcuCortexM0      => "mcu-cortex-m0"
  | .mcuCortexM4NoFpu => "mcu-cortex-m4"
  | .mcuRv32imac      => "mcu-rv32imac"

/-- Canonical artifact kind label matching `KIND_NAME`. -/
def kindName : ArtifactKind → String
  | .objectBytes      => "object-bytes"
  | .linkedExecutable => "linked-executable"
  | .wasmBinary       => "wasm-binary"
  | .wasmWat          => "wasm-wat"
  | .gpuSource        => "gpu-source"
  | .hdlSource        => "hdl-source"
  | .mcuImage         => "mcu-image"

/-- Owning codegen backend family matching `TARGET_BACKEND`. -/
def targetBackend : FullTarget → BackendFamily
  | .x64LinuxElf      => .x64Full
  | .x64MacosMacho    => .x64Full
  | .x64WindowsPe     => .x64Full
  | .arm64LinuxElf    => .arm64Full
  | .arm64MacosMacho  => .arm64Full
  | .arm64WindowsPe   => .arm64Full
  | .riscv64LinuxElf  => .riscv64Full
  | .wasm32Wasi       => .wasmFull
  | .wasm32Standalone => .wasmFull
  | .gpuCuda          => .gpuFull
  | .gpuSpirv         => .gpuFull
  | .hdlSystemVerilog => .hdlFull
  | .hdlFirrtl        => .hdlFull
  | .mcuCortexM0      => .mcuFull
  | .mcuCortexM4NoFpu => .mcuFull
  | .mcuRv32imac      => .mcuFull

/-- Boolean compatibility predicate matching `validate_target_artifact_combo`. -/
def isComboSupported (t : FullTarget) (k : ArtifactKind) : Bool :=
  match targetBackend t with
  | .x64Full     => k == .objectBytes || k == .linkedExecutable
  | .arm64Full   => k == .objectBytes || k == .linkedExecutable
  | .riscv64Full => k == .objectBytes || k == .linkedExecutable
  | .wasmFull    => k == .wasmBinary || k == .wasmWat || k == .linkedExecutable
  | .gpuFull     => k == .gpuSource
  | .hdlFull     => k == .hdlSource
  | .mcuFull     => k == .mcuImage || k == .objectBytes

/-- Fail-closed `(FullTarget, ArtifactKind)` validator matching `validate_target_artifact_combo`. -/
def validateTargetArtifactCombo (t : FullTarget) (k : ArtifactKind) :
    Except TargetDispatchError Unit :=
  if isComboSupported t k then
    .ok ()
  else
    .error (.unsupportedCombination (targetSlug t) (kindName k))

/-- Native linkability predicate matching `target_to_link_pair` (excluding WASI for `NativeLinkImage`). -/
def isNativeLinkableTarget : FullTarget → Bool
  | .x64LinuxElf     => true
  | .x64MacosMacho   => true
  | .x64WindowsPe    => true
  | .arm64LinuxElf   => true
  | .arm64MacosMacho => true
  | .arm64WindowsPe  => true
  | _                => false

/-- Normalized symbol name (defaults empty name to `"main"` as in `target_emit_obj.zed` & `target_emit_pe.zed`). -/
def effectiveSymName (symName : String) : String :=
  if symName.isEmpty then "main" else symName

/-- Helper: `effectiveSymName` always has positive UTF-8 byte length. -/
theorem effectiveSymName_utf8ByteSize_pos (symName : String) :
    (effectiveSymName symName).utf8ByteSize > 0 := by
  unfold effectiveSymName
  split
  · decide
  · rename_i h
    cases hsz : symName.utf8ByteSize with
    | zero =>
      have hempty : symName.isEmpty = true := by
        simp [String.isEmpty, hsz]
      exact False.elim (h hempty)
    | succ n =>
      exact Nat.succ_pos n

/-! ============================================================================
    Part 2: B2 — ELF64 Relocatable Object (`ET_REL`) Formal Layout & Audit
    ============================================================================ -/

def elf64EhdrSz    : Nat := 64
def elf64ShdrSz    : Nat := 64
def elf64SymEntSz  : Nat := 24
def elf64Shnum     : Nat := 5
def elf64Shstrndx  : Nat := 4
def etRel          : Nat := 1
def etExec         : Nat := 2
def shtNull        : Nat := 0
def shtProgbits    : Nat := 1
def shtSymtab      : Nat := 2
def shtStrtab      : Nat := 3
def shtNobits      : Nat := 8
def shfAllocExec   : Nat := 6
def stbLocalSec    : Nat := 3
def stbGlobalFunc  : Nat := 18
def emX86_64       : Nat := 62
def emAarch64      : Nat := 183

/-- 24-byte `Elf64_Sym` entry. -/
structure Elf64SymEntry where
  stName  : Nat
  stInfo  : Nat
  stOther : Nat
  stShndx : Nat
  stValue : Nat
  stSize  : Nat
  deriving Repr, DecidableEq

/-- 64-byte `Elf64_Shdr` section header entry. -/
structure Elf64Shdr where
  shName      : Nat
  shType      : Nat
  shFlags     : Nat
  shAddr      : Nat
  shOffset    : Nat
  shSize      : Nat
  shLink      : Nat
  shInfo      : Nat
  shAddralign : Nat
  shEntsize   : Nat
  deriving Repr, DecidableEq

/-- Formal model of a relocatable ELF64 `.o` file mirroring `emit_reloc_elf64_obj_named`. -/
structure Elf64RelocObj where
  eType         : Nat
  eMachine      : Nat
  eEhsize       : Nat
  eShentsize    : Nat
  eShnum        : Nat
  eShstrndx     : Nat
  eShoff        : Nat
  codeOff       : Nat
  textBytes     : List UInt8
  symOff        : Nat
  symtab        : List Elf64SymEntry
  strOff        : Nat
  strtabBytes   : Nat
  strtabNulTerm : Bool
  shstrOff      : Nat
  shstrtabBytes : Nat
  shstrNulTerm  : Bool
  shdrs         : List Elf64Shdr
  totalSize     : Nat
  deriving Repr, DecidableEq

/-- Exact `.shstrtab` byte length for `"\0.text\0.symtab\0.strtab\0.shstrtab\0"` (33 bytes). -/
def elf64ShstrtabLen : Nat := 33

/-- Pure formal model of `emit_reloc_elf64_obj_named` from `zed/selfhost/zedc_full/target_emit_obj.zed`. -/
def emitRelocElf64Obj (eMachine : Nat) (code : List UInt8) (symName : String) : Elf64RelocObj :=
  let nm := effectiveSymName symName
  let strLen := 1 + nm.utf8ByteSize + 1
  let shstrLen := elf64ShstrtabLen
  let symtab : List Elf64SymEntry :=
    [ { stName := 0, stInfo := 0, stOther := 0, stShndx := 0, stValue := 0, stSize := 0 }
    , { stName := 0, stInfo := stbLocalSec, stOther := 0, stShndx := 1, stValue := 0, stSize := 0 }
    , { stName := 1, stInfo := stbGlobalFunc, stOther := 0, stShndx := 1, stValue := 0, stSize := code.length }
    ]
  let symBytes := symtab.length * elf64SymEntSz
  let codeOff := elf64EhdrSz
  let symOff := alignUp (codeOff + code.length) 8
  let strOff := symOff + symBytes
  let shstrOff := strOff + strLen
  let shOff := alignUp (shstrOff + shstrLen) 8
  let shdrs : List Elf64Shdr :=
    [ { shName := 0,  shType := shtNull,     shFlags := 0,            shAddr := 0,
        shOffset := 0,        shSize := 0,           shLink := 0, shInfo := 0, shAddralign := 0,  shEntsize := 0 }
    , { shName := 1,  shType := shtProgbits, shFlags := shfAllocExec, shAddr := 0,
        shOffset := codeOff,  shSize := code.length, shLink := 0, shInfo := 0, shAddralign := 16, shEntsize := 0 }
    , { shName := 7,  shType := shtSymtab,   shFlags := 0,            shAddr := 0,
        shOffset := symOff,   shSize := symBytes,    shLink := 3, shInfo := 2, shAddralign := 8,  shEntsize := elf64SymEntSz }
    , { shName := 15, shType := shtStrtab,   shFlags := 0,            shAddr := 0,
        shOffset := strOff,   shSize := strLen,      shLink := 0, shInfo := 0, shAddralign := 1,  shEntsize := 0 }
    , { shName := 23, shType := shtStrtab,   shFlags := 0,            shAddr := 0,
        shOffset := shstrOff, shSize := shstrLen,    shLink := 0, shInfo := 0, shAddralign := 1,  shEntsize := 0 }
    ]
  let totalSize := shOff + elf64Shnum * elf64ShdrSz
  { eType := etRel
  , eMachine := eMachine
  , eEhsize := elf64EhdrSz
  , eShentsize := elf64ShdrSz
  , eShnum := elf64Shnum
  , eShstrndx := elf64Shstrndx
  , eShoff := shOff
  , codeOff := codeOff
  , textBytes := code
  , symOff := symOff
  , symtab := symtab
  , strOff := strOff
  , strtabBytes := strLen
  , strtabNulTerm := true
  , shstrOff := shstrOff
  , shstrtabBytes := shstrLen
  , shstrNulTerm := true
  , shdrs := shdrs
  , totalSize := totalSize
  }

/-- Checks that every non-`SHT_NOBITS` section header fits strictly within `totalSize`. -/
def allShdrsInBounds (shdrs : List Elf64Shdr) (totalSize : Nat) : Bool :=
  shdrs.all fun sh =>
    sh.shType == shtNobits || sh.shSize == 0 || sh.shOffset + sh.shSize ≤ totalSize

/-- Fail-closed ELF64 relocatable object auditor mirroring `verify_object_bytes` + `audit_elf64_sections_and_dwarf`. -/
def auditElf64Obj (obj : Elf64RelocObj) (wantMachine : Nat) : Except String Unit :=
  if obj.eType ≠ etRel then
    .error "ELF64 object must have e_type = ET_REL"
  else if obj.eMachine ≠ wantMachine then
    .error "ELF64 e_machine mismatch"
  else if obj.eEhsize < elf64EhdrSz || obj.eShentsize < elf64ShdrSz then
    .error "ELF64 header/section entry size too small"
  else if obj.eShnum == 0 || obj.shdrs.length ≠ obj.eShnum then
    .error "ELF64 section header count mismatch"
  else if obj.eShstrndx == 0 || obj.eShstrndx ≥ obj.eShnum then
    .error "ELF64 e_shstrndx out of bounds"
  else if obj.eShoff < elf64EhdrSz || obj.eShoff + obj.eShnum * obj.eShentsize > obj.totalSize then
    .error "ELF64 section header table out of file bounds"
  else if obj.symtab.isEmpty then
    .error "ELF64 relocatable object has empty .symtab"
  else if obj.strtabBytes == 0 || !obj.strtabNulTerm then
    .error "ELF64 relocatable object has empty or unterminated .strtab"
  else if obj.shstrtabBytes == 0 || !obj.shstrNulTerm then
    .error "ELF64 relocatable object has empty or unterminated .shstrtab"
  else if !allShdrsInBounds obj.shdrs obj.totalSize then
    .error "ELF64 section payload out of file bounds"
  else
    .ok ()

/-- **Theorem 4 (`elf64_reloc_tables_nonempty`)**:
    Every emitted ELF64 relocatable object has `ET_REL`, 5 section headers, a non-empty 3-entry
    (72-byte) `.symtab`, a non-empty `.strtab` (`>= 3` bytes), and a non-empty 33-byte `.shstrtab`. -/
theorem elf64_reloc_tables_nonempty (eMachine : Nat) (code : List UInt8) (symName : String) :
    let obj := emitRelocElf64Obj eMachine code symName
    obj.eType = etRel ∧
    obj.eShnum = 5 ∧
    obj.shdrs.length = 5 ∧
    obj.symtab.length = 3 ∧
    obj.symtab.length * elf64SymEntSz = 72 ∧
    obj.strtabBytes ≥ 3 ∧
    obj.shstrtabBytes = 33 := by
  have hpos := effectiveSymName_utf8ByteSize_pos symName
  dsimp [emitRelocElf64Obj, etRel, elf64Shnum, elf64SymEntSz, elf64ShstrtabLen]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  omega

/-- **Theorem 5 (`elf64_reloc_layout_aligned_and_disjoint`)**:
    All ELF64 sections (`.text`, `.symtab`, `.strtab`, `.shstrtab`, and the section header table)
    are properly aligned, strictly ordered, pairwise non-overlapping, and fit inside `totalSize`. -/
theorem elf64_reloc_layout_aligned_and_disjoint
    (eMachine : Nat) (code : List UInt8) (symName : String) :
    let obj := emitRelocElf64Obj eMachine code symName
    obj.codeOff = 64 ∧
    obj.codeOff + code.length ≤ obj.symOff ∧
    8 ∣ obj.symOff ∧
    obj.symOff + 72 = obj.strOff ∧
    obj.strOff + obj.strtabBytes = obj.shstrOff ∧
    obj.shstrOff + obj.shstrtabBytes ≤ obj.eShoff ∧
    8 ∣ obj.eShoff ∧
    obj.eShoff + 5 * 64 = obj.totalSize := by
  dsimp [emitRelocElf64Obj, elf64EhdrSz, elf64SymEntSz, elf64Shnum, elf64ShdrSz, elf64ShstrtabLen]
  refine ⟨rfl, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · exact alignUp_ge (64 + code.length) 8 (by decide)
  · exact alignUp_dvd (64 + code.length) 8 (by decide)
  · exact alignUp_ge (alignUp (64 + code.length) 8 + 3 * 24 + (1 + (effectiveSymName symName).utf8ByteSize + 1) + 33) 8 (by decide)
  · exact alignUp_dvd (alignUp (64 + code.length) 8 + 3 * 24 + (1 + (effectiveSymName symName).utf8ByteSize + 1) + 33) 8 (by decide)

/-- **Theorem 6 (`elf64_reloc_text_preserved`)**:
    The emitted ELF64 `.o` preserves the exact `.text` machine-code bytes at offset 64, and its
    `.text` section header (index 1) and global function symbol (index 2) record exact `code.length`. -/
theorem elf64_reloc_text_preserved (eMachine : Nat) (code : List UInt8) (symName : String) :
    let obj := emitRelocElf64Obj eMachine code symName
    obj.textBytes = code ∧
    (obj.shdrs[1]?.map (fun s => (s.shType, s.shOffset, s.shSize))) = some (shtProgbits, 64, code.length) ∧
    (obj.symtab[2]?.map (fun s => (s.stInfo, s.stShndx, s.stSize))) = some (stbGlobalFunc, 1, code.length) := by
  simp [emitRelocElf64Obj, elf64EhdrSz, shtProgbits, stbGlobalFunc]

/-- **Theorem 7 (`elf64_reloc_audit_sound`)**:
    Every emitted ELF64 relocatable object passes the fail-closed `auditElf64Obj` validator. -/
theorem elf64_reloc_audit_sound (eMachine : Nat) (code : List UInt8) (symName : String) :
    auditElf64Obj (emitRelocElf64Obj eMachine code symName) eMachine = .ok () := by
  have hlay := elf64_reloc_layout_aligned_and_disjoint eMachine code symName
  have hne  := elf64_reloc_tables_nonempty eMachine code symName
  rcases hlay with ⟨hcodeOff, hsymGe, _, hstrEq, hshstrEq, hshGe, _, htot⟩
  rcases hne with ⟨_, _, _, _, _, hstrPos, hshstrEqLen⟩
  have hshOffGe64 : decide ((emitRelocElf64Obj eMachine code symName).eShoff < 64) = false := by
    simp
    omega
  have hshTableFit : decide ((emitRelocElf64Obj eMachine code symName).eShoff + 5 * 64 >
      (emitRelocElf64Obj eMachine code symName).totalSize) = false := by
    simp
    omega
  have hstrNz : ((emitRelocElf64Obj eMachine code symName).strtabBytes == 0) = false := by
    simp
    omega
  have hshstrNz : ((emitRelocElf64Obj eMachine code symName).shstrtabBytes == 0) = false := by
    simp [hshstrEqLen]
  have hbounds : allShdrsInBounds (emitRelocElf64Obj eMachine code symName).shdrs
      (emitRelocElf64Obj eMachine code symName).totalSize = true := by
    dsimp [allShdrsInBounds, emitRelocElf64Obj, elf64EhdrSz, elf64SymEntSz, elf64Shnum,
           elf64ShdrSz, elf64ShstrtabLen, shtNobits, shtNull, shtProgbits, shtSymtab, shtStrtab]
    have hs1 : 64 + code.length ≤
        alignUp (alignUp (64 + code.length) 8 + 72 + (1 + (effectiveSymName symName).utf8ByteSize + 1) + 33) 8 + 320 := by
      dsimp [emitRelocElf64Obj, elf64EhdrSz, elf64SymEntSz, elf64Shnum, elf64ShdrSz, elf64ShstrtabLen] at *
      omega
    have hs2 : alignUp (64 + code.length) 8 + 72 ≤
        alignUp (alignUp (64 + code.length) 8 + 72 + (1 + (effectiveSymName symName).utf8ByteSize + 1) + 33) 8 + 320 := by
      dsimp [emitRelocElf64Obj, elf64EhdrSz, elf64SymEntSz, elf64Shnum, elf64ShdrSz, elf64ShstrtabLen] at *
      omega
    have hs3 : alignUp (64 + code.length) 8 + 72 + (1 + (effectiveSymName symName).utf8ByteSize + 1) ≤
        alignUp (alignUp (64 + code.length) 8 + 72 + (1 + (effectiveSymName symName).utf8ByteSize + 1) + 33) 8 + 320 := by
      dsimp [emitRelocElf64Obj, elf64EhdrSz, elf64SymEntSz, elf64Shnum, elf64ShdrSz, elf64ShstrtabLen] at *
      omega
    have hs4 : alignUp (64 + code.length) 8 + 72 + (1 + (effectiveSymName symName).utf8ByteSize + 1) + 33 ≤
        alignUp (alignUp (64 + code.length) 8 + 72 + (1 + (effectiveSymName symName).utf8ByteSize + 1) + 33) 8 + 320 := by
      dsimp [emitRelocElf64Obj, elf64EhdrSz, elf64SymEntSz, elf64Shnum, elf64ShdrSz, elf64ShstrtabLen] at *
      omega
    simp [hs1, hs2, hs3, hs4]
  have h1 : (emitRelocElf64Obj eMachine code symName).eType = etRel := rfl
  have h2 : (emitRelocElf64Obj eMachine code symName).eMachine = eMachine := rfl
  have h3 : (emitRelocElf64Obj eMachine code symName).eEhsize = 64 := rfl
  have h4 : (emitRelocElf64Obj eMachine code symName).eShentsize = 64 := rfl
  have h5 : (emitRelocElf64Obj eMachine code symName).eShnum = 5 := rfl
  have h6 : (emitRelocElf64Obj eMachine code symName).eShstrndx = 4 := rfl
  have h7 : (emitRelocElf64Obj eMachine code symName).shdrs.length = 5 := rfl
  have h8 : (emitRelocElf64Obj eMachine code symName).symtab.isEmpty = false := rfl
  have h9 : (emitRelocElf64Obj eMachine code symName).strtabNulTerm = true := rfl
  have h10 : (emitRelocElf64Obj eMachine code symName).shstrNulTerm = true := rfl
  unfold auditElf64Obj
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, elf64EhdrSz, elf64ShdrSz,
        hshTableFit, hstrNz, hshstrNz, hbounds]
  exact hshOffGe64

/-! ============================================================================
    Part 3: B2 — Mach-O 64 (`MH_OBJECT`) & Windows COFF (`.obj`) Formal Layout
    ============================================================================ -/

def machoMagic64  : Nat := 4277009103  -- 0xFEEDFACF
def machoCpuX64   : Nat := 16777223    -- 0x01000007
def machoCpuArm64 : Nat := 16777228    -- 0x0100000C
def machoFileObj  : Nat := 1           -- MH_OBJECT
def machoFileExec : Nat := 2           -- MH_EXECUTE
def machoHdrSz    : Nat := 32
def machoSegCmdSz : Nat := 72 + 80     -- LC_SEGMENT_64 (72) + 1 section_64 (80) = 152
def machoSymCmdSz : Nat := 24          -- LC_SYMTAB (24)
def machoNlistSz  : Nat := 16          -- nlist_64 (16)

/-- Mach-O 64 load command variants relevant to B2 object & executable validation. -/
inductive MachOLoadCmd where
  | lcSegment64 (cmdSize : Nat) (segName : String) (fileOff : Nat) (fileSize : Nat) (nsects : Nat)
  | lcSymtab    (cmdSize : Nat) (symOff : Nat) (nsyms : Nat) (strOff : Nat) (strSize : Nat)
  | lcCodeSignature (cmdSize : Nat) (dataOff : Nat) (dataSize : Nat)
  deriving Repr, DecidableEq

/-- Size in bytes of a Mach-O 64 load command. -/
def MachOLoadCmd.size : MachOLoadCmd → Nat
  | .lcSegment64 sz _ _ _ _ => sz
  | .lcSymtab sz _ _ _ _    => sz
  | .lcCodeSignature sz _ _ => sz

/-- Formal model of a Mach-O 64 relocatable object (`MH_OBJECT`) mirroring `emit_macho64_obj`. -/
structure MachO64Obj where
  magic       : Nat
  cpuType     : Nat
  filetype    : Nat
  ncmds       : Nat
  sizeofcmds  : Nat
  cmds        : List MachOLoadCmd
  codeOff     : Nat
  textBytes   : List UInt8
  symOff      : Nat
  nsyms       : Nat
  strOff      : Nat
  strtabBytes : Nat
  totalSize   : Nat
  deriving Repr, DecidableEq

/-- Pure formal model of `emit_macho64_obj` from `zed/selfhost/zedc_full/target_emit_obj.zed`. -/
def emitMachO64Obj (cpuType : Nat) (code : List UInt8) (symName : String) : MachO64Obj :=
  let nm := effectiveSymName symName
  let rawStrLen := 1 + 1 + nm.utf8ByteSize + 1  -- "\0_" ++ nm ++ "\0"
  let strLen := alignUp rawStrLen 8
  let sizeofcmds := machoSegCmdSz + machoSymCmdSz
  let codeOff := alignUp (machoHdrSz + sizeofcmds) 16
  let symOff := alignUp (codeOff + code.length) 8
  let strOff := symOff + machoNlistSz
  let totalSize := strOff + strLen
  let cmds : List MachOLoadCmd :=
    [ .lcSegment64 machoSegCmdSz "" codeOff code.length 1
    , .lcSymtab machoSymCmdSz symOff 1 strOff strLen
    ]
  { magic := machoMagic64
  , cpuType := cpuType
  , filetype := machoFileObj
  , ncmds := 2
  , sizeofcmds := sizeofcmds
  , cmds := cmds
  , codeOff := codeOff
  , textBytes := code
  , symOff := symOff
  , nsyms := 1
  , strOff := strOff
  , strtabBytes := strLen
  , totalSize := totalSize
  }

/-- Validates one Mach-O 64 load command under `MH_OBJECT` rules (`walk_macho64_cmds` with `is_obj = true`). -/
def validMachOObjCmd (totalSize : Nat) : MachOLoadCmd → Bool
  | .lcCodeSignature _ _ _ => false
  | .lcSegment64 sz _ foff fsz _ =>
      sz ≥ 72 && (fsz == 0 || foff + fsz ≤ totalSize)
  | .lcSymtab sz symoff nsyms stroff strsz =>
      sz ≥ 24 && nsyms > 0 && strsz > 0 &&
      symoff + nsyms * machoNlistSz ≤ totalSize &&
      stroff + strsz ≤ totalSize

/-- Fail-closed Mach-O 64 `MH_OBJECT` auditor mirroring `audit_macho64_obj`. -/
def auditMachO64Obj (obj : MachO64Obj) (wantCpu : Nat) : Except String Unit :=
  if obj.magic ≠ machoMagic64 || obj.cpuType ≠ wantCpu || obj.filetype ≠ machoFileObj then
    .error "invalid Mach-O 64 MH_OBJECT header or filetype mismatch"
  else if obj.ncmds == 0 || obj.cmds.length ≠ obj.ncmds || obj.sizeofcmds == 0 then
    .error "Mach-O 64 load command count/size invalid"
  else if machoHdrSz + obj.sizeofcmds > obj.totalSize then
    .error "Mach-O 64 load command table out of bounds"
  else if (obj.cmds.map MachOLoadCmd.size).sum ≠ obj.sizeofcmds then
    .error "Mach-O 64 sizeofcmds mismatch"
  else if !obj.cmds.all (validMachOObjCmd obj.totalSize) then
    .error "Mach-O 64 MH_OBJECT load command invalid or contains forbidden LC_CODE_SIGNATURE"
  else
    .ok ()

/-- **Theorem 8 (`macho64_obj_tables_nonempty_and_no_codesig`)**:
    Every emitted Mach-O 64 `.o` has `filetype = MH_OBJECT (1)`, `ncmds = 2`, `sizeofcmds = 176`,
    non-empty `nsyms = 1`, 8-byte-aligned non-empty `strtabBytes >= 8`, 16-byte-aligned `codeOff`,
    8-byte-aligned `symOff`, and contains ZERO `LC_CODE_SIGNATURE` load commands. -/
theorem macho64_obj_tables_nonempty_and_no_codesig
    (cpuType : Nat) (code : List UInt8) (symName : String) :
    let obj := emitMachO64Obj cpuType code symName
    obj.filetype = machoFileObj ∧
    obj.ncmds = 2 ∧
    obj.sizeofcmds = 176 ∧
    obj.nsyms = 1 ∧
    obj.strtabBytes ≥ 8 ∧
    8 ∣ obj.strtabBytes ∧
    16 ∣ obj.codeOff ∧
    8 ∣ obj.symOff ∧
    (∀ c ∈ obj.cmds, ∀ sz off dsz, c ≠ .lcCodeSignature sz off dsz) := by
  have hpos := effectiveSymName_utf8ByteSize_pos symName
  dsimp [emitMachO64Obj, machoFileObj, machoSegCmdSz, machoSymCmdSz, machoHdrSz]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have hge := alignUp_ge (2 + (effectiveSymName symName).utf8ByteSize + 1) 8 (by decide)
    have hdvd := alignUp_dvd (2 + (effectiveSymName symName).utf8ByteSize + 1) 8 (by decide)
    rcases hdvd with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ m => omega
  · exact alignUp_dvd (2 + (effectiveSymName symName).utf8ByteSize + 1) 8 (by decide)
  · exact alignUp_dvd 208 16 (by decide)
  · exact alignUp_dvd (alignUp 208 16 + code.length) 8 (by decide)
  · intro c hc sz off dsz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> intro h <;> cases h

/-- **Theorem 9 (`macho64_obj_audit_sound`)**:
    Every emitted Mach-O 64 relocatable object passes the fail-closed `auditMachO64Obj` validator. -/
theorem macho64_obj_audit_sound (cpuType : Nat) (code : List UInt8) (symName : String) :
    auditMachO64Obj (emitMachO64Obj cpuType code symName) cpuType = .ok () := by
  have hpos := effectiveSymName_utf8ByteSize_pos symName
  have hcodeGe : 208 ≤ alignUp 208 16 := alignUp_ge 208 16 (by decide)
  have hsymGe : alignUp 208 16 + code.length ≤ alignUp (alignUp 208 16 + code.length) 8 :=
    alignUp_ge (alignUp 208 16 + code.length) 8 (by decide)
  have hstrGe : 2 + (effectiveSymName symName).utf8ByteSize + 1 ≤
      alignUp (2 + (effectiveSymName symName).utf8ByteSize + 1) 8 :=
    alignUp_ge _ 8 (by decide)
  unfold auditMachO64Obj
  dsimp [emitMachO64Obj, machoMagic64, machoFileObj, machoSegCmdSz, machoSymCmdSz,
         machoHdrSz, machoNlistSz, validMachOObjCmd, MachOLoadCmd.size]
  have hc1 : ¬ (208 >
      alignUp (alignUp 208 16 + code.length) 8 + 16 +
      alignUp (2 + (effectiveSymName symName).utf8ByteSize + 1) 8) := by omega
  have hc2 : alignUp 208 16 + code.length ≤
      alignUp (alignUp 208 16 + code.length) 8 + 16 +
      alignUp (2 + (effectiveSymName symName).utf8ByteSize + 1) 8 := by omega
  have hc3 : 0 < alignUp (2 + (effectiveSymName symName).utf8ByteSize + 1) 8 := by omega
  have hc4 : alignUp (alignUp 208 16 + code.length) 8 + 16 ≤
      alignUp (alignUp 208 16 + code.length) 8 + 16 +
      alignUp (2 + (effectiveSymName symName).utf8ByteSize + 1) 8 := by omega
  simp [hc1, hc2, hc3, hc4]

def peMachAmd64     : Nat := 34404  -- 0x8664
def peMachArm64     : Nat := 43620  -- 0xAA64
def coffHdrSz       : Nat := 20
def coffSecHdrSz    : Nat := 40
def coffHdrAndSec   : Nat := 60
def coffSymEntSz    : Nat := 18
def coffShortMax    : Nat := 8
def coffSymTypeFn   : Nat := 32     -- 0x20
def coffSymExternal : Nat := 2

/-- 40-byte COFF `IMAGE_SECTION_HEADER`. -/
structure CoffSecHdr where
  name            : String
  sizeOfRawData   : Nat
  ptrToRawData    : Nat
  deriving Repr, DecidableEq

/-- 18-byte COFF `IMAGE_SYMBOL` entry. -/
structure CoffSymEntry where
  isShortName  : Bool
  strTabOffset : Nat
  sectionNum   : Nat
  symType      : Nat
  storageClass : Nat
  deriving Repr, DecidableEq

/-- Formal model of a Windows COFF relocatable `.obj` mirroring `emit_coff_obj`. -/
structure CoffRelocObj where
  machine      : Nat
  numSections  : Nat
  sizeOfOptHdr : Nat
  ptrToSymTab  : Nat
  numSymbols   : Nat
  sections     : List CoffSecHdr
  textBytes    : List UInt8
  sym          : CoffSymEntry
  strtabBytes  : Nat
  totalSize    : Nat
  deriving Repr, DecidableEq

/-- Pure formal model of `emit_coff_obj` from `zed/selfhost/zedc_full/target_emit_pe.zed`. -/
def emitCoffObj (machine : Nat) (code : List UInt8) (symName : String) : CoffRelocObj :=
  let nm := effectiveSymName symName
  let nmLen := nm.utf8ByteSize
  let isShort := nmLen ≤ coffShortMax
  let rawPtr := if code.length > 0 then coffHdrAndSec else 0
  let symOff := alignUp (coffHdrAndSec + code.length) 4
  let strBytes := if isShort then 4 else 4 + nmLen + 1
  let totalSize := symOff + coffSymEntSz + strBytes
  { machine := machine
  , numSections := 1
  , sizeOfOptHdr := 0
  , ptrToSymTab := symOff
  , numSymbols := 1
  , sections := [{ name := ".text", sizeOfRawData := code.length, ptrToRawData := rawPtr }]
  , textBytes := code
  , sym :=
      { isShortName := isShort
      , strTabOffset := if isShort then 0 else 4
      , sectionNum := 1
      , symType := coffSymTypeFn
      , storageClass := coffSymExternal
      }
  , strtabBytes := strBytes
  , totalSize := totalSize
  }

/-- Fail-closed Windows COFF `.obj` auditor mirroring `audit_coff_obj`. -/
def auditCoffObj (obj : CoffRelocObj) (wantMachine : Nat) : Except String Unit :=
  if obj.totalSize < coffHdrSz || obj.machine ≠ wantMachine || obj.sizeOfOptHdr ≠ 0 then
    .error "invalid Windows COFF .obj header (machine mismatch or non-zero OptionalHeader)"
  else if obj.numSections == 0 || obj.sections.length ≠ obj.numSections ||
      coffHdrSz + obj.numSections * coffSecHdrSz > obj.totalSize then
    .error "Windows COFF .obj section header table out of bounds"
  else if obj.numSymbols == 0 || obj.ptrToSymTab < coffHdrSz ||
      obj.ptrToSymTab + obj.numSymbols * coffSymEntSz + 4 > obj.totalSize then
    .error "Windows COFF .obj symbol table out of bounds"
  else if obj.strtabBytes < 4 then
    .error "Windows COFF .obj string table smaller than 4-byte size header"
  else if !obj.sections.all (fun s => s.sizeOfRawData == 0 || s.ptrToRawData + s.sizeOfRawData ≤ obj.totalSize) then
    .error "Windows COFF .obj section out of file bounds"
  else
    .ok ()

/-- **Theorem 10 (`coff_obj_tables_nonempty_and_zero_opt_hdr`)**:
    Every emitted Windows COFF `.obj` has `SizeOfOptionalHeader = 0`, `NumberOfSections = 1`,
    `NumberOfSymbols = 1`, a non-empty COFF string table (`strtabBytes >= 4`), 4-byte-aligned
    `ptrToSymTab`, and preserves `code` verbatim. -/
theorem coff_obj_tables_nonempty_and_zero_opt_hdr
    (machine : Nat) (code : List UInt8) (symName : String) :
    let obj := emitCoffObj machine code symName
    obj.sizeOfOptHdr = 0 ∧
    obj.numSections = 1 ∧
    obj.sections.length = 1 ∧
    obj.numSymbols = 1 ∧
    obj.strtabBytes ≥ 4 ∧
    4 ∣ obj.ptrToSymTab ∧
    obj.textBytes = code := by
  dsimp [emitCoffObj, coffHdrAndSec]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · split <;> omega
  · exact alignUp_dvd (60 + code.length) 4 (by decide)

/-- **Theorem 11 (`coff_obj_audit_sound`)**:
    Every emitted Windows COFF `.obj` passes the fail-closed `auditCoffObj` validator. -/
theorem coff_obj_audit_sound (machine : Nat) (code : List UInt8) (symName : String) :
    auditCoffObj (emitCoffObj machine code symName) machine = .ok () := by
  have hsymGe : 60 + code.length ≤ alignUp (60 + code.length) 4 :=
    alignUp_ge (60 + code.length) 4 (by decide)
  by_cases hshort : (effectiveSymName symName).utf8ByteSize ≤ coffShortMax
  · have hc1 : ¬ (alignUp (60 + code.length) 4 + 18 + 4 < 20) := by omega
    have hc2 : ¬ (60 > alignUp (60 + code.length) 4 + 18 + 4) := by omega
    have hc3 : ¬ (alignUp (60 + code.length) 4 < 20) := by omega
    have hc4 : (if code.length > 0 then 60 else 0) + code.length ≤ alignUp (60 + code.length) 4 + 18 + 4 := by
      split <;> omega
    unfold auditCoffObj
    simp [emitCoffObj, coffHdrSz, coffSecHdrSz, coffHdrAndSec, coffSymEntSz, hshort,
          hc1, hc2, hc3, hc4]
  · have hc1 : ¬ (alignUp (60 + code.length) 4 + 18 + (4 + (effectiveSymName symName).utf8ByteSize + 1) < 20) := by omega
    have hc2 : ¬ (60 > alignUp (60 + code.length) 4 + 18 + (4 + (effectiveSymName symName).utf8ByteSize + 1)) := by omega
    have hc3 : ¬ (alignUp (60 + code.length) 4 < 20) := by omega
    have hc4 : ¬ (alignUp (60 + code.length) 4 + 18 + 4 >
        alignUp (60 + code.length) 4 + 18 + (4 + (effectiveSymName symName).utf8ByteSize + 1)) := by omega
    have hc5 : ¬ (4 + (effectiveSymName symName).utf8ByteSize + 1 < 4) := by omega
    have hc6 : (if code.length > 0 then 60 else 0) + code.length ≤
        alignUp (60 + code.length) 4 + 18 + (4 + (effectiveSymName symName).utf8ByteSize + 1) := by
      split <;> omega
    unfold auditCoffObj
    simp [emitCoffObj, coffHdrSz, coffSecHdrSz, coffHdrAndSec, coffSymEntSz, hshort,
          hc1, hc2, hc3, hc4, hc5, hc6]

/-! ============================================================================
    Part 4: B1 — Actual `.text`/`.rodata`/`.data` Linking Preservation
    ============================================================================ -/

/-- Native section identifier mirroring `UI_SEC`. -/
inductive NativeSectionId where
  | secText
  | secRodata
  | secData
  | secUnknown (raw : Nat)
  deriving Repr, DecidableEq

/-- Relocation attached to `.text` mirroring `NativeSectionReloc` in `target_dispatch_link.zed`. -/
structure NativeSectionReloc where
  off       : Nat
  kind      : Nat
  targetSec : NativeSectionId
  addend    : Int
  deriving Repr, DecidableEq

/-- Full native linking payload mirroring `NativeLinkImage`. -/
structure NativeLinkImage where
  code      : List UInt8
  rodata    : List UInt8
  data      : List UInt8
  relocs    : List NativeSectionReloc
  entryName : String
  deriving Repr, DecidableEq

/-- One section atom inside a linker `UnitImage`. -/
structure UnitAtom where
  name    : String
  sect    : NativeSectionId
  payload : List UInt8
  isRoot  : Bool
  deriving Repr, DecidableEq

/-- Resolved relocation inside a linker `UnitImage`. -/
structure UnitReloc where
  srcAtom    : Nat
  off        : Nat
  kind       : Nat
  targetAtom : Nat
  addend     : Int
  deriving Repr, DecidableEq

/-- Linker `UnitImage` mirroring `zed/backend/link/unit_image.zed`. -/
structure UnitImage where
  target : FullTarget
  atoms  : List UnitAtom
  relocs : List UnitReloc
  entry  : Nat
  deriving Repr, DecidableEq

/-- Deterministic `_start` / hosted entry trampoline stub bytes per native target. -/
def targetEntryStub : FullTarget → List UInt8
  | .x64LinuxElf     => [232, 0, 0, 0, 0, 137, 199, 184, 231, 0, 0, 0, 15, 5]
  | .arm64LinuxElf   => [0, 0, 0, 148, 200, 11, 128, 210, 1, 0, 0, 212]
  | .x64MacosMacho   => [85, 72, 137, 229, 232, 0, 0, 0, 0, 137, 199, 232, 0, 0, 0, 0, 93, 195]
  | .arm64MacosMacho => [253, 123, 191, 169, 253, 3, 0, 145, 0, 0, 0, 148, 0, 0, 0, 148, 253, 123, 193, 168, 192, 3, 95, 214]
  | .x64WindowsPe    => [85, 72, 137, 229, 72, 131, 236, 32, 232, 0, 0, 0, 0, 137, 193, 232, 0, 0, 0, 0, 204]
  | _                => [253, 123, 191, 169, 253, 3, 0, 145, 0, 0, 0, 148, 0, 0, 0, 148, 253, 123, 193, 168, 192, 3, 95, 214]

/-- Validates and lowers a list of `NativeSectionReloc` against the constructed `roIdx` and `dataIdx`. -/
def attachSectionRelocs
    (hasRodata : Bool) (roIdx : Nat)
    (hasData : Bool) (dataIdx : Nat)
    (relocs : List NativeSectionReloc) : Except String (List UnitReloc) :=
  match relocs with
  | [] => .ok []
  | r :: rs =>
      let targetAtom? : Option Nat :=
        match r.targetSec with
        | .secText       => some 1
        | .secRodata     => if hasRodata then some roIdx else none
        | .secData       => if hasData then some dataIdx else none
        | .secUnknown _  => none
      match targetAtom? with
      | none => .error "relocation targets unknown or empty section"
      | some tgt =>
          match attachSectionRelocs hasRodata roIdx hasData dataIdx rs with
          | .error e => .error e
          | .ok rest => .ok ({ srcAtom := 1, off := r.off, kind := r.kind, targetAtom := tgt, addend := r.addend } :: rest)

/-- Pure formal model of `build_native_unit_with_sections` from `target_dispatch_link.zed`. -/
def buildNativeUnitWithSections (t : FullTarget) (img : NativeLinkImage) : Except String UnitImage :=
  let stubAtom : UnitAtom := { name := "_start", sect := .secText, payload := targetEntryStub t, isRoot := true }
  let codeAtom : UnitAtom := { name := effectiveSymName img.entryName, sect := .secText, payload := img.code, isRoot := true }
  let baseAtoms : List UnitAtom := [stubAtom, codeAtom]
  let roIdx := baseAtoms.length
  let hasRo := !img.rodata.isEmpty
  let atoms1 := if hasRo then baseAtoms ++ [{ name := ".rodata", sect := .secRodata, payload := img.rodata, isRoot := true }] else baseAtoms
  let dataIdx := atoms1.length
  let hasData := !img.data.isEmpty
  let atoms2 := if hasData then atoms1 ++ [{ name := ".data", sect := .secData, payload := img.data, isRoot := true }] else atoms1
  match attachSectionRelocs hasRo roIdx hasData dataIdx img.relocs with
  | .error e => .error e
  | .ok rels =>
      let entryCall : UnitReloc := { srcAtom := 0, off := 0, kind := 0, targetAtom := 1, addend := 0 }
      .ok { target := t, atoms := atoms2, relocs := entryCall :: rels, entry := 0 }

/-- Structural character-list prefix check (100% kernel-reducible). -/
def isPrefixOfChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, s :: ss => p == s && isPrefixOfChars ps ss

/-- Returns `true` iff a section header name is a forbidden DWARF `.debug_*` or `.zdebug_*` section. -/
def isDwarfSectionName (nm : String) : Bool :=
  let cs := nm.toList
  isPrefixOfChars ['.', 'd', 'e', 'b', 'u', 'g', '_'] cs ||
  isPrefixOfChars ['.', 'z', 'd', 'e', 'b', 'u', 'g', '_'] cs

/-- Formal model of a linked standalone native executable produced by `link_native_image`. -/
structure LinkedExecutable where
  target        : FullTarget
  entryStub     : List UInt8
  textPayload   : List UInt8
  rodataPayload : List UInt8
  dataPayload   : List UInt8
  relocs        : List UnitReloc
  sectionNames  : List String
  deriving Repr, DecidableEq

/-- Checks strip hygiene strictly on section header names (never false-positiving on `.rodata` bytes). -/
def verifyStripHygiene (sectionNames : List String) (strip : Bool) : Except String Unit :=
  if strip && sectionNames.any isDwarfSectionName then
    .error "strip hygiene failure: forbidden DWARF section"
  else
    .ok ()

/-- Pure formal model of `link_native_image` from `zed/selfhost/zedc_full/target_dispatch_link.zed`. -/
def linkNativeImage (t : FullTarget) (img : NativeLinkImage) (strip : Bool) :
    Except TargetDispatchError LinkedExecutable :=
  if !isNativeLinkableTarget t then
    .error (.unsupportedCombination (targetSlug t) "native-link-image")
  else if img.code.isEmpty then
    .error (.linkFailed "native link image has empty `.text` entry payload")
  else
    match buildNativeUnitWithSections t img with
    | .error m => .error (.linkFailed m)
    | .ok unit =>
        let secNames :=
          [".text"] ++
          (if img.rodata.isEmpty then [] else [".rodata"]) ++
          (if img.data.isEmpty then [] else [".data"]) ++
          [".shstrtab"]
        match verifyStripHygiene secNames strip with
        | .error m => .error (.linkFailed m)
        | .ok () =>
            .ok
              { target := t
              , entryStub := targetEntryStub t
              , textPayload := img.code
              , rodataPayload := img.rodata
              , dataPayload := img.data
              , relocs := unit.relocs
              , sectionNames := secNames
              }

/-- **Theorem 12 (`build_unit_preserves_text_and_rodata`)**:
    Whenever `buildNativeUnitWithSections t img = .ok u`, atom 1 holds `img.code` verbatim, and
    whenever `img.rodata ≠ []`, atom 2 holds `.rodata` with `img.rodata` verbatim. -/
theorem build_unit_preserves_text_and_rodata
    (t : FullTarget) (img : NativeLinkImage) (u : UnitImage)
    (hok : buildNativeUnitWithSections t img = .ok u) :
    (u.atoms[1]?.map (fun a => (a.sect, a.payload))) = some (.secText, img.code) ∧
    (img.rodata ≠ [] →
      (u.atoms[2]?.map (fun a => (a.sect, a.payload))) = some (.secRodata, img.rodata)) := by
  cases img with
  | mk code rodata data relocs entryName =>
    cases rodata with
    | nil =>
      cases data with
      | nil =>
        unfold buildNativeUnitWithSections at hok
        dsimp at hok
        cases hrel : attachSectionRelocs false 2 false 2 relocs with
        | error e => simp [hrel] at hok
        | ok rels =>
          simp [hrel] at hok
          subst hok
          simp
      | cons d ds =>
        unfold buildNativeUnitWithSections at hok
        dsimp at hok
        cases hrel : attachSectionRelocs false 2 true 2 relocs with
        | error e => simp [hrel] at hok
        | ok rels =>
          simp [hrel] at hok
          subst hok
          simp
    | cons r rs =>
      cases data with
      | nil =>
        unfold buildNativeUnitWithSections at hok
        dsimp at hok
        cases hrel : attachSectionRelocs true 2 false 3 relocs with
        | error e => simp [hrel] at hok
        | ok rels =>
          simp [hrel] at hok
          subst hok
          simp
      | cons d ds =>
        unfold buildNativeUnitWithSections at hok
        dsimp at hok
        cases hrel : attachSectionRelocs true 2 true 3 relocs with
        | error e => simp [hrel] at hok
        | ok rels =>
          simp [hrel] at hok
          subst hok
          simp

/-- Helper: if `attachSectionRelocs` succeeds, every input relocation targets a valid present section. -/
theorem attachSectionRelocs_targets_valid
    (hasRo : Bool) (roIdx : Nat) (hasData : Bool) (dataIdx : Nat)
    (relocs : List NativeSectionReloc) (out : List UnitReloc)
    (hok : attachSectionRelocs hasRo roIdx hasData dataIdx relocs = .ok out) :
    ∀ r ∈ relocs,
      r.targetSec = .secText ∨
      (r.targetSec = .secRodata ∧ hasRo = true) ∨
      (r.targetSec = .secData ∧ hasData = true) := by
  induction relocs generalizing out with
  | nil =>
    intro r hr
    cases hr
  | cons r rs ih =>
    unfold attachSectionRelocs at hok
    cases hsec : r.targetSec with
    | secText =>
      simp [hsec] at hok
      cases hrest : attachSectionRelocs hasRo roIdx hasData dataIdx rs with
      | error e => simp [hrest] at hok
      | ok rest =>
        simp [hrest] at hok
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact Or.inl hsec
        · exact ih rest hrest x hmem
    | secRodata =>
      cases hasRo with
      | false => simp [hsec] at hok
      | true =>
        simp [hsec] at hok
        cases hrest : attachSectionRelocs true roIdx hasData dataIdx rs with
        | error e => simp [hrest] at hok
        | ok rest =>
          simp [hrest] at hok
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact Or.inr (Or.inl ⟨hsec, rfl⟩)
          · exact ih rest hrest x hmem
    | secData =>
      cases hasData with
      | false => simp [hsec] at hok
      | true =>
        simp [hsec] at hok
        cases hrest : attachSectionRelocs hasRo roIdx true dataIdx rs with
        | error e => simp [hrest] at hok
        | ok rest =>
          simp [hrest] at hok
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact Or.inr (Or.inr ⟨hsec, rfl⟩)
          · exact ih rest hrest x hmem
    | secUnknown k =>
      simp [hsec] at hok

/-- **Theorem 13 (`build_unit_relocs_valid_targets`)**:
    Whenever `buildNativeUnitWithSections t img = .ok u`, every relocation in `img.relocs` targets
    `.text`, a non-empty `.rodata`, or a non-empty `.data` (never an unknown or absent section). -/
theorem build_unit_relocs_valid_targets
    (t : FullTarget) (img : NativeLinkImage) (u : UnitImage)
    (hok : buildNativeUnitWithSections t img = .ok u) :
    ∀ r ∈ img.relocs,
      r.targetSec = .secText ∨
      (r.targetSec = .secRodata ∧ img.rodata ≠ []) ∨
      (r.targetSec = .secData ∧ img.data ≠ []) := by
  cases img with
  | mk code rodata data relocs entryName =>
    cases rodata with
    | nil =>
      cases data with
      | nil =>
        unfold buildNativeUnitWithSections at hok
        dsimp at hok
        cases hrel : attachSectionRelocs false 2 false 2 relocs with
        | error e => simp [hrel] at hok
        | ok rels =>
          have hval := attachSectionRelocs_targets_valid false 2 false 2 relocs rels hrel
          intro r hr
          rcases hval r hr with h1 | ⟨_, hro⟩ | ⟨_, hda⟩
          · exact Or.inl h1
          · cases hro
          · cases hda
      | cons d ds =>
        unfold buildNativeUnitWithSections at hok
        dsimp at hok
        cases hrel : attachSectionRelocs false 2 true 2 relocs with
        | error e => simp [hrel] at hok
        | ok rels =>
          have hval := attachSectionRelocs_targets_valid false 2 true 2 relocs rels hrel
          intro r hr
          rcases hval r hr with h1 | ⟨_, hro⟩ | ⟨h3, _⟩
          · exact Or.inl h1
          · cases hro
          · exact Or.inr (Or.inr ⟨h3, List.cons_ne_nil d ds⟩)
    | cons b bs =>
      cases data with
      | nil =>
        unfold buildNativeUnitWithSections at hok
        dsimp at hok
        cases hrel : attachSectionRelocs true 2 false 3 relocs with
        | error e => simp [hrel] at hok
        | ok rels =>
          have hval := attachSectionRelocs_targets_valid true 2 false 3 relocs rels hrel
          intro r hr
          rcases hval r hr with h1 | ⟨h2, _⟩ | ⟨_, hda⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨h2, List.cons_ne_nil b bs⟩)
          · cases hda
      | cons d ds =>
        unfold buildNativeUnitWithSections at hok
        dsimp at hok
        cases hrel : attachSectionRelocs true 2 true 3 relocs with
        | error e => simp [hrel] at hok
        | ok rels =>
          have hval := attachSectionRelocs_targets_valid true 2 true 3 relocs rels hrel
          intro r hr
          rcases hval r hr with h1 | ⟨h2, _⟩ | ⟨h3, _⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨h2, List.cons_ne_nil b bs⟩)
          · exact Or.inr (Or.inr ⟨h3, List.cons_ne_nil d ds⟩)

/-- **Theorem 14 (`link_native_image_rejects_empty_code`)**:
    `linkNativeImage` fails closed with `.linkFailed` whenever `img.code = []` on any native
    linkable target (never silently synthesizing an exit-code stub). -/
theorem link_native_image_rejects_empty_code
    (t : FullTarget) (img : NativeLinkImage) (strip : Bool)
    (hnat : isNativeLinkableTarget t = true)
    (hempty : img.code = []) :
    linkNativeImage t img strip =
      .error (.linkFailed "native link image has empty `.text` entry payload") := by
  simp [linkNativeImage, hnat, hempty]

/-- **Theorem 15 (`link_native_image_preserves_text_rodata_data`)**:
    Every successful `linkNativeImage` preserves `code` (non-empty), `rodata`, and `data` verbatim. -/
theorem link_native_image_preserves_text_rodata_data
    (t : FullTarget) (img : NativeLinkImage) (strip : Bool) (exe : LinkedExecutable)
    (hok : linkNativeImage t img strip = .ok exe) :
    exe.textPayload = img.code ∧
    exe.rodataPayload = img.rodata ∧
    exe.dataPayload = img.data ∧
    exe.textPayload ≠ [] := by
  unfold linkNativeImage at hok
  cases hnat : isNativeLinkableTarget t with
  | false => simp [hnat] at hok
  | true =>
    cases hcode : img.code with
    | nil => simp [hnat, hcode] at hok
    | cons c cs =>
      simp only [hnat, hcode, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons] at hok
      cases hbu : buildNativeUnitWithSections t img with
      | error e => simp [hbu] at hok
      | ok u =>
        simp only [hbu] at hok
        split at hok
        · cases hok
        · simp only [Except.ok.injEq] at hok
          subst hok
          exact ⟨rfl, rfl, rfl, List.cons_ne_nil c cs⟩

/-- **Theorem 16 (`distinct_code_yields_distinct_linked_text`)**:
    Two programs with distinct `.text` payloads ALWAYS link to distinct `.text` payloads in the
    emitted executables (Codex B1 anti-stub injectivity). -/
theorem distinct_code_yields_distinct_linked_text
    (t : FullTarget) (img1 img2 : NativeLinkImage) (strip : Bool)
    (exe1 exe2 : LinkedExecutable)
    (h1 : linkNativeImage t img1 strip = .ok exe1)
    (h2 : linkNativeImage t img2 strip = .ok exe2)
    (hne : img1.code ≠ img2.code) :
    exe1.textPayload ≠ exe2.textPayload := by
  have ⟨ht1, _, _, _⟩ := link_native_image_preserves_text_rodata_data t img1 strip exe1 h1
  have ⟨ht2, _, _, _⟩ := link_native_image_preserves_text_rodata_data t img2 strip exe2 h2
  rw [ht1, ht2]
  exact hne

/-- **Theorem 17 (`linked_text_matches_reloc_obj_text`)**:
    For any successfully linked executable `exe`, its `.text` payload equals the `.text` payload
    of the corresponding relocatable ELF64 `.o`, Mach-O 64 `.o`, and COFF `.obj` byte-for-byte. -/
theorem linked_text_matches_reloc_obj_text
    (t : FullTarget) (img : NativeLinkImage) (strip : Bool) (exe : LinkedExecutable)
    (em cpu mach : Nat)
    (hok : linkNativeImage t img strip = .ok exe) :
    exe.textPayload = (emitRelocElf64Obj em img.code img.entryName).textBytes ∧
    exe.textPayload = (emitMachO64Obj cpu img.code img.entryName).textBytes ∧
    exe.textPayload = (emitCoffObj mach img.code img.entryName).textBytes := by
  have ⟨ht, _, _, _⟩ := link_native_image_preserves_text_rodata_data t img strip exe hok
  simp [ht, emitRelocElf64Obj, emitMachO64Obj, emitCoffObj]

/-- **Theorem 18 (`rodata_debug_literal_passes_strip_hygiene`)**:
    A valid native image whose `.rodata` bytes literally encode `".debug_info"` passes
    `linkNativeImage` with `strip = true` and preserves those `.rodata` bytes intact. -/
theorem rodata_debug_literal_passes_strip_hygiene
    (t : FullTarget) (hnat : isNativeLinkableTarget t = true) :
    let dbgRo : List UInt8 := [46, 100, 101, 98, 117, 103, 95, 105, 110, 102, 111]
    let img : NativeLinkImage :=
      { code := [184, 42, 0, 0, 0, 195]
      , rodata := dbgRo
      , data := []
      , relocs := [{ off := 1, kind := 2, targetSec := .secRodata, addend := -4 }]
      , entryName := "main"
      }
    ∃ exe, linkNativeImage t img true = .ok exe ∧ exe.rodataPayload = dbgRo := by
  intro dbgRo img
  have hno : [".text", ".rodata", ".shstrtab"].any isDwarfSectionName = false := by decide
  have hhy : verifyStripHygiene [".text", ".rodata", ".shstrtab"] true = .ok () := by
    simp [verifyStripHygiene, hno]
  refine ⟨{ target := t
          , entryStub := targetEntryStub t
          , textPayload := img.code
          , rodataPayload := dbgRo
          , dataPayload := []
          , relocs :=
              [ { srcAtom := 0, off := 0, kind := 0, targetAtom := 1, addend := 0 }
              , { srcAtom := 1, off := 1, kind := 2, targetAtom := 2, addend := -4 }
              ]
          , sectionNames := [".text", ".rodata", ".shstrtab"]
          }, ?_, rfl⟩
  simp [linkNativeImage, hnat, img, dbgRo, buildNativeUnitWithSections, attachSectionRelocs, hhy]

/-! ============================================================================
    Part 5: B1/B2 — Fail-Closed Output-Kind Rejection & Master Composition
    ============================================================================ -/

/-- Unified artifact emission outcome for `(FullTarget, ArtifactKind)`. -/
inductive EmittedArtifact where
  | elf64Obj    (obj : Elf64RelocObj)
  | macho64Obj  (obj : MachO64Obj)
  | coffObj     (obj : CoffRelocObj)
  | linkedExec  (exe : LinkedExecutable)
  | specialized (target : FullTarget) (kind : ArtifactKind)
  deriving Repr, DecidableEq

/-- Unified fail-closed dispatcher mirroring `emit_target_artifact` in `target_dispatch.zed`.
    Validates `(target, kind)` BEFORE any lowering, object packaging, or linking. -/
def emitTargetArtifact
    (t : FullTarget) (k : ArtifactKind) (img : NativeLinkImage) (strip : Bool) :
    Except TargetDispatchError EmittedArtifact :=
  match validateTargetArtifactCombo t k with
  | .error e => .error e
  | .ok () =>
      match k with
      | .linkedExecutable =>
          match linkNativeImage t img strip with
          | .error e => .error e
          | .ok exe  => .ok (.linkedExec exe)
      | .objectBytes =>
          if img.code.isEmpty then
            .error (.lowerFailed "encoder produced empty machine code")
          else
            match t with
            | .x64LinuxElf =>
                let obj := emitRelocElf64Obj emX86_64 img.code img.entryName
                match auditElf64Obj obj emX86_64 with
                | .error m => .error (.verifyFailed m)
                | .ok ()   => .ok (.elf64Obj obj)
            | .arm64LinuxElf =>
                let obj := emitRelocElf64Obj emAarch64 img.code img.entryName
                match auditElf64Obj obj emAarch64 with
                | .error m => .error (.verifyFailed m)
                | .ok ()   => .ok (.elf64Obj obj)
            | .x64MacosMacho =>
                let obj := emitMachO64Obj machoCpuX64 img.code img.entryName
                match auditMachO64Obj obj machoCpuX64 with
                | .error m => .error (.verifyFailed m)
                | .ok ()   => .ok (.macho64Obj obj)
            | .arm64MacosMacho =>
                let obj := emitMachO64Obj machoCpuArm64 img.code img.entryName
                match auditMachO64Obj obj machoCpuArm64 with
                | .error m => .error (.verifyFailed m)
                | .ok ()   => .ok (.macho64Obj obj)
            | .x64WindowsPe =>
                let obj := emitCoffObj peMachAmd64 img.code img.entryName
                match auditCoffObj obj peMachAmd64 with
                | .error m => .error (.verifyFailed m)
                | .ok ()   => .ok (.coffObj obj)
            | .arm64WindowsPe =>
                let obj := emitCoffObj peMachArm64 img.code img.entryName
                match auditCoffObj obj peMachArm64 with
                | .error m => .error (.verifyFailed m)
                | .ok ()   => .ok (.coffObj obj)
            | _ => .ok (.specialized t k)
      | _ => .ok (.specialized t k)

/-- **Theorem 19 (`validate_combo_complete_and_fail_closed`)**:
    `validateTargetArtifactCombo t k` succeeds iff `isComboSupported t k = true`, and otherwise
    fails closed with `.unsupportedCombination (targetSlug t) (kindName k)`. -/
theorem validate_combo_complete_and_fail_closed (t : FullTarget) (k : ArtifactKind) :
    (validateTargetArtifactCombo t k = .ok () ↔ isComboSupported t k = true) ∧
    (isComboSupported t k = false →
      validateTargetArtifactCombo t k = .error (.unsupportedCombination (targetSlug t) (kindName k))) := by
  unfold validateTargetArtifactCombo
  cases h : isComboSupported t k with
  | true  => simp
  | false => simp

/-- **Theorem 20 (`unsupported_output_kind_rejected_before_emit`)**:
    Whenever `(t, k)` is unsupported, `emitTargetArtifact` fails closed immediately with
    `.unsupportedCombination` regardless of `img` or `strip`. -/
theorem unsupported_output_kind_rejected_before_emit
    (t : FullTarget) (k : ArtifactKind) (img : NativeLinkImage) (strip : Bool)
    (hunsup : isComboSupported t k = false) :
    emitTargetArtifact t k img strip =
      .error (.unsupportedCombination (targetSlug t) (kindName k)) := by
  simp [emitTargetArtifact, validateTargetArtifactCombo, hunsup]

/-- **Theorem 21 (`non_native_targets_reject_linked_exec`)**:
    GPU, HDL, and MCU targets ALWAYS reject `.linkedExecutable` fail-closed. -/
theorem non_native_targets_reject_linked_exec
    (t : FullTarget) (img : NativeLinkImage) (strip : Bool)
    (ht : t = .gpuCuda ∨ t = .gpuSpirv ∨ t = .hdlSystemVerilog ∨ t = .hdlFirrtl ∨
          t = .mcuCortexM0 ∨ t = .mcuCortexM4NoFpu ∨ t = .mcuRv32imac) :
    emitTargetArtifact t .linkedExecutable img strip =
      .error (.unsupportedCombination (targetSlug t) "linked-executable") := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [emitTargetArtifact, validateTargetArtifactCombo, isComboSupported, targetBackend, kindName]

/-- **Theorem 22 (`wasm_gpu_hdl_reject_object_bytes`)**:
    Wasm, GPU, and HDL targets ALWAYS reject `.objectBytes` fail-closed. -/
theorem wasm_gpu_hdl_reject_object_bytes
    (t : FullTarget) (img : NativeLinkImage) (strip : Bool)
    (ht : t = .wasm32Wasi ∨ t = .wasm32Standalone ∨ t = .gpuCuda ∨ t = .gpuSpirv ∨
          t = .hdlSystemVerilog ∨ t = .hdlFirrtl) :
    emitTargetArtifact t .objectBytes img strip =
      .error (.unsupportedCombination (targetSlug t) "object-bytes") := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [emitTargetArtifact, validateTargetArtifactCombo, isComboSupported, targetBackend, kindName]

/-- **Theorem 23 (`codex_b1_b2_master_soundness`)**:
    End-to-end master composition theorem uniting B2 relocatable object table non-emptiness and
    audit soundness (ELF64, Mach-O 64, Windows COFF), B1 actual `.text`/`.rodata`/`.data` linking
    preservation and empty-code rejection, and fail-closed output-kind rejection. -/
theorem codex_b1_b2_master_soundness
    (t : FullTarget) (img : NativeLinkImage) (strip : Bool) (em cpu mach : Nat) :
    -- (1) B2: All three relocatable object emitters produce non-empty, audited tables
    (auditElf64Obj (emitRelocElf64Obj em img.code img.entryName) em = .ok () ∧
     auditMachO64Obj (emitMachO64Obj cpu img.code img.entryName) cpu = .ok () ∧
     auditCoffObj (emitCoffObj mach img.code img.entryName) mach = .ok ()) ∧
    -- (2) B1: Any linked executable preserves actual .text/.rodata/.data and matches reloc .o .text
    (∀ exe, linkNativeImage t img strip = .ok exe →
      exe.textPayload = img.code ∧
      exe.rodataPayload = img.rodata ∧
      exe.dataPayload = img.data ∧
      exe.textPayload ≠ [] ∧
      exe.textPayload = (emitRelocElf64Obj em img.code img.entryName).textBytes) ∧
    -- (3) B1: Empty .text fails closed on every native linkable target
    (isNativeLinkableTarget t = true → img.code = [] →
      linkNativeImage t img strip =
        .error (.linkFailed "native link image has empty `.text` entry payload")) ∧
    -- (4) B2: Unsupported (target, output-kind) pairs fail closed before emission
    (∀ k, isComboSupported t k = false →
      emitTargetArtifact t k img strip =
        .error (.unsupportedCombination (targetSlug t) (kindName k))) := by
  refine ⟨⟨elf64_reloc_audit_sound em img.code img.entryName,
           macho64_obj_audit_sound cpu img.code img.entryName,
           coff_obj_audit_sound mach img.code img.entryName⟩, ?_, ?_, ?_⟩
  · intro exe hok
    have ⟨ht, hro, hda, hne⟩ := link_native_image_preserves_text_rodata_data t img strip exe hok
    have ⟨hpar, _, _⟩ := linked_text_matches_reloc_obj_text t img strip exe em cpu mach hok
    exact ⟨ht, hro, hda, hne, hpar⟩
  · intro hnat hemp
    exact link_native_image_rejects_empty_code t img strip hnat hemp
  · intro k hunsup
    exact unsupported_output_kind_rejected_before_emit t k img strip hunsup

/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexamples (Bug-Class Impossibility)
    ============================================================================ -/

/-- Buggy magic-only ELF checker that ignores `e_type` and `.symtab` non-emptiness. -/
def buggyElfMagicOnlyAudit (obj : Elf64RelocObj) (wantMachine : Nat) : Except String Unit :=
  if obj.eMachine == wantMachine then .ok () else .error "bad machine"

/-- **Theorem 24 (`neg_ctrl_b2_empty_elf_symtab_rejected`)**:
    A buggy ELF64 `.o` with an empty `.symtab` (pre-B2 stub) is silently accepted by a
    magic-only auditor, whereas `auditElf64Obj` rejects it fail-closed. -/
theorem neg_ctrl_b2_empty_elf_symtab_rejected :
    let badElf : Elf64RelocObj :=
      { emitRelocElf64Obj emX86_64 [195] "main" with symtab := [] }
    buggyElfMagicOnlyAudit badElf emX86_64 = .ok () ∧
    auditElf64Obj badElf emX86_64 = .error "ELF64 relocatable object has empty .symtab" :=
  ⟨rfl, rfl⟩

/-- Buggy magic-only Mach-O checker that ignores `filetype` and `LC_CODE_SIGNATURE`. -/
def buggyMachOMagicOnlyAudit (obj : MachO64Obj) (wantCpu : Nat) : Except String Unit :=
  if obj.magic == machoMagic64 && obj.cpuType == wantCpu then .ok () else .error "bad cpu"

/-- **Theorem 25 (`neg_ctrl_b2_macho_codesig_in_object_rejected`)**:
    A buggy Mach-O 64 object carrying an `LC_CODE_SIGNATURE` command (pre-B2 stub CodeDirectory)
    is accepted by a magic-only auditor, whereas `auditMachO64Obj` rejects it fail-closed. -/
theorem neg_ctrl_b2_macho_codesig_in_object_rejected :
    let good := emitMachO64Obj machoCpuArm64 [192, 3, 95, 214] "main"
    let badMacho : MachO64Obj :=
      { good with
        ncmds := 3
      , sizeofcmds := good.sizeofcmds + 16
      , cmds := good.cmds ++ [.lcCodeSignature 16 0 8]
      , totalSize := good.totalSize + 16
      }
    buggyMachOMagicOnlyAudit badMacho machoCpuArm64 = .ok () ∧
    auditMachO64Obj badMacho machoCpuArm64 =
      .error "Mach-O 64 MH_OBJECT load command invalid or contains forbidden LC_CODE_SIGNATURE" :=
  ⟨rfl, rfl⟩

/-- Buggy machine-only COFF checker that omits `SizeOfOptionalHeader == 0`. -/
def buggyCoffMachineOnlyAudit (obj : CoffRelocObj) (wantMachine : Nat) : Except String Unit :=
  if obj.machine == wantMachine then .ok () else .error "bad machine"

/-- **Theorem 26 (`neg_ctrl_b2_pe32p_as_coff_obj_rejected`)**:
    A PE32+ image (`SizeOfOptionalHeader = 240 ≠ 0`) masquerading as a COFF `.obj` is accepted
    by a machine-only checker, whereas `auditCoffObj` rejects it fail-closed. -/
theorem neg_ctrl_b2_pe32p_as_coff_obj_rejected :
    let peAsObj : CoffRelocObj :=
      { emitCoffObj peMachAmd64 [195] "main" with sizeOfOptHdr := 240 }
    buggyCoffMachineOnlyAudit peAsObj peMachAmd64 = .ok () ∧
    auditCoffObj peAsObj peMachAmd64 =
      .error "invalid Windows COFF .obj header (machine mismatch or non-zero OptionalHeader)" :=
  ⟨rfl, rfl⟩

/-- Buggy linker that silently synthesizes a hardcoded exit-0 stub when `img.code` is empty. -/
def buggyLinkSynthesizesEmptyStub (t : FullTarget) (img : NativeLinkImage) :
    Except TargetDispatchError LinkedExecutable :=
  let stubCode : List UInt8 := if img.code.isEmpty then [184, 0, 0, 0, 0, 195] else img.code
  .ok
    { target := t
    , entryStub := targetEntryStub t
    , textPayload := stubCode
    , rodataPayload := img.rodata
    , dataPayload := img.data
    , relocs := []
    , sectionNames := [".text", ".shstrtab"]
    }

/-- **Theorem 27 (`neg_ctrl_b1_empty_code_stub_synthesis_impossible`)**:
    On an empty `code = []` image, `buggyLinkSynthesizesEmptyStub` silently succeeds with a
    fabricated `[184, 0, 0, 0, 0, 195]` stub, whereas `linkNativeImage` fails closed. -/
theorem neg_ctrl_b1_empty_code_stub_synthesis_impossible :
    let emptyImg : NativeLinkImage :=
      { code := [], rodata := [1], data := [], relocs := [], entryName := "main" }
    (∃ exe, buggyLinkSynthesizesEmptyStub .x64LinuxElf emptyImg = .ok exe ∧
            exe.textPayload = [184, 0, 0, 0, 0, 195]) ∧
    linkNativeImage .x64LinuxElf emptyImg true =
      .error (.linkFailed "native link image has empty `.text` entry payload") :=
  ⟨⟨_, rfl, rfl⟩, rfl⟩

/-- Buggy unit builder that silently drops relocations targeting absent/empty sections. -/
def buggyBuildUnitDropsDanglingRelocs (t : FullTarget) (img : NativeLinkImage) : UnitImage :=
  { target := t
  , atoms :=
      [ { name := "_start", sect := .secText, payload := targetEntryStub t, isRoot := true }
      , { name := effectiveSymName img.entryName, sect := .secText, payload := img.code, isRoot := true }
      ]
  , relocs := [{ srcAtom := 0, off := 0, kind := 0, targetAtom := 1, addend := 0 }]
  , entry := 0
  }

/-- **Theorem 28 (`neg_ctrl_b1_dangling_rodata_reloc_rejected`)**:
    A relocation targeting `.rodata` when `rodata = []` is silently dropped by
    `buggyBuildUnitDropsDanglingRelocs`, whereas `buildNativeUnitWithSections` and
    `linkNativeImage` both fail closed. -/
theorem neg_ctrl_b1_dangling_rodata_reloc_rejected :
    let badImg : NativeLinkImage :=
      { code := [72, 141, 5, 0, 0, 0, 0, 195]
      , rodata := []
      , data := []
      , relocs := [{ off := 3, kind := 2, targetSec := .secRodata, addend := -4 }]
      , entryName := "main"
      }
    (buggyBuildUnitDropsDanglingRelocs .x64LinuxElf badImg).atoms.length = 2 ∧
    buildNativeUnitWithSections .x64LinuxElf badImg =
      .error "relocation targets unknown or empty section" ∧
    linkNativeImage .x64LinuxElf badImg true =
      .error (.linkFailed "relocation targets unknown or empty section") :=
  ⟨rfl, rfl, rfl⟩

/-- Buggy dispatcher that skips `validateTargetArtifactCombo` and falls through to `.specialized`. -/
def buggyEmitWithoutKindCheck (t : FullTarget) (k : ArtifactKind) :
    Except TargetDispatchError EmittedArtifact :=
  .ok (.specialized t k)

/-- **Theorem 29 (`neg_ctrl_b2_unvalidated_output_kind_fallthrough_rejected`)**:
    Omitting output-kind validation silently accepts `(gpuCuda, linkedExecutable)` and
    `(x64LinuxElf, wasmBinary)`, whereas `emitTargetArtifact` rejects both fail-closed. -/
theorem neg_ctrl_b2_unvalidated_output_kind_fallthrough_rejected :
    let img : NativeLinkImage :=
      { code := [195], rodata := [], data := [], relocs := [], entryName := "main" }
    buggyEmitWithoutKindCheck .gpuCuda .linkedExecutable = .ok (.specialized .gpuCuda .linkedExecutable) ∧
    emitTargetArtifact .gpuCuda .linkedExecutable img true =
      .error (.unsupportedCombination "gpu-cuda" "linked-executable") ∧
    buggyEmitWithoutKindCheck .x64LinuxElf .wasmBinary = .ok (.specialized .x64LinuxElf .wasmBinary) ∧
    emitTargetArtifact .x64LinuxElf .wasmBinary img true =
      .error (.unsupportedCombination "x86_64-linux" "wasm-binary") :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    Part 7: Zero-Trust Kernel Trust-Base Audit (`#print axioms` on EVERY Theorem)
    ============================================================================ -/

#print axioms alignUp_ge
#print axioms alignUp_dvd
#print axioms alignUp_eq_add_padTo
#print axioms elf64_reloc_tables_nonempty
#print axioms elf64_reloc_layout_aligned_and_disjoint
#print axioms elf64_reloc_text_preserved
#print axioms elf64_reloc_audit_sound
#print axioms macho64_obj_tables_nonempty_and_no_codesig
#print axioms macho64_obj_audit_sound
#print axioms coff_obj_tables_nonempty_and_zero_opt_hdr
#print axioms coff_obj_audit_sound
#print axioms build_unit_preserves_text_and_rodata
#print axioms build_unit_relocs_valid_targets
#print axioms link_native_image_rejects_empty_code
#print axioms link_native_image_preserves_text_rodata_data
#print axioms distinct_code_yields_distinct_linked_text
#print axioms linked_text_matches_reloc_obj_text
#print axioms rodata_debug_literal_passes_strip_hygiene
#print axioms validate_combo_complete_and_fail_closed
#print axioms unsupported_output_kind_rejected_before_emit
#print axioms non_native_targets_reject_linked_exec
#print axioms wasm_gpu_hdl_reject_object_bytes
#print axioms codex_b1_b2_master_soundness
#print axioms neg_ctrl_b2_empty_elf_symtab_rejected
#print axioms neg_ctrl_b2_macho_codesig_in_object_rejected
#print axioms neg_ctrl_b2_pe32p_as_coff_obj_rejected
#print axioms neg_ctrl_b1_empty_code_stub_synthesis_impossible
#print axioms neg_ctrl_b1_dangling_rodata_reloc_rejected
#print axioms neg_ctrl_b2_unvalidated_output_kind_fallthrough_rejected

end ZedVerify.CodexB1B2CrossObjRelocSound
