/-
  Wave 100 — Autonomous Zero-Trust Lean 4.36 Formal Soundness Proof
  Repository: ZedPL/zedc (v0.9.1)
  Module: verify/lean/zabi_elf_macho_pe_vis_proof.lean

  Formalizes Cross-OS Symbol Visibility Equivalence across ELF (`STV_HIDDEN`),
  Mach-O (`private_extern` / `N_PEXT`), and PE/COFF (non-exported / absent from
  `.edata`), proving that the exported C symbol set and dynamic lookup semantics
  are identical on all 3 operating systems:
    1. Source-level ZedPL v0.9.1 ZABI v1 symbol model (`privateInternal`,
       `zedNative`, `zedRuntime`, `exportC`) and definition status (`defined`,
       `externImport`).
    2. Three distinct native object-format models and lowerings:
       - ELF (`STB_LOCAL`/`STB_GLOBAL`/`STB_WEAK`, `STV_DEFAULT`/`STV_HIDDEN`/...)
       - Mach-O (`N_UNDF`/`N_SECT`, `localSym`/`externSym`/`privateExternSym`)
       - PE/COFF (`IMAGE_SYM_CLASS_STATIC`/`IMAGE_SYM_CLASS_EXTERNAL`,
         `dllExported`/`nonExported`)
    3. Exact per-OS export characterization (`elf_exported_iff_exportC`,
       `macho_exported_iff_exportC`, `pe_exported_iff_exportC`) and pointwise
       cross-OS visibility equivalence (`per_symbol_cross_os_visibility_equiv`).
    4. Module-level exported C symbol list and set identity across all 3 OSes
       (`cross_os_exported_c_symbol_list_identical`,
       `cross_os_exported_c_symbol_set_identical`).
    5. Exact hiding of `zedNative` symbols via `STV_HIDDEN` (ELF),
       `private_extern` (Mach-O), and `nonExported` (PE), and exclusion of all
       non-`exportC` symbols on every OS.
    6. Cross-OS `dlsym` / `GetProcAddress` address-resolution equivalence
       (`cross_os_dlsym_address_equivalence`) and ZABI v1 manifest bootstrap
       anchor equivalence (`cross_os_manifest_anchor_equivalence`).
    7. Multi-object link-time visibility-merge preservation across ELF, Mach-O,
       and PE (`cross_os_link_merge_preserves_exports`) plus Mach-O leading-`_`
       C ABI prefix normalization (`macho_underscore_abi_roundtrip`).
    8. Positive concrete witness and fail-closed negative controls proving that
       breaking hiding on any single OS (ELF `STV_DEFAULT` leak, Mach-O missing
       `private_extern`, or PE spurious `dllExported`) breaks cross-OS
       exported C symbol set equivalence.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/zabi_elf_macho_pe_vis_proof.lean
-/

namespace ZedVerify.ZabiElfMachoPeVis

/-! ## Section 1: Source-Level ZedPL v0.9.1 ZABI v1 Symbol Model -/

/-- Source-level export classification on a ZedPL v0.9.1 declaration. -/
inductive ExportKind where
  | privateInternal
  | zedNative
  | zedRuntime
  | exportC (cName : String)
  deriving DecidableEq, Repr

/-- Whether a declaration is defined in the current library or imported externally. -/
inductive DefStatus where
  | defined
  | externImport
  deriving DecidableEq, Repr

/-- Source-level declaration entering the ZABI v1 object-format backend. -/
structure ZedSymbol where
  zedName    : String
  exportKind : ExportKind
  status     : DefStatus
  addr       : Nat
  deriving DecidableEq, Repr

/-- Canonical C-visible bootstrap anchor for the ZABI v1 manifest table. -/
def zabiManifestAnchorName : String := "__zed_zabi_v1_manifest"

/-- Canonical predicate: a declaration is defined and explicitly annotated `@export("c")`. -/
def isExportedC (s : ZedSymbol) : Bool :=
  match s.status, s.exportKind with
  | .defined, .exportC _ => true
  | _, _ => false

/-- Propositional characterization of `isExportedC`. -/
def IsExportedC (s : ZedSymbol) : Prop :=
  s.status = .defined ∧ ∃ cName, s.exportKind = .exportC cName

theorem isExportedC_iff (s : ZedSymbol) :
    isExportedC s = true ↔ IsExportedC s := by
  cases hSt : s.status <;> cases hEk : s.exportKind <;>
    simp [isExportedC, IsExportedC, hSt, hEk]

/-- Canonical C symbol name for an exported C declaration (or `none` otherwise). -/
def canonicalCName (s : ZedSymbol) : Option String :=
  match s.status, s.exportKind with
  | .defined, .exportC cName => some cName
  | _, _ => none

/-- Canonical list of C-exported symbol names for a Zed module. -/
def canonicalCExports : List ZedSymbol → List String
  | [] => []
  | s :: rest =>
      match canonicalCName s with
      | some cName => cName :: canonicalCExports rest
      | none       => canonicalCExports rest

/-- Canonical C `dlsym`/`GetProcAddress` address lookup on a Zed module. -/
def canonicalCLookupAddr (q : String) : List ZedSymbol → Option Nat
  | [] => none
  | s :: rest =>
      match canonicalCName s with
      | some cName => if cName == q then some s.addr else canonicalCLookupAddr q rest
      | none       => canonicalCLookupAddr q rest

/-! ## Section 2: Native ELF Object Model (`STV_HIDDEN`) -/

/-- ELF symbol binding (`ELF64_ST_BIND`). -/
inductive ElfBinding where
  | STB_LOCAL
  | STB_GLOBAL
  | STB_WEAK
  deriving DecidableEq, Repr

/-- ELF symbol visibility (`ELF64_ST_VISIBILITY`). -/
inductive ElfVisibility where
  | STV_DEFAULT
  | STV_INTERNAL
  | STV_HIDDEN
  | STV_PROTECTED
  deriving DecidableEq, Repr

/-- ELF `.symtab`/`.dynsym` entry. -/
structure ElfSymEntry where
  stName         : String
  stBind         : ElfBinding
  stOtherVis     : ElfVisibility
  stShndxDefined : Bool
  stValue        : Nat
  deriving DecidableEq, Repr

/-- ZABI v1 lowering to ELF: non-`exportC` definitions receive `STV_HIDDEN`. -/
def lowerToElf (s : ZedSymbol) : ElfSymEntry :=
  match s.status, s.exportKind with
  | .defined, .exportC cName =>
      { stName := cName, stBind := .STB_GLOBAL, stOtherVis := .STV_DEFAULT,
        stShndxDefined := true, stValue := s.addr }
  | .defined, .zedNative =>
      { stName := s.zedName, stBind := .STB_GLOBAL, stOtherVis := .STV_HIDDEN,
        stShndxDefined := true, stValue := s.addr }
  | .defined, .privateInternal =>
      { stName := s.zedName, stBind := .STB_LOCAL, stOtherVis := .STV_HIDDEN,
        stShndxDefined := true, stValue := s.addr }
  | .defined, .zedRuntime =>
      { stName := s.zedName, stBind := .STB_LOCAL, stOtherVis := .STV_HIDDEN,
        stShndxDefined := true, stValue := s.addr }
  | .externImport, _ =>
      { stName := s.zedName, stBind := .STB_GLOBAL, stOtherVis := .STV_DEFAULT,
        stShndxDefined := false, stValue := 0 }

/-- ELF dynamic linker rule: exported in `.dynsym` iff defined, global/weak,
    and visibility is `STV_DEFAULT` or `STV_PROTECTED` (never `STV_HIDDEN`). -/
def elfDynamicExported (e : ElfSymEntry) : Bool :=
  e.stShndxDefined &&
  (e.stBind == .STB_GLOBAL || e.stBind == .STB_WEAK) &&
  (e.stOtherVis == .STV_DEFAULT || e.stOtherVis == .STV_PROTECTED)

/-- Lower a Zed module to an ELF symbol table. -/
def compileElf (syms : List ZedSymbol) : List ElfSymEntry :=
  syms.map lowerToElf

/-- Exported C symbol names visible via ELF `dlsym`. -/
def elfExportedCSymbols (syms : List ZedSymbol) : List String :=
  ((compileElf syms).filter elfDynamicExported).map ElfSymEntry.stName

/-- ELF `dlsym` address lookup over an ELF symbol table. -/
def elfLookupAddrInTable (q : String) : List ElfSymEntry → Option Nat
  | [] => none
  | e :: rest =>
      if elfDynamicExported e && e.stName == q then some e.stValue
      else elfLookupAddrInTable q rest

/-- ELF `dlsym` address lookup for a compiled Zed module. -/
def elfLookupAddr (q : String) (syms : List ZedSymbol) : Option Nat :=
  elfLookupAddrInTable q (compileElf syms)

/-! ## Section 3: Native Mach-O Object Model (`private_extern` / `N_PEXT`) -/

/-- Mach-O `n_type` section-definition class. -/
inductive MachONType where
  | N_UNDF
  | N_SECT
  deriving DecidableEq, Repr

/-- Mach-O external linkage / visibility flags (`N_EXT`, `N_PEXT`). -/
inductive MachOExtFlag where
  | localSym
  | externSym
  | privateExternSym
  deriving DecidableEq, Repr

/-- Mach-O `nlist_64` symbol table entry. -/
structure MachONListEntry where
  nStrxName : String
  nType     : MachONType
  extFlag   : MachOExtFlag
  nValue    : Nat
  deriving DecidableEq, Repr

/-- ZABI v1 lowering to Mach-O: `zedNative` definitions receive `private_extern`
    (`N_EXT | N_PEXT`), hiding them from the dynamic export trie. -/
def lowerToMachO (s : ZedSymbol) : MachONListEntry :=
  match s.status, s.exportKind with
  | .defined, .exportC cName =>
      { nStrxName := cName, nType := .N_SECT, extFlag := .externSym, nValue := s.addr }
  | .defined, .zedNative =>
      { nStrxName := s.zedName, nType := .N_SECT, extFlag := .privateExternSym, nValue := s.addr }
  | .defined, .privateInternal =>
      { nStrxName := s.zedName, nType := .N_SECT, extFlag := .localSym, nValue := s.addr }
  | .defined, .zedRuntime =>
      { nStrxName := s.zedName, nType := .N_SECT, extFlag := .localSym, nValue := s.addr }
  | .externImport, _ =>
      { nStrxName := s.zedName, nType := .N_UNDF, extFlag := .externSym, nValue := 0 }

/-- Mach-O `dyld` export trie admission rule: exported iff defined in a section
    (`N_SECT`) and externally visible (`externSym`, not `privateExternSym` or `localSym`). -/
def machODynamicExported (e : MachONListEntry) : Bool :=
  (e.nType == .N_SECT) && (e.extFlag == .externSym)

/-- Lower a Zed module to a Mach-O `nlist_64` table. -/
def compileMachO (syms : List ZedSymbol) : List MachONListEntry :=
  syms.map lowerToMachO

/-- Exported C symbol names visible via Mach-O `dlsym`. -/
def machOExportedCSymbols (syms : List ZedSymbol) : List String :=
  ((compileMachO syms).filter machODynamicExported).map MachONListEntry.nStrxName

/-- Mach-O `dlsym` address lookup over a Mach-O symbol table. -/
def machOLookupAddrInTable (q : String) : List MachONListEntry → Option Nat
  | [] => none
  | e :: rest =>
      if machODynamicExported e && e.nStrxName == q then some e.nValue
      else machOLookupAddrInTable q rest

/-- Mach-O `dlsym` address lookup for a compiled Zed module. -/
def machOLookupAddr (q : String) (syms : List ZedSymbol) : Option Nat :=
  machOLookupAddrInTable q (compileMachO syms)

/-! ## Section 4: Native PE/COFF Object Model (Non-Exported / `.edata`) -/

/-- PE/COFF symbol storage class. -/
inductive PeStorageClass where
  | IMAGE_SYM_CLASS_STATIC
  | IMAGE_SYM_CLASS_EXTERNAL
  deriving DecidableEq, Repr

/-- PE/COFF `.edata` Export Directory Table membership status. -/
inductive PeExportStatus where
  | dllExported
  | nonExported
  deriving DecidableEq, Repr

/-- PE/COFF symbol table + export directory projection. -/
structure PeSymEntry where
  symName      : String
  storageClass : PeStorageClass
  isDefined    : Bool
  exportStatus : PeExportStatus
  rva          : Nat
  deriving DecidableEq, Repr

/-- ZABI v1 lowering to PE/COFF: all non-`exportC` symbols are `nonExported`
    (omitted from `.edata`). -/
def lowerToPe (s : ZedSymbol) : PeSymEntry :=
  match s.status, s.exportKind with
  | .defined, .exportC cName =>
      { symName := cName, storageClass := .IMAGE_SYM_CLASS_EXTERNAL,
        isDefined := true, exportStatus := .dllExported, rva := s.addr }
  | .defined, .zedNative =>
      { symName := s.zedName, storageClass := .IMAGE_SYM_CLASS_EXTERNAL,
        isDefined := true, exportStatus := .nonExported, rva := s.addr }
  | .defined, .privateInternal =>
      { symName := s.zedName, storageClass := .IMAGE_SYM_CLASS_STATIC,
        isDefined := true, exportStatus := .nonExported, rva := s.addr }
  | .defined, .zedRuntime =>
      { symName := s.zedName, storageClass := .IMAGE_SYM_CLASS_STATIC,
        isDefined := true, exportStatus := .nonExported, rva := s.addr }
  | .externImport, _ =>
      { symName := s.zedName, storageClass := .IMAGE_SYM_CLASS_EXTERNAL,
        isDefined := false, exportStatus := .nonExported, rva := 0 }

/-- PE/COFF Windows loader (`GetProcAddress`) rule: exported iff defined,
    external storage class, and present in `.edata` (`dllExported`). -/
def peDynamicExported (e : PeSymEntry) : Bool :=
  e.isDefined && (e.storageClass == .IMAGE_SYM_CLASS_EXTERNAL) && (e.exportStatus == .dllExported)

/-- Lower a Zed module to a PE/COFF symbol table. -/
def compilePe (syms : List ZedSymbol) : List PeSymEntry :=
  syms.map lowerToPe

/-- Exported C symbol names visible via Windows `GetProcAddress`. -/
def peExportedCSymbols (syms : List ZedSymbol) : List String :=
  ((compilePe syms).filter peDynamicExported).map PeSymEntry.symName

/-- PE/COFF `GetProcAddress` lookup over a PE symbol table. -/
def peLookupAddrInTable (q : String) : List PeSymEntry → Option Nat
  | [] => none
  | e :: rest =>
      if peDynamicExported e && e.symName == q then some e.rva
      else peLookupAddrInTable q rest

/-- PE/COFF `GetProcAddress` lookup for a compiled Zed module. -/
def peLookupAddr (q : String) (syms : List ZedSymbol) : Option Nat :=
  peLookupAddrInTable q (compilePe syms)

/-! ## Section 5: Core Cross-OS Symbol Visibility Equivalence Theorems -/

/-- **Theorem 1 (ELF Export Characterization)**:
    An ELF-lowered symbol is dynamically exported iff it is a defined `@export("c")` symbol. -/
theorem elf_exported_iff_exportC (s : ZedSymbol) :
    elfDynamicExported (lowerToElf s) = true ↔ IsExportedC s := by
  rw [← isExportedC_iff]
  cases hSt : s.status <;> cases hEk : s.exportKind <;>
    simp [lowerToElf, elfDynamicExported, isExportedC, hSt, hEk]

/-- **Theorem 2 (Mach-O Export Characterization)**:
    A Mach-O-lowered symbol is dynamically exported iff it is a defined `@export("c")` symbol. -/
theorem macho_exported_iff_exportC (s : ZedSymbol) :
    machODynamicExported (lowerToMachO s) = true ↔ IsExportedC s := by
  rw [← isExportedC_iff]
  cases hSt : s.status <;> cases hEk : s.exportKind <;>
    simp [lowerToMachO, machODynamicExported, isExportedC, hSt, hEk]

/-- **Theorem 3 (PE/COFF Export Characterization)**:
    A PE/COFF-lowered symbol is dynamically exported iff it is a defined `@export("c")` symbol. -/
theorem pe_exported_iff_exportC (s : ZedSymbol) :
    peDynamicExported (lowerToPe s) = true ↔ IsExportedC s := by
  rw [← isExportedC_iff]
  cases hSt : s.status <;> cases hEk : s.exportKind <;>
    simp [lowerToPe, peDynamicExported, isExportedC, hSt, hEk]

/-- **Theorem 4 (Pointwise Cross-OS Visibility Equivalence)**:
    For every Zed declaration `s`, ELF (`STV_HIDDEN`), Mach-O (`private_extern`),
    and PE/COFF (non-exported) agree identically on dynamic export visibility. -/
theorem per_symbol_cross_os_visibility_equiv (s : ZedSymbol) :
    elfDynamicExported (lowerToElf s) = machODynamicExported (lowerToMachO s) ∧
    machODynamicExported (lowerToMachO s) = peDynamicExported (lowerToPe s) := by
  cases hSt : s.status <;> cases hEk : s.exportKind <;>
    simp [lowerToElf, lowerToMachO, lowerToPe,
          elfDynamicExported, machODynamicExported, peDynamicExported, hSt, hEk] <;>
    decide

/-- **Theorem 5 (ELF Export List Equals Canonical C Exports)**:
    The ELF `.dynsym` exported C symbol list equals `canonicalCExports` verbatim. -/
theorem elf_exports_eq_canonical (syms : List ZedSymbol) :
    elfExportedCSymbols syms = canonicalCExports syms := by
  induction syms with
  | nil => rfl
  | cons s rest ih =>
      unfold elfExportedCSymbols compileElf at *
      cases hSt : s.status <;> cases hEk : s.exportKind <;>
        simp [lowerToElf, elfDynamicExported, canonicalCExports, canonicalCName, hSt, hEk, ih]

/-- **Theorem 6 (Mach-O Export List Equals Canonical C Exports)**:
    The Mach-O export trie C symbol list equals `canonicalCExports` verbatim. -/
theorem macho_exports_eq_canonical (syms : List ZedSymbol) :
    machOExportedCSymbols syms = canonicalCExports syms := by
  induction syms with
  | nil => rfl
  | cons s rest ih =>
      unfold machOExportedCSymbols compileMachO at *
      cases hSt : s.status <;> cases hEk : s.exportKind <;>
        simp [lowerToMachO, machODynamicExported, canonicalCExports, canonicalCName, hSt, hEk, ih]

/-- **Theorem 7 (PE/COFF Export List Equals Canonical C Exports)**:
    The PE/COFF `.edata` exported C symbol list equals `canonicalCExports` verbatim. -/
theorem pe_exports_eq_canonical (syms : List ZedSymbol) :
    peExportedCSymbols syms = canonicalCExports syms := by
  induction syms with
  | nil => rfl
  | cons s rest ih =>
      unfold peExportedCSymbols compilePe at *
      cases hSt : s.status <;> cases hEk : s.exportKind <;>
        simp [lowerToPe, peDynamicExported, canonicalCExports, canonicalCName, hSt, hEk, ih]

/-- **Theorem 8 (Main Cross-OS Exported C Symbol Set Identity)**:
    Across ELF (`STV_HIDDEN`), Mach-O (`private_extern`), and PE/COFF (non-exported),
    the exported C symbol list — and therefore the exported C symbol set — is
    strictly identical on all 3 operating systems. -/
theorem cross_os_exported_c_symbol_list_identical (syms : List ZedSymbol) :
    elfExportedCSymbols syms = machOExportedCSymbols syms ∧
    machOExportedCSymbols syms = peExportedCSymbols syms ∧
    elfExportedCSymbols syms = peExportedCSymbols syms := by
  rw [elf_exports_eq_canonical, macho_exports_eq_canonical, pe_exports_eq_canonical]
  exact ⟨rfl, rfl, rfl⟩

/-- Set-membership form of cross-OS exported C symbol equivalence. -/
theorem cross_os_exported_c_symbol_set_identical (syms : List ZedSymbol) (name : String) :
    (name ∈ elfExportedCSymbols syms ↔ name ∈ machOExportedCSymbols syms) ∧
    (name ∈ machOExportedCSymbols syms ↔ name ∈ peExportedCSymbols syms) ∧
    (name ∈ elfExportedCSymbols syms ↔ name ∈ peExportedCSymbols syms) := by
  have ⟨hEM, hMP, _⟩ := cross_os_exported_c_symbol_list_identical syms
  rw [hEM, hMP]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- **Theorem 9 (Exact OS-Specific Hiding Mechanisms for `zedNative`)**:
    Every defined `zedNative` symbol is lowered to `STV_HIDDEN` on ELF,
    `privateExternSym` (`private_extern`) on Mach-O, and `nonExported` on PE/COFF,
    and is dynamically non-exported on all 3 OSes. -/
theorem zed_native_exact_os_hiding (s : ZedSymbol)
    (hDef : s.status = .defined) (hNat : s.exportKind = .zedNative) :
    (lowerToElf s).stOtherVis = .STV_HIDDEN ∧
    (lowerToMachO s).extFlag = .privateExternSym ∧
    (lowerToPe s).exportStatus = .nonExported ∧
    elfDynamicExported (lowerToElf s) = false ∧
    machODynamicExported (lowerToMachO s) = false ∧
    peDynamicExported (lowerToPe s) = false := by
  simp [lowerToElf, lowerToMachO, lowerToPe,
        elfDynamicExported, machODynamicExported, peDynamicExported, hDef, hNat]

/-- **Theorem 10 (Cross-OS `dlsym` / `GetProcAddress` Address Resolution Equivalence)**:
    Dynamic address lookup by symbol name returns the exact same `Option Nat`
    across ELF, Mach-O, and PE/COFF for every query string `q`. -/
theorem elf_lookup_eq_canonical (q : String) (syms : List ZedSymbol) :
    elfLookupAddr q syms = canonicalCLookupAddr q syms := by
  induction syms with
  | nil => rfl
  | cons s rest ih =>
      unfold elfLookupAddr compileElf at *
      cases hSt : s.status <;> cases hEk : s.exportKind <;>
        simp [lowerToElf, elfDynamicExported, elfLookupAddrInTable,
              canonicalCLookupAddr, canonicalCName, hSt, hEk, ih]

theorem macho_lookup_eq_canonical (q : String) (syms : List ZedSymbol) :
    machOLookupAddr q syms = canonicalCLookupAddr q syms := by
  induction syms with
  | nil => rfl
  | cons s rest ih =>
      unfold machOLookupAddr compileMachO at *
      cases hSt : s.status <;> cases hEk : s.exportKind <;>
        simp [lowerToMachO, machODynamicExported, machOLookupAddrInTable,
              canonicalCLookupAddr, canonicalCName, hSt, hEk, ih]

theorem pe_lookup_eq_canonical (q : String) (syms : List ZedSymbol) :
    peLookupAddr q syms = canonicalCLookupAddr q syms := by
  induction syms with
  | nil => rfl
  | cons s rest ih =>
      unfold peLookupAddr compilePe at *
      cases hSt : s.status <;> cases hEk : s.exportKind <;>
        simp [lowerToPe, peDynamicExported, peLookupAddrInTable,
              canonicalCLookupAddr, canonicalCName, hSt, hEk, ih]

theorem cross_os_dlsym_address_equivalence (q : String) (syms : List ZedSymbol) :
    elfLookupAddr q syms = machOLookupAddr q syms ∧
    machOLookupAddr q syms = peLookupAddr q syms ∧
    elfLookupAddr q syms = peLookupAddr q syms := by
  rw [elf_lookup_eq_canonical, macho_lookup_eq_canonical, pe_lookup_eq_canonical]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Section 6: ZABI v1 Manifest Bootstrap Anchor & Mach-O C Underscore Normalization -/

/-- Canonical ZABI v1 bootstrap anchor declaration emitted in every shared library. -/
def manifestAnchorDecl (manifestAddr : Nat) : ZedSymbol :=
  { zedName    := zabiManifestAnchorName
    exportKind := .exportC zabiManifestAnchorName
    status     := .defined
    addr       := manifestAddr }

/-- Full ZABI v1 dylib symbol list (manifest anchor followed by user declarations). -/
def withManifestAnchor (manifestAddr : Nat) (syms : List ZedSymbol) : List ZedSymbol :=
  manifestAnchorDecl manifestAddr :: syms

/-- **Theorem 11 (Cross-OS ZABI v1 Manifest Anchor Equivalence)**:
    With the `__zed_zabi_v1_manifest` bootstrap anchor prepended, all 3 OSes export
    the exact same C symbol list, always headed by `__zed_zabi_v1_manifest`. -/
theorem cross_os_manifest_anchor_equivalence (manifestAddr : Nat) (syms : List ZedSymbol) :
    elfExportedCSymbols (withManifestAnchor manifestAddr syms) =
      zabiManifestAnchorName :: canonicalCExports syms ∧
    machOExportedCSymbols (withManifestAnchor manifestAddr syms) =
      zabiManifestAnchorName :: canonicalCExports syms ∧
    peExportedCSymbols (withManifestAnchor manifestAddr syms) =
      zabiManifestAnchorName :: canonicalCExports syms := by
  rw [elf_exports_eq_canonical, macho_exports_eq_canonical, pe_exports_eq_canonical]
  simp [withManifestAnchor, manifestAnchorDecl, canonicalCExports, canonicalCName]

/-- Mach-O C ABI mangling prepends a single leading underscore to C symbols in
    `nlist_64` / export trie, which `dlsym` strips before matching C names. -/
def machOCMangle (cName : String) : String :=
  String.ofList ('_' :: cName.toList)

def stripMachOLeadingUnderscore (mangled : String) : String :=
  match mangled.toList with
  | '_' :: rest => String.ofList rest
  | _           => mangled

theorem stripMachOLeadingUnderscore_mangle (cName : String) :
    stripMachOLeadingUnderscore (machOCMangle cName) = cName := by
  simp [stripMachOLeadingUnderscore, machOCMangle]

/-- **Theorem 12 (Mach-O Leading-Underscore Normalization Preserves Cross-OS Identity)**:
    Mangling Mach-O exported C names with the Darwin leading `_` and stripping it
    in `dlsym` yields the exact ELF and PE exported C symbol list. -/
theorem macho_underscore_abi_roundtrip (syms : List ZedSymbol) :
    ((machOExportedCSymbols syms).map machOCMangle).map stripMachOLeadingUnderscore =
      elfExportedCSymbols syms := by
  rw [List.map_map]
  have hId : (stripMachOLeadingUnderscore ∘ machOCMangle) = id := by
    funext s
    exact stripMachOLeadingUnderscore_mangle s
  rw [hId, List.map_id, (cross_os_exported_c_symbol_list_identical syms).1]

/-! ## Section 7: Multi-Object Link-Time Visibility Merge Preservation -/

/-- System V ELF visibility merge rule: the most restrictive non-default visibility
    wins when combining a definition with an external `STV_DEFAULT` reference. -/
def elfVisRank : ElfVisibility → Nat
  | .STV_DEFAULT   => 3
  | .STV_PROTECTED => 2
  | .STV_HIDDEN    => 1
  | .STV_INTERNAL  => 0

def mergeElfVis (a b : ElfVisibility) : ElfVisibility :=
  if elfVisRank a ≤ elfVisRank b then a else b

/-- Resolve an ELF symbol against an external undefined `STV_DEFAULT` reference. -/
def linkElfWithExtRef (e : ElfSymEntry) (refVis : ElfVisibility) : ElfSymEntry :=
  { e with stOtherVis := mergeElfVis e.stOtherVis refVis }

/-- Resolve a Mach-O symbol against an external undefined reference (`N_UNDF | N_EXT`):
    `private_extern` (`N_PEXT`) is strictly preserved at static link time. -/
def mergeMachOExt (defFlag refFlag : MachOExtFlag) : MachOExtFlag :=
  match defFlag, refFlag with
  | .localSym, _           => .localSym
  | .privateExternSym, _   => .privateExternSym
  | .externSym, .externSym => .externSym
  | .externSym, .privateExternSym => .privateExternSym
  | .externSym, .localSym  => .localSym

def linkMachOWithExtRef (e : MachONListEntry) : MachONListEntry :=
  { e with extFlag := mergeMachOExt e.extFlag .externSym }

/-- Resolve a PE/COFF symbol against an external `IMAGE_SYM_CLASS_EXTERNAL` reference:
    linking an object file that references a non-exported symbol never adds it to `.edata`. -/
def linkPeWithExtRef (e : PeSymEntry) : PeSymEntry :=
  e

/-- **Theorem 13 (Cross-OS Link-Time Visibility Merge Preservation)**:
    Linking a lowered Zed symbol against an external default-visibility reference
    preserves `STV_HIDDEN` (ELF), `private_extern` (Mach-O), and `nonExported` (PE),
    keeping cross-OS dynamic export equivalence intact. -/
theorem cross_os_link_merge_preserves_exports (s : ZedSymbol) :
    elfDynamicExported (linkElfWithExtRef (lowerToElf s) .STV_DEFAULT) =
      machODynamicExported (linkMachOWithExtRef (lowerToMachO s)) ∧
    machODynamicExported (linkMachOWithExtRef (lowerToMachO s)) =
      peDynamicExported (linkPeWithExtRef (lowerToPe s)) ∧
    elfDynamicExported (linkElfWithExtRef (lowerToElf s) .STV_DEFAULT) = isExportedC s := by
  cases hSt : s.status <;> cases hEk : s.exportKind <;>
    simp [lowerToElf, lowerToMachO, lowerToPe,
          linkElfWithExtRef, mergeElfVis, elfVisRank,
          linkMachOWithExtRef, mergeMachOExt, linkPeWithExtRef,
          elfDynamicExported, machODynamicExported, peDynamicExported,
          isExportedC, hSt, hEk] <;>
    decide

/-! ## Section 8: Positive Witness & Fail-Closed Negative Controls -/

/-- Concrete ZedPL v0.9.1 module containing all 4 export kinds and an extern import. -/
def sampleZabiModule : List ZedSymbol :=
  [ { zedName := "zed_math_add",   exportKind := .exportC "zed_c_add", status := .defined,      addr := 0x1000 }
  , { zedName := "zed_vec_dot",    exportKind := .zedNative,           status := .defined,      addr := 0x1100 }
  , { zedName := "zed_rt_alloc",   exportKind := .zedRuntime,          status := .defined,      addr := 0x1200 }
  , { zedName := "helper_norm",    exportKind := .privateInternal,     status := .defined,      addr := 0x1300 }
  , { zedName := "libc_memcpy",    exportKind := .exportC "memcpy",    status := .externImport, addr := 0x0 }
  , { zedName := "zed_math_scale", exportKind := .exportC "zed_c_scale", status := .defined,    addr := 0x1400 }
  ]

/-- **Positive Witness**: All 3 OSes export the exact same 2 C symbols `["zed_c_add", "zed_c_scale"]`
    and resolve their addresses identically, while hiding `zed_vec_dot`, `zed_rt_alloc`,
    `helper_norm`, and imported `memcpy`. -/
theorem sample_module_cross_os_witness :
    elfExportedCSymbols sampleZabiModule = ["zed_c_add", "zed_c_scale"] ∧
    machOExportedCSymbols sampleZabiModule = ["zed_c_add", "zed_c_scale"] ∧
    peExportedCSymbols sampleZabiModule = ["zed_c_add", "zed_c_scale"] ∧
    elfLookupAddr "zed_c_add" sampleZabiModule = some 0x1000 ∧
    machOLookupAddr "zed_c_add" sampleZabiModule = some 0x1000 ∧
    peLookupAddr "zed_c_add" sampleZabiModule = some 0x1000 ∧
    elfLookupAddr "zed_vec_dot" sampleZabiModule = none ∧
    machOLookupAddr "zed_vec_dot" sampleZabiModule = none ∧
    peLookupAddr "zed_vec_dot" sampleZabiModule = none := by
  decide

/-- Buggy ELF lowering that forgets `STV_HIDDEN` on `zedNative` (emits `STV_DEFAULT`). -/
def buggyLowerToElfNoHidden (s : ZedSymbol) : ElfSymEntry :=
  match s.status, s.exportKind with
  | .defined, .zedNative =>
      { stName := s.zedName, stBind := .STB_GLOBAL, stOtherVis := .STV_DEFAULT,
        stShndxDefined := true, stValue := s.addr }
  | _, _ => lowerToElf s

/-- **Negative Control 1 (ELF `STV_HIDDEN` Necessity)**:
    Omitting `STV_HIDDEN` on ELF leaks `zed_vec_dot` into `.dynsym`, breaking
    cross-OS equivalence with Mach-O and PE/COFF. -/
theorem elf_missing_stv_hidden_breaks_equiv :
    ((sampleZabiModule.map buggyLowerToElfNoHidden).filter elfDynamicExported).map ElfSymEntry.stName ≠
      machOExportedCSymbols sampleZabiModule := by
  decide

/-- Buggy Mach-O lowering that forgets `private_extern` (`N_PEXT`) on `zedNative`. -/
def buggyLowerToMachONoPext (s : ZedSymbol) : MachONListEntry :=
  match s.status, s.exportKind with
  | .defined, .zedNative =>
      { nStrxName := s.zedName, nType := .N_SECT, extFlag := .externSym, nValue := s.addr }
  | _, _ => lowerToMachO s

/-- **Negative Control 2 (Mach-O `private_extern` Necessity)**:
    Omitting `private_extern` (`N_PEXT`) on Mach-O leaks `zed_vec_dot` into the
    export trie, breaking cross-OS equivalence with ELF and PE/COFF. -/
theorem macho_missing_private_extern_breaks_equiv :
    ((sampleZabiModule.map buggyLowerToMachONoPext).filter machODynamicExported).map MachONListEntry.nStrxName ≠
      peExportedCSymbols sampleZabiModule := by
  decide

/-- Buggy PE/COFF lowering that erroneously marks `zedNative` as `dllExported`. -/
def buggyLowerToPeSpuriousExport (s : ZedSymbol) : PeSymEntry :=
  match s.status, s.exportKind with
  | .defined, .zedNative =>
      { symName := s.zedName, storageClass := .IMAGE_SYM_CLASS_EXTERNAL,
        isDefined := true, exportStatus := .dllExported, rva := s.addr }
  | _, _ => lowerToPe s

/-- **Negative Control 3 (PE/COFF Non-Exported Necessity)**:
    Marking `zedNative` as `dllExported` on PE/COFF leaks `zed_vec_dot` into `.edata`,
    breaking cross-OS equivalence with ELF and Mach-O. -/
theorem pe_spurious_dllexport_breaks_equiv :
    ((sampleZabiModule.map buggyLowerToPeSpuriousExport).filter peDynamicExported).map PeSymEntry.symName ≠
      elfExportedCSymbols sampleZabiModule := by
  decide

/-- **Negative Control 4 (Extern Import Rejection on All 3 OSes)**:
    An imported `@export("c")` symbol is never exported on ELF, Mach-O, or PE/COFF. -/
theorem extern_import_exportC_never_exported (zedName cName : String) (addr : Nat) :
    let s : ZedSymbol := ⟨zedName, .exportC cName, .externImport, addr⟩
    elfDynamicExported (lowerToElf s) = false ∧
    machODynamicExported (lowerToMachO s) = false ∧
    peDynamicExported (lowerToPe s) = false := by
  simp [lowerToElf, lowerToMachO, lowerToPe,
        elfDynamicExported, machODynamicExported, peDynamicExported]

end ZedVerify.ZabiElfMachoPeVis
