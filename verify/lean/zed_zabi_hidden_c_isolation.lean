/-
  Wave 96 — Autonomous Zero-Trust Lean 4.36 Formal Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/zed_zabi_hidden_c_isolation.lean

  Formalizes the ZABI Default-Hidden C Symbol Isolation Theorem across ELF,
  Mach-O, and PE/COFF object formats:
    1. Source-level symbol ABI annotations (`pureZed`, `zedPublic`, `zedRuntime`,
       `exportC`) and declaration kinds (`defined`, `externImport`).
    2. Default-hidden lowering (`lowerDecl`) assigning `STV_HIDDEN` / non-dllexport
       to all non-`ExportC` definitions and `STB_LOCAL` + `STV_HIDDEN` to
       private and runtime-owned symbols (matching `ffi_call/seal.zed`).
    3. Exact OS C dynamic export table admission semantics for ELF (`.dynsym`),
       Mach-O (export trie), and PE/COFF (`.edata`).
    4. Exact bi-implication (`symbol_in_export_table_iff_exportC` and
       `mem_osDynamicExportTable_iff_exportC`): a symbol appears in the OS C
       dynamic export table if and only if explicitly marked `ExportC` and defined.
    5. Pure-Zed symbol disjointness (`pure_zed_never_exported`,
       `pure_zed_surface_disjoint_from_c_exports`, `pure_zed_module_empty_c_exports`)
       and cross-OS export-table invariance (`export_table_os_invariant`).
    6. Multi-object System V visibility-merge linking (`mergeVisibility`,
       `resolveWithRefs`, `linkModules`) proving `STV_HIDDEN` is strictly preserved
       under linking against arbitrary external `STV_DEFAULT` references.
    7. Positive witnesses and fail-closed negative controls demonstrating that
       dropping default-hidden visibility leaks pure-Zed symbols to C.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/zed_zabi_hidden_c_isolation.lean
-/

namespace ZedVerify.ZabiHiddenCIsolation

/-! ## Section 1: Zed Source ABI Model & Declaration Surface -/

/-- Source-level ABI classification for a Zed declaration. -/
inductive SymbolAbi where
  | pureZed
  | zedPublic
  | zedRuntime
  | exportC (cName : String)
  deriving DecidableEq, Repr

/-- Whether a declaration is defined in the current translation unit or imported. -/
inductive DeclKind where
  | defined
  | externImport
  deriving DecidableEq, Repr

/-- A Zed source-level declaration prior to object-format lowering. -/
structure ZedDecl where
  zedName : String
  abi : SymbolAbi
  kind : DeclKind
  deriving DecidableEq, Repr

/-- Predicate identifying explicit `ExportC` annotations. -/
def isExportC : SymbolAbi → Bool
  | .exportC _ => true
  | .pureZed | .zedPublic | .zedRuntime => false

/-- Predicate identifying pure-Zed (non-`ExportC`) declarations. -/
def isPureZedAbi (a : SymbolAbi) : Bool := !isExportC a

theorem isExportC_iff_exists_cName (a : SymbolAbi) :
    isExportC a = true ↔ ∃ cName, a = .exportC cName := by
  cases a with
  | pureZed | zedPublic | zedRuntime => simp [isExportC]
  | exportC cName => exact ⟨fun _ => ⟨cName, rfl⟩, fun _ => rfl⟩

theorem isPureZedAbi_iff_not_exportC (a : SymbolAbi) :
    isPureZedAbi a = true ↔ isExportC a = false := by
  cases a <;> simp [isPureZedAbi, isExportC]

/-! ## Section 2: OS Object Formats, Bindings, Visibilities & Lowering -/

/-- Supported native OS binary formats. -/
inductive OsFormat where
  | elf | machO | peCoff
  deriving DecidableEq, Repr

/-- Object-level symbol binding (ELF `STB_*`, Mach-O local/external, COFF storage). -/
inductive ObjBinding where
  | localBind | globalBind | weakBind
  deriving DecidableEq, Repr

/-- Object-level symbol visibility (ELF `STV_*` / Mach-O private-extern). -/
inductive ObjVisibility where
  | defaultVis | protectedVis | hiddenVis | internalVis
  deriving DecidableEq, Repr

/-- Lowered object-file symbol table entry. -/
structure ObjectSymbol where
  name : String
  binding : ObjBinding
  visibility : ObjVisibility
  defined : Bool
  dllExport : Bool
  deriving DecidableEq, Repr

/-- Default-hidden lowering from a Zed declaration to an OS object symbol.
    Only defined `ExportC` declarations receive `STV_DEFAULT` (and `dllExport`
    on PE/COFF). All pure-Zed definitions default to `STV_HIDDEN`, with
    private and runtime-owned symbols additionally localized to `STB_LOCAL`. -/
def lowerDecl (fmt : OsFormat) (d : ZedDecl) : ObjectSymbol :=
  match d.kind, d.abi with
  | .defined, .exportC cName =>
      ⟨cName, .globalBind, .defaultVis, true, match fmt with | .peCoff => true | _ => false⟩
  | .defined, .pureZed =>
      ⟨d.zedName, .localBind, .hiddenVis, true, false⟩
  | .defined, .zedPublic =>
      ⟨d.zedName, .globalBind, .hiddenVis, true, false⟩
  | .defined, .zedRuntime =>
      ⟨d.zedName, .localBind, .hiddenVis, true, false⟩
  | .externImport, _ =>
      ⟨d.zedName, .globalBind, .defaultVis, false, false⟩

/-- Compile a Zed module's declarations into an object symbol table. -/
def compileModule (fmt : OsFormat) (decls : List ZedDecl) : List ObjectSymbol :=
  decls.map (lowerDecl fmt)

/-! ## Section 3: OS C Dynamic Export Table Admission Semantics -/

/-- Exact OS dynamic linker rule deciding whether an `ObjectSymbol` enters
    the OS C dynamic export table (ELF `.dynsym`, Mach-O export trie, or
    PE/COFF `.edata` export directory). -/
def inOsDynamicExportTable (fmt : OsFormat) (s : ObjectSymbol) : Bool :=
  match fmt with
  | .elf =>
      s.defined &&
      (s.binding == .globalBind || s.binding == .weakBind) &&
      (s.visibility == .defaultVis || s.visibility == .protectedVis)
  | .machO =>
      s.defined &&
      (s.binding == .globalBind || s.binding == .weakBind) &&
      (s.visibility == .defaultVis)
  | .peCoff =>
      s.defined && s.dllExport

/-- Extract the OS C dynamic export table (exported C symbol names). -/
def osDynamicExportTable (fmt : OsFormat) (objs : List ObjectSymbol) : List String :=
  (objs.filter (inOsDynamicExportTable fmt)).map ObjectSymbol.name

/-- Pure-Zed symbol name surface of a module (all declarations not marked `ExportC`). -/
def pureZedSurface (decls : List ZedDecl) : List String :=
  (decls.filter (fun d => isPureZedAbi d.abi)).map ZedDecl.zedName

/-! ## Section 4: Core Default-Hidden C Symbol Isolation Theorems -/

/-- **Theorem 1 (Per-Symbol Default-Hidden Export Iff)**:
    A lowered Zed declaration enters the OS C dynamic export table if and only if
    it is defined in the module and explicitly annotated `ExportC`. -/
theorem symbol_in_export_table_iff_exportC (fmt : OsFormat) (d : ZedDecl) :
    inOsDynamicExportTable fmt (lowerDecl fmt d) = true ↔
      d.kind = .defined ∧ isExportC d.abi = true := by
  cases fmt <;> cases hKind : d.kind <;> cases hAbi : d.abi <;>
    simp [lowerDecl, inOsDynamicExportTable, isExportC, hKind, hAbi]

/-- Exact character-for-character name of an exported symbol. -/
theorem exported_lowerDecl_name (fmt : OsFormat) (d : ZedDecl) (cName : String)
    (hDef : d.kind = .defined) (hAbi : d.abi = .exportC cName) :
    (lowerDecl fmt d).name = cName := by
  cases fmt <;> simp [lowerDecl, hDef, hAbi]

/-- **Theorem 2 (Module-Level OS C Dynamic Export Table Characterization)**:
    A symbol name `sym` appears in the OS C dynamic export table of a compiled
    Zed module if and only if the module contains a defined declaration
    explicitly marked `ExportC sym`. -/
theorem mem_osDynamicExportTable_iff_exportC (fmt : OsFormat) (decls : List ZedDecl)
    (sym : String) :
    sym ∈ osDynamicExportTable fmt (compileModule fmt decls) ↔
      ∃ d ∈ decls, d.kind = .defined ∧ d.abi = .exportC sym := by
  constructor
  · intro hMem
    simp only [osDynamicExportTable, compileModule, List.mem_map, List.mem_filter] at hMem
    rcases hMem with ⟨s, ⟨⟨d, hdIn, rfl⟩, hExp⟩, hName⟩
    have ⟨hDef, hIsExp⟩ := (symbol_in_export_table_iff_exportC fmt d).mp hExp
    rcases (isExportC_iff_exists_cName d.abi).mp hIsExp with ⟨cName, hAbi⟩
    rw [exported_lowerDecl_name fmt d cName hDef hAbi] at hName
    subst hName
    exact ⟨d, hdIn, hDef, hAbi⟩
  · intro ⟨d, hdIn, hDef, hAbi⟩
    simp only [osDynamicExportTable, compileModule, List.mem_map, List.mem_filter]
    refine ⟨lowerDecl fmt d, ⟨⟨d, hdIn, rfl⟩, ?_⟩, exported_lowerDecl_name fmt d sym hDef hAbi⟩
    exact (symbol_in_export_table_iff_exportC fmt d).mpr ⟨hDef, by simp [hAbi, isExportC]⟩

/-- **Theorem 3 (Unconditional Pure-Zed Object Isolation)**:
    No pure-Zed declaration (whether `pureZed`, `zedPublic`, or `zedRuntime`,
    defined or imported) ever satisfies OS C dynamic export admission. -/
theorem pure_zed_never_exported (fmt : OsFormat) (d : ZedDecl)
    (hPure : isPureZedAbi d.abi = true) :
    inOsDynamicExportTable fmt (lowerDecl fmt d) = false := by
  have hNotExp : isExportC d.abi = false := (isPureZedAbi_iff_not_exportC d.abi).mp hPure
  cases h : inOsDynamicExportTable fmt (lowerDecl fmt d)
  · rfl
  · have ⟨_, hExpTrue⟩ := (symbol_in_export_table_iff_exportC fmt d).mp h
    rw [hNotExp] at hExpTrue
    contradiction

/-- **Theorem 4 (Pure-Zed Surface Disjointness)**:
    When explicit `ExportC` external names do not intentionally alias a pure-Zed
    declaration name, the pure-Zed symbol surface and the OS C dynamic export
    table are strictly disjoint. -/
theorem pure_zed_surface_disjoint_from_c_exports (fmt : OsFormat) (decls : List ZedDecl)
    (hNoAlias : ∀ dPure ∈ decls, ∀ dExp ∈ decls,
      isPureZedAbi dPure.abi = true →
      dExp.kind = .defined →
      ∀ cName, dExp.abi = .exportC cName → dPure.zedName ≠ cName) :
    ∀ sym, sym ∈ pureZedSurface decls →
      sym ∉ osDynamicExportTable fmt (compileModule fmt decls) := by
  intro sym hInPure hInExp
  simp only [pureZedSurface, List.mem_map, List.mem_filter] at hInPure
  rcases hInPure with ⟨dPure, ⟨hdPureIn, hdPureAbi⟩, rfl⟩
  rcases (mem_osDynamicExportTable_iff_exportC fmt decls dPure.zedName).mp hInExp with
    ⟨dExp, hdExpIn, hdExpDef, hdExpAbi⟩
  exact hNoAlias dPure hdPureIn dExp hdExpIn hdPureAbi hdExpDef dPure.zedName hdExpAbi rfl

/-- **Theorem 5 (Pure-Zed Module Empty C Export Surface)**:
    Any module containing no defined `ExportC` declarations produces an empty
    OS C dynamic export table on ELF, Mach-O, and PE/COFF. -/
theorem pure_zed_module_empty_c_exports (fmt : OsFormat) (decls : List ZedDecl)
    (hNoExportC : ∀ d ∈ decls, d.kind = .defined → isExportC d.abi = false) :
    osDynamicExportTable fmt (compileModule fmt decls) = [] := by
  cases hTab : osDynamicExportTable fmt (compileModule fmt decls) with
  | nil => rfl
  | cons sym rest =>
      have hMem : sym ∈ osDynamicExportTable fmt (compileModule fmt decls) := by
        rw [hTab]; exact List.Mem.head rest
      rcases (mem_osDynamicExportTable_iff_exportC fmt decls sym).mp hMem with
        ⟨d, hdIn, hDef, hAbi⟩
      have hFalse := hNoExportC d hdIn hDef
      simp [hAbi, isExportC] at hFalse

/-- **Theorem 6 (Cross-OS C Export Table Invariance)**:
    The exact ordered C dynamic export table of a Zed module is identical across
    ELF, Mach-O, and PE/COFF. -/
theorem export_table_os_invariant (fmt1 fmt2 : OsFormat) (decls : List ZedDecl) :
    osDynamicExportTable fmt1 (compileModule fmt1 decls) =
      osDynamicExportTable fmt2 (compileModule fmt2 decls) := by
  induction decls with
  | nil => rfl
  | cons d ds ih =>
      simp only [osDynamicExportTable, compileModule, List.map_cons, List.filter_cons]
      have hSameBool :
          inOsDynamicExportTable fmt1 (lowerDecl fmt1 d) =
          inOsDynamicExportTable fmt2 (lowerDecl fmt2 d) := by
        cases h1 : inOsDynamicExportTable fmt1 (lowerDecl fmt1 d) <;>
        cases h2 : inOsDynamicExportTable fmt2 (lowerDecl fmt2 d)
        · rfl
        · have c1 := (symbol_in_export_table_iff_exportC fmt1 d).mpr
            ((symbol_in_export_table_iff_exportC fmt2 d).mp h2)
          rw [h1] at c1; contradiction
        · have c2 := (symbol_in_export_table_iff_exportC fmt2 d).mpr
            ((symbol_in_export_table_iff_exportC fmt1 d).mp h1)
          rw [h2] at c2; contradiction
        · rfl
      rw [hSameBool]
      cases h2 : inOsDynamicExportTable fmt2 (lowerDecl fmt2 d)
      · exact ih
      · have ⟨hDef, hExp⟩ := (symbol_in_export_table_iff_exportC fmt2 d).mp h2
        rcases (isExportC_iff_exists_cName d.abi).mp hExp with ⟨cName, hAbi⟩
        simp only [ite_true, List.map_cons]
        rw [exported_lowerDecl_name fmt1 d cName hDef hAbi,
            exported_lowerDecl_name fmt2 d cName hDef hAbi]
        exact congrArg (cName :: ·) ih

/-- **Theorem 7 (Private & Runtime Localization Invariant)**:
    Defined `pureZed` and `zedRuntime` declarations are always localized to
    `STB_LOCAL` + `STV_HIDDEN`, matching Zed's Sealed Object Boundary policy. -/
theorem private_and_runtime_localized (fmt : OsFormat) (d : ZedDecl)
    (hDef : d.kind = .defined)
    (hKind : d.abi = .pureZed ∨ d.abi = .zedRuntime) :
    (lowerDecl fmt d).binding = .localBind ∧
    (lowerDecl fmt d).visibility = .hiddenVis ∧
    (lowerDecl fmt d).dllExport = false := by
  cases hKind with
  | inl hP => simp [lowerDecl, hDef, hP]
  | inr hR => simp [lowerDecl, hDef, hR]

/-! ## Section 5: System V Multi-Object Linker Visibility Resolution -/

/-- Visibility restrictiveness rank (System V gABI: INTERNAL > HIDDEN > PROTECTED > DEFAULT). -/
def visRank : ObjVisibility → Nat
  | .defaultVis => 0
  | .protectedVis => 1
  | .hiddenVis => 2
  | .internalVis => 3

/-- System V ABI visibility merge: the most restrictive visibility wins. -/
def mergeVisibility (v1 v2 : ObjVisibility) : ObjVisibility :=
  if visRank v1 ≥ visRank v2 then v1 else v2

theorem mergeVisibility_comm (v1 v2 : ObjVisibility) :
    mergeVisibility v1 v2 = mergeVisibility v2 v1 := by
  cases v1 <;> cases v2 <;> rfl

theorem mergeVisibility_assoc (v1 v2 v3 : ObjVisibility) :
    mergeVisibility (mergeVisibility v1 v2) v3 =
      mergeVisibility v1 (mergeVisibility v2 v3) := by
  cases v1 <;> cases v2 <;> cases v3 <;> rfl

theorem mergeVisibility_hidden_absorbs (v : ObjVisibility) :
    mergeVisibility .hiddenVis v = .hiddenVis ∨
      mergeVisibility .hiddenVis v = .internalVis := by
  cases v <;> simp [mergeVisibility, visRank]

/-- Resolve a defined object symbol against external reference visibilities during linking. -/
def resolveWithRefs (s : ObjectSymbol) (refVis : List ObjVisibility) : ObjectSymbol :=
  { s with visibility := refVis.foldl mergeVisibility s.visibility }

theorem foldl_hidden_or_internal (v0 : ObjVisibility) (refs : List ObjVisibility)
    (h0 : v0 = .hiddenVis ∨ v0 = .internalVis) :
    refs.foldl mergeVisibility v0 = .hiddenVis ∨
      refs.foldl mergeVisibility v0 = .internalVis := by
  induction refs generalizing v0 with
  | nil => exact h0
  | cons r rs ih =>
      simp only [List.foldl_cons]
      apply ih
      cases h0 with
      | inl hH => rw [hH]; exact mergeVisibility_hidden_absorbs r
      | inr hI => rw [hI]; cases r <;> simp [mergeVisibility, visRank]

/-- **Theorem 8 (Linker Visibility Monotonicity — Hidden Symbols Never Promote)**:
    Once a pure-Zed declaration is lowered with `STV_HIDDEN` (and `dllExport = false`),
    linking it against any list of external references (even `STV_DEFAULT`) can
    never promote it into the OS C dynamic export table. -/
theorem hidden_pure_zed_survives_linking (fmt : OsFormat) (d : ZedDecl)
    (refs : List ObjVisibility) (hDef : d.kind = .defined)
    (hPure : isPureZedAbi d.abi = true) :
    inOsDynamicExportTable fmt (resolveWithRefs (lowerDecl fmt d) refs) = false := by
  have hVis : (lowerDecl fmt d).visibility = .hiddenVis := by
    cases hAbi : d.abi with
    | pureZed | zedPublic | zedRuntime => simp [lowerDecl, hDef, hAbi]
    | exportC _ => simp [isPureZedAbi, isExportC, hAbi] at hPure
  have hDll : (lowerDecl fmt d).dllExport = false := by
    cases hAbi : d.abi with
    | pureZed | zedPublic | zedRuntime => simp [lowerDecl, hDef, hAbi]
    | exportC _ => simp [isPureZedAbi, isExportC, hAbi] at hPure
  have hMerged := foldl_hidden_or_internal (lowerDecl fmt d).visibility refs (Or.inl hVis)
  cases fmt with
  | elf | machO =>
      cases hMerged with
      | inl hH => simp [inOsDynamicExportTable, resolveWithRefs, hH]
      | inr hI => simp [inOsDynamicExportTable, resolveWithRefs, hI]
  | peCoff =>
      simp [inOsDynamicExportTable, resolveWithRefs, hDll]

/-- Multi-module linking (flat object aggregation across translation units). -/
def linkModules (fmt : OsFormat) (mods : List (List ZedDecl)) : List ObjectSymbol :=
  (mods.map (compileModule fmt)).flatten

/-- **Theorem 9 (Multi-Module Linked Export Iff)**:
    Linking an arbitrary collection of Zed translation units exports `sym` to the
    OS C dynamic export table if and only if some translation unit defines an
    explicit `ExportC sym` declaration. -/
theorem linked_modules_export_iff_exportC (fmt : OsFormat)
    (mods : List (List ZedDecl)) (sym : String) :
    sym ∈ osDynamicExportTable fmt (linkModules fmt mods) ↔
      ∃ m ∈ mods, ∃ d ∈ m, d.kind = .defined ∧ d.abi = .exportC sym := by
  have hFlat : linkModules fmt mods = compileModule fmt mods.flatten := by
    induction mods with
    | nil => rfl
    | cons m ms ih =>
        simp only [linkModules, compileModule, List.map_cons, List.flatten_cons, List.map_append]
        exact congrArg (List.map (lowerDecl fmt) m ++ ·) ih
  rw [hFlat, mem_osDynamicExportTable_iff_exportC]
  constructor
  · intro ⟨d, hdFlat, hDef, hAbi⟩
    rcases List.mem_flatten.mp hdFlat with ⟨m, hmIn, hdIn⟩
    exact ⟨m, hmIn, d, hdIn, hDef, hAbi⟩
  · intro ⟨m, hmIn, d, hdIn, hDef, hAbi⟩
    exact ⟨d, List.mem_flatten.mpr ⟨m, hmIn, hdIn⟩, hDef, hAbi⟩

/-! ## Section 6: Positive Witnesses & Fail-Closed Negative Controls -/

/-- Sample mixed module exercising all four ABI classes plus an external import. -/
def sampleMixedModule : List ZedDecl :=
  [ ⟨"helper_internal", .pureZed, .defined⟩
  , ⟨"vec_dot_pub", .zedPublic, .defined⟩
  , ⟨"zed_rt_alloc", .zedRuntime, .defined⟩
  , ⟨"libc_malloc", .exportC "malloc", .externImport⟩
  , ⟨"init_entry", .exportC "zed_api_init", .defined⟩
  ]

/-- Positive Witness: only the defined `ExportC` symbol appears across all 3 OS formats. -/
theorem witness_mixed_module_exports_only_exportC :
    osDynamicExportTable .elf (compileModule .elf sampleMixedModule) = ["zed_api_init"] ∧
    osDynamicExportTable .machO (compileModule .machO sampleMixedModule) = ["zed_api_init"] ∧
    osDynamicExportTable .peCoff (compileModule .peCoff sampleMixedModule) = ["zed_api_init"] :=
  ⟨rfl, rfl, rfl⟩

/-- Negative Control 1: naive `STV_DEFAULT` on `zedPublic` leaks to ELF and Mach-O. -/
theorem control_neg1_default_vis_leaks_pure_zed :
    let leakyObj : ObjectSymbol := ⟨"vec_dot_pub", .globalBind, .defaultVis, true, false⟩
    inOsDynamicExportTable .elf leakyObj = true ∧
    inOsDynamicExportTable .machO leakyObj = true :=
  ⟨rfl, rfl⟩

/-- Negative Control 2: an `externImport` marked `ExportC` is never exported. -/
theorem control_neg2_extern_import_not_exported :
    let imp : ZedDecl := ⟨"malloc", .exportC "malloc", .externImport⟩
    inOsDynamicExportTable .elf (lowerDecl .elf imp) = false ∧
    inOsDynamicExportTable .machO (lowerDecl .machO imp) = false ∧
    inOsDynamicExportTable .peCoff (lowerDecl .peCoff imp) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Negative Control 3: external `STV_DEFAULT` references cannot promote hidden symbols. -/
theorem control_neg3_external_default_ref_cannot_promote :
    let pubDecl : ZedDecl := ⟨"vec_dot_pub", .zedPublic, .defined⟩
    let refs : List ObjVisibility := [.defaultVis, .protectedVis, .defaultVis]
    inOsDynamicExportTable .elf (resolveWithRefs (lowerDecl .elf pubDecl) refs) = false ∧
    inOsDynamicExportTable .machO (resolveWithRefs (lowerDecl .machO pubDecl) refs) = false :=
  ⟨rfl, rfl⟩

/-- Negative Control 4: a pure-Zed-only module emits zero C dynamic exports on all OSes. -/
theorem control_neg4_pure_zed_module_has_zero_exports :
    let pureMod : List ZedDecl :=
      [ ⟨"f_priv", .pureZed, .defined⟩
      , ⟨"f_pub", .zedPublic, .defined⟩
      , ⟨"zed_rt_drop", .zedRuntime, .defined⟩
      ]
    osDynamicExportTable .elf (compileModule .elf pureMod) = [] ∧
    osDynamicExportTable .machO (compileModule .machO pureMod) = [] ∧
    osDynamicExportTable .peCoff (compileModule .peCoff pureMod) = [] :=
  ⟨rfl, rfl, rfl⟩

end ZedVerify.ZabiHiddenCIsolation
