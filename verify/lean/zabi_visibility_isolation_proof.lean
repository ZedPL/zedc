/-
  Wave 98 — Autonomous Zero-Trust Lean 4 Formal Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/zabi_visibility_isolation_proof.lean

  Formalizes ZedPL v0.9.1 ZABI v1 Visibility Gating & Manifest Isolation:
    1. Source-level symbol attributes (`internal`, `zedNative`, `zedRuntime`,
       `exportC`) and definition status (`defined`, `imported`).
    2. ZABI v1 dynamic-library lowering across ELF, Mach-O, and PE/COFF,
       emitting a single C-visible bootstrap anchor `__zed_zabi_v1_manifest`
       and visibility-gating all user symbols.
    3. Exact bi-implication (`lowered_dlsymVisible_iff_exportC`,
       `c_dlsym_visible_in_user_table_iff_exportC`,
       `user_symbol_dlsym_iff_exportC`): a user symbol is C-dlsym-visible
       if and only if it is defined and carries explicit `@export("c")`.
    4. Full isolation and unique manifest resolution
       (`zed_native_hidden_from_c_and_resolvable_via_manifest`): every
       defined non-C Zed-native symbol is hidden from C `dlsym` callers
       while uniquely resolvable (multiplicity 1, exact `abiTag` and `addr`)
       via `__zed_zabi_v1_manifest`.
    5. Surface partitioning (`manifest_excludes_non_native`), bootstrap
       availability (`manifest_entry_point_always_resolvable`), and cross-OS
       invariance (`dlsym_lookup_os_invariant`).
    6. Fail-closed counterexample & rejection theorems proving that:
       - omitting default-hidden gating leaks Zed-native symbols to C `dlsym`,
       - duplicate Zed-native names break unique manifest resolution, and
       - imported `@export("c")` declarations are rejected from C `dlsym` exports.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/zabi_visibility_isolation_proof.lean
-/

namespace ZedVerify.ZabiVisibilityIsolation

/-! ## Section 1: Source-Level ZABI v1 Symbol Model -/

/-- Explicit export attribute on a ZedPL v0.9.1 declaration. -/
inductive ExportAttr where
  | internal
  | zedNative
  | zedRuntime
  | exportC (cName : String)
  deriving DecidableEq, Repr

/-- Whether a declaration is defined in this dynamic library or imported externally. -/
inductive DefStatus where
  | defined
  | imported
  deriving DecidableEq, Repr

/-- Source-level declaration entering the ZABI v1 backend. -/
structure SourceSymbol where
  zedName : String
  abiTag  : Nat
  attr    : ExportAttr
  status  : DefStatus
  addr    : Nat
  deriving DecidableEq, Repr

/-- Predicate: a declaration is defined and carries explicit `@export("c")`. -/
def HasExportC (s : SourceSymbol) : Prop :=
  s.status = .defined ∧ ∃ cName, s.attr = .exportC cName

/-- Predicate: a declaration is a defined, non-C Zed-native exported symbol. -/
def IsZedNative (s : SourceSymbol) : Prop :=
  s.status = .defined ∧ s.attr = .zedNative

/-- Canonical C-visible bootstrap symbol name for the ZABI v1 manifest table. -/
def manifestSymbolName : String := "__zed_zabi_v1_manifest"

/-! ## Section 2: OS Dynamic Symbol Table & ZABI v1 Manifest Model -/

/-- Supported native dynamic library object formats. -/
inductive TargetOs where
  | elf
  | machO
  | peCoff
  deriving DecidableEq, Repr

/-- Object-level symbol visibility class. -/
inductive SymVisibility where
  | defaultVis
  | hiddenVis
  | localVis
  deriving DecidableEq, Repr

/-- Lowered dynamic symbol table entry in a shared library image. -/
structure DynSymEntry where
  symName    : String
  visibility : SymVisibility
  isDefined  : Bool
  peExported : Bool
  addr       : Nat
  deriving DecidableEq, Repr

/-- An entry inside the `__zed_zabi_v1_manifest` table for Zed-native resolution. -/
structure ManifestEntry where
  zedName : String
  abiTag  : Nat
  addr    : Nat
  deriving DecidableEq, Repr

/-- Complete ZABI v1 dynamic library image projection relevant to symbol resolution. -/
structure ZabiModuleImage where
  target         : TargetOs
  manifestSymbol : DynSymEntry
  dynsym         : List DynSymEntry
  manifest       : List ManifestEntry
  deriving DecidableEq, Repr

/-- OS loader predicate: whether a symbol entry is visible to C `dlsym` / `GetProcAddress`. -/
def dlsymVisible (os : TargetOs) (e : DynSymEntry) : Bool :=
  match os with
  | .elf    => e.isDefined && (e.visibility == .defaultVis)
  | .machO  => e.isDefined && (e.visibility == .defaultVis)
  | .peCoff => e.isDefined && (e.visibility == .defaultVis) && e.peExported

/-- ZABI v1 visibility-gated lowering for a single user declaration. -/
def lowerUserSymbol (os : TargetOs) (s : SourceSymbol) : DynSymEntry :=
  match s.status, s.attr with
  | .defined, .exportC cName =>
      { symName    := cName
        visibility := .defaultVis
        isDefined  := true
        peExported := (os == .peCoff)
        addr       := s.addr }
  | .defined, .zedNative =>
      { symName    := s.zedName
        visibility := .hiddenVis
        isDefined  := true
        peExported := false
        addr       := s.addr }
  | .defined, .internal =>
      { symName    := s.zedName
        visibility := .localVis
        isDefined  := true
        peExported := false
        addr       := s.addr }
  | .defined, .zedRuntime =>
      { symName    := s.zedName
        visibility := .localVis
        isDefined  := true
        peExported := false
        addr       := s.addr }
  | .imported, _ =>
      { symName    := s.zedName
        visibility := .defaultVis
        isDefined  := false
        peExported := false
        addr       := 0 }

/-- The sole ZABI v1 bootstrap anchor emitted into the C dynamic symbol table. -/
def manifestEntryPoint (os : TargetOs) (manifestAddr : Nat) : DynSymEntry :=
  { symName    := manifestSymbolName
    visibility := .defaultVis
    isDefined  := true
    peExported := (os == .peCoff)
    addr       := manifestAddr }

/-- Extract the `__zed_zabi_v1_manifest` table of defined non-C Zed-native symbols. -/
def buildManifest : List SourceSymbol → List ManifestEntry
  | [] => []
  | s :: rest =>
      match s.status, s.attr with
      | .defined, .zedNative =>
          { zedName := s.zedName, abiTag := s.abiTag, addr := s.addr } :: buildManifest rest
      | _, _ =>
          buildManifest rest

/-- Assemble the ZABI v1 dynamic library image for a module. -/
def buildImage (os : TargetOs) (manifestAddr : Nat) (decls : List SourceSymbol) : ZabiModuleImage :=
  { target         := os
    manifestSymbol := manifestEntryPoint os manifestAddr
    dynsym         := decls.map (lowerUserSymbol os)
    manifest       := buildManifest decls }

/-- Full OS dynamic symbol table including the `__zed_zabi_v1_manifest` anchor. -/
def fullDynSym (img : ZabiModuleImage) : List DynSymEntry :=
  img.manifestSymbol :: img.dynsym

/-- C caller `dlsym` resolution over an OS dynamic symbol table. -/
def dlsymLookup (os : TargetOs) : List DynSymEntry → String → Option Nat
  | [], _ => none
  | e :: rest, query =>
      if (e.symName == query) && dlsymVisible os e then
        some e.addr
      else
        dlsymLookup os rest query

/-- ZABI v1 loader resolution over the `__zed_zabi_v1_manifest` table. -/
def manifestLookup : List ManifestEntry → String → Option ManifestEntry
  | [], _ => none
  | e :: rest, query =>
      if e.zedName == query then some e else manifestLookup rest query

/-- Multiplicity of a Zed symbol name inside `__zed_zabi_v1_manifest`. -/
def manifestCount : List ManifestEntry → String → Nat
  | [], _ => 0
  | e :: rest, query =>
      (if e.zedName == query then 1 else 0) + manifestCount rest query

/-! ## Section 3: Module Well-Formedness Predicates -/

/-- All source declarations have pairwise distinct `zedName`s. -/
inductive NoDupZedNames : List SourceSymbol → Prop where
  | nil : NoDupZedNames []
  | cons {s rest} :
      (∀ t ∈ rest, t.zedName ≠ s.zedName) →
      NoDupZedNames rest →
      NoDupZedNames (s :: rest)

/-- No user declaration claims the reserved `__zed_zabi_v1_manifest` symbol name. -/
def NoReservedManifestName (decls : List SourceSymbol) : Prop :=
  ∀ s ∈ decls,
    s.zedName ≠ manifestSymbolName ∧
    ∀ cName, s.attr = .exportC cName → cName ≠ manifestSymbolName

/-- Explicit `@export("c")` names do not collide with any Zed-native symbol's `zedName`. -/
def DisjointCAndNativeNames (decls : List SourceSymbol) : Prop :=
  ∀ s1 ∈ decls, ∀ s2 ∈ decls, ∀ cName,
    s1.status = .defined →
    s1.attr = .exportC cName →
    s2.status = .defined →
    s2.attr = .zedNative →
    cName ≠ s2.zedName

/-! ## Section 4: Core Visibility Gating Theorems -/

/-- Theorem 1 (Symbol-Level Iff):
    A lowered user symbol is C-dlsym-visible if and only if it is defined and
    carries explicit `@export("c")`. -/
theorem lowered_dlsymVisible_iff_exportC (os : TargetOs) (s : SourceSymbol) :
    dlsymVisible os (lowerUserSymbol os s) = true ↔ HasExportC s := by
  cases os <;> cases hst : s.status <;> cases hat : s.attr with
  | _ =>
    simp [dlsymVisible, lowerUserSymbol, HasExportC, hst, hat]

/-- Helper: `dlsymLookup` succeeds iff the table contains a matching visible entry. -/
theorem dlsymLookup_isSome_iff (os : TargetOs) (table : List DynSymEntry) (query : String) :
    (dlsymLookup os table query).isSome = true ↔
      ∃ e ∈ table, e.symName = query ∧ dlsymVisible os e = true := by
  induction table with
  | nil =>
      simp [dlsymLookup]
  | cons e rest ih =>
      simp only [dlsymLookup]
      cases h : ((e.symName == query) && dlsymVisible os e)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        constructor
        · rintro ⟨x, hx, hxn, hxv⟩
          exact ⟨x, List.mem_cons_of_mem e hx, hxn, hxv⟩
        · rintro ⟨x, hx, hxn, hxv⟩
          cases List.mem_cons.mp hx with
          | inl heq =>
              subst heq
              have htrue : ((x.symName == query) && dlsymVisible os x) = true :=
                Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hxn, hxv⟩
              rw [htrue] at h
              cases h
          | inr hmem =>
              exact ⟨x, hmem, hxn, hxv⟩
      · simp only [↓reduceIte, Option.isSome_some, true_iff]
        have ⟨hname, hvis⟩ := Bool.and_eq_true_iff.mp h
        exact ⟨e, List.mem_cons_self, beq_iff_eq.mp hname, hvis⟩

/-- Theorem 2 (User Symbol Table Iff):
    A symbol name is C-dlsym-visible in the module's user symbol table iff some
    defined declaration in `decls` carries explicit `@export("c")` with that name. -/
theorem c_dlsym_visible_in_user_table_iff_exportC
    (os : TargetOs) (decls : List SourceSymbol) (name : String) :
    (dlsymLookup os (decls.map (lowerUserSymbol os)) name).isSome = true ↔
      ∃ s ∈ decls, s.status = .defined ∧ s.attr = .exportC name := by
  rw [dlsymLookup_isSome_iff]
  constructor
  · rintro ⟨e, he, hname, hvis⟩
    rcases List.mem_map.mp he with ⟨s, hs, rfl⟩
    have hexp : HasExportC s := (lowered_dlsymVisible_iff_exportC os s).mp hvis
    rcases hexp with ⟨hst, cName, hat⟩
    have hc : cName = name := by
      simp [lowerUserSymbol, hst, hat] at hname
      exact hname
    subst hc
    exact ⟨s, hs, hst, hat⟩
  · rintro ⟨s, hs, hst, hat⟩
    refine ⟨lowerUserSymbol os s, List.mem_map.mpr ⟨s, hs, rfl⟩, ?_, ?_⟩
    · simp [lowerUserSymbol, hst, hat]
    · exact (lowered_dlsymVisible_iff_exportC os s).mpr ⟨hst, name, hat⟩

/-- Theorem 3 (Bootstrap Anchor Availability):
    The `__zed_zabi_v1_manifest` entry point is always C-dlsym-visible on every OS
    and resolves directly to `manifestAddr`. -/
theorem manifest_entry_point_always_resolvable
    (os : TargetOs) (manifestAddr : Nat) (decls : List SourceSymbol) :
    dlsymLookup os (fullDynSym (buildImage os manifestAddr decls)) manifestSymbolName =
      some manifestAddr := by
  cases os <;> simp [fullDynSym, buildImage, manifestEntryPoint, dlsymLookup, dlsymVisible]

/-- Theorem 4 (Full Image C-dlsym Characterization):
    In a complete ZABI v1 image, `dlsym` resolves `name` iff `name` is either the
    reserved `__zed_zabi_v1_manifest` anchor or an explicit defined `@export("c")` symbol. -/
theorem full_image_dlsym_visible_iff_exportC_or_manifest
    (os : TargetOs) (manifestAddr : Nat) (decls : List SourceSymbol) (name : String) :
    (dlsymLookup os (fullDynSym (buildImage os manifestAddr decls)) name).isSome = true ↔
      name = manifestSymbolName ∨
      ∃ s ∈ decls, s.status = .defined ∧ s.attr = .exportC name := by
  unfold fullDynSym buildImage
  simp only [dlsymLookup, manifestEntryPoint]
  have hvis : dlsymVisible os
      { symName := manifestSymbolName, visibility := .defaultVis, isDefined := true,
        peExported := (os == .peCoff), addr := manifestAddr } = true := by
    cases os <;> rfl
  by_cases hnm : manifestSymbolName = name
  · subst hnm
    simp [hvis]
  · have hbeq : (manifestSymbolName == name) = false := beq_false_of_ne hnm
    simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [c_dlsym_visible_in_user_table_iff_exportC]
    constructor
    · exact Or.inr
    · rintro (heq | h)
      · exact absurd heq.symm hnm
      · exact h

/-- Theorem 5 (User-Space Exact Iff):
    For any non-reserved symbol name (`name ≠ "__zed_zabi_v1_manifest"`), `name` is
    C-dlsym-visible in the full ZABI v1 image iff it carries explicit `@export("c")`. -/
theorem user_symbol_dlsym_iff_exportC
    (os : TargetOs) (manifestAddr : Nat) (decls : List SourceSymbol)
    (name : String) (hne : name ≠ manifestSymbolName) :
    (dlsymLookup os (fullDynSym (buildImage os manifestAddr decls)) name).isSome = true ↔
      ∃ s ∈ decls, s.status = .defined ∧ s.attr = .exportC name := by
  rw [full_image_dlsym_visible_iff_exportC_or_manifest]
  exact ⟨fun h => h.resolve_left hne, Or.inr⟩

/-- Theorem 6 (Non-C Symbol C-Caller Invisibility):
    Any non-C declaration whose name is not reserved and not aliased by an explicit
    `@export("c")` declaration is completely hidden from C `dlsym` callers (`none`). -/
theorem non_c_symbol_hidden_from_c_dlsym
    (os : TargetOs) (manifestAddr : Nat) (decls : List SourceSymbol) (name : String)
    (hnotRes : name ≠ manifestSymbolName)
    (hnoC : ∀ s ∈ decls, s.status = .defined → s.attr ≠ .exportC name) :
    dlsymLookup os (fullDynSym (buildImage os manifestAddr decls)) name = none := by
  cases h : dlsymLookup os (fullDynSym (buildImage os manifestAddr decls)) name with
  | none => rfl
  | some addr =>
      have hsome : (dlsymLookup os (fullDynSym (buildImage os manifestAddr decls)) name).isSome = true := by
        simp [h]
      rcases (user_symbol_dlsym_iff_exportC os manifestAddr decls name hnotRes).mp hsome with
        ⟨s, hs, hst, hat⟩
      exact absurd hat (hnoC s hs hst)

/-! ## Section 5: Unique Resolution via `__zed_zabi_v1_manifest` -/

/-- Helper: under `NoDupZedNames`, two declarations in `decls` with the same `zedName` are equal. -/
theorem noDupZedNames_eq_of_zedName_eq
    {decls : List SourceSymbol} (hnodup : NoDupZedNames decls)
    {s t : SourceSymbol} (hs : s ∈ decls) (ht : t ∈ decls) (hname : s.zedName = t.zedName) :
    s = t := by
  induction hnodup with
  | nil => cases hs
  | @cons hd rest hfresh _ ih =>
      cases List.mem_cons.mp hs with
      | inl hs_hd =>
          subst hs_hd
          cases List.mem_cons.mp ht with
          | inl ht_hd => exact ht_hd.symm
          | inr ht_rest => exact absurd hname.symm (hfresh t ht_rest)
      | inr hs_rest =>
          cases List.mem_cons.mp ht with
          | inl ht_hd =>
              subst ht_hd
              exact absurd hname (hfresh s hs_rest)
          | inr ht_rest =>
              exact ih hs_rest ht_rest

/-- Helper: every entry in `buildManifest decls` comes from a defined `zedNative` declaration. -/
theorem mem_buildManifest_iff (decls : List SourceSymbol) (e : ManifestEntry) :
    e ∈ buildManifest decls ↔
      ∃ s ∈ decls, s.status = .defined ∧ s.attr = .zedNative ∧
        e = { zedName := s.zedName, abiTag := s.abiTag, addr := s.addr } := by
  induction decls with
  | nil =>
      simp [buildManifest]
  | cons s rest ih =>
      cases hst : s.status with
      | defined =>
          cases hat : s.attr with
          | zedNative =>
              simp only [buildManifest, hst, hat, List.mem_cons]
              rw [ih]
              constructor
              · rintro (rfl | ⟨t, ht, htst, htat, heq⟩)
                · exact ⟨s, Or.inl rfl, hst, hat, rfl⟩
                · exact ⟨t, Or.inr ht, htst, htat, heq⟩
              · rintro ⟨t, ht, htst, htat, heq⟩
                cases ht with
                | inl hts => subst hts; exact Or.inl heq
                | inr hmem => exact Or.inr ⟨t, hmem, htst, htat, heq⟩
          | internal | zedRuntime | exportC _ =>
              simp only [buildManifest, hst, hat]
              rw [ih]
              constructor
              · rintro ⟨t, ht, htst, htat, heq⟩
                exact ⟨t, List.mem_cons_of_mem s ht, htst, htat, heq⟩
              · rintro ⟨t, ht, htst, htat, heq⟩
                cases List.mem_cons.mp ht with
                | inl hts => subst hts; rw [hat] at htat; cases htat
                | inr hmem => exact ⟨t, hmem, htst, htat, heq⟩
      | imported =>
          simp only [buildManifest, hst]
          rw [ih]
          constructor
          · rintro ⟨t, ht, htst, htat, heq⟩
            exact ⟨t, List.mem_cons_of_mem s ht, htst, htat, heq⟩
          · rintro ⟨t, ht, htst, htat, heq⟩
            cases List.mem_cons.mp ht with
            | inl hts => subst hts; rw [hst] at htst; cases htst
            | inr hmem => exact ⟨t, hmem, htst, htat, heq⟩

/-- Helper: if no declaration in `decls` has `zedName = query`, `manifestLookup` is `none`. -/
theorem manifestLookup_none_of_forall_ne (decls : List SourceSymbol) (query : String)
    (h : ∀ t ∈ decls, t.zedName ≠ query) :
    manifestLookup (buildManifest decls) query = none := by
  induction decls with
  | nil => rfl
  | cons s rest ih =>
      have hne : s.zedName ≠ query := h s List.mem_cons_self
      have hrest : ∀ t ∈ rest, t.zedName ≠ query := fun t ht => h t (List.mem_cons_of_mem s ht)
      cases hst : s.status <;> cases hat : s.attr <;>
        simp [buildManifest, manifestLookup, hst, hat, beq_false_of_ne hne, ih hrest]

/-- Helper: if no declaration in `decls` has `zedName = query`, `manifestCount` is `0`. -/
theorem manifestCount_zero_of_forall_ne (decls : List SourceSymbol) (query : String)
    (h : ∀ t ∈ decls, t.zedName ≠ query) :
    manifestCount (buildManifest decls) query = 0 := by
  induction decls with
  | nil => rfl
  | cons s rest ih =>
      have hne : s.zedName ≠ query := h s List.mem_cons_self
      have hrest : ∀ t ∈ rest, t.zedName ≠ query := fun t ht => h t (List.mem_cons_of_mem s ht)
      cases hst : s.status <;> cases hat : s.attr <;>
        simp [buildManifest, manifestCount, hst, hat, beq_false_of_ne hne, ih hrest]

/-- Theorem 7 (Manifest Exact Resolution & Uniqueness):
    Under `NoDupZedNames`, every defined `zedNative` declaration resolves via
    `manifestLookup` to its exact `{ zedName, abiTag, addr }` entry with multiplicity `1`. -/
theorem manifest_unique_resolution_of_zed_native
    {decls : List SourceSymbol} (hnodup : NoDupZedNames decls)
    {s : SourceSymbol} (hmem : s ∈ decls) (hnat : IsZedNative s) :
    manifestLookup (buildManifest decls) s.zedName =
      some { zedName := s.zedName, abiTag := s.abiTag, addr := s.addr } ∧
    manifestCount (buildManifest decls) s.zedName = 1 := by
  induction hnodup with
  | nil =>
      cases hmem
  | @cons hd rest hfresh _ ih =>
      cases List.mem_cons.mp hmem with
      | inl heq =>
          subst heq
          rcases hnat with ⟨hst, hat⟩
          have hzero : manifestCount (buildManifest rest) s.zedName = 0 :=
            manifestCount_zero_of_forall_ne rest s.zedName hfresh
          simp [buildManifest, manifestLookup, manifestCount, hst, hat, hzero]
      | inr htail =>
          have hne : hd.zedName ≠ s.zedName := (hfresh s htail).symm
          have ⟨hlook, hcnt⟩ := ih htail
          cases hst : hd.status <;> cases hat : hd.attr <;>
            simp [buildManifest, manifestLookup, manifestCount, hst, hat,
                  beq_false_of_ne hne, hlook, hcnt]

/-- Theorem 8 (Main ZABI v1 Isolation & Unique Manifest Resolution Theorem):
    In any well-formed ZABI v1 module image, every defined non-C Zed-native symbol is:
      (a) completely hidden from C `dlsym` callers (`none`),
      (b) resolvable via `__zed_zabi_v1_manifest` to its exact descriptor,
      (c) present in `__zed_zabi_v1_manifest` with strict multiplicity 1, and
      (d) uniquely matched by any manifest entry sharing its name. -/
theorem zed_native_hidden_from_c_and_resolvable_via_manifest
    (os : TargetOs) (manifestAddr : Nat) {decls : List SourceSymbol}
    (hnodup : NoDupZedNames decls)
    (hnoRes : NoReservedManifestName decls)
    (hdisj  : DisjointCAndNativeNames decls)
    {s : SourceSymbol} (hmem : s ∈ decls) (hnat : IsZedNative s) :
    let img := buildImage os manifestAddr decls
    dlsymLookup os (fullDynSym img) s.zedName = none ∧
    manifestLookup img.manifest s.zedName =
      some { zedName := s.zedName, abiTag := s.abiTag, addr := s.addr } ∧
    manifestCount img.manifest s.zedName = 1 ∧
    ∀ e ∈ img.manifest, e.zedName = s.zedName →
      e = { zedName := s.zedName, abiTag := s.abiTag, addr := s.addr } := by
  intro img
  have hnotRes : s.zedName ≠ manifestSymbolName := (hnoRes s hmem).1
  have hnoC : ∀ t ∈ decls, t.status = .defined → t.attr ≠ .exportC s.zedName := by
    intro t ht htst htat
    exact hdisj t ht s hmem s.zedName htst htat hnat.1 hnat.2 rfl
  have hdlsym : dlsymLookup os (fullDynSym img) s.zedName = none :=
    non_c_symbol_hidden_from_c_dlsym os manifestAddr decls s.zedName hnotRes hnoC
  have ⟨hlook, hcnt⟩ := manifest_unique_resolution_of_zed_native hnodup hmem hnat
  refine ⟨hdlsym, hlook, hcnt, ?_⟩
  intro e he hname
  rcases (mem_buildManifest_iff decls e).mp he with ⟨t, ht, _, _, rfl⟩
  have hts : t = s := noDupZedNames_eq_of_zedName_eq hnodup ht hmem hname
  subst hts
  rfl

/-- Theorem 9 (Manifest Excludes Non-Native Declarations):
    Under `NoDupZedNames`, any declaration that is not a defined `zedNative` symbol
    (including `internal`, `zedRuntime`, `imported`, and `@export("c")` symbols) is
    absent from `__zed_zabi_v1_manifest`. -/
theorem manifest_excludes_non_native
    {decls : List SourceSymbol} (hnodup : NoDupZedNames decls)
    {s : SourceSymbol} (hmem : s ∈ decls) (hnotNat : ¬ IsZedNative s) :
    manifestLookup (buildManifest decls) s.zedName = none := by
  induction hnodup with
  | nil => cases hmem
  | @cons hd rest hfresh _ ih =>
      cases List.mem_cons.mp hmem with
      | inl heq =>
          subst heq
          have hnone : manifestLookup (buildManifest rest) s.zedName = none :=
            manifestLookup_none_of_forall_ne rest s.zedName hfresh
          cases hst : s.status with
          | defined =>
              cases hat : s.attr with
              | zedNative => exact absurd ⟨hst, hat⟩ hnotNat
              | internal | zedRuntime | exportC _ =>
                  simp [buildManifest, hst, hat, hnone]
          | imported =>
              simp [buildManifest, hst, hnone]
      | inr htail =>
          have hne : hd.zedName ≠ s.zedName := (hfresh s htail).symm
          have hrec := ih htail
          cases hst : hd.status <;> cases hat : hd.attr <;>
            simp [buildManifest, manifestLookup, hst, hat, beq_false_of_ne hne, hrec]

/-! ## Section 6: Cross-OS Invariance (ELF / Mach-O / PE-COFF) -/

/-- Helper: `dlsymLookup` on user tables is invariant across ELF, Mach-O, and PE/COFF. -/
theorem user_dlsymLookup_os_invariant
    (os1 os2 : TargetOs) (decls : List SourceSymbol) (query : String) :
    dlsymLookup os1 (decls.map (lowerUserSymbol os1)) query =
      dlsymLookup os2 (decls.map (lowerUserSymbol os2)) query := by
  induction decls with
  | nil => rfl
  | cons s rest ih =>
      cases os1 <;> cases os2 <;> cases hst : s.status <;> cases hat : s.attr <;>
        simp [dlsymLookup, dlsymVisible, lowerUserSymbol, hst, hat, ih]

/-- Theorem 10 (Cross-OS C-dlsym Resolution Invariance):
    C `dlsym` resolution on a ZABI v1 image produces the exact same result across
    ELF, Mach-O, and PE/COFF targets. -/
theorem dlsym_lookup_os_invariant
    (os1 os2 : TargetOs) (manifestAddr : Nat) (decls : List SourceSymbol) (query : String) :
    dlsymLookup os1 (fullDynSym (buildImage os1 manifestAddr decls)) query =
      dlsymLookup os2 (fullDynSym (buildImage os2 manifestAddr decls)) query := by
  unfold fullDynSym buildImage
  simp only [dlsymLookup, manifestEntryPoint]
  have hv1 : dlsymVisible os1
      { symName := manifestSymbolName, visibility := .defaultVis, isDefined := true,
        peExported := (os1 == .peCoff), addr := manifestAddr } = true := by
    cases os1 <;> rfl
  have hv2 : dlsymVisible os2
      { symName := manifestSymbolName, visibility := .defaultVis, isDefined := true,
        peExported := (os2 == .peCoff), addr := manifestAddr } = true := by
    cases os2 <;> rfl
  simp only [hv1, hv2, Bool.and_true]
  by_cases h : (manifestSymbolName == query) = true
  · simp [h]
  · simp [h, user_dlsymLookup_os_invariant os1 os2 decls query]

/-! ## Section 7: Counterexample & Fail-Closed Rejection Properties -/

/-- Counterexample backend: omits ZABI v1 default-hidden gating and exports
    `zedNative` symbols with `defaultVis` / `peExported := true`. -/
def unsafeUngatedLower (os : TargetOs) (s : SourceSymbol) : DynSymEntry :=
  match s.status, s.attr with
  | .defined, .zedNative =>
      { symName    := s.zedName
        visibility := .defaultVis
        isDefined  := true
        peExported := (os == .peCoff)
        addr       := s.addr }
  | _, _ => lowerUserSymbol os s

/-- Concrete witness module containing one `@export("c")` symbol, one Zed-native
    symbol, one internal helper, and one imported `@export("c")` symbol. -/
def witnessDecls : List SourceSymbol :=
  [ { zedName := "ffi::c_add",       abiTag := 101, attr := .exportC "zed_c_add", status := .defined,  addr := 0x1000 }
  , { zedName := "math::vec::dot",   abiTag := 202, attr := .zedNative,           status := .defined,  addr := 0x2000 }
  , { zedName := "math::vec::inner", abiTag := 303, attr := .internal,            status := .defined,  addr := 0x3000 }
  , { zedName := "libc::strlen",     abiTag := 404, attr := .exportC "strlen",    status := .imported, addr := 0x4000 }
  ]

/-- Theorem 11 (Counterexample — Dropping Visibility Gating Leaks Zed-Native Symbols):
    Without ZABI v1 visibility gating, `math::vec::dot` leaks to C `dlsym`, whereas
    ZABI v1 `buildImage` hides it from C `dlsym` and resolves it via `__zed_zabi_v1_manifest`. -/
theorem counterexample_ungated_lowering_leaks_zed_native :
    dlsymLookup .elf (witnessDecls.map (unsafeUngatedLower .elf)) "math::vec::dot" = some 0x2000 ∧
    dlsymLookup .elf (fullDynSym (buildImage .elf 0x9000 witnessDecls)) "math::vec::dot" = none ∧
    manifestLookup (buildImage .elf 0x9000 witnessDecls).manifest "math::vec::dot" =
      some { zedName := "math::vec::dot", abiTag := 202, addr := 0x2000 } := by
  decide

/-- Theorem 12 (Rejection — Imported `@export("c")` Is Never Exported to C `dlsym`):
    Even when an external import carries `@export("c")`, ZABI v1 refuses to expose
    it in the module's C `dlsym` table, while defined `@export("c")` symbols resolve. -/
theorem counterexample_imported_exportC_rejected_from_dlsym :
    dlsymLookup .elf (fullDynSym (buildImage .elf 0x9000 witnessDecls)) "strlen" = none ∧
    dlsymLookup .peCoff (fullDynSym (buildImage .peCoff 0x9000 witnessDecls)) "strlen" = none ∧
    dlsymLookup .elf (fullDynSym (buildImage .elf 0x9000 witnessDecls)) "zed_c_add" = some 0x1000 ∧
    dlsymLookup .peCoff (fullDynSym (buildImage .peCoff 0x9000 witnessDecls)) "zed_c_add" = some 0x1000 := by
  decide

/-- Duplicate Zed-native declaration list violating `NoDupZedNames`. -/
def duplicateNativeDecls : List SourceSymbol :=
  [ { zedName := "math::vec::dot", abiTag := 202, attr := .zedNative, status := .defined, addr := 0x2000 }
  , { zedName := "math::vec::dot", abiTag := 203, attr := .zedNative, status := .defined, addr := 0x2100 }
  ]

/-- Theorem 13 (Counterexample — Duplicate Zed-Native Names Break Unique Resolution):
    Violating `NoDupZedNames` yields manifest multiplicity `2 ≠ 1`, proving that
    name-uniqueness is necessary for unambiguous resolution via `__zed_zabi_v1_manifest`. -/
theorem counterexample_duplicate_zed_name_breaks_uniqueness :
    manifestCount (buildManifest duplicateNativeDecls) "math::vec::dot" = 2 ∧
    ¬ NoDupZedNames duplicateNativeDecls := by
  constructor
  · decide
  · intro h
    cases h with
    | cons hfresh _ =>
        exact hfresh
          { zedName := "math::vec::dot", abiTag := 203, attr := .zedNative,
            status := .defined, addr := 0x2100 }
          List.mem_cons_self
          rfl

end ZedVerify.ZabiVisibilityIsolation
