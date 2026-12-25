/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex P0 F1 & P1 F2 — Per-Module Alpha-Renaming Isolation, Selective/Qualified
  Import Disambiguation, Nested Path Precedence, Hash-Pin Validation, and
  Byte-Exact Origin Span Bijection.

  Targets:
    - `zed/selfhost/zedc_full/workspace_link.zed`
    - `zed/selfhost/zedc_full/workspace_link_scope.zed`
    - `zed/selfhost/zedc_full/workspace_link_spans.zed`
    - `zed/selfhost/zedc_full/workspace_link_walk.zed`
    - `zed/selfhost/zedc_full/workspace_loader_pins.zed`
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexF1F2ModuleScopeSpanSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. Per-Module Alpha-Renaming Isolation (`zm<modIdx>__<name>`):
       - Non-entry modules qualify all top-level declarations (`local` and `pub`);
         entry modules qualify `local` declarations while preserving `pub` entrypoints.
       - Distinct modules occupy strictly disjoint renamed namespaces; `local`
         declarations never collide across modules or with entrypoints.
       - Alpha-renaming any `local` declaration leaves `pub` export tables invariant.
    2. Selective & Qualified Import Disambiguation with Local Shadowing:
       - Inner binders (`shadowed`) strictly block both unqualified and qualified
         alias rewrites.
       - Own-module declarations take precedence over selective imports.
       - Selective imports and qualified aliases disambiguate identically named
         `pub` symbols across distinct modules while blocking all cross-module
         `local` leaks.
    3. Nested Path Precedence & Normalized Root Resolution:
       - `probeModUnderRoot` enforces `<root>/<segs>.zed` before `<root>/<segs>/lib.zed`.
       - `resolveModTarget` enforces strict 4-tier root precedence:
         manifest `depRoots` > `libzedRoot` > active dependency `curPkgRoot` > workspace `baseDir`.
       - POSIX root path join never synthesizes UNC `//` prefixes.
    4. Strict Inline `@hash` Pin & Fail-Closed Manifest Validation:
       - `verifyInlinePinsStrict` returns empty mismatches iff every pinned import
         matches its target unit's `export_address` digest.
       - Tampered digests and missing pinned targets are always rejected; NUL bytes
         in manifest text fail closed.
    5. Byte-Exact Origin Span Bijection & 1-Based Line/Column Soundness:
       - `buildDeltas` on sorted non-overlapping bounded edits produces `WellFormedDeltas`.
       - Exact left- and right-inverse bijection between `forwardPos` and `mapRelPosLoop`
         on all unmodified source bytes.
       - Exact collapse of interior edited bytes to `[ed.origStart, ed.origEnd]`.
       - Unique module ownership recovery across disjoint `LinkedWorkspace` slices.
       - 1-based `(line, col)` invariants and exact newline/non-newline transitions.
    6. Master Composition Theorem & Six Constructive Negative-Control Counterexamples.
-/

namespace CodexF1F2ModuleScopeSpanSound

/-! ## Section 1: Per-Module Alpha-Renaming Isolation -/

/-- Visibility of a top-level declaration in a Zed module. -/
inductive Visibility where
  | pub
  | local_
  deriving DecidableEq, Repr

/-- Top-level declaration carrying a symbol identifier and visibility. -/
structure TopDecl where
  sym : Nat
  vis : Visibility
  deriving DecidableEq, Repr

/-- Linked symbol name produced by `record_top_decl` in `workspace_link.zed`.
    `entryPub s` represents an unprefixed public entrypoint in the entry module;
    `modQualified m s` represents `zm<m>__<s>`. -/
inductive LinkedSym where
  | entryPub (sym : Nat)
  | modQualified (modIdx : Nat) (sym : Nat)
  deriving DecidableEq, Repr

/-- Concrete string prefix formatter matching `workspace_link.zed` (`zm<modIdx>__<name>`). -/
def mangleString (modIdx : Nat) (name : String) : String :=
  "zm" ++ toString modIdx ++ "__" ++ name

/-- Exact symbol-renaming rule from `record_top_decl`:
    non-entry modules qualify all declarations; the entry module qualifies `local`
    declarations while preserving public entrypoints. -/
def linkedSymFor (modIdx : Nat) (isEntry : Bool) (d : TopDecl) : LinkedSym :=
  if !isEntry || d.vis == .local_ then
    .modQualified modIdx d.sym
  else
    .entryPub d.sym

/-- Lookup a declaration's linked symbol in a module's own rename table. -/
def collectOwnMap (modIdx : Nat) (isEntry : Bool) : List TopDecl → Nat → Option LinkedSym
  | [], _ => none
  | d :: ds, s =>
      if d.sym == s then some (linkedSymFor modIdx isEntry d)
      else collectOwnMap modIdx isEntry ds s

/-- Lookup a declaration's linked symbol in a module's public export table
    (strictly excluding all `local_` declarations). -/
def collectPubExports (modIdx : Nat) (isEntry : Bool) : List TopDecl → Nat → Option LinkedSym
  | [], _ => none
  | d :: ds, s =>
      match d.vis with
      | .local_ => collectPubExports modIdx isEntry ds s
      | .pub =>
          if d.sym == s then some (linkedSymFor modIdx isEntry d)
          else collectPubExports modIdx isEntry ds s

/-- Alpha-rename a single `local_` declaration `oldSym ↦ newSym` in a module's declaration list. -/
def renameLocalDecl (oldSym newSym : Nat) : TopDecl → TopDecl
  | d =>
      if d.vis == .local_ && d.sym == oldSym then
        { d with sym := newSym }
      else
        d

/-- Theorem 1: Concrete mangled prefixes for distinct module indices are distinct. -/
theorem mangle_string_distinct_witness :
    mangleString 0 "helper" ≠ mangleString 1 "helper" := by
  decide

/-- Theorem 2: Within any single module, distinct declaration symbols map to distinct `LinkedSym`s. -/
theorem linkedSym_injective_same_mod (modIdx : Nat) (isEntry : Bool) (d1 d2 : TopDecl)
    (h : linkedSymFor modIdx isEntry d1 = linkedSymFor modIdx isEntry d2) :
    d1.sym = d2.sym := by
  unfold linkedSymFor at h
  cases isEntry <;> cases h1 : d1.vis <;> cases h2 : d2.vis <;> simp [h1, h2] at h <;> exact h

/-- Theorem 3: Any two distinct non-entry modules have strictly disjoint `LinkedSym` namespaces,
    preventing collisions for both `local` and unimported `pub` declarations. -/
theorem linkedSym_disjoint_across_non_entry_mods (m1 m2 : Nat) (hne : m1 ≠ m2)
    (d1 d2 : TopDecl) :
    linkedSymFor m1 false d1 ≠ linkedSymFor m2 false d2 := by
  unfold linkedSymFor
  simp only [Bool.not_false, Bool.true_or, ↓reduceIte, ne_eq, LinkedSym.modQualified.injEq, not_and]
  intro hm
  exact False.elim (hne hm)

/-- Theorem 4: Any `local_` declaration in module `m1` can never collide with any declaration
    in a distinct module `m2 ≠ m1`, even if one of the modules is the entry module. -/
theorem linkedSym_local_disjoint_across_all_mods (m1 m2 : Nat) (hne : m1 ≠ m2)
    (e1 e2 : Bool) (d1 d2 : TopDecl) (hloc : d1.vis = .local_) :
    linkedSymFor m1 e1 d1 ≠ linkedSymFor m2 e2 d2 := by
  have h1 : linkedSymFor m1 e1 d1 = .modQualified m1 d1.sym := by
    unfold linkedSymFor; simp [hloc]
  rw [h1]
  unfold linkedSymFor
  split
  · intro heq
    injection heq with hm _
    exact hne hm
  · intro heq
    cases heq

/-- Theorem 5: In the entry module, public declarations stay unprefixed entrypoints while
    `local_` declarations are strictly isolated under `modQualified`. -/
theorem entry_pub_preserved_local_isolated (modIdx : Nat) (sPub sLoc : Nat) :
    linkedSymFor modIdx true { sym := sPub, vis := .pub } = .entryPub sPub ∧
    linkedSymFor modIdx true { sym := sLoc, vis := .local_ } = .modQualified modIdx sLoc ∧
    linkedSymFor modIdx true { sym := sPub, vis := .pub } ≠
      linkedSymFor modIdx true { sym := sLoc, vis := .local_ } := by
  unfold linkedSymFor
  simp

/-- Theorem 6: `collectPubExports` never exports a symbol that is only declared `local_`. -/
theorem pub_exports_excludes_locals (modIdx : Nat) (isEntry : Bool)
    (decls : List TopDecl) (s : Nat)
    (hNoPub : ∀ d ∈ decls, d.sym = s → d.vis = .local_) :
    collectPubExports modIdx isEntry decls s = none := by
  induction decls with
  | nil => rfl
  | cons d ds ih =>
      simp only [collectPubExports]
      cases hv : d.vis with
      | local_ =>
          exact ih (fun x hx hxs => hNoPub x (List.mem_cons_of_mem d hx) hxs)
      | pub =>
          have hne : d.sym ≠ s := by
            intro heq
            have hloc := hNoPub d (List.mem_cons_self ..) heq
            rw [hv] at hloc
            cases hloc
          have hbeq : (d.sym == s) = false := beq_false_of_ne hne
          rw [hbeq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (fun x hx hxs => hNoPub x (List.mem_cons_of_mem d hx) hxs)

/-- Theorem 7: Alpha-renaming any `local_` declaration inside a module preserves its
    entire public export map identically. -/
theorem alpha_rename_local_preserves_pub_exports (modIdx : Nat) (isEntry : Bool)
    (decls : List TopDecl) (oldSym newSym q : Nat) :
    collectPubExports modIdx isEntry (decls.map (renameLocalDecl oldSym newSym)) q =
      collectPubExports modIdx isEntry decls q := by
  induction decls with
  | nil => rfl
  | cons d ds ih =>
      cases hv : d.vis with
      | local_ =>
          simp only [List.map_cons, renameLocalDecl, hv, beq_self_eq_true, Bool.true_and]
          split
          · simp only [collectPubExports, hv]
            exact ih
          · simp only [collectPubExports, hv]
            exact ih
      | pub =>
          have hneVis : (Visibility.pub == Visibility.local_) = false := rfl
          simp only [List.map_cons, renameLocalDecl, hv, hneVis, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, collectPubExports]
          split
          · rfl
          · exact ih

/-! ## Section 2: Selective & Qualified Import Disambiguation with Local Shadowing -/

/-- A selective import binding `sym` from `targetMod`. -/
structure SelectiveBinding where
  sym : Nat
  targetMod : Nat
  deriving DecidableEq, Repr

/-- A unit-alias import binding `aliasName` to `targetMod`. -/
structure UnitAliasBinding where
  aliasName : Nat
  targetMod : Nat
  deriving DecidableEq, Repr

/-- Identifier reference site in module source: unqualified `sym` or qualified `alias.sym`. -/
inductive ExprRef where
  | unqual (sym : Nat)
  | qual (aliasName : Nat) (sym : Nat)
  deriving DecidableEq, Repr

/-- Per-module scope context matching `ModScopeCtx` in `workspace_link_scope.zed`. -/
structure ModScopeCtx where
  modIdx : Nat
  ownMap : Nat → Option LinkedSym
  selectiveImports : List SelectiveBinding
  unitAliases : List UnitAliasBinding
  pubExports : Nat → Nat → Option LinkedSym

/-- Look up the target module of a selective import for `sym`. -/
def findSelectiveTarget (s : Nat) : List SelectiveBinding → Option Nat
  | [] => none
  | b :: bs => if b.sym == s then some b.targetMod else findSelectiveTarget s bs

/-- Look up the target module of a unit alias `al`. -/
def findUnitAliasTarget (al : Nat) : List UnitAliasBinding → Option Nat
  | [] => none
  | b :: bs => if b.aliasName == al then some b.targetMod else findUnitAliasTarget al bs

/-- Scope-aware reference resolution matching `workspace_link_walk.zed`:
    1. Inner local binders (`shadowed`) block rewriting unconditionally.
    2. Unqualified refs resolve own declarations first, then selective imports
       strictly gated by `pubExports`.
    3. Qualified refs resolve `aliasName` via `unitAliases`, strictly gated by `pubExports`. -/
def resolveRef (ctx : ModScopeCtx) (shadowed : List Nat) : ExprRef → Option LinkedSym
  | .unqual s =>
      if s ∈ shadowed then
        none
      else
        match ctx.ownMap s with
        | some k => some k
        | none =>
            match findSelectiveTarget s ctx.selectiveImports with
            | some targetMod => ctx.pubExports targetMod s
            | none => none
  | .qual al s =>
      if al ∈ shadowed then
        none
      else
        match findUnitAliasTarget al ctx.unitAliases with
        | some targetMod => ctx.pubExports targetMod s
        | none => none

/-- Workspace-wide public export table is valid iff every exported symbol comes strictly
    from `pub` declarations of that module. -/
def PubExportsSound (modDecls : Nat → Bool × List TopDecl)
    (pubExports : Nat → Nat → Option LinkedSym) : Prop :=
  ∀ m s, pubExports m s = collectPubExports m (modDecls m).1 (modDecls m).2 s

/-- Theorem 8: Local shadowing strictly blocks unqualified rewrites. -/
theorem local_shadow_blocks_unqual_rewrite (ctx : ModScopeCtx) (shadowed : List Nat)
    (s : Nat) (hmem : s ∈ shadowed) :
    resolveRef ctx shadowed (.unqual s) = none := by
  simp [resolveRef, hmem]

/-- Theorem 9: Local shadowing strictly blocks qualified alias rewrites when a local
    binder has the same name as an imported module alias. -/
theorem local_shadow_blocks_qual_rewrite (ctx : ModScopeCtx) (shadowed : List Nat)
    (al s : Nat) (hmem : al ∈ shadowed) :
    resolveRef ctx shadowed (.qual al s) = none := by
  simp [resolveRef, hmem]

/-- Theorem 10: Own-module declarations take strict precedence over selective imports. -/
theorem own_decl_precedes_selective_import (ctx : ModScopeCtx) (shadowed : List Nat)
    (s : Nat) (k : LinkedSym) (hnot : s ∉ shadowed) (hown : ctx.ownMap s = some k) :
    resolveRef ctx shadowed (.unqual s) = some k := by
  simp [resolveRef, hnot, hown]

/-- Theorem 11: Selective imports disambiguate identically named `pub` symbols from
    distinct non-entry modules `m1 ≠ m2`. -/
theorem selective_import_disambiguates_same_name (ctx : ModScopeCtx) (shadowed : List Nat)
    (m1 m2 s : Nat) (hne : m1 ≠ m2)
    (hnot : s ∉ shadowed)
    (hnoOwn : ctx.ownMap s = none)
    (hsel : findSelectiveTarget s ctx.selectiveImports = some m1)
    (hpub1 : ctx.pubExports m1 s = some (.modQualified m1 s))
    (hpub2 : ctx.pubExports m2 s = some (.modQualified m2 s)) :
    resolveRef ctx shadowed (.unqual s) = some (.modQualified m1 s) ∧
    resolveRef ctx shadowed (.unqual s) ≠ ctx.pubExports m2 s := by
  simp only [resolveRef, hnot, ↓reduceIte, hnoOwn, hsel, hpub1, hpub2, true_and, ne_eq,
    Option.some.injEq, LinkedSym.modQualified.injEq, not_and]
  intro hm
  exact False.elim (hne hm)

/-- Theorem 12: Qualified unit aliases disambiguate identically named `pub` symbols
    across distinct non-entry modules `m1 ≠ m2`. -/
theorem qualified_alias_disambiguates_same_name (ctx : ModScopeCtx) (shadowed : List Nat)
    (al1 al2 m1 m2 s : Nat) (hne : m1 ≠ m2)
    (hnot1 : al1 ∉ shadowed) (hnot2 : al2 ∉ shadowed)
    (hal1 : findUnitAliasTarget al1 ctx.unitAliases = some m1)
    (hal2 : findUnitAliasTarget al2 ctx.unitAliases = some m2)
    (hpub1 : ctx.pubExports m1 s = some (.modQualified m1 s))
    (hpub2 : ctx.pubExports m2 s = some (.modQualified m2 s)) :
    resolveRef ctx shadowed (.qual al1 s) ≠ resolveRef ctx shadowed (.qual al2 s) := by
  simp only [resolveRef, hnot1, hnot2, ↓reduceIte, hal1, hal2, hpub1, hpub2, ne_eq,
    Option.some.injEq, LinkedSym.modQualified.injEq, not_and]
  intro hm
  exact False.elim (hne hm)

/-- Theorem 13: Zero cross-module `local_` leakage via selective or qualified imports. -/
theorem no_cross_module_local_leak (modDecls : Nat → Bool × List TopDecl) (ctx : ModScopeCtx)
    (shadowed : List Nat) (targetMod s : Nat)
    (hsound : PubExportsSound modDecls ctx.pubExports)
    (hOnlyLocal : ∀ d ∈ (modDecls targetMod).2, d.sym = s → d.vis = .local_) :
    (ctx.ownMap s = none →
      findSelectiveTarget s ctx.selectiveImports = some targetMod →
      resolveRef ctx shadowed (.unqual s) = none) ∧
    (∀ al, findUnitAliasTarget al ctx.unitAliases = some targetMod →
      resolveRef ctx shadowed (.qual al s) = none) := by
  have hnone : ctx.pubExports targetMod s = none := by
    rw [hsound targetMod s]
    exact pub_exports_excludes_locals targetMod (modDecls targetMod).1 (modDecls targetMod).2 s hOnlyLocal
  constructor
  · intro hnoOwn hsel
    by_cases hmem : s ∈ shadowed
    · simp [resolveRef, hmem]
    · simp [resolveRef, hmem, hnoOwn, hsel, hnone]
  · intro al hal
    by_cases hmem : al ∈ shadowed
    · simp [resolveRef, hmem]
    · simp [resolveRef, hmem, hal, hnone]

/-! ## Section 3: Nested Path Precedence & Normalized Root Resolution (F2) -/

/-- Normalized disk path representation (always directory-segmented, never raw-dot `a.b/lib.zed`). -/
inductive DiskPath where
  | filePath (root : String) (segs : List String)
  | dirLibPath (root : String) (segs : List String)
  | rootLibPath (root : String)
  deriving DecidableEq, Repr

/-- Filesystem existence oracle. -/
abbrev FsOracle := DiskPath → Bool

/-- Exact formalization of `probe_mod_under_root` in `workspace_loader_pins.zed`:
    probes `<root>/<segs>.zed` strictly before `<root>/<segs>/lib.zed`,
    or `<root>/lib.zed` when `segs` is empty. -/
def probeModUnderRoot (root : String) (segs : List String) (fs : FsOracle) : Option DiskPath :=
  match segs with
  | [] =>
      let p := DiskPath.rootLibPath root
      if fs p then some p else none
  | _ :: _ =>
      let pFile := DiskPath.filePath root segs
      if fs pFile then some pFile
      else
        let pLib := DiskPath.dirLibPath root segs
        if fs pLib then some pLib else none

/-- Default fallback path under `root` for `segs`. -/
def defaultModPath (root : String) (segs : List String) : DiskPath :=
  match segs with
  | [] => DiskPath.rootLibPath root
  | _ :: _ => DiskPath.filePath root segs

/-- Resolved module target: `(diskPath, packageRoot, isDependency)`. -/
structure ResolvedModTarget where
  diskPath : DiskPath
  pkgRoot : String
  isDep : Bool
  deriving DecidableEq, Repr

/-- Exact 4-tier precedence formalization of `resolve_mod_target` in `workspace_loader_pins.zed`:
    Tier 1: `depRoots pkg` (manifest dependency root), probing `rest` then `segs`.
    Tier 2: `libzedRoot` when `pkg == "libzed"` and `libzedRoot ≠ ""`.
    Tier 3: active dependency `curPkgRoot` (when `curIsDep && curPkgRoot ≠ baseDir`),
            probing `curPkgRoot` before falling back to `baseDir`.
    Tier 4: workspace `baseDir`. -/
def resolveModTarget
    (baseDir curPkgRoot : String) (curIsDep : Bool)
    (depRoots : String → Option String) (libzedRoot : String)
    (segs : List String) (fs : FsOracle) : ResolvedModTarget :=
  let pkg := match segs with | [] => "" | h :: _ => h
  let rest := match segs with | [] => [] | _ :: t => t
  match depRoots pkg with
  | some root =>
      let p :=
        match probeModUnderRoot root rest fs with
        | some hit1 => hit1
        | none =>
            match probeModUnderRoot root segs fs with
            | some hit2 => hit2
            | none => defaultModPath root rest
      { diskPath := p, pkgRoot := root, isDep := true }
  | none =>
      if pkg == "libzed" && libzedRoot != "" then
        let p :=
          match probeModUnderRoot libzedRoot rest fs with
          | some hit => hit
          | none => defaultModPath libzedRoot rest
        { diskPath := p, pkgRoot := libzedRoot, isDep := true }
      else if curIsDep && curPkgRoot != baseDir then
        match probeModUnderRoot curPkgRoot segs fs with
        | some hitD => { diskPath := hitD, pkgRoot := curPkgRoot, isDep := true }
        | none =>
            match probeModUnderRoot baseDir segs fs with
            | some hitB => { diskPath := hitB, pkgRoot := baseDir, isDep := false }
            | none => { diskPath := defaultModPath curPkgRoot segs, pkgRoot := curPkgRoot, isDep := true }
      else
        let p :=
          match probeModUnderRoot baseDir segs fs with
          | some hit => hit
          | none => defaultModPath baseDir segs
        { diskPath := p, pkgRoot := baseDir, isDep := false }

/-- POSIX root-safe path join matching `wl_join_path` in `workspace_loader_pins.zed`:
    prevents `"/" ++ "/" ++ rel` from turning POSIX root paths into UNC `//rel`. -/
def wlJoinPathSegs (baseIsRoot : Bool) (base rel : String) : String :=
  if baseIsRoot then
    "/" ++ rel
  else
    base ++ "/" ++ rel

/-- Theorem 14: File-before-directory precedence: when both `<root>/<segs>.zed` and
    `<root>/<segs>/lib.zed` exist for non-empty `segs`, `probeModUnderRoot` selects the file. -/
theorem probe_file_precedes_dir_lib (root : String) (h : String) (t : List String)
    (fs : FsOracle)
    (hFile : fs (.filePath root (h :: t)) = true) :
    probeModUnderRoot root (h :: t) fs = some (.filePath root (h :: t)) := by
  simp [probeModUnderRoot, hFile]

/-- Theorem 15: Directory `lib.zed` fallback: when `<root>/<segs>.zed` is absent and
    `<root>/<segs>/lib.zed` exists, `probeModUnderRoot` selects `dirLibPath`. -/
theorem probe_falls_back_to_dir_lib (root : String) (h : String) (t : List String)
    (fs : FsOracle)
    (hNoFile : fs (.filePath root (h :: t)) = false)
    (hLib : fs (.dirLibPath root (h :: t)) = true) :
    probeModUnderRoot root (h :: t) fs = some (.dirLibPath root (h :: t)) := by
  simp [probeModUnderRoot, hNoFile, hLib]

/-- Theorem 16: Tier-1 precedence: manifest `depRoots` always takes priority over
    `libzedRoot`, `curPkgRoot`, and workspace `baseDir`, and always marks `isDep = true`. -/
theorem dep_root_precedes_libzed_and_workspace
    (baseDir curPkgRoot libzedRoot pkg depRoot : String) (curIsDep : Bool)
    (rest : List String) (depRoots : String → Option String) (fs : FsOracle)
    (hDep : depRoots pkg = some depRoot) :
    let res := resolveModTarget baseDir curPkgRoot curIsDep depRoots libzedRoot (pkg :: rest) fs
    res.pkgRoot = depRoot ∧ res.isDep = true := by
  simp [resolveModTarget, hDep]

/-- Theorem 17: Tier-3 precedence: inside a dependency package (`curIsDep = true`,
    `curPkgRoot ≠ baseDir`), an existing sibling module under `curPkgRoot` takes strict
    priority over any module with the same name under workspace `baseDir`. -/
theorem cur_dep_root_precedes_workspace_base
    (baseDir curPkgRoot libzedRoot pkg : String) (rest : List String)
    (depRoots : String → Option String) (fs : FsOracle) (hitD : DiskPath)
    (hNoDep : depRoots pkg = none)
    (hNotLibzed : pkg ≠ "libzed")
    (hDiffRoot : curPkgRoot ≠ baseDir)
    (hHit : probeModUnderRoot curPkgRoot (pkg :: rest) fs = some hitD) :
    resolveModTarget baseDir curPkgRoot true depRoots libzedRoot (pkg :: rest) fs =
      { diskPath := hitD, pkgRoot := curPkgRoot, isDep := true } := by
  have h1 : (pkg == "libzed") = false := beq_false_of_ne hNotLibzed
  have h2 : (curPkgRoot != baseDir) = true := bne_iff_ne.mpr hDiffRoot
  simp [resolveModTarget, hNoDep, h1, h2, hHit]

/-- Theorem 18: Normalized file and directory-lib paths are strictly distinct and injective. -/
theorem disk_path_distinct_and_injective (r1 r2 : String) (s1 s2 : List String) :
    DiskPath.filePath r1 s1 ≠ DiskPath.dirLibPath r2 s2 ∧
    (DiskPath.filePath r1 s1 = DiskPath.filePath r2 s2 → r1 = r2 ∧ s1 = s2) ∧
    (DiskPath.dirLibPath r1 s1 = DiskPath.dirLibPath r2 s2 → r1 = r2 ∧ s1 = s2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · intro h; cases h; exact ⟨rfl, rfl⟩

/-- Theorem 19: POSIX root join never produces a double leading slash for a relative path
    that does not begin with `'/'`. -/
theorem posix_root_join_no_double_slash (rel : String)
    (hNoSlash : ¬ rel.startsWith "/") :
    ¬ (wlJoinPathSegs true "/" rel).startsWith "//" := by
  intro hDouble
  simp only [wlJoinPathSegs, ↓reduceIte] at hDouble
  have hRel : rel.startsWith "/" := by
    have h1 := hDouble
    simp only [String.startsWith] at h1 ⊢
    cases hr : rel.toList with
    | nil =>
        simp [hr] at h1
    | cons c cs =>
        simp [hr] at h1 ⊢
        exact h1
  exact hNoSlash hRel

/-! ## Section 4: Strict Inline `@hash` Pin & Fail-Closed Manifest Validation (F2) -/

/-- Cryptographic digest handle (representing BLAKE3/SHA-256 `export_address`). -/
abbrev Digest := Nat

/-- One inline import pin specification extracted by `extract_syntax_imports`. -/
structure PinSpec where
  targetMod : Nat
  expectedPin : Option Digest
  deriving DecidableEq, Repr

/-- Structured pin verification failure matching `PinMismatch` in `workspace_loader_pins.zed`. -/
inductive PinMismatch where
  | missingTarget (targetMod : Nat) (expected : Digest)
  | digestMismatch (targetMod : Nat) (expected actual : Digest)
  deriving DecidableEq, Repr

/-- Check one inline `@hash` pin against the loaded unit digest map. -/
def checkSinglePin (uMap : Nat → Option Digest) (p : PinSpec) : Option PinMismatch :=
  match p.expectedPin with
  | none => none
  | some exp =>
      match uMap p.targetMod with
      | none => some (.missingTarget p.targetMod exp)
      | some act =>
          if act == exp then none
          else some (.digestMismatch p.targetMod exp act)

/-- Strictly verify all inline `@hash` pins in a workspace (`verify_inline_pins_strict`). -/
def verifyInlinePinsStrict (uMap : Nat → Option Digest) : List PinSpec → List PinMismatch
  | [] => []
  | p :: ps =>
      match checkSinglePin uMap p with
      | none => verifyInlinePinsStrict uMap ps
      | some mm => mm :: verifyInlinePinsStrict uMap ps

/-- Fail-closed manifest validation outcome (`validate_manifest_text`). -/
inductive ManifestCheck where
  | ok
  | errNulByte
  | errUnclosedQuote
  deriving DecidableEq, Repr

/-- Scan manifest bytes for forbidden NUL byte (`0`). -/
def hasNulByte : List UInt8 → Bool
  | [] => false
  | b :: bs => if b == 0 then true else hasNulByte bs

/-- Fail-closed manifest check rejecting NUL bytes and unclosed quotes before parsing. -/
def validateManifestFailClosed (bs : List UInt8) (unclosedQuote : Bool) : ManifestCheck :=
  if hasNulByte bs then .errNulByte
  else if unclosedQuote then .errUnclosedQuote
  else .ok

/-- Theorem 20: Soundness and completeness of `verifyInlinePinsStrict`:
    zero mismatches are returned if and only if every pinned import resolves to a unit
    whose `export_address` equals the expected pin digest. -/
theorem verify_inline_pins_strict_iff (uMap : Nat → Option Digest) (pins : List PinSpec) :
    verifyInlinePinsStrict uMap pins = [] ↔
      ∀ p ∈ pins, ∀ exp, p.expectedPin = some exp → uMap p.targetMod = some exp := by
  induction pins with
  | nil =>
      simp [verifyInlinePinsStrict]
  | cons p ps ih =>
      constructor
      · intro hEmpty q hq exp hexp
        unfold verifyInlinePinsStrict at hEmpty
        cases hc : checkSinglePin uMap p with
        | some mm =>
            rw [hc] at hEmpty
            cases hEmpty
        | none =>
            rw [hc] at hEmpty
            cases hq with
            | head =>
                unfold checkSinglePin at hc
                rw [hexp] at hc
                cases hu : uMap p.targetMod with
                | none => rw [hu] at hc; cases hc
                | some act =>
                    rw [hu] at hc
                    by_cases hbeq : (act == exp) = true
                    · have heq : act = exp := beq_iff_eq.mp hbeq
                      rw [heq]
                    · simp only [hbeq] at hc
                      cases hc
            | tail _ hmem =>
                exact (ih.mp hEmpty) q hmem exp hexp
      · intro hAll
        unfold verifyInlinePinsStrict
        have hp : checkSinglePin uMap p = none := by
          unfold checkSinglePin
          cases hexp : p.expectedPin with
          | none => rfl
          | some exp =>
              have hu := hAll p (List.mem_cons_self ..) exp hexp
              simp [hu]
        rw [hp]
        exact ih.mpr (fun q hq exp hexp => hAll q (List.mem_cons_of_mem p hq) exp hexp)

/-- Theorem 21: Any tampered digest (`act ≠ exp`) on a pinned import is strictly rejected. -/
theorem tampered_digest_always_rejected (uMap : Nat → Option Digest) (pins : List PinSpec)
    (p : PinSpec) (exp act : Digest)
    (hmem : p ∈ pins) (hpin : p.expectedPin = some exp)
    (hact : uMap p.targetMod = some act) (hne : act ≠ exp) :
    verifyInlinePinsStrict uMap pins ≠ [] := by
  intro hEmpty
  have heq := (verify_inline_pins_strict_iff uMap pins).mp hEmpty p hmem exp hpin
  rw [hact] at heq
  cases heq
  exact hne rfl

/-- Theorem 22: A pinned import targeting an absent unit is strictly rejected. -/
theorem missing_pinned_target_rejected (uMap : Nat → Option Digest) (pins : List PinSpec)
    (p : PinSpec) (exp : Digest)
    (hmem : p ∈ pins) (hpin : p.expectedPin = some exp)
    (hmiss : uMap p.targetMod = none) :
    verifyInlinePinsStrict uMap pins ≠ [] := by
  intro hEmpty
  have heq := (verify_inline_pins_strict_iff uMap pins).mp hEmpty p hmem exp hpin
  rw [hmiss] at heq
  cases heq

/-- Theorem 23: Unpinned imports (`expectedPin = none`) never trigger false mismatches. -/
theorem unpinned_imports_pass_strict (uMap : Nat → Option Digest) (pins : List PinSpec)
    (hUnpinned : ∀ p ∈ pins, p.expectedPin = none) :
    verifyInlinePinsStrict uMap pins = [] := by
  apply (verify_inline_pins_strict_iff uMap pins).mpr
  intro p hmem exp hexp
  have hn := hUnpinned p hmem
  rw [hn] at hexp
  cases hexp

/-- Theorem 24: Any NUL byte anywhere in manifest text forces fail-closed `.errNulByte`. -/
theorem manifest_nul_byte_fail_closed (bs : List UInt8) (uq : Bool)
    (hNul : (0 : UInt8) ∈ bs) :
    validateManifestFailClosed bs uq = .errNulByte := by
  have hHas : hasNulByte bs = true := by
    induction bs with
    | nil => cases hNul
    | cons b rest ih =>
        unfold hasNulByte
        cases hNul with
        | head => simp
        | tail _ hmem =>
            split
            · rfl
            · exact ih hmem
  simp [validateManifestFailClosed, hHas]

/-! ## Section 5: Byte-Exact Origin Span Bijection & 1-Based Line/Column Soundness (F1) -/

/-- Single byte-span source rewrite matching `SpanEdit` in `workspace_link_spans.zed`. -/
structure SpanEdit where
  origStart : Nat
  origEnd : Nat
  replLen : Nat
  deriving DecidableEq, Repr

/-- Recorded edit-delta entry matching `SpanDelta` in `workspace_link_spans.zed`. -/
structure SpanDelta where
  linkedStart : Nat
  linkedEnd : Nat
  origStart : Nat
  origEnd : Nat
  deriving DecidableEq, Repr

/-- Precondition on a sorted, non-overlapping, bounded edit list. -/
def ValidEdits (prevOrig origLen : Nat) : List SpanEdit → Prop
  | [] => prevOrig ≤ origLen
  | e :: es =>
      prevOrig ≤ e.origStart ∧
      e.origStart ≤ e.origEnd ∧
      e.origEnd ≤ origLen ∧
      ValidEdits e.origEnd origLen es

/-- Constructive delta builder matching `wl_apply_span_edits_mapped` in `workspace_link_spans.zed`. -/
def buildDeltas (prevOrig prevLinked : Nat) : List SpanEdit → List SpanDelta
  | [] => []
  | e :: es =>
      let gap := e.origStart - prevOrig
      let lStart := prevLinked + gap
      let lEnd := lStart + e.replLen
      { linkedStart := lStart
        linkedEnd := lEnd
        origStart := e.origStart
        origEnd := e.origEnd } :: buildDeltas e.origEnd lEnd es

/-- Structural invariant of a well-formed edit-delta table:
    every unmodified gap preserves exact byte length (`linkedStart - prevLinked = origStart - prevOrig`),
    and all intervals are non-overlapping and bounded by `origLen`. -/
def WellFormedDeltas (prevOrig prevLinked origLen : Nat) : List SpanDelta → Prop
  | [] => prevOrig ≤ origLen
  | ed :: rest =>
      prevOrig ≤ ed.origStart ∧
      ed.origStart ≤ ed.origEnd ∧
      ed.origEnd ≤ origLen ∧
      prevLinked ≤ ed.linkedStart ∧
      ed.linkedStart - prevLinked = ed.origStart - prevOrig ∧
      ed.linkedStart ≤ ed.linkedEnd ∧
      WellFormedDeltas ed.origEnd ed.linkedEnd origLen rest

/-- Forward byte map: maps an original byte offset `o` to its exact byte offset in
    the linked module source. -/
def forwardPos (o prevOrig prevLinked : Nat) : List SpanDelta → Nat
  | [] => prevLinked + (o - prevOrig)
  | ed :: rest =>
      if o < ed.origStart then
        prevLinked + (o - prevOrig)
      else if o < ed.origEnd then
        ed.linkedStart
      else
        forwardPos o ed.origEnd ed.linkedEnd rest

/-- Inverse byte map matching `map_rel_pos` in `workspace_link_spans.zed`:
    maps a module-local linked byte offset `l` back to its original byte offset.
    Note that for any gap `[prevLinked, ed.linkedStart)`, `prevOrig + (l - prevLinked)`
    equals `l - (prevLinked - prevOrig)` in exact integer arithmetic. -/
def mapRelPosLoop (l prevOrig prevLinked : Nat) (isEnd : Bool) : List SpanDelta → Nat
  | [] => prevOrig + (l - prevLinked)
  | ed :: rest =>
      if !isEnd then
        if l < ed.linkedStart then
          prevOrig + (l - prevLinked)
        else if l < ed.linkedEnd then
          ed.origStart
        else
          mapRelPosLoop l ed.origEnd ed.linkedEnd false rest
      else
        if l ≤ ed.linkedStart then
          prevOrig + (l - prevLinked)
        else if l ≤ ed.linkedEnd then
          ed.origEnd
        else
          mapRelPosLoop l ed.origEnd ed.linkedEnd true rest

/-- Predicate: original byte offset `o` lies strictly outside every edited span `[origStart, origEnd)`. -/
def UnmodifiedOrig (o : Nat) : List SpanDelta → Prop
  | [] => True
  | ed :: rest => (o < ed.origStart ∨ ed.origEnd ≤ o) ∧ UnmodifiedOrig o rest

/-- Predicate: linked byte offset `l` lies strictly outside every edited span `[linkedStart, linkedEnd)`. -/
def UnmodifiedLinked (l : Nat) : List SpanDelta → Prop
  | [] => True
  | ed :: rest => (l < ed.linkedStart ∨ ed.linkedEnd ≤ l) ∧ UnmodifiedLinked l rest

/-- Theorem 25: `buildDeltas` on any sorted, non-overlapping, bounded edit list
    produces a `WellFormedDeltas` table. -/
theorem buildDeltas_wellFormed (prevOrig prevLinked origLen : Nat) (edits : List SpanEdit)
    (hv : ValidEdits prevOrig origLen edits) :
    WellFormedDeltas prevOrig prevLinked origLen (buildDeltas prevOrig prevLinked edits) := by
  induction edits generalizing prevOrig prevLinked with
  | nil =>
      exact hv
  | cons e es ih =>
      rcases hv with ⟨hpo, hoe, hlen, hrest⟩
      simp only [buildDeltas, WellFormedDeltas]
      refine ⟨hpo, hoe, hlen, Nat.le_add_right prevLinked _, ?_, Nat.le_add_right _ _, ?_⟩
      · omega
      · exact ih e.origEnd (prevLinked + (e.origStart - prevOrig) + e.replLen) hrest

/-- Theorem 26 (Left-Inverse Bijection): For every unmodified original byte offset `o`,
    mapping forward to linked source and back via `mapRelPosLoop ... false` recovers `o`
    byte-for-byte. -/
theorem origin_span_left_inverse_start (ds : List SpanDelta) (prevOrig prevLinked origLen o : Nat)
    (hwf : WellFormedDeltas prevOrig prevLinked origLen ds)
    (hge : prevOrig ≤ o)
    (hunmod : UnmodifiedOrig o ds) :
    mapRelPosLoop (forwardPos o prevOrig prevLinked ds) prevOrig prevLinked false ds = o := by
  induction ds generalizing prevOrig prevLinked with
  | nil =>
      simp only [forwardPos, mapRelPosLoop]
      omega
  | cons ed rest ih =>
      rcases hwf with ⟨hpo, hoe, hlen, hpl, hgap, hle, hwfRest⟩
      rcases hunmod with ⟨hOut, hRestUnmod⟩
      unfold forwardPos
      by_cases hlt : o < ed.origStart
      · simp only [hlt, ↓reduceIte]
        have hlLt : prevLinked + (o - prevOrig) < ed.linkedStart := by omega
        simp only [mapRelPosLoop, Bool.not_false, ↓reduceIte, hlLt]
        omega
      · have hoGeEnd : ed.origEnd ≤ o := by
          cases hOut with
          | inl h => exact False.elim (hlt h)
          | inr h => exact h
        have hNotLtEnd : ¬ (o < ed.origEnd) := by omega
        simp only [hlt, hNotLtEnd, ↓reduceIte]
        -- Show forwardPos o ed.origEnd ed.linkedEnd rest ≥ ed.linkedEnd
        have hFwdGe : ∀ (ds' : List SpanDelta) (po pl ol : Nat),
            WellFormedDeltas po pl ol ds' → po ≤ o → pl ≤ forwardPos o po pl ds' := by
          intro ds'
          induction ds' with
          | nil =>
              intro po pl ol _ _
              simp only [forwardPos]
              exact Nat.le_add_right pl _
          | cons d' r' ihr' =>
              intro po pl ol hwf' hpo'
              rcases hwf' with ⟨h1, h2, h3, h4, h5, h6, h7⟩
              unfold forwardPos
              split
              · exact Nat.le_add_right pl _
              · split
                · exact h4
                · rename_i hge1 hge2
                  have hrec := ihr' d'.origEnd d'.linkedEnd ol h7 (by omega)
                  omega
        have hfGe : ed.linkedEnd ≤ forwardPos o ed.origEnd ed.linkedEnd rest :=
          hFwdGe rest ed.origEnd ed.linkedEnd origLen hwfRest hoGeEnd
        have hNotLtS : ¬ (forwardPos o ed.origEnd ed.linkedEnd rest < ed.linkedStart) := by omega
        have hNotLtE : ¬ (forwardPos o ed.origEnd ed.linkedEnd rest < ed.linkedEnd) := by omega
        simp only [mapRelPosLoop, Bool.not_false, ↓reduceIte, hNotLtS, hNotLtE]
        exact ih ed.origEnd ed.linkedEnd hwfRest hoGeEnd hRestUnmod

/-- Theorem 27 (Right-Inverse Bijection): For every unmodified linked byte offset `l`,
    mapping back to original source via `mapRelPosLoop ... false` and forward again
    recovers `l` byte-for-byte. -/
theorem origin_span_right_inverse_start (ds : List SpanDelta) (prevOrig prevLinked origLen l : Nat)
    (hwf : WellFormedDeltas prevOrig prevLinked origLen ds)
    (hge : prevLinked ≤ l)
    (hunmod : UnmodifiedLinked l ds) :
    forwardPos (mapRelPosLoop l prevOrig prevLinked false ds) prevOrig prevLinked ds = l := by
  induction ds generalizing prevOrig prevLinked with
  | nil =>
      simp only [mapRelPosLoop, forwardPos]
      omega
  | cons ed rest ih =>
      rcases hwf with ⟨hpo, hoe, hlen, hpl, hgap, hle, hwfRest⟩
      rcases hunmod with ⟨hOut, hRestUnmod⟩
      unfold mapRelPosLoop
      simp only [Bool.not_false, ↓reduceIte]
      by_cases hlt : l < ed.linkedStart
      · simp only [hlt, ↓reduceIte]
        have hoLt : prevOrig + (l - prevLinked) < ed.origStart := by omega
        simp only [forwardPos, hoLt, ↓reduceIte]
        omega
      · have hlGeEnd : ed.linkedEnd ≤ l := by
          cases hOut with
          | inl h => exact False.elim (hlt h)
          | inr h => exact h
        have hNotLtEnd : ¬ (l < ed.linkedEnd) := by omega
        simp only [hlt, hNotLtEnd, ↓reduceIte]
        have hMapGe : ∀ (ds' : List SpanDelta) (po pl ol : Nat),
            WellFormedDeltas po pl ol ds' → pl ≤ l → po ≤ mapRelPosLoop l po pl false ds' := by
          intro ds'
          induction ds' with
          | nil =>
              intro po pl ol _ _
              simp only [mapRelPosLoop]
              exact Nat.le_add_right po _
          | cons d' r' ihr' =>
              intro po pl ol hwf' hpl'
              rcases hwf' with ⟨h1, h2, h3, h4, h5, h6, h7⟩
              unfold mapRelPosLoop
              simp only [Bool.not_false, ↓reduceIte]
              split
              · exact Nat.le_add_right po _
              · split
                · exact h1
                · rename_i hge1 hge2
                  have hrec := ihr' d'.origEnd d'.linkedEnd ol h7 (by omega)
                  omega
        have hmGe : ed.origEnd ≤ mapRelPosLoop l ed.origEnd ed.linkedEnd false rest :=
          hMapGe rest ed.origEnd ed.linkedEnd origLen hwfRest hlGeEnd
        have hNotLtOS : ¬ (mapRelPosLoop l ed.origEnd ed.linkedEnd false rest < ed.origStart) := by omega
        have hNotLtOE : ¬ (mapRelPosLoop l ed.origEnd ed.linkedEnd false rest < ed.origEnd) := by omega
        simp only [forwardPos, hNotLtOS, hNotLtOE, ↓reduceIte]
        exact ih ed.origEnd ed.linkedEnd hwfRest hlGeEnd hRestUnmod

/-- Theorem 28 (Interior Edit Start Collapse): Any linked byte offset `l` inside an edited
    span `[ed.linkedStart, ed.linkedEnd)` maps its start anchor strictly to `ed.origStart`. -/
theorem origin_span_edit_start_maps_exact (ed : SpanDelta) (rest : List SpanDelta)
    (prevOrig prevLinked l : Nat)
    (hlo : ed.linkedStart ≤ l) (hhi : l < ed.linkedEnd) :
    mapRelPosLoop l prevOrig prevLinked false (ed :: rest) = ed.origStart := by
  have hNotLt : ¬ (l < ed.linkedStart) := by omega
  simp [mapRelPosLoop, hNotLt, hhi]

/-- Theorem 29 (Interior Edit End Collapse): Any linked byte offset `l` in `(ed.linkedStart, ed.linkedEnd]`
    maps its end anchor strictly to `ed.origEnd`. -/
theorem origin_span_edit_end_maps_exact (ed : SpanDelta) (rest : List SpanDelta)
    (prevOrig prevLinked l : Nat)
    (hlo : ed.linkedStart < l) (hhi : l ≤ ed.linkedEnd) :
    mapRelPosLoop l prevOrig prevLinked true (ed :: rest) = ed.origEnd := by
  have hNotLe : ¬ (l ≤ ed.linkedStart) := by omega
  simp [mapRelPosLoop, hNotLe, hhi]

/-- Per-module linked slice inside a `LinkedWorkspace`. -/
structure LinkedModSlice where
  modIdx : Nat
  linkedStart : Nat
  linkedEnd : Nat
  origLen : Nat
  deltas : List SpanDelta
  deriving DecidableEq, Repr

/-- Strictly disjoint, ascending module slices inside a concatenated `LinkedWorkspace`. -/
def DisjointSlices (minStart : Nat) : List LinkedModSlice → Prop
  | [] => True
  | s :: rest =>
      minStart ≤ s.linkedStart ∧
      s.linkedStart ≤ s.linkedEnd ∧
      DisjointSlices (s.linkedEnd + 1) rest

/-- Find the owning module slice for a linked byte offset `pos`
    (matching `map_linked_span_to_origin` in `workspace_link_spans.zed`). -/
def findOwningSlice (pos : Nat) : List LinkedModSlice → Option LinkedModSlice
  | [] => none
  | s :: rest =>
      if s.linkedStart ≤ pos && pos ≤ s.linkedEnd then some s
      else findOwningSlice pos rest

/-- Helper: every slice in a `DisjointSlices minStart` list has `minStart ≤ s.linkedStart`. -/
theorem disjoint_slices_lower_bound (slices : List LinkedModSlice) (minStart : Nat)
    (hd : DisjointSlices minStart slices) (m : LinkedModSlice) (hmem : m ∈ slices) :
    minStart ≤ m.linkedStart := by
  induction slices generalizing minStart with
  | nil => cases hmem
  | cons s rest ih =>
      rcases hd with ⟨hmin, hle, hrest⟩
      cases hmem with
      | head => exact hmin
      | tail _ hmemRest =>
          have h1 := ih (s.linkedEnd + 1) hrest hmemRest
          omega

/-- Theorem 30 (Unique Module Ownership Recovery): For any disjoint `LinkedWorkspace`,
    every linked byte offset inside module `m`'s slice uniquely recovers `m`. -/
theorem findOwningSlice_unique (slices : List LinkedModSlice) (minStart pos : Nat)
    (m : LinkedModSlice)
    (hd : DisjointSlices minStart slices)
    (hmem : m ∈ slices)
    (hlo : m.linkedStart ≤ pos) (hhi : pos ≤ m.linkedEnd) :
    findOwningSlice pos slices = some m := by
  induction slices generalizing minStart with
  | nil => cases hmem
  | cons s rest ih =>
      rcases hd with ⟨hmin, hsle, hrest⟩
      unfold findOwningSlice
      cases hmem with
      | head =>
          have hcond : (m.linkedStart ≤ pos && pos ≤ m.linkedEnd) = true := by
            simp [hlo, hhi]
          rw [hcond]
          rfl
      | tail _ hmemRest =>
          have hmGe : s.linkedEnd + 1 ≤ m.linkedStart :=
            disjoint_slices_lower_bound rest (s.linkedEnd + 1) hrest m hmemRest
          have hNotInS : ¬ (pos ≤ s.linkedEnd) := by omega
          have hcond : (s.linkedStart ≤ pos && pos ≤ s.linkedEnd) = false := by
            simp [hNotInS]
          rw [hcond]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (s.linkedEnd + 1) hrest hmemRest

/-- Single-byte transition of 1-based `(line, col)` computation (`wl_byte_offset_to_line_col`). -/
def lineColStep (st : Nat × Nat) (b : UInt8) : Nat × Nat :=
  if b == 10 then (st.1 + 1, 1) else (st.1, st.2 + 1)

/-- Exact 1-based `(line, col)` at UTF-8 byte offset `off` in byte list `bs`. -/
def byteOffsetToLineCol (bs : List UInt8) (off : Nat) : Nat × Nat :=
  (bs.take off).foldl lineColStep (1, 1)

/-- Helper: folding `lineColStep` preserves the 1-based invariant `line ≥ 1 ∧ col ≥ 1`. -/
theorem foldl_lineColStep_pos (bs : List UInt8) (st : Nat × Nat)
    (h1 : 1 ≤ st.1) (h2 : 1 ≤ st.2) :
    1 ≤ (bs.foldl lineColStep st).1 ∧ 1 ≤ (bs.foldl lineColStep st).2 := by
  induction bs generalizing st with
  | nil => exact ⟨h1, h2⟩
  | cons b rest ih =>
      simp only [List.foldl_cons]
      unfold lineColStep
      split
      · exact ih (st.1 + 1, 1) (by omega) (by omega)
      · exact ih (st.1, st.2 + 1) h1 (by omega)

/-- Theorem 31: `byteOffsetToLineCol` always yields 1-based `line ≥ 1` and `col ≥ 1`. -/
theorem byteOffsetToLineCol_one_based (bs : List UInt8) (off : Nat) :
    1 ≤ (byteOffsetToLineCol bs off).1 ∧ 1 ≤ (byteOffsetToLineCol bs off).2 :=
  foldl_lineColStep_pos (bs.take off) (1, 1) (Nat.le_refl 1) (Nat.le_refl 1)

/-- Theorem 32: Byte offset `0` always maps to line 1, column 1. -/
theorem byteOffsetToLineCol_zero (bs : List UInt8) :
    byteOffsetToLineCol bs 0 = (1, 1) := by
  simp [byteOffsetToLineCol]

/-- Theorem 33: Appending a newline byte (`10`) increments line by 1 and resets col to 1;
    appending any non-newline byte preserves line and increments col by 1. -/
theorem byteOffsetToLineCol_append_byte (bs : List UInt8) (b : UInt8) :
    byteOffsetToLineCol (bs ++ [b]) (bs.length + 1) =
      if b == 10 then
        ((byteOffsetToLineCol bs bs.length).1 + 1, 1)
      else
        ((byteOffsetToLineCol bs bs.length).1, (byteOffsetToLineCol bs bs.length).2 + 1) := by
  have hlen : (bs ++ [b]).length = bs.length + 1 := by simp
  simp only [byteOffsetToLineCol, ← hlen, List.take_length, List.foldl_append, List.foldl_cons,
    List.foldl_nil, lineColStep]

/-! ## Section 6: Master Composition Theorem & Negative-Control Counterexamples -/

/-- Theorem 34 (Master F1 + F2 Composition): Unites per-module alpha-renaming isolation,
    selective/qualified import disambiguation, nested path precedence, strict `@hash` pin
    verification, and byte-exact origin span bijection into one kernel-checked theorem. -/
theorem codex_f1_f2_module_scope_span_master_sound
    (m1 m2 : Nat) (hne : m1 ≠ m2) (d1 d2 : TopDecl) (hloc1 : d1.vis = .local_)
    (ctx : ModScopeCtx) (shadowed : List Nat) (al s : Nat) (hshad : al ∈ shadowed)
    (baseDir curPkgRoot libzedRoot pkg depRoot : String) (curIsDep : Bool)
    (rest : List String) (depRoots : String → Option String) (fs : FsOracle)
    (hDep : depRoots pkg = some depRoot)
    (uMap : Nat → Option Digest) (pins : List PinSpec)
    (hPinsOk : ∀ p ∈ pins, ∀ exp, p.expectedPin = some exp → uMap p.targetMod = some exp)
    (ds : List SpanDelta) (origLen o : Nat)
    (hwf : WellFormedDeltas 0 0 origLen ds) (hunmod : UnmodifiedOrig o ds) :
    -- (1) F1 alpha-renaming isolation: distinct modules' local symbols never collide
    (linkedSymFor m1 false d1 ≠ linkedSymFor m2 false d2 ∧
     linkedSymFor m1 true d1 ≠ linkedSymFor m2 true d2) ∧
    -- (2) F1 local shadowing blocks qualified alias rewrite
    resolveRef ctx shadowed (.qual al s) = none ∧
    -- (3) F2 manifest depRoot strictly precedes libzed and workspace baseDir
    ((resolveModTarget baseDir curPkgRoot curIsDep depRoots libzedRoot (pkg :: rest) fs).pkgRoot = depRoot ∧
     (resolveModTarget baseDir curPkgRoot curIsDep depRoots libzedRoot (pkg :: rest) fs).isDep = true) ∧
    -- (4) F2 strict inline @hash pins pass iff all digests match
    verifyInlinePinsStrict uMap pins = [] ∧
    -- (5) F1 byte-exact origin span bijection on unmodified source bytes
    mapRelPosLoop (forwardPos o 0 0 ds) 0 0 false ds = o := by
  refine ⟨⟨linkedSym_disjoint_across_non_entry_mods m1 m2 hne d1 d2,
           linkedSym_local_disjoint_across_all_mods m1 m2 hne true true d1 d2 hloc1⟩,
          local_shadow_blocks_qual_rewrite ctx shadowed al s hshad,
          dep_root_precedes_libzed_and_workspace baseDir curPkgRoot libzedRoot pkg depRoot
            curIsDep rest depRoots fs hDep,
          (verify_inline_pins_strict_iff uMap pins).mpr hPinsOk,
          origin_span_left_inverse_start ds 0 0 origLen o hwf (Nat.zero_le o) hunmod⟩

/-- Negative Control 1 (F1): Flat linking without `zm<modIdx>__` qualification collides
    two distinct modules' `local_` helpers with the same name (`sym = 7`), whereas
    `linkedSymFor` keeps them strictly distinct. -/
theorem neg_ctrl_flat_link_local_collision :
    let flatSym := fun (d : TopDecl) => d.sym
    let dMod0 : TopDecl := { sym := 7, vis := .local_ }
    let dMod1 : TopDecl := { sym := 7, vis := .local_ }
    flatSym dMod0 = flatSym dMod1 ∧
    linkedSymFor 0 false dMod0 ≠ linkedSymFor 1 false dMod1 := by
  decide

/-- Negative Control 2 (F1): An unguarded import resolver that skips `pubExports` leaks
    module 1's `local_` declaration (`sym = 42`), whereas `resolveRef` with
    `collectPubExports` blocks it cleanly (`none`). -/
theorem neg_ctrl_unguarded_import_leaks_local :
    let mod1Decls : List TopDecl := [{ sym := 42, vis := .local_ }]
    let unguardedOwn := collectOwnMap 1 false mod1Decls 42
    let guardedPub := collectPubExports 1 false mod1Decls 42
    unguardedOwn = some (.modQualified 1 42) ∧ guardedPub = none := by
  decide

/-- Negative Control 3 (F1): A shadowing-oblivious alias rewriter hijacks a local variable
    `al = 5` that shares its name with an imported module alias, whereas `resolveRef`
    preserves the local variable (`none`). -/
theorem neg_ctrl_unshadowed_alias_hijacks_local_var :
    let ctx : ModScopeCtx := {
      modIdx := 0
      ownMap := fun _ => none
      selectiveImports := []
      unitAliases := [{ aliasName := 5, targetMod := 1 }]
      pubExports := fun m s => if m == 1 && s == 9 then some (.modQualified 1 9) else none
    }
    let buggyResolve := fun (al s : Nat) =>
      match findUnitAliasTarget al ctx.unitAliases with
      | some tm => ctx.pubExports tm s
      | none => none
    buggyResolve 5 9 = some (.modQualified 1 9) ∧
    resolveRef ctx [5] (.qual 5 9) = none := by
  decide

/-- Negative Control 4 (F2): Probing workspace `baseDir` before `depRoots` hijacks a
    manifest dependency `pkg = "crypto"`, whereas `resolveModTarget` strictly enforces
    Tier-1 `depRoots` precedence. -/
theorem neg_ctrl_wrong_precedence_shadows_dep_root :
    let fs : FsOracle := fun p =>
      p == .filePath "/ws" ["crypto", "sha"] || p == .filePath "/deps/crypto" ["sha"]
    let depRoots : String → Option String := fun k =>
      if k == "crypto" then some "/deps/crypto" else none
    let buggyBaseFirst := probeModUnderRoot "/ws" ["crypto", "sha"] fs
    let verified := resolveModTarget "/ws" "/ws" false depRoots "" ["crypto", "sha"] fs
    buggyBaseFirst = some (.filePath "/ws" ["crypto", "sha"]) ∧
    verified.diskPath = .filePath "/deps/crypto" ["sha"] ∧
    verified.isDep = true := by
  decide

/-- Negative Control 5 (F2): Skipping `@hash` pin verification silently accepts a tampered
    digest (`999 ≠ 123`), whereas `verifyInlinePinsStrict` deterministically rejects it. -/
theorem neg_ctrl_unverified_pin_accepts_tampered_digest :
    let uMap : Nat → Option Digest := fun m => if m == 2 then some 999 else none
    let pins : List PinSpec := [{ targetMod := 2, expectedPin := some 123 }]
    verifyInlinePinsStrict uMap pins = [.digestMismatch 2 123 999] := by
  decide

/-- Negative Control 6 (F1 Origin Span): Alpha-renaming a 3-byte identifier `foo` at
    `[4..7)` into an 8-byte `zm0__foo` shifts byte `20` to linked byte `25`. A naive
    identity mapper reports wrong byte `25 ≠ 20`, whereas `mapRelPosLoop` recovers
    exact original byte `20`. -/
theorem neg_ctrl_naive_concat_corrupts_origin_span :
    let edits : List SpanEdit := [{ origStart := 4, origEnd := 7, replLen := 8 }]
    let deltas := buildDeltas 0 0 edits
    let linkedPos := forwardPos 20 0 0 deltas
    linkedPos = 25 ∧
    linkedPos ≠ 20 ∧
    mapRelPosLoop linkedPos 0 0 false deltas = 20 := by
  decide

end CodexF1F2ModuleScopeSpanSound

/-! ## Zero-Trust Kernel Audit -/
#print axioms CodexF1F2ModuleScopeSpanSound.mangle_string_distinct_witness
#print axioms CodexF1F2ModuleScopeSpanSound.linkedSym_injective_same_mod
#print axioms CodexF1F2ModuleScopeSpanSound.linkedSym_disjoint_across_non_entry_mods
#print axioms CodexF1F2ModuleScopeSpanSound.linkedSym_local_disjoint_across_all_mods
#print axioms CodexF1F2ModuleScopeSpanSound.entry_pub_preserved_local_isolated
#print axioms CodexF1F2ModuleScopeSpanSound.pub_exports_excludes_locals
#print axioms CodexF1F2ModuleScopeSpanSound.alpha_rename_local_preserves_pub_exports
#print axioms CodexF1F2ModuleScopeSpanSound.local_shadow_blocks_unqual_rewrite
#print axioms CodexF1F2ModuleScopeSpanSound.local_shadow_blocks_qual_rewrite
#print axioms CodexF1F2ModuleScopeSpanSound.own_decl_precedes_selective_import
#print axioms CodexF1F2ModuleScopeSpanSound.selective_import_disambiguates_same_name
#print axioms CodexF1F2ModuleScopeSpanSound.qualified_alias_disambiguates_same_name
#print axioms CodexF1F2ModuleScopeSpanSound.no_cross_module_local_leak
#print axioms CodexF1F2ModuleScopeSpanSound.probe_file_precedes_dir_lib
#print axioms CodexF1F2ModuleScopeSpanSound.probe_falls_back_to_dir_lib
#print axioms CodexF1F2ModuleScopeSpanSound.dep_root_precedes_libzed_and_workspace
#print axioms CodexF1F2ModuleScopeSpanSound.cur_dep_root_precedes_workspace_base
#print axioms CodexF1F2ModuleScopeSpanSound.disk_path_distinct_and_injective
#print axioms CodexF1F2ModuleScopeSpanSound.posix_root_join_no_double_slash
#print axioms CodexF1F2ModuleScopeSpanSound.verify_inline_pins_strict_iff
#print axioms CodexF1F2ModuleScopeSpanSound.tampered_digest_always_rejected
#print axioms CodexF1F2ModuleScopeSpanSound.missing_pinned_target_rejected
#print axioms CodexF1F2ModuleScopeSpanSound.unpinned_imports_pass_strict
#print axioms CodexF1F2ModuleScopeSpanSound.manifest_nul_byte_fail_closed
#print axioms CodexF1F2ModuleScopeSpanSound.buildDeltas_wellFormed
#print axioms CodexF1F2ModuleScopeSpanSound.origin_span_left_inverse_start
#print axioms CodexF1F2ModuleScopeSpanSound.origin_span_right_inverse_start
#print axioms CodexF1F2ModuleScopeSpanSound.origin_span_edit_start_maps_exact
#print axioms CodexF1F2ModuleScopeSpanSound.origin_span_edit_end_maps_exact
#print axioms CodexF1F2ModuleScopeSpanSound.findOwningSlice_unique
#print axioms CodexF1F2ModuleScopeSpanSound.byteOffsetToLineCol_one_based
#print axioms CodexF1F2ModuleScopeSpanSound.byteOffsetToLineCol_zero
#print axioms CodexF1F2ModuleScopeSpanSound.byteOffsetToLineCol_append_byte
#print axioms CodexF1F2ModuleScopeSpanSound.codex_f1_f2_module_scope_span_master_sound
#print axioms CodexF1F2ModuleScopeSpanSound.neg_ctrl_flat_link_local_collision
#print axioms CodexF1F2ModuleScopeSpanSound.neg_ctrl_unguarded_import_leaks_local
#print axioms CodexF1F2ModuleScopeSpanSound.neg_ctrl_unshadowed_alias_hijacks_local_var
#print axioms CodexF1F2ModuleScopeSpanSound.neg_ctrl_wrong_precedence_shadows_dep_root
#print axioms CodexF1F2ModuleScopeSpanSound.neg_ctrl_unverified_pin_accepts_tampered_digest
#print axioms CodexF1F2ModuleScopeSpanSound.neg_ctrl_naive_concat_corrupts_origin_span
