/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex P0 F1/F2 Per-Module Scope Hygiene & Normalized Path/Pin Resolution Soundness
  (`zed/selfhost/zedc_full/workspace_loader.zed`,
   `zed/selfhost/zedc_full/workspace_link.zed`,
   `zed/selfhost/zedc_full/ws_eval_mod.zed`,
   `zed/selfhost/stage1_driver/test_eval_ws.zed`,
   `zed/selfhost/stage1_driver/manifest_roots.zed`,
   `zed/selfhost/stage1_driver/fs_io.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexF1F2ModuleScopeBoundarySound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Codex P0 F1 — Per-Module Scope Hygiene & Visibility Enforcement**:
       - Multi-module workspaces index every top-level declaration by composite key
         `(ModId, SymId)` (`ScopedKey`), preventing private (`local`) symbols in distinct
         modules from ever colliding during linking or evaluation.
       - Unqualified resolution searches the current module first (allowing own `local` and
         `pub` symbols), then falls back to selective imports (`import target.{sym}`) with a
         strict `vis = .pub` export guard.
       - Qualified calls/references (`alias.sym`) resolve `alias` via the caller's whole-unit
         import table and strictly enforce `vis = .pub` on the target declaration.
       - Zero Cross-Module Local Leakage: no module `m1 ≠ m2` can ever resolve a `local`
         declaration of `m2` via unqualified lookup, selective import, or qualified call.
       - Alpha-Equivalence of Private (`local`) Symbols: renaming any `local` declaration
         `oldName ↦ newName` (fresh in `m0`) inside module `m0` preserves:
           (a) all public exports of `m0`,
           (b) workspace import validation (`validateWorkspace`),
           (c) all observable evaluation results `(evalExpr ...).toOption` in every sibling
               module `m ≠ m0` (identical values for valid code; fail-closed for invalid code),
           (d) exact expression evaluation inside `m0` under `renameUnqualExpr oldName newName`.
    2. **Codex P0 F2 — Normalized Path Resolution (`a.b -> a/b.zed | a/b/lib.zed`) &
       Manifest/Pin Provenance**:
       - Valid dotted module paths (`a.b`) normalize to directory-segmented relative paths
         `a/b.zed` (file form) or `a/b/lib.zed` (directory library form) — NEVER raw-dot
         directories (`a.b/lib.zed`) and NEVER containing `".."` or `"."` traversal segments.
       - Normalized candidate paths are strictly distinct (`a/b.zed ≠ a/b/lib.zed`) and
         injective across distinct valid module paths (zero disk-path aliasing).
       - Fail-Closed Unreadable-Manifest Handling: whenever `zed.manifest` is unreadable
         (I/O error, invalid UTF-8, or parse error), resolution MUST fail closed with
         `.error (.unreadableManifest msg)` — never silently degrading to empty dependencies
         or unpinned workspace-local fallback paths.
       - Manifest/Pin Provenance Soundness: every `.ok` resolution with `.manifestPinned`
         provenance certifies that the manifest was readable, the dependency root and expected
         pin were declared, the resolved file exists in the filesystem at a normalized path,
         and its observed digest equals the pinned digest.
    3. **End-to-End Composition (F1 + F2) & Executable Negative-Control Counterexamples**:
       - Master composition theorem uniting F1 scope hygiene/alpha-equivalence with F2
         normalized path/pin provenance and fail-closed manifest handling.
       - Six constructive negative-control counterexamples proving what breaks when each
         guard is omitted:
           (1) flat unkeyed linking causes private-symbol collision across modules,
           (2) unguarded selective import leaks `local` symbols across modules,
           (3) unguarded qualified call leaks `local` symbols across modules,
           (4) unnormalized `a.b/lib.zed` misses valid `a/b/lib.zed` on disk,
           (5) fail-open unreadable manifest silently hijacks resolution to an unpinned shadow,
           (6) omitted pin-digest verification accepts a tampered dependency digest.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexF1F2ModuleScopeBoundarySound.lean
    bash scripts/check_lean_proofs.sh verify/lean/CodexF1F2ModuleScopeBoundarySound.lean
-/

namespace ZedVerify.CodexF1F2ModuleScopeBoundarySound

/-! ============================================================================
    Part 1: Core Identifiers, Visibility, Expressions, Modules & Workspace AST
    ============================================================================ -/

/-- Canonical dotted module identifier represented as its sequence of path segments
    (e.g., `["a", "b"]` for `a.b`). -/
abbrev ModId := List String

/-- Top-level symbol identifier (function, constant, type, or struct name). -/
abbrev SymId := String

/-- Declaration visibility inside a Zed module (`pub` exported vs `local` module-private). -/
inductive Visibility where
  | pub
  | localVis
  deriving DecidableEq, Repr

/-- Top-level declaration inside a module, carrying a name, visibility, and semantic value
    (representing either a constant value or pure zero-arg function return value). -/
structure Decl where
  name : SymId
  vis  : Visibility
  val  : Int
  deriving DecidableEq, Repr

/-- Surface expression language exercising unqualified local/imported lookups, qualified
    module-alias calls, literals, and composite arithmetic. -/
inductive Expr where
  | lit    : Int → Expr
  | unqual : SymId → Expr
  | qual   : String → SymId → Expr
  | add    : Expr → Expr → Expr
  deriving DecidableEq, Repr

/-- Import declaration inside a module:
    - `selective target syms`: `import target.{s1, s2, ...}`
    - `wholeUnit target alias`: `import target as alias` (or default last segment) -/
inductive ImportDecl where
  | selective : ModId → List SymId → ImportDecl
  | wholeUnit : ModId → String → ImportDecl
  deriving DecidableEq, Repr

/-- One parsed module unit in a multi-module Zed workspace. -/
structure ModuleUnit where
  id      : ModId
  decls   : List Decl
  imports : List ImportDecl
  deriving DecidableEq, Repr

/-- A multi-module Zed workspace consisting of a list of module units. -/
abbrev Workspace := List ModuleUnit

/-- Composite `(ModId, SymId)` key used by hygienic per-module workspace linking
    (modelling `mod_item_key(mod_name, item_name)`). -/
structure ScopedKey where
  modId : ModId
  sym   : SymId
  deriving DecidableEq, Repr

/-- Resolution errors produced by hygienic scope resolution or workspace validation. -/
inductive ScopeError where
  | unknownModule       : ModId → ScopeError
  | unknownAlias        : String → ScopeError
  | unboundSymbol       : SymId → ScopeError
  | privateAccessDenied : ModId → SymId → ScopeError
  deriving DecidableEq, Repr

/-- Looks up a module by `ModId` in a workspace. -/
def findModule (ws : Workspace) (mid : ModId) : Option ModuleUnit :=
  ws.find? (fun m => m.id == mid)

/-- Looks up a declaration by `SymId` inside a single module. -/
def findDecl (m : ModuleUnit) (s : SymId) : Option Decl :=
  m.decls.find? (fun d => d.name == s)

/-- Returns `true` iff `m` exports `s` as a public (`pub`) declaration. -/
def isPublicExport (m : ModuleUnit) (s : SymId) : Bool :=
  match findDecl m s with
  | some d => d.vis == .pub
  | none   => false

/-- Returns `true` iff `m` declares `s` as a private (`local`) declaration. -/
def isLocalDecl (m : ModuleUnit) (s : SymId) : Bool :=
  match findDecl m s with
  | some d => d.vis == .localVis
  | none   => false

/-- Finds the first selective import in `imports` that imports `sym`, returning its target `ModId`. -/
def findSelectiveImportTarget : List ImportDecl → SymId → Option ModId
  | [], _ => none
  | .selective target syms :: rest, sym =>
      if syms.contains sym then some target else findSelectiveImportTarget rest sym
  | .wholeUnit _ _ :: rest, sym =>
      findSelectiveImportTarget rest sym

/-- Finds the first whole-unit import in `imports` bound to `alias`, returning its target `ModId`. -/
def findUnitAliasTarget : List ImportDecl → String → Option ModId
  | [], _ => none
  | .wholeUnit target al :: rest, alias =>
      if al == alias then some target else findUnitAliasTarget rest alias
  | .selective _ _ :: rest, alias =>
      findUnitAliasTarget rest alias

/-- Distinctness predicate: no two modules in `ws` share the same `ModId`. -/
def DistinctMods (ws : Workspace) : Prop :=
  (ws.map ModuleUnit.id).Nodup

/-- Distinctness predicate: no two declarations in `m` share the same `SymId`. -/
def DistinctDecls (m : ModuleUnit) : Prop :=
  (m.decls.map Decl.name).Nodup

/-! ============================================================================
    Part 2: Codex P0 F1 — Per-Module Scope Hygiene, Scoped Linking & Visibility
    ============================================================================ -/

/-- Links a workspace into a scoped symbol table keyed by `ScopedKey = (ModId, SymId)`. -/
def linkScopedTable (ws : Workspace) : List (ScopedKey × Decl) :=
  ws.flatMap (fun m => m.decls.map (fun d => (⟨m.id, d.name⟩, d)))

/-- Looks up a `ScopedKey` in a linked scoped symbol table. -/
def lookupScopedTable (tbl : List (ScopedKey × Decl)) (k : ScopedKey) : Option Decl :=
  (tbl.find? (fun p => p.1 == k)).map Prod.snd

/-- Validates a single selective import list against the target module's public exports. -/
def validateSelectiveSyms (targetMod : ModuleUnit) : List SymId → Except ScopeError Unit
  | [] => .ok ()
  | s :: rest =>
      match findDecl targetMod s with
      | none => .error (.unboundSymbol s)
      | some d =>
          match d.vis with
          | .pub => validateSelectiveSyms targetMod rest
          | .localVis => .error (.privateAccessDenied targetMod.id s)

/-- Validates a single import declaration against the workspace `ws`. -/
def validateImport (ws : Workspace) (imp : ImportDecl) : Except ScopeError Unit :=
  match imp with
  | .selective target syms =>
      match findModule ws target with
      | none => .error (.unknownModule target)
      | some tm => validateSelectiveSyms tm syms
  | .wholeUnit target _ =>
      match findModule ws target with
      | none => .error (.unknownModule target)
      | some _ => .ok ()

/-- Validates all imports of a single module. -/
def validateModuleImports (ws : Workspace) : List ImportDecl → Except ScopeError Unit
  | [] => .ok ()
  | imp :: rest =>
      match validateImport ws imp with
      | .error e => .error e
      | .ok () => validateModuleImports ws rest

/-- Validates all imports across every module in a workspace. -/
def validateWorkspace (ws : Workspace) : Except ScopeError Unit :=
  let rec go : List ModuleUnit → Except ScopeError Unit
    | [] => .ok ()
    | m :: rest =>
        match validateModuleImports ws m.imports with
        | .error e => .error e
        | .ok () => go rest
  go ws

/-- Hygienic unqualified symbol resolution from calling module `curMod`:
    1. Own declarations (both `local` and `pub`) take precedence inside `curMod`.
    2. Otherwise, check selective imports; target declaration MUST be `pub` (fail-closed on `local`). -/
def resolveUnqual (ws : Workspace) (curMod : ModId) (sym : SymId) :
    Except ScopeError (ModId × Decl) :=
  match findModule ws curMod with
  | none => .error (.unknownModule curMod)
  | some cm =>
      match findDecl cm sym with
      | some d => .ok (curMod, d)
      | none =>
          match findSelectiveImportTarget cm.imports sym with
          | none => .error (.unboundSymbol sym)
          | some tmod =>
              match findModule ws tmod with
              | none => .error (.unknownModule tmod)
              | some tm =>
                  match findDecl tm sym with
                  | none => .error (.unboundSymbol sym)
                  | some td =>
                      match td.vis with
                      | .pub => .ok (tmod, td)
                      | .localVis => .error (.privateAccessDenied tmod sym)

/-- Hygienic qualified call/reference resolution (`alias.sym`) from calling module `curMod`:
    1. Resolves `alias` in `curMod`'s whole-unit imports to `tmod`.
    2. Looks up `sym` in `tmod` and strictly requires `vis = .pub` (fail-closed on `local`). -/
def resolveQual (ws : Workspace) (curMod : ModId) (alias : String) (sym : SymId) :
    Except ScopeError (ModId × Decl) :=
  match findModule ws curMod with
  | none => .error (.unknownModule curMod)
  | some cm =>
      match findUnitAliasTarget cm.imports alias with
      | none => .error (.unknownAlias alias)
      | some tmod =>
          match findModule ws tmod with
          | none => .error (.unknownModule tmod)
          | some tm =>
              match findDecl tm sym with
              | none => .error (.unboundSymbol sym)
              | some td =>
                  match td.vis with
                  | .pub => .ok (tmod, td)
                  | .localVis => .error (.privateAccessDenied tmod sym)

/-- Pure expression evaluator under hygienic per-module resolution. -/
def evalExpr (ws : Workspace) (curMod : ModId) : Expr → Except ScopeError Int
  | .lit n => .ok n
  | .unqual sym =>
      match resolveUnqual ws curMod sym with
      | .ok (_, d) => .ok d.val
      | .error e   => .error e
  | .qual alias sym =>
      match resolveQual ws curMod alias sym with
      | .ok (_, d) => .ok d.val
      | .error e   => .error e
  | .add e1 e2 =>
      match evalExpr ws curMod e1 with
      | .error e => .error e
      | .ok v1 =>
          match evalExpr ws curMod e2 with
          | .error e => .error e
          | .ok v2 => .ok (v1 + v2)

/-- Observable evaluation outcome (`some v` on success, `none` on any fail-closed error). -/
def evalExprOpt (ws : Workspace) (curMod : ModId) (e : Expr) : Option Int :=
  (evalExpr ws curMod e).toOption

/-! ### Helper Lemmas & F1 Master Theorems -/

/-- `ScopedKey` is injective in `(modId, sym)`: distinct modules never collide on key. -/
theorem scoped_key_injective (m1 m2 : ModId) (s1 s2 : SymId)
    (h : (⟨m1, s1⟩ : ScopedKey) = ⟨m2, s2⟩) : m1 = m2 ∧ s1 = s2 := by
  cases h
  exact ⟨rfl, rfl⟩

/-- Distinct modules produce distinct `ScopedKey`s even for identical symbol names. -/
theorem distinct_modules_disjoint_scoped_keys (m1 m2 : ModId) (s : SymId) (hne : m1 ≠ m2) :
    (⟨m1, s⟩ : ScopedKey) ≠ ⟨m2, s⟩ := by
  intro h
  exact hne (scoped_key_injective m1 m2 s s h).1

/-- If `m ∈ ws` and `DistinctMods ws`, then `findModule ws m.id = some m`. -/
theorem findModule_of_mem_nodup :
    ∀ {ws : Workspace} {m : ModuleUnit},
      DistinctMods ws → m ∈ ws → findModule ws m.id = some m
  | [], _, _, hmem => nomatch hmem
  | m0 :: rest, m, hnodup, hmem => by
      simp only [DistinctMods, List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnotin, hnodup_rest⟩
      simp only [findModule, List.find?_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem_rest
      · simp
      · have hne : (m0.id == m.id) = false := by
          apply beq_false_of_ne
          intro heq
          apply hnotin
          rw [heq]
          exact List.mem_map.mpr ⟨m, hmem_rest, rfl⟩
        rw [hne]
        exact findModule_of_mem_nodup hnodup_rest hmem_rest

/-- If `d ∈ m.decls` and `DistinctDecls m`, then `findDecl m d.name = some d`. -/
theorem findDecl_of_mem_nodup :
    ∀ {ds : List Decl} {d : Decl},
      (ds.map Decl.name).Nodup → d ∈ ds → ds.find? (fun x => x.name == d.name) = some d
  | [], _, _, hmem => nomatch hmem
  | d0 :: rest, d, hnodup, hmem => by
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnotin, hnodup_rest⟩
      simp only [List.find?_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem_rest
      · simp
      · have hne : (d0.name == d.name) = false := by
          apply beq_false_of_ne
          intro heq
          apply hnotin
          rw [heq]
          exact List.mem_map.mpr ⟨d, hmem_rest, rfl⟩
        rw [hne]
        exact findDecl_of_mem_nodup hnodup_rest hmem_rest

private theorem lookupScopedTable_append (a b : List (ScopedKey × Decl)) (k : ScopedKey) :
    lookupScopedTable (a ++ b) k =
      match lookupScopedTable a k with
      | some d => some d
      | none => lookupScopedTable b k := by
  induction a with
  | nil => rfl
  | cons p rest ih =>
      simp only [lookupScopedTable, List.cons_append, List.find?_cons]
      cases (p.1 == k)
      · simp only [Option.map]
        exact ih
      · rfl

private theorem lookupScopedTable_map_other (m : ModuleUnit) (mid : ModId) (sym : SymId)
    (hne : m.id ≠ mid) :
    lookupScopedTable (m.decls.map (fun d => (⟨m.id, d.name⟩, d))) ⟨mid, sym⟩ = none := by
  induction m.decls with
  | nil => rfl
  | cons d rest ih =>
      simp only [lookupScopedTable, List.map_cons, List.find?_cons]
      have hkey : ((⟨m.id, d.name⟩ : ScopedKey) == ⟨mid, sym⟩) = false := by
        apply beq_false_of_ne
        intro heq
        exact hne (scoped_key_injective m.id mid d.name sym heq).1
      rw [hkey]
      exact ih

private theorem lookupScopedTable_map_self (ds : List Decl) (mid : ModId) (sym : SymId) :
    lookupScopedTable (ds.map (fun d => (⟨mid, d.name⟩, d))) ⟨mid, sym⟩ =
      ds.find? (fun d => d.name == sym) := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
      simp only [lookupScopedTable, List.map_cons, List.find?_cons]
      by_cases h : d.name = sym
      · subst h
        simp
      · have hk : ((⟨mid, d.name⟩ : ScopedKey) == ⟨mid, sym⟩) = false := by
          apply beq_false_of_ne
          intro heq
          exact h (scoped_key_injective mid mid d.name sym heq).2
        have hn : (d.name == sym) = false := beq_false_of_ne h
        rw [hk, hn]
        exact ih

/-- **Master Theorem F1.1 — Zero Private-Symbol Collision in Scoped Linking**:
    For any well-formed workspace (`DistinctMods ws`) and any module `m ∈ ws` with
    `DistinctDecls m`, every declaration `d ∈ m.decls` (whether `local` or `pub`) is
    preserved intact under `(m.id, d.name)` in `linkScopedTable ws`, AND unqualified
    resolution inside `m` returns `m`'s own declaration `d` regardless of identically named
    `local` declarations in any other module. -/
theorem zero_private_symbol_collision
    (ws : Workspace) (m : ModuleUnit) (d : Decl)
    (hMods : DistinctMods ws) (hDecls : DistinctDecls m)
    (hm : m ∈ ws) (hd : d ∈ m.decls) :
    lookupScopedTable (linkScopedTable ws) ⟨m.id, d.name⟩ = some d ∧
    resolveUnqual ws m.id d.name = .ok (m.id, d) := by
  have hfd : findDecl m d.name = some d := findDecl_of_mem_nodup hDecls hd
  constructor
  · have htbl : ∀ {ws' : Workspace}, DistinctMods ws' → m ∈ ws' →
        lookupScopedTable (linkScopedTable ws') ⟨m.id, d.name⟩ = findDecl m d.name := by
      intro ws'
      induction ws' with
      | nil =>
          intro _ hmem; exact nomatch hmem
      | cons m0 rest ih =>
          intro hnd hmem
          simp only [DistinctMods, List.map_cons, List.nodup_cons] at hnd
          rcases hnd with ⟨hnotin, hnd_rest⟩
          simp only [linkScopedTable, List.flatMap_cons]
          rw [lookupScopedTable_append]
          rcases List.mem_cons.mp hmem with rfl | hmem_rest
          · rw [lookupScopedTable_map_self]
            have hfd' : m.decls.find? (fun x => x.name == d.name) = some d := hfd
            rw [hfd', hfd]
          · have hne : m0.id ≠ m.id := by
              intro heq
              apply hnotin
              rw [heq]
              exact List.mem_map.mpr ⟨m, hmem_rest, rfl⟩
            rw [lookupScopedTable_map_other m0 m.id d.name hne]
            exact ih hnd_rest hmem_rest
    rw [htbl hMods hm, hfd]
  · simp only [resolveUnqual, findModule_of_mem_nodup hMods hm, hfd]

/-- **Master Theorem F1.2 — Zero Cross-Module Local Leakage (Unqualified & Selective Imports)**:
    Whenever `resolveUnqual ws curMod sym = .ok (targetMod, d)` resolves to a different
    module (`targetMod ≠ curMod`), the resolved declaration MUST be public (`d.vis = .pub`).
    Equivalently, no `local` declaration of `targetMod` can ever leak to `curMod ≠ targetMod`. -/
theorem private_symbol_non_interference_unqual
    (ws : Workspace) (curMod targetMod : ModId) (sym : SymId) (d : Decl)
    (hres : resolveUnqual ws curMod sym = .ok (targetMod, d))
    (hne : targetMod ≠ curMod) :
    d.vis = .pub := by
  simp only [resolveUnqual] at hres
  cases hcm : findModule ws curMod with
  | none => rw [hcm] at hres; cases hres
  | some cm =>
      rw [hcm] at hres; dsimp only at hres
      cases hown : findDecl cm sym with
      | some d0 =>
          rw [hown] at hres; dsimp only at hres
          injection hres with hpair
          injection hpair with hmid _
          exact absurd hmid.symm hne
      | none =>
          rw [hown] at hres; dsimp only at hres
          cases hsel : findSelectiveImportTarget cm.imports sym with
          | none => rw [hsel] at hres; cases hres
          | some tmod =>
              rw [hsel] at hres; dsimp only at hres
              cases htm : findModule ws tmod with
              | none => rw [htm] at hres; cases hres
              | some tm =>
                  rw [htm] at hres; dsimp only at hres
                  cases htd : findDecl tm sym with
                  | none => rw [htd] at hres; cases hres
                  | some td =>
                      rw [htd] at hres; dsimp only at hres
                      cases hvis : td.vis with
                      | localVis => rw [hvis] at hres; cases hres
                      | pub =>
                          rw [hvis] at hres; dsimp only at hres
                          injection hres with hpair
                          injection hpair with _ hdeq
                          rw [← hdeq, hvis]

/-- **Master Theorem F1.3 — Qualified Call Visibility Soundness**:
    Whenever `resolveQual ws curMod alias sym = .ok (targetMod, d)`, `d` MUST be a public
    declaration (`d.vis = .pub`) in `targetMod`, and `alias` MUST be bound to `targetMod`
    in `curMod`. Private (`local`) symbols are strictly inaccessible via qualified calls. -/
theorem qualified_call_visibility_sound
    (ws : Workspace) (curMod targetMod : ModId) (alias : String) (sym : SymId) (d : Decl)
    (hres : resolveQual ws curMod alias sym = .ok (targetMod, d)) :
    d.vis = .pub ∧
    ∃ cm tm, findModule ws curMod = some cm ∧
             findUnitAliasTarget cm.imports alias = some targetMod ∧
             findModule ws targetMod = some tm ∧
             findDecl tm sym = some d := by
  simp only [resolveQual] at hres
  cases hcm : findModule ws curMod with
  | none => rw [hcm] at hres; cases hres
  | some cm =>
      rw [hcm] at hres; dsimp only at hres
      cases hal : findUnitAliasTarget cm.imports alias with
      | none => rw [hal] at hres; cases hres
      | some tmod =>
          rw [hal] at hres; dsimp only at hres
          cases htm : findModule ws tmod with
          | none => rw [htm] at hres; cases hres
          | some tm =>
              rw [htm] at hres; dsimp only at hres
              cases htd : findDecl tm sym with
              | none => rw [htd] at hres; cases hres
              | some td =>
                  rw [htd] at hres; dsimp only at hres
                  cases hvis : td.vis with
                  | localVis => rw [hvis] at hres; cases hres
                  | pub =>
                      rw [hvis] at hres; dsimp only at hres
                      injection hres with hpair
                      injection hpair with hmeq hdeq
                      subst hmeq; subst hdeq
                      exact ⟨hvis, cm, tm, rfl, hal, htm, htd⟩

theorem validateSelectiveSyms_sound
    (tm : ModuleUnit) (syms : List SymId)
    (hok : validateSelectiveSyms tm syms = .ok ()) :
    ∀ s ∈ syms, ∃ d, findDecl tm s = some d ∧ d.vis = .pub := by
  induction syms with
  | nil =>
      intro _ hmem; exact nomatch hmem
  | cons s0 rest ih =>
      simp only [validateSelectiveSyms] at hok
      cases hfd : findDecl tm s0 with
      | none => rw [hfd] at hok; cases hok
      | some d0 =>
          rw [hfd] at hok; dsimp only at hok
          cases hvis : d0.vis with
          | localVis => rw [hvis] at hok; cases hok
          | pub =>
              rw [hvis] at hok; dsimp only at hok
              intro s hmem
              rcases List.mem_cons.mp hmem with rfl | hrest
              · exact ⟨d0, hfd, hvis⟩
              · exact ih hok s hrest

/-- **Master Theorem F1.4 — Selective Import Validation Soundness**:
    If `validateWorkspace ws = .ok ()`, then for every module `m ∈ ws` and every
    `ImportDecl.selective target syms ∈ m.imports`, `target` exists in `ws` and every
    imported symbol `s ∈ syms` resolves to a `pub` declaration in `target`. -/
theorem selective_import_validation_sound
    (ws : Workspace) (hok : validateWorkspace ws = .ok ())
    (m : ModuleUnit) (hm : m ∈ ws)
    (target : ModId) (syms : List SymId)
    (himp : ImportDecl.selective target syms ∈ m.imports) :
    ∃ tm, findModule ws target = some tm ∧
      ∀ s ∈ syms, ∃ d, findDecl tm s = some d ∧ d.vis = .pub := by
  have hmod_ok : ∀ {ms : List ModuleUnit},
      validateWorkspace.go ws ms = .ok () → m ∈ ms →
      validateModuleImports ws m.imports = .ok () := by
    intro ms
    induction ms with
    | nil => intro _ h; exact nomatch h
    | cons m0 rest ih =>
        intro hgo hmem
        simp only [validateWorkspace.go] at hgo
        cases h0 : validateModuleImports ws m0.imports with
        | error _ => rw [h0] at hgo; cases hgo
        | ok _ =>
            rw [h0] at hgo; dsimp only at hgo
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact h0
            · exact ih hgo hrest
  have hm_imps : validateModuleImports ws m.imports = .ok () := hmod_ok hok hm
  have himp_ok : ∀ {imps : List ImportDecl},
      validateModuleImports ws imps = .ok () →
      ImportDecl.selective target syms ∈ imps →
      validateImport ws (.selective target syms) = .ok () := by
    intro imps
    induction imps with
    | nil => intro _ h; exact nomatch h
    | cons i0 rest ih =>
        intro hval hmem
        simp only [validateModuleImports] at hval
        cases hi0 : validateImport ws i0 with
        | error _ => rw [hi0] at hval; cases hval
        | ok _ =>
            rw [hi0] at hval; dsimp only at hval
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact hi0
            · exact ih hval hrest
  have hvi := himp_ok hm_imps himp
  simp only [validateImport] at hvi
  cases htm : findModule ws target with
  | none => rw [htm] at hvi; cases hvi
  | some tm =>
      rw [htm] at hvi; dsimp only at hvi
      exact ⟨tm, rfl, validateSelectiveSyms_sound tm syms hvi⟩

/-! ============================================================================
    Part 3: Alpha-Equivalence of Private (`local`) Symbols Across Modules
    ============================================================================ -/

/-- Renames a single declaration if it is `local` and named `oldName`. -/
def renameLocalDecl (oldName newName : SymId) (d : Decl) : Decl :=
  if d.vis == .localVis && d.name == oldName then { d with name := newName } else d

/-- Renames unqualified references to `oldName` into `newName` within an expression
    (qualified references `alias.sym` target external modules and are untouched). -/
def renameUnqualExpr (oldName newName : SymId) : Expr → Expr
  | .lit n => .lit n
  | .unqual s => if s == oldName then .unqual newName else .unqual s
  | .qual al s => .qual al s
  | .add e1 e2 => .add (renameUnqualExpr oldName newName e1) (renameUnqualExpr oldName newName e2)

/-- Predicate: expression `e` does not contain any unqualified reference to `sym`. -/
def ExprFreeOfUnqual (sym : SymId) : Expr → Prop
  | .lit _ => True
  | .unqual s => s ≠ sym
  | .qual _ _ => True
  | .add e1 e2 => ExprFreeOfUnqual sym e1 ∧ ExprFreeOfUnqual sym e2

/-- Alpha-renames a private (`local`) symbol `oldName ↦ newName` inside one module `m`. -/
def renameLocalInModule (m : ModuleUnit) (oldName newName : SymId) : ModuleUnit :=
  { m with decls := m.decls.map (renameLocalDecl oldName newName) }

/-- Alpha-renames a private (`local`) symbol `oldName ↦ newName` inside module `targetMod`
    of workspace `ws`, leaving all other modules completely untouched. -/
def renameLocalInWorkspace (ws : Workspace) (targetMod : ModId) (oldName newName : SymId) :
    Workspace :=
  ws.map (fun m => if m.id == targetMod then renameLocalInModule m oldName newName else m)

/-- Freshness & hygiene precondition for alpha-renaming `oldName ↦ newName` in module `m`:
    1. `oldName` is a `local` declaration in `m` (not `pub`),
    2. `newName` does not collide with any existing declaration in `m`,
    3. `newName` is not already imported selectively into `m`,
    4. `m` has distinct declaration names (`DistinctDecls m`). -/
structure ValidLocalAlphaRename (m : ModuleUnit) (oldName newName : SymId) : Prop where
  old_is_local     : ∃ d, findDecl m oldName = some d ∧ d.vis = .localVis
  new_fresh_decl   : findDecl m newName = none
  new_fresh_import : findSelectiveImportTarget m.imports newName = none
  distinct_decls   : DistinctDecls m

private theorem findDecl_none_iff {ds : List Decl} {s : SymId} :
    ds.find? (fun d => d.name == s) = none ↔ ∀ d ∈ ds, d.name ≠ s := by
  induction ds with
  | nil => simp
  | cons d0 rest ih =>
      simp only [List.find?_cons]
      by_cases h : d0.name = s
      · subst h
        simp
      · have hb : (d0.name == s) = false := beq_false_of_ne h
        rw [hb, ih]
        constructor
        · intro hall d hmem
          rcases List.mem_cons.mp hmem with rfl | hr
          · exact h
          · exact hall d hr
        · intro hall d hmem
          exact hall d (List.mem_cons_of_mem d0 hmem)

private theorem findDecl_rename_other
    (ds : List Decl) (oldName newName s : SymId)
    (hne_old : s ≠ oldName) (hne_new : s ≠ newName) :
    (ds.map (renameLocalDecl oldName newName)).find? (fun d => d.name == s) =
      ds.find? (fun d => d.name == s) := by
  induction ds with
  | nil => rfl
  | cons d0 rest ih =>
      simp only [List.map_cons, List.find?_cons, renameLocalDecl]
      cases hmatch : (d0.vis == .localVis && d0.name == oldName) with
      | true =>
          simp only [ite_true]
          have h1 : (newName == s) = false := beq_false_of_ne hne_new.symm
          have hd0 : d0.name = oldName := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
            exact hmatch.2
          have h2 : (d0.name == s) = false := by
            rw [hd0]; exact beq_false_of_ne hne_old.symm
          rw [h1, h2]
          exact ih
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases (d0.name == s) with
          | true => rfl
          | false => exact ih

private theorem findDecl_rename_new
    (ds : List Decl) (oldName newName : SymId)
    (hfresh : ∀ d ∈ ds, d.name ≠ newName)
    (hlocal : ∀ d ∈ ds, d.name = oldName → d.vis = .localVis) :
    (ds.map (renameLocalDecl oldName newName)).find? (fun d => d.name == newName) =
      (ds.find? (fun d => d.name == oldName)).map (fun d => { d with name := newName }) := by
  induction ds with
  | nil => rfl
  | cons d0 rest ih =>
      simp only [List.map_cons, List.find?_cons, renameLocalDecl]
      by_cases hname : d0.name = oldName
      · have hvis : d0.vis = .localVis := hlocal d0 (List.mem_cons_self ..) hname
        have hcond : (d0.vis == .localVis && d0.name == oldName) = true := by
          simp [hvis, hname]
        have hb_old : (d0.name == oldName) = true := by simp [hname]
        rw [hcond, hb_old]
        simp
      · have hcond : (d0.vis == .localVis && d0.name == oldName) = false := by
          simp [beq_false_of_ne hname]
        have hne_new : (d0.name == newName) = false :=
          beq_false_of_ne (hfresh d0 (List.mem_cons_self ..))
        have hb_old : (d0.name == oldName) = false := beq_false_of_ne hname
        rw [hcond]
        simp only [Bool.false_eq_true, ite_false, hne_new, hb_old]
        exact ih
          (fun d hd => hfresh d (List.mem_cons_of_mem d0 hd))
          (fun d hd => hlocal d (List.mem_cons_of_mem d0 hd))

private theorem unique_decl_of_findDecl
    {ds : List Decl} {s : SymId} {d : Decl}
    (hnd : (ds.map Decl.name).Nodup)
    (hfd : ds.find? (fun x => x.name == s) = some d) :
    ∀ d' ∈ ds, d'.name = s → d' = d := by
  intro d' hmem hname
  have hfd' : ds.find? (fun x => x.name == s) = some d' := by
    rw [← hname]
    exact findDecl_of_mem_nodup hnd hmem
  rw [hfd] at hfd'
  injection hfd' with heq
  exact heq.symm

/-- **Lemma F1.5 — Public Exports Invariant Under Local Alpha-Renaming**:
    For any `ValidLocalAlphaRename m oldName newName` and ANY symbol `s`:
    `findDecl (renameLocalInModule m oldName newName) s` returns a `pub` declaration
    iff `findDecl m s` returns the exact same `pub` declaration. -/
theorem public_exports_invariant_under_local_rename
    (m : ModuleUnit) (oldName newName s : SymId)
    (hval : ValidLocalAlphaRename m oldName newName) :
    (∀ d, findDecl (renameLocalInModule m oldName newName) s = some d → d.vis = .pub →
          findDecl m s = some d) ∧
    (∀ d, findDecl m s = some d → d.vis = .pub →
          findDecl (renameLocalInModule m oldName newName) s = some d) := by
  rcases hval.old_is_local with ⟨dold, hfold, hvis_old⟩
  have hfresh_all : ∀ d ∈ m.decls, d.name ≠ newName :=
    findDecl_none_iff.mp hval.new_fresh_decl
  have hlocal_all : ∀ d ∈ m.decls, d.name = oldName → d.vis = .localVis := by
    intro d hmem hname
    have heq := unique_decl_of_findDecl hval.distinct_decls hfold d hmem hname
    rw [heq, hvis_old]
  by_cases hs_old : s = oldName
  · subst hs_old
    constructor
    · intro d hfd hvis_pub
      by_cases hsame : newName = s
      · subst hsame
        -- Contradicts `new_fresh_decl` vs `hfold`
        rw [hval.new_fresh_decl] at hfold
        cases hfold
      · have hnone : findDecl (renameLocalInModule m s newName) s = none := by
          simp only [findDecl, renameLocalInModule]
          rw [findDecl_none_iff]
          intro d' hmem'
          rcases List.mem_map.mp hmem' with ⟨d0, hmem0, rfl⟩
          simp only [renameLocalDecl]
          by_cases h0 : d0.name = s
          · have hv0 := hlocal_all d0 hmem0 h0
            have hc : (d0.vis == .localVis && d0.name == s) = true := by simp [hv0, h0]
            rw [hc]
            simp only [ite_true]
            exact hsame
          · have hc : (d0.vis == .localVis && d0.name == s) = false := by
              simp [beq_false_of_ne h0]
            rw [hc]
            simp only [Bool.false_eq_true, ite_false]
            exact h0
        rw [hnone] at hfd
        cases hfd
    · intro d hfd hvis_pub
      rw [hfold] at hfd
      injection hfd with heq
      rw [← heq, hvis_old] at hvis_pub
      cases hvis_pub
  · by_cases hs_new : s = newName
    · subst hs_new
      constructor
      · intro d hfd hvis_pub
        simp only [findDecl, renameLocalInModule] at hfd
        rw [findDecl_rename_new m.decls oldName s hfresh_all hlocal_all] at hfd
        change (findDecl m oldName).map (fun x => { x with name := s }) = some d at hfd
        rw [hfold] at hfd
        simp only [Option.map_some, Option.some.injEq] at hfd
        rw [← hfd, hvis_old] at hvis_pub
        cases hvis_pub
      · intro d hfd _
        rw [hval.new_fresh_decl] at hfd
        cases hfd
    · have heq : findDecl (renameLocalInModule m oldName newName) s = findDecl m s :=
        findDecl_rename_other m.decls oldName newName s hs_old hs_new
      constructor
      · intro d hfd _; rw [← heq]; exact hfd
      · intro d hfd _; rw [heq]; exact hfd

/-- Helper: `findModule` on `renameLocalInWorkspace ws targetMod oldName newName`. -/
theorem findModule_renameLocalInWorkspace
    (ws : Workspace) (targetMod mid : ModId) (oldName newName : SymId) :
    findModule (renameLocalInWorkspace ws targetMod oldName newName) mid =
      (findModule ws mid).map (fun m =>
        if m.id == targetMod then renameLocalInModule m oldName newName else m) := by
  induction ws with
  | nil => rfl
  | cons m0 rest ih =>
      simp only [renameLocalInWorkspace, List.map_cons, findModule, List.find?_cons]
      have hid : (if m0.id == targetMod then renameLocalInModule m0 oldName newName else m0).id =
          m0.id := by
        split <;> rfl
      rw [hid]
      cases (m0.id == mid)
      · exact ih
      · rfl

private theorem findModule_id_eq {ws : Workspace} {mid : ModId} {m : ModuleUnit}
    (h : findModule ws mid = some m) : m.id = mid := by
  have h1 := List.find?_eq_some_iff_append.mp h
  exact eq_of_beq h1.1

/-- Helper: public-only lookup in any target module `tmod` yields the exact same `Option Decl`
    in `renameLocalInWorkspace ws m0.id oldName newName` and in `ws`. -/
private def lookupPublicDecl (ws : Workspace) (tmod : ModId) (sym : SymId) : Option Decl :=
  match findModule ws tmod with
  | none => none
  | some tm =>
      match findDecl tm sym with
      | none => none
      | some td => if td.vis == .pub then some td else none

private theorem lookupPublicDecl_rename_eq
    (ws : Workspace) (m0 : ModuleUnit) (oldName newName : SymId)
    (hMods : DistinctMods ws) (hm0 : m0 ∈ ws)
    (hval : ValidLocalAlphaRename m0 oldName newName)
    (tmod : ModId) (sym : SymId) :
    lookupPublicDecl (renameLocalInWorkspace ws m0.id oldName newName) tmod sym =
      lookupPublicDecl ws tmod sym := by
  simp only [lookupPublicDecl]
  rw [findModule_renameLocalInWorkspace]
  cases hfm : findModule ws tmod with
  | none => rfl
  | some tm =>
      simp only [Option.map_some]
      by_cases htm : tm.id = m0.id
      · have hcond : (tm.id == m0.id) = true := by simp [htm]
        rw [hcond]; simp only [ite_true]
        have htmod : tmod = m0.id := by rw [← findModule_id_eq hfm, htm]
        subst htmod
        have hfm0 := findModule_of_mem_nodup hMods hm0
        rw [hfm0] at hfm
        injection hfm with heq_tm
        subst heq_tm
        have hpub := public_exports_invariant_under_local_rename m0 oldName newName sym hval
        cases h1 : findDecl (renameLocalInModule m0 oldName newName) sym with
        | none =>
            cases h2 : findDecl m0 sym with
            | none => rfl
            | some d2 =>
                cases hv2 : d2.vis with
                | localVis => simp [hv2]
                | pub =>
                    have := hpub.2 d2 h2 hv2
                    rw [h1] at this; cases this
        | some d1 =>
            cases hv1 : d1.vis with
            | localVis =>
                cases h2 : findDecl m0 sym with
                | none => simp [hv1]
                | some d2 =>
                    cases hv2 : d2.vis with
                    | localVis => simp [hv1, hv2]
                    | pub =>
                        have := hpub.2 d2 h2 hv2
                        rw [h1] at this
                        injection this with heq
                        rw [heq, hv2] at hv1; cases hv1
            | pub =>
                have h2 := hpub.1 d1 h1 hv1
                rw [h2]
      · have hcond : (tm.id == m0.id) = false := beq_false_of_ne htm
        rw [hcond]; simp only [Bool.false_eq_true, ite_false]

private theorem resolveQual_toOption_eq_lookupPublic
    (ws : Workspace) (curMod : ModId) (alias : String) (sym : SymId) :
    (resolveQual ws curMod alias sym).toOption.map Prod.snd =
      match findModule ws curMod with
      | none => none
      | some cm =>
          match findUnitAliasTarget cm.imports alias with
          | none => none
          | some tmod => lookupPublicDecl ws tmod sym := by
  simp only [resolveQual, lookupPublicDecl]
  cases findModule ws curMod with
  | none => rfl
  | some cm =>
      dsimp only
      cases findUnitAliasTarget cm.imports alias with
      | none => rfl
      | some tmod =>
          dsimp only
          cases findModule ws tmod with
          | none => rfl
          | some tm =>
              dsimp only
              cases findDecl tm sym with
              | none => rfl
              | some td =>
                  dsimp only
                  cases td.vis <;> rfl

private theorem resolveUnqual_toOption_eq
    (ws : Workspace) (curMod : ModId) (sym : SymId) :
    (resolveUnqual ws curMod sym).toOption.map Prod.snd =
      match findModule ws curMod with
      | none => none
      | some cm =>
          match findDecl cm sym with
          | some d => some d
          | none =>
              match findSelectiveImportTarget cm.imports sym with
              | none => none
              | some tmod => lookupPublicDecl ws tmod sym := by
  simp only [resolveUnqual, lookupPublicDecl]
  cases findModule ws curMod with
  | none => rfl
  | some cm =>
      dsimp only
      cases findDecl cm sym with
      | some _ => rfl
      | none =>
          dsimp only
          cases findSelectiveImportTarget cm.imports sym with
          | none => rfl
          | some tmod =>
              dsimp only
              cases findModule ws tmod with
              | none => rfl
              | some tm =>
                  dsimp only
                  cases findDecl tm sym with
                  | none => rfl
                  | some td =>
                      dsimp only
                      cases td.vis <;> rfl

private theorem evalExprOpt_unqual (ws : Workspace) (curMod : ModId) (sym : SymId) :
    evalExprOpt ws curMod (.unqual sym) =
      ((resolveUnqual ws curMod sym).toOption.map Prod.snd).map Decl.val := by
  simp only [evalExprOpt, evalExpr]
  cases resolveUnqual ws curMod sym <;> rfl

private theorem evalExprOpt_qual (ws : Workspace) (curMod : ModId) (al : String) (sym : SymId) :
    evalExprOpt ws curMod (.qual al sym) =
      ((resolveQual ws curMod al sym).toOption.map Prod.snd).map Decl.val := by
  simp only [evalExprOpt, evalExpr]
  cases resolveQual ws curMod al sym <;> rfl

private theorem evalExprOpt_add (ws : Workspace) (curMod : ModId) (a b : Expr) :
    evalExprOpt ws curMod (.add a b) =
      match evalExprOpt ws curMod a, evalExprOpt ws curMod b with
      | some v1, some v2 => some (v1 + v2)
      | _, _ => none := by
  simp only [evalExprOpt, evalExpr]
  cases evalExpr ws curMod a with
  | error _ => rfl
  | ok v1 =>
      cases evalExpr ws curMod b with
      | error _ => rfl
      | ok v2 => rfl

private theorem validateSelectiveSyms_rename_ok_iff
    (m0 : ModuleUnit) (oldName newName : SymId)
    (hval : ValidLocalAlphaRename m0 oldName newName) (syms : List SymId) :
    validateSelectiveSyms (renameLocalInModule m0 oldName newName) syms = .ok () ↔
    validateSelectiveSyms m0 syms = .ok () := by
  induction syms with
  | nil => simp [validateSelectiveSyms]
  | cons s rest ih =>
      have hpub := public_exports_invariant_under_local_rename m0 oldName newName s hval
      simp only [validateSelectiveSyms]
      constructor
      · intro h
        cases hfd : findDecl (renameLocalInModule m0 oldName newName) s with
        | none => rw [hfd] at h; cases h
        | some d =>
            rw [hfd] at h; dsimp only at h
            cases hv : d.vis with
            | localVis => rw [hv] at h; cases h
            | pub =>
                rw [hv] at h; dsimp only at h
                rw [hpub.1 d hfd hv]; dsimp only
                rw [hv]; dsimp only
                exact ih.mp h
      · intro h
        cases hfd : findDecl m0 s with
        | none => rw [hfd] at h; cases h
        | some d =>
            rw [hfd] at h; dsimp only at h
            cases hv : d.vis with
            | localVis => rw [hv] at h; cases h
            | pub =>
                rw [hv] at h; dsimp only at h
                rw [hpub.2 d hfd hv]; dsimp only
                rw [hv]; dsimp only
                exact ih.mpr h

/-- **Master Theorem F1.6 — Alpha-Equivalence of Private (`local`) Symbols**:
    Given a well-formed workspace (`DistinctMods ws`), a module `m0 ∈ ws`, and a valid fresh
    alpha-rename `oldName ↦ newName` of a `local` symbol in `m0`:
    1. **Sibling Module Non-Interference**: For every sibling module `curMod ≠ m0.id` and
       every expression `e`, observable evaluation `evalExprOpt` in the renamed workspace is
       identical to the original workspace.
    2. **Self-Module Alpha-Equivalence**: Inside `m0` itself, for every expression `e` not
       already referencing the fresh name `newName` unqualified, `evalExprOpt` of
       `renameUnqualExpr oldName newName e` in the renamed workspace equals `evalExprOpt` of
       `e` in the original workspace.
    3. **Workspace Validation Invariance**: `validateWorkspace` succeeds on the renamed
       workspace iff it succeeds on the original workspace. -/
theorem alpha_equivalence_local_rename
    (ws : Workspace) (m0 : ModuleUnit) (oldName newName : SymId)
    (hMods : DistinctMods ws) (hm0 : m0 ∈ ws)
    (hval : ValidLocalAlphaRename m0 oldName newName) :
    let ws' := renameLocalInWorkspace ws m0.id oldName newName
    (∀ (curMod : ModId), curMod ≠ m0.id → ∀ (e : Expr),
        evalExprOpt ws' curMod e = evalExprOpt ws curMod e) ∧
    (∀ (e : Expr), ExprFreeOfUnqual newName e →
        evalExprOpt ws' m0.id (renameUnqualExpr oldName newName e) = evalExprOpt ws m0.id e) ∧
    (validateWorkspace ws' = .ok () ↔ validateWorkspace ws = .ok ()) := by
  intro ws'
  have hfm0 : findModule ws m0.id = some m0 := findModule_of_mem_nodup hMods hm0
  have hpub_eq := lookupPublicDecl_rename_eq ws m0 oldName newName hMods hm0 hval
  have hfm_other : ∀ curMod, curMod ≠ m0.id → findModule ws' curMod = findModule ws curMod := by
    intro curMod hne
    rw [findModule_renameLocalInWorkspace]
    cases hfm : findModule ws curMod with
    | none => rfl
    | some cm =>
        simp only [Option.map_some]
        have hcm_id : cm.id = curMod := findModule_id_eq hfm
        have hc : (cm.id == m0.id) = false := by rw [hcm_id]; exact beq_false_of_ne hne
        rw [hc]; simp only [Bool.false_eq_true, ite_false]
  have hfm_self : findModule ws' m0.id = some (renameLocalInModule m0 oldName newName) := by
    rw [findModule_renameLocalInWorkspace, hfm0]
    simp
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Sibling module non-interference
    intro curMod hne e
    induction e with
    | lit n => rfl
    | unqual sym =>
        rw [evalExprOpt_unqual ws', evalExprOpt_unqual ws]
        rw [resolveUnqual_toOption_eq ws', resolveUnqual_toOption_eq ws]
        rw [hfm_other curMod hne]
        cases findModule ws curMod with
        | none => rfl
        | some cm =>
            dsimp only
            cases findDecl cm sym with
            | some _ => rfl
            | none =>
                dsimp only
                cases findSelectiveImportTarget cm.imports sym with
                | none => rfl
                | some tmod => dsimp only [ws']; rw [hpub_eq tmod sym]
    | qual al sym =>
        rw [evalExprOpt_qual ws', evalExprOpt_qual ws]
        rw [resolveQual_toOption_eq_lookupPublic ws', resolveQual_toOption_eq_lookupPublic ws]
        rw [hfm_other curMod hne]
        cases findModule ws curMod with
        | none => rfl
        | some cm =>
            dsimp only
            cases findUnitAliasTarget cm.imports al with
            | none => rfl
            | some tmod => dsimp only [ws']; rw [hpub_eq tmod sym]
    | add e1 e2 ih1 ih2 =>
        rw [evalExprOpt_add ws', evalExprOpt_add ws, ih1, ih2]
  · -- Part 2: Self-module alpha-equivalence
    rcases hval.old_is_local with ⟨dold, hfold, hvis_old⟩
    have hfresh_all : ∀ d ∈ m0.decls, d.name ≠ newName :=
      findDecl_none_iff.mp hval.new_fresh_decl
    have hlocal_all : ∀ d ∈ m0.decls, d.name = oldName → d.vis = .localVis := by
      intro d hmem hname
      have heq := unique_decl_of_findDecl hval.distinct_decls hfold d hmem hname
      rw [heq, hvis_old]
    intro e hfree
    induction e with
    | lit n => rfl
    | unqual sym =>
        simp only [ExprFreeOfUnqual] at hfree
        simp only [renameUnqualExpr]
        by_cases hsym : sym = oldName
        · subst hsym
          simp only [beq_self_eq_true, ite_true]
          rw [evalExprOpt_unqual ws', evalExprOpt_unqual ws]
          rw [resolveUnqual_toOption_eq ws', resolveUnqual_toOption_eq ws]
          rw [hfm_self, hfm0]; dsimp only
          have hfd_new : findDecl (renameLocalInModule m0 sym newName) newName =
              some { dold with name := newName } := by
            simp only [findDecl, renameLocalInModule]
            rw [findDecl_rename_new m0.decls sym newName hfresh_all hlocal_all]
            change (findDecl m0 sym).map (fun d => { d with name := newName }) = _
            rw [hfold]
            rfl
          rw [hfd_new, hfold]
          rfl
        · have hb : (sym == oldName) = false := beq_false_of_ne hsym
          rw [hb]; simp only [Bool.false_eq_true, ite_false]
          rw [evalExprOpt_unqual ws', evalExprOpt_unqual ws]
          rw [resolveUnqual_toOption_eq ws', resolveUnqual_toOption_eq ws]
          rw [hfm_self, hfm0]; dsimp only
          have hfd_eq : findDecl (renameLocalInModule m0 oldName newName) sym = findDecl m0 sym :=
            findDecl_rename_other m0.decls oldName newName sym hsym hfree
          rw [hfd_eq]
          cases findDecl m0 sym with
          | some _ => rfl
          | none =>
              dsimp only
              have himps : (renameLocalInModule m0 oldName newName).imports = m0.imports := rfl
              rw [himps]
              cases findSelectiveImportTarget m0.imports sym with
              | none => rfl
              | some tmod => dsimp only [ws']; rw [hpub_eq tmod sym]
    | qual al sym =>
        simp only [renameUnqualExpr]
        rw [evalExprOpt_qual ws', evalExprOpt_qual ws]
        rw [resolveQual_toOption_eq_lookupPublic ws', resolveQual_toOption_eq_lookupPublic ws]
        rw [hfm_self, hfm0]; dsimp only
        have himps : (renameLocalInModule m0 oldName newName).imports = m0.imports := rfl
        rw [himps]
        cases findUnitAliasTarget m0.imports al with
        | none => rfl
        | some tmod => dsimp only [ws']; rw [hpub_eq tmod sym]
    | add e1 e2 ih1 ih2 =>
        rcases hfree with ⟨hf1, hf2⟩
        simp only [renameUnqualExpr]
        rw [evalExprOpt_add ws', evalExprOpt_add ws, ih1 hf1, ih2 hf2]
  · -- Part 3: Workspace validation invariance
    have hvi_iff : ∀ imp, validateImport ws' imp = .ok () ↔ validateImport ws imp = .ok () := by
      intro imp
      cases imp with
      | wholeUnit target al =>
          simp only [validateImport]
          rw [findModule_renameLocalInWorkspace]
          cases findModule ws target <;> simp
      | selective target syms =>
          simp only [validateImport]
          rw [findModule_renameLocalInWorkspace]
          cases hfm : findModule ws target with
          | none => simp
          | some tm =>
              simp only [Option.map_some]
              by_cases htm : tm.id = m0.id
              · have hc : (tm.id == m0.id) = true := by simp [htm]
                rw [hc]; simp only [ite_true]
                have htmod : target = m0.id := by rw [← findModule_id_eq hfm, htm]
                subst htmod
                rw [hfm0] at hfm
                injection hfm with heq_tm
                subst heq_tm
                exact validateSelectiveSyms_rename_ok_iff m0 oldName newName hval syms
              · have hc : (tm.id == m0.id) = false := beq_false_of_ne htm
                rw [hc]; simp only [Bool.false_eq_true, ite_false]
    have hvmi_iff : ∀ imps,
        validateModuleImports ws' imps = .ok () ↔ validateModuleImports ws imps = .ok () := by
      intro imps
      induction imps with
      | nil => simp [validateModuleImports]
      | cons i0 rest ih =>
          simp only [validateModuleImports]
          constructor
          · intro h
            cases h1 : validateImport ws' i0 with
            | error _ => rw [h1] at h; cases h
            | ok _ =>
                rw [h1] at h; dsimp only at h
                rw [(hvi_iff i0).mp h1]; dsimp only
                exact ih.mp h
          · intro h
            cases h1 : validateImport ws i0 with
            | error _ => rw [h1] at h; cases h
            | ok _ =>
                rw [h1] at h; dsimp only at h
                rw [(hvi_iff i0).mpr h1]; dsimp only
                exact ih.mpr h
    have hgo_iff : ∀ ms,
        validateWorkspace.go ws' (ms.map (fun m =>
          if m.id == m0.id then renameLocalInModule m oldName newName else m)) = .ok () ↔
        validateWorkspace.go ws ms = .ok () := by
      intro ms
      induction ms with
      | nil => simp [validateWorkspace.go]
      | cons m rest ih =>
          simp only [List.map_cons, validateWorkspace.go]
          have himps : (if m.id == m0.id then renameLocalInModule m oldName newName else m).imports =
              m.imports := by
            split <;> rfl
          rw [himps]
          constructor
          · intro h
            cases h1 : validateModuleImports ws' m.imports with
            | error _ => rw [h1] at h; cases h
            | ok _ =>
                rw [h1] at h; dsimp only at h
                rw [(hvmi_iff m.imports).mp h1]; dsimp only
                exact ih.mp h
          · intro h
            cases h1 : validateModuleImports ws m.imports with
            | error _ => rw [h1] at h; cases h
            | ok _ =>
                rw [h1] at h; dsimp only at h
                rw [(hvmi_iff m.imports).mpr h1]; dsimp only
                exact ih.mpr h
    exact hgo_iff ws

/-! ============================================================================
    Part 4: Codex P0 F2 — Normalized Path Resolution (`a.b -> a/b.zed | a/b/lib.zed`),
            Manifest/Pin Provenance & Fail-Closed Unreadable-Manifest Handling
    ============================================================================ -/

/-- Normalized filesystem path represented as a sequence of clean directory/file segments. -/
abbrev PathSegs := List String

/-- Predicate for a single safe path/module segment: non-empty, not `"."` or `".."`,
    and containing no `'/'` or `'.'` characters (preventing traversal and raw-dot dirs). -/
def isSafeSeg (s : String) : Bool :=
  s != "" && s != "." && s != ".." && s.toList.all (fun c => c != '/' && c != '.')

/-- Predicate for a valid dotted module path: non-empty list of safe segments. -/
def isValidModPath (m : ModId) : Bool :=
  !m.isEmpty && m.all isSafeSeg

/-- Predicate for a clean base directory path (all segments safe). -/
def isCleanBase (base : PathSegs) : Bool :=
  base.all isSafeSeg

/-- Appends `.zed` to the final segment of a non-empty path list (`["a", "b"] ↦ ["a", "b.zed"]`). -/
def appendZedExt : List String → List String
  | [] => []
  | [last] => [last ++ ".zed"]
  | h :: t => h :: appendZedExt t

/-- Normalized file candidate for dotted module `m` under `base`:
    `a.b -> base/a/b.zed`. -/
def toFileCandidate (base : PathSegs) (m : ModId) : PathSegs :=
  base ++ appendZedExt m

/-- Normalized directory-library candidate for dotted module `m` under `base`:
    `a.b -> base/a/b/lib.zed` (NEVER `base/a.b/lib.zed`). -/
def toLibCandidate (base : PathSegs) (m : ModId) : PathSegs :=
  base ++ m ++ ["lib.zed"]

/-- Ordered normalized candidate list `[a/b.zed, a/b/lib.zed]` under `base`. -/
def normalizedCandidates (base : PathSegs) (m : ModId) : List PathSegs :=
  [toFileCandidate base m, toLibCandidate base m]

/-- Renders normalized path segments with `/` separators (for human-readable auditability). -/
def renderSlashPath (segs : PathSegs) : String :=
  String.intercalate "/" segs

/-- Virtual filesystem mapping normalized `PathSegs` to an optional content digest (`Nat`). -/
abbrev Vfs := PathSegs → Option Nat

/-- Manifest dependency declaration (`pkg = { path = root, pin = expectedPin }`). -/
structure DepEntry where
  pkg         : String
  root        : PathSegs
  expectedPin : Option Nat
  deriving DecidableEq, Repr

/-- Manifest pin table entry (`pkg -> digest`). -/
structure PinEntry where
  pkg    : String
  digest : Nat
  deriving DecidableEq, Repr

/-- Manifest read state at workspace root (`zed.manifest`):
    - `absent`: no `zed.manifest` exists at workspace root,
    - `readable deps pins`: manifest successfully read & parsed,
    - `unreadable msg`: `zed.manifest` exists (or was requested) but failed I/O, UTF-8, or parse. -/
inductive ManifestReadState where
  | absent
  | readable   : List DepEntry → List PinEntry → ManifestReadState
  | unreadable : String → ManifestReadState
  deriving DecidableEq, Repr

/-- Provenance tag attached to every resolved module. -/
inductive Provenance where
  | manifestPinned   : String → PathSegs → Nat → Provenance
  | manifestUnpinned : String → PathSegs → Provenance
  | workspaceLocal   : PathSegs → Provenance
  deriving DecidableEq, Repr

/-- Successfully resolved module carrying its canonical `ModId`, normalized disk path,
    observed file digest, and explicit provenance. -/
structure ResolvedModule where
  modId    : ModId
  diskPath : PathSegs
  digest   : Nat
  prov     : Provenance
  deriving DecidableEq, Repr

/-- Fail-closed module/manifest resolution error taxonomy. -/
inductive ResolveError where
  | unreadableManifest : String → ResolveError
  | invalidModPath     : ModId → ResolveError
  | invalidDepRoot     : String → ResolveError
  | missingPin         : String → ResolveError
  | pinMismatch        : String → Nat → Nat → ResolveError
  | moduleNotFound     : ModId → ResolveError
  deriving DecidableEq, Repr

/-- Looks up a dependency entry by package name. -/
def findDep (deps : List DepEntry) (pkg : String) : Option DepEntry :=
  deps.find? (fun d => d.pkg == pkg)

/-- Looks up a pin digest by package name. -/
def findPin (pins : List PinEntry) (pkg : String) : Option Nat :=
  (pins.find? (fun p => p.pkg == pkg)).map PinEntry.digest

/-- Resolves a module against normalized `[file, lib]` candidates in `fs`. -/
def probeNormalized (fs : Vfs) (base : PathSegs) (m : ModId) : Option (PathSegs × Nat) :=
  let pFile := toFileCandidate base m
  match fs pFile with
  | some dig => some (pFile, dig)
  | none =>
      let pLib := toLibCandidate base m
      match fs pLib with
      | some dig => some (pLib, dig)
      | none => none

/-- Resolves a single module `m` under `base`, `manifest`, and `requirePins` with:
    1. Fail-closed unreadable-manifest gate (NEVER falls back to empty deps!),
    2. Strict `isValidModPath` validation,
    3. Normalized `a.b -> a/b.zed | a/b/lib.zed` lookup,
    4. Pin-digest verification and explicit provenance recording. -/
def resolveModuleWithManifest
    (fs : Vfs) (base : PathSegs) (manifest : ManifestReadState)
    (requirePins : Bool) (m : ModId) : Except ResolveError ResolvedModule :=
  match manifest with
  | .unreadable msg => .error (.unreadableManifest msg)
  | .absent =>
      if !isValidModPath m then .error (.invalidModPath m)
      else
        match probeNormalized fs base m with
        | some (p, dig) => .ok ⟨m, p, dig, .workspaceLocal base⟩
        | none => .error (.moduleNotFound m)
  | .readable deps pins =>
      if !isValidModPath m then .error (.invalidModPath m)
      else
        match m with
        | [] => .error (.invalidModPath m)
        | pkg :: rest =>
            match findDep deps pkg with
            | some dep =>
                if !isCleanBase dep.root then .error (.invalidDepRoot pkg)
                else
                  let probed : Option (PathSegs × Nat) :=
                    if rest.isEmpty then
                      let pLib := dep.root ++ ["lib.zed"]
                      (fs pLib).map (fun d => (pLib, d))
                    else
                      probeNormalized fs dep.root rest
                  match probed with
                  | none => .error (.moduleNotFound m)
                  | some (p, dig) =>
                      let expectedOpt : Option Nat :=
                        match dep.expectedPin with
                        | some ep => some ep
                        | none => findPin pins pkg
                      match expectedOpt with
                      | some exp =>
                          if dig == exp then
                            .ok ⟨m, p, dig, .manifestPinned pkg dep.root exp⟩
                          else
                            .error (.pinMismatch pkg exp dig)
                      | none =>
                          if requirePins then
                            .error (.missingPin pkg)
                          else
                            .ok ⟨m, p, dig, .manifestUnpinned pkg dep.root⟩
            | none =>
                match probeNormalized fs base m with
                | some (p, dig) => .ok ⟨m, p, dig, .workspaceLocal base⟩
                | none => .error (.moduleNotFound m)

/-! ### F2 Normalization, Injectivity, Traversal-Freedom & Provenance Theorems -/

private theorem appendZedExt_length (m : List String) : (appendZedExt m).length = m.length := by
  induction m with
  | nil => rfl
  | cons h t ih =>
      cases t with
      | nil => rfl
      | cons h2 t2 =>
          simp only [appendZedExt, List.length_cons]
          exact congrArg Nat.succ ih

/-- **Theorem F2.1 — Normalized File & Directory-Lib Candidates Are Always Distinct**:
    For every base path `base` and module path `m`, `toFileCandidate base m ≠ toLibCandidate base m`
    (e.g., `a/b.zed ≠ a/b/lib.zed`) because their segment counts differ by 1. -/
theorem normalized_candidates_distinct (base : PathSegs) (m : ModId) :
    toFileCandidate base m ≠ toLibCandidate base m := by
  intro h
  have hlen := congrArg List.length h
  simp only [toFileCandidate, toLibCandidate, List.length_append, List.length_singleton,
    appendZedExt_length] at hlen
  omega

private theorem appendZedExt_injective :
    ∀ {m1 m2 : List String}, appendZedExt m1 = appendZedExt m2 → m1 = m2
  | [], [], _ => rfl
  | [], h :: t, heq => by
      have hl := congrArg List.length heq
      simp [appendZedExt, appendZedExt_length] at hl
  | h :: t, [], heq => by
      have hl := congrArg List.length heq
      simp [appendZedExt, appendZedExt_length] at hl
  | [x], [y], h => by
      simp only [appendZedExt, List.cons.injEq, and_true] at h
      have hlist : x.toList ++ ".zed".toList = y.toList ++ ".zed".toList := by
        simpa [String.toList_append] using congrArg String.toList h
      have hx : x.toList = y.toList := List.append_cancel_right hlist
      have hstr : x = y := by
        have h1 := congrArg String.ofList hx
        simpa using h1
      rw [hstr]
  | [x], y1 :: y2 :: ys, h => by
      have hl := congrArg List.length h
      simp [appendZedExt_length] at hl
  | x1 :: x2 :: xs, [y], h => by
      have hl := congrArg List.length h
      simp [appendZedExt_length] at hl
  | x1 :: x2 :: xs, y1 :: y2 :: ys, h => by
      simp only [appendZedExt, List.cons.injEq] at h
      have htail := appendZedExt_injective h.2
      rw [h.1, htail]

/-- **Theorem F2.2 — Normalized File Path Injectivity**:
    Distinct module paths `m1 ≠ m2` never collide on their normalized `.zed` file candidate. -/
theorem normalized_file_path_injective (base : PathSegs) (m1 m2 : ModId)
    (h : toFileCandidate base m1 = toFileCandidate base m2) : m1 = m2 := by
  simp only [toFileCandidate] at h
  exact appendZedExt_injective (List.append_cancel_left h)

/-- **Theorem F2.3 — Normalized Library Path Injectivity**:
    Distinct module paths `m1 ≠ m2` never collide on their normalized `/lib.zed` candidate. -/
theorem normalized_lib_path_injective (base : PathSegs) (m1 m2 : ModId)
    (h : toLibCandidate base m1 = toLibCandidate base m2) : m1 = m2 := by
  simp only [toLibCandidate, List.append_assoc] at h
  exact List.append_cancel_right (List.append_cancel_left h)

private theorem isSafeSeg_ne_dotdot {s : String} (h : isSafeSeg s = true) :
    s ≠ ".." ∧ s ≠ "." ∧ s ≠ "" := by
  simp only [isSafeSeg, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.2, h.1.1.2, h.1.1.1⟩

private theorem appendZedExt_no_dotdot :
    ∀ {m : List String}, m.all isSafeSeg = true →
      ∀ seg ∈ appendZedExt m, seg ≠ ".." ∧ seg ≠ "." ∧ seg ≠ ""
  | [], _, _, hmem => nomatch hmem
  | [x], _, seg, hmem => by
      simp only [appendZedExt, List.mem_singleton] at hmem
      subst hmem
      have h4 : ".zed".length = 4 := rfl
      have h2 : "..".length = 2 := rfl
      have h1 : ".".length = 1 := rfl
      have h0 : "".length = 0 := rfl
      refine ⟨?_, ?_, ?_⟩
      · intro h; have hl := congrArg String.length h; rw [String.length_append, h4, h2] at hl; omega
      · intro h; have hl := congrArg String.length h; rw [String.length_append, h4, h1] at hl; omega
      · intro h; have hl := congrArg String.length h; rw [String.length_append, h4, h0] at hl; omega
  | h1 :: h2 :: t, hall, seg, hmem => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have htail : (h2 :: t).all isSafeSeg = true := by
        simp only [List.all_cons, Bool.and_eq_true]
        exact hall.2
      simp only [appendZedExt, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact isSafeSeg_ne_dotdot hall.1
      · exact appendZedExt_no_dotdot htail seg hrest

/-- **Theorem F2.4 — Normalized Paths Are Traversal-Free**:
    For any clean base directory and valid module path `m`, neither `toFileCandidate base m`
    nor `toLibCandidate base m` contains `".."`, `"."`, or empty segments. -/
theorem normalized_path_no_traversal (base : PathSegs) (m : ModId)
    (hbase : isCleanBase base = true) (hm : isValidModPath m = true) :
    (∀ seg ∈ toFileCandidate base m, seg ≠ ".." ∧ seg ≠ "." ∧ seg ≠ "") ∧
    (∀ seg ∈ toLibCandidate base m, seg ≠ ".." ∧ seg ≠ "." ∧ seg ≠ "") := by
  simp only [isValidModPath, Bool.and_eq_true] at hm
  have hbase_mem : ∀ seg ∈ base, seg ≠ ".." ∧ seg ≠ "." ∧ seg ≠ "" := by
    intro seg hseg
    exact isSafeSeg_ne_dotdot (List.all_eq_true.mp hbase seg hseg)
  have hm_mem : ∀ seg ∈ m, seg ≠ ".." ∧ seg ≠ "." ∧ seg ≠ "" := by
    intro seg hseg
    exact isSafeSeg_ne_dotdot (List.all_eq_true.mp hm.2 seg hseg)
  constructor
  · intro seg hmem
    rcases List.mem_append.mp hmem with hb | hf
    · exact hbase_mem seg hb
    · exact appendZedExt_no_dotdot hm.2 seg hf
  · intro seg hmem
    rcases List.mem_append.mp hmem with hbm | hlib
    · rcases List.mem_append.mp hbm with hb | hm'
      · exact hbase_mem seg hb
      · exact hm_mem seg hm'
    · simp only [List.mem_singleton] at hlib
      subst hlib
      exact ⟨by decide, by decide, by decide⟩

/-- **Concrete Normalization Witness (`a.b -> a/b.zed | a/b/lib.zed`)**:
    Verifies by kernel reduction that `["a", "b"]` normalizes to `a/b.zed` and `a/b/lib.zed`,
    NOT `a.b/lib.zed`. -/
theorem normalized_dotted_ab_witness :
    renderSlashPath (toFileCandidate [] ["a", "b"]) = "a/b.zed" ∧
    renderSlashPath (toLibCandidate [] ["a", "b"]) = "a/b/lib.zed" ∧
    renderSlashPath (toLibCandidate [] ["a", "b"]) ≠ "a.b/lib.zed" := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- **Master Theorem F2.5 — Fail-Closed Unreadable-Manifest Handling**:
    Whenever `manifest = .unreadable msg`, `resolveModuleWithManifest` ALWAYS fails closed
    with `.error (.unreadableManifest msg)` — regardless of `fs`, `base`, `requirePins`, or
    the requested module `m`. It NEVER silently degrades to empty dependencies or local files. -/
theorem fail_closed_unreadable_manifest
    (fs : Vfs) (base : PathSegs) (msg : String) (requirePins : Bool) (m : ModId) :
    resolveModuleWithManifest fs base (.unreadable msg) requirePins m =
      .error (.unreadableManifest msg) :=
  rfl

/-- **Master Theorem F2.6 — Manifest & Pin Provenance Soundness**:
    Whenever `resolveModuleWithManifest fs base manifest requirePins m = .ok res`:
    1. `manifest` is NEVER `.unreadable _`,
    2. `isValidModPath m = true`,
    3. The resolved file exists in `fs` with the exact reported digest (`fs res.diskPath = some res.digest`),
    4. If `res.prov = .manifestPinned pkg root exp`, then `manifest = .readable deps pins`,
       `findDep deps pkg = some dep` with `dep.root = root`, `isCleanBase root = true`,
       `res.digest = exp`, and `exp` is authorized by `dep.expectedPin` or `findPin pins pkg`,
    5. If `requirePins = true`, `res.prov` is NEVER `.manifestUnpinned _ _`. -/
theorem manifest_pin_provenance_sound
    (fs : Vfs) (base : PathSegs) (manifest : ManifestReadState)
    (requirePins : Bool) (m : ModId) (res : ResolvedModule)
    (hok : resolveModuleWithManifest fs base manifest requirePins m = .ok res) :
    (∀ msg, manifest ≠ .unreadable msg) ∧
    isValidModPath m = true ∧
    fs res.diskPath = some res.digest ∧
    (∀ pkg root exp, res.prov = .manifestPinned pkg root exp →
      ∃ deps pins dep,
        manifest = .readable deps pins ∧
        findDep deps pkg = some dep ∧
        dep.root = root ∧
        isCleanBase root = true ∧
        res.digest = exp ∧
        (dep.expectedPin = some exp ∨ (dep.expectedPin = none ∧ findPin pins pkg = some exp))) ∧
    (requirePins = true → ∀ pkg root, res.prov ≠ .manifestUnpinned pkg root) := by
  have hprobe_fs : ∀ (b : PathSegs) (mp : ModId) (p : PathSegs) (d : Nat),
      probeNormalized fs b mp = some (p, d) → fs p = some d := by
    intro b mp p d hp
    simp only [probeNormalized] at hp
    cases hf1 : fs (toFileCandidate b mp) with
    | some d1 =>
        rw [hf1] at hp; dsimp only at hp
        injection hp with hpair
        injection hpair with hp1 hd1
        rw [← hp1, ← hd1, hf1]
    | none =>
        rw [hf1] at hp; dsimp only at hp
        cases hf2 : fs (toLibCandidate b mp) with
        | none => rw [hf2] at hp; cases hp
        | some d2 =>
            rw [hf2] at hp; dsimp only at hp
            injection hp with hpair
            injection hpair with hp2 hd2
            rw [← hp2, ← hd2, hf2]
  cases manifest with
  | unreadable msg =>
      simp [resolveModuleWithManifest] at hok
  | absent =>
      simp only [resolveModuleWithManifest] at hok
      cases hvm : isValidModPath m with
      | false => rw [hvm] at hok; simp at hok
      | true =>
          rw [hvm] at hok
          simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok
          cases hp : probeNormalized fs base m with
          | none => rw [hp] at hok; cases hok
          | some pd =>
              rw [hp] at hok; dsimp only at hok
              injection hok with hres
              subst hres
              exact ⟨(fun _ h => nomatch h), rfl, hprobe_fs base m pd.1 pd.2 hp,
                (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  | readable deps pins =>
      simp only [resolveModuleWithManifest] at hok
      cases hvm : isValidModPath m with
      | false => rw [hvm] at hok; simp at hok
      | true =>
          rw [hvm] at hok
          simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok
          cases m with
          | nil => cases hok
          | cons pkg rest =>
              dsimp only at hok
              cases hdep : findDep deps pkg with
              | none =>
                  rw [hdep] at hok; dsimp only at hok
                  cases hp : probeNormalized fs base (pkg :: rest) with
                  | none => rw [hp] at hok; cases hok
                  | some pd =>
                      rw [hp] at hok; dsimp only at hok
                      injection hok with hres
                      subst hres
                      exact ⟨(fun _ h => nomatch h), rfl,
                        hprobe_fs base (pkg :: rest) pd.1 pd.2 hp,
                        (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
              | some dep =>
                  rw [hdep] at hok; dsimp only at hok
                  cases hcb : isCleanBase dep.root with
                  | false => rw [hcb] at hok; simp at hok
                  | true =>
                      rw [hcb] at hok
                      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hok
                      have hprobed_fs : ∀ p dig,
                          (if rest.isEmpty then
                            (fs (dep.root ++ ["lib.zed"])).map (fun d => (dep.root ++ ["lib.zed"], d))
                           else
                            probeNormalized fs dep.root rest) = some (p, dig) →
                          fs p = some dig := by
                        intro p dig hp
                        cases hre : rest.isEmpty with
                        | true =>
                            rw [hre] at hp; simp only [ite_true] at hp
                            cases hfl : fs (dep.root ++ ["lib.zed"]) with
                            | none => rw [hfl] at hp; cases hp
                            | some d0 =>
                                rw [hfl] at hp
                                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                                rw [← hp.1, ← hp.2, hfl]
                        | false =>
                            rw [hre] at hp; simp only [Bool.false_eq_true, ite_false] at hp
                            exact hprobe_fs dep.root rest p dig hp
                      generalize hpr :
                        (if rest.isEmpty then
                          (fs (dep.root ++ ["lib.zed"])).map (fun d => (dep.root ++ ["lib.zed"], d))
                         else
                          probeNormalized fs dep.root rest) = probed at hok hprobed_fs
                      cases probed with
                      | none => cases hok
                      | some pd =>
                          dsimp only at hok
                          have hfs_pd : fs pd.1 = some pd.2 := hprobed_fs pd.1 pd.2 rfl
                          cases hexp : dep.expectedPin with
                          | some ep =>
                              rw [hexp] at hok; dsimp only at hok
                              by_cases hdig : pd.2 = ep
                              · have hdb : (pd.2 == ep) = true := by simp [hdig]
                                rw [hdb] at hok; simp only [ite_true] at hok
                                injection hok with hres
                                subst hres
                                refine ⟨(fun _ h => nomatch h), rfl, hfs_pd, ?_,
                                  (fun _ _ _ h => nomatch h)⟩
                                intro pkg' root' exp' hpv
                                injection hpv with h1 h2 h3
                                subst h1; subst h2; subst h3
                                exact ⟨deps, pins, dep, rfl, hdep, rfl, hcb, hdig, Or.inl hexp⟩
                              · have hdb : (pd.2 == ep) = false := beq_false_of_ne hdig
                                rw [hdb] at hok; simp only [Bool.false_eq_true, ite_false] at hok
                                cases hok
                          | none =>
                              rw [hexp] at hok; dsimp only at hok
                              cases hpin : findPin pins pkg with
                              | some ep =>
                                  rw [hpin] at hok; dsimp only at hok
                                  by_cases hdig : pd.2 = ep
                                  · have hdb : (pd.2 == ep) = true := by simp [hdig]
                                    rw [hdb] at hok; simp only [ite_true] at hok
                                    injection hok with hres
                                    subst hres
                                    refine ⟨(fun _ h => nomatch h), rfl, hfs_pd, ?_,
                                      (fun _ _ _ h => nomatch h)⟩
                                    intro pkg' root' exp' hpv
                                    injection hpv with h1 h2 h3
                                    subst h1; subst h2; subst h3
                                    exact ⟨deps, pins, dep, rfl, hdep, rfl, hcb, hdig,
                                      Or.inr ⟨hexp, hpin⟩⟩
                                  · have hdb : (pd.2 == ep) = false := beq_false_of_ne hdig
                                    rw [hdb] at hok; simp only [Bool.false_eq_true, ite_false] at hok
                                    cases hok
                              | none =>
                                  rw [hpin] at hok; dsimp only at hok
                                  cases requirePins with
                                  | true => simp at hok
                                  | false =>
                                      simp only [Bool.false_eq_true, ite_false] at hok
                                      injection hok with hres
                                      subst hres
                                      exact ⟨(fun _ h => nomatch h), rfl, hfs_pd,
                                        (fun _ _ _ h => nomatch h),
                                        (fun hr _ _ _ => nomatch hr)⟩

/-- **Theorem F2.7 — Determinism of Normalized Manifest/Pin Resolution**:
    Resolution is a pure deterministic function of `(fs, base, manifest, requirePins, m)`. -/
theorem resolution_deterministic
    (fs : Vfs) (base : PathSegs) (manifest : ManifestReadState)
    (requirePins : Bool) (m : ModId) (r1 r2 : ResolvedModule)
    (h1 : resolveModuleWithManifest fs base manifest requirePins m = .ok r1)
    (h2 : resolveModuleWithManifest fs base manifest requirePins m = .ok r2) :
    r1 = r2 := by
  rw [h1] at h2
  injection h2

/-! ============================================================================
    Part 5: End-to-End Composition Theorem (Codex P0 F1 + F2 Unified Soundness)
    ============================================================================ -/

/-- **Master End-to-End Theorem — Codex P0 F1/F2 Workspace Scope & Path/Pin Soundness**:
    Given a validated multi-module workspace (`DistinctMods ws`, `validateWorkspace ws = .ok ()`)
    whose modules are resolved via `resolveModuleWithManifest` under a manifest `manifest`
    with `requirePins = true`:
    1. Every module `m ∈ ws` with `DistinctDecls m` has zero private-symbol collision under
       composite `(m.id, d.name)` linking and unqualified own-module lookup (`F1`).
    2. Cross-module `local` leakage is impossible via selective imports or qualified calls (`F1`).
    3. Any valid fresh alpha-renaming of a `local` symbol in `m0 ∈ ws` preserves sibling-module
       evaluation, self-module evaluation, and workspace validation (`F1`).
    4. Any unreadable manifest fails closed unconditionally (`F2`).
    5. Every resolved module carries a verified filesystem digest, valid normalized module path,
       and pin-verified provenance (`F2`). -/
theorem codex_f1_f2_workspace_scope_boundary_sound
    (ws : Workspace) (fs : Vfs) (base : PathSegs) (manifest : ManifestReadState)
    (hMods : DistinctMods ws) (hVal : validateWorkspace ws = .ok ())
    (hResolved : ∀ m ∈ ws, ∃ res, resolveModuleWithManifest fs base manifest true m.id = .ok res) :
    -- (1) Zero private-symbol collision across modules
    (∀ m ∈ ws, DistinctDecls m → ∀ d ∈ m.decls,
        lookupScopedTable (linkScopedTable ws) ⟨m.id, d.name⟩ = some d ∧
        resolveUnqual ws m.id d.name = .ok (m.id, d)) ∧
    -- (2) Zero cross-module local leakage (unqualified + qualified)
    (∀ curMod targetMod sym d,
        resolveUnqual ws curMod sym = .ok (targetMod, d) → targetMod ≠ curMod → d.vis = .pub) ∧
    (∀ curMod targetMod alias sym d,
        resolveQual ws curMod alias sym = .ok (targetMod, d) → d.vis = .pub) ∧
    -- (3) Alpha-equivalence of private (`local`) symbols
    (∀ m0 ∈ ws, ∀ oldName newName, ValidLocalAlphaRename m0 oldName newName →
        let ws' := renameLocalInWorkspace ws m0.id oldName newName
        (∀ curMod, curMod ≠ m0.id → ∀ e, evalExprOpt ws' curMod e = evalExprOpt ws curMod e) ∧
        (∀ e, ExprFreeOfUnqual newName e →
          evalExprOpt ws' m0.id (renameUnqualExpr oldName newName e) = evalExprOpt ws m0.id e) ∧
        (validateWorkspace ws' = .ok ())) ∧
    -- (4) Unreadable manifest fails closed
    (∀ msg m, resolveModuleWithManifest fs base (.unreadable msg) true m =
        .error (.unreadableManifest msg)) ∧
    -- (5) Every module in `ws` has valid normalized path, present digest, and no unpinned manifest dep
    (∀ m ∈ ws, ∃ res,
        resolveModuleWithManifest fs base manifest true m.id = .ok res ∧
        isValidModPath m.id = true ∧
        fs res.diskPath = some res.digest ∧
        (∀ pkg root, res.prov ≠ .manifestUnpinned pkg root)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm hdm d hd
    exact zero_private_symbol_collision ws m d hMods hdm hm hd
  · intro curMod targetMod sym d hres hne
    exact private_symbol_non_interference_unqual ws curMod targetMod sym d hres hne
  · intro curMod targetMod alias sym d hres
    exact (qualified_call_visibility_sound ws curMod targetMod alias sym d hres).1
  · intro m0 hm0 oldName newName hren
    have halpha := alpha_equivalence_local_rename ws m0 oldName newName hMods hm0 hren
    exact ⟨halpha.1, halpha.2.1, halpha.2.2.mpr hVal⟩
  · intro msg m
    exact fail_closed_unreadable_manifest fs base msg true m
  · intro m hm
    rcases hResolved m hm with ⟨res, hres⟩
    have hp := manifest_pin_provenance_sound fs base manifest true m.id res hres
    exact ⟨res, hres, hp.2.1, hp.2.2.1, hp.2.2.2.2 rfl⟩

/-! ============================================================================
    Part 6: Executable / Constructive Negative-Control Counterexamples
    (Proving What Breaks When Each F1 / F2 Guard Is Omitted)
    ============================================================================ -/

/-- **Buggy Flat Linker (Omits F1 Scoped Key `(ModId, SymId)`)**:
    Merges all declarations into a flat `SymId`-keyed table where later modules overwrite
    earlier modules' identically named `local` symbols. -/
def buggyFlatLink (ws : Workspace) : List (SymId × Decl) :=
  ws.foldl (fun acc m =>
    m.decls.foldl (fun tbl d => (d.name, d) :: tbl) acc) []

/-- **Negative Control 1 (`F1` — Omitting Per-Module Scoped Keys Causes Private Collision)**:
    Two modules `mod_a` and `mod_b` each define `local helper` (`10` vs `99`).
    - Under `buggyFlatLink`, looking up `"helper"` returns `99`, clobbering `mod_a`'s `10`!
    - Under hygienic `resolveUnqual`, `mod_a` gets `10` and `mod_b` gets `99` with zero collision. -/
theorem neg_ctrl_flat_link_private_collision :
    let modA : ModuleUnit := ⟨["mod_a"], [⟨"helper", .localVis, 10⟩], []⟩
    let modB : ModuleUnit := ⟨["mod_b"], [⟨"helper", .localVis, 99⟩], []⟩
    let ws : Workspace := [modA, modB]
    ((buggyFlatLink ws).find? (fun p => p.1 == "helper")).map (fun p => p.2.val) = some 99 ∧
    evalExpr ws ["mod_a"] (.unqual "helper") = .ok 10 ∧
    evalExpr ws ["mod_b"] (.unqual "helper") = .ok 99 := by
  exact ⟨rfl, rfl, rfl⟩

/-- **Buggy Selective Import Resolver (Omits F1 `vis == .pub` Guard)**:
    Resolves selectively imported symbols without checking `td.vis = .pub`. -/
def buggyResolveUnqualNoVisGuard (ws : Workspace) (curMod : ModId) (sym : SymId) :
    Except ScopeError (ModId × Decl) :=
  match findModule ws curMod with
  | none => .error (.unknownModule curMod)
  | some cm =>
      match findDecl cm sym with
      | some d => .ok (curMod, d)
      | none =>
          match findSelectiveImportTarget cm.imports sym with
          | none => .error (.unboundSymbol sym)
          | some tmod =>
              match findModule ws tmod with
              | none => .error (.unknownModule tmod)
              | some tm =>
                  match findDecl tm sym with
                  | none => .error (.unboundSymbol sym)
                  | some td => .ok (tmod, td)

/-- **Negative Control 2 (`F1` — Omitting Visibility Guard on Selective Import Leaks `local`)**:
    Module `mod_b` imports `mod_a.{secret}` where `secret` is `localVis`.
    - `buggyResolveUnqualNoVisGuard` leaks `secret = 42`!
    - Hygienic `resolveUnqual` and `validateWorkspace` both fail closed with `privateAccessDenied`. -/
theorem neg_ctrl_unguarded_selective_import_leaks_local :
    let modA : ModuleUnit := ⟨["mod_a"], [⟨"secret", .localVis, 42⟩], []⟩
    let modB : ModuleUnit := ⟨["mod_b"], [], [.selective ["mod_a"] ["secret"]]⟩
    let ws : Workspace := [modA, modB]
    buggyResolveUnqualNoVisGuard ws ["mod_b"] "secret" = .ok (["mod_a"], ⟨"secret", .localVis, 42⟩) ∧
    resolveUnqual ws ["mod_b"] "secret" = .error (.privateAccessDenied ["mod_a"] "secret") ∧
    validateWorkspace ws = .error (.privateAccessDenied ["mod_a"] "secret") := by
  exact ⟨rfl, rfl, rfl⟩

/-- **Buggy Qualified Call Resolver (Omits F1 `vis == .pub` Guard)**:
    Resolves `alias.sym` without checking `td.vis = .pub`. -/
def buggyResolveQualNoVisGuard (ws : Workspace) (curMod : ModId) (alias : String) (sym : SymId) :
    Except ScopeError (ModId × Decl) :=
  match findModule ws curMod with
  | none => .error (.unknownModule curMod)
  | some cm =>
      match findUnitAliasTarget cm.imports alias with
      | none => .error (.unknownAlias alias)
      | some tmod =>
          match findModule ws tmod with
          | none => .error (.unknownModule tmod)
          | some tm =>
              match findDecl tm sym with
              | none => .error (.unboundSymbol sym)
              | some td => .ok (tmod, td)

/-- **Negative Control 3 (`F1` — Omitting Visibility Guard on Qualified Call Leaks `local`)**:
    Module `mod_b` imports `mod_a as a` and calls `a.secret` where `secret` is `localVis`.
    - `buggyResolveQualNoVisGuard` leaks `secret = 42`!
    - Hygienic `resolveQual` fails closed with `privateAccessDenied`. -/
theorem neg_ctrl_unguarded_qualified_call_leaks_local :
    let modA : ModuleUnit := ⟨["mod_a"], [⟨"secret", .localVis, 42⟩], []⟩
    let modB : ModuleUnit := ⟨["mod_b"], [], [.wholeUnit ["mod_a"] "a"]⟩
    let ws : Workspace := [modA, modB]
    buggyResolveQualNoVisGuard ws ["mod_b"] "a" "secret" = .ok (["mod_a"], ⟨"secret", .localVis, 42⟩) ∧
    resolveQual ws ["mod_b"] "a" "secret" = .error (.privateAccessDenied ["mod_a"] "secret") := by
  exact ⟨rfl, rfl⟩

/-- **Buggy Unnormalized Lib-Path Probe (Omits F2 Dot-to-Slash Normalization)**:
    Joins raw dotted `"a.b"` with `"lib.zed"` (`["a.b", "lib.zed"]`) instead of `["a", "b", "lib.zed"]`. -/
def buggyUnnormalizedLibCandidate (base : PathSegs) (m : ModId) : PathSegs :=
  base ++ [String.intercalate "." m, "lib.zed"]

/-- **Negative Control 4 (`F2` — Unnormalized `a.b/lib.zed` Misses Valid `a/b/lib.zed` on Disk)**:
    On a filesystem containing `["a", "b", "lib.zed"]` with digest `123`, the buggy unnormalized
    probe looks up `["a.b", "lib.zed"]` and returns `none`, whereas normalized `resolveModuleWithManifest`
    finds `["a", "b", "lib.zed"]` with digest `123`. -/
theorem neg_ctrl_unnormalized_dot_lib_path_miss :
    let fs : Vfs := fun p => if p == ["a", "b", "lib.zed"] then some 123 else none
    fs (buggyUnnormalizedLibCandidate [] ["a", "b"]) = none ∧
    resolveModuleWithManifest fs [] .absent false ["a", "b"] =
      .ok ⟨["a", "b"], ["a", "b", "lib.zed"], 123, .workspaceLocal []⟩ := by
  have hv : isValidModPath ["a", "b"] = true := by decide
  refine ⟨rfl, ?_⟩
  simp [resolveModuleWithManifest, hv, probeNormalized, toFileCandidate, toLibCandidate, appendZedExt]

/-- **Buggy Fail-Open Manifest Loader (Omits F2 Fail-Closed Unreadable-Manifest Gate)**:
    Silently degrades `.unreadable msg` into `.absent` (empty dependency map). -/
def buggyResolveFailOpenManifest
    (fs : Vfs) (base : PathSegs) (manifest : ManifestReadState)
    (requirePins : Bool) (m : ModId) : Except ResolveError ResolvedModule :=
  let effective := match manifest with
    | .unreadable _ => ManifestReadState.absent
    | other => other
  resolveModuleWithManifest fs base effective requirePins m

/-- **Negative Control 5 (`F2` — Fail-Open Unreadable Manifest Silently Hijacks Resolution)**:
    When `zed.manifest` is unreadable (`EACCES`) and an unpinned local shadow `dep/util.zed`
    exists with digest `666`, the buggy fail-open loader silently resolves to the unpinned shadow!
    In contrast, `resolveModuleWithManifest` fails closed with `.error (.unreadableManifest "EACCES")`. -/
theorem neg_ctrl_fail_open_unreadable_manifest_hijack :
    let fs : Vfs := fun p => if p == ["dep", "util.zed"] then some 666 else none
    buggyResolveFailOpenManifest fs [] (.unreadable "EACCES") true ["dep", "util"] =
      .ok ⟨["dep", "util"], ["dep", "util.zed"], 666, .workspaceLocal []⟩ ∧
    resolveModuleWithManifest fs [] (.unreadable "EACCES") true ["dep", "util"] =
      .error (.unreadableManifest "EACCES") := by
  have hv : isValidModPath ["dep", "util"] = true := by decide
  refine ⟨?_, rfl⟩
  simp [buggyResolveFailOpenManifest, resolveModuleWithManifest, hv, probeNormalized,
        toFileCandidate, appendZedExt]

/-- **Buggy Unverified-Pin Loader (Omits F2 Pin-Digest Equality Check)**:
    Accepts any dependency file found under `dep.root` without checking `dig == exp`. -/
def buggyResolveNoPinCheck
    (fs : Vfs) (dep : DepEntry) (rest : ModId) : Option ResolvedModule :=
  match probeNormalized fs dep.root rest with
  | some (p, dig) => some ⟨dep.pkg :: rest, p, dig, .manifestUnpinned dep.pkg dep.root⟩
  | none => none

/-- **Negative Control 6 (`F2` — Omitting Pin Verification Accepts Tampered Digest)**:
    Manifest pins `dep` to digest `777`, but the file on disk has tampered digest `999`.
    - `buggyResolveNoPinCheck` silently accepts digest `999`!
    - `resolveModuleWithManifest` fails closed with `.error (.pinMismatch "dep" 777 999)`. -/
theorem neg_ctrl_unverified_pin_accepts_tampered_digest :
    let dep : DepEntry := ⟨"dep", ["vendor", "dep"], some 777⟩
    let manifest : ManifestReadState := .readable [dep] []
    let fs : Vfs := fun p => if p == ["vendor", "dep", "util.zed"] then some 999 else none
    buggyResolveNoPinCheck fs dep ["util"] =
      some ⟨["dep", "util"], ["vendor", "dep", "util.zed"], 999, .manifestUnpinned "dep" ["vendor", "dep"]⟩ ∧
    resolveModuleWithManifest fs [] manifest true ["dep", "util"] =
      .error (.pinMismatch "dep" 777 999) := by
  have hv : isValidModPath ["dep", "util"] = true := by decide
  have hc : isCleanBase ["vendor", "dep"] = true := by decide
  refine ⟨rfl, ?_⟩
  simp [resolveModuleWithManifest, hv, hc, findDep, probeNormalized, toFileCandidate, appendZedExt]

/-! ============================================================================
    Part 7: Zero-Trust Kernel Axiom Audit (`#print axioms` on EVERY Theorem)
    ============================================================================ -/

#print axioms scoped_key_injective
#print axioms distinct_modules_disjoint_scoped_keys
#print axioms zero_private_symbol_collision
#print axioms private_symbol_non_interference_unqual
#print axioms qualified_call_visibility_sound
#print axioms selective_import_validation_sound
#print axioms public_exports_invariant_under_local_rename
#print axioms alpha_equivalence_local_rename
#print axioms normalized_candidates_distinct
#print axioms normalized_file_path_injective
#print axioms normalized_lib_path_injective
#print axioms normalized_path_no_traversal
#print axioms normalized_dotted_ab_witness
#print axioms fail_closed_unreadable_manifest
#print axioms manifest_pin_provenance_sound
#print axioms resolution_deterministic
#print axioms codex_f1_f2_workspace_scope_boundary_sound
#print axioms neg_ctrl_flat_link_private_collision
#print axioms neg_ctrl_unguarded_selective_import_leaks_local
#print axioms neg_ctrl_unguarded_qualified_call_leaks_local
#print axioms neg_ctrl_unnormalized_dot_lib_path_miss
#print axioms neg_ctrl_fail_open_unreadable_manifest_hijack
#print axioms neg_ctrl_unverified_pin_accepts_tampered_digest

end ZedVerify.CodexF1F2ModuleScopeBoundarySound
