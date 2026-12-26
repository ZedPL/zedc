/-
  Wave 59 — Zero-Trust Lean 4.36 Mechanization:
  Package-Scoped Workspace Loader & Alpha-Renaming Module Linker Hygiene
  (CLAUDE_AUDIT D13 / D14 / D15 for `zed/selfhost/zedc_full/workspace_loader*`
   and `zed/selfhost/zedc_full/workspace_link*`).

  Covers:
  - D13: Package-scoped `(PkgId, ModPath)` module resolution, own-package-first
         precedence over `[dependencies]`, transitive isolation (`app -> foo -> bar`),
         order independence, and constructive refutation of the pre-D13 flat loader.
  - D14: Alpha-renaming module linker hygiene (`zm<idx>__`), visibility isolation
         (`pub` vs `local`, entry vs imported), UFCS member renaming guarded against
         builtin members and real struct fields, local `let`-shadowing preservation,
         range-bound (`int[LO..=LIM]`) and `@requires`/`@ensures` contract renaming,
         full operational semantic preservation, linked collision freedom, and
         executable counterexamples for naive unguarded linkers.
  - D15: Character-level `zm<digits>__` diagnostic demangling at identifier boundaries
         (left-inverse of mangling, mid-identifier preservation, non-digit preservation)
         and edit-delta linked-to-origin span recovery.
  - End-to-End D13 + D14 + D15 integration theorem and executable witness.

  Standalone zero-trust Lean 4.36 proof:
  - Zero external imports (pure Lean 4 core + Init)
  - Zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `opaque`,
    `native_decide`, `partial`, or `Classical.choice`.
-/

namespace ZedVerify.ZedcFullD13D14D15WorkspaceLinkSound

/-! ============================================================================
    SECTION 1: D13 — PACKAGE-SCOPED WORKSPACE LOADER & PRECEDENCE
    ============================================================================ -/

/-- Package identifier (e.g., 0 = root `app`, 1 = dep `foo`, 2 = transitive dep `bar`). -/
abbrev PkgId := Nat

/-- Dotted module path represented as segment identifiers (e.g., `[10]` for `util`). -/
abbrev ModPath := List Nat

/-- Canonical package-scoped module identity key `(pkg_root, mod_path)` (D13 `pkg_scope_key`). -/
structure ModKey where
  pkg  : PkgId
  path : ModPath
  deriving DecidableEq, Repr

/-- Source-level module entry indexed by `(PkgId, ModPath)` and carrying a module payload ID. -/
structure FsModEntry where
  key       : ModKey
  payloadId : Nat
  deriving DecidableEq, Repr

/-- Per-package `[dependencies]` entry mapping a dependency root path to a target package ID. -/
structure DepEdge where
  ownerPkg : PkgId
  depRoot  : ModPath
  depPkg   : PkgId
  deriving DecidableEq, Repr

/-- Virtual workspace filesystem with per-package manifest dependencies. -/
structure WorkspaceFs where
  files : List FsModEntry
  deps  : List DepEdge
  deriving DecidableEq, Repr

/-- Looks up an exact `(pkg, path)` module in the virtual filesystem. -/
def fsLookupKey (files : List FsModEntry) (k : ModKey) : Option FsModEntry :=
  match files with
  | [] => none
  | e :: rest => if e.key == k then some e else fsLookupKey rest k

/-- Looks up a package's `[dependencies]` table for a matching dependency root. -/
def lookupPkgDep (deps : List DepEdge) (owner : PkgId) (target : ModPath) : Option PkgId :=
  match deps with
  | [] => none
  | d :: rest =>
    if d.ownerPkg == owner && d.depRoot == target then some d.depPkg
    else lookupPkgDep rest owner target

/-- Resolves an import of `target` from `callerPkg` using D13 package-scoped precedence:
    1. Own package `(callerPkg, target)` takes strict precedence over `[dependencies]`.
    2. Otherwise, check direct `[dependencies]` declared in `callerPkg`'s manifest. -/
def resolveScopedTarget (fs : WorkspaceFs) (callerPkg : PkgId) (target : ModPath) :
    Option FsModEntry :=
  match fsLookupKey fs.files { pkg := callerPkg, path := target } with
  | some e => some e
  | none =>
    match lookupPkgDep fs.deps callerPkg target with
    | some depPkg => fsLookupKey fs.files { pkg := depPkg, path := target }
    | none => none

/-- Pre-D13 buggy flat loader: looks up strictly by `ModPath`, ignoring `PkgId`. -/
def resolveFlatBuggy (files : List FsModEntry) (target : ModPath) : Option FsModEntry :=
  match files with
  | [] => none
  | e :: rest => if e.key.path == target then some e else resolveFlatBuggy rest target

/-- D13 Theorem 1: Own-package-first precedence. If `(callerPkg, target)` exists in the
    caller's own package, `resolveScopedTarget` always resolves to it regardless of
    `[dependencies]` or identically named modules in other packages. -/
theorem resolveScopedTarget_own_pkg_first
    (fs : WorkspaceFs) (callerPkg : PkgId) (target : ModPath) (e : FsModEntry)
    (hOwn : fsLookupKey fs.files { pkg := callerPkg, path := target } = some e) :
    resolveScopedTarget fs callerPkg target = some e := by
  simp only [resolveScopedTarget, hOwn]

/-- D13 Theorem 2: Direct-dependency fallback. When `callerPkg` does not define `target`
    locally, `resolveScopedTarget` resolves via `callerPkg`'s `[dependencies]` entry. -/
theorem resolveScopedTarget_dep_fallback
    (fs : WorkspaceFs) (callerPkg depPkg : PkgId) (target : ModPath) (e : FsModEntry)
    (hNoOwn : fsLookupKey fs.files { pkg := callerPkg, path := target } = none)
    (hDep : lookupPkgDep fs.deps callerPkg target = some depPkg)
    (hFound : fsLookupKey fs.files { pkg := depPkg, path := target } = some e) :
    resolveScopedTarget fs callerPkg target = some e := by
  simp only [resolveScopedTarget, hNoOwn, hDep, hFound]

/-- Helper: prepending a file with a distinct `ModKey` leaves `fsLookupKey` unchanged. -/
theorem fsLookupKey_cons_ne
    (e : FsModEntry) (files : List FsModEntry) (k : ModKey) (hne : e.key ≠ k) :
    fsLookupKey (e :: files) k = fsLookupKey files k := by
  have hbeq : (e.key == k) = false := beq_false_of_ne hne
  simp only [fsLookupKey, hbeq, Bool.false_eq_true, ↓reduceIte]

/-- Helper: prepending a file with a different `PkgId` never alters lookup in `callerPkg`. -/
theorem fsLookupKey_pkg_noninterference
    (e : FsModEntry) (files : List FsModEntry) (callerPkg : PkgId) (target : ModPath)
    (hPkgNe : e.key.pkg ≠ callerPkg) :
    fsLookupKey (e :: files) { pkg := callerPkg, path := target } =
    fsLookupKey files { pkg := callerPkg, path := target } := by
  apply fsLookupKey_cons_ne
  intro heq
  apply hPkgNe
  exact congrArg ModKey.pkg heq

/-- D13 Theorem 3: Cross-package non-interference. Adding a module in a distinct package
    `e.key.pkg ≠ callerPkg` never shadows `callerPkg`'s own module of the same path. -/
theorem resolveScopedTarget_cross_pkg_noninterference
    (fs : WorkspaceFs) (e : FsModEntry) (callerPkg : PkgId) (target : ModPath)
    (ownEntry : FsModEntry)
    (hPkgNe : e.key.pkg ≠ callerPkg)
    (hOwn : fsLookupKey fs.files { pkg := callerPkg, path := target } = some ownEntry) :
    resolveScopedTarget { fs with files := e :: fs.files } callerPkg target = some ownEntry := by
  apply resolveScopedTarget_own_pkg_first
  rw [fsLookupKey_pkg_noninterference e fs.files callerPkg target hPkgNe]
  exact hOwn

/-- Helper: `fsLookupKey` succeeds with `e` when `e` is at head of list. -/
theorem fsLookupKey_head (e : FsModEntry) (files : List FsModEntry) :
    fsLookupKey (e :: files) e.key = some e := by
  have h : (e.key == e.key) = true := beq_self_eq_true e.key
  simp only [fsLookupKey, h, ↓reduceIte]

/-- Helper: pairwise distinct keys guarantee lookup is invariant to swapping the first two entries. -/
theorem fsLookupKey_swap_ne
    (e1 e2 : FsModEntry) (files : List FsModEntry) (k : ModKey) (hne : e1.key ≠ e2.key) :
    fsLookupKey (e1 :: e2 :: files) k = fsLookupKey (e2 :: e1 :: files) k := by
  cases h1 : (e1.key == k) with
  | true =>
    have heq1 : e1.key = k := eq_of_beq h1
    subst heq1
    rw [fsLookupKey_head, fsLookupKey_cons_ne e2 (e1 :: files) e1.key (Ne.symm hne), fsLookupKey_head]
  | false =>
    have hne1 : e1.key ≠ k := ne_of_beq_false h1
    cases h2 : (e2.key == k) with
    | true =>
      have heq2 : e2.key = k := eq_of_beq h2
      subst heq2
      rw [fsLookupKey_cons_ne e1 (e2 :: files) e2.key hne, fsLookupKey_head, fsLookupKey_head]
    | false =>
      have hne2 : e2.key ≠ k := ne_of_beq_false h2
      rw [fsLookupKey_cons_ne e1 (e2 :: files) k hne1, fsLookupKey_cons_ne e2 files k hne2,
          fsLookupKey_cons_ne e2 (e1 :: files) k hne2, fsLookupKey_cons_ne e1 files k hne1]

/-- D13 Theorem 4: Import-order independence for distinct-key modules. Swapping two distinct
    module registrations never changes `resolveScopedTarget`. -/
theorem resolveScopedTarget_order_independent
    (e1 e2 : FsModEntry) (files : List FsModEntry) (deps : List DepEdge)
    (callerPkg : PkgId) (target : ModPath) (hne : e1.key ≠ e2.key) :
    resolveScopedTarget { files := e1 :: e2 :: files, deps := deps } callerPkg target =
    resolveScopedTarget { files := e2 :: e1 :: files, deps := deps } callerPkg target := by
  simp only [resolveScopedTarget]
  rw [fsLookupKey_swap_ne e1 e2 files { pkg := callerPkg, path := target } hne]
  cases fsLookupKey (e2 :: e1 :: files) { pkg := callerPkg, path := target } with
  | some _ => rfl
  | none =>
    cases lookupPkgDep deps callerPkg target with
    | none => rfl
    | some depPkg =>
      exact fsLookupKey_swap_ne e1 e2 files { pkg := depPkg, path := target } hne

/-- Package-scoped deduplicating loader assigning unique sequential module indices. -/
def assignModIndicesAux (nextIdx : Nat) (seen : List ModKey) :
    List FsModEntry → List (FsModEntry × Nat)
  | [] => []
  | e :: rest =>
    if seen.contains e.key then
      assignModIndicesAux nextIdx seen rest
    else
      (e, nextIdx) :: assignModIndicesAux (nextIdx + 1) (e.key :: seen) rest

/-- Entry point for assigning unique sequential module indices starting at `0`. -/
def assignModIndices (entries : List FsModEntry) : List (FsModEntry × Nat) :=
  assignModIndicesAux 0 [] entries

/-- Helper: every index emitted by `assignModIndicesAux nextIdx seen entries` is `>= nextIdx`. -/
theorem assignModIndicesAux_ge
    (nextIdx : Nat) (seen : List ModKey) (entries : List FsModEntry)
    (p : FsModEntry × Nat) (hMem : p ∈ assignModIndicesAux nextIdx seen entries) :
    nextIdx ≤ p.2 := by
  induction entries generalizing nextIdx seen with
  | nil =>
    simp [assignModIndicesAux] at hMem
  | cons e rest ih =>
    unfold assignModIndicesAux at hMem
    split at hMem
    · exact ih nextIdx seen hMem
    · simp only [List.mem_cons] at hMem
      cases hMem with
      | inl heq =>
        rw [heq]
        exact Nat.le_refl nextIdx
      | inr htail =>
        have hge := ih (nextIdx + 1) (e.key :: seen) htail
        omega

/-- D13 Theorem 5: Strictly distinct module indices. `assignModIndicesAux` never emits
    duplicate module indices. -/
theorem assignModIndicesAux_nodup_idx
    (nextIdx : Nat) (seen : List ModKey) (entries : List FsModEntry) :
    ((assignModIndicesAux nextIdx seen entries).map Prod.snd).Nodup := by
  induction entries generalizing nextIdx seen with
  | nil =>
    simp [assignModIndicesAux]
  | cons e rest ih =>
    unfold assignModIndicesAux
    split
    · exact ih nextIdx seen
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (nextIdx + 1) (e.key :: seen)⟩
      intro hIn
      rw [List.mem_map] at hIn
      rcases hIn with ⟨p, hpMem, hpSnd⟩
      have hge := assignModIndicesAux_ge (nextIdx + 1) (e.key :: seen) rest p hpMem
      omega

/-- D13 Corollary: `assignModIndices` produces pairwise distinct module indices. -/
theorem assignModIndices_nodup_idx (entries : List FsModEntry) :
    ((assignModIndices entries).map Prod.snd).Nodup :=
  assignModIndicesAux_nodup_idx 0 [] entries

/-- Concrete 3-package workspace (`app=0`, `foo=1`, `bar=2`) where all three packages define
    `util` (`path = [10]`) with distinct payloads (`100`, `200`, `300`). -/
def d13ThreePkgFs : WorkspaceFs :=
  { files :=
      [ { key := { pkg := 0, path := [10] }, payloadId := 100 }  -- app::util
      , { key := { pkg := 1, path := [10] }, payloadId := 200 }  -- foo::util
      , { key := { pkg := 2, path := [10] }, payloadId := 300 }  -- bar::util
      , { key := { pkg := 1, path := [20] }, payloadId := 201 }  -- foo::lib
      , { key := { pkg := 2, path := [30] }, payloadId := 301 }  -- bar::core
      ]
  , deps :=
      [ { ownerPkg := 0, depRoot := [20], depPkg := 1 }          -- app depends on foo
      , { ownerPkg := 1, depRoot := [30], depPkg := 2 }          -- foo depends on bar
      ]
  }

/-- D13 Theorem 6 (Executable Witness): Three-way `util.zed` collision across `app`, `foo`,
    and transitive `bar` resolves cleanly to each package's own `util` and correct dep targets. -/
theorem d13_three_pkg_isolation_witness :
    (resolveScopedTarget d13ThreePkgFs 0 [10]).map FsModEntry.payloadId = some 100 ∧
    (resolveScopedTarget d13ThreePkgFs 1 [10]).map FsModEntry.payloadId = some 200 ∧
    (resolveScopedTarget d13ThreePkgFs 2 [10]).map FsModEntry.payloadId = some 300 ∧
    (resolveScopedTarget d13ThreePkgFs 0 [20]).map FsModEntry.payloadId = some 201 ∧
    (resolveScopedTarget d13ThreePkgFs 1 [30]).map FsModEntry.payloadId = some 301 := by
  decide

/-- D13 Counterexample (Executable Refutation): The pre-D13 flat `ModPath`-only loader
    clobbers `foo::util` (`200`) with `app::util` (`100`), and in reverse order clobbers
    `app::util` (`100`) with `bar::util` (`300`). -/
theorem d13_flat_loader_collision_counterexample :
    (resolveFlatBuggy d13ThreePkgFs.files [10]).map FsModEntry.payloadId = some 100 ∧
    (resolveFlatBuggy d13ThreePkgFs.files.reverse [10]).map FsModEntry.payloadId = some 300 ∧
    (resolveFlatBuggy d13ThreePkgFs.files [10] ≠
      resolveScopedTarget d13ThreePkgFs 1 [10]) := by
  decide


/-! ============================================================================
    SECTION 2: D14 — ALPHA-RENAMING MODULE LINKER, UFCS, SHADOWING & CONTRACTS
    ============================================================================ -/

/-- Source-level identifier represented by an integer symbol ID. -/
abbrev SymId := Nat

/-- Linked-level identifier: either an unmangled entry-public symbol or a module-mangled
    symbol `zm<modIdx>__<raw>`. -/
inductive LinkSym where
  | plain   : SymId → LinkSym
  | mangled : Nat → SymId → LinkSym
  deriving DecidableEq, Repr

/-- Visibility of a top-level declaration (`pub` vs `local`). -/
inductive Vis where
  | pub
  | loc
  deriving DecidableEq, Repr

/-- Constant bound in a range type `int[LO..=LIM]` or `@requires`/`@ensures` contract. -/
inductive Bound where
  | lit : Int → Bound
  | ref : SymId → Bound
  deriving DecidableEq, Repr

/-- Linked-level constant bound after module renaming. -/
inductive LinkedBound where
  | lit : Int → LinkedBound
  | ref : LinkSym → LinkedBound
  deriving DecidableEq, Repr

/-- Range type `int[lo..=hi]`. -/
structure RangeTy where
  lo : Bound
  hi : Bound
  deriving DecidableEq, Repr

/-- Linked range type. -/
structure LinkedRangeTy where
  lo : LinkedBound
  hi : LinkedBound
  deriving DecidableEq, Repr

/-- Declaration contract `@requires(x < reqHi)` and `@ensures(result > ensLo)`. -/
structure Contract where
  reqHi : Bound
  ensLo : Bound
  deriving DecidableEq, Repr

/-- Linked declaration contract. -/
structure LinkedContract where
  reqHi : LinkedBound
  ensLo : LinkedBound
  deriving DecidableEq, Repr

/-- Source-level expression AST covering direct calls, qualified alias calls, UFCS method
    calls, struct/builtin field accesses, and local `let`-bindings (shadowing). -/
inductive Expr where
  | lit         : Int → Expr
  | var         : SymId → Expr
  | letBind     : SymId → Expr → Expr → Expr
  | add         : Expr → Expr → Expr
  | call        : SymId → Expr → Expr
  | qualCall    : SymId → SymId → Expr → Expr
  | ufcsCall    : Expr → SymId → Expr
  | fieldAccess : Expr → SymId → Expr
  deriving DecidableEq, Repr

/-- Linked-level expression AST where module-scoped references use `LinkSym` while
    local variables, struct fields, and builtin members remain `SymId`. -/
inductive LinkedExpr where
  | lit         : Int → LinkedExpr
  | localVar    : SymId → LinkedExpr
  | globalRef   : LinkSym → LinkedExpr
  | letBind     : SymId → LinkedExpr → LinkedExpr → LinkedExpr
  | add         : LinkedExpr → LinkedExpr → LinkedExpr
  | call        : LinkSym → LinkedExpr → LinkedExpr
  | ufcsBuiltin : LinkedExpr → SymId → LinkedExpr
  | fieldAccess : LinkedExpr → SymId → LinkedExpr
  deriving DecidableEq, Repr

/-- Top-level declaration inside a module. -/
inductive Decl where
  | constDecl  : SymId → Vis → Int → Decl
  | fnDecl     : SymId → Vis → SymId → RangeTy → Contract → Expr → Decl
  | structDecl : SymId → Vis → List SymId → Decl
  deriving DecidableEq, Repr

/-- Top-level declaration in the linked single-module output. -/
inductive LinkedDecl where
  | constDecl  : LinkSym → Int → LinkedDecl
  | fnDecl     : LinkSym → SymId → LinkedRangeTy → LinkedContract → LinkedExpr → LinkedDecl
  | structDecl : LinkSym → List SymId → LinkedDecl
  deriving DecidableEq, Repr

/-- Exact `record_top_decl` naming rule from `workspace_link.zed`:
    `linked = if !isEntry || isLocal then zm<idx>__<nm> else <nm>`. -/
def linkedDeclName (modIdx : Nat) (isEntry : Bool) (vis : Vis) (nm : SymId) : LinkSym :=
  match isEntry, vis with
  | true, .pub => .plain nm
  | _, _       => .mangled modIdx nm

/-- Extracts the `LinkSym` of a `LinkedDecl`. -/
def linkedDeclSym : LinkedDecl → LinkSym
  | .constDecl s _ => s
  | .fnDecl s _ _ _ _ => s
  | .structDecl s _ => s

/-- Extracts `(name, vis)` from a source `Decl`. -/
def declNameVis : Decl → SymId × Vis
  | .constDecl nm v _ => (nm, v)
  | .fnDecl nm v _ _ _ _ => (nm, v)
  | .structDecl nm v _ => (nm, v)

/-- Collects public exports of a module (`local` declarations are strictly excluded). -/
def modulePubExports (modIdx : Nat) (isEntry : Bool) : List Decl → List (SymId × LinkSym)
  | [] => []
  | d :: rest =>
    let (nm, vis) := declNameVis d
    match vis with
    | .pub => (nm, linkedDeclName modIdx isEntry .pub nm) :: modulePubExports modIdx isEntry rest
    | .loc => modulePubExports modIdx isEntry rest

/-- D14 Theorem 1: Entry-module `pub` declarations keep their unmangled name. -/
theorem linkedDeclName_entry_pub (modIdx : Nat) (nm : SymId) :
    linkedDeclName modIdx true .pub nm = .plain nm := rfl

/-- D14 Theorem 2: Entry-module `local` declarations are mangled with `zm<modIdx>__`. -/
theorem linkedDeclName_entry_local (modIdx : Nat) (nm : SymId) :
    linkedDeclName modIdx true .loc nm = .mangled modIdx nm := rfl

/-- D14 Theorem 3: Non-entry (imported) declarations are always mangled regardless of visibility. -/
theorem linkedDeclName_nonentry (modIdx : Nat) (vis : Vis) (nm : SymId) :
    linkedDeclName modIdx false vis nm = .mangled modIdx nm := by
  cases vis <;> rfl

/-- D14 Theorem 4: Cross-module mangled symbol collision freedom (`i ≠ j → zm<i>__a ≠ zm<j>__b`). -/
theorem mangled_cross_module_disjoint (i j : Nat) (a b : SymId) (hne : i ≠ j) :
    LinkSym.mangled i a ≠ LinkSym.mangled j b := by
  intro heq
  injection heq with hi _
  exact hne hi

/-- D14 Theorem 5: Global injectivity of `LinkSym.mangled`. -/
theorem mangled_injective (i j : Nat) (a b : SymId)
    (heq : LinkSym.mangled i a = LinkSym.mangled j b) :
    i = j ∧ a = b := by
  injection heq with hi ha
  exact ⟨hi, ha⟩

/-- D14 Theorem 6: `local` declarations are never exported in `modulePubExports`. -/
theorem modulePubExports_excludes_local
    (modIdx : Nat) (isEntry : Bool) (decls : List Decl) (nm : SymId) (ls : LinkSym)
    (hMem : (nm, ls) ∈ modulePubExports modIdx isEntry decls) :
    ∃ d ∈ decls, declNameVis d = (nm, .pub) ∧ ls = linkedDeclName modIdx isEntry .pub nm := by
  induction decls with
  | nil =>
    simp [modulePubExports] at hMem
  | cons d rest ih =>
    unfold modulePubExports at hMem
    cases hdv : declNameVis d with
    | mk dnm dvis =>
      rw [hdv] at hMem
      cases dvis with
      | pub =>
        simp only [List.mem_cons] at hMem
        cases hMem with
        | inl heq =>
          injection heq with h1 h2
          subst h1
          exact ⟨d, List.mem_cons_self .., hdv, h2⟩
        | inr htail =>
          rcases ih htail with ⟨d', hd'Mem, hd'Vis, hd'Ls⟩
          exact ⟨d', List.mem_cons_of_mem d hd'Mem, hd'Vis, hd'Ls⟩
      | loc =>
        rcases ih hMem with ⟨d', hd'Mem, hd'Vis, hd'Ls⟩
        exact ⟨d', List.mem_cons_of_mem d hd'Mem, hd'Vis, hd'Ls⟩

/-- Per-module linker scope context (`ModScopeCtx` from `workspace_link_scope.zed` +
    `workspace_link_ufcs.zed`). -/
structure ScopeCtx where
  valMap        : SymId → Option LinkSym          -- own + selectively imported values/fns
  qualMap       : SymId → SymId → Option LinkSym  -- alias.member -> linked fn
  ufcsMap       : SymId → Option LinkSym          -- unary UFCS fns in scope (own + imported)
  builtinMems   : List SymId                      -- BUILTIN_MEMBERS (len, map, push, ...)
  structFields  : List SymId                      -- declared struct fields in scope

/-- Renames a `Bound` (`int[LO..=LIM]` or `@requires`/`@ensures`) using `ctx.valMap`. -/
def renameBound (ctx : ScopeCtx) : Bound → Option LinkedBound
  | .lit n => some (.lit n)
  | .ref s => (ctx.valMap s).map LinkedBound.ref

/-- Renames a `RangeTy` using `renameBound`. -/
def renameRangeTy (ctx : ScopeCtx) (rt : RangeTy) : Option LinkedRangeTy :=
  match renameBound ctx rt.lo, renameBound ctx rt.hi with
  | some lo', some hi' => some { lo := lo', hi := hi' }
  | _, _ => none

/-- Renames a `@requires`/`@ensures` `Contract` using `renameBound`. -/
def renameContract (ctx : ScopeCtx) (c : Contract) : Option LinkedContract :=
  match renameBound ctx c.reqHi, renameBound ctx c.ensLo with
  | some r', some e' => some { reqHi := r', ensLo := e' }
  | _, _ => none

/-- D14 UFCS member resolution hygiene:
    - Never rename builtin members (`ctx.builtinMems`).
    - Never rename declared struct fields (`ctx.structFields`).
    - Rename unary UFCS helper functions in `ctx.ufcsMap` to their linked `LinkSym`. -/
def resolveUfcsMember (ctx : ScopeCtx) (mem : SymId) : Option LinkSym :=
  if ctx.builtinMems.contains mem then none
  else if ctx.structFields.contains mem then none
  else ctx.ufcsMap mem

/-- Alpha-renaming expression rewriter with local `let`-binding shadowing (`shadowed`). -/
def renameExpr (ctx : ScopeCtx) (shadowed : List SymId) : Expr → Option LinkedExpr
  | .lit n => some (.lit n)
  | .var x =>
    if shadowed.contains x then some (.localVar x)
    else (ctx.valMap x).map LinkedExpr.globalRef
  | .letBind x rhs body =>
    match renameExpr ctx shadowed rhs, renameExpr ctx (x :: shadowed) body with
    | some rhs', some body' => some (.letBind x rhs' body')
    | _, _ => none
  | .add a b =>
    match renameExpr ctx shadowed a, renameExpr ctx shadowed b with
    | some a', some b' => some (.add a' b')
    | _, _ => none
  | .call fn arg =>
    match ctx.valMap fn, renameExpr ctx shadowed arg with
    | some lfn, some arg' => some (.call lfn arg')
    | _, _ => none
  | .qualCall al mem arg =>
    if shadowed.contains al then none
    else
      match ctx.qualMap al mem, renameExpr ctx shadowed arg with
      | some lfn, some arg' => some (.call lfn arg')
      | _, _ => none
  | .ufcsCall recv mem =>
    match renameExpr ctx shadowed recv with
    | none => none
    | some recv' =>
      match resolveUfcsMember ctx mem with
      | some lfn => some (.call lfn recv')
      | none =>
        if ctx.builtinMems.contains mem then some (.ufcsBuiltin recv' mem)
        else none
  | .fieldAccess recv fld =>
    match renameExpr ctx shadowed recv with
    | none => none
    | some recv' =>
      if ctx.structFields.contains fld then some (.fieldAccess recv' fld)
      else
        match resolveUfcsMember ctx fld with
        | some lfn => some (.call lfn recv')
        | none => none

/-- D14 Theorem 7: Builtin members are NEVER renamed as UFCS module functions. -/
theorem resolveUfcsMember_preserves_builtin
    (ctx : ScopeCtx) (mem : SymId) (hB : ctx.builtinMems.contains mem = true) :
    resolveUfcsMember ctx mem = none := by
  simp only [resolveUfcsMember, hB, ↓reduceIte]

/-- D14 Theorem 8: Declared struct fields are NEVER renamed as UFCS module functions. -/
theorem resolveUfcsMember_preserves_struct_field
    (ctx : ScopeCtx) (fld : SymId) (hF : ctx.structFields.contains fld = true) :
    resolveUfcsMember ctx fld = none := by
  unfold resolveUfcsMember
  cases hB : ctx.builtinMems.contains fld <;> simp only [hF, Bool.false_eq_true, ↓reduceIte]

/-- D14 Theorem 9: Non-builtin, non-field UFCS helpers in `ctx.ufcsMap` rename to their
    exact mangled target. -/
theorem resolveUfcsMember_rewrites_helper
    (ctx : ScopeCtx) (mem : SymId) (target : LinkSym)
    (hNotB : ctx.builtinMems.contains mem = false)
    (hNotF : ctx.structFields.contains mem = false)
    (hIn : ctx.ufcsMap mem = some target) :
    resolveUfcsMember ctx mem = some target := by
  simp only [resolveUfcsMember, hNotB, hNotF, Bool.false_eq_true, ↓reduceIte, hIn]

/-- D14 Theorem 10: Local `let`-shadowing preservation. Any variable `x ∈ shadowed` is
    always rewritten to `.localVar x` and never captured by `ctx.valMap`. -/
theorem renameExpr_respects_shadowing
    (ctx : ScopeCtx) (shadowed : List SymId) (x : SymId)
    (hSh : shadowed.contains x = true) :
    renameExpr ctx shadowed (.var x) = some (.localVar x) := by
  simp only [renameExpr, hSh, ↓reduceIte]

/-- D14 Theorem 11: Real struct field access (`p.x`) stays `.fieldAccess` even if a
    UFCS helper with the same name exists in `ctx.ufcsMap`. -/
theorem renameExpr_fieldAccess_preserves_struct_field
    (ctx : ScopeCtx) (shadowed : List SymId) (recv : Expr) (recv' : LinkedExpr) (fld : SymId)
    (hRecv : renameExpr ctx shadowed recv = some recv')
    (hFld : ctx.structFields.contains fld = true) :
    renameExpr ctx shadowed (.fieldAccess recv fld) = some (.fieldAccess recv' fld) := by
  simp only [renameExpr, hRecv, hFld, ↓reduceIte]

/-! ============================================================================
    SECTION 3: OPERATIONAL SEMANTICS & SEMANTIC PRESERVATION (D14)
    ============================================================================ -/

/-- Local variable environment mapping `SymId` to `Int`. -/
abbrev LocalEnv := List (SymId × Int)

/-- Lookup in a local variable environment. -/
def lookupLocal (env : LocalEnv) (x : SymId) : Option Int :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == x then some v else lookupLocal rest x

/-- Linked runtime environment for constants, unary functions, builtins, and struct field projection. -/
structure LinkedRuntime where
  constVal   : LinkSym → Option Int
  fnEval     : LinkSym → Int → Option Int
  builtinOp  : SymId → Int → Option Int
  fieldProj  : SymId → Int → Option Int

/-- Pre-link module-level runtime environment corresponding to a `ScopeCtx`. -/
structure ModRuntime where
  constVal   : SymId → Option Int
  fnEval     : SymId → Int → Option Int
  qualEval   : SymId → SymId → Int → Option Int
  ufcsEval   : SymId → Int → Option Int
  builtinOp  : SymId → Int → Option Int
  fieldProj  : SymId → Int → Option Int

/-- Evaluates a source `Bound`. -/
def evalBoundMod (mr : ModRuntime) : Bound → Option Int
  | .lit n => some n
  | .ref s => mr.constVal s

/-- Evaluates a linked `LinkedBound`. -/
def evalBoundLinked (lr : LinkedRuntime) : LinkedBound → Option Int
  | .lit n => some n
  | .ref s => lr.constVal s

/-- Evaluates a source `RangeTy` check `lo <= v && v <= hi`. -/
def evalRangeTyMod (mr : ModRuntime) (rt : RangeTy) (v : Int) : Option Bool :=
  match evalBoundMod mr rt.lo, evalBoundMod mr rt.hi with
  | some lo, some hi => some (decide (lo ≤ v ∧ v ≤ hi))
  | _, _ => none

/-- Evaluates a linked `LinkedRangeTy` check `lo <= v && v <= hi`. -/
def evalRangeTyLinked (lr : LinkedRuntime) (rt : LinkedRangeTy) (v : Int) : Option Bool :=
  match evalBoundLinked lr rt.lo, evalBoundLinked lr rt.hi with
  | some lo, some hi => some (decide (lo ≤ v ∧ v ≤ hi))
  | _, _ => none

/-- Evaluates a source `@requires`/`@ensures` contract check `(arg < reqHi) && (res > ensLo)`. -/
def evalContractMod (mr : ModRuntime) (c : Contract) (arg res : Int) : Option Bool :=
  match evalBoundMod mr c.reqHi, evalBoundMod mr c.ensLo with
  | some r, some e => some (decide (arg < r ∧ res > e))
  | _, _ => none

/-- Evaluates a linked `@requires`/`@ensures` contract check. -/
def evalContractLinked (lr : LinkedRuntime) (c : LinkedContract) (arg res : Int) : Option Bool :=
  match evalBoundLinked lr c.reqHi, evalBoundLinked lr c.ensLo with
  | some r, some e => some (decide (arg < r ∧ res > e))
  | _, _ => none

/-- Big-step operational semantics of source `Expr` in module runtime `mr`. -/
def evalExprMod (ctx : ScopeCtx) (mr : ModRuntime) (env : LocalEnv) : Expr → Option Int
  | .lit n => some n
  | .var x =>
    match lookupLocal env x with
    | some v => some v
    | none => mr.constVal x
  | .letBind x rhs body =>
    match evalExprMod ctx mr env rhs with
    | some rv => evalExprMod ctx mr ((x, rv) :: env) body
    | none => none
  | .add a b =>
    match evalExprMod ctx mr env a, evalExprMod ctx mr env b with
    | some va, some vb => some (va + vb)
    | _, _ => none
  | .call fn arg =>
    match evalExprMod ctx mr env arg with
    | some va => mr.fnEval fn va
    | none => none
  | .qualCall al mem arg =>
    match lookupLocal env al with
    | some _ => none
    | none =>
      match evalExprMod ctx mr env arg with
      | some va => mr.qualEval al mem va
      | none => none
  | .ufcsCall recv mem =>
    match evalExprMod ctx mr env recv with
    | none => none
    | some vr =>
      if ctx.builtinMems.contains mem then mr.builtinOp mem vr
      else if ctx.structFields.contains mem then none
      else mr.ufcsEval mem vr
  | .fieldAccess recv fld =>
    match evalExprMod ctx mr env recv with
    | none => none
    | some vr =>
      if ctx.structFields.contains fld then mr.fieldProj fld vr
      else if ctx.builtinMems.contains fld then none
      else mr.ufcsEval fld vr

/-- Big-step operational semantics of linked `LinkedExpr` in linked runtime `lr`. -/
def evalExprLinked (lr : LinkedRuntime) (env : LocalEnv) : LinkedExpr → Option Int
  | .lit n => some n
  | .localVar x => lookupLocal env x
  | .globalRef s => lr.constVal s
  | .letBind x rhs body =>
    match evalExprLinked lr env rhs with
    | some rv => evalExprLinked lr ((x, rv) :: env) body
    | none => none
  | .add a b =>
    match evalExprLinked lr env a, evalExprLinked lr env b with
    | some va, some vb => some (va + vb)
    | _, _ => none
  | .call lfn arg =>
    match evalExprLinked lr env arg with
    | some va => lr.fnEval lfn va
    | none => none
  | .ufcsBuiltin recv mem =>
    match evalExprLinked lr env recv with
    | some vr => lr.builtinOp mem vr
    | none => none
  | .fieldAccess recv fld =>
    match evalExprLinked lr env recv with
    | some vr => lr.fieldProj fld vr
    | none => none

/-- Link-simulation invariant relating pre-link `ModRuntime` and post-link `LinkedRuntime`
    through `ScopeCtx`. -/
structure LinkSim (ctx : ScopeCtx) (mr : ModRuntime) (lr : LinkedRuntime) : Prop where
  const_ok   : ∀ s ls, ctx.valMap s = some ls → lr.constVal ls = mr.constVal s
  fn_ok      : ∀ s ls v, ctx.valMap s = some ls → lr.fnEval ls v = mr.fnEval s v
  qual_ok    : ∀ al mem ls v, ctx.qualMap al mem = some ls → lr.fnEval ls v = mr.qualEval al mem v
  ufcs_ok    : ∀ mem ls v, ctx.ufcsMap mem = some ls → lr.fnEval ls v = mr.ufcsEval mem v
  builtin_ok : ∀ mem v, lr.builtinOp mem v = mr.builtinOp mem v
  field_ok   : ∀ fld v, lr.fieldProj fld v = mr.fieldProj fld v

/-- Shadow-domain agreement between `shadowed : List SymId` and `env : LocalEnv`. -/
def EnvDomMatches (shadowed : List SymId) (env : LocalEnv) : Prop :=
  ∀ x, (shadowed.contains x = true) ↔ (lookupLocal env x ≠ none)

/-- Extending `shadowed` and `env` with the same `let`-binding preserves `EnvDomMatches`. -/
private theorem nat_beq_self (n : Nat) : (n == n) = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

private theorem nat_beq_comm (a b : Nat) : (a == b) = (b == a) := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ k ih =>
    cases b with
    | zero => rfl
    | succ m => exact ih m

/-- Extending `shadowed` and `env` with the same `let`-binding preserves `EnvDomMatches`. -/
theorem EnvDomMatches_cons (shadowed : List SymId) (env : LocalEnv) (x : SymId) (v : Int)
    (h : EnvDomMatches shadowed env) :
    EnvDomMatches (x :: shadowed) ((x, v) :: env) := by
  intro y
  unfold lookupLocal
  cases hxy : (x == y) with
  | true =>
    have hcomm : (y == x) = true := by rw [nat_beq_comm]; exact hxy
    dsimp only [List.contains, List.elem]
    rw [hcomm]
    exact ⟨fun _ => Option.some_ne_none v, fun _ => rfl⟩
  | false =>
    have hcomm : (y == x) = false := by rw [nat_beq_comm]; exact hxy
    dsimp only [List.contains, List.elem]
    rw [hcomm]
    exact h y

/-- D14 Theorem 12: Range-bound renaming preserves exact bound evaluation. -/
theorem renameBound_preserves_eval
    (ctx : ScopeCtx) (mr : ModRuntime) (lr : LinkedRuntime)
    (hSim : LinkSim ctx mr lr) (b : Bound) (b' : LinkedBound)
    (hRen : renameBound ctx b = some b') :
    evalBoundLinked lr b' = evalBoundMod mr b := by
  cases b with
  | lit n =>
    simp [renameBound] at hRen
    subst hRen
    rfl
  | ref s =>
    simp only [renameBound, Option.map_eq_some_iff] at hRen
    rcases hRen with ⟨ls, hMap, hEq⟩
    subst hEq
    exact hSim.const_ok s ls hMap

/-- D14 Theorem 13: `RangeTy` (`int[LO..=LIM]`) renaming preserves range checking. -/
theorem renameRangeTy_preserves_eval
    (ctx : ScopeCtx) (mr : ModRuntime) (lr : LinkedRuntime)
    (hSim : LinkSim ctx mr lr) (rt : RangeTy) (rt' : LinkedRangeTy) (v : Int)
    (hRen : renameRangeTy ctx rt = some rt') :
    evalRangeTyLinked lr rt' v = evalRangeTyMod mr rt v := by
  unfold renameRangeTy at hRen
  cases hLo : renameBound ctx rt.lo with
  | none => simp [hLo] at hRen
  | some lo' =>
    cases hHi : renameBound ctx rt.hi with
    | none => simp [hLo, hHi] at hRen
    | some hi' =>
      simp [hLo, hHi] at hRen
      subst hRen
      unfold evalRangeTyLinked evalRangeTyMod
      rw [renameBound_preserves_eval ctx mr lr hSim rt.lo lo' hLo]
      rw [renameBound_preserves_eval ctx mr lr hSim rt.hi hi' hHi]

/-- D14 Theorem 14: `@requires`/`@ensures` contract renaming preserves contract checking. -/
theorem renameContract_preserves_eval
    (ctx : ScopeCtx) (mr : ModRuntime) (lr : LinkedRuntime)
    (hSim : LinkSim ctx mr lr) (c : Contract) (c' : LinkedContract) (arg res : Int)
    (hRen : renameContract ctx c = some c') :
    evalContractLinked lr c' arg res = evalContractMod mr c arg res := by
  unfold renameContract at hRen
  cases hReq : renameBound ctx c.reqHi with
  | none => simp [hReq] at hRen
  | some r' =>
    cases hEns : renameBound ctx c.ensLo with
    | none => simp [hReq, hEns] at hRen
    | some e' =>
      simp [hReq, hEns] at hRen
      subst hRen
      unfold evalContractLinked evalContractMod
      rw [renameBound_preserves_eval ctx mr lr hSim c.reqHi r' hReq]
      rw [renameBound_preserves_eval ctx mr lr hSim c.ensLo e' hEns]

/-- D14 Theorem 15 (Main Semantic Preservation): Capture-avoiding alpha-renaming
    preserves exact big-step operational semantics for all expressions (literals,
    local/global vars, `let`-shadowing, direct calls, qualified alias calls, UFCS calls,
    builtin member calls, and struct field accesses). -/
theorem renameExpr_semantic_preservation
    (ctx : ScopeCtx) (mr : ModRuntime) (lr : LinkedRuntime)
    (hSim : LinkSim ctx mr lr)
    (e : Expr) (shadowed : List SymId) (env : LocalEnv) (e' : LinkedExpr)
    (hDom : EnvDomMatches shadowed env)
    (hRen : renameExpr ctx shadowed e = some e') :
    evalExprLinked lr env e' = evalExprMod ctx mr env e := by
  induction e generalizing shadowed env e' with
  | lit n =>
    simp only [renameExpr, Option.some.injEq] at hRen
    subst hRen
    rfl
  | var x =>
    unfold renameExpr at hRen
    cases hSh : shadowed.contains x with
    | true =>
      simp only [hSh, ↓reduceIte, Option.some.injEq] at hRen
      subst hRen
      have hNe : lookupLocal env x ≠ none := (hDom x).mp hSh
      unfold evalExprLinked evalExprMod
      cases hLoc : lookupLocal env x with
      | none => exact False.elim (hNe hLoc)
      | some v => rfl
    | false =>
      simp only [hSh, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hRen
      rcases hRen with ⟨ls, hMap, hEq⟩
      subst hEq
      have hNone : lookupLocal env x = none := by
        cases hLoc : lookupLocal env x with
        | none => rfl
        | some v =>
          have hT : shadowed.contains x = true :=
            (hDom x).mpr (by rw [hLoc]; exact Option.some_ne_none v)
          rw [hSh] at hT
          contradiction
      unfold evalExprLinked evalExprMod
      rw [hNone]
      exact hSim.const_ok x ls hMap
  | letBind x rhs body ihRhs ihBody =>
    unfold renameExpr at hRen
    cases hR : renameExpr ctx shadowed rhs with
    | none => simp only [hR] at hRen; contradiction
    | some rhs' =>
      cases hB : renameExpr ctx (x :: shadowed) body with
      | none => simp only [hR, hB] at hRen; contradiction
      | some body' =>
        simp only [hR, hB, Option.some.injEq] at hRen
        subst hRen
        unfold evalExprLinked evalExprMod
        rw [ihRhs shadowed env rhs' hDom hR]
        cases evalExprMod ctx mr env rhs with
        | none => rfl
        | some rv =>
          exact ihBody (x :: shadowed) ((x, rv) :: env) body'
            (EnvDomMatches_cons shadowed env x rv hDom) hB
  | add a b ihA ihB =>
    unfold renameExpr at hRen
    cases hA : renameExpr ctx shadowed a with
    | none => simp only [hA] at hRen; contradiction
    | some a' =>
      cases hB : renameExpr ctx shadowed b with
      | none => simp only [hA, hB] at hRen; contradiction
      | some b' =>
        simp only [hA, hB, Option.some.injEq] at hRen
        subst hRen
        unfold evalExprLinked evalExprMod
        rw [ihA shadowed env a' hDom hA, ihB shadowed env b' hDom hB]
  | call fn arg ihArg =>
    unfold renameExpr at hRen
    cases hFn : ctx.valMap fn with
    | none => simp only [hFn] at hRen; contradiction
    | some lfn =>
      cases hA : renameExpr ctx shadowed arg with
      | none => simp only [hFn, hA] at hRen; contradiction
      | some arg' =>
        simp only [hFn, hA, Option.some.injEq] at hRen
        subst hRen
        unfold evalExprLinked evalExprMod
        rw [ihArg shadowed env arg' hDom hA]
        cases evalExprMod ctx mr env arg with
        | none => rfl
        | some va => exact hSim.fn_ok fn lfn va hFn
  | qualCall al mem arg ihArg =>
    unfold renameExpr at hRen
    cases hSh : shadowed.contains al with
    | true => simp only [hSh, ↓reduceIte] at hRen; contradiction
    | false =>
      simp only [hSh, Bool.false_eq_true, ↓reduceIte] at hRen
      cases hQ : ctx.qualMap al mem with
      | none => simp only [hQ] at hRen; contradiction
      | some lfn =>
        cases hA : renameExpr ctx shadowed arg with
        | none => simp only [hQ, hA] at hRen; contradiction
        | some arg' =>
          simp only [hQ, hA, Option.some.injEq] at hRen
          subst hRen
          have hNone : lookupLocal env al = none := by
            cases hLoc : lookupLocal env al with
            | none => rfl
            | some v =>
              have hT : shadowed.contains al = true :=
                (hDom al).mpr (by rw [hLoc]; exact Option.some_ne_none v)
              rw [hSh] at hT
              contradiction
          unfold evalExprLinked evalExprMod
          rw [hNone, ihArg shadowed env arg' hDom hA]
          cases evalExprMod ctx mr env arg with
          | none => rfl
          | some va => exact hSim.qual_ok al mem lfn va hQ
  | ufcsCall recv mem ihRecv =>
    unfold renameExpr at hRen
    cases hR : renameExpr ctx shadowed recv with
    | none => simp only [hR] at hRen; contradiction
    | some recv' =>
      simp only [hR] at hRen
      unfold resolveUfcsMember at hRen
      cases hB : ctx.builtinMems.contains mem with
      | true =>
        simp only [hB, ↓reduceIte, Option.some.injEq] at hRen
        subst hRen
        unfold evalExprLinked evalExprMod
        rw [ihRecv shadowed env recv' hDom hR]
        cases evalExprMod ctx mr env recv with
        | none => rfl
        | some vr =>
          simp only [hB, ↓reduceIte]
          exact hSim.builtin_ok mem vr
      | false =>
        cases hF : ctx.structFields.contains mem with
        | true =>
          simp only [hB, hF, Bool.false_eq_true, ↓reduceIte] at hRen
          contradiction
        | false =>
          simp only [hB, hF, Bool.false_eq_true, ↓reduceIte] at hRen
          cases hU : ctx.ufcsMap mem with
          | none => simp only [hU] at hRen; contradiction
          | some lfn =>
            simp only [hU, Option.some.injEq] at hRen
            subst hRen
            unfold evalExprLinked evalExprMod
            rw [ihRecv shadowed env recv' hDom hR]
            cases evalExprMod ctx mr env recv with
            | none => rfl
            | some vr =>
              simp only [hB, hF, Bool.false_eq_true, ↓reduceIte]
              exact hSim.ufcs_ok mem lfn vr hU
  | fieldAccess recv fld ihRecv =>
    unfold renameExpr at hRen
    cases hR : renameExpr ctx shadowed recv with
    | none => simp only [hR] at hRen; contradiction
    | some recv' =>
      simp only [hR] at hRen
      cases hF : ctx.structFields.contains fld with
      | true =>
        simp only [hF, ↓reduceIte, Option.some.injEq] at hRen
        subst hRen
        unfold evalExprLinked evalExprMod
        rw [ihRecv shadowed env recv' hDom hR]
        cases evalExprMod ctx mr env recv with
        | none => rfl
        | some vr =>
          simp only [hF, ↓reduceIte]
          exact hSim.field_ok fld vr
      | false =>
        simp only [hF, Bool.false_eq_true, ↓reduceIte] at hRen
        unfold resolveUfcsMember at hRen
        cases hB : ctx.builtinMems.contains fld with
        | true =>
          simp only [hB, ↓reduceIte] at hRen
          contradiction
        | false =>
          simp only [hB, hF, Bool.false_eq_true, ↓reduceIte] at hRen
          cases hU : ctx.ufcsMap fld with
          | none => simp only [hU] at hRen; contradiction
          | some lfn =>
            simp only [hU, Option.some.injEq] at hRen
            subst hRen
            unfold evalExprLinked evalExprMod
            rw [ihRecv shadowed env recv' hDom hR]
            cases evalExprMod ctx mr env recv with
            | none => rfl
            | some vr =>
              simp only [hF, hB, Bool.false_eq_true, ↓reduceIte]
              exact hSim.ufcs_ok fld lfn vr hU

/-- Naive buggy rewriter that ignores local `let`-shadowing (counterexample baseline). -/
def naiveRenameNoShadow (ctx : ScopeCtx) : Expr → Option LinkedExpr
  | .lit n => some (.lit n)
  | .var x => (ctx.valMap x).map LinkedExpr.globalRef
  | .letBind x rhs body =>
    match naiveRenameNoShadow ctx rhs, naiveRenameNoShadow ctx body with
    | some rhs', some body' => some (.letBind x rhs' body')
    | _, _ => none
  | _ => none

/-- Naive buggy UFCS rewriter that ignores `structFields` and `builtinMems`. -/
def naiveUfcsMember (ctx : ScopeCtx) (mem : SymId) : Option LinkSym :=
  ctx.ufcsMap mem

/-- D14 Counterexample 1 (Executable Refutation): Without local `let`-shadowing tracking,
    `let x = 5 in x` gets captured by a module-level constant `x = 999`, returning `999`
    instead of `5`, whereas `renameExpr` preserves `5`. -/
theorem d14_let_shadowing_capture_counterexample :
    let ctx : ScopeCtx :=
      { valMap := fun s => if s == 1 then some (.mangled 0 1) else none
      , qualMap := fun _ _ => none
      , ufcsMap := fun _ => none
      , builtinMems := []
      , structFields := []
      }
    let lr : LinkedRuntime :=
      { constVal := fun ls => if ls == .mangled 0 1 then some 999 else none
      , fnEval := fun _ _ => none
      , builtinOp := fun _ _ => none
      , fieldProj := fun _ _ => none
      }
    let e := Expr.letBind 1 (.lit 5) (.var 1)
    ((naiveRenameNoShadow ctx e).bind (evalExprLinked lr []) = some 999) ∧
    ((renameExpr ctx [] e).bind (evalExprLinked lr []) = some 5) := by
  decide

/-- D14 Counterexample 2 (Executable Refutation): Without the struct-field and builtin
    member guards, naive UFCS renaming clobbers a real struct field `p.x` (field 7) and
    a builtin member `xs.len` (builtin 8), whereas `resolveUfcsMember` rejects both. -/
theorem d14_ufcs_field_and_builtin_guard_counterexample :
    let ctx : ScopeCtx :=
      { valMap := fun _ => none
      , qualMap := fun _ _ => none
      , ufcsMap := fun m => if m == 7 then some (.mangled 0 7)
                            else if m == 8 then some (.mangled 0 8)
                            else if m == 9 then some (.mangled 0 9)
                            else none
      , builtinMems := [8]
      , structFields := [7]
      }
    naiveUfcsMember ctx 7 = some (.mangled 0 7) ∧
    naiveUfcsMember ctx 8 = some (.mangled 0 8) ∧
    resolveUfcsMember ctx 7 = none ∧
    resolveUfcsMember ctx 8 = none ∧
    resolveUfcsMember ctx 9 = some (.mangled 0 9) := by
  decide


/-! ============================================================================
    SECTION 4: D15 — CHARACTER-LEVEL `zm<digits>__` DEMANGLING & SPAN RECOVERY
    ============================================================================ -/

/-- ASCII digit predicate `'0'..'9'`. -/
def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- Identifier character predicate `[A-Za-z0-9_]`. -/
def isIdentChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || isAsciiDigit c || c == '_'

/-- Single decimal digit `0..9` to ASCII `Char`. -/
def digitToChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

/-- Pure well-founded decimal encoding of `n : Nat` (reversed accumulator). -/
def natToDigitsAux (fuel : Nat) (n : Nat) (acc : List Char) : List Char :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    let d := digitToChar (n % 10)
    if n < 10 then d :: acc
    else natToDigitsAux fuel' (n / 10) (d :: acc)

/-- Canonical non-empty decimal representation of a module index `n : Nat`. -/
def natToDigits (n : Nat) : List Char :=
  natToDigitsAux (n + 1) n []

/-- Concrete character-level module mangling `zm<idx>__<raw>`. -/
def mangleChars (idx : Nat) (raw : List Char) : List Char :=
  ['z', 'm'] ++ natToDigits idx ++ ['_', '_'] ++ raw

/-- Consumes 1+ leading ASCII digits, returning `(digits, remaining)`. -/
def takeDigitsAux : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if isAsciiDigit c then
      let (ds, rem) := takeDigitsAux rest
      (c :: ds, rem)
    else ([], c :: rest)

/-- Matches an internal linker prefix `zm<digits>__` followed immediately by an identifier
    character (exact model of `match_zm_prefix` in `workspace_link_spans.zed`). -/
def matchZmPrefix : List Char → Option (List Char)
  | 'z' :: 'm' :: rest =>
    let (ds, rem) := takeDigitsAux rest
    if ds.isEmpty then none
    else
      match rem with
      | '_' :: '_' :: c :: tail =>
        if isIdentChar c then some (c :: tail) else none
      | _ => none
  | _ => none

/-- Strips internal `zm<digits>__` prefixes from diagnostic text strictly at identifier
    boundaries (`prevIdent = false`), preserving mid-identifier occurrences like
    `foo_zm0__bar` verbatim (exact model of `wl_strip_zm_prefixes`). -/
def stripZmAux (fuel : Nat) (prevIdent : Bool) (cs : List Char) : List Char :=
  match fuel, cs with
  | 0, _ => cs
  | _, [] => []
  | fuel' + 1, c :: rest =>
    if !prevIdent then
      match matchZmPrefix (c :: rest) with
      | some stripped => stripZmAux fuel' false stripped
      | none => c :: stripZmAux fuel' (isIdentChar c) rest
    else
      c :: stripZmAux fuel' (isIdentChar c) rest

/-- Top-level D15 diagnostic demangler. -/
def stripZmPrefixes (cs : List Char) : List Char :=
  stripZmAux (cs.length + 1) false cs

/-- Helper: `digitToChar` always produces an ASCII digit. -/
theorem isAsciiDigit_digitToChar (d : Nat) : isAsciiDigit (digitToChar d) = true := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => rfl

/-- Helper: `natToDigitsAux` preserves `∀ c ∈ acc, isAsciiDigit c`. -/
theorem natToDigitsAux_all_digits (fuel n : Nat) (acc : List Char)
    (hAcc : ∀ c ∈ acc, isAsciiDigit c = true) :
    ∀ c ∈ natToDigitsAux fuel n acc, isAsciiDigit c = true := by
  induction fuel generalizing n acc with
  | zero => exact hAcc
  | succ fuel' ih =>
    unfold natToDigitsAux
    split
    · intro c hc
      simp only [List.mem_cons] at hc
      cases hc with
      | inl heq => rw [heq]; exact isAsciiDigit_digitToChar (n % 10)
      | inr htail => exact hAcc c htail
    · apply ih
      intro c hc
      simp only [List.mem_cons] at hc
      cases hc with
      | inl heq => rw [heq]; exact isAsciiDigit_digitToChar (n % 10)
      | inr htail => exact hAcc c htail

/-- Helper: `natToDigitsAux` produces a non-empty list whenever `fuel ≥ 1`. -/
theorem natToDigitsAux_nonempty (fuel n : Nat) (acc : List Char) :
    (natToDigitsAux (fuel + 1) n acc).isEmpty = false := by
  induction fuel generalizing n acc with
  | zero =>
    unfold natToDigitsAux
    split <;> simp [natToDigitsAux]
  | succ fuel' ih =>
    unfold natToDigitsAux
    split
    · rfl
    · exact ih (n / 10) (digitToChar (n % 10) :: acc)

/-- D15 Theorem 1: `natToDigits n` is always non-empty. -/
theorem natToDigits_nonempty (n : Nat) : (natToDigits n).isEmpty = false :=
  natToDigitsAux_nonempty n n []

/-- D15 Theorem 2: Every character of `natToDigits n` is an ASCII digit `'0'..'9'`. -/
theorem natToDigits_all_digits (n : Nat) :
    ∀ c ∈ natToDigits n, isAsciiDigit c = true :=
  natToDigitsAux_all_digits (n + 1) n [] (fun _ h => nomatch h)

/-- Helper: `takeDigitsAux` consumes a prefix of ASCII digits stopping at a non-digit head. -/
theorem takeDigitsAux_append_non_digit (ds rem : List Char)
    (hDs : ∀ c ∈ ds, isAsciiDigit c = true)
    (hRem : match rem with | [] => True | c :: _ => isAsciiDigit c = false) :
    takeDigitsAux (ds ++ rem) = (ds, rem) := by
  induction ds with
  | nil =>
    cases rem with
    | nil => rfl
    | cons c cs =>
      simp only [List.nil_append, takeDigitsAux]
      simp only at hRem
      rw [hRem]
      rfl
  | cons d rest ih =>
    simp only [List.cons_append, takeDigitsAux]
    have hd : isAsciiDigit d = true := hDs d (List.mem_cons_self ..)
    have hRest : ∀ c ∈ rest, isAsciiDigit c = true := fun c hc => hDs c (List.mem_cons_of_mem d hc)
    simp only [hd, ↓reduceIte, ih hRest]

/-- D15 Theorem 3 (Exact Left-Invertibility of `matchZmPrefix`):
    For any module index `idx` and any identifier `c :: tail` with `isIdentChar c = true`,
    `matchZmPrefix (mangleChars idx (c :: tail)) = some (c :: tail)`. -/
theorem matchZmPrefix_mangleChars (idx : Nat) (c : Char) (tail : List Char)
    (hId : isIdentChar c = true) :
    matchZmPrefix (mangleChars idx (c :: tail)) = some (c :: tail) := by
  unfold mangleChars matchZmPrefix
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  have hTake := takeDigitsAux_append_non_digit (natToDigits idx) ('_' :: '_' :: c :: tail)
    (natToDigits_all_digits idx) rfl
  rw [hTake]
  simp only [natToDigits_nonempty idx, Bool.false_eq_true, ↓reduceIte, hId]

/-- D15 Theorem 4: Character-level cross-module injectivity of `mangleChars` whenever
    `natToDigits i ≠ natToDigits j`. -/
theorem mangleChars_disjoint_of_digits_ne (i j : Nat) (r1 r2 : List Char)
    (hNe : natToDigits i ≠ natToDigits j) :
    mangleChars i r1 ≠ mangleChars j r2 := by
  intro heq
  unfold mangleChars at heq
  simp only [List.cons_append, List.nil_append, List.append_assoc] at heq
  injection heq with _ h1
  injection h1 with _ h2
  have hTake1 := takeDigitsAux_append_non_digit (natToDigits i) ('_' :: '_' :: r1)
    (natToDigits_all_digits i) rfl
  have hTake2 := takeDigitsAux_append_non_digit (natToDigits j) ('_' :: '_' :: r2)
    (natToDigits_all_digits j) rfl
  have hEqTake : takeDigitsAux (natToDigits i ++ '_' :: '_' :: r1) =
      takeDigitsAux (natToDigits j ++ '_' :: '_' :: r2) := congrArg takeDigitsAux h2
  rw [hTake1, hTake2] at hEqTake
  injection hEqTake with hDs _
  exact hNe hDs

/-- Linked-to-origin byte span delta record (`SpanDelta` in `workspace_link_spans.zed`). -/
structure SpanDelta where
  modKey       : ModKey
  linkedStart  : Nat
  linkedEnd    : Nat
  origStart    : Nat
  origEnd      : Nat
  deriving DecidableEq, Repr

/-- Recovers the original `(ModKey, origStart, origEnd)` for a linked span `[ls, le)`. -/
def mapLinkedSpanToOrigin (deltas : List SpanDelta) (ls le : Nat) :
    Option (ModKey × Nat × Nat) :=
  match deltas with
  | [] => none
  | d :: rest =>
    if d.linkedStart ≤ ls && le ≤ d.linkedEnd then
      some (d.modKey, d.origStart + (ls - d.linkedStart), d.origStart + (le - d.linkedStart))
    else
      mapLinkedSpanToOrigin rest ls le

/-- D15 Theorem 5 (Span Round-Trip): If a diagnostic span falls exactly on a recorded
    delta `[d.linkedStart, d.linkedEnd)` at the head of the map with matching span length,
    `mapLinkedSpanToOrigin` recovers `(d.modKey, d.origStart, d.origEnd)` verbatim. -/
theorem mapLinkedSpanToOrigin_exact_head (d : SpanDelta) (rest : List SpanDelta)
    (hLen : d.origStart + (d.linkedEnd - d.linkedStart) = d.origEnd) :
    mapLinkedSpanToOrigin (d :: rest) d.linkedStart d.linkedEnd =
    some (d.modKey, d.origStart, d.origEnd) := by
  simp [mapLinkedSpanToOrigin, hLen]

/-- D15 Executable Witnesses (pure `List Char`, zero `Classical.choice`):
    1. Demangling `type zm0__Boxy` yields `type Boxy`.
    2. Mid-identifier `foo_zm0__bar` is preserved verbatim.
    3. Non-digit `zm__raw` is preserved verbatim.
    4. Multi-digit `zm12__helper` demangles to `helper`. -/
theorem d15_demangle_concrete_witnesses :
    (stripZmPrefixes ['t', 'y', 'p', 'e', ' ', 'z', 'm', '0', '_', '_', 'B', 'o', 'x', 'y'] =
      ['t', 'y', 'p', 'e', ' ', 'B', 'o', 'x', 'y']) ∧
    (stripZmPrefixes ['f', 'o', 'o', '_', 'z', 'm', '0', '_', '_', 'b', 'a', 'r'] =
      ['f', 'o', 'o', '_', 'z', 'm', '0', '_', '_', 'b', 'a', 'r']) ∧
    (stripZmPrefixes ['z', 'm', '_', '_', 'r', 'a', 'w'] =
      ['z', 'm', '_', '_', 'r', 'a', 'w']) ∧
    (stripZmPrefixes ['z', 'm', '1', '2', '_', '_', 'h', 'e', 'l', 'p', 'e', 'r'] =
      ['h', 'e', 'l', 'p', 'e', 'r']) := by
  decide


/-! ============================================================================
    SECTION 5: END-TO-END D13 + D14 + D15 INTEGRATION THEOREM
    ============================================================================ -/

/-- End-to-End D13 + D14 + D15 Soundness Theorem:
    Combining:
    (1) D13 package-scoped own-package-first resolution (no cross-package shadowing),
    (2) D13 unique sequential module index assignment (`Nodup`),
    (3) D14 capture-avoiding expression, range-bound, and contract semantic preservation,
    (4) D15 exact `zm<idx>__` diagnostic prefix left-invertibility. -/
theorem zedc_full_d13_d14_d15_end_to_end_sound
    (fs : WorkspaceFs) (callerPkg : PkgId) (target : ModPath) (ownEntry : FsModEntry)
    (hOwn : fsLookupKey fs.files { pkg := callerPkg, path := target } = some ownEntry)
    (ctx : ScopeCtx) (mr : ModRuntime) (lr : LinkedRuntime)
    (hSim : LinkSim ctx mr lr)
    (e : Expr) (e' : LinkedExpr)
    (hRenE : renameExpr ctx [] e = some e')
    (rt : RangeTy) (rt' : LinkedRangeTy) (v : Int)
    (hRenRt : renameRangeTy ctx rt = some rt')
    (c : Contract) (c' : LinkedContract) (arg res : Int)
    (hRenC : renameContract ctx c = some c')
    (idx : Nat) (ch : Char) (tail : List Char) (hId : isIdentChar ch = true) :
    (resolveScopedTarget fs callerPkg target = some ownEntry) ∧
    ((assignModIndices fs.files).map Prod.snd).Nodup ∧
    (evalExprLinked lr [] e' = evalExprMod ctx mr [] e) ∧
    (evalRangeTyLinked lr rt' v = evalRangeTyMod mr rt v) ∧
    (evalContractLinked lr c' arg res = evalContractMod mr c arg res) ∧
    (matchZmPrefix (mangleChars idx (ch :: tail)) = some (ch :: tail)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact resolveScopedTarget_own_pkg_first fs callerPkg target ownEntry hOwn
  · exact assignModIndices_nodup_idx fs.files
  · exact renameExpr_semantic_preservation ctx mr lr hSim e [] [] e' (by intro x; exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (h rfl)⟩) hRenE
  · exact renameRangeTy_preserves_eval ctx mr lr hSim rt rt' v hRenRt
  · exact renameContract_preserves_eval ctx mr lr hSim c c' arg res hRenC
  · exact matchZmPrefix_mangleChars idx ch tail hId

end ZedVerify.ZedcFullD13D14D15WorkspaceLinkSound
