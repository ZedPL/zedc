/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  ZedDoc `[symbol]` / `[param]` Intra-Doc Link Scope Resolution & Scanner Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DocLinkScopeResolveSound.lean
  Mirrors:
    - zed/selfhost/zedc/lsp_doc_links.zed
    - zed/selfhost/lsp/doc_links_parse.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Operational Semantics of ZedDoc Scope Resolution (`lsp_doc_links.zed`)
      - Core AST/scope types (`DocCommentKind`, `SymKind`, `LspDocLocation`, `Sym`,
        `Decl`, `Imp`, `Scope`, `DocLinkOccurrence`, `SiblingWorld`)
      - Total executable semantics: `findOwnerDecl`, `findImp`, `resolveImp`,
        `splitLastDot`, `resolveEntry`, `auditDocLinks`
      - Relational big-step semantics `ResolvesTo` and soundness/completeness
        equivalence `resolvesTo_iff_resolveEntry`

    Part 2 — Determinism & Audit Partition Conservation
      - `resolvesTo_deterministic` (relational determinism)
      - `resolveEntry_deterministic` (functional determinism)
      - `findOwnerDecl_moduleDoc_none`, `findOwnerDecl_in_window`
      - `audit_partition_conservation` (`resolvedLinks + diagnostics.length = totalLinks`)
      - `audit_strict_ok_iff_no_diags`, `audit_non_strict_always_ok`

    Part 3 — Lexical Shadowing Precedence (`parameter > local item > imported symbol`)
      - `param_shadows_local_and_import` (Tier 1 dominates Tier 2 & Tier 3)
      - `local_item_shadows_import` (Tier 2 dominates Tier 3 when Tier 1 absent)
      - `moduleDoc_skips_param_uses_local` (`//!` skips Tier 1)
      - `selective_import_shadows_unit_alias` (Tier 3a dominates Tier 3b)
      - `unit_alias_fallback_when_unshadowed` (Tier 3b unit/module alias)
      - `qualified_import_resolves_when_unshadowed` (Tier 3 qualified `alias.sym`)
      - `local_encapsulation_blocks_cross_file_import` (`isLoc = true` never leaks)
      - `exported_sibling_symbol_resolves` (`isLoc = false` resolves cross-file)
      - `precedence_strict_order` (global minimum-rank selection theorem across all tiers)

    Part 4 — Scanner Operational Semantics & Code-Fence / External-Markdown-Link Exclusion
      - `isIdentStart`, `isIdentCont`, `isValidDocLinkTarget`
      - `classifyDocLine` (`///` vs `//!` vs `////` vs non-doc)
      - `isFenceToggle` (triple backtick or triple tilde fence toggles)
      - Structurally recursive `skipCodeSpanBody`, `scanLineChars`, `scanDocLines`
      - `scanDocLines_deterministic`
      - `non_doc_line_resets_fence`, `four_slash_not_doc_line`
      - `fence_toggle_line_emits_no_links`, `in_fence_body_emits_no_links`
      - `fenced_block_exclusion_sound` (arbitrary fenced block emits zero links & restores state)
      - `external_md_link_exclusion_sound` (`[text](url)` excluded for all `text`, `url`)
      - `reference_md_link_exclusion_sound` (`[text][ref]` excluded for all `text`, `ref`)
      - `ref_def_link_exclusion_sound` (`[ref]: url` excluded for all `ref`)
      - `inline_code_span_exclusion_sound` (inline backtick code span excluded)
      - `escaped_bracket_exclusion_sound` (`\[...` excluded)
      - `scanLineChars_all_valid_targets`, `scanDocLines_all_valid_targets`
      - `end_to_end_fenced_and_md_excluded_from_audit`

    Part 5 — Explicit Fail-Closed Negative-Control Counterexamples (`¬ ...`)
      - `neg_ctrl_local_does_not_beat_param`
      - `neg_ctrl_import_does_not_beat_local`
      - `neg_ctrl_moduleDoc_does_not_see_param`
      - `neg_ctrl_out_of_window_decl_not_owner`
      - `neg_ctrl_private_sibling_blocked`
      - `neg_ctrl_unclosed_fence_bug_leaks_links`
      - `neg_ctrl_naive_bracket_scanner_leaks_external_md_link`
      - `neg_ctrl_strict_links_fails_on_unresolved`

    Part 6 — Executable Kernel-Checked Witnesses & Zero-Trust Axiom Audits (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/DocLinkScopeResolveSound.lean
-/

namespace ZedVerify.DocLinkScopeResolveSound

/-! ============================================================================
    Part 1: Core Data Model & Operational Semantics of ZedDoc Scope Resolution
    ============================================================================ -/

/-- Doc-comment attachment kind (`///` item doc vs. `//!` module doc). -/
inductive DocCommentKind where
  | itemDoc
  | moduleDoc
  deriving DecidableEq, Repr

/-- Symbol kind classification matching `lsp_doc_links.zed`. -/
inductive SymKind where
  | parameter
  | field
  | atom
  | func
  | method
  | structDecl
  | typeAlias
  | iface
  | constDecl
  | imported
  | moduleAlias
  deriving DecidableEq, Repr

/-- Resolved LSP location for F12 go-to-definition (`LspDocLocation`). -/
structure LspDocLocation where
  uri : String
  line : Nat
  col : Nat
  startByte : Nat
  endByte : Nat
  deriving DecidableEq, Repr

/-- Indexed symbol entry (`Sym` in `lsp_doc_links.zed:44`). -/
structure Sym where
  name : String
  kind : SymKind
  sig : String
  loc : LspDocLocation
  isLoc : Bool
  deriving DecidableEq, Repr

/-- Deterministic association-list lookup modeling `Map(S, Sym)`. -/
def lookupMap {α : Type} : List (String × α) → String → Option α
  | [], _ => none
  | (k, v) :: rest, target => if k == target then some v else lookupMap rest target

/-- Per-declaration local scope (`Decl` in `lsp_doc_links.zed:46`):
    parameters, struct fields, and declaration-level atoms. -/
structure Decl where
  ln : Nat
  locals : List (String × Sym)
  deriving DecidableEq, Repr

/-- Extracted `import` entry (`Imp` in `lsp_doc_links.zed:48`). -/
structure Imp where
  sel : Bool
  mpath : List String
  name : String
  loc : LspDocLocation
  deriving DecidableEq, Repr

/-- Full module scope (`Scope` in `lsp_doc_links.zed:50`). -/
structure Scope where
  uri : String
  decls : List Decl
  syms : List (String × Sym)
  imps : List Imp
  deriving DecidableEq, Repr

/-- One parsed `[target]` intra-doc link occurrence (`DocLinkOccurrence`). -/
structure DocLinkOccurrence where
  target : String
  line : Nat
  startCol : Nat
  endCol : Nat
  startByte : Nat
  endByte : Nat
  kind : DocCommentKind
  docBlockEndLine : Int
  deriving DecidableEq, Repr

/-- Open workspace sibling scopes keyed by URI (`docs: Docs` after `build_scope`). -/
abbrev SiblingWorld := List (String × Scope)

/-- Joins path segments with a single separator string. -/
def joinWith (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ sep ++ joinWith sep rest

/-- Checks whether `u` equals `rel` or ends with `"/" ++ rel`. -/
def matchesSiblingUri (curUri u rel : String) : Bool :=
  u != curUri && (u == rel || u.endsWith ("/" ++ rel))

/-- Finds the first matching sibling scope in `world` (`lsp_doc_links.zed:270-279`). -/
def findSibling (curUri : String) (mpath : List String) : SiblingWorld → Option Scope
  | [] => none
  | (u, sc) :: rest =>
      let rel := joinWith "/" mpath ++ ".zed"
      if matchesSiblingUri curUri u rel then some sc
      else findSibling curUri mpath rest

/-- Attachment window predicate `e + 1 ≤ d.ln ∧ d.ln ≤ e + 6` (`lsp_doc_links.zed:298`). -/
def inAttachWindow (docBlockEndLine : Int) (declLine : Nat) : Bool :=
  decide (docBlockEndLine + 1 ≤ (declLine : Int) ∧ (declLine : Int) ≤ docBlockEndLine + 6)

/-- Finds the first declaration in `decls` within `[e + 1, e + 6]`. -/
def findDeclInWindow (e : Int) : List Decl → Option Decl
  | [] => none
  | d :: rest =>
      if inAttachWindow e d.ln then some d else findDeclInWindow e rest

/-- Finds the owning declaration for an `#itemDoc` link (`lsp_doc_links.zed:294-301`).
    Returns `none` for `#moduleDoc` (`//!`) or negative `docBlockEndLine`. -/
def findOwnerDecl (decls : List Decl) (kind : DocCommentKind) (docBlockEndLine : Int) :
    Option Decl :=
  match kind with
  | .moduleDoc => none
  | .itemDoc =>
      if docBlockEndLine < 0 then none
      else findDeclInWindow docBlockEndLine decls

/-- Import entry match predicate (`lsp_doc_links.zed:264`). -/
def impMatches (sel : Bool) (nm : String) (im : Imp) : Bool :=
  (sel && im.sel && im.name == nm) ||
  (!sel && !im.sel && (im.name == nm || joinWith "." im.mpath == nm))

/-- Finds the first matching import entry (`find_imp` in `lsp_doc_links.zed:260-267`). -/
def findImp (imps : List Imp) (sel : Bool) (nm : String) : Option Imp :=
  match imps with
  | [] => none
  | im :: rest => if impMatches sel nm im then some im else findImp rest sel nm

/-- Resolves an imported symbol against sibling documents (`resolve_imp`, `lsp_doc_links.zed:269-290`).
    If a matching sibling document is open, `local` (`isLoc = true`) symbols are hidden (`none`);
    if no sibling document is open, returns a synthetic `imported` fallback at the `import` site. -/
def resolveImp (curUri : String) (im : Imp) (nm : String) (world : SiblingWorld) : Option Sym :=
  match findSibling curUri im.mpath world with
  | none =>
      let sig := "import " ++ joinWith "." im.mpath ++ "." ++ nm
      some ⟨nm, .imported, sig, im.loc, false⟩
  | some sibScope =>
      match lookupMap sibScope.syms nm with
      | none => none
      | some s => if s.isLoc then none else some s

/-- Structural helper for splitting a `List Char` at its LAST `'.'`. -/
def splitLastDotChars : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
      match splitLastDotChars cs with
      | some (lhs, rhs) => some (c :: lhs, rhs)
      | none => if c == '.' then some ([], cs) else none

/-- Splits `t` at its last `'.'` into `(qualifier, member)`, or `none` if no `'.'` occurs
    (`lsp_doc_links.zed:305-315`). -/
def splitLastDot (t : String) : Option (String × String) :=
  match splitLastDotChars t.toList with
  | none => none
  | some (lhs, rhs) => some (String.ofList lhs, String.ofList rhs)

/-- Synthetic module-alias symbol for a unit import (`lsp_doc_links.zed:325-326`). -/
def mkModuleAliasSym (t : String) (im : Imp) : Sym :=
  ⟨t, .moduleAlias, "module " ++ joinWith "." im.mpath, im.loc, false⟩

/-- Full executable scope resolution semantics (`resolve_entry`, `lsp_doc_links.zed:292-333`):
    1. Tier 1: Owning declaration's local scope (`parameter` / `field` / item `atom`).
    2. Tier 2: Current module's symbol table (`sc.syms`: local/top-level declarations).
    3. Tier 3: Imports (`qualified unit alias.sym`, `selective import`, or `unit module alias`). -/
def resolveEntry (sc : Scope) (lk : DocLinkOccurrence) (world : SiblingWorld) : Option Sym :=
  let ownerLocal : Option Sym :=
    match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
    | none => none
    | some d => lookupMap d.locals lk.target
  match ownerLocal with
  | some s => some s
  | none =>
      match lookupMap sc.syms lk.target with
      | some s => some s
      | none =>
          match splitLastDot lk.target with
          | some (qual, mem) =>
              match findImp sc.imps false qual with
              | none => none
              | some im => resolveImp sc.uri im mem world
          | none =>
              match findImp sc.imps true lk.target with
              | some im => resolveImp sc.uri im lk.target world
              | none =>
                  match findImp sc.imps false lk.target with
                  | none => none
                  | some im => some (mkModuleAliasSym lk.target im)

/-- Explicit precedence tier classification for a resolved (or unresolved) link. -/
inductive ResolveTier where
  | paramLocal
  | moduleItem
  | qualifiedImport
  | selectiveImport
  | unitModuleAlias
  | unresolved
  deriving DecidableEq, Repr

/-- Numeric precedence rank: strictly lower rank means higher shadowing priority. -/
def tierRank : ResolveTier → Nat
  | .paramLocal => 0
  | .moduleItem => 1
  | .qualifiedImport => 2
  | .selectiveImport => 2
  | .unitModuleAlias => 3
  | .unresolved => 4

/-- Big-step relational operational semantics for `resolveEntry`.
    Every constructor has mutually exclusive side conditions encoding exact lexical shadowing. -/
inductive ResolvesTo (sc : Scope) (lk : DocLinkOccurrence) (world : SiblingWorld) :
    Option Sym → Prop where
  | tier1_param (d : Decl) (s : Sym)
      (hOwn : findOwnerDecl sc.decls lk.kind lk.docBlockEndLine = some d)
      (hLoc : lookupMap d.locals lk.target = some s) :
      ResolvesTo sc lk world (some s)
  | tier2_local_item (s : Sym)
      (hNoT1 : (match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
                | none => none
                | some d => lookupMap d.locals lk.target) = none)
      (hSym : lookupMap sc.syms lk.target = some s) :
      ResolvesTo sc lk world (some s)
  | tier3_qualified_import (qual mem : String) (im : Imp) (res : Option Sym)
      (hNoT1 : (match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
                | none => none
                | some d => lookupMap d.locals lk.target) = none)
      (hNoT2 : lookupMap sc.syms lk.target = none)
      (hDot : splitLastDot lk.target = some (qual, mem))
      (hImp : findImp sc.imps false qual = some im)
      (hRes : resolveImp sc.uri im mem world = res) :
      ResolvesTo sc lk world res
  | tier3_qualified_missing (qual mem : String)
      (hNoT1 : (match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
                | none => none
                | some d => lookupMap d.locals lk.target) = none)
      (hNoT2 : lookupMap sc.syms lk.target = none)
      (hDot : splitLastDot lk.target = some (qual, mem))
      (hNoImp : findImp sc.imps false qual = none) :
      ResolvesTo sc lk world none
  | tier3_selective_import (im : Imp) (res : Option Sym)
      (hNoT1 : (match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
                | none => none
                | some d => lookupMap d.locals lk.target) = none)
      (hNoT2 : lookupMap sc.syms lk.target = none)
      (hNoDot : splitLastDot lk.target = none)
      (hSel : findImp sc.imps true lk.target = some im)
      (hRes : resolveImp sc.uri im lk.target world = res) :
      ResolvesTo sc lk world res
  | tier3_unit_module (im : Imp)
      (hNoT1 : (match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
                | none => none
                | some d => lookupMap d.locals lk.target) = none)
      (hNoT2 : lookupMap sc.syms lk.target = none)
      (hNoDot : splitLastDot lk.target = none)
      (hNoSel : findImp sc.imps true lk.target = none)
      (hUnit : findImp sc.imps false lk.target = some im) :
      ResolvesTo sc lk world (some (mkModuleAliasSym lk.target im))
  | unresolved
      (hNoT1 : (match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
                | none => none
                | some d => lookupMap d.locals lk.target) = none)
      (hNoT2 : lookupMap sc.syms lk.target = none)
      (hNoDot : splitLastDot lk.target = none)
      (hNoSel : findImp sc.imps true lk.target = none)
      (hNoUnit : findImp sc.imps false lk.target = none) :
      ResolvesTo sc lk world none

/-- Soundness & completeness: relational `ResolvesTo` is logically equivalent to `resolveEntry`. -/
theorem resolvesTo_iff_resolveEntry (sc : Scope) (lk : DocLinkOccurrence)
    (world : SiblingWorld) (res : Option Sym) :
    ResolvesTo sc lk world res ↔ resolveEntry sc lk world = res := by
  constructor
  · intro h
    cases h with
    | tier1_param d s hOwn hLoc =>
        simp [resolveEntry, hOwn, hLoc]
    | tier2_local_item s hNoT1 hSym =>
        simp [resolveEntry, hNoT1, hSym]
    | tier3_qualified_import qual mem im r hNoT1 hNoT2 hDot hImp hRes =>
        simp [resolveEntry, hNoT1, hNoT2, hDot, hImp, hRes]
    | tier3_qualified_missing qual mem hNoT1 hNoT2 hDot hNoImp =>
        simp [resolveEntry, hNoT1, hNoT2, hDot, hNoImp]
    | tier3_selective_import im r hNoT1 hNoT2 hNoDot hSel hRes =>
        simp [resolveEntry, hNoT1, hNoT2, hNoDot, hSel, hRes]
    | tier3_unit_module im hNoT1 hNoT2 hNoDot hNoSel hUnit =>
        simp [resolveEntry, hNoT1, hNoT2, hNoDot, hNoSel, hUnit]
    | unresolved hNoT1 hNoT2 hNoDot hNoSel hNoUnit =>
        simp [resolveEntry, hNoT1, hNoT2, hNoDot, hNoSel, hNoUnit]
  · intro h
    unfold resolveEntry at h
    cases hOwn : findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
    | some d =>
        simp [hOwn] at h
        cases hLoc : lookupMap d.locals lk.target with
        | some s =>
            simp [hLoc] at h
            subst h
            exact ResolvesTo.tier1_param d s hOwn hLoc
        | none =>
            have hNoT1 : (match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
                          | none => none
                          | some d => lookupMap d.locals lk.target) = none := by
              simp [hOwn, hLoc]
            simp [hLoc] at h
            cases hSym : lookupMap sc.syms lk.target with
            | some s =>
                simp [hSym] at h
                subst h
                exact ResolvesTo.tier2_local_item s hNoT1 hSym
            | none =>
                simp [hSym] at h
                cases hDot : splitLastDot lk.target with
                | some qm =>
                    rcases qm with ⟨qual, mem⟩
                    simp [hDot] at h
                    cases hImp : findImp sc.imps false qual with
                    | some im =>
                        simp [hImp] at h
                        exact ResolvesTo.tier3_qualified_import qual mem im res hNoT1 hSym hDot hImp h
                    | none =>
                        simp [hImp] at h
                        subst h
                        exact ResolvesTo.tier3_qualified_missing qual mem hNoT1 hSym hDot hImp
                | none =>
                    simp [hDot] at h
                    cases hSel : findImp sc.imps true lk.target with
                    | some im =>
                        simp [hSel] at h
                        exact ResolvesTo.tier3_selective_import im res hNoT1 hSym hDot hSel h
                    | none =>
                        simp [hSel] at h
                        cases hUnit : findImp sc.imps false lk.target with
                        | some im =>
                            simp [hUnit] at h
                            subst h
                            exact ResolvesTo.tier3_unit_module im hNoT1 hSym hDot hSel hUnit
                        | none =>
                            simp [hUnit] at h
                            subst h
                            exact ResolvesTo.unresolved hNoT1 hSym hDot hSel hUnit
    | none =>
        have hNoT1 : (match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
                      | none => none
                      | some d => lookupMap d.locals lk.target) = none := by
          simp [hOwn]
        simp [hOwn] at h
        cases hSym : lookupMap sc.syms lk.target with
        | some s =>
            simp [hSym] at h
            subst h
            exact ResolvesTo.tier2_local_item s hNoT1 hSym
        | none =>
            simp [hSym] at h
            cases hDot : splitLastDot lk.target with
            | some qm =>
                rcases qm with ⟨qual, mem⟩
                simp [hDot] at h
                cases hImp : findImp sc.imps false qual with
                | some im =>
                    simp [hImp] at h
                    exact ResolvesTo.tier3_qualified_import qual mem im res hNoT1 hSym hDot hImp h
                | none =>
                    simp [hImp] at h
                    subst h
                    exact ResolvesTo.tier3_qualified_missing qual mem hNoT1 hSym hDot hImp
            | none =>
                simp [hDot] at h
                cases hSel : findImp sc.imps true lk.target with
                | some im =>
                    simp [hSel] at h
                    exact ResolvesTo.tier3_selective_import im res hNoT1 hSym hDot hSel h
                | none =>
                    simp [hSel] at h
                    cases hUnit : findImp sc.imps false lk.target with
                    | some im =>
                        simp [hUnit] at h
                        subst h
                        exact ResolvesTo.tier3_unit_module im hNoT1 hSym hDot hSel hUnit
                    | none =>
                        simp [hUnit] at h
                        subst h
                        exact ResolvesTo.unresolved hNoT1 hSym hDot hSel hUnit

/-! ============================================================================
    Part 2: Determinism & Audit Partition Conservation
    ============================================================================ -/

/-- Relational Determinism Theorem: any two derivations of `ResolvesTo` for the same
    `(sc, lk, world)` produce the exact same resolution outcome. -/
theorem resolvesTo_deterministic (sc : Scope) (lk : DocLinkOccurrence)
    (world : SiblingWorld) (r1 r2 : Option Sym)
    (h1 : ResolvesTo sc lk world r1) (h2 : ResolvesTo sc lk world r2) :
    r1 = r2 := by
  have e1 := (resolvesTo_iff_resolveEntry sc lk world r1).mp h1
  have e2 := (resolvesTo_iff_resolveEntry sc lk world r2).mp h2
  rw [← e1, e2]

/-- Functional Determinism Theorem: `resolveEntry` is a total deterministic function. -/
theorem resolveEntry_deterministic (sc1 sc2 : Scope) (lk1 lk2 : DocLinkOccurrence)
    (w1 w2 : SiblingWorld)
    (hsc : sc1 = sc2) (hlk : lk1 = lk2) (hw : w1 = w2) :
    resolveEntry sc1 lk1 w1 = resolveEntry sc2 lk2 w2 := by
  subst hsc; subst hlk; subst hw; rfl

/-- `#moduleDoc` (`//!`) links NEVER attach to any declaration's local scope. -/
theorem findOwnerDecl_moduleDoc_none (decls : List Decl) (e : Int) :
    findOwnerDecl decls .moduleDoc e = none := rfl

/-- Any declaration returned by `findDeclInWindow` satisfies `e + 1 ≤ d.ln ≤ e + 6`. -/
theorem findDeclInWindow_bounds (e : Int) : ∀ (decls : List Decl) (d : Decl),
    findDeclInWindow e decls = some d →
    e + 1 ≤ (d.ln : Int) ∧ (d.ln : Int) ≤ e + 6
  | [], _, h => by simp [findDeclInWindow] at h
  | x :: rest, d, h => by
      simp only [findDeclInWindow] at h
      split at h
      · rename_i hWin
        injection h with hEq
        subst hEq
        exact of_decide_eq_true hWin
      · exact findDeclInWindow_bounds e rest d h

/-- Any owning declaration found by `findOwnerDecl` is for `#itemDoc` with `0 ≤ e`
    and lies within the 6-line annotation window `[e + 1, e + 6]`. -/
theorem findOwnerDecl_in_window (decls : List Decl) (kind : DocCommentKind) (e : Int) (d : Decl)
    (h : findOwnerDecl decls kind e = some d) :
    kind = .itemDoc ∧ 0 ≤ e ∧ e + 1 ≤ (d.ln : Int) ∧ (d.ln : Int) ≤ e + 6 := by
  cases kind with
  | moduleDoc => simp [findOwnerDecl] at h
  | itemDoc =>
      simp only [findOwnerDecl] at h
      split at h
      · contradiction
      · rename_i hNotNeg
        have hGe : 0 ≤ e := by omega
        have hWin := findDeclInWindow_bounds e decls d h
        exact ⟨rfl, hGe, hWin.1, hWin.2⟩

/-- Resolved LSP `DocumentLink` entry (`LspDocumentLink`). -/
structure LspDocumentLink where
  line : Nat
  startCol : Nat
  endCol : Nat
  targetUri : String
  targetLine : Nat
  targetCol : Nat
  tooltip : String
  deriving DecidableEq, Repr

/-- Unresolved intra-doc link diagnostic (`DocLinkDiag`). -/
structure DocLinkDiag where
  line : Nat
  startCol : Nat
  endCol : Nat
  target : String
  severity : Nat
  code : String
  deriving DecidableEq, Repr

/-- Complete audit report (`DocLinkAudit` in `lsp_doc_links.zed:36-42`). -/
structure DocLinkAudit where
  totalLinks : Nat
  resolvedLinks : Nat
  strictLinks : Bool
  documentLinks : List LspDocumentLink
  diagnostics : List DocLinkDiag
  isOk : Bool
  deriving DecidableEq, Repr

/-- Partitions scanned links into resolved `LspDocumentLink`s and unresolved `DocLinkDiag`s. -/
def partitionAuditLinks (sc : Scope) (world : SiblingWorld) (sev : Nat) (code : String) :
    List DocLinkOccurrence → List LspDocumentLink × List DocLinkDiag
  | [] => ([], [])
  | lk :: rest =>
      let (dls, diags) := partitionAuditLinks sc world sev code rest
      match resolveEntry sc lk world with
      | none =>
          let diag : DocLinkDiag := ⟨lk.line, lk.startCol, lk.endCol, lk.target, sev, code⟩
          (dls, diag :: diags)
      | some s =>
          let dl : LspDocumentLink :=
            ⟨lk.line, lk.startCol, lk.endCol, s.loc.uri, s.loc.line, s.loc.col, s.sig⟩
          (dl :: dls, diags)

/-- Executable audit function (`audit_doc_links` in `lsp_doc_links.zed:382-417`). -/
def auditDocLinks (sc : Scope) (links : List DocLinkOccurrence) (world : SiblingWorld)
    (strictLinks : Bool) : DocLinkAudit :=
  let sev := if strictLinks then 1 else 2
  let code := if strictLinks then "E_DOC_UNRESOLVED_LINK" else "W_DOC_UNRESOLVED_LINK"
  let (dls, diags) := partitionAuditLinks sc world sev code links
  let ok := !(strictLinks && !diags.isEmpty)
  ⟨links.length, dls.length, strictLinks, dls, diags, ok⟩

/-- Partition conservation lemma: every link becomes either a `DocumentLink` or a `DocLinkDiag`. -/
theorem partitionAuditLinks_len (sc : Scope) (world : SiblingWorld) (sev : Nat) (code : String) :
    ∀ links : List DocLinkOccurrence,
      (partitionAuditLinks sc world sev code links).1.length +
      (partitionAuditLinks sc world sev code links).2.length = links.length
  | [] => rfl
  | lk :: rest => by
      have ih := partitionAuditLinks_len sc world sev code rest
      simp only [partitionAuditLinks]
      cases resolveEntry sc lk world with
      | none => simp only [List.length_cons]; omega
      | some s => simp only [List.length_cons]; omega

/-- Audit Partition Conservation Theorem: `resolvedLinks + diagnostics.length = totalLinks`. -/
theorem audit_partition_conservation (sc : Scope) (links : List DocLinkOccurrence)
    (world : SiblingWorld) (strictLinks : Bool) :
    let rep := auditDocLinks sc links world strictLinks
    rep.resolvedLinks + rep.diagnostics.length = rep.totalLinks := by
  simp only [auditDocLinks]
  exact partitionAuditLinks_len sc world
    (if strictLinks then 1 else 2)
    (if strictLinks then "E_DOC_UNRESOLVED_LINK" else "W_DOC_UNRESOLVED_LINK")
    links

/-- Under `--strict-links`, `auditDocLinks` succeeds iff every link resolves (`diagnostics = []`). -/
theorem audit_strict_ok_iff_no_diags (sc : Scope) (links : List DocLinkOccurrence)
    (world : SiblingWorld) :
    (auditDocLinks sc links world true).isOk = true ↔
    (auditDocLinks sc links world true).diagnostics = [] := by
  simp only [auditDocLinks, Bool.true_and, Bool.not_not, List.isEmpty_iff]

/-- Without `--strict-links`, `auditDocLinks` always returns `isOk = true`. -/
theorem audit_non_strict_always_ok (sc : Scope) (links : List DocLinkOccurrence)
    (world : SiblingWorld) :
    (auditDocLinks sc links world false).isOk = true := by
  simp [auditDocLinks]

/-! ============================================================================
    Part 3: Lexical Shadowing Precedence (`parameter > local item > imported symbol`)
    ============================================================================ -/

/-- **Shadowing Theorem 1 (`parameter > local item` and `parameter > imported symbol`)**:
    When the owning declaration binds `lk.target` in its local scope (parameter/field/item-atom),
    `resolveEntry` ALWAYS resolves to that parameter/local binding regardless of any module-level
    symbol in `sc.syms` or any imports in `sc.imps` or sibling workspace `world`. -/
theorem param_shadows_local_and_import (sc : Scope) (lk : DocLinkOccurrence)
    (world : SiblingWorld) (d : Decl) (sParam : Sym)
    (hOwn : findOwnerDecl sc.decls lk.kind lk.docBlockEndLine = some d)
    (hParam : lookupMap d.locals lk.target = some sParam) :
    resolveEntry sc lk world = some sParam := by
  simp [resolveEntry, hOwn, hParam]

/-- **Shadowing Theorem 2 (`local item > imported symbol`)**:
    When no owning declaration binds `lk.target` (either no owner, or `lk.target` is not in
    `d.locals`), any module-level declaration `sLocal` in `sc.syms` ALWAYS shadows all imports
    in `sc.imps` (selective, qualified, or module-alias) regardless of `world`. -/
theorem local_item_shadows_import (sc : Scope) (lk : DocLinkOccurrence)
    (world : SiblingWorld) (sLocal : Sym)
    (hNoParam : (match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
                 | none => none
                 | some d => lookupMap d.locals lk.target) = none)
    (hLocal : lookupMap sc.syms lk.target = some sLocal) :
    resolveEntry sc lk world = some sLocal := by
  simp [resolveEntry, hNoParam, hLocal]

/-- **Module-Doc Scope Isolation Theorem**:
    For `#moduleDoc` (`//!`), Tier 1 (parameters) is bypassed: resolution goes directly to
    module-local items (`sc.syms`), and only if absent there, to imports (`sc.imps`). -/
theorem moduleDoc_skips_param_uses_local (sc : Scope) (lk : DocLinkOccurrence)
    (world : SiblingWorld) (sLocal : Sym)
    (hMod : lk.kind = .moduleDoc)
    (hLocal : lookupMap sc.syms lk.target = some sLocal) :
    resolveEntry sc lk world = some sLocal := by
  simp [resolveEntry, hMod, findOwnerDecl, hLocal]

/-- **Shadowing Theorem 3 (`selective import > unit module alias`)**:
    When neither Tier 1 nor Tier 2 binds unqualified `lk.target`, a selective import
    (`import a.b.{x}`) strictly shadows a unit/module alias (`import a.b as x`). -/
theorem selective_import_shadows_unit_alias (sc : Scope) (lk : DocLinkOccurrence)
    (world : SiblingWorld) (imSel : Imp)
    (hNoParam : (match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
                 | none => none
                 | some d => lookupMap d.locals lk.target) = none)
    (hNoLocal : lookupMap sc.syms lk.target = none)
    (hNoDot : splitLastDot lk.target = none)
    (hSel : findImp sc.imps true lk.target = some imSel) :
    resolveEntry sc lk world = resolveImp sc.uri imSel lk.target world := by
  simp [resolveEntry, hNoParam, hNoLocal, hNoDot, hSel]

/-- **Unit Module Alias Fallback Theorem**:
    When neither Tier 1, Tier 2, nor any selective import matches unqualified `lk.target`,
    a matching unit/module alias resolves to a `.moduleAlias` symbol. -/
theorem unit_alias_fallback_when_unshadowed (sc : Scope) (lk : DocLinkOccurrence)
    (world : SiblingWorld) (imUnit : Imp)
    (hNoParam : (match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
                 | none => none
                 | some d => lookupMap d.locals lk.target) = none)
    (hNoLocal : lookupMap sc.syms lk.target = none)
    (hNoDot : splitLastDot lk.target = none)
    (hNoSel : findImp sc.imps true lk.target = none)
    (hUnit : findImp sc.imps false lk.target = some imUnit) :
    resolveEntry sc lk world = some (mkModuleAliasSym lk.target imUnit) := by
  simp [resolveEntry, hNoParam, hNoLocal, hNoDot, hNoSel, hUnit]

/-- **Qualified Import Resolution Theorem**:
    When neither Tier 1 nor Tier 2 binds dotted `lk.target = qual ++ "." ++ mem`,
    resolution delegates to unit import `qual` via `resolveImp`. -/
theorem qualified_import_resolves_when_unshadowed (sc : Scope) (lk : DocLinkOccurrence)
    (world : SiblingWorld) (qual mem : String) (imUnit : Imp)
    (hNoParam : (match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
                 | none => none
                 | some d => lookupMap d.locals lk.target) = none)
    (hNoLocal : lookupMap sc.syms lk.target = none)
    (hDot : splitLastDot lk.target = some (qual, mem))
    (hUnit : findImp sc.imps false qual = some imUnit) :
    resolveEntry sc lk world = resolveImp sc.uri imUnit mem world := by
  simp [resolveEntry, hNoParam, hNoLocal, hDot, hUnit]

/-- **Cross-File `local` Encapsulation Soundness**:
    A `local` (`isLoc = true`) declaration in an open sibling module is NEVER exposed
    by `resolveImp`. -/
theorem local_encapsulation_blocks_cross_file_import (curUri : String) (im : Imp)
    (nm : String) (world : SiblingWorld) (sibScope : Scope) (s : Sym)
    (hSib : findSibling curUri im.mpath world = some sibScope)
    (hLookup : lookupMap sibScope.syms nm = some s)
    (hPriv : s.isLoc = true) :
    resolveImp curUri im nm world = none := by
  simp [resolveImp, hSib, hLookup, hPriv]

/-- **Cross-File Exported Symbol Soundness**:
    An exported (`isLoc = false`) declaration in an open sibling module resolves to `some s`. -/
theorem exported_sibling_symbol_resolves (curUri : String) (im : Imp)
    (nm : String) (world : SiblingWorld) (sibScope : Scope) (s : Sym)
    (hSib : findSibling curUri im.mpath world = some sibScope)
    (hLookup : lookupMap sibScope.syms nm = some s)
    (hPub : s.isLoc = false) :
    resolveImp curUri im nm world = some s := by
  simp [resolveImp, hSib, hLookup, hPub]

/-- Computes the active `ResolveTier` chosen by `resolveEntry`. -/
def activeTier (sc : Scope) (lk : DocLinkOccurrence) : ResolveTier :=
  let ownerLocal : Option Sym :=
    match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
    | none => none
    | some d => lookupMap d.locals lk.target
  match ownerLocal with
  | some _ => .paramLocal
  | none =>
      match lookupMap sc.syms lk.target with
      | some _ => .moduleItem
      | none =>
          match splitLastDot lk.target with
          | some (qual, _) =>
              match findImp sc.imps false qual with
              | some _ => .qualifiedImport
              | none => .unresolved
          | none =>
              match findImp sc.imps true lk.target with
              | some _ => .selectiveImport
              | none =>
                  match findImp sc.imps false lk.target with
                  | some _ => .unitModuleAlias
                  | none => .unresolved

/-- Predicate asserting that tier `t` has an applicable candidate for `(sc, lk)`. -/
def tierApplicable (sc : Scope) (lk : DocLinkOccurrence) : ResolveTier → Prop
  | .paramLocal =>
      ∃ d s, findOwnerDecl sc.decls lk.kind lk.docBlockEndLine = some d ∧
             lookupMap d.locals lk.target = some s
  | .moduleItem =>
      ∃ s, lookupMap sc.syms lk.target = some s
  | .qualifiedImport =>
      ∃ qual mem im, splitLastDot lk.target = some (qual, mem) ∧
                     findImp sc.imps false qual = some im
  | .selectiveImport =>
      splitLastDot lk.target = none ∧ ∃ im, findImp sc.imps true lk.target = some im
  | .unitModuleAlias =>
      splitLastDot lk.target = none ∧ ∃ im, findImp sc.imps false lk.target = some im
  | .unresolved => True

/-- **Global Precedence Minimality Theorem (`parameter > local item > imported symbol`)**:
    For EVERY applicable tier `t`, the tier selected by `activeTier sc lk` has rank
    `≤ tierRank t`. Thus parameter (`0`) strictly beats local item (`1`), which strictly
    beats imports (`2` / `3`), which strictly beats unresolved (`4`). -/
theorem precedence_strict_order (sc : Scope) (lk : DocLinkOccurrence) (t : ResolveTier)
    (hApp : tierApplicable sc lk t) :
    tierRank (activeTier sc lk) ≤ tierRank t := by
  have hOwner : ∀ (d : Decl) (s : Sym),
      findOwnerDecl sc.decls lk.kind lk.docBlockEndLine = some d →
      lookupMap d.locals lk.target = some s →
      activeTier sc lk = .paramLocal := by
    intro d s hOwn hLoc; simp [activeTier, hOwn, hLoc]
  by_cases hT1 : ∃ d s, findOwnerDecl sc.decls lk.kind lk.docBlockEndLine = some d ∧
                        lookupMap d.locals lk.target = some s
  · rcases hT1 with ⟨d, s, hOwn, hLoc⟩
    rw [hOwner d s hOwn hLoc]
    cases t <;> simp [tierRank]
  · have hNoT1 : (match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
                  | none => none
                  | some d => lookupMap d.locals lk.target) = none := by
      cases hOwn : findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
      | none => rfl
      | some d =>
          cases hLoc : lookupMap d.locals lk.target with
          | none => exact hLoc
          | some s => exact absurd ⟨d, s, hOwn, hLoc⟩ hT1
    cases hSym : lookupMap sc.syms lk.target with
    | some s =>
        have hAct : activeTier sc lk = .moduleItem := by
          simp [activeTier, hNoT1, hSym]
        rw [hAct]
        cases t with
        | paramLocal => exact absurd hApp hT1
        | moduleItem => simp [tierRank]
        | qualifiedImport => simp [tierRank]
        | selectiveImport => simp [tierRank]
        | unitModuleAlias => simp [tierRank]
        | unresolved => simp [tierRank]
    | none =>
        cases hDot : splitLastDot lk.target with
        | some qm =>
            rcases qm with ⟨qual, mem⟩
            cases hImp : findImp sc.imps false qual with
            | some im =>
                have hAct : activeTier sc lk = .qualifiedImport := by
                  simp [activeTier, hNoT1, hSym, hDot, hImp]
                rw [hAct]
                cases t with
                | paramLocal => exact absurd hApp hT1
                | moduleItem => rcases hApp with ⟨s', hS⟩; rw [hSym] at hS; contradiction
                | qualifiedImport => simp [tierRank]
                | selectiveImport => simp [tierRank]
                | unitModuleAlias => simp [tierRank]
                | unresolved => simp [tierRank]
            | none =>
                have hAct : activeTier sc lk = .unresolved := by
                  simp [activeTier, hNoT1, hSym, hDot, hImp]
                rw [hAct]
                cases t with
                | paramLocal => exact absurd hApp hT1
                | moduleItem => rcases hApp with ⟨s', hS⟩; rw [hSym] at hS; contradiction
                | qualifiedImport =>
                    rcases hApp with ⟨q', m', im', hDot', hImp'⟩
                    rw [hDot] at hDot'
                    injection hDot' with hPair
                    have hq : qual = q' := congrArg Prod.fst hPair
                    subst hq; rw [hImp] at hImp'; contradiction
                | selectiveImport => rcases hApp with ⟨hNoDot, _⟩; rw [hDot] at hNoDot; contradiction
                | unitModuleAlias => rcases hApp with ⟨hNoDot, _⟩; rw [hDot] at hNoDot; contradiction
                | unresolved => simp [tierRank]
        | none =>
            cases hSel : findImp sc.imps true lk.target with
            | some im =>
                have hAct : activeTier sc lk = .selectiveImport := by
                  simp [activeTier, hNoT1, hSym, hDot, hSel]
                rw [hAct]
                cases t with
                | paramLocal => exact absurd hApp hT1
                | moduleItem => rcases hApp with ⟨s', hS⟩; rw [hSym] at hS; contradiction
                | qualifiedImport => simp [tierRank]
                | selectiveImport => simp [tierRank]
                | unitModuleAlias => simp [tierRank]
                | unresolved => simp [tierRank]
            | none =>
                cases hUnit : findImp sc.imps false lk.target with
                | some im =>
                    have hAct : activeTier sc lk = .unitModuleAlias := by
                      simp [activeTier, hNoT1, hSym, hDot, hSel, hUnit]
                    rw [hAct]
                    cases t with
                    | paramLocal => exact absurd hApp hT1
                    | moduleItem => rcases hApp with ⟨s', hS⟩; rw [hSym] at hS; contradiction
                    | qualifiedImport =>
                        rcases hApp with ⟨q', m', im', hDot', _⟩; rw [hDot] at hDot'; contradiction
                    | selectiveImport =>
                        rcases hApp with ⟨_, im', hSel'⟩; rw [hSel] at hSel'; contradiction
                    | unitModuleAlias => simp [tierRank]
                    | unresolved => simp [tierRank]
                | none =>
                    have hAct : activeTier sc lk = .unresolved := by
                      simp [activeTier, hNoT1, hSym, hDot, hSel, hUnit]
                    rw [hAct]
                    cases t with
                    | paramLocal => exact absurd hApp hT1
                    | moduleItem => rcases hApp with ⟨s', hS⟩; rw [hSym] at hS; contradiction
                    | qualifiedImport =>
                        rcases hApp with ⟨q', m', im', hDot', _⟩; rw [hDot] at hDot'; contradiction
                    | selectiveImport =>
                        rcases hApp with ⟨_, im', hSel'⟩; rw [hSel] at hSel'; contradiction
                    | unitModuleAlias =>
                        rcases hApp with ⟨_, im', hUnit'⟩; rw [hUnit] at hUnit'; contradiction
                    | unresolved => simp [tierRank]

/-! ============================================================================
    Part 4: Scanner Operational Semantics & Code-Fence / External-MD Exclusion
    ============================================================================ -/

/-- ASCII identifier start (`A-Z`, `a-z`, `_`, `doc_links_parse.zed:74-76`). -/
def isIdentStart (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '_'

/-- ASCII identifier continuation (`A-Z`, `a-z`, `0-9`, `_`, `doc_links_parse.zed:79`). -/
def isIdentCont (c : Char) : Bool :=
  isIdentStart c || ('0' ≤ c && c ≤ '9')

/-- Validates dotted identifier path segments (`doc_links_parse.zed:139-160`). -/
def isValidDottedPath (segStart : Bool) : List Char → Bool
  | [] => !segStart
  | c :: cs =>
      if c == '.' then
        if segStart then false else isValidDottedPath true cs
      else if segStart then
        if isIdentStart c then isValidDottedPath false cs else false
      else if isIdentCont c then
        isValidDottedPath false cs
      else false

/-- Validates whether `cs` is a legal ZedDoc intra-doc target (`ident`, `a.b.c`, or `#atom`,
    `is_valid_doc_link_target` in `doc_links_parse.zed:123-162`). -/
def isValidDocLinkTarget : List Char → Bool
  | [] => false
  | '#' :: c1 :: cs => isIdentStart c1 && cs.all isIdentCont
  | ['#'] => false
  | cs => isValidDottedPath true cs

/-- Drops leading ASCII horizontal whitespace (`' '`, `'\t'`). -/
def dropLeadingWs : List Char → List Char
  | ' ' :: cs => dropLeadingWs cs
  | '\t' :: cs => dropLeadingWs cs
  | cs => cs

/-- Classifies a source line into `///` (`itemDoc`), `//!` (`moduleDoc`), or non-doc (`none`),
    returning the remaining doc-body characters (`classify_doc_line`, `doc_links_parse.zed:167-180`).
    Note: `////` is explicitly excluded as a non-doc comment! -/
def classifyDocLine (line : List Char) : Option (DocCommentKind × List Char) :=
  match dropLeadingWs line with
  | '/' :: '/' :: '/' :: '/' :: _ => none
  | '/' :: '/' :: '/' :: rest => some (.itemDoc, rest)
  | '/' :: '/' :: '!' :: rest => some (.moduleDoc, rest)
  | _ => none

/-- Returns `true` when trimmed doc body opens or closes a fenced code block
    (triple backtick or triple tilde, `is_fence_toggle` in `doc_links_parse.zed:183-186`). -/
def isFenceToggle (body : List Char) : Bool :=
  match dropLeadingWs body with
  | '`' :: '`' :: '`' :: _ => true
  | '~' :: '~' :: '~' :: _ => true
  | _ => false

/-- Counts and strips a leading run of backticks. -/
def takeBackticks : List Char → Nat × List Char
  | '`' :: cs =>
      let (n, rest) := takeBackticks cs
      (n + 1, rest)
  | cs => (0, cs)

/-- Length-bound lemma for `takeBackticks`. -/
theorem takeBackticks_le : ∀ cs : List Char, (takeBackticks cs).2.length ≤ cs.length
  | [] => Nat.le_refl 0
  | c :: cs => by
      by_cases hc : c = '`'
      · subst hc
        simp only [takeBackticks, List.length_cons]
        have h := takeBackticks_le cs
        omega
      · simp [takeBackticks, hc]

/-- Structurally recursive inline code-span skipper (`skip_code_span`, `doc_links_parse.zed:190-218`).
    Fuel-indexed so kernel reduction (`decide`) is strictly structural and linear-time. -/
def skipCodeSpanBodyAux : Nat → Nat → List Char → List Char
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, width, c :: cs =>
      if c == '`' then
        let (k, rest) := takeBackticks cs
        if k + 1 == width then rest
        else skipCodeSpanBodyAux fuel width rest
      else
        skipCodeSpanBodyAux fuel width cs

/-- Top-level `skipCodeSpanBody` supplied with exact sufficient fuel `cs.length`. -/
def skipCodeSpanBody (width : Nat) (cs : List Char) : List Char :=
  skipCodeSpanBodyAux cs.length width cs

/-- Length-bound lemma for `skipCodeSpanBodyAux`. -/
theorem skipCodeSpanBodyAux_le : ∀ (fuel width : Nat) (cs : List Char),
    (skipCodeSpanBodyAux fuel width cs).length ≤ cs.length
  | 0, _, _ => Nat.zero_le _
  | _ + 1, _, [] => Nat.le_refl 0
  | fuel + 1, width, c :: cs => by
      simp only [skipCodeSpanBodyAux]
      split
      · rename_i hBt
        have hTk := takeBackticks_le cs
        split
        · simp only [List.length_cons]; omega
        · have ih := skipCodeSpanBodyAux_le fuel width (takeBackticks cs).2
          simp only [List.length_cons]; omega
      · have ih := skipCodeSpanBodyAux_le fuel width cs
        simp only [List.length_cons]; omega

theorem skipCodeSpanBody_le (width : Nat) (cs : List Char) :
    (skipCodeSpanBody width cs).length ≤ cs.length :=
  skipCodeSpanBodyAux_le cs.length width cs

/-- Fuel-irrelevance for `skipCodeSpanBodyAux`: any `fuel ≥ cs.length` yields the same result. -/
theorem skipCodeSpanBodyAux_fuel_irrel : ∀ (f1 f2 width : Nat) (cs : List Char),
    cs.length ≤ f1 → cs.length ≤ f2 →
    skipCodeSpanBodyAux f1 width cs = skipCodeSpanBodyAux f2 width cs
  | 0, f2, _, [], _, _ => by cases f2 <;> rfl
  | 0, _, _, _ :: _, h1, _ => by simp at h1
  | _ + 1, 0, _, [], _, _ => rfl
  | _ + 1, 0, _, _ :: _, _, h2 => by simp at h2
  | _ + 1, _ + 1, _, [], _, _ => rfl
  | f1 + 1, f2 + 1, width, c :: cs, h1, h2 => by
      simp only [List.length_cons] at h1 h2
      simp only [skipCodeSpanBodyAux]
      split
      · split
        · rfl
        · have hTk := takeBackticks_le cs
          exact skipCodeSpanBodyAux_fuel_irrel f1 f2 width (takeBackticks cs).2
            (by omega) (by omega)
      · exact skipCodeSpanBodyAux_fuel_irrel f1 f2 width cs (by omega) (by omega)

/-- Skips characters up to and including the first occurrence of `closeChar`
    (`skip_until_byte` in `doc_links_parse.zed:221-231`). -/
def skipUntilChar (closeChar : Char) : List Char → List Char
  | [] => []
  | c :: cs => if c == closeChar then cs else skipUntilChar closeChar cs

/-- Length-bound lemma for `skipUntilChar`. -/
theorem skipUntilChar_le (closeChar : Char) : ∀ cs : List Char,
    (skipUntilChar closeChar cs).length ≤ cs.length
  | [] => Nat.le_refl 0
  | c :: cs => by
      simp only [skipUntilChar, List.length_cons]
      split
      · omega
      · have h := skipUntilChar_le closeChar cs
        omega

/-- Finds the closing `']'` of a candidate `[...]` link, aborting on `'['` or `` '`' ``
    (`doc_links_parse.zed:253-265`). Returns `some (innerChars, afterBracket)`. -/
def splitCloseBracket : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
      if c == ']' then some ([], cs)
      else if c == '[' || c == '`' then none
      else
        match splitCloseBracket cs with
        | none => none
        | some (inner, rest) => some (c :: inner, rest)

/-- Strict length-decrease lemma for `splitCloseBracket`. -/
theorem splitCloseBracket_lt : ∀ (cs inner rest : List Char),
    splitCloseBracket cs = some (inner, rest) → rest.length < cs.length
  | [], _, _, h => by simp [splitCloseBracket] at h
  | c :: cs, inner, rest, h => by
      simp only [splitCloseBracket] at h
      split at h
      · injection h with hPair
        have hEq : cs = rest := congrArg Prod.snd hPair
        subst hEq; simp only [List.length_cons]; omega
      · split at h
        · contradiction
        · cases hSub : splitCloseBracket cs with
          | none => simp [hSub] at h
          | some p =>
              simp [hSub] at h
              rcases h with ⟨_, hEq⟩
              subst hEq
              have hlt := splitCloseBracket_lt cs p.1 p.2 hSub
              simp only [List.length_cons]; omega

/-- Structurally recursive single-line doc-comment link scanner
    (`scan_doc_line_links` in `doc_links_parse.zed:234-298`).
    Excludes:
    - inline code spans `` `...` `` (arbitrary backtick width)
    - backslash escapes `\[`
    - external Markdown links `[text](url)` (skipping past `)`)
    - reference Markdown links `[text][ref]` (skipping past `]`)
    - reference link definitions `[ref]: url`
    - invalid targets failing `isValidDocLinkTarget`. -/
def scanLineCharsAux : Nat → List Char → List String
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, c :: cs =>
      if c == '`' then
        let (k, rest) := takeBackticks cs
        scanLineCharsAux fuel (skipCodeSpanBody (k + 1) rest)
      else if c == '\\' then
        match cs with
        | [] => []
        | _ :: rest => scanLineCharsAux fuel rest
      else if c == '[' then
        match splitCloseBracket cs with
        | none => scanLineCharsAux fuel cs
        | some (inner, after) =>
            match after with
            | '(' :: afterParen =>
                -- External Markdown link `[text](url)`: excluded, skip past `)`
                scanLineCharsAux fuel (skipUntilChar ')' afterParen)
            | '[' :: afterBrack =>
                -- Reference Markdown link `[text][ref]`: excluded, skip past `]`
                scanLineCharsAux fuel (skipUntilChar ']' afterBrack)
            | ':' :: rest =>
                -- Markdown reference definition `[ref]: url`: excluded
                scanLineCharsAux fuel (':' :: rest)
            | rest =>
                if isValidDocLinkTarget inner then
                  String.ofList inner :: scanLineCharsAux fuel rest
                else
                  scanLineCharsAux fuel rest
      else
        scanLineCharsAux fuel cs

/-- Top-level single-line scanner supplied with exact sufficient fuel `cs.length`. -/
def scanLineChars (cs : List Char) : List String :=
  scanLineCharsAux cs.length cs

/-- Fuel-irrelevance for `scanLineCharsAux`: any `fuel ≥ cs.length` yields the exact same links! -/
theorem scanLineCharsAux_fuel_irrel : ∀ (f1 f2 : Nat) (cs : List Char),
    cs.length ≤ f1 → cs.length ≤ f2 →
    scanLineCharsAux f1 cs = scanLineCharsAux f2 cs
  | 0, f2, [], _, _ => by cases f2 <;> rfl
  | 0, _, _ :: _, h1, _ => by simp at h1
  | _ + 1, 0, [], _, _ => rfl
  | _ + 1, 0, _ :: _, _, h2 => by simp at h2
  | _ + 1, _ + 1, [], _, _ => rfl
  | f1 + 1, f2 + 1, c :: cs, h1, h2 => by
      simp only [List.length_cons] at h1 h2
      simp only [scanLineCharsAux]
      split
      · have h1' := skipCodeSpanBody_le ((takeBackticks cs).1 + 1) (takeBackticks cs).2
        have h2' := takeBackticks_le cs
        exact scanLineCharsAux_fuel_irrel f1 f2 _ (by omega) (by omega)
      · split
        · cases cs with
          | nil => rfl
          | cons _ rest =>
              simp only [List.length_cons] at h1 h2
              exact scanLineCharsAux_fuel_irrel f1 f2 rest (by omega) (by omega)
        · split
          · cases hSplit : splitCloseBracket cs with
            | none =>
                exact scanLineCharsAux_fuel_irrel f1 f2 cs (by omega) (by omega)
            | some p =>
                rcases p with ⟨inner, after⟩
                have hlt := splitCloseBracket_lt cs inner after hSplit
                simp only []
                cases after with
                | nil =>
                    simp only []
                    split
                    · congr 1
                      exact scanLineCharsAux_fuel_irrel f1 f2 [] (by omega) (by omega)
                    · exact scanLineCharsAux_fuel_irrel f1 f2 [] (by omega) (by omega)
                | cons a as =>
                    by_cases ha1 : a = '('
                    · subst ha1
                      have hSkip := skipUntilChar_le ')' as
                      simp only [List.length_cons] at hlt
                      exact scanLineCharsAux_fuel_irrel f1 f2 _ (by omega) (by omega)
                    · by_cases ha2 : a = '['
                      · subst ha2
                        have hSkip := skipUntilChar_le ']' as
                        simp only [List.length_cons] at hlt
                        exact scanLineCharsAux_fuel_irrel f1 f2 _ (by omega) (by omega)
                      · by_cases ha3 : a = ':'
                        · subst ha3
                          exact scanLineCharsAux_fuel_irrel f1 f2 (':' :: as) (by omega) (by omega)
                        · have hMatch :
                            (match a :: as with
                             | '(' :: afterParen => scanLineCharsAux f1 (skipUntilChar ')' afterParen)
                             | '[' :: afterBrack => scanLineCharsAux f1 (skipUntilChar ']' afterBrack)
                             | ':' :: rest => scanLineCharsAux f1 (':' :: rest)
                             | rest =>
                                 if isValidDocLinkTarget inner then
                                   String.ofList inner :: scanLineCharsAux f1 rest
                                 else scanLineCharsAux f1 rest) =
                            (if isValidDocLinkTarget inner then
                               String.ofList inner :: scanLineCharsAux f1 (a :: as)
                             else scanLineCharsAux f1 (a :: as)) := by
                              cases a <;> simp_all
                          have hMatch2 :
                            (match a :: as with
                             | '(' :: afterParen => scanLineCharsAux f2 (skipUntilChar ')' afterParen)
                             | '[' :: afterBrack => scanLineCharsAux f2 (skipUntilChar ']' afterBrack)
                             | ':' :: rest => scanLineCharsAux f2 (':' :: rest)
                             | rest =>
                                 if isValidDocLinkTarget inner then
                                   String.ofList inner :: scanLineCharsAux f2 rest
                                 else scanLineCharsAux f2 rest) =
                            (if isValidDocLinkTarget inner then
                               String.ofList inner :: scanLineCharsAux f2 (a :: as)
                             else scanLineCharsAux f2 (a :: as)) := by
                              cases a <;> simp_all
                          rw [hMatch, hMatch2]
                          have hSub := scanLineCharsAux_fuel_irrel f1 f2 (a :: as) (by omega) (by omega)
                          rw [hSub]
          · exact scanLineCharsAux_fuel_irrel f1 f2 cs (by omega) (by omega)

/-- Convenience corollary: `scanLineCharsAux fuel cs = scanLineChars cs` whenever `cs.length ≤ fuel`. -/
theorem scanLineCharsAux_eq_scanLineChars (fuel : Nat) (cs : List Char) (h : cs.length ≤ fuel) :
    scanLineCharsAux fuel cs = scanLineChars cs :=
  scanLineCharsAux_fuel_irrel fuel cs.length cs h (Nat.le_refl _)

/-- A scanned link record with its line number and doc-comment kind. -/
structure ScannedLink where
  line : Nat
  kind : DocCommentKind
  target : String
  deriving DecidableEq, Repr

/-- Multi-line doc-comment scanner maintaining `inFence : Bool`
    (`scan_doc_links` in `doc_links_parse.zed:326-353`).
    Returns `(finalInFence, emittedLinks)`. -/
def scanDocLinesAux (inFence : Bool) (lineIdx : Nat) :
    List (List Char) → Bool × List ScannedLink
  | [] => (inFence, [])
  | ln :: rest =>
      match classifyDocLine ln with
      | none =>
          -- Non-doc line resets fence state and emits no links
          scanDocLinesAux false (lineIdx + 1) rest
      | some (kind, body) =>
          if isFenceToggle body then
            -- Opening or closing fence line toggles `inFence` and emits no links
            scanDocLinesAux (!inFence) (lineIdx + 1) rest
          else if inFence then
            -- Inside a fenced code block: emit zero links, keep `inFence = true`
            scanDocLinesAux true (lineIdx + 1) rest
          else
            let found := (scanLineChars body).map (fun t => ⟨lineIdx, kind, t⟩)
            let (finFence, tailLinks) := scanDocLinesAux false (lineIdx + 1) rest
            (finFence, found ++ tailLinks)

/-- Top-level multi-line scanner entry point starting at `inFence = false`, `lineIdx = 0`. -/
def scanDocLines (lines : List (List Char)) : List ScannedLink :=
  (scanDocLinesAux false 0 lines).2

/-! ### Scanner Determinism & Exclusion Soundness Theorems -/

/-- Scanner Determinism Theorem. -/
theorem scanDocLines_deterministic (l1 l2 : List (List Char)) (h : l1 = l2) :
    scanDocLines l1 = scanDocLines l2 := by
  subst h; rfl

/-- Non-doc lines (regular code or `////` comments) emit zero links and reset `inFence` to `false`. -/
theorem non_doc_line_resets_fence (inFence : Bool) (lineIdx : Nat) (ln : List Char)
    (rest : List (List Char)) (hNonDoc : classifyDocLine ln = none) :
    scanDocLinesAux inFence lineIdx (ln :: rest) = scanDocLinesAux false (lineIdx + 1) rest := by
  simp [scanDocLinesAux, hNonDoc]

/-- `////` comments are never classified as doc comments (`doc_links_parse.zed:175`). -/
theorem four_slash_not_doc_line (rest : List Char) :
    classifyDocLine ('/' :: '/' :: '/' :: '/' :: rest) = none := by
  simp [classifyDocLine, dropLeadingWs]

/-- Any fence toggle line (triple backtick or triple tilde) emits zero links and flips `inFence`. -/
theorem fence_toggle_line_emits_no_links (inFence : Bool) (lineIdx : Nat)
    (ln : List Char) (rest : List (List Char)) (kind : DocCommentKind) (body : List Char)
    (hDoc : classifyDocLine ln = some (kind, body))
    (hFence : isFenceToggle body = true) :
    scanDocLinesAux inFence lineIdx (ln :: rest) = scanDocLinesAux (!inFence) (lineIdx + 1) rest := by
  simp [scanDocLinesAux, hDoc, hFence]

/-- Helper: while `inFence = true`, any sequence of doc lines containing no fence toggles
    emits ZERO links and keeps `inFence = true`. -/
theorem in_fence_body_emits_no_links :
    ∀ (bodyLines : List (List Char)) (lineIdx : Nat) (tail : List (List Char)),
      (∀ ln ∈ bodyLines, ∃ kind body, classifyDocLine ln = some (kind, body) ∧
                                       isFenceToggle body = false) →
      scanDocLinesAux true lineIdx (bodyLines ++ tail) =
      scanDocLinesAux true (lineIdx + bodyLines.length) tail
  | [], lineIdx, tail, _ => by simp
  | ln :: rest, lineIdx, tail, hAll => by
      have hHead := hAll ln (List.mem_cons_self ..)
      rcases hHead with ⟨kind, body, hDoc, hNoToggle⟩
      simp only [List.cons_append, scanDocLinesAux, hDoc, hNoToggle, Bool.false_eq_true, ↓reduceIte,
                 List.length_cons]
      have hTail := in_fence_body_emits_no_links rest (lineIdx + 1) tail (fun x hx =>
        hAll x (List.mem_cons_of_mem ln hx))
      rw [hTail]
      have hArith : lineIdx + 1 + rest.length = lineIdx + (rest.length + 1) := by omega
      rw [hArith]

/-- **Code-Fence Exclusion Soundness Theorem**:
    For ANY opening fence doc line `openLn`, ANY sequence of fenced body doc lines `bodyLines`
    (containing arbitrary `[symbol]` / `[param]` text without closing fences), and ANY closing
    fence doc line `closeLn`, scanning `openLn :: (bodyLines ++ closeLn :: tail)` from
    `inFence = false` emits ZERO links from the entire fenced block and resumes scanning `tail`
    at `inFence = false`. -/
theorem fenced_block_exclusion_sound (lineIdx : Nat)
    (openLn closeLn : List Char) (bodyLines tail : List (List Char))
    (kOpen kClose : DocCommentKind) (bOpen bClose : List Char)
    (hOpenDoc : classifyDocLine openLn = some (kOpen, bOpen))
    (hOpenFence : isFenceToggle bOpen = true)
    (hBody : ∀ ln ∈ bodyLines, ∃ kind body, classifyDocLine ln = some (kind, body) ∧
                                            isFenceToggle body = false)
    (hCloseDoc : classifyDocLine closeLn = some (kClose, bClose))
    (hCloseFence : isFenceToggle bClose = true) :
    scanDocLinesAux false lineIdx (openLn :: (bodyLines ++ closeLn :: tail)) =
    scanDocLinesAux false (lineIdx + bodyLines.length + 2) tail := by
  rw [fence_toggle_line_emits_no_links false lineIdx openLn _ kOpen bOpen hOpenDoc hOpenFence]
  simp only [Bool.not_false]
  rw [in_fence_body_emits_no_links bodyLines (lineIdx + 1) (closeLn :: tail) hBody]
  rw [fence_toggle_line_emits_no_links true (lineIdx + 1 + bodyLines.length) closeLn tail
      kClose bClose hCloseDoc hCloseFence]
  simp only [Bool.not_true]
  have hArith : lineIdx + 1 + bodyLines.length + 1 = lineIdx + bodyLines.length + 2 := by omega
  rw [hArith]

/-- Helper: `splitCloseBracket` on `inner ++ (']' :: after)` returns `some (inner, after)`
    whenever `inner` contains no `']'`, `'['`, or `` '`' ``. -/
theorem splitCloseBracket_append :
    ∀ (inner after : List Char),
      (∀ c ∈ inner, c ≠ ']' ∧ c ≠ '[' ∧ c ≠ '`') →
      splitCloseBracket (inner ++ (']' :: after)) = some (inner, after)
  | [], after, _ => by simp [splitCloseBracket]
  | c :: cs, after, hClean => by
      have hc := hClean c (List.mem_cons_self ..)
      have hRest := splitCloseBracket_append cs after (fun x hx =>
        hClean x (List.mem_cons_of_mem c hx))
      rcases hc with ⟨h1, h2, h3⟩
      have hb1 : (c == ']') = false := beq_false_of_ne h1
      have hb2 : (c == '[') = false := beq_false_of_ne h2
      have hb3 : (c == '`') = false := beq_false_of_ne h3
      simp only [List.cons_append, splitCloseBracket, hb1, hb2, hb3, Bool.or_false,
                 Bool.false_eq_true, ↓reduceIte, hRest]

/-- Helper: `skipUntilChar ch (mid ++ (ch :: rest)) = rest` whenever `ch ∉ mid`. -/
theorem skipUntilChar_append (ch : Char) :
    ∀ (mid rest : List Char),
      (∀ c ∈ mid, c ≠ ch) →
      skipUntilChar ch (mid ++ (ch :: rest)) = rest
  | [], rest, _ => by simp [skipUntilChar]
  | c :: cs, rest, hClean => by
      have hc : c ≠ ch := hClean c (List.mem_cons_self ..)
      have hEq : (c == ch) = false := beq_false_of_ne hc
      simp only [List.cons_append, skipUntilChar, hEq, Bool.false_eq_true, ↓reduceIte]
      exact skipUntilChar_append ch cs rest (fun x hx => hClean x (List.mem_cons_of_mem c hx))

/-- **External Markdown Link Exclusion Soundness (`[text](url)`)**:
    For ANY bracket label `text` (free of `]`, `[`, `` ` ``) and ANY URL `url` (free of `)`),
    scanning `"[text](url)" ++ rest` completely skips `[text](url)` and emits the exact same
    links as `scanLineChars rest`. -/
theorem external_md_link_exclusion_sound (text url rest : List Char)
    (hText : ∀ c ∈ text, c ≠ ']' ∧ c ≠ '[' ∧ c ≠ '`')
    (hUrl : ∀ c ∈ url, c ≠ ')') :
    scanLineChars ('[' :: (text ++ (']' :: '(' :: (url ++ (')' :: rest))))) =
    scanLineChars rest := by
  unfold scanLineChars
  simp only [List.length_cons, scanLineCharsAux, beq_self_eq_true, ↓reduceIte,
             show ('[' == '`') = false from rfl,
             show ('[' == '\\') = false from rfl,
             Bool.false_eq_true]
  rw [splitCloseBracket_append text ('(' :: (url ++ (')' :: rest))) hText]
  simp only []
  rw [skipUntilChar_append ')' url rest hUrl]
  exact scanLineCharsAux_eq_scanLineChars _ rest (by simp; omega)

/-- Corollary: a standalone external Markdown link `[text](url)` emits `[]`. -/
theorem external_md_link_emits_empty (text url : List Char)
    (hText : ∀ c ∈ text, c ≠ ']' ∧ c ≠ '[' ∧ c ≠ '`')
    (hUrl : ∀ c ∈ url, c ≠ ')') :
    scanLineChars ('[' :: (text ++ (']' :: '(' :: (url ++ [')'])))) = [] := by
  have h := external_md_link_exclusion_sound text url [] hText hUrl
  simpa [scanLineChars, scanLineCharsAux] using h

/-- **Reference Markdown Link Exclusion Soundness (`[text][ref]`)**:
    For ANY bracket label `text` (free of `]`, `[`, `` ` ``) and ANY ref `ref` (free of `]`),
    scanning `"[text][ref]" ++ rest` completely skips `[text][ref]` and emits the exact same
    links as `scanLineChars rest`. -/
theorem reference_md_link_exclusion_sound (text ref rest : List Char)
    (hText : ∀ c ∈ text, c ≠ ']' ∧ c ≠ '[' ∧ c ≠ '`')
    (hRef : ∀ c ∈ ref, c ≠ ']') :
    scanLineChars ('[' :: (text ++ (']' :: '[' :: (ref ++ (']' :: rest))))) =
    scanLineChars rest := by
  unfold scanLineChars
  simp only [List.length_cons, scanLineCharsAux, beq_self_eq_true, ↓reduceIte,
             show ('[' == '`') = false from rfl,
             show ('[' == '\\') = false from rfl,
             Bool.false_eq_true]
  rw [splitCloseBracket_append text ('[' :: (ref ++ (']' :: rest))) hText]
  simp only []
  rw [skipUntilChar_append ']' ref rest hRef]
  exact scanLineCharsAux_eq_scanLineChars _ rest (by simp; omega)

/-- **Reference Definition Exclusion Soundness (`[ref]: url`)**:
    For ANY label `ref` (free of `]`, `[`, `` ` ``), scanning `"[ref]:" ++ rest` never emits `ref`. -/
theorem ref_def_link_exclusion_sound (ref rest : List Char)
    (hRef : ∀ c ∈ ref, c ≠ ']' ∧ c ≠ '[' ∧ c ≠ '`') :
    scanLineChars ('[' :: (ref ++ (']' :: ':' :: rest))) = scanLineChars (':' :: rest) := by
  unfold scanLineChars
  simp only [List.length_cons, scanLineCharsAux, beq_self_eq_true, ↓reduceIte,
             show ('[' == '`') = false from rfl,
             show ('[' == '\\') = false from rfl,
             Bool.false_eq_true]
  rw [splitCloseBracket_append ref (':' :: rest) hRef]
  simp only []
  exact scanLineCharsAux_eq_scanLineChars _ (':' :: rest) (by simp; omega)

/-- Helper: `skipCodeSpanBodyAux fuel 1 (code ++ ('`' :: rest)) = rest` whenever
    `fuel ≥ (code ++ ('`' :: rest)).length`, `` '`' ∉ code ``, and `rest` does not start with `` '`' ``. -/
theorem skipCodeSpanBodyAux_single :
    ∀ (code rest : List Char) (fuel : Nat),
      (code ++ ('`' :: rest)).length ≤ fuel →
      (∀ c ∈ code, c ≠ '`') →
      (∀ cs, rest ≠ '`' :: cs) →
      skipCodeSpanBodyAux fuel 1 (code ++ ('`' :: rest)) = rest
  | [], rest, 0, hFuel, _, _ => by simp at hFuel
  | [], rest, fuel + 1, _, _, hNoBt => by
      cases rest with
      | nil => simp [skipCodeSpanBodyAux, takeBackticks]
      | cons r rs =>
          have hr : r ≠ '`' := fun h => hNoBt rs (by rw [h])
          have hTk : takeBackticks (r :: rs) = (0, r :: rs) := by
            unfold takeBackticks
            split
            · rename_i _ hEq; injection hEq with hC _; exact absurd hC hr
            · rfl
          simp [skipCodeSpanBodyAux, hTk]
  | c :: cs, rest, 0, hFuel, _, _ => by simp at hFuel
  | c :: cs, rest, fuel + 1, hFuel, hClean, hNoBt => by
      have hc : c ≠ '`' := hClean c (List.mem_cons_self ..)
      have hb : (c == '`') = false := beq_false_of_ne hc
      simp only [List.cons_append, List.length_cons] at hFuel ⊢
      simp only [skipCodeSpanBodyAux, hb, Bool.false_eq_true, ↓reduceIte]
      exact skipCodeSpanBodyAux_single cs rest fuel (by omega)
        (fun x hx => hClean x (List.mem_cons_of_mem c hx)) hNoBt

/-- **Inline Code Span Exclusion Soundness (`` `[sym]` ``)**:
    For ANY non-empty code content `c :: code` containing no backtick, and any `rest` not
    starting with a backtick, scanning `` "`" ++ (c :: code) ++ "`" ++ rest `` completely skips
    the inline code span and emits the exact same links as `scanLineChars rest`. -/
theorem inline_code_span_exclusion_sound (c : Char) (code rest : List Char)
    (hc : c ≠ '`')
    (hCode : ∀ x ∈ code, x ≠ '`')
    (hRest : ∀ cs, rest ≠ '`' :: cs) :
    scanLineChars ('`' :: (c :: code ++ ('`' :: rest))) = scanLineChars rest := by
  unfold scanLineChars
  have hTk : takeBackticks (c :: (code ++ ('`' :: rest))) = (0, c :: (code ++ ('`' :: rest))) := by
    simp [takeBackticks, hc]
  have hAll : ∀ x ∈ c :: code, x ≠ '`' := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hMem
    · exact hc
    · exact hCode x hMem
  simp only [List.cons_append, List.length_cons, scanLineCharsAux, beq_self_eq_true, ↓reduceIte,
             hTk, Nat.zero_add]
  have hSkip : skipCodeSpanBody 1 (c :: (code ++ ('`' :: rest))) = rest := by
    unfold skipCodeSpanBody
    exact skipCodeSpanBodyAux_single (c :: code) rest _ (Nat.le_refl _) hAll hRest
  rw [hSkip]
  exact scanLineCharsAux_eq_scanLineChars _ rest (by simp; omega)

/-- **Backslash Escape Exclusion Soundness (`\[...`)**:
    An escaped opening bracket `\[` is skipped without triggering link scanning. -/
theorem escaped_bracket_exclusion_sound (rest : List Char) :
    scanLineChars ('\\' :: '[' :: rest) = scanLineChars rest := by
  unfold scanLineChars
  simp only [List.length_cons, scanLineCharsAux, beq_self_eq_true, ↓reduceIte,
             show ('\\' == '`') = false from rfl, Bool.false_eq_true]
  exact scanLineCharsAux_eq_scanLineChars _ rest (by omega)

/-- **Target Validity Invariant (`scanLineCharsAux`)**: Every target emitted by `scanLineCharsAux`
    satisfies `isValidDocLinkTarget t.toList = true`. -/
theorem scanLineCharsAux_all_valid_targets : ∀ (fuel : Nat) (cs : List Char),
    ∀ t ∈ scanLineCharsAux fuel cs, isValidDocLinkTarget t.toList = true
  | 0, _, _, ht => by simp [scanLineCharsAux] at ht
  | _ + 1, [], _, ht => by simp [scanLineCharsAux] at ht
  | fuel + 1, c :: cs, t, ht => by
      simp only [scanLineCharsAux] at ht
      split at ht
      · exact scanLineCharsAux_all_valid_targets fuel _ t ht
      · split at ht
        · cases cs with
          | nil => simp at ht
          | cons _ rest => exact scanLineCharsAux_all_valid_targets fuel rest t ht
        · split at ht
          · cases hSplit : splitCloseBracket cs with
            | none =>
                simp [hSplit] at ht
                exact scanLineCharsAux_all_valid_targets fuel cs t ht
            | some p =>
                rcases p with ⟨inner, after⟩
                simp only [hSplit] at ht
                cases after with
                | nil =>
                    simp only [] at ht
                    split at ht
                    · rename_i hValid
                      rcases List.mem_cons.mp ht with rfl | hMem
                      · simpa [String.toList_ofList] using hValid
                      · exact scanLineCharsAux_all_valid_targets fuel [] t hMem
                    · exact scanLineCharsAux_all_valid_targets fuel [] t ht
                | cons a as =>
                    by_cases ha1 : a = '('
                    · subst ha1
                      exact scanLineCharsAux_all_valid_targets fuel _ t ht
                    · by_cases ha2 : a = '['
                      · subst ha2
                        exact scanLineCharsAux_all_valid_targets fuel _ t ht
                      · by_cases ha3 : a = ':'
                        · subst ha3
                          exact scanLineCharsAux_all_valid_targets fuel _ t ht
                        · have hMatch :
                            (match a :: as with
                             | '(' :: afterParen => scanLineCharsAux fuel (skipUntilChar ')' afterParen)
                             | '[' :: afterBrack => scanLineCharsAux fuel (skipUntilChar ']' afterBrack)
                             | ':' :: rest => scanLineCharsAux fuel (':' :: rest)
                             | rest =>
                                 if isValidDocLinkTarget inner then
                                   String.ofList inner :: scanLineCharsAux fuel rest
                                 else scanLineCharsAux fuel rest) =
                            (if isValidDocLinkTarget inner then
                               String.ofList inner :: scanLineCharsAux fuel (a :: as)
                             else scanLineCharsAux fuel (a :: as)) := by
                              cases a <;> simp_all
                          rw [hMatch] at ht
                          split at ht
                          · rename_i hValid
                            rcases List.mem_cons.mp ht with rfl | hMem
                            · simpa [String.toList_ofList] using hValid
                            · exact scanLineCharsAux_all_valid_targets fuel (a :: as) t hMem
                          · exact scanLineCharsAux_all_valid_targets fuel (a :: as) t ht
          · exact scanLineCharsAux_all_valid_targets fuel cs t ht

/-- **Target Validity Invariant (`scanLineChars`)**: Every emitted link target is syntactically valid. -/
theorem scanLineChars_all_valid_targets (cs : List Char) :
    ∀ t ∈ scanLineChars cs, isValidDocLinkTarget t.toList = true :=
  scanLineCharsAux_all_valid_targets cs.length cs

/-- **Multi-Line Target Validity Invariant (`scanDocLines`)**: Every link emitted across an
    entire document satisfies `isValidDocLinkTarget lk.target.toList = true`. -/
theorem scanDocLinesAux_all_valid_targets :
    ∀ (inFence : Bool) (lineIdx : Nat) (lines : List (List Char)),
      ∀ lk ∈ (scanDocLinesAux inFence lineIdx lines).2,
        isValidDocLinkTarget lk.target.toList = true
  | _, _, [], _, h => by simp [scanDocLinesAux] at h
  | inFence, lineIdx, ln :: rest, lk, h => by
      simp only [scanDocLinesAux] at h
      cases hCls : classifyDocLine ln with
      | none =>
          simp only [hCls] at h
          exact scanDocLinesAux_all_valid_targets false (lineIdx + 1) rest lk h
      | some kb =>
          rcases kb with ⟨kind, body⟩
          simp only [hCls] at h
          split at h
          · exact scanDocLinesAux_all_valid_targets (!inFence) (lineIdx + 1) rest lk h
          · split at h
            · exact scanDocLinesAux_all_valid_targets true (lineIdx + 1) rest lk h
            · simp only [List.mem_append] at h
              rcases h with hFound | hTail
              · simp only [List.mem_map] at hFound
                rcases hFound with ⟨t, ht, rfl⟩
                exact scanLineChars_all_valid_targets body t ht
              · exact scanDocLinesAux_all_valid_targets false (lineIdx + 1) rest lk hTail

theorem scanDocLines_all_valid_targets (lines : List (List Char)) :
    ∀ lk ∈ scanDocLines lines, isValidDocLinkTarget lk.target.toList = true :=
  scanDocLinesAux_all_valid_targets false 0 lines

/-- **End-to-End Fenced-Block & External-Link Audit Soundness**:
    When a document consists solely of fenced code blocks (containing arbitrary `[ghost]` links)
    and external Markdown links `[docs](https://example.com)`, scanning yields zero links and
    `auditDocLinks` succeeds under `--strict-links` with `0` diagnostics. -/
theorem end_to_end_fenced_and_md_excluded_from_audit (sc : Scope) (world : SiblingWorld)
    (openLn closeLn mdLn : List Char) (bodyLines : List (List Char))
    (kOpen kClose kMd : DocCommentKind) (bOpen bClose text url : List Char)
    (hOpenDoc : classifyDocLine openLn = some (kOpen, bOpen))
    (hOpenFence : isFenceToggle bOpen = true)
    (hBody : ∀ ln ∈ bodyLines, ∃ kind body, classifyDocLine ln = some (kind, body) ∧
                                            isFenceToggle body = false)
    (hCloseDoc : classifyDocLine closeLn = some (kClose, bClose))
    (hCloseFence : isFenceToggle bClose = true)
    (hMdDoc : classifyDocLine mdLn = some (kMd, '[' :: (text ++ (']' :: '(' :: (url ++ [')'])))))
    (hMdNotFence : isFenceToggle ('[' :: (text ++ (']' :: '(' :: (url ++ [')'])))) = false)
    (hText : ∀ c ∈ text, c ≠ ']' ∧ c ≠ '[' ∧ c ≠ '`')
    (hUrl : ∀ c ∈ url, c ≠ ')') :
    let scanned := scanDocLines (openLn :: (bodyLines ++ closeLn :: [mdLn]))
    scanned = [] ∧
    (auditDocLinks sc [] world true).isOk = true := by
  refine ⟨?_, ?_⟩
  · unfold scanDocLines
    rw [fenced_block_exclusion_sound 0 openLn closeLn bodyLines [mdLn] kOpen kClose bOpen bClose
        hOpenDoc hOpenFence hBody hCloseDoc hCloseFence]
    simp only [scanDocLinesAux, hMdDoc, hMdNotFence, Bool.false_eq_true, ↓reduceIte,
               external_md_link_emits_empty text url hText hUrl, List.map_nil, List.nil_append]
  · simp [auditDocLinks, partitionAuditLinks]

/-! ============================================================================
    Part 5: Explicit Fail-Closed Negative-Control Counterexamples (`¬ ...`)
    ============================================================================ -/

/-- Shared fixture helpers for negative controls and executable witnesses. -/
def mkLoc (uri : String) (line col : Nat) : LspDocLocation :=
  ⟨uri, line, col, line * 40 + col, line * 40 + col + 4⟩

def symParamX : Sym := ⟨"x", .parameter, "parameter x: int", mkLoc "main.zed" 4 8, false⟩
def symLocalX : Sym := ⟨"x", .constDecl, "const x: int", mkLoc "main.zed" 1 0, false⟩
def symImportX : Sym := ⟨"x", .func, "function x", mkLoc "util.zed" 2 0, false⟩
def symPrivateY : Sym := ⟨"y", .func, "function y", mkLoc "util.zed" 5 0, true⟩
def impSelX : Imp := ⟨true, ["util"], "x", mkLoc "main.zed" 0 0⟩
def impSelY : Imp := ⟨true, ["util"], "y", mkLoc "main.zed" 0 0⟩

def sampleWorld : SiblingWorld :=
  [("util.zed", ⟨"util.zed", [], [("x", symImportX), ("y", symPrivateY)], []⟩)]

def sampleScopeShadow : Scope :=
  ⟨"main.zed",
   [⟨4, [("x", symParamX)]⟩],
   [("x", symLocalX)],
   [impSelX, impSelY]⟩

def sampleItemLinkX : DocLinkOccurrence :=
  ⟨"x", 3, 4, 7, 124, 127, .itemDoc, 3⟩

def sampleModLinkX : DocLinkOccurrence :=
  ⟨"x", 0, 4, 7, 4, 7, .moduleDoc, -1⟩

/-- Buggy resolver #1: checks module-local `sc.syms` BEFORE owning declaration parameters. -/
def buggyResolveLocalBeforeParam (sc : Scope) (lk : DocLinkOccurrence) : Option Sym :=
  match lookupMap sc.syms lk.target with
  | some s => some s
  | none =>
      match findOwnerDecl sc.decls lk.kind lk.docBlockEndLine with
      | none => none
      | some d => lookupMap d.locals lk.target

/-- **Negative Control 1 (`neg_ctrl_local_does_not_beat_param`)**:
    A buggy resolver that checks module-level items before parameters fails to respect
    `parameter > local item` shadowing on `[x]` in `///` attached to a function with parameter `x`. -/
theorem neg_ctrl_local_does_not_beat_param :
    resolveEntry sampleScopeShadow sampleItemLinkX sampleWorld = some symParamX ∧
    ¬ (buggyResolveLocalBeforeParam sampleScopeShadow sampleItemLinkX = some symParamX) := by
  decide

/-- Buggy resolver #2: checks selective imports BEFORE module-local `sc.syms`. -/
def buggyResolveImportBeforeLocal (sc : Scope) (lk : DocLinkOccurrence)
    (world : SiblingWorld) : Option Sym :=
  match findImp sc.imps true lk.target with
  | some im => resolveImp sc.uri im lk.target world
  | none => lookupMap sc.syms lk.target

/-- **Negative Control 2 (`neg_ctrl_import_does_not_beat_local`)**:
    A buggy resolver that checks imports before module-level items fails to respect
    `local item > imported symbol` shadowing on `[x]` in `//!` module docs. -/
theorem neg_ctrl_import_does_not_beat_local :
    resolveEntry sampleScopeShadow sampleModLinkX sampleWorld = some symLocalX ∧
    ¬ (buggyResolveImportBeforeLocal sampleScopeShadow sampleModLinkX sampleWorld = some symLocalX) := by
  decide

/-- **Negative Control 3 (`neg_ctrl_moduleDoc_does_not_see_param`)**:
    A `//!` module doc link `[x]` NEVER resolves to a function parameter `x`, even when
    a declaration with parameter `x` immediately follows. -/
theorem neg_ctrl_moduleDoc_does_not_see_param :
    ¬ (resolveEntry sampleScopeShadow sampleModLinkX sampleWorld = some symParamX) := by
  decide

/-- **Negative Control 4 (`neg_ctrl_out_of_window_decl_not_owner`)**:
    A `///` doc block ending at line `3` does NOT attach to a declaration at line `10`
    (`10 > 3 + 6`), so `[x]` cannot see that declaration's parameter. -/
theorem neg_ctrl_out_of_window_decl_not_owner :
    let farScope : Scope := ⟨"main.zed", [⟨10, [("x", symParamX)]⟩], [], []⟩
    findOwnerDecl farScope.decls .itemDoc 3 = none ∧
    ¬ (resolveEntry farScope sampleItemLinkX [] = some symParamX) := by
  decide

/-- Buggy cross-file resolver: omits the `s.isLoc` privacy check. -/
def buggyResolveImpNoPrivacy (curUri : String) (im : Imp) (nm : String)
    (world : SiblingWorld) : Option Sym :=
  match findSibling curUri im.mpath world with
  | none => none
  | some sibScope => lookupMap sibScope.syms nm

/-- **Negative Control 5 (`neg_ctrl_private_sibling_blocked`)**:
    The sound resolver rejects `local` symbol `y` from sibling `util.zed` (`none`),
    whereas omitting `isLoc` checking erroneously leaks `symPrivateY`. -/
theorem neg_ctrl_private_sibling_blocked :
    resolveImp "main.zed" impSelY "y" sampleWorld = none ∧
    ¬ (buggyResolveImpNoPrivacy "main.zed" impSelY "y" sampleWorld = none) := by
  decide

/-- Buggy scanner #1: ignores `inFence` state when scanning doc lines. -/
def buggyScanIgnoreFenceAux (lineIdx : Nat) : List (List Char) → List ScannedLink
  | [] => []
  | ln :: rest =>
      let found :=
        match classifyDocLine ln with
        | none => []
        | some (kind, body) => (scanLineChars body).map (fun t => ⟨lineIdx, kind, t⟩)
      found ++ buggyScanIgnoreFenceAux (lineIdx + 1) rest

/-- **Negative Control 6 (`neg_ctrl_unclosed_fence_bug_leaks_links`)**:
    Ignoring fenced code-block state leaks `[ghost]` from inside a triple-backtick block,
    whereas the sound scanner `scanDocLines` emits `[]`. -/
theorem neg_ctrl_unclosed_fence_bug_leaks_links :
    let doc : List (List Char) :=
      [ "/// ```zed".toList
      , "/// x = [ghost]".toList
      , "/// ```".toList ]
    scanDocLines doc = [] ∧
    ¬ (buggyScanIgnoreFenceAux 0 doc = []) := by
  decide

/-- Buggy scanner #2: forgets to check `after == '('` for external Markdown links. -/
def buggyScanAllowMdLinkAux : Nat → List Char → List String
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, c :: cs =>
      if c == '[' then
        match splitCloseBracket cs with
        | none => buggyScanAllowMdLinkAux fuel cs
        | some (inner, after) =>
            if isValidDocLinkTarget inner then
              String.ofList inner :: buggyScanAllowMdLinkAux fuel after
            else
              buggyScanAllowMdLinkAux fuel after
      else
        buggyScanAllowMdLinkAux fuel cs

def buggyScanAllowMdLink (cs : List Char) : List String :=
  buggyScanAllowMdLinkAux cs.length cs

/-- **Negative Control 7 (`neg_ctrl_naive_bracket_scanner_leaks_external_md_link`)**:
    Omitting the Markdown `](` exclusion falsely emits `"docs"` from `[docs](https://zedpl.org)`,
    whereas `scanLineChars` emits `[]`. -/
theorem neg_ctrl_naive_bracket_scanner_leaks_external_md_link :
    let line := "See [docs](https://zedpl.org) for details.".toList
    scanLineChars line = [] ∧
    ¬ (buggyScanAllowMdLink line = []) := by
  decide

/-- **Negative Control 8 (`neg_ctrl_strict_links_fails_on_unresolved`)**:
    Under `--strict-links`, an unresolved `[ghost]` link causes `auditDocLinks` to fail
    (`¬ isOk`) with error code `"E_DOC_UNRESOLVED_LINK"`. -/
theorem neg_ctrl_strict_links_fails_on_unresolved :
    let ghostLink : DocLinkOccurrence := ⟨"ghost", 1, 4, 11, 44, 51, .itemDoc, 1⟩
    let rep := auditDocLinks sampleScopeShadow [ghostLink] sampleWorld true
    ¬ (rep.isOk = true) ∧
    rep.diagnostics.length = 1 := by
  decide

/-! ============================================================================
    Part 6: Executable Kernel-Checked Witnesses & Zero-Trust Axiom Audits
    ============================================================================ -/

/-- Witness covering full lexical shadowing chain: param > local item > selective import > unit alias. -/
theorem witness_full_shadowing_hierarchy :
    let impUnit : Imp := ⟨false, ["math", "vec"], "v", mkLoc "main.zed" 0 0⟩
    let scOnlyImp : Scope := ⟨"main.zed", [], [], [impSelX, impUnit]⟩
    let scUnitOnly : Scope := ⟨"main.zed", [], [], [impUnit]⟩
    let lkV : DocLinkOccurrence := ⟨"v", 1, 4, 7, 44, 47, .itemDoc, 1⟩
    -- Parameter shadows local item and import
    resolveEntry sampleScopeShadow sampleItemLinkX sampleWorld = some symParamX ∧
    -- Local item shadows import (module doc skips parameter)
    resolveEntry sampleScopeShadow sampleModLinkX sampleWorld = some symLocalX ∧
    -- Selective import resolves when unshadowed
    resolveEntry scOnlyImp sampleItemLinkX sampleWorld = some symImportX ∧
    -- Unit module alias resolves when no selective import matches
    resolveEntry scUnitOnly lkV sampleWorld = some (mkModuleAliasSym "v" impUnit) := by
  decide

/-- Witness covering scanner exclusions: fenced blocks (backtick & tilde), inline code,
    external Markdown links, reference links, ref defs, escaped brackets, and `////` comments. -/
theorem witness_scanner_exclusions_and_valid_links :
    let doc : List (List Char) :=
      [ "//! Module [mod_sym] and [ext](https://zedpl.org) and `[inline]`".toList
      , "//! Also [ref][id] and [def]: https://zedpl.org and \\[escaped]".toList
      , "//// Not a doc comment [ignored_four_slash]".toList
      , "/// ```zed".toList
      , "/// [inside_backtick_fence]".toList
      , "/// ```".toList
      , "/// ~~~".toList
      , "/// [inside_tilde_fence]".toList
      , "/// ~~~".toList
      , "/// Uses [param_a], [Struct.field], and [#ok].".toList ]
    scanDocLines doc =
      [ ⟨0, .moduleDoc, "mod_sym"⟩
      , ⟨9, .itemDoc, "param_a"⟩
      , ⟨9, .itemDoc, "Struct.field"⟩
      , ⟨9, .itemDoc, "#ok"⟩ ] := by
  decide

-- Zero-Trust Axiom Audits (kernel-checked via `#guard_msgs`, zero custom axioms)

/--
info: 'ZedVerify.DocLinkScopeResolveSound.resolvesTo_iff_resolveEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.resolvesTo_iff_resolveEntry

/--
info: 'ZedVerify.DocLinkScopeResolveSound.resolvesTo_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.resolvesTo_deterministic

/--
info: 'ZedVerify.DocLinkScopeResolveSound.resolveEntry_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.resolveEntry_deterministic

/--
info: 'ZedVerify.DocLinkScopeResolveSound.audit_partition_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.audit_partition_conservation

/--
info: 'ZedVerify.DocLinkScopeResolveSound.param_shadows_local_and_import' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.param_shadows_local_and_import

/--
info: 'ZedVerify.DocLinkScopeResolveSound.local_item_shadows_import' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.local_item_shadows_import

/--
info: 'ZedVerify.DocLinkScopeResolveSound.selective_import_shadows_unit_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.selective_import_shadows_unit_alias

/--
info: 'ZedVerify.DocLinkScopeResolveSound.local_encapsulation_blocks_cross_file_import' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.local_encapsulation_blocks_cross_file_import

/--
info: 'ZedVerify.DocLinkScopeResolveSound.precedence_strict_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.precedence_strict_order

/--
info: 'ZedVerify.DocLinkScopeResolveSound.fenced_block_exclusion_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.fenced_block_exclusion_sound

/--
info: 'ZedVerify.DocLinkScopeResolveSound.external_md_link_exclusion_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.external_md_link_exclusion_sound

/--
info: 'ZedVerify.DocLinkScopeResolveSound.reference_md_link_exclusion_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.reference_md_link_exclusion_sound

/--
info: 'ZedVerify.DocLinkScopeResolveSound.ref_def_link_exclusion_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.ref_def_link_exclusion_sound

/--
info: 'ZedVerify.DocLinkScopeResolveSound.inline_code_span_exclusion_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.inline_code_span_exclusion_sound

/--
info: 'ZedVerify.DocLinkScopeResolveSound.scanLineChars_all_valid_targets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.scanLineChars_all_valid_targets

/--
info: 'ZedVerify.DocLinkScopeResolveSound.scanDocLines_all_valid_targets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.scanDocLines_all_valid_targets

/--
info: 'ZedVerify.DocLinkScopeResolveSound.end_to_end_fenced_and_md_excluded_from_audit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.end_to_end_fenced_and_md_excluded_from_audit

/--
info: 'ZedVerify.DocLinkScopeResolveSound.neg_ctrl_local_does_not_beat_param' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.neg_ctrl_local_does_not_beat_param

/--
info: 'ZedVerify.DocLinkScopeResolveSound.neg_ctrl_import_does_not_beat_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.neg_ctrl_import_does_not_beat_local

/--
info: 'ZedVerify.DocLinkScopeResolveSound.neg_ctrl_moduleDoc_does_not_see_param' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.neg_ctrl_moduleDoc_does_not_see_param

/--
info: 'ZedVerify.DocLinkScopeResolveSound.neg_ctrl_out_of_window_decl_not_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.neg_ctrl_out_of_window_decl_not_owner

/--
info: 'ZedVerify.DocLinkScopeResolveSound.neg_ctrl_private_sibling_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.neg_ctrl_private_sibling_blocked

/--
info: 'ZedVerify.DocLinkScopeResolveSound.neg_ctrl_unclosed_fence_bug_leaks_links' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.neg_ctrl_unclosed_fence_bug_leaks_links

/--
info: 'ZedVerify.DocLinkScopeResolveSound.neg_ctrl_naive_bracket_scanner_leaks_external_md_link' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.neg_ctrl_naive_bracket_scanner_leaks_external_md_link

/--
info: 'ZedVerify.DocLinkScopeResolveSound.neg_ctrl_strict_links_fails_on_unresolved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.neg_ctrl_strict_links_fails_on_unresolved

/--
info: 'ZedVerify.DocLinkScopeResolveSound.witness_full_shadowing_hierarchy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.witness_full_shadowing_hierarchy

/--
info: 'ZedVerify.DocLinkScopeResolveSound.witness_scanner_exclusions_and_valid_links' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DocLinkScopeResolveSound.witness_scanner_exclusions_and_valid_links

end ZedVerify.DocLinkScopeResolveSound
