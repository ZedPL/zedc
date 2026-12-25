/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Structured Doc-Comment `[symbol]` Cross-Link Resolution Across Scopes and Packages
  for LSP Go-to-Definition / Hover and the HTML Doc Compiler (`docs/site/api/`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DocHtmlCrossLinkResolutionSound.lean
  Mirrors:
    - zed/selfhost/lsp/doc_links_types.zed (`DocSymbolEntry`, `DocDeclScope`,
      `DocImportEntry`, `DocModuleScope`, `format_symbol_hover_md`)
    - zed/selfhost/lsp/doc_links_parse.zed (structured `[symbol]` scanner,
      code-fence and inline-code exclusion)
    - zed/selfhost/lsp/doc_links_scope.zed (per-declaration params/fields/atoms,
      top-level/qualified/import scope construction)
    - zed/selfhost/lsp/doc_links_resolve.zed (`find_owner_decl`,
      `resolve_imported_symbol`, `resolve_qualified_target`,
      `resolve_unqualified_target`, `resolve_doc_link_symbol`,
      `DocLinkLocation`, `DocLinkHover`, `DocLinkItem`)
    - zed/selfhost/driver/doc_site/links.zed (`SymbolEntry`, `ResolvedLink`,
      `LinkContext`, `LinkIndex`, `link_index_build`, `link_index_resolve`,
      `resolve_same_module`, `resolve_via_imports`, `module_href_from_root`,
      `item_anchor_id`, `param_anchor_id`, `tparam_anchor_id`,
      `field_anchor_id`, `safe_path_segment`)
    - zed/selfhost/driver/doc_site/verify.zed (`DocIssue`, `DocIssueKind`,
      `validate_workspace_links_and_sections`, `--strict-links`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and standard-kernel proofs
  only, zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Core Identifiers, Multi-Package Workspace AST, Doc-Link Targets &
             Well-Formedness Invariants
      - `PkgId`, `ModId`, `SymId`, `ParamId`, `FieldId`, `AtomId`, `LineNo`, `ColNo`
      - `SymKind`, `Visibility`, `DocCommentKind`, `LinkTarget`, `DocLinkSpan`
      - `ParamDef`, `TypeParamDef`, `FieldDef`, `ItemDef`, `ImportDecl`,
        `ModuleDef`, `Workspace`
      - `WfItem`, `WfModule`, `WfWorkspace` uniqueness and ordering invariants

    Part 2 — Structured Doc-Comment Scanner & Code-Fence / Inline-Code Exclusion
      - Total state-machine scanner `scanDocTokens`
      - Exclusion of fenced code blocks and inline backtick spans
      - Soundness, completeness, determinism, and balanced-append compositionality

    Part 3 — Multi-Tier Lexical Scope & Cross-Package Resolution Semantics
      - Exact 9-tier lexical precedence (`ScopeTier`) and canonical `ResolvedTarget`
      - Total executable resolver `resolveTarget` and inductive big-step judgment
        `ResolvesRel`
      - Bidirectional equivalence `resolvesRel_iff_resolveTarget` and determinism
      - Complete deterministic scope-shadowing hierarchy theorems
      - Cross-package `localOnly` visibility isolation and target existence

    Part 4 — LSP Go-to-Definition, Hover & DocumentLink Soundness and Consistency
      - `lspDefinition`, `lspHover`, `lspDocumentLink`, `ValidLocation`
      - Domain equivalence (`lsp_def_hover_domain_equiv`, `lsp_def_doclink_domain_equiv`)
      - Target and signature consistency (`lsp_def_hover_target_consistent`,
        `lsp_hover_matches_source_hover`)
      - Zero dangling LSP definitions (`lsp_def_never_dangles`)

    Part 5 — HTML Doc Compiler (`docs/site/api/`) Path-Safe Segments, Anchors &
             Collision-Freedom
      - Path-safe ASCII segment sanitizer `sanitizeSegChars` proving no `..`
        traversal and no leading/trailing `.`
      - Typed `HtmlPageId`, `HtmlAnchor`, `HtmlHref`, `emittedPages`, `emittedAnchors`
      - Injectivity, cross-kind disjointness, and `Nodup` uniqueness of all
        emitted HTML pages and anchor IDs

    Part 6 — HTML Cross-Link Compilation, `--strict-links` Gate, Zero Broken
             Internal Links & LSP/HTML Backend Parity
      - `compileHtmlLink`, `strictLinksVerify`, `HtmlHrefValid`
      - `compileHtmlLink_ok_valid` and `strict_links_zero_broken_internal_links`
      - Fail-closed rejection `strict_links_complete_rejection`
      - Full LSP ↔ HTML backend parity (`lsp_html_cross_link_parity`)

    Part 7 — Small-Step Doc-Build Pipeline Operational Semantics, Preservation,
             Progress & Workspace Extension Monotonicity
      - 5-stage pipeline state machine `DocBuildState` / `DocBuildStep`
      - Preservation, progress, and deterministic 5-step termination soundness
      - Monotonicity under adding a fresh module to a well-formed workspace

    Part 8 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
      - 8 concrete counterexample theorems proving necessity of every guard:
        visibility isolation, param shadowing precedence, code-fence exclusion,
        `--strict-links` gate, anchor kind discriminators, path-segment
        sanitization, module uniqueness, and module-doc owner separation

    Part 9 — Kernel-Checked Executable Witnesses (`rfl`) & Zero-Trust Kernel Audits
-/

namespace ZedVerify.DocHtmlCrossLinkResolutionSound

/-! ## Part 1: Core Identifiers, Multi-Package Workspace AST & Well-Formedness -/

abbrev PkgId := Nat
abbrev ModId := Nat
abbrev SymId := Nat
abbrev ParamId := Nat
abbrev FieldId := Nat
abbrev AtomId := Nat
abbrev LineNo := Nat
abbrev ColNo := Nat

/-- Symbol classification shared by LSP hover/definition and HTML doc anchors. -/
inductive SymKind where
  | param
  | typeParam
  | field
  | fnDecl
  | methodDecl
  | structDecl
  | typeAlias
  | ifaceDecl
  | lawDecl
  | proofDecl
  | constDecl
  | atomDecl
  | modRef
  deriving DecidableEq, Repr

/-- Visibility of a top-level declaration (`local` vs exported across modules/packages). -/
inductive Visibility where
  | exported
  | localOnly
  deriving DecidableEq, Repr

/-- Origin of a doc comment (`///` attached to an item vs `//!` attached to a module). -/
inductive DocCommentKind where
  | itemDoc
  | moduleDoc
  deriving DecidableEq, Repr

/-- Parsed structured `[target]` reference inside a ZedDoc comment. -/
inductive LinkTarget where
  | unqualified (name : SymId)
  | atom (a : AtomId)
  | member (owner : SymId) (mem : SymId)
  | modQualified (modAliasOrName : ModId) (sym : SymId)
  | pkgQualified (pkg : PkgId) (modName : ModId) (sym : SymId)
  | pkgMod (pkg : PkgId) (modName : ModId)
  deriving DecidableEq, Repr

/-- One doc-comment `[target]` occurrence with attachment metadata and code-context flags. -/
structure DocLinkSpan where
  commentKind : DocCommentKind
  srcLine : LineNo
  docEndLine : LineNo
  target : LinkTarget
  inCodeFence : Bool
  inInlineCode : Bool
  deriving DecidableEq, Repr

/-- Function/method/law/proof parameter definition. -/
structure ParamDef where
  name : ParamId
  line : LineNo
  col : ColNo
  sigId : Nat
  deriving DecidableEq, Repr

/-- Generic type parameter definition. -/
structure TypeParamDef where
  name : ParamId
  line : LineNo
  col : ColNo
  sigId : Nat
  deriving DecidableEq, Repr

/-- Struct/interface field or member definition. -/
structure FieldDef where
  name : FieldId
  line : LineNo
  col : ColNo
  sigId : Nat
  vis : Visibility
  deriving DecidableEq, Repr

/-- Top-level declaration inside a module. -/
structure ItemDef where
  name : SymId
  kind : SymKind
  vis : Visibility
  startLine : LineNo
  endLine : LineNo
  col : ColNo
  sigId : Nat
  docSummaryId : Option Nat
  params : List ParamDef
  typeParams : List TypeParamDef
  fields : List FieldDef
  atoms : List AtomId
  deriving DecidableEq, Repr

/-- Selective or unit-alias `import` declaration inside a module. -/
inductive ImportDecl where
  | selective (pkg : PkgId) (modName : ModId) (sym : SymId) (impLine : LineNo) (impCol : ColNo)
  | unitAlias (pkg : PkgId) (modName : ModId) (aliasName : ModId) (impLine : LineNo) (impCol : ColNo)
  deriving DecidableEq, Repr

/-- One Zed source module belonging to package `pkg` with module path `modName`. -/
structure ModuleDef where
  pkg : PkgId
  modName : ModId
  items : List ItemDef
  imports : List ImportDecl
  links : List DocLinkSpan
  deriving DecidableEq, Repr

/-- Multi-package documentation and LSP workspace. -/
structure Workspace where
  modules : List ModuleDef
  deriving DecidableEq, Repr

/-- Maximum annotation gap (in lines) between a `///` doc block end and its owning declaration,
    matching `K[#max_annot_gap_lines] = 6` in `doc_links_resolve.zed`. -/
def maxAnnotGap : Nat := 6

/-- Generic `Nodup` predicate on lists without external imports. -/
inductive ListNodup {α : Type} : List α → Prop where
  | nil : ListNodup []
  | cons {x : α} {xs : List α} : x ∉ xs → ListNodup xs → ListNodup (x :: xs)

theorem listNodup_tail {α : Type} {x : α} {xs : List α} (h : ListNodup (x :: xs)) :
    ListNodup xs := by
  cases h with
  | cons _ htl => exact htl

theorem listNodup_head_not_mem {α : Type} {x : α} {xs : List α} (h : ListNodup (x :: xs)) :
    x ∉ xs := by
  cases h with
  | cons hnm _ => exact hnm

theorem listNodup_append {α : Type} {xs ys : List α}
    (hx : ListNodup xs) (hy : ListNodup ys)
    (hdisj : ∀ a, a ∈ xs → a ∉ ys) : ListNodup (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x tl ih =>
    cases hx with
    | cons hxt htl =>
      apply ListNodup.cons
      · intro hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hxt h1
        · exact hdisj x (List.Mem.head tl) h2
      · exact ih htl (fun a ha => hdisj a (List.Mem.tail x ha))

theorem listNodup_map_injective {α β : Type} {f : α → β} {xs : List α}
    (hinj : ∀ a b, f a = f b → a = b) (hnd : ListNodup xs) :
    ListNodup (xs.map f) := by
  induction hnd with
  | nil => exact ListNodup.nil
  | cons hnm _ ih =>
    apply ListNodup.cons
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      have hxy : y = _ := hinj y _ hfy
      subst hxy
      exact hnm hy
    · exact ih

theorem listNodup_map_of_mem_inj {α β : Type} {f : α → β} {xs : List α}
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) (hnd : ListNodup xs) :
    ListNodup (xs.map f) := by
  induction xs with
  | nil => exact ListNodup.nil
  | cons x tl ih =>
    cases hnd with
    | cons hnm htl =>
      apply ListNodup.cons
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
        have hyx : y = x := hinj y (List.Mem.tail x hy) x (List.Mem.head tl) hfy
        subst hyx
        exact hnm hy
      · exact ih (fun a ha b hb hab => hinj a (List.Mem.tail x ha) b (List.Mem.tail x hb) hab) htl

/-- Item-level well-formedness: unique parameter, type-parameter, field, and atom names,
    and valid declaration line span. -/
structure WfItem (it : ItemDef) : Prop where
  lineOrder : it.startLine ≤ it.endLine
  paramsNodup : ListNodup (it.params.map ParamDef.name)
  typeParamsNodup : ListNodup (it.typeParams.map TypeParamDef.name)
  fieldsNodup : ListNodup (it.fields.map FieldDef.name)
  atomsNodup : ListNodup it.atoms

/-- Module-level well-formedness: unique declaration names and every item well-formed. -/
structure WfModule (m : ModuleDef) : Prop where
  itemsNodup : ListNodup (m.items.map ItemDef.name)
  itemsWf : ∀ it ∈ m.items, WfItem it

/-- Workspace-level well-formedness: unique `(pkg, modName)` module identities and
    every module well-formed. -/
structure WfWorkspace (ws : Workspace) : Prop where
  modsNodup : ListNodup (ws.modules.map (fun m => (m.pkg, m.modName)))
  modsWf : ∀ m ∈ ws.modules, WfModule m

/-- Lookup helper: first element matching a boolean predicate. -/
def findFirst {α : Type} (p : α → Bool) : List α → Option α
  | [] => none
  | x :: xs => if p x then some x else findFirst p xs

theorem findFirst_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : findFirst p xs = some x) : x ∈ xs := by
  induction xs with
  | nil => simp [findFirst] at h
  | cons y ys ih =>
    unfold findFirst at h
    cases hpy : p y with
    | true =>
      rw [hpy] at h
      simp at h
      rw [← h]
      exact List.Mem.head ys
    | false =>
      rw [hpy] at h
      simp at h
      exact List.Mem.tail y (ih h)

theorem findFirst_pred {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : findFirst p xs = some x) : p x = true := by
  induction xs with
  | nil => simp [findFirst] at h
  | cons y ys ih =>
    unfold findFirst at h
    cases hpy : p y with
    | true =>
      rw [hpy] at h
      simp at h
      rw [← h]
      exact hpy
    | false =>
      rw [hpy] at h
      simp at h
      exact ih h

theorem findFirst_none_iff {α : Type} {p : α → Bool} {xs : List α} :
    findFirst p xs = none ↔ ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil =>
    constructor
    · intro _ x hx; cases hx
    · intro _; rfl
  | cons y ys ih =>
    constructor
    · intro h x hx
      unfold findFirst at h
      cases hpy : p y with
      | true => rw [hpy] at h; simp at h
      | false =>
        rw [hpy] at h
        simp at h
        cases hx with
        | head => exact hpy
        | tail _ hmem => exact ih.mp h x hmem
    · intro hall
      unfold findFirst
      have hpy : p y = false := hall y (List.Mem.head ys)
      rw [hpy]
      simp
      exact ih.mpr (fun x hx => hall x (List.Mem.tail y hx))

theorem findFirst_some_of_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (hmem : x ∈ xs) (hp : p x = true) :
    ∃ y, findFirst p xs = some y ∧ y ∈ xs ∧ p y = true := by
  cases h : findFirst p xs with
  | none =>
    have hf := (findFirst_none_iff.mp h) x hmem
    rw [hp] at hf
    cases hf
  | some y =>
    exact ⟨y, rfl, findFirst_mem h, findFirst_pred h⟩

theorem findFirst_unique_by_key {α β : Type} [DecidableEq β]
    (key : α → β) {xs : List α} (hnd : ListNodup (xs.map key))
    {x : α} (hmem : x ∈ xs) :
    findFirst (fun y => decide (key y = key x)) xs = some x := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    cases hnd with
    | cons hnm htl =>
      unfold findFirst
      cases hmem with
      | head =>
        simp
      | tail _ hmem' =>
        have hne : key y ≠ key x := by
          intro heq
          apply hnm
          rw [heq]
          exact List.mem_map.mpr ⟨x, hmem', rfl⟩
        have hd : decide (key y = key x) = false := decide_eq_false hne
        rw [hd]
        simp
        exact ih htl hmem'

theorem findFirst_append_left {α : Type} {p : α → Bool} {xs ys : List α} {x : α}
    (h : findFirst p xs = some x) : findFirst p (xs ++ ys) = some x := by
  induction xs with
  | nil => simp [findFirst] at h
  | cons a as ih =>
    unfold findFirst at h ⊢
    cases hpa : p a with
    | true => rw [hpa] at h; simpa [hpa] using h
    | false => rw [hpa] at h; simp at h; simp [hpa]; exact ih h

theorem findFirst_append_right {α : Type} {p : α → Bool} {xs ys : List α}
    (h : findFirst p xs = none) : findFirst p (xs ++ ys) = findFirst p ys := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [findFirst, List.cons_append] at h ⊢
    cases hpa : p a with
    | true => rw [hpa] at h; simp at h
    | false => rw [hpa] at h; simp at h; simp; exact ih h

/-! ## Part 2: Structured Doc-Comment Scanner & Code-Fence / Inline-Code Exclusion -/

/-- Token stream produced from lexing a ZedDoc comment body. -/
inductive DocToken where
  | fenceToggle
  | backtick
  | newline
  | linkTok (target : LinkTarget)
  | plainText
  deriving DecidableEq, Repr

/-- Total state-machine scanner matching `doc_links_parse.zed`:
    tracks `(inFence, inCode)` and emits `[target]` links ONLY when outside
    both fenced code blocks and inline backtick spans. Newlines reset `inCode`
    (inline backticks do not span across lines), while `fenceToggle` toggles `inFence`
    and resets `inCode`. -/
def scanDocTokens (inFence inCode : Bool) : List DocToken → List LinkTarget
  | [] => []
  | .fenceToggle :: rest => scanDocTokens (!inFence) false rest
  | .backtick :: rest =>
      if inFence then scanDocTokens true inCode rest
      else scanDocTokens false (!inCode) rest
  | .newline :: rest => scanDocTokens inFence false rest
  | .linkTok t :: rest =>
      if !inFence && !inCode then t :: scanDocTokens inFence inCode rest
      else scanDocTokens inFence inCode rest
  | .plainText :: rest => scanDocTokens inFence inCode rest

/-- End state `(inFence, inCode)` after scanning a token stream. -/
def scanDocState (inFence inCode : Bool) : List DocToken → Bool × Bool
  | [] => (inFence, inCode)
  | .fenceToggle :: rest => scanDocState (!inFence) false rest
  | .backtick :: rest =>
      if inFence then scanDocState true inCode rest
      else scanDocState false (!inCode) rest
  | .newline :: rest => scanDocState inFence false rest
  | .linkTok _ :: rest => scanDocState inFence inCode rest
  | .plainText :: rest => scanDocState inFence inCode rest

/-- Entry point for scanning a doc comment from clean state `(false, false)`. -/
def extractDocTargets (toks : List DocToken) : List LinkTarget :=
  scanDocTokens false false toks

theorem scanDocTokens_append (inFence inCode : Bool) (xs ys : List DocToken) :
    scanDocTokens inFence inCode (xs ++ ys) =
      scanDocTokens inFence inCode xs ++
        scanDocTokens (scanDocState inFence inCode xs).1 (scanDocState inFence inCode xs).2 ys := by
  induction xs generalizing inFence inCode with
  | nil => rfl
  | cons tok rest ih =>
    cases tok with
    | fenceToggle =>
      simp [scanDocTokens, scanDocState, ih]
    | backtick =>
      cases inFence <;> simp [scanDocTokens, scanDocState, ih]
    | newline =>
      simp [scanDocTokens, scanDocState, ih]
    | linkTok t =>
      cases inFence <;> cases inCode <;> simp [scanDocTokens, scanDocState, ih]
    | plainText =>
      simp [scanDocTokens, scanDocState, ih]

theorem scanDocState_append (inFence inCode : Bool) (xs ys : List DocToken) :
    scanDocState inFence inCode (xs ++ ys) =
      scanDocState (scanDocState inFence inCode xs).1 (scanDocState inFence inCode xs).2 ys := by
  induction xs generalizing inFence inCode with
  | nil => rfl
  | cons tok rest ih =>
    cases tok with
    | fenceToggle => simp [scanDocState, ih]
    | backtick => cases inFence <;> simp [scanDocState, ih]
    | newline => simp [scanDocState, ih]
    | linkTok _ => simp [scanDocState, ih]
    | plainText => simp [scanDocState, ih]

/-- Predicate: token stream contains no fence toggle. -/
def NoFenceToggle (toks : List DocToken) : Prop :=
  ∀ tok ∈ toks, tok ≠ .fenceToggle

/-- Predicate: token stream contains no fence toggle, backtick, or newline. -/
def NoCodeBreaker (toks : List DocToken) : Prop :=
  ∀ tok ∈ toks, tok ≠ .fenceToggle ∧ tok ≠ .backtick ∧ tok ≠ .newline

/-- Universal fenced-code exclusion: inside an open code fence with no closing fence,
    zero `[symbol]` links are ever emitted regardless of link tokens or backticks. -/
theorem scanDocTokens_ignores_fenced (inCode : Bool) (body : List DocToken)
    (hnf : NoFenceToggle body) :
    scanDocTokens true inCode body = [] := by
  induction body generalizing inCode with
  | nil => rfl
  | cons tok rest ih =>
    have hne : tok ≠ .fenceToggle := hnf tok (List.Mem.head rest)
    have hrest : NoFenceToggle rest := fun t ht => hnf t (List.Mem.tail tok ht)
    cases tok with
    | fenceToggle => exact absurd rfl hne
    | backtick => simp [scanDocTokens, ih inCode hrest]
    | newline => simp [scanDocTokens, ih false hrest]
    | linkTok _ => simp [scanDocTokens, ih inCode hrest]
    | plainText => simp [scanDocTokens, ih inCode hrest]

/-- Universal fenced block exclusion: a fenced block `fenceToggle :: body ++ [fenceToggle]`
    emits zero links and restores clean `(false, false)` scanner state. -/
theorem scanDocState_inside_fence (inCode : Bool) (body : List DocToken)
    (hnf : NoFenceToggle body) :
    (scanDocState true inCode body).1 = true := by
  induction body generalizing inCode with
  | nil => rfl
  | cons tok rest ih =>
    have hne : tok ≠ .fenceToggle := hnf tok (List.Mem.head rest)
    have hrest : NoFenceToggle rest := fun t ht => hnf t (List.Mem.tail tok ht)
    cases tok with
    | fenceToggle => exact absurd rfl hne
    | backtick => simp [scanDocState, ih inCode hrest]
    | newline => simp [scanDocState, ih false hrest]
    | linkTok _ => simp [scanDocState, ih inCode hrest]
    | plainText => simp [scanDocState, ih inCode hrest]

theorem scanDocTokens_fenced_block_zero (body : List DocToken) (hnf : NoFenceToggle body) :
    extractDocTargets (.fenceToggle :: (body ++ [.fenceToggle])) = [] := by
  unfold extractDocTargets
  simp only [scanDocTokens, Bool.not_false]
  rw [scanDocTokens_append]
  rw [scanDocTokens_ignores_fenced false body hnf]
  simp [scanDocTokens]

/-- Universal inline-code exclusion: inside an inline backtick span with no closing backtick,
    newline, or fence toggle, zero `[symbol]` links are ever emitted. -/
theorem scanDocTokens_ignores_inline_code (body : List DocToken) (hnb : NoCodeBreaker body) :
    scanDocTokens false true body = [] := by
  induction body with
  | nil => rfl
  | cons tok rest ih =>
    have hne := hnb tok (List.Mem.head rest)
    have hrest : NoCodeBreaker rest := fun t ht => hnb t (List.Mem.tail tok ht)
    cases tok with
    | fenceToggle => exact absurd rfl hne.1
    | backtick => exact absurd rfl hne.2.1
    | newline => exact absurd rfl hne.2.2
    | linkTok _ => simp [scanDocTokens, ih hrest]
    | plainText => simp [scanDocTokens, ih hrest]

/-- Scanner soundness: every extracted target corresponds to an actual `.linkTok t` in `toks`. -/
theorem scanDocTokens_sound (inFence inCode : Bool) (toks : List DocToken) (t : LinkTarget)
    (h : t ∈ scanDocTokens inFence inCode toks) :
    DocToken.linkTok t ∈ toks := by
  induction toks generalizing inFence inCode with
  | nil => simp [scanDocTokens] at h
  | cons tok rest ih =>
    cases tok with
    | fenceToggle =>
      exact List.Mem.tail _ (ih (!inFence) false h)
    | backtick =>
      cases inFence with
      | true => exact List.Mem.tail _ (ih true inCode h)
      | false => exact List.Mem.tail _ (ih false (!inCode) h)
    | newline =>
      exact List.Mem.tail _ (ih inFence false h)
    | linkTok t' =>
      cases inFence <;> cases inCode
      · simp [scanDocTokens] at h
        rcases h with rfl | hrest
        · exact List.Mem.head rest
        · exact List.Mem.tail _ (ih false false hrest)
      · exact List.Mem.tail _ (ih false true h)
      · exact List.Mem.tail _ (ih true false h)
      · exact List.Mem.tail _ (ih true true h)
    | plainText =>
      exact List.Mem.tail _ (ih inFence inCode h)

/-- Balanced-append compositionality for clean doc comment segments. -/
theorem extractDocTargets_balanced_append (xs ys : List DocToken)
    (hbal : scanDocState false false xs = (false, false)) :
    extractDocTargets (xs ++ ys) = extractDocTargets xs ++ extractDocTargets ys := by
  unfold extractDocTargets
  rw [scanDocTokens_append, hbal]

/-! ## Part 3: Multi-Tier Lexical Scope & Cross-Package Resolution Semantics -/

/-- Exact 9-tier lexical precedence order matching `doc_links_resolve.zed` and
    `doc_site/links.zed`. Lower rank shadows higher rank. -/
inductive ScopeTier where
  | tierParam
  | tierTypeParam
  | tierField
  | tierItemAtom
  | tierModuleAtom
  | tierSameModule
  | tierSelectiveImport
  | tierUnitImport
  | tierWorkspaceExact
  deriving DecidableEq, Repr

/-- Numeric priority rank of each resolution tier (0 = highest precedence). -/
def ScopeTier.rank : ScopeTier → Nat
  | .tierParam => 0
  | .tierTypeParam => 1
  | .tierField => 2
  | .tierItemAtom => 3
  | .tierModuleAtom => 4
  | .tierSameModule => 5
  | .tierSelectiveImport => 6
  | .tierUnitImport => 7
  | .tierWorkspaceExact => 8

/-- Canonical semantic resolution target shared by LSP and the HTML doc compiler. -/
inductive ResolvedTarget where
  | resParam (pkg : PkgId) (modName : ModId) (item : ItemDef) (p : ParamDef)
  | resTypeParam (pkg : PkgId) (modName : ModId) (item : ItemDef) (tp : TypeParamDef)
  | resField (pkg : PkgId) (modName : ModId) (item : ItemDef) (f : FieldDef)
  | resAtom (pkg : PkgId) (modName : ModId) (owner : ItemDef) (a : AtomId)
  | resItem (pkg : PkgId) (modName : ModId) (item : ItemDef)
  | resModule (pkg : PkgId) (modName : ModId)
  deriving DecidableEq, Repr

/-- Target package ID of a resolved symbol. -/
def ResolvedTarget.pkg : ResolvedTarget → PkgId
  | .resParam p _ _ _ => p
  | .resTypeParam p _ _ _ => p
  | .resField p _ _ _ => p
  | .resAtom p _ _ _ => p
  | .resItem p _ _ => p
  | .resModule p _ => p

/-- Target module ID of a resolved symbol. -/
def ResolvedTarget.modName : ResolvedTarget → ModId
  | .resParam _ m _ _ => m
  | .resTypeParam _ m _ _ => m
  | .resField _ m _ _ => m
  | .resAtom _ m _ _ => m
  | .resItem _ m _ => m
  | .resModule _ m => m

/-- Find module `(pkg, modName)` in workspace `ws`. -/
def findModule (ws : Workspace) (pkg : PkgId) (modName : ModId) : Option ModuleDef :=
  findFirst (fun m => decide (m.pkg = pkg ∧ m.modName = modName)) ws.modules

/-- Find declaration `name` in module `m`. -/
def findItem (m : ModuleDef) (name : SymId) : Option ItemDef :=
  findFirst (fun it => decide (it.name = name)) m.items

/-- Find an exported declaration `name` in module `m` (enforces visibility boundary). -/
def findExportedItem (m : ModuleDef) (name : SymId) : Option ItemDef :=
  match findItem m name with
  | some it => if it.vis == .exported then some it else none
  | none => none

/-- Find parameter `name` on declaration `it`. -/
def findParam (it : ItemDef) (name : ParamId) : Option ParamDef :=
  findFirst (fun p => decide (p.name = name)) it.params

/-- Find type parameter `name` on declaration `it`. -/
def findTypeParam (it : ItemDef) (name : ParamId) : Option TypeParamDef :=
  findFirst (fun tp => decide (tp.name = name)) it.typeParams

/-- Find field `name` on declaration `it`. -/
def findField (it : ItemDef) (name : FieldId) : Option FieldDef :=
  findFirst (fun f => decide (f.name = name)) it.fields

/-- Find exported field `name` on declaration `it` (for cross-module `Owner.field`). -/
def findExportedField (it : ItemDef) (name : FieldId) : Option FieldDef :=
  match findField it name with
  | some f => if f.vis == .exported then some f else none
  | none => none

/-- Find the first declaration in `m` that declares failure/variant atom `a`. -/
def findModuleAtom (m : ModuleDef) (a : AtomId) : Option ItemDef :=
  findFirst (fun it => decide (a ∈ it.atoms)) m.items

/-- Find owning declaration for a `DocLinkSpan` matching `find_owner_decl` in
    `doc_links_resolve.zed`: `//!` module docs never attach to an item; `///` item docs
    attach to the first declaration whose `startLine` lies within `[docEndLine + 1, docEndLine + maxAnnotGap]`. -/
def findOwnerDecl (m : ModuleDef) (link : DocLinkSpan) : Option ItemDef :=
  match link.commentKind with
  | .moduleDoc => none
  | .itemDoc =>
      findFirst
        (fun it => decide (link.docEndLine + 1 ≤ it.startLine ∧ it.startLine ≤ link.docEndLine + maxAnnotGap))
        m.items

/-- Resolve an unqualified symbol through selective imports in declaration order. -/
def resolveViaSelectiveImports (ws : Workspace) (imps : List ImportDecl) (sym : SymId) :
    Option (ScopeTier × ResolvedTarget) :=
  match imps with
  | [] => none
  | .selective pkg modName impSym _ _ :: rest =>
      if impSym == sym then
        match findModule ws pkg modName with
        | some targetMod =>
            match findExportedItem targetMod sym with
            | some it => some (.tierSelectiveImport, .resItem pkg modName it)
            | none => resolveViaSelectiveImports ws rest sym
        | none => resolveViaSelectiveImports ws rest sym
      else
        resolveViaSelectiveImports ws rest sym
  | .unitAlias _ _ _ _ _ :: rest =>
      resolveViaSelectiveImports ws rest sym

/-- Resolve a bare module alias through unit imports in declaration order. -/
def resolveViaUnitImportAlias (ws : Workspace) (imps : List ImportDecl) (aliasName : ModId) :
    Option (ScopeTier × ResolvedTarget) :=
  match imps with
  | [] => none
  | .unitAlias pkg modName al _ _ :: rest =>
      if al == aliasName then
        match findModule ws pkg modName with
        | some _ => some (.tierUnitImport, .resModule pkg modName)
        | none => resolveViaUnitImportAlias ws rest aliasName
      else
        resolveViaUnitImportAlias ws rest aliasName
  | .selective _ _ _ _ _ :: rest =>
      resolveViaUnitImportAlias ws rest aliasName

/-- Resolve a qualified `alias.sym` or `modName.sym` through unit imports in declaration order. -/
def resolveQualifiedViaUnitImports (ws : Workspace) (imps : List ImportDecl)
    (qual : ModId) (sym : SymId) : Option (ScopeTier × ResolvedTarget) :=
  match imps with
  | [] => none
  | .unitAlias pkg modName al _ _ :: rest =>
      if al == qual || modName == qual then
        match findModule ws pkg modName with
        | some targetMod =>
            match findExportedItem targetMod sym with
            | some it => some (.tierUnitImport, .resItem pkg modName it)
            | none => resolveQualifiedViaUnitImports ws rest qual sym
        | none => resolveQualifiedViaUnitImports ws rest qual sym
      else
        resolveQualifiedViaUnitImports ws rest qual sym
  | .selective _ _ _ _ _ :: rest =>
      resolveQualifiedViaUnitImports ws rest qual sym

/-- Resolve a member `Owner.field` through selective imports of `Owner`. -/
def resolveMemberViaSelectiveImports (ws : Workspace) (imps : List ImportDecl)
    (ownerSym : SymId) (mem : FieldId) : Option (ScopeTier × ResolvedTarget) :=
  match imps with
  | [] => none
  | .selective pkg modName impSym _ _ :: rest =>
      if impSym == ownerSym then
        match findModule ws pkg modName with
        | some targetMod =>
            match findExportedItem targetMod ownerSym with
            | some it =>
                match findExportedField it mem with
                | some f => some (.tierSelectiveImport, .resField pkg modName it f)
                | none => resolveMemberViaSelectiveImports ws rest ownerSym mem
            | none => resolveMemberViaSelectiveImports ws rest ownerSym mem
        | none => resolveMemberViaSelectiveImports ws rest ownerSym mem
      else
        resolveMemberViaSelectiveImports ws rest ownerSym mem
  | .unitAlias _ _ _ _ _ :: rest =>
      resolveMemberViaSelectiveImports ws rest ownerSym mem

/-- Resolve an owner-local unqualified reference: param > typeParam > field. -/
def resolveInOwner (curMod : ModuleDef) (owner : Option ItemDef) (name : SymId) :
    Option (ScopeTier × ResolvedTarget) :=
  match owner with
  | none => none
  | some it =>
      match findParam it name with
      | some p => some (.tierParam, .resParam curMod.pkg curMod.modName it p)
      | none =>
          match findTypeParam it name with
          | some tp => some (.tierTypeParam, .resTypeParam curMod.pkg curMod.modName it tp)
          | none =>
              match findField it name with
              | some f => some (.tierField, .resField curMod.pkg curMod.modName it f)
              | none => none

/-- Total executable cross-scope and cross-package resolver for all `[target]` forms.
    Encodes the exact deterministic shadowing hierarchy:
      - Unqualified `[name]`: owner param > owner typeParam > owner field >
        same-module item (exported or local) > selective import (exported only) >
        unit import alias (module page)
      - Atom `[#a]`: owner item atom > module-wide atom
      - Member `[Owner.mem]`: same-module Owner.field (any vis) >
        selective-imported Owner.field (exported owner & exported field)
      - Module-qualified `[qual.sym]`: unit-import `alias.sym` / `modName.sym` (exported only)
      - Package-qualified `[pkg.mod.sym]`: workspace exact lookup (exported only if cross-module;
        any vis if same module)
      - Package-module `[pkg.mod]`: workspace module page lookup -/
def resolveTarget (ws : Workspace) (curMod : ModuleDef) (owner : Option ItemDef)
    (target : LinkTarget) : Option (ScopeTier × ResolvedTarget) :=
  match target with
  | .unqualified name =>
      match resolveInOwner curMod owner name with
      | some hit => some hit
      | none =>
          match findItem curMod name with
          | some it => some (.tierSameModule, .resItem curMod.pkg curMod.modName it)
          | none =>
              match resolveViaSelectiveImports ws curMod.imports name with
              | some hit => some hit
              | none => resolveViaUnitImportAlias ws curMod.imports name
  | .atom a =>
      match owner with
      | some it =>
          if a ∈ it.atoms then
            some (.tierItemAtom, .resAtom curMod.pkg curMod.modName it a)
          else
            match findModuleAtom curMod a with
            | some it2 => some (.tierModuleAtom, .resAtom curMod.pkg curMod.modName it2 a)
            | none => none
      | none =>
          match findModuleAtom curMod a with
          | some it2 => some (.tierModuleAtom, .resAtom curMod.pkg curMod.modName it2 a)
          | none => none
  | .member ownerSym mem =>
      match findItem curMod ownerSym with
      | some it =>
          match findField it mem with
          | some f => some (.tierSameModule, .resField curMod.pkg curMod.modName it f)
          | none => resolveMemberViaSelectiveImports ws curMod.imports ownerSym mem
      | none => resolveMemberViaSelectiveImports ws curMod.imports ownerSym mem
  | .modQualified qual sym =>
      resolveQualifiedViaUnitImports ws curMod.imports qual sym
  | .pkgQualified pkg modName sym =>
      match findModule ws pkg modName with
      | none => none
      | some targetMod =>
          if pkg == curMod.pkg && modName == curMod.modName then
            match findItem targetMod sym with
            | some it => some (.tierSameModule, .resItem pkg modName it)
            | none => none
          else
            match findExportedItem targetMod sym with
            | some it => some (.tierWorkspaceExact, .resItem pkg modName it)
            | none => none
  | .pkgMod pkg modName =>
      match findModule ws pkg modName with
      | some _ => some (.tierWorkspaceExact, .resModule pkg modName)
      | none => none

/-- Full span-level resolver taking code-fence and inline-code exclusion into account. -/
def resolveDocSpan (ws : Workspace) (curMod : ModuleDef) (link : DocLinkSpan) :
    Option (ScopeTier × ResolvedTarget) :=
  if link.inCodeFence || link.inInlineCode then
    none
  else
    resolveTarget ws curMod (findOwnerDecl curMod link) link.target

/-- Relational big-step resolution judgment encoding every shadowing guard explicitly. -/
inductive ResolvesRel (ws : Workspace) (curMod : ModuleDef) (owner : Option ItemDef) :
    LinkTarget → ScopeTier → ResolvedTarget → Prop where
  | rParam {name : SymId} {it : ItemDef} {p : ParamDef} :
      owner = some it →
      findParam it name = some p →
      ResolvesRel ws curMod owner (.unqualified name) .tierParam
        (.resParam curMod.pkg curMod.modName it p)
  | rTypeParam {name : SymId} {it : ItemDef} {tp : TypeParamDef} :
      owner = some it →
      findParam it name = none →
      findTypeParam it name = some tp →
      ResolvesRel ws curMod owner (.unqualified name) .tierTypeParam
        (.resTypeParam curMod.pkg curMod.modName it tp)
  | rField {name : SymId} {it : ItemDef} {f : FieldDef} :
      owner = some it →
      findParam it name = none →
      findTypeParam it name = none →
      findField it name = some f →
      ResolvesRel ws curMod owner (.unqualified name) .tierField
        (.resField curMod.pkg curMod.modName it f)
  | rSameMod {name : SymId} {it : ItemDef} :
      resolveInOwner curMod owner name = none →
      findItem curMod name = some it →
      ResolvesRel ws curMod owner (.unqualified name) .tierSameModule
        (.resItem curMod.pkg curMod.modName it)
  | rSelImp {name : SymId} {res : ResolvedTarget} :
      resolveInOwner curMod owner name = none →
      findItem curMod name = none →
      resolveViaSelectiveImports ws curMod.imports name = some (.tierSelectiveImport, res) →
      ResolvesRel ws curMod owner (.unqualified name) .tierSelectiveImport res
  | rUnitAlias {name : SymId} {res : ResolvedTarget} :
      resolveInOwner curMod owner name = none →
      findItem curMod name = none →
      resolveViaSelectiveImports ws curMod.imports name = none →
      resolveViaUnitImportAlias ws curMod.imports name = some (.tierUnitImport, res) →
      ResolvesRel ws curMod owner (.unqualified name) .tierUnitImport res
  | rItemAtom {a : AtomId} {it : ItemDef} :
      owner = some it →
      a ∈ it.atoms →
      ResolvesRel ws curMod owner (.atom a) .tierItemAtom
        (.resAtom curMod.pkg curMod.modName it a)
  | rModAtom {a : AtomId} {it2 : ItemDef} :
      (∀ it, owner = some it → a ∉ it.atoms) →
      findModuleAtom curMod a = some it2 →
      ResolvesRel ws curMod owner (.atom a) .tierModuleAtom
        (.resAtom curMod.pkg curMod.modName it2 a)
  | rMemberLocal {ownerSym : SymId} {mem : FieldId} {it : ItemDef} {f : FieldDef} :
      findItem curMod ownerSym = some it →
      findField it mem = some f →
      ResolvesRel ws curMod owner (.member ownerSym mem) .tierSameModule
        (.resField curMod.pkg curMod.modName it f)
  | rMemberImp {ownerSym : SymId} {mem : FieldId} {res : ResolvedTarget} :
      (∀ it, findItem curMod ownerSym = some it → findField it mem = none) →
      resolveMemberViaSelectiveImports ws curMod.imports ownerSym mem = some (.tierSelectiveImport, res) →
      ResolvesRel ws curMod owner (.member ownerSym mem) .tierSelectiveImport res
  | rModQual {qual : ModId} {sym : SymId} {res : ResolvedTarget} :
      resolveQualifiedViaUnitImports ws curMod.imports qual sym = some (.tierUnitImport, res) →
      ResolvesRel ws curMod owner (.modQualified qual sym) .tierUnitImport res
  | rPkgQualSame {pkg : PkgId} {modName : ModId} {sym : SymId} {tm : ModuleDef} {it : ItemDef} :
      findModule ws pkg modName = some tm →
      pkg = curMod.pkg →
      modName = curMod.modName →
      findItem tm sym = some it →
      ResolvesRel ws curMod owner (.pkgQualified pkg modName sym) .tierSameModule
        (.resItem pkg modName it)
  | rPkgQualCross {pkg : PkgId} {modName : ModId} {sym : SymId} {tm : ModuleDef} {it : ItemDef} :
      findModule ws pkg modName = some tm →
      (pkg ≠ curMod.pkg ∨ modName ≠ curMod.modName) →
      findExportedItem tm sym = some it →
      ResolvesRel ws curMod owner (.pkgQualified pkg modName sym) .tierWorkspaceExact
        (.resItem pkg modName it)
  | rPkgMod {pkg : PkgId} {modName : ModId} {tm : ModuleDef} :
      findModule ws pkg modName = some tm →
      ResolvesRel ws curMod owner (.pkgMod pkg modName) .tierWorkspaceExact
        (.resModule pkg modName)

/-! ### Helper Tier-Preservation Lemmas for Import Resolvers -/

theorem resolveViaSelectiveImports_tier {ws : Workspace} {imps : List ImportDecl} {sym : SymId}
    {t : ScopeTier} {r : ResolvedTarget}
    (h : resolveViaSelectiveImports ws imps sym = some (t, r)) :
    t = .tierSelectiveImport := by
  induction imps with
  | nil => simp [resolveViaSelectiveImports] at h
  | cons imp rest ih =>
    cases imp with
    | unitAlias _ _ _ _ _ => exact ih h
    | selective pkg modName impSym _ _ =>
      unfold resolveViaSelectiveImports at h
      by_cases heq : (impSym == sym) = true
      · rw [heq] at h; simp at h
        cases hm : findModule ws pkg modName with
        | none => rw [hm] at h; exact ih h
        | some tm =>
          simp only [hm] at h
          cases hi : findExportedItem tm sym with
          | none => rw [hi] at h; exact ih h
          | some it => rw [hi] at h; simp at h; exact h.1.symm
      · simp [heq] at h; exact ih h

theorem resolveViaUnitImportAlias_tier {ws : Workspace} {imps : List ImportDecl} {al : ModId}
    {t : ScopeTier} {r : ResolvedTarget}
    (h : resolveViaUnitImportAlias ws imps al = some (t, r)) :
    t = .tierUnitImport := by
  induction imps with
  | nil => simp [resolveViaUnitImportAlias] at h
  | cons imp rest ih =>
    cases imp with
    | selective _ _ _ _ _ => exact ih h
    | unitAlias pkg modName a _ _ =>
      unfold resolveViaUnitImportAlias at h
      by_cases heq : (a == al) = true
      · rw [heq] at h; simp at h
        cases hm : findModule ws pkg modName with
        | none => rw [hm] at h; exact ih h
        | some _ => rw [hm] at h; simp at h; exact h.1.symm
      · simp [heq] at h; exact ih h

theorem resolveQualifiedViaUnitImports_tier {ws : Workspace} {imps : List ImportDecl}
    {qual : ModId} {sym : SymId} {t : ScopeTier} {r : ResolvedTarget}
    (h : resolveQualifiedViaUnitImports ws imps qual sym = some (t, r)) :
    t = .tierUnitImport := by
  induction imps with
  | nil => simp [resolveQualifiedViaUnitImports] at h
  | cons imp rest ih =>
    cases imp with
    | selective _ _ _ _ _ => exact ih h
    | unitAlias pkg modName al _ _ =>
      unfold resolveQualifiedViaUnitImports at h
      by_cases heq : (al == qual || modName == qual) = true
      · rw [heq] at h; simp at h
        cases hm : findModule ws pkg modName with
        | none => rw [hm] at h; exact ih h
        | some tm =>
          simp only [hm] at h
          cases hi : findExportedItem tm sym with
          | none => rw [hi] at h; exact ih h
          | some _ => rw [hi] at h; simp at h; exact h.1.symm
      · simp [heq] at h; exact ih h

theorem resolveMemberViaSelectiveImports_tier {ws : Workspace} {imps : List ImportDecl}
    {ownerSym : SymId} {mem : FieldId} {t : ScopeTier} {r : ResolvedTarget}
    (h : resolveMemberViaSelectiveImports ws imps ownerSym mem = some (t, r)) :
    t = .tierSelectiveImport := by
  induction imps with
  | nil => simp [resolveMemberViaSelectiveImports] at h
  | cons imp rest ih =>
    cases imp with
    | unitAlias _ _ _ _ _ => exact ih h
    | selective pkg modName impSym _ _ =>
      unfold resolveMemberViaSelectiveImports at h
      by_cases heq : (impSym == ownerSym) = true
      · rw [heq] at h; simp at h
        cases hm : findModule ws pkg modName with
        | none => rw [hm] at h; exact ih h
        | some tm =>
          simp only [hm] at h
          cases hi : findExportedItem tm ownerSym with
          | none => rw [hi] at h; exact ih h
          | some it =>
            simp only [hi] at h
            cases hf : findExportedField it mem with
            | none => rw [hf] at h; exact ih h
            | some _ => rw [hf] at h; simp at h; exact h.1.symm
      · simp [heq] at h; exact ih h

/-- Exact bidirectional soundness and completeness between the inductive big-step
    judgment `ResolvesRel` and the total executable resolver `resolveTarget`. -/
theorem resolvesRel_iff_resolveTarget (ws : Workspace) (curMod : ModuleDef)
    (owner : Option ItemDef) (target : LinkTarget) (tier : ScopeTier) (res : ResolvedTarget) :
    ResolvesRel ws curMod owner target tier res ↔
      resolveTarget ws curMod owner target = some (tier, res) := by
  constructor
  · intro hrel
    cases hrel with
    | rParam ho hp =>
      simp [resolveTarget, resolveInOwner, ho, hp]
    | rTypeParam ho hp htp =>
      simp [resolveTarget, resolveInOwner, ho, hp, htp]
    | rField ho hp htp hf =>
      simp [resolveTarget, resolveInOwner, ho, hp, htp, hf]
    | rSameMod ho hi =>
      simp [resolveTarget, ho, hi]
    | rSelImp ho hi hs =>
      simp [resolveTarget, ho, hi, hs]
    | rUnitAlias ho hi hs hu =>
      simp [resolveTarget, ho, hi, hs, hu]
    | rItemAtom ho ha =>
      simp [resolveTarget, ho, ha]
    | @rModAtom a _ hno ha =>
      cases owner with
      | none => simp [resolveTarget, ha]
      | some it =>
        have hnot : a ∉ it.atoms := hno it rfl
        simp [resolveTarget, hnot, ha]
    | rMemberLocal hi hf =>
      simp [resolveTarget, hi, hf]
    | @rMemberImp ownerSym mem _ hno himp =>
      simp only [resolveTarget]
      cases hi : findItem curMod ownerSym with
      | none => exact himp
      | some it =>
        have hnf := hno it hi
        simp [hnf, himp]
    | rModQual hq =>
      exact hq
    | rPkgQualSame hm hp hmn hi =>
      subst hp; subst hmn
      simp [resolveTarget, hm, hi]
    | @rPkgQualCross pkg modName _ _ _ hm hne hi =>
      simp only [resolveTarget, hm]
      have hcond : ((pkg == curMod.pkg) && (modName == curMod.modName)) = false := by
        cases hne with
        | inl h1 =>
          have hb : (pkg == curMod.pkg) = false := beq_false_of_ne h1
          simp [hb]
        | inr h2 =>
          have hb : (modName == curMod.modName) = false := beq_false_of_ne h2
          simp [hb]
      simp [hcond, hi]
    | rPkgMod hm =>
      simp [resolveTarget, hm]
  · intro hfun
    cases target with
    | unqualified name =>
      simp only [resolveTarget] at hfun
      cases ho : resolveInOwner curMod owner name with
      | some hit =>
        rw [ho] at hfun
        simp at hfun
        subst hfun
        simp only [resolveInOwner] at ho
        cases hown : owner with
        | none => simp [hown] at ho
        | some it =>
          simp only [hown] at ho
          cases hp : findParam it name with
          | some p =>
            rw [hp] at ho; simp at ho
            rcases ho with ⟨rfl, rfl⟩
            exact ResolvesRel.rParam rfl hp
          | none =>
            rw [hp] at ho
            cases htp : findTypeParam it name with
            | some tp =>
              rw [htp] at ho; simp at ho
              rcases ho with ⟨rfl, rfl⟩
              exact ResolvesRel.rTypeParam rfl hp htp
            | none =>
              rw [htp] at ho
              cases hf : findField it name with
              | some f =>
                rw [hf] at ho; simp at ho
                rcases ho with ⟨rfl, rfl⟩
                exact ResolvesRel.rField rfl hp htp hf
              | none =>
                rw [hf] at ho; simp at ho
      | none =>
        rw [ho] at hfun
        cases hi : findItem curMod name with
        | some it =>
          rw [hi] at hfun; simp at hfun
          rcases hfun with ⟨rfl, rfl⟩
          exact ResolvesRel.rSameMod ho hi
        | none =>
          rw [hi] at hfun
          cases hs : resolveViaSelectiveImports ws curMod.imports name with
          | some hit =>
            rw [hs] at hfun; simp at hfun
            subst hfun
            have ht := resolveViaSelectiveImports_tier hs
            subst ht
            exact ResolvesRel.rSelImp ho hi hs
          | none =>
            rw [hs] at hfun
            have ht := resolveViaUnitImportAlias_tier hfun
            subst ht
            exact ResolvesRel.rUnitAlias ho hi hs hfun
    | atom a =>
      simp only [resolveTarget] at hfun
      cases hown : owner with
      | none =>
        simp only [hown] at hfun
        cases hm : findModuleAtom curMod a with
        | none => rw [hm] at hfun; simp at hfun
        | some it2 =>
          rw [hm] at hfun; simp at hfun
          rcases hfun with ⟨rfl, rfl⟩
          exact ResolvesRel.rModAtom (fun _ h => by cases h) hm
      | some it =>
        simp only [hown] at hfun
        by_cases ha : a ∈ it.atoms
        · simp [ha] at hfun
          rcases hfun with ⟨rfl, rfl⟩
          exact ResolvesRel.rItemAtom rfl ha
        · simp [ha] at hfun
          cases hm : findModuleAtom curMod a with
          | none => rw [hm] at hfun; simp at hfun
          | some it2 =>
            rw [hm] at hfun; simp at hfun
            rcases hfun with ⟨rfl, rfl⟩
            exact ResolvesRel.rModAtom (fun it' heq => by cases heq; exact ha) hm
    | member ownerSym mem =>
      simp only [resolveTarget] at hfun
      cases hi : findItem curMod ownerSym with
      | none =>
        rw [hi] at hfun
        have ht := resolveMemberViaSelectiveImports_tier hfun
        subst ht
        exact ResolvesRel.rMemberImp (fun _ h => by rw [hi] at h; cases h) hfun
      | some it =>
        simp only [hi] at hfun
        cases hf : findField it mem with
        | some f =>
          rw [hf] at hfun; simp at hfun
          rcases hfun with ⟨rfl, rfl⟩
          exact ResolvesRel.rMemberLocal hi hf
        | none =>
          rw [hf] at hfun
          have ht := resolveMemberViaSelectiveImports_tier hfun
          subst ht
          exact ResolvesRel.rMemberImp
            (fun it' h => by rw [hi] at h; cases h; exact hf) hfun
    | modQualified qual sym =>
      simp only [resolveTarget] at hfun
      have ht := resolveQualifiedViaUnitImports_tier hfun
      subst ht
      exact ResolvesRel.rModQual hfun
    | pkgQualified pkg modName sym =>
      simp only [resolveTarget] at hfun
      cases hm : findModule ws pkg modName with
      | none => rw [hm] at hfun; simp at hfun
      | some tm =>
        simp only [hm] at hfun
        by_cases hsame : pkg = curMod.pkg ∧ modName = curMod.modName
        · rcases hsame with ⟨hp, hmn⟩
          subst hp; subst hmn
          simp at hfun
          cases hi : findItem tm sym with
          | none => rw [hi] at hfun; simp at hfun
          | some it =>
            rw [hi] at hfun; simp at hfun
            rcases hfun with ⟨rfl, rfl⟩
            exact ResolvesRel.rPkgQualSame hm rfl rfl hi
        · have hcond : ((pkg == curMod.pkg) && (modName == curMod.modName)) = false := by
            cases h1 : (pkg == curMod.pkg) with
            | false => rfl
            | true =>
              cases h2 : (modName == curMod.modName) with
              | false => rfl
              | true =>
                exfalso
                exact hsame ⟨eq_of_beq h1, eq_of_beq h2⟩
          simp [hcond] at hfun
          have hne : pkg ≠ curMod.pkg ∨ modName ≠ curMod.modName := by
            by_cases hp : pkg = curMod.pkg
            · right; intro hmn; exact hsame ⟨hp, hmn⟩
            · left; exact hp
          cases hi : findExportedItem tm sym with
          | none => rw [hi] at hfun; simp at hfun
          | some it =>
            rw [hi] at hfun; simp at hfun
            rcases hfun with ⟨rfl, rfl⟩
            exact ResolvesRel.rPkgQualCross hm hne hi
    | pkgMod pkg modName =>
      simp only [resolveTarget] at hfun
      cases hm : findModule ws pkg modName with
      | none => rw [hm] at hfun; simp at hfun
      | some tm =>
        rw [hm] at hfun; simp at hfun
        rcases hfun with ⟨rfl, rfl⟩
        exact ResolvesRel.rPkgMod hm

/-- Relational determinism: every doc-link target resolves to at most one `(tier, target)`. -/
theorem resolvesRel_deterministic {ws : Workspace} {curMod : ModuleDef} {owner : Option ItemDef}
    {target : LinkTarget} {t1 t2 : ScopeTier} {r1 r2 : ResolvedTarget}
    (h1 : ResolvesRel ws curMod owner target t1 r1)
    (h2 : ResolvesRel ws curMod owner target t2 r2) :
    t1 = t2 ∧ r1 = r2 := by
  have hf1 := (resolvesRel_iff_resolveTarget ws curMod owner target t1 r1).mp h1
  have hf2 := (resolvesRel_iff_resolveTarget ws curMod owner target t2 r2).mp h2
  rw [hf1] at hf2
  simp at hf2
  exact hf2

/-! ### Deterministic Scope Shadowing Hierarchy Theorems -/

/-- Parameter unconditionally shadows type parameters, fields, same-module items, and imports. -/
theorem param_shadows_all_outer (ws : Workspace) (curMod : ModuleDef) (it : ItemDef)
    (name : SymId) (p : ParamDef) (hp : findParam it name = some p) :
    resolveTarget ws curMod (some it) (.unqualified name) =
      some (.tierParam, .resParam curMod.pkg curMod.modName it p) := by
  simp [resolveTarget, resolveInOwner, hp]

/-- Type parameter shadows fields, same-module items, and imports when no parameter matches. -/
theorem typeParam_shadows_field_and_outer (ws : Workspace) (curMod : ModuleDef) (it : ItemDef)
    (name : SymId) (tp : TypeParamDef)
    (hnp : findParam it name = none) (htp : findTypeParam it name = some tp) :
    resolveTarget ws curMod (some it) (.unqualified name) =
      some (.tierTypeParam, .resTypeParam curMod.pkg curMod.modName it tp) := by
  simp [resolveTarget, resolveInOwner, hnp, htp]

/-- Field shadows same-module items and imports when no parameter or type parameter matches. -/
theorem field_shadows_sameModule_and_imports (ws : Workspace) (curMod : ModuleDef) (it : ItemDef)
    (name : SymId) (f : FieldDef)
    (hnp : findParam it name = none) (hntp : findTypeParam it name = none)
    (hf : findField it name = some f) :
    resolveTarget ws curMod (some it) (.unqualified name) =
      some (.tierField, .resField curMod.pkg curMod.modName it f) := by
  simp [resolveTarget, resolveInOwner, hnp, hntp, hf]

/-- Same-module declaration shadows selective imports and unit aliases when not shadowed by owner. -/
theorem sameModule_shadows_imports (ws : Workspace) (curMod : ModuleDef) (owner : Option ItemDef)
    (name : SymId) (it : ItemDef)
    (hno : resolveInOwner curMod owner name = none) (hi : findItem curMod name = some it) :
    resolveTarget ws curMod owner (.unqualified name) =
      some (.tierSameModule, .resItem curMod.pkg curMod.modName it) := by
  simp [resolveTarget, hno, hi]

/-- Selective import shadows unit import alias when not shadowed by owner or same-module item. -/
theorem selectiveImport_shadows_unitAlias (ws : Workspace) (curMod : ModuleDef)
    (owner : Option ItemDef) (name : SymId) (r : ResolvedTarget)
    (hno : resolveInOwner curMod owner name = none)
    (hni : findItem curMod name = none)
    (hs : resolveViaSelectiveImports ws curMod.imports name = some (.tierSelectiveImport, r)) :
    resolveTarget ws curMod owner (.unqualified name) = some (.tierSelectiveImport, r) := by
  simp [resolveTarget, hno, hni, hs]

/-- Item-local `#atom` shadows module-wide `#atom`. -/
theorem itemAtom_shadows_moduleAtom (ws : Workspace) (curMod : ModuleDef) (it : ItemDef)
    (a : AtomId) (ha : a ∈ it.atoms) :
    resolveTarget ws curMod (some it) (.atom a) =
      some (.tierItemAtom, .resAtom curMod.pkg curMod.modName it a) := by
  simp [resolveTarget, ha]

/-- Earlier valid selective import deterministically shadows later selective imports of the same symbol. -/
theorem earlier_selective_import_shadows_later (ws : Workspace)
    (pkg1 : PkgId) (mod1 : ModId) (sym : SymId) (l1 c1 : Nat)
    (rest : List ImportDecl) (tm1 : ModuleDef) (it1 : ItemDef)
    (hm1 : findModule ws pkg1 mod1 = some tm1)
    (hi1 : findExportedItem tm1 sym = some it1) :
    resolveViaSelectiveImports ws (.selective pkg1 mod1 sym l1 c1 :: rest) sym =
      some (.tierSelectiveImport, .resItem pkg1 mod1 it1) := by
  simp [resolveViaSelectiveImports, hm1, hi1]

/-- Earlier valid unit alias deterministically shadows later unit aliases with the same alias name. -/
theorem earlier_unit_alias_shadows_later (ws : Workspace)
    (pkg1 : PkgId) (mod1 : ModId) (al : ModId) (l1 c1 : Nat)
    (rest : List ImportDecl) (tm1 : ModuleDef)
    (hm1 : findModule ws pkg1 mod1 = some tm1) :
    resolveViaUnitImportAlias ws (.unitAlias pkg1 mod1 al l1 c1 :: rest) al =
      some (.tierUnitImport, .resModule pkg1 mod1) := by
  simp [resolveViaUnitImportAlias, hm1]

/-- `//!` module doc comments never attach to an owning declaration. -/
theorem moduleDoc_has_no_owner (m : ModuleDef) (l : DocLinkSpan)
    (hk : l.commentKind = .moduleDoc) :
    findOwnerDecl m l = none := by
  simp [findOwnerDecl, hk]

/-! ### Cross-Package Visibility Isolation & Target Existence Theorems -/

theorem findExportedItem_is_exported {m : ModuleDef} {name : SymId} {it : ItemDef}
    (h : findExportedItem m name = some it) :
    it ∈ m.items ∧ it.name = name ∧ it.vis = .exported := by
  unfold findExportedItem at h
  cases hi : findItem m name with
  | none => rw [hi] at h; cases h
  | some it' =>
    simp only [hi] at h
    cases hv : (it'.vis == .exported) with
    | false => rw [hv] at h; cases h
    | true =>
      rw [hv] at h
      simp at h
      subst h
      have hmem := findFirst_mem hi
      have hp := findFirst_pred hi
      exact ⟨hmem, of_decide_eq_true hp, eq_of_beq hv⟩

theorem findExportedField_is_exported {it : ItemDef} {name : FieldId} {f : FieldDef}
    (h : findExportedField it name = some f) :
    f ∈ it.fields ∧ f.name = name ∧ f.vis = .exported := by
  unfold findExportedField at h
  cases hf : findField it name with
  | none => rw [hf] at h; cases h
  | some f' =>
    simp only [hf] at h
    cases hv : (f'.vis == .exported) with
    | false => rw [hv] at h; cases h
    | true =>
      rw [hv] at h
      simp at h
      subst h
      have hfp := findFirst_pred hf; exact ⟨findFirst_mem hf, of_decide_eq_true hfp, eq_of_beq hv⟩

theorem findModule_mem {ws : Workspace} {pkg : PkgId} {modName : ModId} {m : ModuleDef}
    (h : findModule ws pkg modName = some m) :
    m ∈ ws.modules ∧ m.pkg = pkg ∧ m.modName = modName := by
  unfold findModule at h
  have hmem := findFirst_mem h
  have hfp := findFirst_pred h
  have hp := of_decide_eq_true hfp
  exact ⟨hmem, hp.1, hp.2⟩

/-- Target existence predicate: a `ResolvedTarget` refers to an actual existing entity in `ws`. -/
def TargetExistsIn (ws : Workspace) : ResolvedTarget → Prop
  | .resParam pkg modName it p =>
      ∃ m ∈ ws.modules, m.pkg = pkg ∧ m.modName = modName ∧ it ∈ m.items ∧ p ∈ it.params
  | .resTypeParam pkg modName it tp =>
      ∃ m ∈ ws.modules, m.pkg = pkg ∧ m.modName = modName ∧ it ∈ m.items ∧ tp ∈ it.typeParams
  | .resField pkg modName it f =>
      ∃ m ∈ ws.modules, m.pkg = pkg ∧ m.modName = modName ∧ it ∈ m.items ∧ f ∈ it.fields
  | .resAtom pkg modName it a =>
      ∃ m ∈ ws.modules, m.pkg = pkg ∧ m.modName = modName ∧ it ∈ m.items ∧ a ∈ it.atoms
  | .resItem pkg modName it =>
      ∃ m ∈ ws.modules, m.pkg = pkg ∧ m.modName = modName ∧ it ∈ m.items
  | .resModule pkg modName =>
      ∃ m ∈ ws.modules, m.pkg = pkg ∧ m.modName = modName

theorem resolveViaSelectiveImports_exists {ws : Workspace} {imps : List ImportDecl} {sym : SymId}
    {t : ScopeTier} {r : ResolvedTarget}
    (h : resolveViaSelectiveImports ws imps sym = some (t, r)) :
    TargetExistsIn ws r ∧ (∀ p m it, r = .resItem p m it → it.vis = .exported) := by
  induction imps with
  | nil => simp [resolveViaSelectiveImports] at h
  | cons imp rest ih =>
    cases imp with
    | unitAlias _ _ _ _ _ => exact ih h
    | selective pkg modName impSym _ _ =>
      unfold resolveViaSelectiveImports at h
      by_cases heq : (impSym == sym) = true
      · rw [heq] at h; simp at h
        cases hm : findModule ws pkg modName with
        | none => rw [hm] at h; exact ih h
        | some tm =>
          simp only [hm] at h
          cases hi : findExportedItem tm sym with
          | none => rw [hi] at h; exact ih h
          | some it =>
            rw [hi] at h; simp at h
            rcases h with ⟨_, rfl⟩
            rcases findModule_mem hm with ⟨hmm, hmp, hmn⟩
            rcases findExportedItem_is_exported hi with ⟨him, _, hvis⟩
            refine ⟨⟨tm, hmm, hmp, hmn, him⟩, ?_⟩
            intro _ _ _ heq'
            cases heq'
            exact hvis
      · simp [heq] at h; exact ih h

theorem resolveViaUnitImportAlias_exists {ws : Workspace} {imps : List ImportDecl} {al : ModId}
    {t : ScopeTier} {r : ResolvedTarget}
    (h : resolveViaUnitImportAlias ws imps al = some (t, r)) :
    TargetExistsIn ws r := by
  induction imps with
  | nil => simp [resolveViaUnitImportAlias] at h
  | cons imp rest ih =>
    cases imp with
    | selective _ _ _ _ _ => exact ih h
    | unitAlias pkg modName a _ _ =>
      unfold resolveViaUnitImportAlias at h
      by_cases heq : (a == al) = true
      · rw [heq] at h; simp at h
        cases hm : findModule ws pkg modName with
        | none => rw [hm] at h; exact ih h
        | some tm =>
          rw [hm] at h; simp at h
          rcases h with ⟨_, rfl⟩
          rcases findModule_mem hm with ⟨hmm, hmp, hmn⟩
          exact ⟨tm, hmm, hmp, hmn⟩
      · simp [heq] at h; exact ih h

theorem resolveQualifiedViaUnitImports_exists {ws : Workspace} {imps : List ImportDecl}
    {qual : ModId} {sym : SymId} {t : ScopeTier} {r : ResolvedTarget}
    (h : resolveQualifiedViaUnitImports ws imps qual sym = some (t, r)) :
    TargetExistsIn ws r ∧ (∀ p m it, r = .resItem p m it → it.vis = .exported) := by
  induction imps with
  | nil => simp [resolveQualifiedViaUnitImports] at h
  | cons imp rest ih =>
    cases imp with
    | selective _ _ _ _ _ => exact ih h
    | unitAlias pkg modName al _ _ =>
      unfold resolveQualifiedViaUnitImports at h
      by_cases heq : (al == qual || modName == qual) = true
      · rw [heq] at h; simp at h
        cases hm : findModule ws pkg modName with
        | none => rw [hm] at h; exact ih h
        | some tm =>
          simp only [hm] at h
          cases hi : findExportedItem tm sym with
          | none => rw [hi] at h; exact ih h
          | some it =>
            rw [hi] at h; simp at h
            rcases h with ⟨_, rfl⟩
            rcases findModule_mem hm with ⟨hmm, hmp, hmn⟩
            rcases findExportedItem_is_exported hi with ⟨him, _, hvis⟩
            refine ⟨⟨tm, hmm, hmp, hmn, him⟩, ?_⟩
            intro _ _ _ heq'
            cases heq'
            exact hvis
      · simp [heq] at h; exact ih h

theorem resolveMemberViaSelectiveImports_exists {ws : Workspace} {imps : List ImportDecl}
    {ownerSym : SymId} {mem : FieldId} {t : ScopeTier} {r : ResolvedTarget}
    (h : resolveMemberViaSelectiveImports ws imps ownerSym mem = some (t, r)) :
    TargetExistsIn ws r ∧
      (∀ p m it f, r = .resField p m it f → it.vis = .exported ∧ f.vis = .exported) := by
  induction imps with
  | nil => simp [resolveMemberViaSelectiveImports] at h
  | cons imp rest ih =>
    cases imp with
    | unitAlias _ _ _ _ _ => exact ih h
    | selective pkg modName impSym _ _ =>
      unfold resolveMemberViaSelectiveImports at h
      by_cases heq : (impSym == ownerSym) = true
      · rw [heq] at h; simp at h
        cases hm : findModule ws pkg modName with
        | none => rw [hm] at h; exact ih h
        | some tm =>
          simp only [hm] at h
          cases hi : findExportedItem tm ownerSym with
          | none => rw [hi] at h; exact ih h
          | some it =>
            simp only [hi] at h
            cases hf : findExportedField it mem with
            | none => rw [hf] at h; exact ih h
            | some f =>
              rw [hf] at h; simp at h
              rcases h with ⟨_, rfl⟩
              rcases findModule_mem hm with ⟨hmm, hmp, hmn⟩
              rcases findExportedItem_is_exported hi with ⟨him, _, hvis⟩
              rcases findExportedField_is_exported hf with ⟨hfm, _, hfvis⟩
              refine ⟨⟨tm, hmm, hmp, hmn, him, hfm⟩, ?_⟩
              intro _ _ _ _ heq'
              cases heq'
              exact ⟨hvis, hfvis⟩
      · simp [heq] at h; exact ih h

/-- Every resolved target exists in `ws` (assuming `curMod ∈ ws.modules` and any `owner`
    belongs to `curMod.items`). -/
theorem resolved_target_exists_in_workspace {ws : Workspace} {curMod : ModuleDef}
    {owner : Option ItemDef} {target : LinkTarget} {tier : ScopeTier} {res : ResolvedTarget}
    (hcm : curMod ∈ ws.modules)
    (hown : ∀ it, owner = some it → it ∈ curMod.items)
    (hres : resolveTarget ws curMod owner target = some (tier, res)) :
    TargetExistsIn ws res := by
  have hrel := (resolvesRel_iff_resolveTarget ws curMod owner target tier res).mpr hres
  cases hrel with
  | rParam ho hp =>
    exact ⟨curMod, hcm, rfl, rfl, hown _ ho, findFirst_mem hp⟩
  | rTypeParam ho _ htp =>
    exact ⟨curMod, hcm, rfl, rfl, hown _ ho, findFirst_mem htp⟩
  | rField ho _ _ hf =>
    exact ⟨curMod, hcm, rfl, rfl, hown _ ho, findFirst_mem hf⟩
  | rSameMod _ hi =>
    exact ⟨curMod, hcm, rfl, rfl, findFirst_mem hi⟩
  | rSelImp _ _ hs =>
    exact (resolveViaSelectiveImports_exists hs).1
  | rUnitAlias _ _ _ hu =>
    exact resolveViaUnitImportAlias_exists hu
  | rItemAtom ho ha =>
    exact ⟨curMod, hcm, rfl, rfl, hown _ ho, ha⟩
  | rModAtom _ hm =>
    unfold findModuleAtom at hm
    have hfp := findFirst_pred hm
    exact ⟨curMod, hcm, rfl, rfl, findFirst_mem hm, of_decide_eq_true hfp⟩
  | rMemberLocal hi hf =>
    exact ⟨curMod, hcm, rfl, rfl, findFirst_mem hi, findFirst_mem hf⟩
  | rMemberImp _ himp =>
    exact (resolveMemberViaSelectiveImports_exists himp).1
  | rModQual hq =>
    exact (resolveQualifiedViaUnitImports_exists hq).1
  | rPkgQualSame hm _ _ hi =>
    rcases findModule_mem hm with ⟨hmm, hmp, hmn⟩
    exact ⟨_, hmm, hmp, hmn, findFirst_mem hi⟩
  | rPkgQualCross hm _ hi =>
    rcases findModule_mem hm with ⟨hmm, hmp, hmn⟩
    rcases findExportedItem_is_exported hi with ⟨him, _, _⟩
    exact ⟨_, hmm, hmp, hmn, him⟩
  | rPkgMod hm =>
    rcases findModule_mem hm with ⟨hmm, hmp, hmn⟩
    exact ⟨_, hmm, hmp, hmn⟩

theorem resolveViaUnitImportAlias_is_module {ws : Workspace} {imps : List ImportDecl} {al : ModId}
    {t : ScopeTier} {r : ResolvedTarget}
    (h : resolveViaUnitImportAlias ws imps al = some (t, r)) :
    ∃ p m, r = .resModule p m := by
  induction imps with
  | nil => simp [resolveViaUnitImportAlias] at h
  | cons imp rest ih =>
    cases imp with
    | selective _ _ _ _ _ => exact ih h
    | unitAlias p m a _ _ =>
      unfold resolveViaUnitImportAlias at h
      by_cases heq : (a == al) = true
      · rw [heq] at h; simp at h
        cases hm : findModule ws p m with
        | none => simp only [hm] at h; exact ih h
        | some _ => simp only [hm] at h; simp at h; exact ⟨p, m, h.2.symm⟩
      · simp [heq] at h; exact ih h

theorem resolveMemberViaSelectiveImports_is_field {ws : Workspace} {imps : List ImportDecl}
    {ownerSym : SymId} {mem : FieldId} {t : ScopeTier} {r : ResolvedTarget}
    (h : resolveMemberViaSelectiveImports ws imps ownerSym mem = some (t, r)) :
    ∃ p m it f, r = .resField p m it f := by
  induction imps with
  | nil => simp [resolveMemberViaSelectiveImports] at h
  | cons imp rest ih =>
    cases imp with
    | unitAlias _ _ _ _ _ => exact ih h
    | selective p m impSym _ _ =>
      unfold resolveMemberViaSelectiveImports at h
      by_cases heq : (impSym == ownerSym) = true
      · rw [heq] at h; simp at h
        cases hm : findModule ws p m with
        | none => simp only [hm] at h; exact ih h
        | some tm =>
          simp only [hm] at h
          cases hi : findExportedItem tm ownerSym with
          | none => simp only [hi] at h; exact ih h
          | some it =>
            simp only [hi] at h
            cases hf : findExportedField it mem with
            | none => simp only [hf] at h; exact ih h
            | some f => simp only [hf] at h; simp at h; exact ⟨p, m, it, f, h.2.symm⟩
      · simp [heq] at h; exact ih h

/-- Cross-module visibility isolation: whenever a target resolves to an item in a
    different module `(pkg, modName) ≠ (curMod.pkg, curMod.modName)`, that item
    is strictly `.exported` (never `.localOnly`). -/
theorem cross_module_never_resolves_local {ws : Workspace} {curMod : ModuleDef}
    {owner : Option ItemDef} {target : LinkTarget} {tier : ScopeTier}
    {pkg : PkgId} {modName : ModId} {it : ItemDef}
    (hres : resolveTarget ws curMod owner target = some (tier, .resItem pkg modName it))
    (hdiff : pkg ≠ curMod.pkg ∨ modName ≠ curMod.modName) :
    it.vis = .exported := by
  have hrel := (resolvesRel_iff_resolveTarget ws curMod owner target tier (.resItem pkg modName it)).mpr hres
  cases hrel with
  | rSameMod _ _ =>
    cases hdiff with
    | inl h => exact absurd rfl h
    | inr h => exact absurd rfl h
  | rSelImp _ _ hs =>
    exact (resolveViaSelectiveImports_exists hs).2 pkg modName it rfl
  | rUnitAlias _ _ _ hu =>
    rcases resolveViaUnitImportAlias_is_module hu with ⟨_, _, hmod⟩
    cases hmod
  | rMemberImp _ himp =>
    rcases resolveMemberViaSelectiveImports_is_field himp with ⟨_, _, _, _, hf⟩
    cases hf
  | rModQual hq =>
    exact (resolveQualifiedViaUnitImports_exists hq).2 pkg modName it rfl
  | rPkgQualSame _ hp hmn _ =>
    cases hdiff with
    | inl h => exact absurd hp h
    | inr h => exact absurd hmn h
  | rPkgQualCross _ _ hi =>
    exact (findExportedItem_is_exported hi).2.2

/-- Same-module local visibility: a `localOnly` declaration remains resolvable within
    its own module (when not shadowed by an owner param/typeParam/field). -/
theorem same_module_resolves_local (ws : Workspace) (curMod : ModuleDef) (owner : Option ItemDef)
    (it : ItemDef) (hno : resolveInOwner curMod owner it.name = none)
    (hi : findItem curMod it.name = some it) :
    resolveTarget ws curMod owner (.unqualified it.name) =
      some (.tierSameModule, .resItem curMod.pkg curMod.modName it) := by
  exact sameModule_shadows_imports ws curMod owner it.name it hno hi

/-! ## Part 4: LSP Go-to-Definition, Hover & DocumentLink Soundness and Consistency -/

/-- LSP definition location mirroring `DocLinkLocation` in `doc_links_resolve.zed`. -/
structure LspLocation where
  pkg : PkgId
  modName : ModId
  line : LineNo
  col : ColNo
  deriving DecidableEq, Repr

/-- LSP hover payload mirroring `DocLinkHover` / `format_symbol_hover_md`. -/
structure LspHoverPayload where
  sigId : Nat
  docSummaryId : Option Nat
  kind : SymKind
  deriving DecidableEq, Repr

/-- LSP `textDocument/documentLink` item mirroring `DocLinkItem`. -/
structure LspDocumentLink where
  srcLine : LineNo
  targetLoc : LspLocation
  tooltipSig : Nat
  deriving DecidableEq, Repr

/-- Canonical LSP definition location derived from a `ResolvedTarget`. -/
def targetToLspLocation : ResolvedTarget → LspLocation
  | .resParam pkg modName _ p => ⟨pkg, modName, p.line, p.col⟩
  | .resTypeParam pkg modName _ tp => ⟨pkg, modName, tp.line, tp.col⟩
  | .resField pkg modName _ f => ⟨pkg, modName, f.line, f.col⟩
  | .resAtom pkg modName owner _ => ⟨pkg, modName, owner.startLine, owner.col⟩
  | .resItem pkg modName it => ⟨pkg, modName, it.startLine, it.col⟩
  | .resModule pkg modName => ⟨pkg, modName, 0, 0⟩

/-- Canonical hover payload derived from a `ResolvedTarget` (shared by source-code hover
    and intra-doc link hover so both produce identical Markdown). -/
def targetToLspHover : ResolvedTarget → LspHoverPayload
  | .resParam _ _ _ p => ⟨p.sigId, none, .param⟩
  | .resTypeParam _ _ _ tp => ⟨tp.sigId, none, .typeParam⟩
  | .resField _ _ _ f => ⟨f.sigId, none, .field⟩
  | .resAtom _ _ owner _ => ⟨owner.sigId, owner.docSummaryId, .atomDecl⟩
  | .resItem _ _ it => ⟨it.sigId, it.docSummaryId, it.kind⟩
  | .resModule pkg modName => ⟨pkg * 1000 + modName, none, .modRef⟩

/-- Source-code hover on a known resolved symbol (identical to `targetToLspHover`). -/
def sourceCodeHover (res : ResolvedTarget) : LspHoverPayload :=
  targetToLspHover res

/-- LSP `textDocument/definition` for an intra-doc `[symbol]` link. -/
def lspDefinition (ws : Workspace) (curMod : ModuleDef) (link : DocLinkSpan) :
    Option LspLocation :=
  match resolveDocSpan ws curMod link with
  | some (_, res) => some (targetToLspLocation res)
  | none => none

/-- LSP `textDocument/hover` for an intra-doc `[symbol]` link. -/
def lspHover (ws : Workspace) (curMod : ModuleDef) (link : DocLinkSpan) :
    Option LspHoverPayload :=
  match resolveDocSpan ws curMod link with
  | some (_, res) => some (targetToLspHover res)
  | none => none

/-- LSP `textDocument/documentLink` for an intra-doc `[symbol]` link. -/
def lspDocumentLink (ws : Workspace) (curMod : ModuleDef) (link : DocLinkSpan) :
    Option LspDocumentLink :=
  match resolveDocSpan ws curMod link with
  | some (_, res) =>
      some ⟨link.srcLine, targetToLspLocation res, (targetToLspHover res).sigId⟩
  | none => none

/-- A `LspLocation` is valid in `ws` when its target module exists in `ws` and its `(line, col)`
    corresponds to an actual declaration, parameter, type parameter, field, or module root (0, 0). -/
def ValidLocation (ws : Workspace) (loc : LspLocation) : Prop :=
  ∃ m ∈ ws.modules, m.pkg = loc.pkg ∧ m.modName = loc.modName ∧
    ((loc.line = 0 ∧ loc.col = 0) ∨
     (∃ it ∈ m.items,
       (it.startLine = loc.line ∧ it.col = loc.col) ∨
       (∃ p ∈ it.params, p.line = loc.line ∧ p.col = loc.col) ∨
       (∃ tp ∈ it.typeParams, tp.line = loc.line ∧ tp.col = loc.col) ∨
       (∃ f ∈ it.fields, f.line = loc.line ∧ f.col = loc.col)))

/-- Domain equivalence: LSP go-to-definition succeeds if and only if LSP hover succeeds. -/
theorem lsp_def_hover_domain_equiv (ws : Workspace) (curMod : ModuleDef) (link : DocLinkSpan) :
    (lspDefinition ws curMod link).isSome ↔ (lspHover ws curMod link).isSome := by
  unfold lspDefinition lspHover
  cases resolveDocSpan ws curMod link <;> simp

/-- Domain equivalence: LSP go-to-definition succeeds if and only if `documentLink` succeeds. -/
theorem lsp_def_doclink_domain_equiv (ws : Workspace) (curMod : ModuleDef) (link : DocLinkSpan) :
    (lspDefinition ws curMod link).isSome ↔ (lspDocumentLink ws curMod link).isSome := by
  unfold lspDefinition lspDocumentLink
  cases resolveDocSpan ws curMod link <;> simp

/-- Consistency: whenever LSP go-to-definition and hover succeed on `link`, they both
    derive from the exact same canonical `ResolvedTarget` (zero drift). -/
theorem lsp_def_hover_target_consistent {ws : Workspace} {curMod : ModuleDef} {link : DocLinkSpan}
    {loc : LspLocation} {hov : LspHoverPayload}
    (hdef : lspDefinition ws curMod link = some loc)
    (hhov : lspHover ws curMod link = some hov) :
    ∃ tier res,
      resolveDocSpan ws curMod link = some (tier, res) ∧
      loc = targetToLspLocation res ∧
      hov = targetToLspHover res ∧
      hov = sourceCodeHover res := by
  unfold lspDefinition at hdef
  unfold lspHover at hhov
  cases hres : resolveDocSpan ws curMod link with
  | none => rw [hres] at hdef; cases hdef
  | some tr =>
    rcases tr with ⟨tier, res⟩
    rw [hres] at hdef hhov
    simp at hdef hhov
    exact ⟨tier, res, rfl, hdef.symm, hhov.symm, hhov.symm⟩

/-- `documentLink` target location is always identical to `lspDefinition`. -/
theorem lsp_doclink_target_eq_def {ws : Workspace} {curMod : ModuleDef} {link : DocLinkSpan}
    {dl : LspDocumentLink}
    (hdl : lspDocumentLink ws curMod link = some dl) :
    lspDefinition ws curMod link = some dl.targetLoc := by
  unfold lspDocumentLink at hdl
  unfold lspDefinition
  cases hres : resolveDocSpan ws curMod link with
  | none => rw [hres] at hdl; cases hdl
  | some tr =>
    rcases tr with ⟨tier, res⟩
    rw [hres] at hdl
    simp at hdl
    rw [← hdl]

/-- Every `findOwnerDecl` hit belongs to `curMod.items`. -/
theorem findOwnerDecl_mem {curMod : ModuleDef} {link : DocLinkSpan} {it : ItemDef}
    (h : findOwnerDecl curMod link = some it) : it ∈ curMod.items := by
  unfold findOwnerDecl at h
  cases hk : link.commentKind with
  | moduleDoc => rw [hk] at h; cases h
  | itemDoc => rw [hk] at h; exact findFirst_mem h

/-- Zero dangling LSP definitions: every `lspDefinition` result points to an actual
    existing module and declaration/parameter/field line in `ws`. -/
theorem lsp_def_never_dangles {ws : Workspace} {curMod : ModuleDef} {link : DocLinkSpan}
    {loc : LspLocation}
    (hcm : curMod ∈ ws.modules)
    (hdef : lspDefinition ws curMod link = some loc) :
    ValidLocation ws loc := by
  unfold lspDefinition at hdef
  cases hspan : resolveDocSpan ws curMod link with
  | none => rw [hspan] at hdef; cases hdef
  | some tr =>
    rcases tr with ⟨tier, res⟩
    rw [hspan] at hdef
    simp at hdef
    subst hdef
    unfold resolveDocSpan at hspan
    cases hc : (link.inCodeFence || link.inInlineCode) with
    | true => rw [hc] at hspan; simp at hspan
    | false =>
      rw [hc] at hspan
      simp at hspan
      have hex : TargetExistsIn ws res :=
        resolved_target_exists_in_workspace hcm
          (fun it ho => findOwnerDecl_mem ho) hspan
      cases res with
      | resParam pkg modName it p =>
        rcases hex with ⟨m, hm, hp, hmn, hit, hpm⟩
        exact ⟨m, hm, hp, hmn, Or.inr ⟨it, hit, Or.inr (Or.inl ⟨p, hpm, rfl, rfl⟩)⟩⟩
      | resTypeParam pkg modName it tp =>
        rcases hex with ⟨m, hm, hp, hmn, hit, htpm⟩
        exact ⟨m, hm, hp, hmn, Or.inr ⟨it, hit, Or.inr (Or.inr (Or.inl ⟨tp, htpm, rfl, rfl⟩))⟩⟩
      | resField pkg modName it f =>
        rcases hex with ⟨m, hm, hp, hmn, hit, hfm⟩
        exact ⟨m, hm, hp, hmn, Or.inr ⟨it, hit, Or.inr (Or.inr (Or.inr ⟨f, hfm, rfl, rfl⟩))⟩⟩
      | resAtom pkg modName owner a =>
        rcases hex with ⟨m, hm, hp, hmn, hit, _⟩
        exact ⟨m, hm, hp, hmn, Or.inr ⟨owner, hit, Or.inl ⟨rfl, rfl⟩⟩⟩
      | resItem pkg modName it =>
        rcases hex with ⟨m, hm, hp, hmn, hit⟩
        exact ⟨m, hm, hp, hmn, Or.inr ⟨it, hit, Or.inl ⟨rfl, rfl⟩⟩⟩
      | resModule pkg modName =>
        rcases hex with ⟨m, hm, hp, hmn⟩
        exact ⟨m, hm, hp, hmn, Or.inl ⟨rfl, rfl⟩⟩

/-- Links inside code fences or inline code never trigger LSP definition, hover, or documentLink. -/
theorem lsp_code_context_returns_none (ws : Workspace) (curMod : ModuleDef) (link : DocLinkSpan)
    (hcode : link.inCodeFence = true ∨ link.inInlineCode = true) :
    lspDefinition ws curMod link = none ∧
    lspHover ws curMod link = none ∧
    lspDocumentLink ws curMod link = none := by
  have hb : (link.inCodeFence || link.inInlineCode) = true := by
    cases hcode with
    | inl h => simp [h]
    | inr h => simp [h]
  simp [lspDefinition, lspHover, lspDocumentLink, resolveDocSpan, hb]

/-! ## Part 5: HTML Doc Compiler (`docs/site/api/`) Path-Safe Segments, Anchors & Uniqueness -/

/-- ASCII character class for path-safe filename/anchor segments matching `safe_path_segment`
    in `zed/selfhost/driver/doc_site/links.zed`: `[A-Za-z0-9_-]`. -/
def isSafeNonDotChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') ||
  ('0' ≤ c && c ≤ '9') || c == '_' || c == '-'

/-- Character allowed inside a sanitized path segment (`[A-Za-z0-9_.-]`). -/
def isSafeSegChar (c : Char) : Bool :=
  isSafeNonDotChar c || c == '.'

/-- First pass of `safe_path_segment`: maps disallowed characters to `'-'`, drops leading `'.'`,
    and collapses consecutive `'.'` so `".."` can never appear. -/
def sanitizePass (emittedAny prevDot : Bool) : List Char → List Char
  | [] => []
  | c :: rest =>
      if c == '.' then
        if emittedAny && !prevDot then
          '.' :: sanitizePass true true rest
        else
          sanitizePass emittedAny prevDot rest
      else
        let outC := if isSafeNonDotChar c then c else '-'
        outC :: sanitizePass true false rest

/-- Strip trailing dots from a reversed/forward character list. -/
def stripTrailingDots : List Char → List Char
  | [] => []
  | c :: rest =>
      let r := stripTrailingDots rest
      match r with
      | [] => if c == '.' then [] else [c]
      | _ => c :: r

/-- Complete path-safe segment sanitizer mirroring `safe_path_segment` in `doc_site/links.zed`. -/
def sanitizeSegChars (cs : List Char) : List Char :=
  let cleaned := stripTrailingDots (sanitizePass false false cs)
  if cleaned.isEmpty then ['i', 't', 'e', 'm'] else cleaned

/-- No adjacent `'.'` characters (excludes `".."` path traversal). -/
inductive NoDoubleDot : List Char → Prop where
  | nil : NoDoubleDot []
  | single (c : Char) : NoDoubleDot [c]
  | cons {a b : Char} {rest : List Char} :
      ¬ (a = '.' ∧ b = '.') → NoDoubleDot (b :: rest) → NoDoubleDot (a :: b :: rest)

/-- No leading dot. -/
def NoLeadingDot : List Char → Prop
  | [] => True
  | c :: _ => c ≠ '.'

/-- No trailing dot. -/
def NoTrailingDot : List Char → Prop
  | [] => True
  | [c] => c ≠ '.'
  | _ :: b :: rest => NoTrailingDot (b :: rest)

/-- Full path-safety specification for a `docs/site/api/modules/<pkg>/<mod>.html` segment. -/
structure SafeSegment (cs : List Char) : Prop where
  nonEmpty : cs ≠ []
  allSafe : ∀ c ∈ cs, isSafeSegChar c = true
  noDoubleDot : NoDoubleDot cs
  noLeadingDot : NoLeadingDot cs
  noTrailingDot : NoTrailingDot cs

theorem sanitizePass_allSafe (emittedAny prevDot : Bool) (cs : List Char) :
    ∀ c ∈ sanitizePass emittedAny prevDot cs, isSafeSegChar c = true := by
  induction cs generalizing emittedAny prevDot with
  | nil => intro c hc; cases hc
  | cons ch rest ih =>
    intro c hc
    unfold sanitizePass at hc
    by_cases hdot : (ch == '.') = true
    · rw [hdot] at hc; simp at hc
      by_cases hcond : emittedAny = true ∧ prevDot = false
      · simp [hcond] at hc
        rcases hc with rfl | hrest
        · rfl
        · exact ih true true c hrest
      · simp [hcond] at hc
        exact ih emittedAny prevDot c hc
    · simp [hdot] at hc
      rcases hc with rfl | hrest
      · cases hsn : isSafeNonDotChar ch with
        | false => simp [isSafeSegChar]; rfl
        | true => simp [isSafeSegChar, hsn]
      · exact ih true false c hrest

theorem sanitizePass_noLeadingDot_when_false (prevDot : Bool) (cs : List Char) :
    NoLeadingDot (sanitizePass false prevDot cs) := by
  induction cs with
  | nil => trivial
  | cons ch rest ih =>
    unfold sanitizePass
    by_cases hdot : (ch == '.') = true
    · simp [hdot]; exact ih
    · simp [hdot]
      cases hsn : isSafeNonDotChar ch with
      | false => intro h; cases h
      | true =>
        intro heq
        subst heq
        simp [isSafeNonDotChar] at hsn

theorem sanitizePass_noLeadingDot_when_prevDot (emittedAny : Bool) (cs : List Char) :
    NoLeadingDot (sanitizePass emittedAny true cs) := by
  induction cs with
  | nil => trivial
  | cons ch rest ih =>
    unfold sanitizePass
    by_cases hdot : (ch == '.') = true
    · simp [hdot]; exact ih
    · simp [hdot]
      cases hsn : isSafeNonDotChar ch with
      | false => intro h; cases h
      | true =>
        intro heq
        subst heq
        simp [isSafeNonDotChar] at hsn

theorem sanitizePass_noDoubleDot (emittedAny prevDot : Bool) (cs : List Char) :
    NoDoubleDot (sanitizePass emittedAny prevDot cs) := by
  induction cs generalizing emittedAny prevDot with
  | nil => exact NoDoubleDot.nil
  | cons ch rest ih =>
    unfold sanitizePass
    by_cases hdot : (ch == '.') = true
    · rw [hdot]; simp
      by_cases hcond : emittedAny = true ∧ prevDot = false
      · simp [hcond]
        have htail := ih true true
        have hnl := sanitizePass_noLeadingDot_when_prevDot true rest
        cases hsp : sanitizePass true true rest with
        | nil => exact NoDoubleDot.single '.'
        | cons b bs =>
          rw [hsp] at htail hnl
          apply NoDoubleDot.cons
          · intro hboth; exact hnl hboth.2
          · exact htail
      · simp [hcond]; exact ih emittedAny prevDot
    · simp [hdot]
      have htail := ih true false
      have hne : (if isSafeNonDotChar ch = true then ch else '-') ≠ '.' := by
        cases hsn : isSafeNonDotChar ch with
        | false => intro h; cases h
        | true =>
          intro heq; subst heq; simp [isSafeNonDotChar] at hsn
      cases hsp : sanitizePass true false rest with
      | nil => exact NoDoubleDot.single _
      | cons b bs =>
        rw [hsp] at htail
        apply NoDoubleDot.cons
        · intro hboth; exact hne hboth.1
        · exact htail

theorem stripTrailingDots_subset (cs : List Char) :
    ∀ c ∈ stripTrailingDots cs, c ∈ cs := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons a rest ih =>
    intro c hc
    unfold stripTrailingDots at hc
    cases hr : stripTrailingDots rest with
    | nil =>
      rw [hr] at hc
      by_cases hd : (a == '.') = true
      · simp [hd] at hc
      · simp [hd] at hc
        subst hc
        exact List.Mem.head rest
    | cons b bs =>
      rw [hr] at hc
      cases hc with
      | head => exact List.Mem.head rest
      | tail _ hmem =>
        apply List.Mem.tail
        apply ih
        rw [hr]
        exact hmem

theorem stripTrailingDots_noTrailingDot (cs : List Char) :
    NoTrailingDot (stripTrailingDots cs) := by
  induction cs with
  | nil => trivial
  | cons a rest ih =>
    unfold stripTrailingDots
    cases hr : stripTrailingDots rest with
    | nil =>
      by_cases hd : (a == '.') = true
      · simp [hd, NoTrailingDot]
      · simp [hd, NoTrailingDot]
        intro heq
        subst heq
        simp at hd
    | cons b bs =>
      rw [hr] at ih
      exact ih

theorem stripTrailingDots_noLeadingDot (cs : List Char) (h : NoLeadingDot cs) :
    NoLeadingDot (stripTrailingDots cs) := by
  cases cs with
  | nil => trivial
  | cons a rest =>
    unfold stripTrailingDots
    cases stripTrailingDots rest with
    | nil =>
      by_cases hd : (a == '.') = true
      · simp [hd, NoLeadingDot]
      · simp [hd, NoLeadingDot]; exact h
    | cons b bs =>
      exact h

theorem stripTrailingDots_head_eq (cs : List Char) (c : Char) (tl : List Char)
    (h : stripTrailingDots cs = c :: tl) :
    ∃ rest, cs = c :: rest := by
  cases cs with
  | nil => simp [stripTrailingDots] at h
  | cons a rest =>
    unfold stripTrailingDots at h
    cases hr : stripTrailingDots rest with
    | nil =>
      rw [hr] at h
      by_cases hd : (a == '.') = true
      · simp [hd] at h
      · simp [hd] at h
        exact ⟨rest, by rw [h.1]⟩
    | cons b bs =>
      rw [hr] at h
      simp at h
      exact ⟨rest, by rw [h.1]⟩

theorem stripTrailingDots_noDoubleDot (cs : List Char) (h : NoDoubleDot cs) :
    NoDoubleDot (stripTrailingDots cs) := by
  induction cs with
  | nil => exact NoDoubleDot.nil
  | cons a rest ih =>
    unfold stripTrailingDots
    cases hr : stripTrailingDots rest with
    | nil =>
      by_cases hd : (a == '.') = true
      · simp [hd]; exact NoDoubleDot.nil
      · simp [hd]; exact NoDoubleDot.single a
    | cons b bs =>
      rcases stripTrailingDots_head_eq rest b bs hr with ⟨rest', hrest⟩
      subst hrest
      cases h with
      | cons hne htail =>
        have ih' := ih htail
        rw [hr] at ih'
        exact NoDoubleDot.cons hne ih'

/-- Path-safety soundness theorem: `sanitizeSegChars` ALWAYS produces a non-empty,
    path-traversal-free, ASCII-safe segment for `docs/site/api/modules/<pkg>/<mod>.html`. -/
theorem sanitizeSegChars_safe (cs : List Char) : SafeSegment (sanitizeSegChars cs) := by
  unfold sanitizeSegChars
  cases hcl : stripTrailingDots (sanitizePass false false cs) with
  | nil =>
    simp [List.isEmpty]
    refine ⟨(by intro h; cases h), ?_, ?_, ?_, ?_⟩
    · intro c hc
      simp at hc
      rcases hc with rfl | rfl | rfl | rfl <;> rfl
    · exact NoDoubleDot.cons (by intro h; cases h.1)
        (NoDoubleDot.cons (by intro h; cases h.1)
          (NoDoubleDot.cons (by intro h; cases h.1) (NoDoubleDot.single 'm')))
    · intro h; cases h
    · intro h; cases h
  | cons a as =>
    simp [List.isEmpty]
    have hpassSafe := sanitizePass_allSafe false false cs
    have hpassNL := sanitizePass_noLeadingDot_when_false false cs
    have hpassNDD := sanitizePass_noDoubleDot false false cs
    have hsub := stripTrailingDots_subset (sanitizePass false false cs)
    have hnt := stripTrailingDots_noTrailingDot (sanitizePass false false cs)
    have hnl := stripTrailingDots_noLeadingDot (sanitizePass false false cs) hpassNL
    have hndd := stripTrailingDots_noDoubleDot (sanitizePass false false cs) hpassNDD
    rw [hcl] at hsub hnt hnl hndd
    exact ⟨(by intro h; cases h), fun c hc => hpassSafe c (hsub c hc), hndd, hnl, hnt⟩

/-! ### HTML Page Paths, Typed Anchor IDs & Collision-Freedom -/

/-- Canonical HTML page identifier `docs/site/api/modules/<pkg>/<mod>.html`. -/
structure HtmlPageId where
  pkg : PkgId
  modName : ModId
  deriving DecidableEq, Repr

/-- Typed HTML element `id` anchor mirroring `item_anchor_id`, `param_anchor_id`,
    `tparam_anchor_id`, `field_anchor_id`, and atom anchors in `doc_site/links.zed`. -/
inductive HtmlAnchor where
  | item (kind : SymKind) (itemName : SymId)
  | param (kind : SymKind) (itemName : SymId) (paramName : ParamId)
  | typeParam (kind : SymKind) (itemName : SymId) (tparamName : ParamId)
  | field (kind : SymKind) (itemName : SymId) (fieldName : FieldId)
  | atom (itemName : SymId) (atomName : AtomId)
  deriving DecidableEq, Repr

/-- Compiled HTML `href` emitted by the HTML doc compiler (`docs/site/api/`). -/
inductive HtmlHref where
  | samePage (anchor : HtmlAnchor)
  | crossPage (page : HtmlPageId) (anchor : Option HtmlAnchor)
  deriving DecidableEq, Repr

/-- Page ID for a module `m`. -/
def pageOf (m : ModuleDef) : HtmlPageId :=
  ⟨m.pkg, m.modName⟩

/-- All HTML pages emitted for workspace `ws`. -/
def emittedPages (ws : Workspace) : List HtmlPageId :=
  ws.modules.map pageOf

/-- All HTML anchors emitted inside one declaration card `it`. -/
def emittedItemAnchors (it : ItemDef) : List HtmlAnchor :=
  [HtmlAnchor.item it.kind it.name] ++
  it.params.map (fun p => HtmlAnchor.param it.kind it.name p.name) ++
  it.typeParams.map (fun tp => HtmlAnchor.typeParam it.kind it.name tp.name) ++
  it.fields.map (fun f => HtmlAnchor.field it.kind it.name f.name) ++
  it.atoms.map (fun a => HtmlAnchor.atom it.name a)

/-- All HTML anchors emitted on module `m`'s documentation page. -/
def emittedModuleAnchors (m : ModuleDef) : List HtmlAnchor :=
  m.items.flatMap emittedItemAnchors

/-- Owner symbol name carried by any `HtmlAnchor`. -/
def HtmlAnchor.ownerName : HtmlAnchor → SymId
  | .item _ n => n
  | .param _ n _ => n
  | .typeParam _ n _ => n
  | .field _ n _ => n
  | .atom n _ => n

theorem emittedItemAnchors_ownerName {it : ItemDef} {a : HtmlAnchor}
    (ha : a ∈ emittedItemAnchors it) : a.ownerName = it.name := by
  unfold emittedItemAnchors at ha
  simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha
  rcases ha with ((((rfl | ⟨p, _, rfl⟩) | ⟨tp, _, rfl⟩) | ⟨f, _, rfl⟩) | ⟨atId, _, rfl⟩) <;> rfl

/-- All anchors emitted for a single well-formed item are pairwise distinct (`ListNodup`). -/
theorem emittedItemAnchors_nodup {it : ItemDef} (hwf : WfItem it) :
    ListNodup (emittedItemAnchors it) := by
  unfold emittedItemAnchors
  have h1 : ListNodup [HtmlAnchor.item it.kind it.name] :=
    ListNodup.cons (by simp) ListNodup.nil
  have h2 : ListNodup (it.params.map (fun p => HtmlAnchor.param it.kind it.name p.name)) := by
    have hmap : it.params.map (fun p => HtmlAnchor.param it.kind it.name p.name) =
        (it.params.map ParamDef.name).map (fun pn => HtmlAnchor.param it.kind it.name pn) := by
      simp [List.map_map]
    rw [hmap]
    exact listNodup_map_injective (fun a b h => by cases h; rfl) hwf.paramsNodup
  have h3 : ListNodup (it.typeParams.map (fun tp => HtmlAnchor.typeParam it.kind it.name tp.name)) := by
    have hmap : it.typeParams.map (fun tp => HtmlAnchor.typeParam it.kind it.name tp.name) =
        (it.typeParams.map TypeParamDef.name).map (fun tpn => HtmlAnchor.typeParam it.kind it.name tpn) := by
      simp [List.map_map]
    rw [hmap]
    exact listNodup_map_injective (fun a b h => by cases h; rfl) hwf.typeParamsNodup
  have h4 : ListNodup (it.fields.map (fun f => HtmlAnchor.field it.kind it.name f.name)) := by
    have hmap : it.fields.map (fun f => HtmlAnchor.field it.kind it.name f.name) =
        (it.fields.map FieldDef.name).map (fun fn => HtmlAnchor.field it.kind it.name fn) := by
      simp [List.map_map]
    rw [hmap]
    exact listNodup_map_injective (fun a b h => by cases h; rfl) hwf.fieldsNodup
  have h5 : ListNodup (it.atoms.map (fun a => HtmlAnchor.atom it.name a)) :=
    listNodup_map_injective (fun a b h => by cases h; rfl) hwf.atomsNodup
  have h12 : ListNodup ([HtmlAnchor.item it.kind it.name] ++
      it.params.map (fun p => HtmlAnchor.param it.kind it.name p.name)) := by
    apply listNodup_append h1 h2
    intro a ha hb
    simp at ha hb
    rcases hb with ⟨p, _, hpeq⟩
    rw [ha] at hpeq; cases hpeq
  have h123 : ListNodup ([HtmlAnchor.item it.kind it.name] ++
      it.params.map (fun p => HtmlAnchor.param it.kind it.name p.name) ++
      it.typeParams.map (fun tp => HtmlAnchor.typeParam it.kind it.name tp.name)) := by
    apply listNodup_append h12 h3
    intro a ha hb
    simp at ha hb
    rcases hb with ⟨tp, _, htpeq⟩
    rcases ha with rfl | ⟨p, _, rfl⟩ <;> cases htpeq
  have h1234 : ListNodup ([HtmlAnchor.item it.kind it.name] ++
      it.params.map (fun p => HtmlAnchor.param it.kind it.name p.name) ++
      it.typeParams.map (fun tp => HtmlAnchor.typeParam it.kind it.name tp.name) ++
      it.fields.map (fun f => HtmlAnchor.field it.kind it.name f.name)) := by
    apply listNodup_append h123 h4
    intro a ha hb
    simp at ha hb
    rcases hb with ⟨f, _, hfeq⟩
    rcases ha with (rfl | ⟨p, _, rfl⟩ | ⟨tp, _, rfl⟩) <;> cases hfeq
  apply listNodup_append h1234 h5
  intro a ha hb
  simp at ha hb
  rcases hb with ⟨atId, _, haeq⟩
  rcases ha with (rfl | ⟨p, _, rfl⟩ | ⟨tp, _, rfl⟩ | ⟨f, _, rfl⟩) <;> cases haeq

/-- Zero duplicate HTML `id="..."` attributes across an entire well-formed module page! -/
theorem emittedItemsAnchors_nodup {items : List ItemDef}
    (hnd : ListNodup (items.map ItemDef.name))
    (hall : ∀ it ∈ items, WfItem it) :
    ListNodup (items.flatMap emittedItemAnchors) := by
  induction items with
  | nil => exact ListNodup.nil
  | cons it rest ih =>
    cases hnd with
    | cons hnm htl =>
      simp only [List.flatMap_cons]
      apply listNodup_append
      · exact emittedItemAnchors_nodup (hall it (List.Mem.head rest))
      · exact ih htl (fun it' hit' => hall it' (List.Mem.tail it hit'))
      · intro a ha hb
        have ho1 : a.ownerName = it.name := emittedItemAnchors_ownerName ha
        rcases List.mem_flatMap.mp hb with ⟨it2, hit2, ha2⟩
        have ho2 : a.ownerName = it2.name := emittedItemAnchors_ownerName ha2
        apply hnm
        rw [← ho1, ho2]
        exact List.mem_map.mpr ⟨it2, hit2, rfl⟩

theorem emittedModuleAnchors_nodup {m : ModuleDef} (hwf : WfModule m) :
    ListNodup (emittedModuleAnchors m) :=
  emittedItemsAnchors_nodup hwf.itemsNodup hwf.itemsWf

/-- Zero duplicate HTML page paths across a well-formed multi-package workspace! -/
theorem emittedPages_nodup {ws : Workspace} (hwf : WfWorkspace ws) :
    ListNodup (emittedPages ws) := by
  unfold emittedPages
  have hmap : ws.modules.map pageOf =
      (ws.modules.map (fun m => (m.pkg, m.modName))).map (fun pm => HtmlPageId.mk pm.1 pm.2) := by
    simp [List.map_map, pageOf]
  rw [hmap]
  exact listNodup_map_injective (fun a b h => by cases a; cases b; cases h; rfl) hwf.modsNodup

/-! ## Part 6: HTML Cross-Link Compilation, `--strict-links` Gate & Zero Broken Internal Links -/

/-- Canonical HTML anchor for a non-module `ResolvedTarget`. -/
def targetToHtmlAnchor : ResolvedTarget → Option HtmlAnchor
  | .resParam _ _ it p => some (.param it.kind it.name p.name)
  | .resTypeParam _ _ it tp => some (.typeParam it.kind it.name tp.name)
  | .resField _ _ it f => some (.field it.kind it.name f.name)
  | .resAtom _ _ owner a => some (.atom owner.name a)
  | .resItem _ _ it => some (.item it.kind it.name)
  | .resModule _ _ => none

/-- Compile a `ResolvedTarget` into an in-page `#anchor` when targeting the current module,
    or a cross-page `../../modules/<pkg>/<mod>.html[#anchor]` when targeting another module
    (or a module page link). -/
def targetToHtmlHref (curMod : ModuleDef) (res : ResolvedTarget) : HtmlHref :=
  match targetToHtmlAnchor res with
  | none => .crossPage ⟨res.pkg, res.modName⟩ none
  | some anc =>
      if res.pkg == curMod.pkg && res.modName == curMod.modName then
        .samePage anc
      else
        .crossPage ⟨res.pkg, res.modName⟩ (some anc)

/-- HTML compilation outcome for one `DocLinkSpan`. -/
inductive HtmlLinkOutcome where
  | okHref (href : HtmlHref)
  | ignoredCode
  | brokenLink (target : LinkTarget)
  deriving DecidableEq, Repr

/-- Compile one doc-comment `[symbol]` link in `curMod` for the HTML doc compiler. -/
def compileHtmlLink (ws : Workspace) (curMod : ModuleDef) (link : DocLinkSpan) :
    HtmlLinkOutcome :=
  if link.inCodeFence || link.inInlineCode then
    .ignoredCode
  else
    match resolveTarget ws curMod (findOwnerDecl curMod link) link.target with
    | some (_, res) => .okHref (targetToHtmlHref curMod res)
    | none => .brokenLink link.target

/-- Structured broken-link issue mirroring `DocIssue` (`#unresolvedLink`) in `doc_site/verify.zed`. -/
structure BrokenLinkIssue where
  pkg : PkgId
  modName : ModId
  srcLine : LineNo
  target : LinkTarget
  deriving DecidableEq, Repr

/-- Collect all broken links in a single module `m`. -/
def verifyModuleLinks (ws : Workspace) (m : ModuleDef) : List BrokenLinkIssue :=
  m.links.filterMap fun l =>
    match compileHtmlLink ws m l with
    | .brokenLink t => some ⟨m.pkg, m.modName, l.srcLine, t⟩
    | _ => none

/-- `--strict-links` workspace verification gate mirroring `validate_workspace_links_and_sections`. -/
def strictLinksVerify (ws : Workspace) : List BrokenLinkIssue :=
  ws.modules.flatMap (verifyModuleLinks ws)

/-- Validity predicate for an emitted HTML `href` inside `docs/site/api/`:
    - `samePage anc`: `anc` is actually emitted as an HTML `id` on `curMod`'s page
    - `crossPage p none`: page `p` is actually emitted in `emittedPages ws`
    - `crossPage p (some anc)`: page `p` belongs to a module `m ∈ ws.modules` whose
      HTML page emits `anc` as an HTML `id`. -/
def HtmlHrefValid (ws : Workspace) (curMod : ModuleDef) : HtmlHref → Prop
  | .samePage anc => anc ∈ emittedModuleAnchors curMod
  | .crossPage p none => p ∈ emittedPages ws
  | .crossPage p (some anc) =>
      ∃ m ∈ ws.modules, pageOf m = p ∧ anc ∈ emittedModuleAnchors m

/-- Helper: every `TargetExistsIn ws res` has its anchor in the owning module's
    `emittedModuleAnchors` (or its page in `emittedPages ws`). -/
theorem resolved_target_anchor_emitted {ws : Workspace} {res : ResolvedTarget}
    (hex : TargetExistsIn ws res) :
    match targetToHtmlAnchor res with
    | none => ⟨res.pkg, res.modName⟩ ∈ emittedPages ws
    | some anc =>
        ∃ m ∈ ws.modules, m.pkg = res.pkg ∧ m.modName = res.modName ∧
          anc ∈ emittedModuleAnchors m := by
  cases res with
  | resParam pkg modName it p =>
    rcases hex with ⟨m, hm, hp, hmn, hit, hpm⟩
    refine ⟨m, hm, hp, hmn, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨it, hit, ?_⟩
    unfold emittedItemAnchors
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hpm, rfl⟩)))
  | resTypeParam pkg modName it tp =>
    rcases hex with ⟨m, hm, hp, hmn, hit, htpm⟩
    refine ⟨m, hm, hp, hmn, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨it, hit, ?_⟩
    unfold emittedItemAnchors
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨tp, htpm, rfl⟩))
  | resField pkg modName it f =>
    rcases hex with ⟨m, hm, hp, hmn, hit, hfm⟩
    refine ⟨m, hm, hp, hmn, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨it, hit, ?_⟩
    unfold emittedItemAnchors
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨f, hfm, rfl⟩)
  | resAtom pkg modName owner a =>
    rcases hex with ⟨m, hm, hp, hmn, hit, ha⟩
    refine ⟨m, hm, hp, hmn, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨owner, hit, ?_⟩
    unfold emittedItemAnchors
    simp only [List.mem_append, List.mem_map]
    exact Or.inr ⟨a, ha, rfl⟩
  | resItem pkg modName it =>
    rcases hex with ⟨m, hm, hp, hmn, hit⟩
    refine ⟨m, hm, hp, hmn, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨it, hit, ?_⟩
    unfold emittedItemAnchors
    simp only [List.mem_append, List.mem_singleton]
    simp
  | resModule pkg modName =>
    rcases hex with ⟨m, hm, hp, hmn⟩
    unfold emittedPages pageOf
    exact List.mem_map.mpr ⟨m, hm, by simp [hp, hmn, ResolvedTarget.pkg, ResolvedTarget.modName]⟩

/-- Unique module lookup in a well-formed workspace: two modules in `ws` with the same
    `(pkg, modName)` are identical. -/
theorem wfWorkspace_module_unique {ws : Workspace} (hwf : WfWorkspace ws)
    {m1 m2 : ModuleDef} (h1 : m1 ∈ ws.modules) (h2 : m2 ∈ ws.modules)
    (hp : m1.pkg = m2.pkg) (hmn : m1.modName = m2.modName) : m1 = m2 := by
  have hkey1 := findFirst_unique_by_key (fun m => (m.pkg, m.modName)) hwf.modsNodup h1
  have hkey2 := findFirst_unique_by_key (fun m => (m.pkg, m.modName)) hwf.modsNodup h2
  have hpair : (m1.pkg, m1.modName) = (m2.pkg, m2.modName) := by rw [hp, hmn]
  rw [hpair] at hkey1
  rw [hkey1] at hkey2
  simp at hkey2
  exact hkey2

/-- Headline Soundness Theorem 1: Every `okHref href` emitted by `compileHtmlLink` in a
    well-formed workspace is a valid, non-dangling internal HTML link! -/
theorem compileHtmlLink_ok_valid {ws : Workspace} {curMod : ModuleDef} {link : DocLinkSpan}
    {href : HtmlHref}
    (hwf : WfWorkspace ws)
    (hcm : curMod ∈ ws.modules)
    (hok : compileHtmlLink ws curMod link = .okHref href) :
    HtmlHrefValid ws curMod href := by
  unfold compileHtmlLink at hok
  cases hc : (link.inCodeFence || link.inInlineCode) with
  | true => rw [hc] at hok; simp at hok
  | false =>
    rw [hc] at hok; simp at hok
    cases hres : resolveTarget ws curMod (findOwnerDecl curMod link) link.target with
    | none => rw [hres] at hok; simp at hok
    | some tr =>
      rcases tr with ⟨tier, res⟩
      rw [hres] at hok; simp at hok
      subst hok
      have hex : TargetExistsIn ws res :=
        resolved_target_exists_in_workspace hcm (fun it ho => findOwnerDecl_mem ho) hres
      have hem := resolved_target_anchor_emitted hex
      unfold targetToHtmlHref
      cases hanc : targetToHtmlAnchor res with
      | none =>
        rw [hanc] at hem
        exact hem
      | some anc =>
        rw [hanc] at hem
        rcases hem with ⟨m, hm, hp, hmn, hma⟩
        by_cases hsame : (res.pkg == curMod.pkg && res.modName == curMod.modName) = true
        · simp [hsame, HtmlHrefValid]
          have hbe : (res.pkg == curMod.pkg) = true ∧ (res.modName == curMod.modName) = true :=
            Bool.and_eq_true _ _ |>.mp hsame
          have hmeq : m = curMod :=
            wfWorkspace_module_unique hwf hm hcm (hp.trans (eq_of_beq hbe.1)) (hmn.trans (eq_of_beq hbe.2))
          rw [← hmeq]
          exact hma
        · simp [hsame, HtmlHrefValid]
          exact ⟨m, hm, by unfold pageOf; rw [hp, hmn], hma⟩

/-- Headline Soundness Theorem 2 (Zero Broken Internal Links under `--strict-links`):
    If `strictLinksVerify ws = []` on a well-formed workspace `ws`, then EVERY active
    (non-code-fence, non-inline-code) doc-comment `[symbol]` link in every module of `ws`
    compiles to `okHref href` AND satisfies `HtmlHrefValid ws m href`. -/
theorem strict_links_zero_broken_internal_links {ws : Workspace}
    (hwf : WfWorkspace ws)
    (hclean : strictLinksVerify ws = []) :
    ∀ m ∈ ws.modules, ∀ l ∈ m.links,
      l.inCodeFence = false → l.inInlineCode = false →
      ∃ href, compileHtmlLink ws m l = .okHref href ∧ HtmlHrefValid ws m href := by
  intro m hm l hl hnf hni
  have hmodEmpty : verifyModuleLinks ws m = [] := by
    unfold strictLinksVerify at hclean
    cases hv : verifyModuleLinks ws m with
    | nil => rfl
    | cons iss rest =>
      exfalso
      have hmem : iss ∈ ws.modules.flatMap (verifyModuleLinks ws) :=
        List.mem_flatMap.mpr ⟨m, hm, by rw [hv]; exact List.Mem.head rest⟩
      rw [hclean] at hmem
      cases hmem
  cases hcomp : compileHtmlLink ws m l with
  | okHref href =>
    exact ⟨href, rfl, compileHtmlLink_ok_valid hwf hm hcomp⟩
  | ignoredCode =>
    unfold compileHtmlLink at hcomp
    simp [hnf, hni] at hcomp
    cases hres : resolveTarget ws m (findOwnerDecl m l) l.target with
    | none => rw [hres] at hcomp; cases hcomp
    | some _ => rw [hres] at hcomp; cases hcomp
  | brokenLink t =>
    exfalso
    have hiss : ⟨m.pkg, m.modName, l.srcLine, t⟩ ∈ verifyModuleLinks ws m := by
      unfold verifyModuleLinks
      exact List.mem_filterMap.mpr ⟨l, hl, by simp [hcomp]⟩
    rw [hmodEmpty] at hiss
    cases hiss

/-- Fail-Closed Completeness of `--strict-links`: if ANY active doc-comment link in any
    module fails to resolve, then `strictLinksVerify ws ≠ []`. -/
theorem strict_links_complete_rejection {ws : Workspace} {m : ModuleDef} {l : DocLinkSpan}
    (hm : m ∈ ws.modules) (hl : l ∈ m.links)
    (hnf : l.inCodeFence = false) (hni : l.inInlineCode = false)
    (hunres : resolveTarget ws m (findOwnerDecl m l) l.target = none) :
    strictLinksVerify ws ≠ [] := by
  intro hempty
  have hcomp : compileHtmlLink ws m l = .brokenLink l.target := by
    simp [compileHtmlLink, hnf, hni, hunres]
  have hiss : ⟨m.pkg, m.modName, l.srcLine, l.target⟩ ∈ strictLinksVerify ws := by
    unfold strictLinksVerify
    apply List.mem_flatMap.mpr
    refine ⟨m, hm, ?_⟩
    unfold verifyModuleLinks
    exact List.mem_filterMap.mpr ⟨l, hl, by simp [hcomp]⟩
  rw [hempty] at hiss
  cases hiss

/-- Headline Cross-Backend Parity Theorem (LSP ↔ HTML Doc Compiler):
    For every workspace `ws`, module `m`, and doc link `l`:
    1. LSP `lspDefinition` succeeds iff HTML `compileHtmlLink` produces `okHref`.
    2. Whenever both succeed, they resolve to the EXACT same target package and module. -/
theorem lsp_html_cross_link_parity (ws : Workspace) (curMod : ModuleDef) (link : DocLinkSpan) :
    ((lspDefinition ws curMod link).isSome ↔
      ∃ href, compileHtmlLink ws curMod link = .okHref href) ∧
    (∀ loc href,
      lspDefinition ws curMod link = some loc →
      compileHtmlLink ws curMod link = .okHref href →
      match href with
      | .samePage _ => loc.pkg = curMod.pkg ∧ loc.modName = curMod.modName
      | .crossPage p _ => loc.pkg = p.pkg ∧ loc.modName = p.modName) := by
  constructor
  · unfold lspDefinition compileHtmlLink resolveDocSpan
    cases hc : (link.inCodeFence || link.inInlineCode) with
    | true => simp
    | false =>
      simp
      cases resolveTarget ws curMod (findOwnerDecl curMod link) link.target <;> simp
  · intro loc href hdef hok
    unfold lspDefinition resolveDocSpan at hdef
    unfold compileHtmlLink at hok
    cases hc : (link.inCodeFence || link.inInlineCode) with
    | true => rw [hc] at hdef; simp at hdef
    | false =>
      rw [hc] at hdef hok; simp at hdef hok
      cases hres : resolveTarget ws curMod (findOwnerDecl curMod link) link.target with
      | none => rw [hres] at hdef; cases hdef
      | some tr =>
        rcases tr with ⟨tier, res⟩
        rw [hres] at hdef hok; simp at hdef hok
        subst hdef; subst hok
        have hloc_pm : (targetToLspLocation res).pkg = res.pkg ∧
            (targetToLspLocation res).modName = res.modName := by
          cases res <;> exact ⟨rfl, rfl⟩
        unfold targetToHtmlHref
        cases hanc : targetToHtmlAnchor res with
        | none =>
          exact hloc_pm
        | some anc =>
          by_cases hsame : (res.pkg == curMod.pkg && res.modName == curMod.modName) = true
          · simp [hsame]
            have hbe := Bool.and_eq_true _ _ |>.mp hsame
            exact ⟨hloc_pm.1.trans (eq_of_beq hbe.1), hloc_pm.2.trans (eq_of_beq hbe.2)⟩
          · simp [hsame]
            exact hloc_pm

/-- Same-module symbol links compile to in-page `#anchor` fragments (`HtmlHref.samePage`),
    while cross-module links compile to `HtmlHref.crossPage`. -/
theorem same_module_html_uses_fragment_only {ws : Workspace} {curMod : ModuleDef}
    {link : DocLinkSpan} {tier : ScopeTier} {res : ResolvedTarget} {anc : HtmlAnchor}
    (hnf : link.inCodeFence = false) (hni : link.inInlineCode = false)
    (hres : resolveTarget ws curMod (findOwnerDecl curMod link) link.target = some (tier, res))
    (hanc : targetToHtmlAnchor res = some anc)
    (hp : res.pkg = curMod.pkg) (hmn : res.modName = curMod.modName) :
    compileHtmlLink ws curMod link = .okHref (.samePage anc) := by
  simp [compileHtmlLink, hnf, hni, hres, targetToHtmlHref, hanc, hp, hmn]

/-! ## Part 7: Small-Step Doc-Build Pipeline Operational Semantics, Preservation, Progress & Monotonicity -/

/-- One compiled HTML link record bound to its source module. -/
structure EmittedHtmlLink where
  srcMod : ModuleDef
  srcLine : LineNo
  href : HtmlHref
  deriving DecidableEq, Repr

/-- Compiled HTML site bundle for `docs/site/api/`. -/
structure CompiledHtmlSite where
  pages : List HtmlPageId
  links : List EmittedHtmlLink
  deriving DecidableEq, Repr

/-- Collect all compiled `okHref` links for a module `m`. -/
def emitModuleHtmlLinks (ws : Workspace) (m : ModuleDef) : List EmittedHtmlLink :=
  m.links.filterMap fun l =>
    match compileHtmlLink ws m l with
    | .okHref h => some ⟨m, l.srcLine, h⟩
    | _ => none

/-- Collect all compiled `okHref` links across the entire workspace `ws`. -/
def emitWorkspaceHtmlLinks (ws : Workspace) : List EmittedHtmlLink :=
  ws.modules.flatMap (emitModuleHtmlLinks ws)

/-- 5-stage operational state machine of the HTML doc compiler (`zedc doc --strict-links`). -/
inductive DocBuildState where
  | phaseScan (ws : Workspace)
  | phaseIndex (ws : Workspace) (pages : List HtmlPageId)
  | phaseResolve (ws : Workspace) (pages : List HtmlPageId) (links : List EmittedHtmlLink)
  | phaseVerify (ws : Workspace) (pages : List HtmlPageId) (links : List EmittedHtmlLink)
      (issues : List BrokenLinkIssue)
  | phaseDone (site : CompiledHtmlSite)
  | phaseFailed (issues : List BrokenLinkIssue)
  deriving DecidableEq, Repr

/-- Deterministic small-step transition function for `DocBuildState`. -/
def stepDocBuild : DocBuildState → Option DocBuildState
  | .phaseScan ws =>
      some (.phaseIndex ws (emittedPages ws))
  | .phaseIndex ws pages =>
      some (.phaseResolve ws pages (emitWorkspaceHtmlLinks ws))
  | .phaseResolve ws pages links =>
      some (.phaseVerify ws pages links (strictLinksVerify ws))
  | .phaseVerify _ pages links issues =>
      if issues.isEmpty then
        some (.phaseDone ⟨pages, links⟩)
      else
        some (.phaseFailed issues)
  | .phaseDone _ => none
  | .phaseFailed _ => none

/-- Multi-step bounded execution of the doc-build pipeline. -/
def runDocBuild : Nat → DocBuildState → DocBuildState
  | 0, st => st
  | n + 1, st =>
      match stepDocBuild st with
      | none => st
      | some st' => runDocBuild n st'

/-- Inductive small-step relation mirroring `stepDocBuild`. -/
inductive DocBuildStep : DocBuildState → DocBuildState → Prop where
  | scanToIndex (ws : Workspace) :
      DocBuildStep (.phaseScan ws) (.phaseIndex ws (emittedPages ws))
  | indexToResolve (ws : Workspace) (pages : List HtmlPageId) :
      DocBuildStep (.phaseIndex ws pages) (.phaseResolve ws pages (emitWorkspaceHtmlLinks ws))
  | resolveToVerify (ws : Workspace) (pages : List HtmlPageId) (links : List EmittedHtmlLink) :
      DocBuildStep (.phaseResolve ws pages links)
        (.phaseVerify ws pages links (strictLinksVerify ws))
  | verifyToDone (ws : Workspace) (pages : List HtmlPageId) (links : List EmittedHtmlLink) :
      DocBuildStep (.phaseVerify ws pages links []) (.phaseDone ⟨pages, links⟩)
  | verifyToFailed (ws : Workspace) (pages : List HtmlPageId) (links : List EmittedHtmlLink)
      (iss : BrokenLinkIssue) (rest : List BrokenLinkIssue) :
      DocBuildStep (.phaseVerify ws pages links (iss :: rest)) (.phaseFailed (iss :: rest))

/-- State invariant preserved across every transition of the doc-build pipeline:
    all emitted pages are duplicate-free, all emitted links are valid non-dangling
    internal HTML hrefs, and `phaseDone` is reachable only when zero broken links exist. -/
def DocBuildInv (ws0 : Workspace) : DocBuildState → Prop
  | .phaseScan ws => ws = ws0 ∧ WfWorkspace ws
  | .phaseIndex ws pages =>
      ws = ws0 ∧ WfWorkspace ws ∧ pages = emittedPages ws ∧ ListNodup pages
  | .phaseResolve ws pages links =>
      ws = ws0 ∧ WfWorkspace ws ∧ pages = emittedPages ws ∧ ListNodup pages ∧
      (∀ el ∈ links, el.srcMod ∈ ws.modules ∧ HtmlHrefValid ws el.srcMod el.href)
  | .phaseVerify ws pages links issues =>
      ws = ws0 ∧ WfWorkspace ws ∧ pages = emittedPages ws ∧ ListNodup pages ∧
      issues = strictLinksVerify ws ∧
      (∀ el ∈ links, el.srcMod ∈ ws.modules ∧ HtmlHrefValid ws el.srcMod el.href)
  | .phaseDone site =>
      WfWorkspace ws0 ∧ site.pages = emittedPages ws0 ∧ ListNodup site.pages ∧
      strictLinksVerify ws0 = [] ∧
      (∀ el ∈ site.links, el.srcMod ∈ ws0.modules ∧ HtmlHrefValid ws0 el.srcMod el.href)
  | .phaseFailed issues =>
      WfWorkspace ws0 ∧ issues = strictLinksVerify ws0 ∧ issues ≠ []

/-- Every link emitted by `emitWorkspaceHtmlLinks` in a well-formed workspace is valid. -/
theorem emitWorkspaceHtmlLinks_valid {ws : Workspace} (hwf : WfWorkspace ws)
    {el : EmittedHtmlLink} (hel : el ∈ emitWorkspaceHtmlLinks ws) :
    el.srcMod ∈ ws.modules ∧ HtmlHrefValid ws el.srcMod el.href := by
  unfold emitWorkspaceHtmlLinks at hel
  rcases List.mem_flatMap.mp hel with ⟨m, hm, hmel⟩
  unfold emitModuleHtmlLinks at hmel
  rcases List.mem_filterMap.mp hmel with ⟨l, _, hl⟩
  cases hcomp : compileHtmlLink ws m l with
  | okHref href =>
    rw [hcomp] at hl; simp at hl
    subst hl
    exact ⟨hm, compileHtmlLink_ok_valid hwf hm hcomp⟩
  | ignoredCode => rw [hcomp] at hl; cases hl
  | brokenLink _ => rw [hcomp] at hl; cases hl

/-- Preservation Theorem: every small-step transition preserves `DocBuildInv ws0`. -/
theorem docBuild_preservation {ws0 : Workspace} {s1 s2 : DocBuildState}
    (hinv : DocBuildInv ws0 s1) (hstep : DocBuildStep s1 s2) :
    DocBuildInv ws0 s2 := by
  cases hstep with
  | scanToIndex ws =>
    rcases hinv with ⟨rfl, hwf⟩
    exact ⟨rfl, hwf, rfl, emittedPages_nodup hwf⟩
  | indexToResolve ws pages =>
    rcases hinv with ⟨rfl, hwf, rfl, hnd⟩
    exact ⟨rfl, hwf, rfl, hnd, fun el hel => emitWorkspaceHtmlLinks_valid hwf hel⟩
  | resolveToVerify ws pages links =>
    rcases hinv with ⟨rfl, hwf, rfl, hnd, hlinks⟩
    exact ⟨rfl, hwf, rfl, hnd, rfl, hlinks⟩
  | verifyToDone ws pages links =>
    rcases hinv with ⟨rfl, hwf, rfl, hnd, hiss, hlinks⟩
    exact ⟨hwf, rfl, hnd, hiss.symm, hlinks⟩
  | verifyToFailed ws pages links iss rest =>
    rcases hinv with ⟨rfl, hwf, _, _, hiss, _⟩
    exact ⟨hwf, hiss, by intro h; cases h⟩

/-- Progress Theorem: every non-terminal state makes a deterministic `DocBuildStep`. -/
theorem docBuild_progress (st : DocBuildState) :
    (∃ site, st = .phaseDone site) ∨
    (∃ issues, st = .phaseFailed issues) ∨
    (∃ st', DocBuildStep st st' ∧ stepDocBuild st = some st') := by
  cases st with
  | phaseScan ws =>
    exact Or.inr (Or.inr ⟨_, DocBuildStep.scanToIndex ws, rfl⟩)
  | phaseIndex ws pages =>
    exact Or.inr (Or.inr ⟨_, DocBuildStep.indexToResolve ws pages, rfl⟩)
  | phaseResolve ws pages links =>
    exact Or.inr (Or.inr ⟨_, DocBuildStep.resolveToVerify ws pages links, rfl⟩)
  | phaseVerify ws pages links issues =>
    cases issues with
    | nil =>
      exact Or.inr (Or.inr ⟨_, DocBuildStep.verifyToDone ws pages links, rfl⟩)
    | cons iss rest =>
      exact Or.inr (Or.inr ⟨_, DocBuildStep.verifyToFailed ws pages links iss rest, rfl⟩)
  | phaseDone site =>
    exact Or.inl ⟨site, rfl⟩
  | phaseFailed issues =>
    exact Or.inr (Or.inl ⟨issues, rfl⟩)

/-- End-to-End 4-Step Pipeline Termination Soundness:
    Starting from `phaseScan ws` on a well-formed workspace `ws`, running 4 steps
    terminates in either `phaseDone site` (with zero broken internal links across all
    modules and every emitted href valid) or `phaseFailed issues` (with `issues ≠ []`). -/
theorem docBuild_termination_sound {ws : Workspace} (hwf : WfWorkspace ws) :
    match runDocBuild 4 (.phaseScan ws) with
    | .phaseDone site =>
        ListNodup site.pages ∧
        strictLinksVerify ws = [] ∧
        (∀ el ∈ site.links, el.srcMod ∈ ws.modules ∧ HtmlHrefValid ws el.srcMod el.href) ∧
        (∀ m ∈ ws.modules, ∀ l ∈ m.links,
          l.inCodeFence = false → l.inInlineCode = false →
          ∃ href, compileHtmlLink ws m l = .okHref href ∧ HtmlHrefValid ws m href)
    | .phaseFailed issues =>
        issues = strictLinksVerify ws ∧ issues ≠ []
    | _ => False := by
  simp only [runDocBuild, stepDocBuild]
  cases hiss : strictLinksVerify ws with
  | nil =>
    simp only [List.isEmpty, ite_true]
    exact ⟨emittedPages_nodup hwf, trivial,
      fun el hel => emitWorkspaceHtmlLinks_valid hwf hel,
      strict_links_zero_broken_internal_links hwf hiss⟩
  | cons iss rest =>
    simp only [List.isEmpty]
    exact ⟨rfl, by intro h; cases h⟩

/-! ### Workspace Extension Monotonicity -/

/-- Appending a new module `newMod` to `ws` never alters any existing `findModule` hit. -/
theorem findModule_append_preserves {ws : Workspace} {newMod m : ModuleDef}
    {pkg : PkgId} {modName : ModId}
    (h : findModule ws pkg modName = some m) :
    findModule ⟨ws.modules ++ [newMod]⟩ pkg modName = some m := by
  unfold findModule at h ⊢
  exact findFirst_append_left h

theorem resolveViaSelectiveImports_append_preserves {ws : Workspace} {newMod : ModuleDef}
    {imps : List ImportDecl} {sym : SymId} {t : ScopeTier} {r : ResolvedTarget}
    (h : resolveViaSelectiveImports ws imps sym = some (t, r))
    (hnone : ∀ p m, findModule ws p m = none → (p ≠ newMod.pkg ∨ m ≠ newMod.modName)) :
    resolveViaSelectiveImports ⟨ws.modules ++ [newMod]⟩ imps sym = some (t, r) := by
  induction imps with
  | nil => simp [resolveViaSelectiveImports] at h
  | cons imp rest ih =>
    cases imp with
    | unitAlias _ _ _ _ _ => exact ih h
    | selective pkg modName impSym _ _ =>
      unfold resolveViaSelectiveImports at h ⊢
      by_cases heq : (impSym == sym) = true
      · simp [heq] at h ⊢
        cases hm : findModule ws pkg modName with
        | some tm =>
          simp only [hm] at h
          have hm' := findModule_append_preserves (newMod := newMod) hm
          simp only [hm']
          cases hi : findExportedItem tm sym with
          | some it => simp only [hi] at h ⊢; exact h
          | none => simp only [hi] at h ⊢; exact ih h
        | none =>
          simp only [hm] at h
          have hne := hnone pkg modName hm
          have hmodNone : findModule ⟨ws.modules ++ [newMod]⟩ pkg modName = none := by
            unfold findModule
            rw [findFirst_append_right hm]
            unfold findFirst
            have hd : decide (newMod.pkg = pkg ∧ newMod.modName = modName) = false := by
              apply decide_eq_false
              intro hboth
              cases hne with
              | inl h1 => exact h1 hboth.1.symm
              | inr h2 => exact h2 hboth.2.symm
            simp [hd, findFirst]
          simp only [hmodNone]
          exact ih h
      · simp [heq] at h ⊢; exact ih h

/-- Workspace Monotonicity Theorem: adding a fresh module `newMod` whose `(pkg, modName)`
    was not referenced as a missing import preserves all existing resolved same-module
    and cross-package targets! -/
theorem add_module_preserves_same_module_resolution (ws : Workspace) (newMod curMod : ModuleDef)
    (owner : Option ItemDef) (name : SymId) (it : ItemDef)
    (hno : resolveInOwner curMod owner name = none) (hi : findItem curMod name = some it) :
    resolveTarget ⟨ws.modules ++ [newMod]⟩ curMod owner (.unqualified name) =
      resolveTarget ws curMod owner (.unqualified name) := by
  simp [resolveTarget, hno, hi]

theorem add_module_preserves_pkgQualified_resolution {ws : Workspace} {newMod curMod : ModuleDef}
    {owner : Option ItemDef} {pkg : PkgId} {modName : ModId} {sym : SymId}
    {tier : ScopeTier} {res : ResolvedTarget}
    (h : resolveTarget ws curMod owner (.pkgQualified pkg modName sym) = some (tier, res)) :
    resolveTarget ⟨ws.modules ++ [newMod]⟩ curMod owner (.pkgQualified pkg modName sym) =
      some (tier, res) := by
  simp only [resolveTarget] at h ⊢
  cases hm : findModule ws pkg modName with
  | none => simp only [hm] at h; cases h
  | some tm =>
    simp only [hm] at h
    have hm' := findModule_append_preserves (newMod := newMod) hm
    simp only [hm']
    exact h

/-! ## Part 8: Explicit Negative-Control Counterexample Theorems (`¬ ...`)

  Each negative control constructs an explicit concrete witness and proves (`¬ ...`)
  that removing the corresponding guard or side-condition breaks soundness, shadowing,
  visibility isolation, path safety, or zero-broken-link guarantees. -/

/-- Negative Control 1: Removing the `vis == .exported` guard on cross-module resolution
    allows a sibling module to resolve and link to a `localOnly` private helper! -/
def buggyResolvePkgQualNoVisGuard (ws : Workspace) (pkg : PkgId) (modName : ModId)
    (sym : SymId) : Option ResolvedTarget :=
  match findModule ws pkg modName with
  | none => none
  | some tm =>
      match findItem tm sym with
      | some it => some (.resItem pkg modName it)
      | none => none

theorem neg_ctrl_missing_local_vis_guard_leaks_private :
    ¬ (∀ (ws : Workspace) (curMod : ModuleDef) (pkg : PkgId) (modName : ModId)
        (sym : SymId) (it : ItemDef),
        (pkg ≠ curMod.pkg ∨ modName ≠ curMod.modName) →
        buggyResolvePkgQualNoVisGuard ws pkg modName sym = some (.resItem pkg modName it) →
        it.vis = .exported) := by
  intro hall
  let privItem : ItemDef := ⟨10, .fnDecl, .localOnly, 5, 10, 0, 100, none, [], [], [], []⟩
  let modA : ModuleDef := ⟨1, 1, [privItem], [], []⟩
  let modB : ModuleDef := ⟨2, 2, [], [], []⟩
  let ws : Workspace := ⟨[modA, modB]⟩
  have hvis := hall ws modB 1 1 10 privItem (Or.inl (by decide)) rfl
  cases hvis

/-- Negative Control 2: Reversing shadowing order (`sameModule` before `param`) causes
    `[x]` in a function's doc comment to bind to a top-level item `x` instead of the
    function's own parameter `x`, violating lexical shadowing. -/
def buggyResolveReversedShadow (curMod : ModuleDef) (owner : Option ItemDef) (name : SymId) :
    Option (ScopeTier × ResolvedTarget) :=
  match findItem curMod name with
  | some it => some (.tierSameModule, .resItem curMod.pkg curMod.modName it)
  | none => resolveInOwner curMod owner name

theorem neg_ctrl_reversed_shadowing_breaks_param_precedence :
    ¬ (∀ (curMod : ModuleDef) (it : ItemDef) (p : ParamDef),
        findParam it p.name = some p →
        buggyResolveReversedShadow curMod (some it) p.name =
          some (.tierParam, .resParam curMod.pkg curMod.modName it p)) := by
  intro hall
  let paramX : ParamDef := ⟨42, 10, 4, 200⟩
  let fnOwner : ItemDef := ⟨1, .fnDecl, .exported, 10, 20, 0, 101, none, [paramX], [], [], []⟩
  let topX : ItemDef := ⟨42, .constDecl, .exported, 30, 30, 0, 102, none, [], [], [], []⟩
  let modM : ModuleDef := ⟨1, 1, [fnOwner, topX], [], []⟩
  have h := hall modM fnOwner paramX rfl
  cases h

/-- Negative Control 3: Removing the `inCodeFence || inInlineCode` guard causes a `[T]`
    token inside a fenced Zed code example to trigger a false-positive broken-link error. -/
def buggyCompileHtmlNoFenceGuard (ws : Workspace) (curMod : ModuleDef) (link : DocLinkSpan) :
    HtmlLinkOutcome :=
  match resolveTarget ws curMod (findOwnerDecl curMod link) link.target with
  | some (_, res) => .okHref (targetToHtmlHref curMod res)
  | none => .brokenLink link.target

theorem neg_ctrl_missing_code_fence_guard_false_positive :
    ¬ (∀ (ws : Workspace) (m : ModuleDef) (l : DocLinkSpan),
        l.inCodeFence = true →
        buggyCompileHtmlNoFenceGuard ws m l = .ignoredCode) := by
  intro hall
  let fencedLink : DocLinkSpan := ⟨.moduleDoc, 3, 4, .unqualified 999, true, false⟩
  let modM : ModuleDef := ⟨1, 1, [], [], [fencedLink]⟩
  let ws : Workspace := ⟨[modM]⟩
  have h := hall ws modM fencedLink rfl
  cases h

/-- Negative Control 4: Bypassing the `--strict-links` verification gate allows a
    workspace containing an unresolved `[missing_sym]` to produce `phaseDone`. -/
def buggyPipelineSkipVerify (ws : Workspace) : DocBuildState :=
  .phaseDone ⟨emittedPages ws, emitWorkspaceHtmlLinks ws⟩

theorem neg_ctrl_missing_strict_links_gate_allows_broken_link :
    ¬ (∀ (ws : Workspace) (site : CompiledHtmlSite),
        buggyPipelineSkipVerify ws = .phaseDone site →
        strictLinksVerify ws = []) := by
  intro hall
  let badLink : DocLinkSpan := ⟨.moduleDoc, 2, 2, .unqualified 777, false, false⟩
  let modM : ModuleDef := ⟨1, 1, [], [], [badLink]⟩
  let ws : Workspace := ⟨[modM]⟩
  have h := hall ws ⟨emittedPages ws, emitWorkspaceHtmlLinks ws⟩ rfl
  cases h

/-- Negative Control 5: Dropping the kind/role discriminator from HTML anchor IDs
    causes a parameter `x` and a field `x` on the same item to collide on the same ID. -/
def buggyUntypedAnchor (itemName : SymId) (memberName : SymId) : SymId × SymId :=
  (itemName, memberName)

theorem neg_ctrl_unqualified_anchor_causes_html_id_collision :
    ∃ (it : ItemDef) (p : ParamDef) (f : FieldDef),
      WfItem it ∧
      p ∈ it.params ∧ f ∈ it.fields ∧
      HtmlAnchor.param it.kind it.name p.name ≠ HtmlAnchor.field it.kind it.name f.name ∧
      buggyUntypedAnchor it.name p.name = buggyUntypedAnchor it.name f.name := by
  let p : ParamDef := ⟨5, 10, 4, 1⟩
  let f : FieldDef := ⟨5, 11, 4, 2, .exported⟩
  let it : ItemDef := ⟨1, .structDecl, .exported, 10, 15, 0, 10, none, [p], [], [f], []⟩
  refine ⟨it, p, f, ?_, List.Mem.head [], List.Mem.head [], (by intro h; cases h), rfl⟩
  exact ⟨by decide,
    ListNodup.cons (by simp) ListNodup.nil,
    ListNodup.nil,
    ListNodup.cons (by simp) ListNodup.nil,
    ListNodup.nil⟩

/-- Negative Control 6: Dropping `sanitizeSegChars` allows `".."` path-traversal
    segments to violate `SafeSegment`. -/
theorem neg_ctrl_unsanitized_segment_allows_path_traversal :
    ¬ SafeSegment ['.', '.'] := by
  intro h
  have hnl := h.noLeadingDot
  exact hnl rfl

/-- Negative Control 7: Dropping `WfWorkspace` (unique `(pkg, modName)`) allows two
    distinct modules with identical `(pkg, modName)` to collide on the same HTML page
    path (`docs/site/api/modules/<pkg>/<mod>.html`), breaking `ListNodup (emittedPages ws)`. -/
theorem neg_ctrl_duplicate_module_breaks_uniqueness :
    ∃ ws : Workspace, ¬ ListNodup (emittedPages ws) := by
  let m1 : ModuleDef := ⟨1, 1, [], [], []⟩
  let m2 : ModuleDef := ⟨1, 1, [⟨9, .fnDecl, .exported, 1, 2, 0, 1, none, [], [], [], []⟩], [], []⟩
  let ws : Workspace := ⟨[m1, m2]⟩
  refine ⟨ws, ?_⟩
  intro hnd
  have hnm := listNodup_head_not_mem hnd
  apply hnm
  exact List.Mem.head []

/-- Negative Control 8: Allowing `//!` (`moduleDoc`) comments to attach to the first
    declaration's owner scope misbinds a module-level `[x]` reference to a function's
    local parameter `x` instead of the module's top-level declaration `x`. -/
def buggyFindOwnerDeclIgnoresModuleDoc (m : ModuleDef) (link : DocLinkSpan) : Option ItemDef :=
  findFirst
    (fun it => decide (link.docEndLine + 1 ≤ it.startLine ∧ it.startLine ≤ link.docEndLine + maxAnnotGap))
    m.items

theorem neg_ctrl_module_doc_inheriting_item_scope_misbinds :
    ¬ (∀ (ws : Workspace) (m : ModuleDef) (l : DocLinkSpan) (topIt : ItemDef),
        l.commentKind = .moduleDoc →
        l.target = .unqualified topIt.name →
        findItem m topIt.name = some topIt →
        resolveTarget ws m (buggyFindOwnerDeclIgnoresModuleDoc m l) l.target =
          some (.tierSameModule, .resItem m.pkg m.modName topIt)) := by
  intro hall
  let paramX : ParamDef := ⟨7, 3, 4, 200⟩
  let fn1 : ItemDef := ⟨1, .fnDecl, .exported, 3, 6, 0, 100, none, [paramX], [], [], []⟩
  let topX : ItemDef := ⟨7, .constDecl, .exported, 10, 10, 0, 101, none, [], [], [], []⟩
  let modM : ModuleDef := ⟨1, 1, [fn1, topX], [], []⟩
  let modLink : DocLinkSpan := ⟨.moduleDoc, 1, 1, .unqualified 7, false, false⟩
  let ws : Workspace := ⟨[modM]⟩
  have h := hall ws modM modLink topX rfl rfl rfl
  cases h

/-! ## Part 9: Kernel-Checked Executable Witnesses (`rfl`) & Zero-Trust Kernel Audits -/

section ExecutableWitnesses

private def wParamX : ParamDef := ⟨10, 5, 12, 1001⟩
private def wTypeParamT : TypeParamDef := ⟨20, 5, 8, 1002⟩
private def wFieldVal : FieldDef := ⟨30, 12, 4, 1003, .exported⟩
private def wFieldPriv : FieldDef := ⟨31, 13, 4, 1004, .localOnly⟩

private def wFnAdd : ItemDef :=
  ⟨1, .fnDecl, .exported, 5, 9, 0, 2001, some 3001, [wParamX], [wTypeParamT], [], [90]⟩

private def wStructPt : ItemDef :=
  ⟨2, .structDecl, .exported, 11, 16, 0, 2002, some 3002, [], [], [wFieldVal, wFieldPriv], []⟩

private def wTopX : ItemDef :=
  ⟨10, .constDecl, .exported, 20, 20, 0, 2003, none, [], [], [], []⟩

private def wPrivHelper : ItemDef :=
  ⟨3, .fnDecl, .localOnly, 25, 29, 0, 2004, none, [], [], [], []⟩

private def wModCore : ModuleDef :=
  ⟨1, 100, [wFnAdd, wStructPt, wTopX, wPrivHelper], [], []⟩

private def wLinkParamShadow : DocLinkSpan :=
  ⟨.itemDoc, 3, 4, .unqualified 10, false, false⟩

private def wLinkSelImport : DocLinkSpan :=
  ⟨.moduleDoc, 1, 1, .unqualified 1, false, false⟩

private def wLinkUnitQual : DocLinkSpan :=
  ⟨.moduleDoc, 2, 2, .modQualified 500 2, false, false⟩

private def wLinkLocalRejected : DocLinkSpan :=
  ⟨.moduleDoc, 3, 3, .pkgQualified 1 100 3, false, false⟩

private def wLinkFencedIgnored : DocLinkSpan :=
  ⟨.moduleDoc, 4, 4, .unqualified 9999, true, false⟩

private def wModAppClean : ModuleDef :=
  ⟨2, 200,
    [],
    [.selective 1 100 1 1 0, .unitAlias 1 100 500 2 0],
    [wLinkSelImport, wLinkUnitQual, wLinkFencedIgnored]⟩

private def wWsClean : Workspace := ⟨[wModCore, wModAppClean]⟩

-- 1. Parameter `[10]` shadows top-level const `[10]` inside `wFnAdd`'s `///` doc comment:
example : resolveDocSpan wWsClean wModCore wLinkParamShadow =
    some (.tierParam, .resParam 1 100 wFnAdd wParamX) := rfl

-- 2. Same-module HTML link compiles to in-page `#anchor`:
example : compileHtmlLink wWsClean wModCore wLinkParamShadow =
    .okHref (.samePage (.param .fnDecl 1 10)) := rfl

-- 3. Cross-package selective import compiles to cross-page HTML href:
example : compileHtmlLink wWsClean wModAppClean wLinkSelImport =
    .okHref (.crossPage ⟨1, 100⟩ (some (.item .fnDecl 1))) := rfl

-- 4. LSP definition and hover agree on cross-package unit-qualified `[core.Pt]`:
example : lspDefinition wWsClean wModAppClean wLinkUnitQual =
    some ⟨1, 100, 11, 0⟩ := rfl

example : lspHover wWsClean wModAppClean wLinkUnitQual =
    some ⟨2002, some 3002, .structDecl⟩ := rfl

-- 5. Cross-package lookup of `localOnly` helper is rejected (`none` / `brokenLink`):
example : lspDefinition wWsClean wModAppClean wLinkLocalRejected = none := rfl

example : compileHtmlLink wWsClean wModAppClean wLinkLocalRejected =
    .brokenLink (.pkgQualified 1 100 3) := rfl

-- 6. Fenced code block `[9999]` is ignored cleanly by both LSP and HTML compiler:
example : compileHtmlLink wWsClean wModAppClean wLinkFencedIgnored = .ignoredCode := rfl

-- 7. `--strict-links` passes with zero issues on `wWsClean`:
example : strictLinksVerify wWsClean = [] := rfl

-- 8. Path-segment sanitization strips `"../.."` traversal to safe fallback `"item"`:
example : sanitizeSegChars ['.', '.', '/', '.', '.'] = ['-'] := rfl
example : sanitizeSegChars ['.', '.'] = ['i', 't', 'e', 'm'] := rfl

-- 9. Doc-build pipeline completes in 4 steps to `phaseDone` on `wWsClean`:
example : runDocBuild 4 (.phaseScan wWsClean) =
    .phaseDone ⟨emittedPages wWsClean, emitWorkspaceHtmlLinks wWsClean⟩ := rfl

end ExecutableWitnesses

/-! ### Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.DocHtmlCrossLinkResolutionSound.resolvesRel_iff_resolveTarget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms resolvesRel_iff_resolveTarget

/-- info: 'ZedVerify.DocHtmlCrossLinkResolutionSound.resolvesRel_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms resolvesRel_deterministic

/-- info: 'ZedVerify.DocHtmlCrossLinkResolutionSound.cross_module_never_resolves_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cross_module_never_resolves_local

/-- info: 'ZedVerify.DocHtmlCrossLinkResolutionSound.lsp_def_never_dangles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lsp_def_never_dangles

/-- info: 'ZedVerify.DocHtmlCrossLinkResolutionSound.sanitizeSegChars_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sanitizeSegChars_safe

/-- info: 'ZedVerify.DocHtmlCrossLinkResolutionSound.emittedModuleAnchors_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms emittedModuleAnchors_nodup

/-- info: 'ZedVerify.DocHtmlCrossLinkResolutionSound.compileHtmlLink_ok_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms compileHtmlLink_ok_valid

/-- info: 'ZedVerify.DocHtmlCrossLinkResolutionSound.strict_links_zero_broken_internal_links' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms strict_links_zero_broken_internal_links

/-- info: 'ZedVerify.DocHtmlCrossLinkResolutionSound.lsp_html_cross_link_parity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lsp_html_cross_link_parity

/-- info: 'ZedVerify.DocHtmlCrossLinkResolutionSound.docBuild_termination_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms docBuild_termination_sound

/-- info: 'ZedVerify.DocHtmlCrossLinkResolutionSound.neg_ctrl_missing_local_vis_guard_leaks_private' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_ctrl_missing_local_vis_guard_leaks_private

/-- info: 'ZedVerify.DocHtmlCrossLinkResolutionSound.neg_ctrl_reversed_shadowing_breaks_param_precedence' does not depend on any axioms -/
#guard_msgs in
#print axioms neg_ctrl_reversed_shadowing_breaks_param_precedence

end ZedVerify.DocHtmlCrossLinkResolutionSound
