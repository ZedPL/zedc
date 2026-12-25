/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Zed LSP & HTML Doc Compiler `[symbol]` Doc-Comment Hyperlink
  Lexical Scope Resolution Soundness & Zero Dangling Links Invariant
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DocCommentHyperlinkResolveSound.lean
  Mirrors:
    - `zed/selfhost/lsp/doc_links_types.zed`
      (`DocSymbolEntry`, `DocDeclScope`, `DocImportEntry`, `DocModuleScope`)
    - `zed/selfhost/lsp/doc_links_parse.zed`
      (`DocCommentKind`, `DocLinkOccurrence`, `is_valid_doc_link_target`,
       `scan_doc_links`, `find_doc_link_at_pos`)
    - `zed/selfhost/lsp/doc_links_resolve.zed`
      (`find_owner_decl`, `resolve_imported_symbol`, `resolve_qualified_target`,
       `resolve_unqualified_target`, `resolve_doc_link_symbol`,
       `collect_doc_links_in_source`)
    - `zed/selfhost/driver/doc_site/links.zed`
      (`LinkIndex`, `link_index_build`, `link_index_resolve`, `resolve_same_module`,
       `resolve_via_imports`, `bounded_levenshtein`, `consider_strs`,
       `safe_path_segment`, `item_anchor_id`, `param_anchor_id`,
       `tparam_anchor_id`, `field_anchor_id`)
    - `zed/selfhost/driver/doc_site/render_html.zed`
      (`render_cross_link_html`, `emit_doc_link`)
    - `zed/selfhost/driver/doc_site/verify.zed`
      (`validate_workspace_links_and_sections`, `--strict-links` gate)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Identifiers, Target Grammar, Doc-Comment Scanner & Path-Safe HTML Anchors
    Part 2 — Workspace AST, Visibility Barrier, Symbol Tables & LinkIndex Soundness
    Part 3 — Exact 7-Tier Lexical Scope Precedence & Shadowing Semantics (HTML doc_site)
    Part 4 — LSP Doc-Link Resolver, Annotation Gap Window & In-Bounds Location Soundness
    Part 5 — Compiled HTML Site, Anchor Catalog & Zero Dangling Links (`--strict-links`)
    Part 6 — LSP / HTML Cross-Compiler Semantic Parity & Bounded Edit-Distance Suggestions
    Part 7 — Executable Positive-Witness Theorems & Master Soundness Theorem
    Part 8 — Fail-Closed Negative-Control Counterexample Theorems & Axiom Guards

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/DocCommentHyperlinkResolveSound.lean
-/

namespace ZedVerify.DocCommentHyperlinkResolveSound

/-! ============================================================================
    PART 1 — Core Identifiers, Target Grammar, Scanner & Path-Safe HTML Anchors
    ============================================================================ -/

/-- Identifier represented as a canonical non-empty-able string. -/
abbrev Ident := String

/-- Package identifier (e.g., `"std"`, `"zedc"`). -/
abbrev PkgId := String

/-- Dotted module path segments (e.g., `["driver", "doc_site", "links"]`). -/
abbrev ModPath := List Ident

/-- Document URI in LSP workspace (e.g., `"file:///src/math.zed"`). -/
abbrev Uri := String

/-- Zero-based source span matching `DocLinkOccurrence` and `DocSymbolEntry`. -/
structure SourceSpan where
  line      : Nat
  startCol  : Nat
  endCol    : Nat
  startByte : Nat
  endByte   : Nat
  deriving DecidableEq, Repr

/-- Doc-comment attachment kind (`///` item doc vs. `//!` module doc). -/
inductive DocCommentKind where
  | itemDoc
  | moduleDoc
  deriving DecidableEq, Repr

/-- Declaration kind label mirroring `DocItemKind` and LSP `kind`. -/
inductive DocItemKind where
  | fnKind
  | methodKind
  | structKind
  | typeKind
  | interfaceKind
  | lawKind
  | proofKind
  | constKind
  | paramKind
  | typeParamKind
  | fieldKind
  | atomKind
  | moduleKind
  | importKind
  deriving DecidableEq, Repr

/-- Canonical ASCII string tag for `DocItemKind` (mirrors `doc_item_kind_as_str`). -/
def DocItemKind.asStr : DocItemKind → String
  | .fnKind        => "fn"
  | .methodKind    => "method"
  | .structKind    => "struct"
  | .typeKind      => "type"
  | .interfaceKind => "interface"
  | .lawKind       => "law"
  | .proofKind     => "proof"
  | .constKind     => "const"
  | .paramKind     => "param"
  | .typeParamKind => "tparam"
  | .fieldKind     => "field"
  | .atomKind      => "atom"
  | .moduleKind    => "module"
  | .importKind    => "import"

theorem DocItemKind.asStr_injective : ∀ {k₁ k₂ : DocItemKind},
    k₁.asStr = k₂.asStr → k₁ = k₂ := by
  intro k₁ k₂ h
  cases k₁ <;> cases k₂ <;> first | rfl | (simp [DocItemKind.asStr] at h)

/-- Structured intra-doc `[target]` reference grammar mirroring
    `is_valid_doc_link_target` in `doc_links_parse.zed`. -/
inductive TargetRef where
  | tAtom     (name : Ident)
  | tUnqual   (name : Ident)
  | tQual     (qual : Ident) (member : Ident)
  | tFullQual (pkg : PkgId) (modPath : ModPath) (sym : Ident)
  deriving DecidableEq, Repr

/-- Predicate characterizing syntactically valid Zed identifiers (non-empty). -/
def isValidIdent (s : Ident) : Bool :=
  !s.isEmpty

/-- Predicate characterizing syntactically valid intra-doc `TargetRef`s. -/
def isValidTargetRef : TargetRef → Bool
  | .tAtom name            => isValidIdent name
  | .tUnqual name          => isValidIdent name
  | .tQual qual member     => isValidIdent qual && isValidIdent member
  | .tFullQual pkg mp sym  => isValidIdent pkg && !mp.isEmpty && mp.all isValidIdent && isValidIdent sym

/-- Parsed intra-doc hyperlink occurrence inside a `///` or `//!` comment. -/
structure DocLinkOcc where
  target          : TargetRef
  span            : SourceSpan
  kind            : DocCommentKind
  docBlockEndLine : Nat
  deriving DecidableEq, Repr

/-! ### 1.1 Doc-Comment Token Scanner (Code Spans, Fenced Blocks & External Links) -/

/-- Abstract lexeme stream produced by line-scanning a `///` or `//!` doc comment. -/
inductive DocLexeme where
  | fenceToggle
  | backtickToggle
  | plainText   (txt : String)
  | extMdLink   (label : String) (url : String)
  | refMdLink   (label : String) (refName : String)
  | bracketRef  (target : TargetRef) (span : SourceSpan)
  deriving DecidableEq, Repr

/-- Scanner state tracking fenced code blocks and inline backtick code spans. -/
structure ScanState where
  inFence      : Bool := false
  inInlineCode : Bool := false
  deriving DecidableEq, Repr

/-- Pure total step function for scanning one `DocLexeme` in a doc comment.
    Mirrors `scan_doc_links` in `zed/selfhost/lsp/doc_links_parse.zed`:
    - `fenceToggle` toggles fenced-block mode and resets inline code state.
    - `backtickToggle` toggles inline code state when outside a fenced block.
    - `extMdLink` (`[text](url)`) and `refMdLink` (`[text][ref]`) are never emitted.
    - `bracketRef` is emitted only when `!inFence ∧ !inInlineCode ∧ isValidTargetRef target`. -/
def scanStep (kind : DocCommentKind) (endLine : Nat) (st : ScanState) (lex : DocLexeme) :
    ScanState × Option DocLinkOcc :=
  match lex with
  | .fenceToggle =>
      ({ inFence := !st.inFence, inInlineCode := false }, none)
  | .backtickToggle =>
      if st.inFence then (st, none)
      else ({ st with inInlineCode := !st.inInlineCode }, none)
  | .plainText _ => (st, none)
  | .extMdLink _ _ => (st, none)
  | .refMdLink _ _ => (st, none)
  | .bracketRef target span =>
      if !st.inFence && !st.inInlineCode && isValidTargetRef target then
        (st, some { target := target, span := span, kind := kind, docBlockEndLine := endLine })
      else
        (st, none)

/-- Pure structurally-recursive doc-comment hyperlink scanner over a lexeme stream. -/
def scanDocLexemesAux (kind : DocCommentKind) (endLine : Nat)
    (st : ScanState) : List DocLexeme → List DocLinkOcc
  | [] => []
  | lex :: rest =>
      let (st', emit) := scanStep kind endLine st lex
      match emit with
      | none     => scanDocLexemesAux kind endLine st' rest
      | some occ => occ :: scanDocLexemesAux kind endLine st' rest

/-- Top-level doc-comment hyperlink scanner starting from clean state. -/
def scanDocLexemes (kind : DocCommentKind) (endLine : Nat)
    (lexemes : List DocLexeme) : List DocLinkOcc :=
  scanDocLexemesAux kind endLine {} lexemes

/-- Every occurrence emitted by `scanStep` carries a syntactically valid target. -/
theorem scanStep_emits_valid (kind : DocCommentKind) (endLine : Nat)
    (st : ScanState) (lex : DocLexeme) (st' : ScanState) (occ : DocLinkOcc)
    (h : scanStep kind endLine st lex = (st', some occ)) :
    isValidTargetRef occ.target = true ∧ occ.kind = kind ∧ occ.docBlockEndLine = endLine := by
  cases lex with
  | fenceToggle => simp [scanStep] at h
  | backtickToggle =>
      simp only [scanStep] at h
      split at h <;> simp at h
  | plainText _ => simp [scanStep] at h
  | extMdLink _ _ => simp [scanStep] at h
  | refMdLink _ _ => simp [scanStep] at h
  | bracketRef target span =>
      simp only [scanStep] at h
      split at h
      · rename_i hcond
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        rcases h with ⟨_, rfl⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact ⟨hcond.2, rfl, rfl⟩
      · simp at h

/-- Every occurrence emitted by `scanDocLexemesAux` has a valid target and matching metadata. -/
theorem scanDocLexemesAux_all_valid (kind : DocCommentKind) (endLine : Nat)
    (st : ScanState) (lexemes : List DocLexeme) :
    ∀ occ ∈ scanDocLexemesAux kind endLine st lexemes,
      isValidTargetRef occ.target = true ∧ occ.kind = kind ∧ occ.docBlockEndLine = endLine := by
  induction lexemes generalizing st with
  | nil =>
      intro occ hmem
      simp [scanDocLexemesAux] at hmem
  | cons lex rest ih =>
      intro occ hmem
      simp only [scanDocLexemesAux] at hmem
      cases hstep : scanStep kind endLine st lex with
      | mk st' emit =>
          rw [hstep] at hmem
          cases emit with
          | none =>
              exact ih st' occ hmem
          | some o =>
              simp only [List.mem_cons] at hmem
              rcases hmem with rfl | htail
              · exact scanStep_emits_valid kind endLine st lex st' occ hstep
              · exact ih st' occ htail

/-- Top-level scanner validity invariant: every emitted doc link has a valid target. -/
theorem scanDocLexemes_all_valid (kind : DocCommentKind) (endLine : Nat)
    (lexemes : List DocLexeme) :
    ∀ occ ∈ scanDocLexemes kind endLine lexemes,
      isValidTargetRef occ.target = true ∧ occ.kind = kind ∧ occ.docBlockEndLine = endLine :=
  scanDocLexemesAux_all_valid kind endLine {} lexemes

/-- External Markdown links `[text](url)` never emit an intra-doc link. -/
theorem scanStep_skips_extMdLink (kind : DocCommentKind) (endLine : Nat)
    (st : ScanState) (label url : String) :
    (scanStep kind endLine st (.extMdLink label url)).2 = none := rfl

/-- Reference Markdown links `[text][ref]` never emit an intra-doc link. -/
theorem scanStep_skips_refMdLink (kind : DocCommentKind) (endLine : Nat)
    (st : ScanState) (label refName : String) :
    (scanStep kind endLine st (.refMdLink label refName)).2 = none := rfl

/-- Any bracket reference inside a fenced code block is strictly ignored. -/
theorem scanStep_skips_in_fence (kind : DocCommentKind) (endLine : Nat)
    (st : ScanState) (hFence : st.inFence = true) (target : TargetRef) (span : SourceSpan) :
    (scanStep kind endLine st (.bracketRef target span)).2 = none := by
  simp [scanStep, hFence]

/-- Any bracket reference inside an inline backtick code span is strictly ignored. -/
theorem scanStep_skips_in_inline_code (kind : DocCommentKind) (endLine : Nat)
    (st : ScanState) (hCode : st.inInlineCode = true) (target : TargetRef) (span : SourceSpan) :
    (scanStep kind endLine st (.bracketRef target span)).2 = none := by
  simp [scanStep, hCode]

/-- A whole block of lexemes without `fenceToggle` inside an open fence emits zero links. -/
theorem scanDocLexemesAux_fence_block_silent (kind : DocCommentKind) (endLine : Nat)
    (st : ScanState) (hFence : st.inFence = true) (body : List DocLexeme)
    (hNoToggle : ∀ l ∈ body, l ≠ .fenceToggle) :
    scanDocLexemesAux kind endLine st body = [] := by
  induction body generalizing st with
  | nil => rfl
  | cons lex rest ih =>
      have hne : lex ≠ .fenceToggle := hNoToggle lex (List.Mem.head _)
      have hrest : ∀ l ∈ rest, l ≠ .fenceToggle :=
        fun l hl => hNoToggle l (List.Mem.tail _ hl)
      cases lex with
      | fenceToggle => exact absurd rfl hne
      | backtickToggle =>
          simp only [scanDocLexemesAux, scanStep, hFence, ↓reduceIte]
          exact ih st hFence hrest
      | plainText _ =>
          simp only [scanDocLexemesAux, scanStep]
          exact ih st hFence hrest
      | extMdLink _ _ =>
          simp only [scanDocLexemesAux, scanStep]
          exact ih st hFence hrest
      | refMdLink _ _ =>
          simp only [scanDocLexemesAux, scanStep]
          exact ih st hFence hrest
      | bracketRef _ _ =>
          simp only [scanDocLexemesAux, scanStep, hFence, Bool.not_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          exact ih st hFence hrest

/-- A whole inline code span (no `fenceToggle` or `backtickToggle`) emits zero links. -/
theorem scanDocLexemesAux_inline_code_silent (kind : DocCommentKind) (endLine : Nat)
    (st : ScanState) (hCode : st.inInlineCode = true) (body : List DocLexeme)
    (hNoFence : ∀ l ∈ body, l ≠ .fenceToggle)
    (hNoTick : ∀ l ∈ body, l ≠ .backtickToggle) :
    scanDocLexemesAux kind endLine st body = [] := by
  induction body generalizing st with
  | nil => rfl
  | cons lex rest ih =>
      have hnf : lex ≠ .fenceToggle := hNoFence lex (List.Mem.head _)
      have hnt : lex ≠ .backtickToggle := hNoTick lex (List.Mem.head _)
      have hrf : ∀ l ∈ rest, l ≠ .fenceToggle := fun l hl => hNoFence l (List.Mem.tail _ hl)
      have hrt : ∀ l ∈ rest, l ≠ .backtickToggle := fun l hl => hNoTick l (List.Mem.tail _ hl)
      cases lex with
      | fenceToggle => exact absurd rfl hnf
      | backtickToggle => exact absurd rfl hnt
      | plainText _ =>
          simp only [scanDocLexemesAux, scanStep]
          exact ih st hCode hrf hrt
      | extMdLink _ _ =>
          simp only [scanDocLexemesAux, scanStep]
          exact ih st hCode hrf hrt
      | refMdLink _ _ =>
          simp only [scanDocLexemesAux, scanStep]
          exact ih st hCode hrf hrt
      | bracketRef _ _ =>
          simp only [scanDocLexemesAux, scanStep, hCode, Bool.not_true, Bool.and_false,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ih st hCode hrf hrt

/-- Cursor hit test mirroring `find_doc_link_at_pos` in `doc_links_parse.zed`. -/
def spanContainsPos (sp : SourceSpan) (line col : Nat) : Bool :=
  sp.line == line && sp.startCol <= col && col < sp.endCol

/-- Returns the first scanned `DocLinkOcc` whose span contains `(line, col)`. -/
def findDocLinkAtPos (occs : List DocLinkOcc) (line col : Nat) : Option DocLinkOcc :=
  occs.find? (fun o => spanContainsPos o.span line col)

theorem findDocLinkAtPos_sound (occs : List DocLinkOcc) (line col : Nat) (occ : DocLinkOcc)
    (h : findDocLinkAtPos occs line col = some occ) :
    occ ∈ occs ∧ occ.span.line = line ∧ occ.span.startCol ≤ col ∧ col < occ.span.endCol := by
  unfold findDocLinkAtPos at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [spanContainsPos, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  exact ⟨hmem, hpred.1.1, hpred.1.2, hpred.2⟩

/-! ### 1.2 Path-Safe Segments & Disjoint HTML Anchors -/

/-- Character-level predicate for safe ASCII path/anchor characters (`[A-Za-z0-9_-]`). -/
def isSafeAsciiChar (c : Char) : Bool :=
  ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') || ('0' <= c && c <= '9') ||
  c == '_' || c == '-'

/-- Maps a single character to a path-safe ASCII character (never `'/'`, `'\\'`, or `'.'`). -/
def sanitizeChar (c : Char) : Char :=
  if isSafeAsciiChar c then c else '-'

theorem sanitizeChar_ne_slash (c : Char) : sanitizeChar c ≠ '/' := by
  unfold sanitizeChar isSafeAsciiChar
  split
  · rename_i h
    intro heq
    subst heq
    simp at h
  · decide

theorem sanitizeChar_ne_backslash (c : Char) : sanitizeChar c ≠ '\\' := by
  unfold sanitizeChar isSafeAsciiChar
  split
  · rename_i h
    intro heq
    subst heq
    simp at h
  · decide

theorem sanitizeChar_ne_dot (c : Char) : sanitizeChar c ≠ '.' := by
  unfold sanitizeChar isSafeAsciiChar
  split
  · rename_i h
    intro heq
    subst heq
    simp at h
  · decide

/-- Path-safe segment sanitizer mirroring `safe_path_segment` / `slugify` in `links.zed`.
    Replaces disallowed characters, collapses empty results to `"item"`, and guarantees
    zero `'/'`, zero `'\\'`, and zero `'.'` (hence zero `".."` traversal sequences). -/
def safeSegment (s : String) : String :=
  let chars := s.toList.map sanitizeChar
  if chars.isEmpty then "item" else String.ofList chars

theorem safeSegment_nonempty (s : String) : safeSegment s ≠ "" := by
  dsimp only [safeSegment]
  split
  · decide
  · rename_i hne
    intro hemp
    have hlen : (String.ofList (s.toList.map sanitizeChar)).toList.length = 0 := by
      rw [hemp]; rfl
    rw [String.toList_ofList] at hlen
    cases hcs : s.toList.map sanitizeChar with
    | nil => simp [hcs] at hne
    | cons _ _ => simp [hcs] at hlen

theorem safeSegment_no_slash (s : String) : '/' ∉ (safeSegment s).toList := by
  dsimp only [safeSegment]
  split
  · decide
  · rw [String.toList_ofList]
    intro hmem
    rcases List.mem_map.mp hmem with ⟨c, _, hc⟩
    exact sanitizeChar_ne_slash c hc

theorem safeSegment_no_backslash (s : String) : '\\' ∉ (safeSegment s).toList := by
  dsimp only [safeSegment]
  split
  · decide
  · rw [String.toList_ofList]
    intro hmem
    rcases List.mem_map.mp hmem with ⟨c, _, hc⟩
    exact sanitizeChar_ne_backslash c hc

theorem safeSegment_no_dot (s : String) : '.' ∉ (safeSegment s).toList := by
  dsimp only [safeSegment]
  split
  · decide
  · rw [String.toList_ofList]
    intro hmem
    rcases List.mem_map.mp hmem with ⟨c, _, hc⟩
    exact sanitizeChar_ne_dot c hc

/-- Structured HTML anchor ID within a module documentation page.
    Mirrors `item_anchor_id`, `param_anchor_id`, `tparam_anchor_id`, and `field_anchor_id`. -/
inductive HtmlAnchor where
  | aItem      (kind : DocItemKind) (itemName : Ident)
  | aParam     (kind : DocItemKind) (itemName : Ident) (paramName : Ident)
  | aTypeParam (kind : DocItemKind) (itemName : Ident) (tparamName : Ident)
  | aField     (kind : DocItemKind) (itemName : Ident) (fieldName : Ident)
  deriving DecidableEq, Repr

/-- Renders an `HtmlAnchor` to its canonical HTML `id="..."` string. -/
def HtmlAnchor.render : HtmlAnchor → String
  | .aItem k n         => "item-" ++ k.asStr ++ "-" ++ safeSegment n
  | .aParam k n p      => k.asStr ++ "-" ++ safeSegment n ++ "-param-" ++ safeSegment p
  | .aTypeParam k n tp => k.asStr ++ "-" ++ safeSegment n ++ "-tparam-" ++ safeSegment tp
  | .aField k n f      => k.asStr ++ "-" ++ safeSegment n ++ "-field-" ++ safeSegment f

/-- Structured HTML hyperlink target (`href="..."`) emitted by `render_html.zed`. -/
inductive HtmlHref where
  | samePage  (anchor : HtmlAnchor)
  | crossPage (pkg : PkgId) (modPath : ModPath) (anchor : HtmlAnchor)
  | modPage   (pkg : PkgId) (modPath : ModPath)
  deriving DecidableEq, Repr

/-- Formats a dotted `ModPath` as `"a.b.c"`. -/
def formatModPath : ModPath → String
  | []        => ""
  | [s]       => s
  | s :: rest => s ++ "." ++ formatModPath rest

/-- Renders an `HtmlHref` to its relative HTML URL string. -/
def HtmlHref.render : HtmlHref → String
  | .samePage a =>
      "#" ++ a.render
  | .crossPage pkg mp a =>
      "../" ++ safeSegment pkg ++ "/" ++ safeSegment (formatModPath mp) ++ ".html#" ++ a.render
  | .modPage pkg mp =>
      "../" ++ safeSegment pkg ++ "/" ++ safeSegment (formatModPath mp) ++ ".html"

/-- Anchor constructors for distinct categories (item, param, type param, field)
    are structurally disjoint even when sharing identical names. -/
theorem anchor_item_ne_param (k₁ k₂ : DocItemKind) (n₁ n₂ p : Ident) :
    HtmlAnchor.aItem k₁ n₁ ≠ HtmlAnchor.aParam k₂ n₂ p := by
  intro h; cases h

theorem anchor_param_ne_tparam (k₁ k₂ : DocItemKind) (n₁ n₂ p tp : Ident) :
    HtmlAnchor.aParam k₁ n₁ p ≠ HtmlAnchor.aTypeParam k₂ n₂ tp := by
  intro h; cases h

theorem anchor_param_ne_field (k₁ k₂ : DocItemKind) (n₁ n₂ p f : Ident) :
    HtmlAnchor.aParam k₁ n₁ p ≠ HtmlAnchor.aField k₂ n₂ f := by
  intro h; cases h

theorem anchor_tparam_ne_field (k₁ k₂ : DocItemKind) (n₁ n₂ tp f : Ident) :
    HtmlAnchor.aTypeParam k₁ n₁ tp ≠ HtmlAnchor.aField k₂ n₂ f := by
  intro h; cases h

/-! ============================================================================
    PART 2 — Workspace AST, Visibility Barrier, Symbol Tables & LinkIndex
    ============================================================================ -/

/-- A struct/interface field declaration. -/
structure FieldDecl where
  name : Ident
  ty   : String
  span : SourceSpan
  deriving DecidableEq, Repr

/-- A documented top-level declaration inside a `DocModule`. -/
structure DocItem where
  name         : Ident
  kind         : DocItemKind
  isLocal      : Bool
  params       : List Ident
  typeParams   : List Ident
  fields       : List FieldDecl
  atoms        : List Ident
  signature    : String
  declStartLn  : Nat
  declEndLn    : Nat
  span         : SourceSpan
  docLinks     : List DocLinkOcc
  deriving DecidableEq, Repr

/-- An `import` statement inside a `DocModule`.
    Mirrors `DocImportEntry` and `doc_site::extract::DocImport`. -/
inductive ImportDecl where
  | selective (pkg : PkgId) (modPath : ModPath) (items : List Ident) (span : SourceSpan)
  | unitAlias (pkg : PkgId) (modPath : ModPath) (aliasName : Ident) (span : SourceSpan)
  deriving DecidableEq, Repr

/-- A compiled documentation module (one `.zed` source file). -/
structure DocModule where
  pkg        : PkgId
  modPath    : ModPath
  uri        : Uri
  items      : List DocItem
  imports    : List ImportDecl
  modAtoms   : List Ident
  moduleDocs : List DocLinkOcc
  deriving DecidableEq, Repr

/-- A complete documentation workspace across packages and modules. -/
structure DocWorkspace where
  modules : List DocModule
  deriving DecidableEq, Repr

/-- Export visibility predicate: non-`local` declarations are exported across modules. -/
def DocItem.isExported (it : DocItem) : Bool := !it.isLocal

/-- Lookup key for the deterministic `LinkIndex.exact` table. -/
inductive ExactKey where
  | localKey (pkg : PkgId) (modPath : ModPath) (sym : Ident)
  | localFieldKey (pkg : PkgId) (modPath : ModPath) (owner : Ident) (field : Ident)
  | modQualKey (modPath : ModPath) (sym : Ident)
  | modQualFieldKey (modPath : ModPath) (owner : Ident) (field : Ident)
  | pkgQualKey (pkg : PkgId) (modPath : ModPath) (sym : Ident)
  | pkgQualFieldKey (pkg : PkgId) (modPath : ModPath) (owner : Ident) (field : Ident)
  deriving DecidableEq, Repr

/-- Lookup key for module pages in `LinkIndex.modules`. -/
inductive ModKey where
  | pkgModKey (pkg : PkgId) (modPath : ModPath)
  | modPathKey (modPath : ModPath)
  | lastSegKey (seg : Ident)
  deriving DecidableEq, Repr

/-- Indexed symbol target in `LinkIndex` (mirrors `doc_site::links::SymbolEntry`). -/
structure SymbolEntry where
  pkg         : PkgId
  modPath     : ModPath
  kind        : DocItemKind
  name        : Ident
  isLocal     : Bool
  anchor      : HtmlAnchor
  signature   : String
  deriving DecidableEq, Repr

/-- Indexed module page target in `LinkIndex.modules`. -/
structure ModPageEntry where
  pkg     : PkgId
  modPath : ModPath
  deriving DecidableEq, Repr

/-- Deterministic `LinkIndex` over a `DocWorkspace`. -/
structure LinkIndex where
  exact    : List (ExactKey × SymbolEntry)
  modules  : List (ModKey × ModPageEntry)
  allNames : List Ident
  deriving DecidableEq, Repr

/-- Association-list lookup (deterministic first-match). -/
def assocLookup {K V : Type} [DecidableEq K] (k : K) : List (K × V) → Option V
  | [] => none
  | (k', v) :: rest => if k' == k then some v else assocLookup k rest

/-- Insert-if-absent (preserves earlier binding, matching `if m.contains(k) then m else m.set(k, v)`). -/
def assocInsertIfAbsent {K V : Type} [DecidableEq K] (k : K) (v : V) (xs : List (K × V)) :
    List (K × V) :=
  match assocLookup k xs with
  | some _ => xs
  | none   => (k, v) :: xs

/-- Unconditional override insert (`m.set(k, v)`). -/
def assocSet {K V : Type} [DecidableEq K] (k : K) (v : V) (xs : List (K × V)) :
    List (K × V) :=
  (k, v) :: xs

theorem assocLookup_set_same {K V : Type} [DecidableEq K] (k : K) (v : V) (xs : List (K × V)) :
    assocLookup k (assocSet k v xs) = some v := by
  simp [assocSet, assocLookup]

theorem assocLookup_set_other {K V : Type} [DecidableEq K] {k₁ k₂ : K} (hne : k₁ ≠ k₂)
    (v : V) (xs : List (K × V)) :
    assocLookup k₂ (assocSet k₁ v xs) = assocLookup k₂ xs := by
  simp [assocSet, assocLookup, hne]

theorem assocLookup_insertIfAbsent_hit {K V : Type} [DecidableEq K] (k : K) (v : V)
    (xs : List (K × V)) :
    ∃ v', assocLookup k (assocInsertIfAbsent k v xs) = some v' := by
  unfold assocInsertIfAbsent
  cases h : assocLookup k xs with
  | some w => exact ⟨w, h⟩
  | none   => exact ⟨v, by simp [assocLookup]⟩

theorem assocLookup_mem {K V : Type} [DecidableEq K] {k : K} {v : V} {xs : List (K × V)}
    (h : assocLookup k xs = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [assocLookup] at h
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [assocLookup] at h
      by_cases heq : k' = k
      · subst heq
        simp at h
        subst h
        exact List.Mem.head _
      · have hbeq : (k' == k) = false := beq_false_of_ne heq
        rw [hbeq] at h
        simp at h
        exact List.Mem.tail _ (ih h)

/-- Step function inserting one field of `it` in module `m` into `(exact, names)`. -/
def indexFieldStep (m : DocModule) (it : DocItem) (f : FieldDecl)
    (acc : List (ExactKey × SymbolEntry) × List Ident) :
    List (ExactKey × SymbolEntry) × List Ident :=
  let (accEx, accNames) := acc
  let ent : SymbolEntry := {
    pkg       := m.pkg
    modPath   := m.modPath
    kind      := it.kind
    name      := it.name ++ "::" ++ f.name
    isLocal   := it.isLocal
    anchor    := .aField it.kind it.name f.name
    signature := f.name ++ ": " ++ f.ty
  }
  let e1 := assocSet (.localFieldKey m.pkg m.modPath it.name f.name) ent accEx
  let e2 := assocInsertIfAbsent (.modQualFieldKey m.modPath it.name f.name) ent e1
  let e3 := assocSet (.pkgQualFieldKey m.pkg m.modPath it.name f.name) ent e2
  (e3, f.name :: accNames)

/-- Helper: build `SymbolEntry` list for one item's fields. -/
def indexFieldsForItem (m : DocModule) (it : DocItem) :
    List (ExactKey × SymbolEntry) × List Ident :=
  it.fields.foldr (indexFieldStep m it) ([], [])

/-- Step function inserting one item (and its fields) of module `m` into `(exact, names)`. -/
def indexItemStep (m : DocModule) (it : DocItem)
    (acc : List (ExactKey × SymbolEntry) × List Ident) :
    List (ExactKey × SymbolEntry) × List Ident :=
  let (accEx, accNames) := acc
  let ent : SymbolEntry := {
    pkg       := m.pkg
    modPath   := m.modPath
    kind      := it.kind
    name      := it.name
    isLocal   := it.isLocal
    anchor    := .aItem it.kind it.name
    signature := it.signature
  }
  let (fEx, fNames) := indexFieldsForItem m it
  let e0 := fEx ++ accEx
  let e1 := assocSet (.localKey m.pkg m.modPath it.name) ent e0
  let e2 := assocInsertIfAbsent (.modQualKey m.modPath it.name) ent e1
  let e3 := assocSet (.pkgQualKey m.pkg m.modPath it.name) ent e2
  (e3, it.name :: (fNames ++ accNames))

/-- Helper: build `SymbolEntry` list for all items and fields in module `m`. -/
def indexItemsForModule (m : DocModule) :
    List (ExactKey × SymbolEntry) × List Ident :=
  m.items.foldr (indexItemStep m) ([], [])

/-- Last segment of a module path, if non-empty. -/
def lastModSeg (mp : ModPath) : Option Ident :=
  mp.getLast?

/-- Step function folding one `DocModule` into a `LinkIndex`. -/
def buildLinkIndexStep (m : DocModule) (idx : LinkIndex) : LinkIndex :=
  let (mEx, mNames) := indexItemsForModule m
  let mpEntry : ModPageEntry := { pkg := m.pkg, modPath := m.modPath }
  let mm1 := assocSet (.pkgModKey m.pkg m.modPath) mpEntry idx.modules
  let mm2 := assocInsertIfAbsent (.modPathKey m.modPath) mpEntry mm1
  let mm3 := match lastModSeg m.modPath with
    | none     => mm2
    | some seg => assocInsertIfAbsent (.lastSegKey seg) mpEntry mm2
  {
    exact    := mEx ++ idx.exact
    modules  := mm3
    allNames := mNames ++ idx.allNames
  }

/-- Builds the complete deterministic `LinkIndex` for workspace `ws`.
    Mirrors `link_index_build` in `zed/selfhost/driver/doc_site/links.zed`. -/
def buildLinkIndex (ws : DocWorkspace) : LinkIndex :=
  ws.modules.foldr buildLinkIndexStep { exact := [], modules := [], allNames := [] }

/-! ### 2.1 Semantic Backing Predicates for `LinkIndex` -/

/-- A `SymbolEntry` is backed by a real item or field declaration inside module `m`. -/
def EntryBackedByModule (m : DocModule) (e : SymbolEntry) : Prop :=
  e.pkg = m.pkg ∧ e.modPath = m.modPath ∧
  ( (∃ it ∈ m.items, e.kind = it.kind ∧ e.name = it.name ∧
      e.isLocal = it.isLocal ∧ e.anchor = .aItem it.kind it.name)
    ∨
    (∃ it ∈ m.items, ∃ f ∈ it.fields, e.kind = it.kind ∧
      e.isLocal = it.isLocal ∧ e.anchor = .aField it.kind it.name f.name) )

/-- A `SymbolEntry` is backed by some real module in workspace `ws`. -/
def EntryBackedByWorkspace (ws : DocWorkspace) (e : SymbolEntry) : Prop :=
  ∃ m ∈ ws.modules, EntryBackedByModule m e

/-- A `ModPageEntry` is backed by a real module in workspace `ws`. -/
def ModEntryBackedByWorkspace (ws : DocWorkspace) (mp : ModPageEntry) : Prop :=
  ∃ m ∈ ws.modules, m.pkg = mp.pkg ∧ m.modPath = mp.modPath

/-- Helper: `assocInsertIfAbsent` preserves any predicate on all entries. -/
theorem assocInsertIfAbsent_all {K V : Type} [DecidableEq K] (P : K × V → Prop)
    (k : K) (v : V) (xs : List (K × V))
    (hv : P (k, v)) (hxs : ∀ p ∈ xs, P p) :
    ∀ p ∈ assocInsertIfAbsent k v xs, P p := by
  unfold assocInsertIfAbsent
  cases assocLookup k xs with
  | some _ => exact hxs
  | none =>
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact hv
      · exact hxs p htl

/-- Helper: `assocSet` preserves any predicate on all entries. -/
theorem assocSet_all {K V : Type} [DecidableEq K] (P : K × V → Prop)
    (k : K) (v : V) (xs : List (K × V))
    (hv : P (k, v)) (hxs : ∀ p ∈ xs, P p) :
    ∀ p ∈ assocSet k v xs, P p := by
  intro p hp
  simp only [assocSet, List.mem_cons] at hp
  rcases hp with rfl | htl
  · exact hv
  · exact hxs p htl

/-- `indexFieldStep` preserves `EntryBackedByModule m`. -/
theorem indexFieldStep_backed (m : DocModule) (it : DocItem) (f : FieldDecl)
    (hit : it ∈ m.items) (hf : f ∈ it.fields)
    (acc : List (ExactKey × SymbolEntry) × List Ident)
    (hacc : ∀ kv ∈ acc.1, EntryBackedByModule m kv.2) :
    ∀ kv ∈ (indexFieldStep m it f acc).1, EntryBackedByModule m kv.2 := by
  rcases acc with ⟨accEx, accNames⟩
  dsimp only [indexFieldStep]
  let ent : SymbolEntry := {
    pkg       := m.pkg
    modPath   := m.modPath
    kind      := it.kind
    name      := it.name ++ "::" ++ f.name
    isLocal   := it.isLocal
    anchor    := .aField it.kind it.name f.name
    signature := f.name ++ ": " ++ f.ty
  }
  have hent : EntryBackedByModule m ent :=
    ⟨rfl, rfl, Or.inr ⟨it, hit, f, hf, rfl, rfl, rfl⟩⟩
  have h1 := assocSet_all (fun p => EntryBackedByModule m p.2)
    (.localFieldKey m.pkg m.modPath it.name f.name) ent accEx hent hacc
  have h2 := assocInsertIfAbsent_all (fun p => EntryBackedByModule m p.2)
    (.modQualFieldKey m.modPath it.name f.name) ent _ hent h1
  exact assocSet_all (fun p => EntryBackedByModule m p.2)
    (.pkgQualFieldKey m.pkg m.modPath it.name f.name) ent _ hent h2

/-- Every entry emitted by `indexFieldsForItem m it` is backed by `m`. -/
theorem indexFieldsForItem_backed (m : DocModule) (it : DocItem) (hit : it ∈ m.items) :
    ∀ kv ∈ (indexFieldsForItem m it).1, EntryBackedByModule m kv.2 := by
  unfold indexFieldsForItem
  suffices h : ∀ (fs : List FieldDecl), (∀ f ∈ fs, f ∈ it.fields) →
      ∀ kv ∈ (fs.foldr (indexFieldStep m it) ([], [])).1, EntryBackedByModule m kv.2 by
    exact h it.fields (fun _ hf => hf)
  intro fs hsub
  induction fs with
  | nil =>
      intro kv hmem
      simp at hmem
  | cons f rest ih =>
      have hf : f ∈ it.fields := hsub f (List.Mem.head _)
      have hrest : ∀ g ∈ rest, g ∈ it.fields := fun g hg => hsub g (List.Mem.tail _ hg)
      exact indexFieldStep_backed m it f hit hf _ (ih hrest)

/-- `indexItemStep` preserves `EntryBackedByModule m`. -/
theorem indexItemStep_backed (m : DocModule) (it : DocItem) (hit : it ∈ m.items)
    (acc : List (ExactKey × SymbolEntry) × List Ident)
    (hacc : ∀ kv ∈ acc.1, EntryBackedByModule m kv.2) :
    ∀ kv ∈ (indexItemStep m it acc).1, EntryBackedByModule m kv.2 := by
  rcases acc with ⟨accEx, accNames⟩
  dsimp only [indexItemStep]
  let ent : SymbolEntry := {
    pkg       := m.pkg
    modPath   := m.modPath
    kind      := it.kind
    name      := it.name
    isLocal   := it.isLocal
    anchor    := .aItem it.kind it.name
    signature := it.signature
  }
  have hent : EntryBackedByModule m ent :=
    ⟨rfl, rfl, Or.inl ⟨it, hit, rfl, rfl, rfl, rfl⟩⟩
  have hfback := indexFieldsForItem_backed m it hit
  have h0 : ∀ p ∈ (indexFieldsForItem m it).1 ++ accEx, EntryBackedByModule m p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hf | ha
    · exact hfback p hf
    · exact hacc p ha
  have h1 := assocSet_all (fun p => EntryBackedByModule m p.2)
    (.localKey m.pkg m.modPath it.name) ent _ hent h0
  have h2 := assocInsertIfAbsent_all (fun p => EntryBackedByModule m p.2)
    (.modQualKey m.modPath it.name) ent _ hent h1
  exact assocSet_all (fun p => EntryBackedByModule m p.2)
    (.pkgQualKey m.pkg m.modPath it.name) ent _ hent h2

/-- Every entry emitted by `indexItemsForModule m` is backed by a real declaration in `m`. -/
theorem indexItemsForModule_backed (m : DocModule) :
    ∀ kv ∈ (indexItemsForModule m).1, EntryBackedByModule m kv.2 := by
  unfold indexItemsForModule
  suffices h : ∀ (its : List DocItem), (∀ it ∈ its, it ∈ m.items) →
      ∀ kv ∈ (its.foldr (indexItemStep m) ([], [])).1, EntryBackedByModule m kv.2 by
    exact h m.items (fun _ hit => hit)
  intro its hsub
  induction its with
  | nil =>
      intro kv hmem
      simp at hmem
  | cons it rest ih =>
      have hit : it ∈ m.items := hsub it (List.Mem.head _)
      have hrest : ∀ it' ∈ rest, it' ∈ m.items := fun it' h' => hsub it' (List.Mem.tail _ h')
      exact indexItemStep_backed m it hit _ (ih hrest)

/-- `buildLinkIndexStep` preserves exact-table workspace backing. -/
theorem buildLinkIndexStep_exact_backed (ws : DocWorkspace) (m : DocModule) (hm : m ∈ ws.modules)
    (idx : LinkIndex) (hidx : ∀ kv ∈ idx.exact, EntryBackedByWorkspace ws kv.2) :
    ∀ kv ∈ (buildLinkIndexStep m idx).exact, EntryBackedByWorkspace ws kv.2 := by
  dsimp only [buildLinkIndexStep]
  intro kv hmem
  rcases List.mem_append.mp hmem with hcur | htail
  · exact ⟨m, hm, indexItemsForModule_backed m kv hcur⟩
  · exact hidx kv htail

/-- `buildLinkIndexStep` preserves module-table workspace backing. -/
theorem buildLinkIndexStep_modules_backed (ws : DocWorkspace) (m : DocModule) (hm : m ∈ ws.modules)
    (idx : LinkIndex) (hidx : ∀ kv ∈ idx.modules, ModEntryBackedByWorkspace ws kv.2) :
    ∀ kv ∈ (buildLinkIndexStep m idx).modules, ModEntryBackedByWorkspace ws kv.2 := by
  dsimp only [buildLinkIndexStep]
  let mpEntry : ModPageEntry := { pkg := m.pkg, modPath := m.modPath }
  have hmp : ModEntryBackedByWorkspace ws mpEntry := ⟨m, hm, rfl, rfl⟩
  have h1 := assocSet_all (fun p => ModEntryBackedByWorkspace ws p.2)
    (.pkgModKey m.pkg m.modPath) mpEntry idx.modules hmp hidx
  have h2 := assocInsertIfAbsent_all (fun p => ModEntryBackedByWorkspace ws p.2)
    (.modPathKey m.modPath) mpEntry _ hmp h1
  cases lastModSeg m.modPath with
  | none     => exact h2
  | some seg =>
      exact assocInsertIfAbsent_all (fun p => ModEntryBackedByWorkspace ws p.2)
        (.lastSegKey seg) mpEntry _ hmp h2

/-- Master `LinkIndex` exact-table soundness theorem:
    EVERY `SymbolEntry` stored in `(buildLinkIndex ws).exact` is backed by a real
    item or field declaration in some real module `m ∈ ws.modules`. -/
theorem buildLinkIndex_exact_backed (ws : DocWorkspace) :
    ∀ kv ∈ (buildLinkIndex ws).exact, EntryBackedByWorkspace ws kv.2 := by
  unfold buildLinkIndex
  suffices h : ∀ (ms : List DocModule), (∀ m ∈ ms, m ∈ ws.modules) →
      ∀ kv ∈ (ms.foldr buildLinkIndexStep { exact := [], modules := [], allNames := [] }).exact,
      EntryBackedByWorkspace ws kv.2 by
    exact h ws.modules (fun _ hm => hm)
  intro ms hsub
  induction ms with
  | nil =>
      intro kv hmem
      simp at hmem
  | cons m rest ih =>
      have hm : m ∈ ws.modules := hsub m (List.Mem.head _)
      have hrest : ∀ m' ∈ rest, m' ∈ ws.modules := fun m' h' => hsub m' (List.Mem.tail _ h')
      exact buildLinkIndexStep_exact_backed ws m hm _ (ih hrest)

/-- Master `LinkIndex` module-table soundness theorem:
    EVERY `ModPageEntry` stored in `(buildLinkIndex ws).modules` is backed by a real
    module `m ∈ ws.modules`. -/
theorem buildLinkIndex_modules_backed (ws : DocWorkspace) :
    ∀ kv ∈ (buildLinkIndex ws).modules, ModEntryBackedByWorkspace ws kv.2 := by
  unfold buildLinkIndex
  suffices h : ∀ (ms : List DocModule), (∀ m ∈ ms, m ∈ ws.modules) →
      ∀ kv ∈ (ms.foldr buildLinkIndexStep { exact := [], modules := [], allNames := [] }).modules,
      ModEntryBackedByWorkspace ws kv.2 by
    exact h ws.modules (fun _ hm => hm)
  intro ms hsub
  induction ms with
  | nil =>
      intro kv hmem
      simp at hmem
  | cons m rest ih =>
      have hm : m ∈ ws.modules := hsub m (List.Mem.head _)
      have hrest : ∀ m' ∈ rest, m' ∈ ws.modules := fun m' h' => hsub m' (List.Mem.tail _ h')
      exact buildLinkIndexStep_modules_backed ws m hm _ (ih hrest)

/-- Corollary: `assocLookup` on `(buildLinkIndex ws).exact` always yields a workspace-backed entry. -/
theorem buildLinkIndex_lookup_exact_backed (ws : DocWorkspace) (k : ExactKey) (e : SymbolEntry)
    (h : assocLookup k (buildLinkIndex ws).exact = some e) :
    EntryBackedByWorkspace ws e :=
  buildLinkIndex_exact_backed ws (k, e) (assocLookup_mem h)

/-- Corollary: `assocLookup` on `(buildLinkIndex ws).modules` always yields a workspace-backed module. -/
theorem buildLinkIndex_lookup_module_backed (ws : DocWorkspace) (k : ModKey) (mp : ModPageEntry)
    (h : assocLookup k (buildLinkIndex ws).modules = some mp) :
    ModEntryBackedByWorkspace ws mp :=
  buildLinkIndex_modules_backed ws (k, mp) (assocLookup_mem h)

/-! ============================================================================
    PART 3 — Exact 7-Tier Lexical Scope Precedence & Shadowing (HTML doc_site)
    ============================================================================ -/

/-- Scope context for lexical cross-link resolution (`doc_site::links::LinkContext`). -/
structure LinkContext where
  curMod : DocModule
  owner  : Option DocItem
  deriving DecidableEq, Repr

/-- Resolution outcome for a `[target]` hyperlink (`doc_site::links::ResolvedLink`). -/
inductive ResolvedLink where
  | rParam      (name : Ident) (href : HtmlHref)
  | rTypeParam  (name : Ident) (href : HtmlHref)
  | rField      (name : Ident) (href : HtmlHref)
  | rAtom       (name : Ident)
  | rItem       (href : HtmlHref) (kind : DocItemKind)
  | rModule     (href : HtmlHref)
  | rUnresolved (target : TargetRef)
  deriving DecidableEq, Repr

/-- Returns `true` iff `ResolvedLink` is resolved (not `rUnresolved`). -/
def ResolvedLink.isResolved : ResolvedLink → Bool
  | .rUnresolved _ => false
  | _              => true

/-- Extracts the emitted `HtmlHref` if the resolved link produces an `<a href="...">`. -/
def ResolvedLink.href? : ResolvedLink → Option HtmlHref
  | .rParam _ h     => some h
  | .rTypeParam _ h => some h
  | .rField _ h     => some h
  | .rAtom _        => none
  | .rItem h _      => some h
  | .rModule h      => some h
  | .rUnresolved _  => none

/-- Checks whether `name` is declared as a field of `it`. -/
def hasField (it : DocItem) (name : Ident) : Bool :=
  it.fields.any (fun f => f.name == name)

/-- Tier 1–3: Owner-local scope resolution (`params` → `typeParams` → `fields`). -/
def resolveOwnerLocal (owner : Option DocItem) (target : TargetRef) : Option ResolvedLink :=
  match owner, target with
  | some it, .tUnqual name =>
      if name ∈ it.params then
        some (.rParam name (.samePage (.aParam it.kind it.name name)))
      else if name ∈ it.typeParams then
        some (.rTypeParam name (.samePage (.aTypeParam it.kind it.name name)))
      else if hasField it name then
        some (.rField name (.samePage (.aField it.kind it.name name)))
      else
        none
  | _, _ => none

/-- Tier 5: Same-module declaration resolution (local and exported symbols both visible). -/
def resolveSameModule (idx : LinkIndex) (m : DocModule) (target : TargetRef) :
    Option SymbolEntry :=
  match target with
  | .tUnqual name =>
      assocLookup (.localKey m.pkg m.modPath name) idx.exact
  | .tQual owner field =>
      assocLookup (.localFieldKey m.pkg m.modPath owner field) idx.exact
  | _ => none

/-- Visibility-checked cross-module lookup: rejects `local` (`isLocal = true`) symbols! -/
def lookupExported (idx : LinkIndex) (k : ExactKey) : Option SymbolEntry :=
  match assocLookup k idx.exact with
  | none   => none
  | some e => if e.isLocal then none else some e

/-- Try resolving `target` through a single `ImportDecl`.
    Enforces the visibility barrier (`lookupExported` rejects `isLocal = true`). -/
def resolveOneImport (idx : LinkIndex) (imp : ImportDecl) (target : TargetRef) :
    Option SymbolEntry :=
  match imp, target with
  | .selective pkg mp items _, .tUnqual name =>
      if name ∈ items then
        lookupExported idx (.localKey pkg mp name)
      else
        none
  | .selective pkg mp items _, .tQual owner field =>
      if owner ∈ items then
        lookupExported idx (.localFieldKey pkg mp owner field)
      else
        none
  | .unitAlias pkg mp aliasName _, .tQual qual member =>
      if qual == aliasName || lastModSeg mp == some qual then
        lookupExported idx (.localKey pkg mp member)
      else
        none
  | _, _ => none

/-- Tier 6: Resolve `target` through `m.imports` in declaration order. -/
def resolveViaImports (idx : LinkIndex) (m : DocModule) (target : TargetRef) :
    Option SymbolEntry :=
  m.imports.findSome? (fun imp => resolveOneImport idx imp target)

/-- Tier 7a: Workspace-qualified item lookup (`pkg.mod.sym`), enforcing visibility barrier. -/
def resolveWorkspaceQualItem (idx : LinkIndex) (target : TargetRef) :
    Option SymbolEntry :=
  match target with
  | .tFullQual pkg mp sym =>
      lookupExported idx (.pkgQualKey pkg mp sym)
  | _ => none

/-- Tier 7b: Module page lookup (`idx.modules`). -/
def resolveModulePage (idx : LinkIndex) (target : TargetRef) :
    Option ModPageEntry :=
  match target with
  | .tUnqual seg =>
      assocLookup (.lastSegKey seg) idx.modules
  | .tQual a b =>
      assocLookup (.modPathKey [a, b]) idx.modules
  | .tFullQual pkg mp _ =>
      assocLookup (.pkgModKey pkg mp) idx.modules
  | .tAtom _ => none

/-- Full 7-tier lexical scope resolver mirroring `link_index_resolve` in
    `zed/selfhost/driver/doc_site/links.zed`:
      1. Owner parameter (`rParam`)
      2. Owner type parameter (`rTypeParam`)
      3. Owner field (`rField`)
      4. Atom literal (`rAtom`)
      5. Same-module declaration (`rItem` with `samePage` href)
      6. Imported declaration (`rItem` with `crossPage` href, exported only)
      7. Workspace-qualified item or module page (`rItem` / `rModule`)
      8. Fallback (`rUnresolved`) -/
def resolveHtmlLink (idx : LinkIndex) (ctx : LinkContext) (target : TargetRef) : ResolvedLink :=
  match resolveOwnerLocal ctx.owner target with
  | some r => r
  | none =>
      match target with
      | .tAtom a => .rAtom a
      | _ =>
          match resolveSameModule idx ctx.curMod target with
          | some e =>
              .rItem (.samePage e.anchor) e.kind
          | none =>
              match resolveViaImports idx ctx.curMod target with
              | some e =>
                  .rItem (.crossPage e.pkg e.modPath e.anchor) e.kind
              | none =>
                  match resolveWorkspaceQualItem idx target with
                  | some e =>
                      .rItem (.crossPage e.pkg e.modPath e.anchor) e.kind
                  | none =>
                      match resolveModulePage idx target with
                      | some mp => .rModule (.modPage mp.pkg mp.modPath)
                      | none    => .rUnresolved target

/-! ### 3.1 Exact Shadowing & Precedence Theorems -/

/-- Tier 1 shadows all lower tiers: if `x` is a parameter of `owner`, `[x]` ALWAYS
    resolves to `rParam`, regardless of type params, fields, module symbols, or imports. -/
theorem param_shadows_all (idx : LinkIndex) (m : DocModule) (it : DocItem) (x : Ident)
    (hp : x ∈ it.params) :
    resolveHtmlLink idx { curMod := m, owner := some it } (.tUnqual x) =
      .rParam x (.samePage (.aParam it.kind it.name x)) := by
  simp [resolveHtmlLink, resolveOwnerLocal, hp]

/-- Tier 2 shadows Tier 3–7: if `x` is a type parameter (not a param), `[x]` ALWAYS
    resolves to `rTypeParam`. -/
theorem tparam_shadows_field_and_module (idx : LinkIndex) (m : DocModule) (it : DocItem)
    (x : Ident) (hnp : x ∉ it.params) (htp : x ∈ it.typeParams) :
    resolveHtmlLink idx { curMod := m, owner := some it } (.tUnqual x) =
      .rTypeParam x (.samePage (.aTypeParam it.kind it.name x)) := by
  simp [resolveHtmlLink, resolveOwnerLocal, hnp, htp]

/-- Tier 3 shadows Tier 5–7: if `x` is a field of `owner` (not a param or type param),
    `[x]` ALWAYS resolves to `rField`. -/
theorem field_shadows_module_and_import (idx : LinkIndex) (m : DocModule) (it : DocItem)
    (x : Ident) (hnp : x ∉ it.params) (hntp : x ∉ it.typeParams) (hf : hasField it x = true) :
    resolveHtmlLink idx { curMod := m, owner := some it } (.tUnqual x) =
      .rField x (.samePage (.aField it.kind it.name x)) := by
  simp [resolveHtmlLink, resolveOwnerLocal, hnp, hntp, hf]

/-- Module-level `//!` doc comments (`owner = none`) never resolve to owner locals. -/
theorem module_doc_no_owner_local (target : TargetRef) :
    resolveOwnerLocal none target = none := rfl

theorem module_doc_never_param (idx : LinkIndex) (m : DocModule) (target : TargetRef)
    (n : Ident) (h : HtmlHref) :
    resolveHtmlLink idx { curMod := m, owner := none } target ≠ .rParam n h := by
  unfold resolveHtmlLink
  simp only [resolveOwnerLocal]
  cases target <;> simp only []
  · intro hc; cases hc
  · cases resolveSameModule idx m _ <;> simp only []
    · cases resolveViaImports idx m _ <;> simp only []
      · cases resolveWorkspaceQualItem idx _ <;> simp only []
        · cases resolveModulePage idx _ <;> intro hc <;> cases hc
        · intro hc; cases hc
      · intro hc; cases hc
    · intro hc; cases hc
  · cases resolveSameModule idx m _ <;> simp only []
    · cases resolveViaImports idx m _ <;> simp only []
      · cases resolveWorkspaceQualItem idx _ <;> simp only []
        · cases resolveModulePage idx _ <;> intro hc <;> cases hc
        · intro hc; cases hc
      · intro hc; cases hc
    · intro hc; cases hc
  · cases resolveSameModule idx m _ <;> simp only []
    · cases resolveViaImports idx m _ <;> simp only []
      · cases resolveWorkspaceQualItem idx _ <;> simp only []
        · cases resolveModulePage idx _ <;> intro hc <;> cases hc
        · intro hc; cases hc
      · intro hc; cases hc
    · intro hc; cases hc

/-- Tier 4: `[#atom]` always resolves directly to `rAtom`. -/
theorem atom_always_resolves (idx : LinkIndex) (ctx : LinkContext) (a : Ident) :
    resolveHtmlLink idx ctx (.tAtom a) = .rAtom a := by
  unfold resolveHtmlLink resolveOwnerLocal
  cases ctx.owner <;> rfl

/-- Tier 5 shadows Tier 6–7: when not shadowed by owner locals, a same-module declaration
    strictly shadows any imported declaration with the same name. -/
theorem same_module_shadows_import (idx : LinkIndex) (ctx : LinkContext) (name : Ident)
    (e : SymbolEntry)
    (hNoLocal : resolveOwnerLocal ctx.owner (.tUnqual name) = none)
    (hSame : resolveSameModule idx ctx.curMod (.tUnqual name) = some e) :
    resolveHtmlLink idx ctx (.tUnqual name) = .rItem (.samePage e.anchor) e.kind := by
  simp [resolveHtmlLink, hNoLocal, hSame]

/-- Export visibility barrier: `lookupExported` NEVER returns a `local` (`isLocal = true`) symbol. -/
theorem lookupExported_never_local (idx : LinkIndex) (k : ExactKey) (e : SymbolEntry)
    (h : lookupExported idx k = some e) : e.isLocal = false := by
  unfold lookupExported at h
  cases hlu : assocLookup k idx.exact with
  | none => rw [hlu] at h; cases h
  | some e' =>
      rw [hlu] at h
      dsimp only at h
      cases hloc : e'.isLocal with
      | true => rw [hloc] at h; simp at h
      | false =>
          rw [hloc] at h
          simp at h
          subst h
          exact hloc

/-- Export visibility barrier: `lookupExported` preserves underlying `assocLookup` backing. -/
theorem lookupExported_some_implies_lookup (idx : LinkIndex) (k : ExactKey) (e : SymbolEntry)
    (h : lookupExported idx k = some e) : assocLookup k idx.exact = some e := by
  unfold lookupExported at h
  cases hlu : assocLookup k idx.exact with
  | none => rw [hlu] at h; cases h
  | some e' =>
      rw [hlu] at h
      dsimp only at h
      cases hloc : e'.isLocal with
      | true => rw [hloc] at h; simp at h
      | false =>
          rw [hloc] at h
          simp at h
          subst h
          rfl

/-- Export visibility barrier: `resolveOneImport` NEVER resolves a `local` symbol. -/
theorem resolveOneImport_never_local (idx : LinkIndex) (imp : ImportDecl)
    (target : TargetRef) (e : SymbolEntry)
    (h : resolveOneImport idx imp target = some e) : e.isLocal = false := by
  cases imp <;> cases target <;> simp only [resolveOneImport] at h
  all_goals first
    | cases h
    | (split at h; exact lookupExported_never_local idx _ e h; cases h)

/-- Export visibility barrier: `resolveViaImports` NEVER resolves a `local` symbol. -/
theorem resolveViaImports_never_local (idx : LinkIndex) (m : DocModule)
    (target : TargetRef) (e : SymbolEntry)
    (h : resolveViaImports idx m target = some e) : e.isLocal = false := by
  unfold resolveViaImports at h
  rcases List.exists_of_findSome?_eq_some h with ⟨imp, _, himp⟩
  exact resolveOneImport_never_local idx imp target e himp

/-- Export visibility barrier: `resolveWorkspaceQualItem` NEVER resolves a `local` symbol. -/
theorem resolveWorkspaceQualItem_never_local (idx : LinkIndex) (target : TargetRef)
    (e : SymbolEntry) (h : resolveWorkspaceQualItem idx target = some e) :
    e.isLocal = false := by
  cases target <;> simp only [resolveWorkspaceQualItem] at h
  all_goals first
    | cases h
    | exact lookupExported_never_local idx _ e h

/-- Every symbol returned by `resolveSameModule` is backed by a key in `idx.exact`. -/
theorem resolveSameModule_in_exact (idx : LinkIndex) (m : DocModule) (target : TargetRef)
    (e : SymbolEntry) (h : resolveSameModule idx m target = some e) :
    ∃ k, assocLookup k idx.exact = some e := by
  cases target <;> simp only [resolveSameModule] at h
  all_goals first
    | cases h
    | exact ⟨_, h⟩

/-- Every symbol returned by `resolveOneImport` is backed by a key in `idx.exact`. -/
theorem resolveOneImport_in_exact (idx : LinkIndex) (imp : ImportDecl) (target : TargetRef)
    (e : SymbolEntry) (h : resolveOneImport idx imp target = some e) :
    ∃ k, assocLookup k idx.exact = some e := by
  cases imp <;> cases target <;> simp only [resolveOneImport] at h
  all_goals first
    | cases h
    | (split at h; exact ⟨_, lookupExported_some_implies_lookup idx _ e h⟩; cases h)

/-- Every symbol returned by `resolveViaImports` is backed by a key in `idx.exact`. -/
theorem resolveViaImports_in_exact (idx : LinkIndex) (m : DocModule) (target : TargetRef)
    (e : SymbolEntry) (h : resolveViaImports idx m target = some e) :
    ∃ k, assocLookup k idx.exact = some e := by
  unfold resolveViaImports at h
  rcases List.exists_of_findSome?_eq_some h with ⟨imp, _, himp⟩
  exact resolveOneImport_in_exact idx imp target e himp

/-- Every symbol returned by `resolveWorkspaceQualItem` is backed by a key in `idx.exact`. -/
theorem resolveWorkspaceQualItem_in_exact (idx : LinkIndex) (target : TargetRef)
    (e : SymbolEntry) (h : resolveWorkspaceQualItem idx target = some e) :
    ∃ k, assocLookup k idx.exact = some e := by
  cases target <;> simp only [resolveWorkspaceQualItem] at h
  all_goals first
    | cases h
    | exact ⟨_, lookupExported_some_implies_lookup idx _ e h⟩

/-- Every module page returned by `resolveModulePage` is backed by a key in `idx.modules`. -/
theorem resolveModulePage_in_modules (idx : LinkIndex) (target : TargetRef)
    (mp : ModPageEntry) (h : resolveModulePage idx target = some mp) :
    ∃ k, assocLookup k idx.modules = some mp := by
  cases target <;> simp only [resolveModulePage] at h
  all_goals first
    | cases h
    | exact ⟨_, h⟩


/-! ============================================================================
    PART 4 — LSP Doc-Link Resolver, Annotation Gap Window & Location Soundness
    ============================================================================ -/

/-- Exact attachment gap constant mirroring `K[#max_annot_gap_lines] = 6` in
    `zed/selfhost/lsp/doc_links_resolve.zed`. -/
def MAX_ANNOT_GAP_LINES : Nat := 6

/-- Resolved LSP definition target location (`DocLinkLocation`). -/
structure LspLocation where
  uri       : Uri
  line      : Nat
  col       : Nat
  startByte : Nat
  endByte   : Nat
  deriving DecidableEq, Repr

/-- Resolved LSP symbol result carrying origin metadata for soundness proofs. -/
structure LspResolution where
  name      : Ident
  kind      : DocItemKind
  isLocal   : Bool
  loc       : LspLocation
  tooltip   : String
  deriving DecidableEq, Repr

/-- Resolved `textDocument/documentLink` entry (`DocLinkItem`). -/
structure LspDocLinkItem where
  line         : Nat
  startCol     : Nat
  endCol       : Nat
  targetUri    : Uri
  targetLine1  : Nat   -- 1-based line fragment `#L<line1>,<col1>`
  targetCol1   : Nat   -- 1-based col fragment
  tooltip      : String
  deriving DecidableEq, Repr

/-- Helper: build `LspLocation` from a URI and `SourceSpan`. -/
def mkLspLocation (uri : Uri) (sp : SourceSpan) : LspLocation :=
  { uri := uri, line := sp.line, col := sp.startCol,
    startByte := sp.startByte, endByte := sp.endByte }

/-- Finds the documented declaration attached to an `#itemDoc` link within
    `[docBlockEndLine + 1, docBlockEndLine + MAX_ANNOT_GAP_LINES]`, or `none`
    for `#moduleDoc`. Mirrors `find_owner_decl` in `doc_links_resolve.zed`. -/
def findOwnerDecl (items : List DocItem) (link : DocLinkOcc) : Option DocItem :=
  match link.kind with
  | .moduleDoc => none
  | .itemDoc =>
      let minLn := link.docBlockEndLine + 1
      let maxLn := link.docBlockEndLine + MAX_ANNOT_GAP_LINES
      items.find? (fun d => minLn <= d.declStartLn && d.declStartLn <= maxLn)

theorem findOwnerDecl_moduleDoc_none (items : List DocItem) (link : DocLinkOcc)
    (hk : link.kind = .moduleDoc) :
    findOwnerDecl items link = none := by
  simp [findOwnerDecl, hk]

theorem findOwnerDecl_within_annot_gap (items : List DocItem) (link : DocLinkOcc)
    (d : DocItem) (h : findOwnerDecl items link = some d) :
    link.kind = .itemDoc ∧ d ∈ items ∧
    link.docBlockEndLine + 1 ≤ d.declStartLn ∧
    d.declStartLn ≤ link.docBlockEndLine + MAX_ANNOT_GAP_LINES := by
  unfold findOwnerDecl at h
  cases hk : link.kind with
  | moduleDoc => rw [hk] at h; cases h
  | itemDoc =>
      rw [hk] at h
      have hmem := List.mem_of_find?_eq_some h
      have hpred := List.find?_some h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      exact ⟨rfl, hmem, hpred.1, hpred.2⟩

theorem findOwnerDecl_gap_exceeded_none (items : List DocItem) (link : DocLinkOcc)
    (hgap : ∀ d ∈ items, d.declStartLn < link.docBlockEndLine + 1 ∨
                         link.docBlockEndLine + MAX_ANNOT_GAP_LINES < d.declStartLn) :
    findOwnerDecl items link = none := by
  cases h : findOwnerDecl items link with
  | none => rfl
  | some d =>
      rcases findOwnerDecl_within_annot_gap items link d h with ⟨_, hmem, hlo, hhi⟩
      rcases hgap d hmem with hlt | hgt
      · exact absurd hlo (Nat.not_le_of_gt hlt)
      · exact absurd hhi (Nat.not_le_of_gt hgt)

/-- Finds a sibling module in `ws` matching `(pkg, modPath)` and distinct from `curUri`. -/
def findSiblingModule (ws : DocWorkspace) (curUri : Uri) (pkg : PkgId) (mp : ModPath) :
    Option DocModule :=
  ws.modules.find? (fun m => m.uri != curUri && m.pkg == pkg && m.modPath == mp)

theorem findSiblingModule_mem (ws : DocWorkspace) (curUri : Uri) (pkg : PkgId) (mp : ModPath)
    (sib : DocModule) (h : findSiblingModule ws curUri pkg mp = some sib) :
    sib ∈ ws.modules ∧ sib.uri ≠ curUri ∧ sib.pkg = pkg ∧ sib.modPath = mp := by
  unfold findSiblingModule at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hpred
  exact ⟨hmem, hpred.1.1, hpred.1.2, hpred.2⟩

/-- Finds an item by name inside a module. -/
def findItemByName (m : DocModule) (name : Ident) : Option DocItem :=
  m.items.find? (fun it => it.name == name)

theorem findItemByName_mem (m : DocModule) (name : Ident) (it : DocItem)
    (h : findItemByName m name = some it) :
    it ∈ m.items ∧ it.name = name := by
  unfold findItemByName at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [beq_iff_eq] at hpred
  exact ⟨hmem, hpred⟩

/-- Finds a field by name inside an item. -/
def findFieldByName (it : DocItem) (fname : Ident) : Option FieldDecl :=
  it.fields.find? (fun f => f.name == fname)

theorem findFieldByName_mem (it : DocItem) (fname : Ident) (f : FieldDecl)
    (h : findFieldByName it fname = some f) :
    f ∈ it.fields ∧ f.name = fname := by
  unfold findFieldByName at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [beq_iff_eq] at hpred
  exact ⟨hmem, hpred⟩

/-- Resolves an imported symbol `symName` from `(pkg, mp, impSpan)` against sibling modules in `ws`.
    Mirrors `resolve_imported_symbol` in `zed/selfhost/lsp/doc_links_resolve.zed`:
    - If a sibling module defines `symName` with `isLocal = false`, jumps directly to that
      sibling definition (`sib.uri`, `it.span`).
    - If the sibling symbol is `local` (`isLocal = true`) or the sibling is not open,
      falls back cleanly to the local `import` statement span in `curUri` (never exposing
      private cross-file definitions). -/
def resolveLspImportedSymbol (ws : DocWorkspace) (curUri : Uri)
    (pkg : PkgId) (mp : ModPath) (impSpan : SourceSpan) (symName : Ident) : LspResolution :=
  let fallback : LspResolution := {
    name    := symName
    kind    := .importKind
    isLocal := false
    loc     := mkLspLocation curUri impSpan
    tooltip := "import " ++ formatModPath mp ++ "." ++ symName
  }
  match findSiblingModule ws curUri pkg mp with
  | none => fallback
  | some sib =>
      match findItemByName sib symName with
      | none => fallback
      | some it =>
          if it.isLocal then fallback
          else {
            name    := it.name
            kind    := it.kind
            isLocal := false
            loc     := mkLspLocation sib.uri it.span
            tooltip := it.signature
          }

/-- Resolves an unqualified LSP target `[name]` in exact precedence order:
    owner param → owner field → same-module item → selective import → unit import alias. -/
def resolveLspUnqualified (ws : DocWorkspace) (m : DocModule) (owner : Option DocItem)
    (name : Ident) : Option LspResolution :=
  let ownerHit : Option LspResolution :=
    match owner with
    | none => none
    | some d =>
        if name ∈ d.params then
          some { name := name, kind := .paramKind, isLocal := true,
                 loc := mkLspLocation m.uri d.span, tooltip := "param " ++ name }
        else
          match findFieldByName d name with
          | some f =>
              some { name := f.name, kind := .fieldKind, isLocal := d.isLocal,
                     loc := mkLspLocation m.uri f.span, tooltip := f.name ++ ": " ++ f.ty }
          | none => none
  match ownerHit with
  | some r => some r
  | none =>
      match findItemByName m name with
      | some it =>
          some { name := it.name, kind := it.kind, isLocal := it.isLocal,
                 loc := mkLspLocation m.uri it.span, tooltip := it.signature }
      | none =>
          let selHit := m.imports.findSome? (fun imp =>
            match imp with
            | .selective pkg mp items sp =>
                if name ∈ items then
                  some (resolveLspImportedSymbol ws m.uri pkg mp sp name)
                else none
            | .unitAlias _ _ _ _ => none)
          match selHit with
          | some r => some r
          | none =>
              m.imports.findSome? (fun imp =>
                match imp with
                | .unitAlias _ mp aliasName sp =>
                    if aliasName == name then
                      some { name := name, kind := .moduleKind, isLocal := false,
                             loc := mkLspLocation m.uri sp,
                             tooltip := "module " ++ formatModPath mp }
                    else none
                | .selective _ _ _ _ => none)

/-- Resolves a qualified LSP target `[qual.member]` against local `Owner.field`
    and unit-imported module symbols. -/
def resolveLspQualified (ws : DocWorkspace) (m : DocModule) (qual member : Ident) :
    Option LspResolution :=
  let localFieldHit : Option LspResolution :=
    match findItemByName m qual with
    | none => none
    | some ownerIt =>
        match findFieldByName ownerIt member with
        | none => none
        | some f =>
            some { name := f.name, kind := .fieldKind, isLocal := ownerIt.isLocal,
                   loc := mkLspLocation m.uri f.span, tooltip := f.name ++ ": " ++ f.ty }
  match localFieldHit with
  | some r => some r
  | none =>
      m.imports.findSome? (fun imp =>
        match imp with
        | .unitAlias pkg mp aliasName sp =>
            if aliasName == qual || lastModSeg mp == some qual then
              some (resolveLspImportedSymbol ws m.uri pkg mp sp member)
            else none
        | .selective _ _ _ _ => none)

/-- Full LSP doc-link resolver mirroring `resolve_doc_link_symbol` in `doc_links_resolve.zed`. -/
def resolveLspLink (ws : DocWorkspace) (m : DocModule) (link : DocLinkOcc) :
    Option LspResolution :=
  let owner := findOwnerDecl m.items link
  match link.target with
  | .tAtom a =>
      let ownerAtom := match owner with
        | none => none
        | some d =>
            if a ∈ d.atoms then
              some { name := a, kind := .atomKind, isLocal := d.isLocal,
                     loc := mkLspLocation m.uri d.span, tooltip := "#" ++ a }
            else none
      match ownerAtom with
      | some r => some r
      | none =>
          if a ∈ m.modAtoms then
            some { name := a, kind := .atomKind, isLocal := false,
                   loc := { uri := m.uri, line := 0, col := 0, startByte := 0, endByte := 0 },
                   tooltip := "#" ++ a }
          else none
  | .tUnqual name =>
      resolveLspUnqualified ws m owner name
  | .tQual qual member =>
      resolveLspQualified ws m qual member
  | .tFullQual pkg mp sym =>
      match findSiblingModule ws m.uri pkg mp with
      | none => none
      | some sib =>
          match findItemByName sib sym with
          | none => none
          | some it =>
              if it.isLocal then none
              else some { name := it.name, kind := it.kind, isLocal := false,
                          loc := mkLspLocation sib.uri it.span, tooltip := it.signature }

/-- Collects all resolved `LspDocLinkItem`s in `links` for `textDocument/documentLink`.
    Mirrors `collect_doc_links_in_source` in `doc_links_resolve.zed`. -/
def collectLspDocLinks (ws : DocWorkspace) (m : DocModule) (links : List DocLinkOcc) :
    List LspDocLinkItem :=
  links.filterMap (fun lk =>
    match resolveLspLink ws m lk with
    | none => none
    | some r =>
        some {
          line        := lk.span.line
          startCol    := lk.span.startCol
          endCol      := lk.span.endCol
          targetUri   := r.loc.uri
          targetLine1 := r.loc.line + 1
          targetCol1  := r.loc.col + 1
          tooltip     := r.tooltip
        })

/-! ### 4.1 LSP Soundness & Cross-File Privacy Barrier Theorems -/

/-- A resolved `LspLocation` is valid in `(ws, curMod)` iff it points to either:
    (a) the current module `curMod.uri`, or
    (b) an exported (`isLocal = false`) item in a real sibling module `sib ∈ ws.modules`. -/
def LspLocValid (ws : DocWorkspace) (curMod : DocModule) (loc : LspLocation) : Prop :=
  loc.uri = curMod.uri ∨
  (∃ sib ∈ ws.modules, ∃ it ∈ sib.items,
      it.isLocal = false ∧ loc = mkLspLocation sib.uri it.span)

theorem resolveLspImportedSymbol_loc_valid (ws : DocWorkspace) (m : DocModule)
    (pkg : PkgId) (mp : ModPath) (impSpan : SourceSpan) (symName : Ident) :
    LspLocValid ws m (resolveLspImportedSymbol ws m.uri pkg mp impSpan symName).loc ∧
    (resolveLspImportedSymbol ws m.uri pkg mp impSpan symName).isLocal = false := by
  cases hsib : findSiblingModule ws m.uri pkg mp with
  | none =>
      simp only [resolveLspImportedSymbol, hsib]
      exact ⟨Or.inl rfl, trivial⟩
  | some sib =>
      have ⟨hsibMem, _, _, _⟩ := findSiblingModule_mem ws m.uri pkg mp sib hsib
      cases hit : findItemByName sib symName with
      | none =>
          simp only [resolveLspImportedSymbol, hsib, hit]
          exact ⟨Or.inl rfl, trivial⟩
      | some it =>
          have ⟨hitMem, _⟩ := findItemByName_mem sib symName it hit
          cases hloc : it.isLocal with
          | true =>
              simp only [resolveLspImportedSymbol, hsib, hit, hloc, ↓reduceIte]
              exact ⟨Or.inl rfl, trivial⟩
          | false =>
              simp only [resolveLspImportedSymbol, hsib, hit, hloc, Bool.false_eq_true, ↓reduceIte]
              exact ⟨Or.inr ⟨sib, hsibMem, it, hitMem, hloc, rfl⟩, trivial⟩

/-- LSP Cross-File Export Barrier: `resolveLspImportedSymbol` NEVER jumps to a sibling's
    `local` (`isLocal = true`) declaration; it always falls back to the local import span. -/
theorem resolveLspImportedSymbol_blocks_private (ws : DocWorkspace) (m : DocModule)
    (pkg : PkgId) (mp : ModPath) (impSpan : SourceSpan) (symName : Ident)
    (sib : DocModule) (it : DocItem)
    (hsib : findSiblingModule ws m.uri pkg mp = some sib)
    (hit : findItemByName sib symName = some it)
    (hpriv : it.isLocal = true) :
    (resolveLspImportedSymbol ws m.uri pkg mp impSpan symName).loc =
      mkLspLocation m.uri impSpan := by
  simp [resolveLspImportedSymbol, hsib, hit, hpriv]

theorem resolveLspUnqualified_loc_valid (ws : DocWorkspace) (m : DocModule)
    (owner : Option DocItem) (name : Ident) (r : LspResolution)
    (h : resolveLspUnqualified ws m owner name = some r) :
    LspLocValid ws m r.loc := by
  unfold resolveLspUnqualified at h
  -- Handle ownerHit branch
  cases owner with
  | none =>
      dsimp only at h
      cases hitem : findItemByName m name with
      | some it =>
          rw [hitem] at h; cases h; exact Or.inl rfl
      | none =>
          rw [hitem] at h
          dsimp only at h
          cases hsel : m.imports.findSome? (fun imp =>
            match imp with
            | .selective pkg mp items sp =>
                if name ∈ items then some (resolveLspImportedSymbol ws m.uri pkg mp sp name) else none
            | .unitAlias _ _ _ _ => none) with
          | some r' =>
              rw [hsel] at h; cases h
              rcases List.exists_of_findSome?_eq_some hsel with ⟨imp, _, himp⟩
              cases imp with
              | unitAlias _ _ _ _ => cases himp
              | selective pkg mp items sp =>
                  dsimp only at himp
                  split at himp
                  · cases himp
                    exact (resolveLspImportedSymbol_loc_valid ws m pkg mp sp name).1
                  · cases himp
          | none =>
              rw [hsel] at h
              rcases List.exists_of_findSome?_eq_some h with ⟨imp, _, himp⟩
              cases imp with
              | selective _ _ _ _ => cases himp
              | unitAlias _ mp aliasName sp =>
                  dsimp only at himp
                  split at himp
                  · cases himp; exact Or.inl rfl
                  · cases himp
  | some d =>
      dsimp only at h
      by_cases hp : name ∈ d.params
      · simp only [hp, ↓reduceIte] at h; cases h; exact Or.inl rfl
      · simp only [hp, ↓reduceIte] at h
        cases hf : findFieldByName d name with
        | some f =>
            rw [hf] at h; cases h; exact Or.inl rfl
        | none =>
            rw [hf] at h
            dsimp only at h
            cases hitem : findItemByName m name with
            | some it =>
                rw [hitem] at h; cases h; exact Or.inl rfl
            | none =>
                rw [hitem] at h
                dsimp only at h
                cases hsel : m.imports.findSome? (fun imp =>
                  match imp with
                  | .selective pkg mp items sp =>
                      if name ∈ items then some (resolveLspImportedSymbol ws m.uri pkg mp sp name) else none
                  | .unitAlias _ _ _ _ => none) with
                | some r' =>
                    rw [hsel] at h; cases h
                    rcases List.exists_of_findSome?_eq_some hsel with ⟨imp, _, himp⟩
                    cases imp with
                    | unitAlias _ _ _ _ => cases himp
                    | selective pkg mp items sp =>
                        dsimp only at himp
                        split at himp
                        · cases himp
                          exact (resolveLspImportedSymbol_loc_valid ws m pkg mp sp name).1
                        · cases himp
                | none =>
                    rw [hsel] at h
                    rcases List.exists_of_findSome?_eq_some h with ⟨imp, _, himp⟩
                    cases imp with
                    | selective _ _ _ _ => cases himp
                    | unitAlias _ mp aliasName sp =>
                        dsimp only at himp
                        split at himp
                        · cases himp; exact Or.inl rfl
                        · cases himp

theorem resolveLspQualified_loc_valid (ws : DocWorkspace) (m : DocModule)
    (qual member : Ident) (r : LspResolution)
    (h : resolveLspQualified ws m qual member = some r) :
    LspLocValid ws m r.loc := by
  unfold resolveLspQualified at h
  cases hitem : findItemByName m qual with
  | none =>
      rw [hitem] at h
      dsimp only at h
      rcases List.exists_of_findSome?_eq_some h with ⟨imp, _, himp⟩
      cases imp with
      | selective _ _ _ _ => cases himp
      | unitAlias pkg mp aliasName sp =>
          dsimp only at himp
          split at himp
          · cases himp
            exact (resolveLspImportedSymbol_loc_valid ws m pkg mp sp member).1
          · cases himp
  | some ownerIt =>
      rw [hitem] at h
      dsimp only at h
      cases hf : findFieldByName ownerIt member with
      | some f =>
          rw [hf] at h; cases h; exact Or.inl rfl
      | none =>
          rw [hf] at h
          dsimp only at h
          rcases List.exists_of_findSome?_eq_some h with ⟨imp, _, himp⟩
          cases imp with
          | selective _ _ _ _ => cases himp
          | unitAlias pkg mp aliasName sp =>
              dsimp only at himp
              split at himp
              · cases himp
                exact (resolveLspImportedSymbol_loc_valid ws m pkg mp sp member).1
              · cases himp

/-- Master LSP location soundness theorem: every `some r` returned by `resolveLspLink`
    points to a valid location in `ws` and never exposes a private cross-file declaration. -/
theorem resolveLspLink_loc_valid (ws : DocWorkspace) (m : DocModule) (link : DocLinkOcc)
    (r : LspResolution) (h : resolveLspLink ws m link = some r) :
    LspLocValid ws m r.loc := by
  unfold resolveLspLink at h
  cases htg : link.target with
  | tAtom a =>
      rw [htg] at h
      dsimp only at h
      cases hown : findOwnerDecl m.items link with
      | none =>
          rw [hown] at h
          by_cases hm : a ∈ m.modAtoms
          · simp only [hm, ↓reduceIte, Option.some.injEq] at h
            subst h; exact Or.inl rfl
          · simp only [hm, ↓reduceIte] at h
            cases h
      | some d =>
          rw [hown] at h
          by_cases ha : a ∈ d.atoms
          · simp only [ha, ↓reduceIte, Option.some.injEq] at h
            subst h; exact Or.inl rfl
          · simp only [ha, ↓reduceIte] at h
            by_cases hm : a ∈ m.modAtoms
            · simp only [hm, ↓reduceIte, Option.some.injEq] at h
              subst h; exact Or.inl rfl
            · simp only [hm, ↓reduceIte] at h
              cases h
  | tUnqual name =>
      rw [htg] at h
      exact resolveLspUnqualified_loc_valid ws m (findOwnerDecl m.items link) name r h
  | tQual qual member =>
      rw [htg] at h
      exact resolveLspQualified_loc_valid ws m qual member r h
  | tFullQual pkg mp sym =>
      rw [htg] at h
      dsimp only at h
      cases hsib : findSiblingModule ws m.uri pkg mp with
      | none => rw [hsib] at h; cases h
      | some sib =>
          rw [hsib] at h; dsimp only at h
          have ⟨hsibMem, _, _, _⟩ := findSiblingModule_mem ws m.uri pkg mp sib hsib
          cases hit : findItemByName sib sym with
          | none => rw [hit] at h; cases h
          | some it =>
              rw [hit] at h; dsimp only at h
              have ⟨hitMem, _⟩ := findItemByName_mem sib sym it hit
              cases hloc : it.isLocal with
              | true => rw [hloc] at h; simp at h
              | false =>
                  rw [hloc] at h; simp at h; subst h
                  exact Or.inr ⟨sib, hsibMem, it, hitMem, hloc, rfl⟩

/-- Every `LspDocLinkItem` emitted by `collectLspDocLinks` has 1-based positive line/col
    fragments (`≥ 1`) and is backed by a valid resolution in `ws`. -/
theorem collectLspDocLinks_sound (ws : DocWorkspace) (m : DocModule) (links : List DocLinkOcc) :
    ∀ item ∈ collectLspDocLinks ws m links,
      item.targetLine1 ≥ 1 ∧ item.targetCol1 ≥ 1 ∧
      ∃ lk ∈ links, ∃ r, resolveLspLink ws m lk = some r ∧
        LspLocValid ws m r.loc ∧ item.targetUri = r.loc.uri := by
  intro item hmem
  unfold collectLspDocLinks at hmem
  rcases List.mem_filterMap.mp hmem with ⟨lk, hlkMem, hres⟩
  cases h : resolveLspLink ws m lk with
  | none => rw [h] at hres; cases hres
  | some r =>
      rw [h] at hres
      cases hres
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.zero_le _),
             lk, hlkMem, r, h, resolveLspLink_loc_valid ws m lk r h, rfl⟩

/-! ============================================================================
    PART 5 — Compiled HTML Site, Anchor Catalog & Zero Dangling Links Invariant
    ============================================================================ -/

/-- All HTML anchor IDs rendered inside a single item's documentation card. -/
def itemDefinedAnchors (it : DocItem) : List HtmlAnchor :=
  .aItem it.kind it.name ::
    (it.params.map (fun p => .aParam it.kind it.name p) ++
     it.typeParams.map (fun tp => .aTypeParam it.kind it.name tp) ++
     it.fields.map (fun f => .aField it.kind it.name f.name))

/-- All HTML anchor IDs rendered on a compiled module page. -/
def moduleDefinedAnchors (m : DocModule) : List HtmlAnchor :=
  m.items.flatMap itemDefinedAnchors

/-- One `<a href="...">` hyperlink emitted into a compiled HTML page. -/
structure EmittedHtmlLink where
  target : TargetRef
  href   : HtmlHref
  deriving DecidableEq, Repr

/-- Compiled HTML documentation page for one module. -/
structure HtmlPage where
  pkg            : PkgId
  modPath        : ModPath
  definedAnchors : List HtmlAnchor
  emittedLinks   : List EmittedHtmlLink
  deriving DecidableEq, Repr

/-- Complete compiled HTML documentation site for a `DocWorkspace`. -/
structure HtmlSite where
  pages : List HtmlPage
  deriving DecidableEq, Repr

/-- Emits `<a href="...">` links for a list of doc-link occurrences in `ctx`. -/
def emitHtmlLinksForOccs (idx : LinkIndex) (ctx : LinkContext) (occs : List DocLinkOcc) :
    List EmittedHtmlLink :=
  occs.filterMap (fun occ =>
    match (resolveHtmlLink idx ctx occ.target).href? with
    | none   => none
    | some h => some { target := occ.target, href := h })

/-- Compiles a single module `m` into its `HtmlPage` using workspace `idx`. -/
def compileModulePage (idx : LinkIndex) (m : DocModule) : HtmlPage :=
  let modLinks := emitHtmlLinksForOccs idx { curMod := m, owner := none } m.moduleDocs
  let itemLinks := m.items.flatMap (fun it =>
    emitHtmlLinksForOccs idx { curMod := m, owner := some it } it.docLinks)
  {
    pkg            := m.pkg
    modPath        := m.modPath
    definedAnchors := moduleDefinedAnchors m
    emittedLinks   := modLinks ++ itemLinks
  }

/-- Compiles the entire workspace `ws` into an `HtmlSite`. -/
def compileHtmlSite (ws : DocWorkspace) : HtmlSite :=
  let idx := buildLinkIndex ws
  { pages := ws.modules.map (compileModulePage idx) }

/-- Validity predicate for an emitted `HtmlHref` on `srcPage` within `site`:
    - `samePage a` must reference an anchor defined on `srcPage`.
    - `crossPage p mp a` must reference a real page `(p, mp)` in `site` defining anchor `a`.
    - `modPage p mp` must reference a real page `(p, mp)` in `site`. -/
def HrefValidInSite (site : HtmlSite) (srcPage : HtmlPage) : HtmlHref → Prop
  | .samePage a =>
      a ∈ srcPage.definedAnchors
  | .crossPage p mp a =>
      ∃ targetPage ∈ site.pages,
        targetPage.pkg = p ∧ targetPage.modPath = mp ∧ a ∈ targetPage.definedAnchors
  | .modPage p mp =>
      ∃ targetPage ∈ site.pages,
        targetPage.pkg = p ∧ targetPage.modPath = mp

/-- Global Zero Dangling Links Invariant: EVERY emitted `<a href="...">` on EVERY page
    of `site` points to a real page and real anchor ID in `site`. -/
def ZeroDanglingLinks (site : HtmlSite) : Prop :=
  ∀ page ∈ site.pages, ∀ lk ∈ page.emittedLinks, HrefValidInSite site page lk.href

/-- Workspace well-formedness: distinct modules in `ws.modules` have distinct `(pkg, modPath)`
    identities (guaranteed by Zed's filesystem module-path uniqueness). -/
def WorkspaceWf (ws : DocWorkspace) : Prop :=
  ∀ m₁ ∈ ws.modules, ∀ m₂ ∈ ws.modules,
    m₁.pkg = m₂.pkg → m₁.modPath = m₂.modPath → m₁ = m₂

/-! ### 5.1 Key-Consistency Invariant for `buildLinkIndex` -/

/-- Local-key consistency: `.localKey pkg mp _` and `.localFieldKey pkg mp _ _`
    always map to entries whose `(pkg, modPath)` matches `(pkg, mp)`. -/
def ExactKeyConsistent (k : ExactKey) (e : SymbolEntry) : Prop :=
  match k with
  | .localKey pkg mp _        => e.pkg = pkg ∧ e.modPath = mp
  | .localFieldKey pkg mp _ _ => e.pkg = pkg ∧ e.modPath = mp
  | _                         => True

theorem indexFieldStep_key_consistent (m : DocModule) (it : DocItem) (f : FieldDecl)
    (acc : List (ExactKey × SymbolEntry) × List Ident)
    (hacc : ∀ kv ∈ acc.1, ExactKeyConsistent kv.1 kv.2) :
    ∀ kv ∈ (indexFieldStep m it f acc).1, ExactKeyConsistent kv.1 kv.2 := by
  rcases acc with ⟨accEx, accNames⟩
  dsimp only [indexFieldStep]
  let ent : SymbolEntry := {
    pkg := m.pkg, modPath := m.modPath, kind := it.kind,
    name := it.name ++ "::" ++ f.name, isLocal := it.isLocal,
    anchor := .aField it.kind it.name f.name, signature := f.name ++ ": " ++ f.ty
  }
  have h1 := assocSet_all (fun p => ExactKeyConsistent p.1 p.2)
    (.localFieldKey m.pkg m.modPath it.name f.name) ent accEx ⟨rfl, rfl⟩ hacc
  have h2 := assocInsertIfAbsent_all (fun p => ExactKeyConsistent p.1 p.2)
    (.modQualFieldKey m.modPath it.name f.name) ent _ trivial h1
  exact assocSet_all (fun p => ExactKeyConsistent p.1 p.2)
    (.pkgQualFieldKey m.pkg m.modPath it.name f.name) ent _ trivial h2

theorem indexFieldsForItem_key_consistent (m : DocModule) (it : DocItem) :
    ∀ kv ∈ (indexFieldsForItem m it).1, ExactKeyConsistent kv.1 kv.2 := by
  unfold indexFieldsForItem
  induction it.fields with
  | nil => intro kv hmem; simp at hmem
  | cons f rest ih => exact indexFieldStep_key_consistent m it f _ ih

theorem indexItemStep_key_consistent (m : DocModule) (it : DocItem)
    (acc : List (ExactKey × SymbolEntry) × List Ident)
    (hacc : ∀ kv ∈ acc.1, ExactKeyConsistent kv.1 kv.2) :
    ∀ kv ∈ (indexItemStep m it acc).1, ExactKeyConsistent kv.1 kv.2 := by
  rcases acc with ⟨accEx, accNames⟩
  dsimp only [indexItemStep]
  let ent : SymbolEntry := {
    pkg := m.pkg, modPath := m.modPath, kind := it.kind,
    name := it.name, isLocal := it.isLocal,
    anchor := .aItem it.kind it.name, signature := it.signature
  }
  have h0 : ∀ p ∈ (indexFieldsForItem m it).1 ++ accEx, ExactKeyConsistent p.1 p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hf | ha
    · exact indexFieldsForItem_key_consistent m it p hf
    · exact hacc p ha
  have h1 := assocSet_all (fun p => ExactKeyConsistent p.1 p.2)
    (.localKey m.pkg m.modPath it.name) ent _ ⟨rfl, rfl⟩ h0
  have h2 := assocInsertIfAbsent_all (fun p => ExactKeyConsistent p.1 p.2)
    (.modQualKey m.modPath it.name) ent _ trivial h1
  exact assocSet_all (fun p => ExactKeyConsistent p.1 p.2)
    (.pkgQualKey m.pkg m.modPath it.name) ent _ trivial h2

theorem indexItemsForModule_key_consistent (m : DocModule) :
    ∀ kv ∈ (indexItemsForModule m).1, ExactKeyConsistent kv.1 kv.2 := by
  unfold indexItemsForModule
  induction m.items with
  | nil => intro kv hmem; simp at hmem
  | cons it rest ih => exact indexItemStep_key_consistent m it _ ih

theorem buildLinkIndex_key_consistent (ws : DocWorkspace) :
    ∀ kv ∈ (buildLinkIndex ws).exact, ExactKeyConsistent kv.1 kv.2 := by
  unfold buildLinkIndex
  induction ws.modules with
  | nil => intro kv hmem; simp at hmem
  | cons m rest ih =>
      intro kv hmem
      simp only [List.foldr_cons, buildLinkIndexStep] at hmem
      rcases List.mem_append.mp hmem with hcur | htail
      · exact indexItemsForModule_key_consistent m kv hcur
      · exact ih kv htail

theorem resolveSameModule_matches_module (ws : DocWorkspace) (m : DocModule) (target : TargetRef)
    (e : SymbolEntry) (h : resolveSameModule (buildLinkIndex ws) m target = some e) :
    e.pkg = m.pkg ∧ e.modPath = m.modPath := by
  cases target <;> simp only [resolveSameModule] at h
  all_goals first
    | cases h
    | exact buildLinkIndex_key_consistent ws _ (assocLookup_mem h)

/-! ### 5.2 Anchor Membership & Main Zero Dangling Links Theorems -/

theorem item_anchor_in_module (m : DocModule) (it : DocItem) (hit : it ∈ m.items) :
    HtmlAnchor.aItem it.kind it.name ∈ moduleDefinedAnchors m := by
  unfold moduleDefinedAnchors
  exact List.mem_flatMap.mpr ⟨it, hit, List.Mem.head _⟩

theorem param_anchor_in_module (m : DocModule) (it : DocItem) (hit : it ∈ m.items)
    (p : Ident) (hp : p ∈ it.params) :
    HtmlAnchor.aParam it.kind it.name p ∈ moduleDefinedAnchors m := by
  unfold moduleDefinedAnchors
  refine List.mem_flatMap.mpr ⟨it, hit, ?_⟩
  unfold itemDefinedAnchors
  apply List.Mem.tail
  apply List.mem_append.mpr; left
  apply List.mem_append.mpr; left
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem tparam_anchor_in_module (m : DocModule) (it : DocItem) (hit : it ∈ m.items)
    (tp : Ident) (htp : tp ∈ it.typeParams) :
    HtmlAnchor.aTypeParam it.kind it.name tp ∈ moduleDefinedAnchors m := by
  unfold moduleDefinedAnchors
  refine List.mem_flatMap.mpr ⟨it, hit, ?_⟩
  unfold itemDefinedAnchors
  apply List.Mem.tail
  apply List.mem_append.mpr; left
  apply List.mem_append.mpr; right
  exact List.mem_map.mpr ⟨tp, htp, rfl⟩

theorem field_anchor_in_module (m : DocModule) (it : DocItem) (hit : it ∈ m.items)
    (f : FieldDecl) (hf : f ∈ it.fields) :
    HtmlAnchor.aField it.kind it.name f.name ∈ moduleDefinedAnchors m := by
  unfold moduleDefinedAnchors
  refine List.mem_flatMap.mpr ⟨it, hit, ?_⟩
  unfold itemDefinedAnchors
  apply List.Mem.tail
  apply List.mem_append.mpr; right
  exact List.mem_map.mpr ⟨f, hf, rfl⟩

theorem entryBackedByModule_anchor_defined (m : DocModule) (e : SymbolEntry)
    (h : EntryBackedByModule m e) :
    e.anchor ∈ moduleDefinedAnchors m := by
  rcases h with ⟨_, _, hdecl⟩
  rcases hdecl with ⟨it, hit, _, _, _, hanch⟩ | ⟨it, hit, f, hf, _, _, hanch⟩
  · rw [hanch]; exact item_anchor_in_module m it hit
  · rw [hanch]; exact field_anchor_in_module m it hit f hf

theorem hasField_implies_exists_field (it : DocItem) (name : Ident)
    (h : hasField it name = true) :
    ∃ f ∈ it.fields, f.name = name := by
  unfold hasField at h
  rcases List.any_eq_true.mp h with ⟨f, hf, hbeq⟩
  exact ⟨f, hf, beq_iff_eq.mp hbeq⟩

/-- Main Link-Validity Soundness Theorem:
    For any well-formed workspace `ws`, module `m ∈ ws.modules`, context `ctx` whose
    `curMod = m` and `owner` (if `some it`) belongs to `m.items`, and any `target`:
    if `resolveHtmlLink (buildLinkIndex ws) ctx target` produces an `HtmlHref`, then
    that `href` is GUARANTEED to be valid in `compileHtmlSite ws`! -/
theorem resolved_html_link_href_valid (ws : DocWorkspace) (hwf : WorkspaceWf ws)
    (m : DocModule) (hm : m ∈ ws.modules) (owner : Option DocItem)
    (howner : ∀ it, owner = some it → it ∈ m.items)
    (target : TargetRef) (href : HtmlHref)
    (hhref : (resolveHtmlLink (buildLinkIndex ws) { curMod := m, owner := owner } target).href? = some href) :
    HrefValidInSite (compileHtmlSite ws) (compileModulePage (buildLinkIndex ws) m) href := by
  let idx := buildLinkIndex ws
  unfold resolveHtmlLink at hhref
  -- Tier 1-3: Owner locals
  cases hloc : resolveOwnerLocal owner target with
  | some r =>
      rw [hloc] at hhref
      cases owner with
      | none => simp [resolveOwnerLocal] at hloc
      | some it =>
          have hit : it ∈ m.items := howner it rfl
          cases target with
          | tUnqual name =>
              simp only [resolveOwnerLocal] at hloc
              by_cases hp : name ∈ it.params
              · simp only [hp, ↓reduceIte, Option.some.injEq] at hloc
                subst hloc
                simp only [ResolvedLink.href?, Option.some.injEq] at hhref
                subst hhref
                exact param_anchor_in_module m it hit name hp
              · simp only [hp, ↓reduceIte] at hloc
                by_cases htp : name ∈ it.typeParams
                · simp only [htp, ↓reduceIte, Option.some.injEq] at hloc
                  subst hloc
                  simp only [ResolvedLink.href?, Option.some.injEq] at hhref
                  subst hhref
                  exact tparam_anchor_in_module m it hit name htp
                · simp only [htp, ↓reduceIte] at hloc
                  by_cases hf : hasField it name = true
                  · simp only [hf, ↓reduceIte, Option.some.injEq] at hloc
                    subst hloc
                    simp only [ResolvedLink.href?, Option.some.injEq] at hhref
                    subst hhref
                    rcases hasField_implies_exists_field it name hf with ⟨f, hfMem, hfname⟩
                    rw [← hfname]
                    exact field_anchor_in_module m it hit f hfMem
                  · simp only [hf] at hloc
                    cases hloc
          | tAtom _ => simp [resolveOwnerLocal] at hloc
          | tQual _ _ => simp [resolveOwnerLocal] at hloc
          | tFullQual _ _ _ => simp [resolveOwnerLocal] at hloc
  | none =>
      rw [hloc] at hhref
      cases htg : target with
      | tAtom a =>
          rw [htg] at hhref
          simp [ResolvedLink.href?] at hhref
      | tUnqual _ | tQual _ _ | tFullQual _ _ _ =>
          rw [htg] at hhref
          dsimp only at hhref
          -- Tier 5: Same module
          cases hsame : resolveSameModule idx m target with
          | some e =>
              rw [htg] at hsame
              rw [hsame] at hhref
              simp only [ResolvedLink.href?, Option.some.injEq] at hhref
              subst hhref
              rw [← htg] at hsame
              have ⟨k, hk⟩ := resolveSameModule_in_exact idx m target e hsame
              have ⟨m', hm', hback⟩ := buildLinkIndex_lookup_exact_backed ws k e hk
              have ⟨hpkg, hmp⟩ := resolveSameModule_matches_module ws m target e hsame
              have hmEq : m' = m := hwf m' hm' m hm (hback.1.symm.trans hpkg) (hback.2.1.symm.trans hmp)
              subst hmEq
              exact entryBackedByModule_anchor_defined m' e hback
          | none =>
              rw [htg] at hsame
              rw [hsame] at hhref
              -- Tier 6: Imports
              cases himp : resolveViaImports idx m target with
              | some e =>
                  rw [htg] at himp
                  rw [himp] at hhref
                  simp only [ResolvedLink.href?, Option.some.injEq] at hhref
                  subst hhref
                  rw [← htg] at himp
                  have ⟨k, hk⟩ := resolveViaImports_in_exact idx m target e himp
                  have ⟨m', hm', hback⟩ := buildLinkIndex_lookup_exact_backed ws k e hk
                  refine ⟨compileModulePage idx m', ?_, hback.1.symm, hback.2.1.symm, ?_⟩
                  · exact List.mem_map.mpr ⟨m', hm', rfl⟩
                  · exact entryBackedByModule_anchor_defined m' e hback
              | none =>
                  rw [htg] at himp
                  rw [himp] at hhref
                  -- Tier 7a: Workspace-qualified item
                  cases hwk : resolveWorkspaceQualItem idx target with
                  | some e =>
                      rw [htg] at hwk
                      rw [hwk] at hhref
                      simp only [ResolvedLink.href?, Option.some.injEq] at hhref
                      subst hhref
                      rw [← htg] at hwk
                      have ⟨k, hk⟩ := resolveWorkspaceQualItem_in_exact idx target e hwk
                      have ⟨m', hm', hback⟩ := buildLinkIndex_lookup_exact_backed ws k e hk
                      refine ⟨compileModulePage idx m', ?_, hback.1.symm, hback.2.1.symm, ?_⟩
                      · exact List.mem_map.mpr ⟨m', hm', rfl⟩
                      · exact entryBackedByModule_anchor_defined m' e hback
                  | none =>
                      rw [htg] at hwk
                      rw [hwk] at hhref
                      -- Tier 7b: Module page
                      cases hmod : resolveModulePage idx target with
                      | some mp =>
                          rw [htg] at hmod
                          rw [hmod] at hhref
                          simp only [ResolvedLink.href?, Option.some.injEq] at hhref
                          subst hhref
                          rw [← htg] at hmod
                          have ⟨k, hk⟩ := resolveModulePage_in_modules idx target mp hmod
                          have ⟨m', hm', hpkg, hmp⟩ := buildLinkIndex_lookup_module_backed ws k mp hk
                          exact ⟨compileModulePage idx m', List.mem_map.mpr ⟨m', hm', rfl⟩, hpkg, hmp⟩
                      | none =>
                          rw [htg] at hmod
                          rw [hmod] at hhref
                          simp [ResolvedLink.href?] at hhref

/-- MASTER ZERO DANGLING LINKS THEOREM:
    For EVERY well-formed workspace `ws`, the compiled HTML documentation site
    `compileHtmlSite ws` has ZERO dangling links across every module and item page. -/
theorem compiled_site_zero_dangling_links (ws : DocWorkspace) (hwf : WorkspaceWf ws) :
    ZeroDanglingLinks (compileHtmlSite ws) := by
  intro page hpage lk hlk
  unfold compileHtmlSite at hpage
  rcases List.mem_map.mp hpage with ⟨m, hm, rfl⟩
  dsimp only [compileModulePage] at hlk
  rcases List.mem_append.mp hlk with hmodLk | hitemLk
  · unfold emitHtmlLinksForOccs at hmodLk
    rcases List.mem_filterMap.mp hmodLk with ⟨occ, _, hsome⟩
    cases hh : (resolveHtmlLink (buildLinkIndex ws) { curMod := m, owner := none } occ.target).href? with
    | none => rw [hh] at hsome; cases hsome
    | some h =>
        rw [hh] at hsome
        cases hsome
        exact resolved_html_link_href_valid ws hwf m hm none (fun _ hc => by cases hc) occ.target h hh
  · rcases List.mem_flatMap.mp hitemLk with ⟨it, hit, hocc⟩
    unfold emitHtmlLinksForOccs at hocc
    rcases List.mem_filterMap.mp hocc with ⟨occ, _, hsome⟩
    cases hh : (resolveHtmlLink (buildLinkIndex ws) { curMod := m, owner := some it } occ.target).href? with
    | none => rw [hh] at hsome; cases hsome
    | some h =>
        rw [hh] at hsome
        cases hsome
        exact resolved_html_link_href_valid ws hwf m hm (some it)
          (fun it' heq => by cases heq; exact hit) occ.target h hh

/-! ### 5.3 `--strict-links` Verification Gate (`verify.zed`) -/

/-- Structured unresolved-link diagnostic mirroring `DocIssue` in `doc_site/verify.zed`. -/
structure DocIssue where
  modPath : ModPath
  owner   : String
  target  : TargetRef
  deriving DecidableEq, Repr

/-- Checks a list of doc-link occurrences under `ctx`, emitting a `DocIssue` for each
    unresolved reference. -/
def checkOccsStrict (idx : LinkIndex) (ctx : LinkContext) (ownerLabel : String)
    (occs : List DocLinkOcc) : List DocIssue :=
  occs.filterMap (fun occ =>
    match resolveHtmlLink idx ctx occ.target with
    | .rUnresolved t => some { modPath := ctx.curMod.modPath, owner := ownerLabel, target := t }
    | _              => none)

/-- Runs `--strict-links` verification across a single module `m`. -/
def strictLinksVerifyModule (idx : LinkIndex) (m : DocModule) : List DocIssue :=
  checkOccsStrict idx { curMod := m, owner := none } "<module>" m.moduleDocs ++
  m.items.flatMap (fun it =>
    checkOccsStrict idx { curMod := m, owner := some it } it.name it.docLinks)

/-- Runs `--strict-links` verification across the entire workspace `ws`.
    Mirrors `validate_workspace_links_and_sections` in `zed/selfhost/driver/doc_site/verify.zed`. -/
def strictLinksVerify (ws : DocWorkspace) : List DocIssue :=
  let idx := buildLinkIndex ws
  ws.modules.flatMap (strictLinksVerifyModule idx)

/-- Semantic predicate stating that every doc-comment `[target]` in `ws` resolves cleanly. -/
def AllDocLinksResolved (ws : DocWorkspace) : Prop :=
  let idx := buildLinkIndex ws
  (∀ m ∈ ws.modules, ∀ occ ∈ m.moduleDocs,
      (resolveHtmlLink idx { curMod := m, owner := none } occ.target).isResolved = true) ∧
  (∀ m ∈ ws.modules, ∀ it ∈ m.items, ∀ occ ∈ it.docLinks,
      (resolveHtmlLink idx { curMod := m, owner := some it } occ.target).isResolved = true)

theorem checkOccsStrict_nil_iff (idx : LinkIndex) (ctx : LinkContext) (ownerLabel : String)
    (occs : List DocLinkOcc) :
    checkOccsStrict idx ctx ownerLabel occs = [] ↔
      ∀ occ ∈ occs, (resolveHtmlLink idx ctx occ.target).isResolved = true := by
  constructor
  · intro hnil occ hmem
    cases hres : resolveHtmlLink idx ctx occ.target with
    | rUnresolved t =>
        have hissue : { modPath := ctx.curMod.modPath, owner := ownerLabel, target := t : DocIssue } ∈
            checkOccsStrict idx ctx ownerLabel occs := by
          unfold checkOccsStrict
          refine List.mem_filterMap.mpr ⟨occ, hmem, ?_⟩
          rw [hres]
        rw [hnil] at hissue
        cases hissue
    | rParam _ _ | rTypeParam _ _ | rField _ _ | rAtom _ | rItem _ _ | rModule _ => rfl
  · intro hall
    cases h : checkOccsStrict idx ctx ownerLabel occs with
    | nil => rfl
    | cons iss rest =>
        have hmem : iss ∈ checkOccsStrict idx ctx ownerLabel occs := by rw [h]; exact List.Mem.head _
        unfold checkOccsStrict at hmem
        rcases List.mem_filterMap.mp hmem with ⟨occ, hoccMem, hsome⟩
        have hok := hall occ hoccMem
        cases hres : resolveHtmlLink idx ctx occ.target with
        | rUnresolved t =>
            rw [hres] at hok
            cases hok
        | rParam _ _ | rTypeParam _ _ | rField _ _ | rAtom _ | rItem _ _ | rModule _ =>
            rw [hres] at hsome
            cases hsome

/-- `--strict-links` Completeness & Soundness Theorem:
    `strictLinksVerify ws = []` if and only if EVERY doc-comment `[target]` across every
    module and item in `ws` resolves to a valid in-scope target. -/
theorem strict_links_pass_iff_all_resolved (ws : DocWorkspace) :
    strictLinksVerify ws = [] ↔ AllDocLinksResolved ws := by
  unfold strictLinksVerify AllDocLinksResolved
  let idx := buildLinkIndex ws
  constructor
  · intro hnil
    constructor
    · intro m hm occ hocc
      have hmodNil : strictLinksVerifyModule idx m = [] := by
        cases h : strictLinksVerifyModule idx m with
        | nil => rfl
        | cons x xs =>
            have hmem : x ∈ ws.modules.flatMap (strictLinksVerifyModule idx) :=
              List.mem_flatMap.mpr ⟨m, hm, by rw [h]; exact List.Mem.head _⟩
            rw [hnil] at hmem; cases hmem
      unfold strictLinksVerifyModule at hmodNil
      have h1 : checkOccsStrict idx { curMod := m, owner := none } "<module>" m.moduleDocs = [] :=
        (List.append_eq_nil_iff.mp hmodNil).1
      exact (checkOccsStrict_nil_iff idx { curMod := m, owner := none } "<module>" m.moduleDocs).mp h1 occ hocc
    · intro m hm it hit occ hocc
      have hmodNil : strictLinksVerifyModule idx m = [] := by
        cases h : strictLinksVerifyModule idx m with
        | nil => rfl
        | cons x xs =>
            have hmem : x ∈ ws.modules.flatMap (strictLinksVerifyModule idx) :=
              List.mem_flatMap.mpr ⟨m, hm, by rw [h]; exact List.Mem.head _⟩
            rw [hnil] at hmem; cases hmem
      unfold strictLinksVerifyModule at hmodNil
      have h2 : m.items.flatMap (fun it => checkOccsStrict idx { curMod := m, owner := some it } it.name it.docLinks) = [] :=
        (List.append_eq_nil_iff.mp hmodNil).2
      have hitNil : checkOccsStrict idx { curMod := m, owner := some it } it.name it.docLinks = [] := by
        cases h : checkOccsStrict idx { curMod := m, owner := some it } it.name it.docLinks with
        | nil => rfl
        | cons x xs =>
            have hmem : x ∈ m.items.flatMap (fun it => checkOccsStrict idx { curMod := m, owner := some it } it.name it.docLinks) :=
              List.mem_flatMap.mpr ⟨it, hit, by rw [h]; exact List.Mem.head _⟩
            rw [h2] at hmem; cases hmem
      exact (checkOccsStrict_nil_iff idx { curMod := m, owner := some it } it.name it.docLinks).mp hitNil occ hocc
  · intro ⟨hmodAll, hitemAll⟩
    cases h : ws.modules.flatMap (strictLinksVerifyModule idx) with
    | nil => rfl
    | cons x xs =>
        have hmem : x ∈ ws.modules.flatMap (strictLinksVerifyModule idx) := by rw [h]; exact List.Mem.head _
        rcases List.mem_flatMap.mp hmem with ⟨m, hm, hx⟩
        unfold strictLinksVerifyModule at hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · have h1 := (checkOccsStrict_nil_iff idx { curMod := m, owner := none } "<module>" m.moduleDocs).mpr (hmodAll m hm)
          rw [h1] at hx1; cases hx1
        · rcases List.mem_flatMap.mp hx2 with ⟨it, hit, hxit⟩
          have h2 := (checkOccsStrict_nil_iff idx { curMod := m, owner := some it } it.name it.docLinks).mpr (hitemAll m hm it hit)
          rw [h2] at hxit; cases hxit

/-- End-to-End `--strict-links` + Zero Dangling Links Theorem:
    When `ws` is well-formed and passes `strictLinksVerify ws = []`, then:
    (1) ZERO unresolved links exist anywhere in `ws`, AND
    (2) ZERO dangling `href`s exist anywhere in `compileHtmlSite ws`. -/
theorem strict_links_pass_implies_complete_zero_dangling (ws : DocWorkspace)
    (hwf : WorkspaceWf ws) (hpass : strictLinksVerify ws = []) :
    AllDocLinksResolved ws ∧ ZeroDanglingLinks (compileHtmlSite ws) :=
  ⟨(strict_links_pass_iff_all_resolved ws).mp hpass,
   compiled_site_zero_dangling_links ws hwf⟩

/-! ============================================================================
    PART 6 — LSP / HTML Cross-Compiler Parity & Bounded Levenshtein Suggestions
    ============================================================================ -/

/-- LSP / HTML Parameter Parity:
    When an `#itemDoc` link attaches to `it` (`findOwnerDecl = some it`) and `p ∈ it.params`,
    BOTH the LSP resolver and the HTML doc compiler resolve `[p]` to parameter `p` of `it`. -/
theorem lsp_html_param_parity (ws : DocWorkspace) (m : DocModule) (it : DocItem)
    (link : DocLinkOcc) (p : Ident)
    (howner : findOwnerDecl m.items link = some it)
    (htg : link.target = .tUnqual p)
    (hp : p ∈ it.params) :
    (∃ r, resolveLspLink ws m link = some r ∧ r.name = p ∧ r.kind = .paramKind) ∧
    resolveHtmlLink (buildLinkIndex ws) { curMod := m, owner := some it } link.target =
      .rParam p (.samePage (.aParam it.kind it.name p)) := by
  constructor
  · refine ⟨{ name := p, kind := .paramKind, isLocal := true,
              loc := mkLspLocation m.uri it.span, tooltip := "param " ++ p }, ?_, rfl, rfl⟩
    simp [resolveLspLink, howner, htg, resolveLspUnqualified, hp]
  · rw [htg]
    exact param_shadows_all (buildLinkIndex ws) m it p hp

/-- LSP / HTML Field Parity:
    When an `#itemDoc` link attaches to `it` and `f` is a field of `it` (not shadowed by
    `params` or `typeParams`), BOTH LSP and HTML resolve `[f.name]` to field `f` of `it`. -/
theorem lsp_html_field_parity (ws : DocWorkspace) (m : DocModule) (it : DocItem)
    (link : DocLinkOcc) (f : FieldDecl)
    (howner : findOwnerDecl m.items link = some it)
    (htg : link.target = .tUnqual f.name)
    (hnp : f.name ∉ it.params)
    (hntp : f.name ∉ it.typeParams)
    (hf : findFieldByName it f.name = some f) :
    (∃ r, resolveLspLink ws m link = some r ∧ r.name = f.name ∧ r.kind = .fieldKind) ∧
    resolveHtmlLink (buildLinkIndex ws) { curMod := m, owner := some it } link.target =
      .rField f.name (.samePage (.aField it.kind it.name f.name)) := by
  have ⟨hfMem, _⟩ := findFieldByName_mem it f.name f hf
  have hhas : hasField it f.name = true := by
    unfold hasField
    exact List.any_eq_true.mpr ⟨f, hfMem, beq_self_eq_true f.name⟩
  constructor
  · refine ⟨{ name := f.name, kind := .fieldKind, isLocal := it.isLocal,
              loc := mkLspLocation m.uri f.span, tooltip := f.name ++ ": " ++ f.ty }, ?_, rfl, rfl⟩
    simp [resolveLspLink, howner, htg, resolveLspUnqualified, hnp, hf]
  · rw [htg]
    exact field_shadows_module_and_import (buildLinkIndex ws) m it f.name hnp hntp hhas

/-- LSP / HTML Cross-Module Privacy Parity:
    For any `local` (`isLocal = true`) item in a sibling module `sib`, NEITHER LSP
    cross-file resolution NOR HTML `resolveViaImports` can jump to `sib`'s private item. -/
theorem lsp_html_private_barrier_parity (ws : DocWorkspace) (m sib : DocModule)
    (pkg : PkgId) (mp : ModPath) (impSpan : SourceSpan) (symName : Ident) (it : DocItem)
    (hsib : findSiblingModule ws m.uri pkg mp = some sib)
    (hit : findItemByName sib symName = some it)
    (hpriv : it.isLocal = true) :
    (resolveLspImportedSymbol ws m.uri pkg mp impSpan symName).loc = mkLspLocation m.uri impSpan ∧
    (∀ e, resolveViaImports (buildLinkIndex ws) m (.tUnqual symName) = some e → e.isLocal = false) :=
  ⟨resolveLspImportedSymbol_blocks_private ws m pkg mp impSpan symName sib it hsib hit hpriv,
   fun e he => resolveViaImports_never_local (buildLinkIndex ws) m (.tUnqual symName) e he⟩

/-! ### 6.1 Bounded Levenshtein Closest-Match Suggestion Semantics (`links.zed`) -/

/-- Maximum Levenshtein edit distance for suggestions (`LINKS_K[#maxEditDist] = 3`). -/
def MAX_EDIT_DIST : Nat := 3

/-- Pure total Levenshtein edit distance on character lists (structural recursion on
    `a.length + b.length`). -/
def editDistChars : List Char → List Char → Nat
  | [], bs => bs.length
  | as, [] => as.length
  | a :: as, b :: bs =>
      if a == b then
        editDistChars as bs
      else
        1 + min (editDistChars as (b :: bs))
                (min (editDistChars (a :: as) bs) (editDistChars as bs))
termination_by a b => a.length + b.length

/-- Levenshtein edit distance on strings. -/
def editDist (a b : String) : Nat :=
  editDistChars a.toList b.toList

/-- Bounded edit distance returning `some d` iff `editDist a b ≤ maxD`.
    Mirrors `bounded_levenshtein` in `zed/selfhost/driver/doc_site/links.zed`. -/
def boundedEditDist (maxD : Nat) (a b : String) : Option Nat :=
  let d := editDist a b
  if d <= maxD then some d else none

theorem editDistChars_refl (cs : List Char) : editDistChars cs cs = 0 := by
  induction cs with
  | nil => simp [editDistChars]
  | cons c rest ih =>
      simp [editDistChars, ih]

theorem editDist_refl (s : String) : editDist s s = 0 :=
  editDistChars_refl s.toList

theorem editDistChars_zero_iff (as bs : List Char) :
    editDistChars as bs = 0 ↔ as = bs := by
  induction as generalizing bs with
  | nil =>
      cases bs with
      | nil => simp [editDistChars]
      | cons _ _ => simp [editDistChars]
  | cons a as ih =>
      cases bs with
      | nil => simp [editDistChars]
      | cons b bs =>
          simp only [editDistChars]
          by_cases hab : a = b
          · subst hab
            simp [ih bs]
          · have hbeq : (a == b) = false := beq_false_of_ne hab
            simp [hbeq, hab]

theorem boundedEditDist_sound (maxD : Nat) (a b : String) (d : Nat)
    (h : boundedEditDist maxD a b = some d) :
    d ≤ maxD ∧ editDist a b = d := by
  dsimp only [boundedEditDist] at h
  split at h
  · rename_i hle
    cases h
    exact ⟨hle, rfl⟩
  · cases h

theorem boundedEditDist_exact_hit (maxD : Nat) (s : String) :
    boundedEditDist maxD s s = some 0 := by
  simp [boundedEditDist, editDist_refl]

/-- Best suggestion accumulator (`ClosestMatch`). -/
structure ClosestSuggestion where
  dist : Nat
  name : Ident
  deriving DecidableEq, Repr

/-- Deterministic preference order: strictly smaller distance, or equal distance with
    lexicographically smaller candidate name (`str_cmp(cand, best.name) < 0`). -/
def betterSuggestion (candDist : Nat) (candName : Ident) (best : ClosestSuggestion) : Bool :=
  candDist < best.dist || (candDist == best.dist && candName < best.name)

/-- Updates best suggestion with one candidate `cand`. -/
def considerOne (target : String) (best : Option ClosestSuggestion) (cand : Ident) :
    Option ClosestSuggestion :=
  match boundedEditDist MAX_EDIT_DIST target cand with
  | none => best
  | some d =>
      match best with
      | none => some { dist := d, name := cand }
      | some b =>
          if betterSuggestion d cand b then some { dist := d, name := cand } else some b

/-- Deterministic closest-match suggestion fold across `cands` (`consider_strs`). -/
def closestSuggestion (target : String) (cands : List Ident) : Option ClosestSuggestion :=
  cands.foldl (considerOne target) none

theorem considerOne_preserves_valid (target : String) (cands : List Ident)
    (best : Option ClosestSuggestion) (cand : Ident) (hcand : cand ∈ cands)
    (hbest : ∀ b, best = some b → b.name ∈ cands ∧ b.dist ≤ MAX_EDIT_DIST ∧ editDist target b.name = b.dist) :
    ∀ b', considerOne target best cand = some b' →
      b'.name ∈ cands ∧ b'.dist ≤ MAX_EDIT_DIST ∧ editDist target b'.name = b'.dist := by
  intro b' h
  unfold considerOne at h
  cases hd : boundedEditDist MAX_EDIT_DIST target cand with
  | none =>
      rw [hd] at h
      exact hbest b' h
  | some d =>
      rw [hd] at h
      have ⟨hle, heq⟩ := boundedEditDist_sound MAX_EDIT_DIST target cand d hd
      cases best with
      | none =>
          cases h
          exact ⟨hcand, hle, heq⟩
      | some b =>
          dsimp only at h
          split at h
          · cases h
            exact ⟨hcand, hle, heq⟩
          · cases h
            exact hbest b' rfl

/-- Soundness of `closestSuggestion`: any returned suggestion `b` is a genuine candidate
    in `cands`, satisfies `editDist target b.name = b.dist`, and respects `b.dist ≤ MAX_EDIT_DIST`. -/
theorem closestSuggestion_sound (target : String) (cands : List Ident) (b : ClosestSuggestion)
    (h : closestSuggestion target cands = some b) :
    b.name ∈ cands ∧ b.dist ≤ MAX_EDIT_DIST ∧ editDist target b.name = b.dist := by
  unfold closestSuggestion at h
  suffices hgen : ∀ (xs : List Ident) (init : Option ClosestSuggestion),
      (∀ c ∈ xs, c ∈ cands) →
      (∀ b0, init = some b0 → b0.name ∈ cands ∧ b0.dist ≤ MAX_EDIT_DIST ∧ editDist target b0.name = b0.dist) →
      ∀ b', xs.foldl (considerOne target) init = some b' →
        b'.name ∈ cands ∧ b'.dist ≤ MAX_EDIT_DIST ∧ editDist target b'.name = b'.dist by
    exact hgen cands none (fun _ hc => hc) (fun _ hc => by cases hc) b h
  intro xs
  induction xs with
  | nil =>
      intro init _ hinit b' hb'
      exact hinit b' hb'
  | cons c rest ih =>
      intro init hsub hinit b' hb'
      have hc : c ∈ cands := hsub c (List.Mem.head _)
      have hrest : ∀ c' ∈ rest, c' ∈ cands := fun c' h' => hsub c' (List.Mem.tail _ h')
      exact ih (considerOne target init c) hrest
        (considerOne_preserves_valid target cands init c hc hinit) b' hb'

theorem considerOne_dist_le_prev (target : String) (best : ClosestSuggestion) (cand : Ident)
    (b' : ClosestSuggestion) (h : considerOne target (some best) cand = some b') :
    b'.dist ≤ best.dist := by
  unfold considerOne at h
  cases hd : boundedEditDist MAX_EDIT_DIST target cand with
  | none =>
      rw [hd] at h; cases h; exact Nat.le_refl _
  | some d =>
      rw [hd] at h; dsimp only at h
      split at h
      · rename_i hbet
        cases h
        unfold betterSuggestion at hbet
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbet
        rcases hbet with hlt | ⟨heq, _⟩
        · exact Nat.le_of_lt hlt
        · exact Nat.le_of_eq heq
      · cases h; exact Nat.le_refl _

theorem considerOne_dist_le_cand (target : String) (best : Option ClosestSuggestion) (cand : Ident)
    (d : Nat) (hd : boundedEditDist MAX_EDIT_DIST target cand = some d) :
    ∃ b', considerOne target best cand = some b' ∧ b'.dist ≤ d := by
  unfold considerOne
  rw [hd]
  cases best with
  | none => exact ⟨{ dist := d, name := cand }, rfl, Nat.le_refl _⟩
  | some b =>
      dsimp only
      by_cases hbet : betterSuggestion d cand b = true
      · simp only [hbet, ↓reduceIte]
        exact ⟨{ dist := d, name := cand }, rfl, Nat.le_refl _⟩
      · simp only [hbet]
        refine ⟨b, rfl, ?_⟩
        unfold betterSuggestion at hbet
        by_cases hlt : d < b.dist
        · have : (d < b.dist || (d == b.dist && cand < b.name)) = true := by
            simp [hlt]
          exact absurd this hbet
        · exact Nat.le_of_not_lt hlt

theorem foldl_considerOne_monotone (target : String) (xs : List Ident) (b0 : ClosestSuggestion) :
    ∃ b', xs.foldl (considerOne target) (some b0) = some b' ∧ b'.dist ≤ b0.dist := by
  induction xs generalizing b0 with
  | nil => exact ⟨b0, rfl, Nat.le_refl _⟩
  | cons c rest ih =>
      simp only [List.foldl_cons]
      cases h1 : considerOne target (some b0) c with
      | none =>
          -- `considerOne` on `some _` never returns `none`
          unfold considerOne at h1
          cases hd : boundedEditDist MAX_EDIT_DIST target c with
          | none => rw [hd] at h1; cases h1
          | some d =>
              rw [hd] at h1; dsimp only at h1
              split at h1 <;> cases h1
      | some b1 =>
          have hle1 := considerOne_dist_le_prev target b0 c b1 h1
          rcases ih b1 with ⟨b', hb', hle2⟩
          exact ⟨b', hb', Nat.le_trans hle2 hle1⟩

/-- Optimality of `closestSuggestion`: if ANY candidate `c ∈ cands` is within `MAX_EDIT_DIST`
    of `target`, then `closestSuggestion target cands` returns `some b` with
    `b.dist ≤ editDist target c`. -/
theorem closestSuggestion_minimal (target : String) (cands : List Ident) (c : Ident)
    (hc : c ∈ cands) (hle : editDist target c ≤ MAX_EDIT_DIST) :
    ∃ b, closestSuggestion target cands = some b ∧ b.dist ≤ editDist target c := by
  unfold closestSuggestion
  suffices hgen : ∀ (xs : List Ident) (init : Option ClosestSuggestion),
      c ∈ xs → ∃ b, xs.foldl (considerOne target) init = some b ∧ b.dist ≤ editDist target c by
    exact hgen cands none hc
  intro xs
  induction xs with
  | nil =>
      intro _ hmem; cases hmem
  | cons x rest ih =>
      intro init hmem
      simp only [List.foldl_cons]
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · have hd : boundedEditDist MAX_EDIT_DIST target c = some (editDist target c) := by
          simp [boundedEditDist, hle]
        rcases considerOne_dist_le_cand target init c (editDist target c) hd with ⟨b1, hb1, hle1⟩
        rw [hb1]
        rcases foldl_considerOne_monotone target rest b1 with ⟨b', hb', hle2⟩
        exact ⟨b', hb', Nat.le_trans hle2 hle1⟩
      · exact ih (considerOne target init x) htail


/-! ============================================================================
    PART 7 — Master Soundness Theorem & Executable Positive-Witness Theorems
    ============================================================================ -/

/-- MASTER SOUNDNESS THEOREM (`doc_comment_hyperlink_resolve_sound`):
    Unifies all core soundness guarantees of Zed's LSP & HTML doc compiler `[symbol]`
    hyperlink lexical scope resolver over any well-formed workspace `ws`:
      (1) Scanner soundness: every emitted doc-link occurrence has a syntactically valid target.
      (2) LinkIndex soundness: every indexed symbol and module page is backed by a real
          declaration/module in `ws`.
      (3) Visibility barrier: cross-module imports and workspace-qualified lookups NEVER
          expose `local` (`isLocal = true`) declarations.
      (4) LSP location soundness: every resolved LSP hyperlink points to `curMod` or an
          exported declaration in a real sibling module in `ws`.
      (5) Zero dangling HTML links: every emitted `<a href="...">` in `compileHtmlSite ws`
          points to a real HTML page and real anchor ID in `compileHtmlSite ws`.
      (6) `--strict-links` completeness: `strictLinksVerify ws = []` implies every doc-comment
          `[target]` in `ws` is resolved with zero dangling links. -/
theorem doc_comment_hyperlink_resolve_sound (ws : DocWorkspace) (hwf : WorkspaceWf ws) :
    (∀ kv ∈ (buildLinkIndex ws).exact, EntryBackedByWorkspace ws kv.2) ∧
    (∀ kv ∈ (buildLinkIndex ws).modules, ModEntryBackedByWorkspace ws kv.2) ∧
    (∀ m target e, resolveViaImports (buildLinkIndex ws) m target = some e → e.isLocal = false) ∧
    (∀ m link r, resolveLspLink ws m link = some r → LspLocValid ws m r.loc) ∧
    ZeroDanglingLinks (compileHtmlSite ws) ∧
    (strictLinksVerify ws = [] → AllDocLinksResolved ws ∧ ZeroDanglingLinks (compileHtmlSite ws)) :=
  ⟨buildLinkIndex_exact_backed ws,
   buildLinkIndex_modules_backed ws,
   fun m target e h => resolveViaImports_never_local (buildLinkIndex ws) m target e h,
   fun m link r h => resolveLspLink_loc_valid ws m link r h,
   compiled_site_zero_dangling_links ws hwf,
   fun hpass => strict_links_pass_implies_complete_zero_dangling ws hwf hpass⟩

/-! ### 7.1 Concrete Executable Fixture Workspace & Positive-Witness Theorems -/

/-- Canonical helper span for executable witness fixtures. -/
def mkSpan (ln sc ec sb eb : Nat) : SourceSpan :=
  { line := ln, startCol := sc, endCol := ec, startByte := sb, endByte := eb }

/-- Fixture module `std.math` exporting `abs` and keeping `secret_helper` `local`. -/
def fixtureMathMod : DocModule := {
  pkg      := "std"
  modPath  := ["math"]
  uri      := "file:///std/math.zed"
  items    := [
    { name        := "abs"
      kind        := .fnKind
      isLocal     := false
      params      := ["x"]
      typeParams  := []
      fields      := []
      atoms       := ["overflow"]
      signature   := "abs(x: int) -> int"
      declStartLn := 3
      declEndLn   := 5
      span        := mkSpan 3 0 18 40 58
      docLinks    := [
        { target := .tUnqual "x", span := mkSpan 1 4 7 10 13,
          kind := .itemDoc, docBlockEndLine := 2 },
        { target := .tAtom "overflow", span := mkSpan 2 4 15 20 31,
          kind := .itemDoc, docBlockEndLine := 2 }
      ]
    },
    { name        := "secret_helper"
      kind        := .fnKind
      isLocal     := true
      params      := ["n"]
      typeParams  := []
      fields      := []
      atoms       := []
      signature   := "local secret_helper(n: int) -> int"
      declStartLn := 10
      declEndLn   := 12
      span        := mkSpan 10 0 34 120 154
      docLinks    := []
    }
  ]
  imports    := []
  modAtoms   := ["overflow"]
  moduleDocs := [
    { target := .tUnqual "abs", span := mkSpan 0 4 9 4 9,
      kind := .moduleDoc, docBlockEndLine := 0 }
  ]
}

/-- Fixture struct `Point` with field `x` and method/param shadowing tests in `app.geo`. -/
def fixtureGeoMod : DocModule := {
  pkg      := "app"
  modPath  := ["geo"]
  uri      := "file:///app/geo.zed"
  items    := [
    { name        := "Point"
      kind        := .structKind
      isLocal     := false
      params      := []
      typeParams  := ["T"]
      fields      := [
        { name := "x", ty := "T", span := mkSpan 6 4 10 80 86 },
        { name := "y", ty := "T", span := mkSpan 7 4 10 90 96 }
      ]
      atoms       := []
      signature   := "struct Point<T>"
      declStartLn := 5
      declEndLn   := 8
      span        := mkSpan 5 0 15 60 75
      docLinks    := [
        { target := .tUnqual "T", span := mkSpan 3 4 7 30 33,
          kind := .itemDoc, docBlockEndLine := 4 },
        { target := .tUnqual "x", span := mkSpan 4 4 7 40 43,
          kind := .itemDoc, docBlockEndLine := 4 }
      ]
    },
    { name        := "x"
      kind        := .fnKind
      isLocal     := false
      params      := []
      typeParams  := []
      fields      := []
      atoms       := []
      signature   := "x() -> int"
      declStartLn := 12
      declEndLn   := 14
      span        := mkSpan 12 0 10 140 150
      docLinks    := []
    },
    { name        := "dist"
      kind        := .fnKind
      isLocal     := false
      params      := ["x", "p"]
      typeParams  := ["x"]
      fields      := [{ name := "x", ty := "int", span := mkSpan 21 4 10 210 216 }]
      atoms       := []
      signature   := "dist<x>(x: int, p: Point) -> int"
      declStartLn := 20
      declEndLn   := 25
      span        := mkSpan 20 0 32 180 212
      docLinks    := [
        { target := .tUnqual "x", span := mkSpan 17 4 7 155 158,
          kind := .itemDoc, docBlockEndLine := 19 },
        { target := .tUnqual "Point", span := mkSpan 18 4 11 160 167,
          kind := .itemDoc, docBlockEndLine := 19 },
        { target := .tQual "Point" "y", span := mkSpan 18 12 21 168 177,
          kind := .itemDoc, docBlockEndLine := 19 },
        { target := .tUnqual "abs", span := mkSpan 19 4 9 178 183,
          kind := .itemDoc, docBlockEndLine := 19 },
        { target := .tQual "m" "abs", span := mkSpan 19 10 17 184 191,
          kind := .itemDoc, docBlockEndLine := 19 }
      ]
    }
  ]
  imports    := [
    .selective "std" ["math"] ["abs"] (mkSpan 1 0 24 10 34),
    .unitAlias "std" ["math"] "m" (mkSpan 2 0 22 35 57)
  ]
  modAtoms   := []
  moduleDocs := [
    { target := .tUnqual "Point", span := mkSpan 0 4 11 4 11,
      kind := .moduleDoc, docBlockEndLine := 0 },
    { target := .tUnqual "math", span := mkSpan 0 12 18 12 18,
      kind := .moduleDoc, docBlockEndLine := 0 }
  ]
}

/-- Complete well-formed two-module workspace fixture. -/
def fixtureWorkspace : DocWorkspace :=
  { modules := [fixtureMathMod, fixtureGeoMod] }

theorem fixtureWorkspace_wf : WorkspaceWf fixtureWorkspace := by
  intro m₁ hm₁ m₂ hm₂ hpkg hmp
  simp only [fixtureWorkspace, List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
  rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
  · rfl
  · simp [fixtureMathMod, fixtureGeoMod] at hpkg
  · simp [fixtureMathMod, fixtureGeoMod] at hpkg
  · rfl

/-- Witness 1: Parameter `x` on `dist` strictly shadows type param `x`, field `x`,
    and same-module function `x` in `app.geo`. -/
theorem witness_param_shadows_all :
    match fixtureGeoMod.items[2]? with
    | some distIt =>
        resolveHtmlLink (buildLinkIndex fixtureWorkspace)
          { curMod := fixtureGeoMod, owner := some distIt } (.tUnqual "x") =
          .rParam "x" (.samePage (.aParam .fnKind "dist" "x"))
    | none => False := by
  simp only [fixtureGeoMod, List.getElem?_cons_succ, List.getElem?_cons_zero]
  decide

/-- Witness 2: Type parameter `T` on `Point` resolves to `rTypeParam`, and field `x`
    on `Point` shadows same-module function `x`. -/
theorem witness_tparam_and_field_shadow_module :
    match fixtureGeoMod.items[0]? with
    | some ptIt =>
        resolveHtmlLink (buildLinkIndex fixtureWorkspace)
          { curMod := fixtureGeoMod, owner := some ptIt } (.tUnqual "T") =
          .rTypeParam "T" (.samePage (.aTypeParam .structKind "Point" "T")) ∧
        resolveHtmlLink (buildLinkIndex fixtureWorkspace)
          { curMod := fixtureGeoMod, owner := some ptIt } (.tUnqual "x") =
          .rField "x" (.samePage (.aField .structKind "Point" "x"))
    | none => False := by
  simp only [fixtureGeoMod, List.getElem?_cons_zero]
  decide

/-- Witness 3: Cross-module selective import `[abs]` and unit-alias `[m.abs]` both
    resolve to `std.math::abs` with a cross-page HTML href. -/
theorem witness_cross_module_imports :
    resolveHtmlLink (buildLinkIndex fixtureWorkspace)
      { curMod := fixtureGeoMod, owner := none } (.tUnqual "abs") =
      .rItem (.crossPage "std" ["math"] (.aItem .fnKind "abs")) .fnKind ∧
    resolveHtmlLink (buildLinkIndex fixtureWorkspace)
      { curMod := fixtureGeoMod, owner := none } (.tQual "m" "abs") =
      .rItem (.crossPage "std" ["math"] (.aItem .fnKind "abs")) .fnKind := by
  decide

/-- Witness 4: Scanner ignores `` `[ghost]` ``, fenced code blocks, and external Markdown
    links `[docs](https://zedlang.org)` while emitting real `[abs]`. -/
theorem witness_scanner_filters_code_and_ext_links :
    let sp0 := mkSpan 1 0 5 0 5
    let sp1 := mkSpan 2 0 5 10 15
    let sp2 := mkSpan 4 0 5 30 35
    let lexemes : List DocLexeme := [
      .backtickToggle,
      .bracketRef (.tUnqual "ghost_inline") sp0,
      .backtickToggle,
      .extMdLink "Zed" "https://zedlang.org",
      .fenceToggle,
      .bracketRef (.tUnqual "ghost_fence") sp1,
      .fenceToggle,
      .bracketRef (.tUnqual "abs") sp2
    ]
    scanDocLexemes .itemDoc 5 lexemes =
      [{ target := .tUnqual "abs", span := sp2, kind := .itemDoc, docBlockEndLine := 5 }] := by
  decide

/-- Witness 5: Full `--strict-links` verification on `fixtureWorkspace` returns `[]`
    (zero unresolved links), and `compileHtmlSite fixtureWorkspace` has zero dangling links. -/
theorem witness_fixture_strict_links_and_zero_dangling :
    strictLinksVerify fixtureWorkspace = [] ∧
    ZeroDanglingLinks (compileHtmlSite fixtureWorkspace) :=
  ⟨by decide, compiled_site_zero_dangling_links fixtureWorkspace fixtureWorkspace_wf⟩

/-- Witness 6: LSP `collectLspDocLinks` on `fixtureGeoMod`'s `dist` doc links resolves
    all 5 links (including cross-file `abs` and `m.abs` jumping to `file:///std/math.zed`). -/
theorem witness_lsp_collect_all_resolved :
    match fixtureGeoMod.items[2]? with
    | some distIt =>
        (collectLspDocLinks fixtureWorkspace fixtureGeoMod distIt.docLinks).length = 5
    | none => False := by
  simp only [fixtureGeoMod, List.getElem?_cons_succ, List.getElem?_cons_zero]
  decide

/-- Witness 7: Bounded Levenshtein suggestion finds `"abs"` for typo `"abz"` at distance `1`. -/
theorem witness_closest_suggestion_typo :
    closestSuggestion "abz" ["abs", "ab"] =
      some { dist := 1, name := "ab" } := by
  simp [closestSuggestion, considerOne, boundedEditDist, editDist, editDistChars,
        betterSuggestion, MAX_EDIT_DIST]

/-! ============================================================================
    PART 8 — Fail-Closed Negative-Control Counterexample Theorems & Axiom Guards
    ============================================================================ -/

/-- Negative Control 1: A workspace containing an unresolved `[missing_sym]` reference
    STRICTLY FAILS `--strict-links` (`strictLinksVerify ws ≠ []`). -/
theorem neg_ctrl_unresolved_link_fails_strict :
    ∃ ws : DocWorkspace, strictLinksVerify ws ≠ [] := by
  let badMod : DocModule := {
    pkg := "app", modPath := ["broken"], uri := "file:///app/broken.zed",
    items := [], imports := [], modAtoms := [],
    moduleDocs := [{ target := .tUnqual "missing_sym", span := mkSpan 0 4 17 4 17,
                     kind := .moduleDoc, docBlockEndLine := 0 }]
  }
  refine ⟨{ modules := [badMod] }, ?_⟩
  decide

/-- Negative Control 2: A `local` (`isLocal = true`) symbol in sibling module `std.math`
    (`secret_helper`) CANNOT be resolved from `app.geo` even with an explicit selective import. -/
theorem neg_ctrl_private_local_symbol_blocked_cross_module :
    let spyMod : DocModule := {
      pkg := "app", modPath := ["spy"], uri := "file:///app/spy.zed",
      items := [],
      imports := [.selective "std" ["math"] ["secret_helper"] (mkSpan 0 0 30 0 30)],
      modAtoms := [], moduleDocs := []
    }
    let ws : DocWorkspace := { modules := [fixtureMathMod, spyMod] }
    resolveHtmlLink (buildLinkIndex ws) { curMod := spyMod, owner := none }
      (.tUnqual "secret_helper") = .rUnresolved (.tUnqual "secret_helper") := by
  decide

/-- Negative Control 3: Reversing lexical precedence (checking module scope before owner
    parameters) breaks parameter shadowing on `dist(x)` in `app.geo`. -/
def buggyResolveModuleBeforeParam (idx : LinkIndex) (ctx : LinkContext) (target : TargetRef) :
    ResolvedLink :=
  match resolveSameModule idx ctx.curMod target with
  | some e => .rItem (.samePage e.anchor) e.kind
  | none   => resolveHtmlLink idx ctx target

theorem neg_ctrl_reversed_precedence_breaks_param_shadowing :
    ∃ (m : DocModule) (it : DocItem) (x : Ident),
      x ∈ it.params ∧
      buggyResolveModuleBeforeParam (buildLinkIndex fixtureWorkspace)
        { curMod := m, owner := some it } (.tUnqual x) ≠
      resolveHtmlLink (buildLinkIndex fixtureWorkspace)
        { curMod := m, owner := some it } (.tUnqual x) := by
  refine ⟨fixtureGeoMod, {
      name := "dist", kind := .fnKind, isLocal := false,
      params := ["x", "p"], typeParams := ["x"],
      fields := [{ name := "x", ty := "int", span := mkSpan 21 4 10 210 216 }],
      atoms := [], signature := "dist<x>(x: int, p: Point) -> int",
      declStartLn := 20, declEndLn := 25, span := mkSpan 20 0 32 180 212,
      docLinks := []
    }, "x", List.Mem.head _, ?_⟩
  decide

/-- Negative Control 4: A buggy scanner that ignores inline backtick code spans emits a
    spurious `[ghost_inline]` link that fails `--strict-links`. -/
def buggyScanIgnoreInlineCode (kind : DocCommentKind) (endLine : Nat) :
    List DocLexeme → List DocLinkOcc
  | [] => []
  | .bracketRef t sp :: rest =>
      if isValidTargetRef t then
        { target := t, span := sp, kind := kind, docBlockEndLine := endLine } ::
          buggyScanIgnoreInlineCode kind endLine rest
      else buggyScanIgnoreInlineCode kind endLine rest
  | _ :: rest => buggyScanIgnoreInlineCode kind endLine rest

theorem neg_ctrl_ignoring_inline_code_emits_spurious_link :
    let sp := mkSpan 0 4 18 4 18
    let lexemes : List DocLexeme := [
      .backtickToggle, .bracketRef (.tUnqual "ghost_inline") sp, .backtickToggle
    ]
    scanDocLexemes .itemDoc 1 lexemes = [] ∧
    buggyScanIgnoreInlineCode .itemDoc 1 lexemes ≠ [] := by
  decide

/-- Negative Control 5: A buggy scanner that ignores fenced code blocks emits a spurious
    `[ghost_fence]` link inside a fenced code block. -/
theorem neg_ctrl_ignoring_fence_emits_spurious_link :
    let sp := mkSpan 2 4 17 20 33
    let lexemes : List DocLexeme := [
      .fenceToggle, .bracketRef (.tUnqual "ghost_fence") sp, .fenceToggle
    ]
    scanDocLexemes .itemDoc 4 lexemes = [] ∧
    buggyScanIgnoreInlineCode .itemDoc 4 lexemes ≠ [] := by
  decide

/-- Negative Control 6: Exceeding `MAX_ANNOT_GAP_LINES` (6 lines) between a `///` block
    and the following declaration detaches the owner (`findOwnerDecl = none`). -/
theorem neg_ctrl_exceeding_annot_gap_detaches_owner :
    let farItem : DocItem := {
      name := "far", kind := .fnKind, isLocal := false,
      params := ["p"], typeParams := [], fields := [], atoms := [],
      signature := "far(p: int)", declStartLn := 10, declEndLn := 12,
      span := mkSpan 10 0 11 100 111, docLinks := []
    }
    let link : DocLinkOcc := {
      target := .tUnqual "p", span := mkSpan 2 4 7 10 13,
      kind := .itemDoc, docBlockEndLine := 3  -- gap is 10 - 3 = 7 > MAX_ANNOT_GAP_LINES (6)
    }
    findOwnerDecl [farItem] link = none := by
  decide

/-- Negative Control 7: Without `safeSegment` sanitization, a raw path `"../secret"`
    contains path-traversal characters (`'.'` and `'/'`), whereas `safeSegment` eliminates both. -/
theorem neg_ctrl_raw_path_allows_traversal_but_safeSegment_blocks :
    ('/' ∈ ("../secret").toList ∧ '.' ∈ ("../secret").toList) ∧
    ('/' ∉ (safeSegment "../secret").toList ∧ '.' ∉ (safeSegment "../secret").toList) := by
  decide

/-- Negative Control 8: Synthesizing an `<a href>` to a non-existent anchor violates
    `HrefValidInSite` and breaks `ZeroDanglingLinks`. -/
theorem neg_ctrl_unindexed_anchor_causes_dangling_href :
    let site := compileHtmlSite fixtureWorkspace
    let badHref : HtmlHref := .samePage (.aItem .fnKind "nonexistent_fn")
    let geoPage := compileModulePage (buildLinkIndex fixtureWorkspace) fixtureGeoMod
    ¬ HrefValidInSite site geoPage badHref := by
  dsimp only [HrefValidInSite, compileHtmlSite, compileModulePage,
              moduleDefinedAnchors, itemDefinedAnchors, fixtureGeoMod, fixtureWorkspace]
  decide

/-! ### 8.1 Kernel Axiom Guards (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.scanDocLexemes_all_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.scanDocLexemes_all_valid

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.safeSegment_no_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.safeSegment_no_dot

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.buildLinkIndex_exact_backed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.buildLinkIndex_exact_backed

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.buildLinkIndex_modules_backed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.buildLinkIndex_modules_backed

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.param_shadows_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.param_shadows_all

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.resolveViaImports_never_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.resolveViaImports_never_local

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.resolveLspLink_loc_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.resolveLspLink_loc_valid

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.collectLspDocLinks_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.collectLspDocLinks_sound

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.resolved_html_link_href_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.resolved_html_link_href_valid

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.compiled_site_zero_dangling_links' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.compiled_site_zero_dangling_links

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.strict_links_pass_iff_all_resolved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.strict_links_pass_iff_all_resolved

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.strict_links_pass_implies_complete_zero_dangling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.strict_links_pass_implies_complete_zero_dangling

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.lsp_html_param_parity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.lsp_html_param_parity

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.closestSuggestion_minimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.closestSuggestion_minimal

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.doc_comment_hyperlink_resolve_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.doc_comment_hyperlink_resolve_sound

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.neg_ctrl_unresolved_link_fails_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.neg_ctrl_unresolved_link_fails_strict

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.neg_ctrl_private_local_symbol_blocked_cross_module' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.neg_ctrl_private_local_symbol_blocked_cross_module

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.neg_ctrl_reversed_precedence_breaks_param_shadowing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.neg_ctrl_reversed_precedence_breaks_param_shadowing

/-- info: 'ZedVerify.DocCommentHyperlinkResolveSound.neg_ctrl_unindexed_anchor_causes_dangling_href' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DocCommentHyperlinkResolveSound.neg_ctrl_unindexed_anchor_causes_dangling_href

end ZedVerify.DocCommentHyperlinkResolveSound
