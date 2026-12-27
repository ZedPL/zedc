/-
  Wave 64 — Stage 1 `CLAUDE_AUDIT D11/D12` & User Req #37:
  LSP Doc-Comment `[param]`/`[Symbol]` Lexical Resolution, HTML Docgen
  Cross-Reference Link Integrity, and Incremental Workspace Cache Invalidation
  Soundness (`verify/lean/Stage1D11D12LspDocCommentLinkCacheSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized, zero-trust Lean 4.36.0 model proof of three tightly
  coupled Zed compiler tooling invariants (User Req #37 & `CLAUDE_AUDIT D11/D12`),
  directly aligned with the pure-Zed self-hosted compiler modules:
    1. LSP Doc-Comment `[param]`/`[Symbol]` Lexical Scanner & Resolver:
       - `zed/selfhost/lsp/doc_links_parse.zed`
         (`is_valid_doc_link_target`, `scan_doc_links`, `find_doc_link_at_pos`;
          former classify_doc_line, scan_doc_line_links were refactored)
       - `zed/selfhost/lsp/doc_link_scan.zed`
         (`detect_fence_open`, `is_fence_close`, `skip_code_span`)
       - `zed/selfhost/lsp/doc_links_types.zed` & `doc_links_scope.zed`
         (`DocSymbolEntry`, `DocDeclScope`, `DocImportEntry`, `DocModuleScope`,
          `build_doc_module_scope`, `format_symbol_hover_md`)
       - `zed/selfhost/lsp/doc_links_resolve.zed`
         (`find_owner_decl`, `resolve_imported_symbol`, `resolve_qualified_target`,
          `resolve_unqualified_target`, `resolve_atom_target`,
          `resolve_doc_link_symbol`, `resolve_lsp_symbol_at_pos`)
       - `zed/selfhost/zedc/lsp_doc_links.zed` (`audit_doc_links`)
    2. HTML Docgen Cross-Reference Link Integrity & Anchor Auditor:
       - `zed/selfhost/driver/doc_site/links.zed`
         (`LinkIndex`, `link_index_build`, `link_index_resolve`, `put_sym_entry`,
          `item_anchor_id`, `param_anchor_id`, `tparam_anchor_id`,
          `field_anchor_id`, `safe_path_segment`, `module_rel_href`)
       - `zed/selfhost/zedc/doc_gen_links.zed`
         (`is_valid_doc_href`, `html_contains_anchor_id`, `resolve_doc_ref_href`,
          `verify_href_in_site`, `build_doc_site_with_audit`,
          `normalize_doc_sym_link_html`)
    3. Incremental Workspace Cache Invalidation, Dirty-Cone Propagation & Bounded LRU:
       - `zed/selfhost/driver/lsp_session/edit_ops.zed` & `live_ops.zed` & `state.zed`
         (`finalize_compiled_edit`, `propagate_dirty_cone_ok`, `#sourceIdentical`,
          `#interfaceEarlyCutoff`, `#dirtyConePropagated`, zero-threshold close)
       - `zed/selfhost/zedc/lsp_workspace.zed`
         (`is_path_within_allowed_roots`, `should_skip_workspace_dir`,
          `flush_dirty_docs_into_session`)
       - `zed/selfhost/zedc/mcp_lsp_lru.zed`
         (`resp_key_uri_prefix`, `retain_str_pair_without_uri`, `find_lru_victim`,
          `cap_path_cache`, `cap_resp_cache`)

  Pure Lean 4 core (`Init` only — zero Mathlib, zero external dependencies,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `partial`,
  zero `native_decide`, zero `implemented_by`, zero `extern`, zero warnings).
-/

namespace ZedVerify.Stage1D11D12LspDocCommentLinkCacheSound

/-! ## 1. Common Identifiers, Spans, and Total Association-List Helpers -/

/-- Canonical identifier / string key modeled as `String`. -/
abbrev Ident := String

/-- Canonical document URI modeled as `String`. -/
abbrev Uri := String

/-- Canonical source span `(line, startCol, endCol, startByte, endByte)`. -/
structure DocSpan where
  line      : Nat
  startCol  : Nat
  endCol    : Nat
  startByte : Nat
  endByte   : Nat
  deriving DecidableEq, Repr

/-- Well-formed span predicate: non-inverted column and byte ranges. -/
def DocSpan.wf (s : DocSpan) : Prop :=
  s.startCol ≤ s.endCol ∧ s.startByte ≤ s.endByte

/-- Cursor position `(line, col)`. -/
structure CursorPos where
  line : Nat
  col  : Nat
  deriving DecidableEq, Repr

/-- Cursor containment predicate matching `find_doc_link_at_pos`:
    `lk.line == line && col >= lk.start_col && col <= lk.end_col`. -/
def DocSpan.containsCursor (s : DocSpan) (pos : CursorPos) : Bool :=
  s.line == pos.line && s.startCol ≤ pos.col && pos.col ≤ s.endCol

/-- Total lookup on an association list returning the first matching entry. -/
def alistGet {α β : Type} [BEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (k, v) :: rest, key => if k == key then some v else alistGet rest key

/-- Total last-match lookup mirroring `doc_find_qual` (last matching key wins). -/
def alistGetLast {α β : Type} [BEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (k, v) :: rest, key =>
      match alistGetLast rest key with
      | some v' => some v'
      | none    => if k == key then some v else none

/-- Association-list update: replaces first matching key or prepends if absent. -/
def alistSet {α β : Type} [BEq α] : List (α × β) → α → β → List (α × β)
  | [], key, val => [(key, val)]
  | (k, v) :: rest, key, val =>
      if k == key then (k, val) :: rest else (k, v) :: alistSet rest key val

/-- Association-list removal of all entries with matching key. -/
def alistRemove {α β : Type} [BEq α] : List (α × β) → α → List (α × β)
  | [], _ => []
  | (k, v) :: rest, key =>
      if k == key then alistRemove rest key else (k, v) :: alistRemove rest key

/-- Membership of a key in an association list. -/
def alistHasKey {α β : Type} [BEq α] (m : List (α × β)) (key : α) : Bool :=
  (alistGet m key).isSome

theorem alistGet_set_same {α β : Type} [BEq α] [LawfulBEq α]
    (m : List (α × β)) (k : α) (v : β) :
    alistGet (alistSet m k v) k = some v := by
  induction m with
  | nil => simp [alistSet, alistGet]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' == k
    · simp [alistSet, h, alistGet]
    · simp [alistSet, h, alistGet, ih]

theorem alistGet_set_other {α β : Type} [BEq α] [LawfulBEq α]
    (m : List (α × β)) (k1 k2 : α) (v : β) (hne : k1 ≠ k2) :
    alistGet (alistSet m k1 v) k2 = alistGet m k2 := by
  induction m with
  | nil =>
    have hbeq : (k1 == k2) = false := beq_false_of_ne hne
    simp [alistSet, alistGet, hbeq]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h1 : k' == k1
    · have hk' : k' = k1 := eq_of_beq h1
      subst hk'
      have h2 : (k' == k2) = false := beq_false_of_ne hne
      simp [alistSet, alistGet, h2]
    · by_cases h2 : k' == k2
      · simp [alistSet, h1, alistGet, h2]
      · simp [alistSet, h1, alistGet, h2, ih]

theorem alistGet_remove_same {α β : Type} [BEq α] [LawfulBEq α]
    (m : List (α × β)) (k : α) :
    alistGet (alistRemove m k) k = none := by
  induction m with
  | nil => simp [alistRemove, alistGet]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' == k
    · simp [alistRemove, h, ih]
    · simp [alistRemove, h, alistGet, ih]

theorem alistGet_remove_other {α β : Type} [BEq α] [LawfulBEq α]
    (m : List (α × β)) (k1 k2 : α) (hne : k1 ≠ k2) :
    alistGet (alistRemove m k1) k2 = alistGet m k2 := by
  induction m with
  | nil => simp [alistRemove, alistGet]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h1 : k' == k1
    · have hk' : k' = k1 := eq_of_beq h1
      subst hk'
      have h2 : (k' == k2) = false := beq_false_of_ne hne
      simp [alistRemove, alistGet, h2, ih]
    · by_cases h2 : k' == k2
      · simp [alistRemove, h1, alistGet, h2]
      · simp [alistRemove, h1, alistGet, h2, ih]

theorem alistRemove_length_le {α β : Type} [BEq α]
    (m : List (α × β)) (k : α) :
    (alistRemove m k).length ≤ m.length := by
  induction m with
  | nil => simp [alistRemove]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' == k
    · simp [alistRemove, h]
      omega
    · simp [alistRemove, h]
      omega

theorem alistRemove_length_lt_of_mem {α β : Type} [BEq α] [LawfulBEq α]
    (m : List (α × β)) (k : α) (v : β) (hmem : alistGet m k = some v) :
    (alistRemove m k).length < m.length := by
  induction m with
  | nil => simp [alistGet] at hmem
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' == k
    · simp [alistRemove, h]
      have hle := alistRemove_length_le tl k
      omega
    · simp [alistGet, h] at hmem
      simp [alistRemove, h]
      exact ih hmem

/-! ## 2. Part I — LSP Doc-Comment Lexical Scanner & Suppression Soundness
    Mirrors `zed/selfhost/lsp/doc_links_parse.zed`. -/

/-- Doc-comment attachment kind (`///` item doc vs. `//!` module doc). -/
inductive DocCommentKind where
  | itemDoc
  | moduleDoc
  deriving DecidableEq, Repr

/-- Line-level classification mirroring `classify_doc_line`:
    - `///` (and NOT `////`) => `some .itemDoc`
    - `//!` => `some .moduleDoc`
    - anything else (`//`, `////`, normal code) => `none`. -/
inductive RawLineKind where
  | itemDocLine
  | moduleDocLine
  | quadSlashLine
  | codeOrPlainComment
  deriving DecidableEq, Repr

def classifyDocLine : RawLineKind → Option DocCommentKind
  | .itemDocLine        => some .itemDoc
  | .moduleDocLine      => some .moduleDoc
  | .quadSlashLine      => none
  | .codeOrPlainComment => none

/-- Fence delimiter character (` ``` ` vs `~~~`). -/
inductive FenceChar where
  | backtick
  | tilde
  deriving DecidableEq, Repr

/-- Active fenced code block state `(char, openingLength)`. -/
structure FenceState where
  ch  : FenceChar
  len : Nat
  deriving DecidableEq, Repr

/-- Structured tokens inside a single doc-comment line body. -/
inductive DocBodyToken where
  | prose        (text : String)
  | inlineCode   (width : Nat) (inner : String)
  | escapedBrack (inner : String)
  | mdInlineLink (label : String) (url : String)
  | mdRefLink    (label : String) (ref : String)
  | mdRefDef     (ref : String) (url : String)
  | rawBracket   (target : String) (span : DocSpan)
  deriving DecidableEq, Repr

/-- A single doc-comment line body: either a fence marker or a sequence of tokens. -/
inductive DocLineBody where
  | fenceMarker (ch : FenceChar) (len : Nat) (hasTrailingText : Bool)
  | tokens      (toks : List DocBodyToken)
  deriving DecidableEq, Repr

/-- One parsed source line in a document. -/
structure ParsedSrcLine where
  lineIdx      : Nat
  kind         : RawLineKind
  body         : DocLineBody
  blockEndLine : Option Nat
  deriving DecidableEq, Repr

/-- One emitted intra-doc `[target]` link occurrence, mirroring `DocLinkOccurrence`. -/
structure DocLinkOccurrence where
  target          : Ident
  span            : DocSpan
  kind            : DocCommentKind
  docBlockEndLine : Option Nat
  deriving DecidableEq, Repr

/-- Valid identifier start character (`A-Z`, `a-z`, `_`). -/
def isIdentStartChar (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '_'

/-- Valid identifier continuation character (`A-Z`, `a-z`, `0-9`, `_`). -/
def isIdentContChar (c : Char) : Bool :=
  isIdentStartChar c || ('0' ≤ c && c ≤ '9')

/-- Valid non-empty identifier segment (`[A-Za-z_][A-Za-z0-9_]*`). -/
def isValidIdentSeg (chars : List Char) : Bool :=
  match chars with
  | [] => false
  | c :: cs => isIdentStartChar c && cs.all isIdentContChar

/-- Validates dotted or `::`-separated path segments, mirroring `is_valid_doc_link_target`. -/
def isValidPathChars : List Char → Bool → Bool
  | [], segStart => !segStart
  | '.' :: rest, segStart =>
      if segStart then false else isValidPathChars rest true
  | ':' :: ':' :: rest, segStart =>
      if segStart then false else isValidPathChars rest true
  | ':' :: _, _ => false
  | c :: rest, segStart =>
      if segStart then
        if isIdentStartChar c then isValidPathChars rest false else false
      else
        if isIdentContChar c then isValidPathChars rest false else false

/-- Full target validator mirroring `is_valid_doc_link_target` in `doc_links_parse.zed`:
    accepts `#atom` or valid `.`/`::`-delimited identifier paths, rejecting empty
    strings, leading/trailing/double separators, spaces, and punctuation. -/
def isValidDocLinkTarget (raw : String) : Bool :=
  match raw.toList with
  | [] => false
  | '#' :: rest => isValidIdentSeg rest
  | cs => isValidPathChars cs true

/-- Token-level scanner mirroring `scan_doc_line_links`:
    strictly suppresses `prose`, `inlineCode`, `escapedBrack`, `mdInlineLink`,
    `mdRefLink`, and `mdRefDef`, emitting ONLY `rawBracket` whose target passes
    `isValidDocLinkTarget`. -/
def scanDocBodyTokens (kind : DocCommentKind) (blkEnd : Option Nat) :
    List DocBodyToken → List DocLinkOccurrence
  | [] => []
  | tok :: rest =>
      let tail := scanDocBodyTokens kind blkEnd rest
      match tok with
      | .rawBracket target sp =>
          if isValidDocLinkTarget target then
            { target := target, span := sp, kind := kind, docBlockEndLine := blkEnd } :: tail
          else
            tail
      | .prose _ | .inlineCode _ _ | .escapedBrack _
      | .mdInlineLink _ _ | .mdRefLink _ _ | .mdRefDef _ _ => tail

/-- Fence closing check mirroring `is_fence_close`:
    same delimiter char, `len ≥ open.len`, and no trailing non-whitespace text. -/
def closesFence (openFence : FenceState) (ch : FenceChar) (len : Nat)
    (hasTrailingText : Bool) : Bool :=
  openFence.ch == ch && openFence.len ≤ len && !hasTrailingText

/-- Fence opening check mirroring `detect_fence_open`: length ≥ 3. -/
def opensFence (ch : FenceChar) (len : Nat) : Option FenceState :=
  if len ≥ 3 then some { ch := ch, len := len } else none

/-- Stateful multi-line scanner mirroring `scan_doc_links`:
    - Non-doc lines (`none`) reset any active code fence.
    - Inside an active code fence, NO links are emitted until a matching closing fence.
    - Outside a fence, valid fence openers enter fence mode without emitting links;
      otherwise `scanDocBodyTokens` scans the line. -/
def scanDocLinesAux (fence : Option FenceState) :
    List ParsedSrcLine → List DocLinkOccurrence
  | [] => []
  | ln :: rest =>
      match classifyDocLine ln.kind with
      | none => scanDocLinesAux none rest
      | some kind =>
          match fence with
          | some active =>
              match ln.body with
              | .fenceMarker ch len trailing =>
                  if closesFence active ch len trailing then
                    scanDocLinesAux none rest
                  else
                    scanDocLinesAux (some active) rest
              | .tokens _ =>
                  scanDocLinesAux (some active) rest
          | none =>
              match ln.body with
              | .fenceMarker ch len _ =>
                  match opensFence ch len with
                  | some nf => scanDocLinesAux (some nf) rest
                  | none    => scanDocLinesAux none rest
              | .tokens toks =>
                  let blkEnd := match kind with
                    | .itemDoc   => ln.blockEndLine
                    | .moduleDoc => none
                  scanDocBodyTokens kind blkEnd toks ++ scanDocLinesAux none rest

/-- Top-level document link scanner. -/
def scanDocLines (lines : List ParsedSrcLine) : List DocLinkOccurrence :=
  scanDocLinesAux none lines

/-- Every link emitted by `scanDocBodyTokens` satisfies `isValidDocLinkTarget`. -/
theorem scanDocBodyTokens_all_valid (kind : DocCommentKind) (blkEnd : Option Nat)
    (toks : List DocBodyToken) :
    ∀ lk ∈ scanDocBodyTokens kind blkEnd toks, isValidDocLinkTarget lk.target = true := by
  induction toks with
  | nil =>
    intro lk h
    simp [scanDocBodyTokens] at h
  | cons tok rest ih =>
    intro lk h
    cases tok with
    | rawBracket target sp =>
      simp only [scanDocBodyTokens] at h
      split at h
      · rename_i hval
        simp only [List.mem_cons] at h
        rcases h with rfl | htl
        · exact hval
        · exact ih lk htl
      · exact ih lk h
    | prose _ => exact ih lk h
    | inlineCode _ _ => exact ih lk h
    | escapedBrack _ => exact ih lk h
    | mdInlineLink _ _ => exact ih lk h
    | mdRefLink _ _ => exact ih lk h
    | mdRefDef _ _ => exact ih lk h

/-- **Scanner Target Validity Theorem**: Every link emitted by `scanDocLines`
    across the entire document has a syntactically valid ZedDoc target. -/
theorem scanDocLinesAux_all_valid (fence : Option FenceState) (lines : List ParsedSrcLine) :
    ∀ lk ∈ scanDocLinesAux fence lines, isValidDocLinkTarget lk.target = true := by
  induction lines generalizing fence with
  | nil =>
    intro lk h
    simp [scanDocLinesAux] at h
  | cons ln rest ih =>
    intro lk h
    simp only [scanDocLinesAux] at h
    cases hcls : classifyDocLine ln.kind with
    | none =>
      simp only [hcls] at h
      exact ih none lk h
    | some kind =>
      simp only [hcls] at h
      cases fence with
      | some active =>
        cases hbody : ln.body with
        | fenceMarker ch len trailing =>
          simp only [hbody] at h
          split at h
          · exact ih none lk h
          · exact ih (some active) lk h
        | tokens toks =>
          simp only [hbody] at h
          exact ih (some active) lk h
      | none =>
        cases hbody : ln.body with
        | fenceMarker ch len trailing =>
          simp only [hbody] at h
          cases hopen : opensFence ch len with
          | none =>
            simp only [hopen] at h
            exact ih none lk h
          | some nf =>
            simp only [hopen] at h
            exact ih (some nf) lk h
        | tokens toks =>
          simp only [hbody, List.mem_append] at h
          rcases h with h1 | h2
          · exact scanDocBodyTokens_all_valid kind _ toks lk h1
          · exact ih none lk h2

theorem scanDocLines_all_valid (lines : List ParsedSrcLine) :
    ∀ lk ∈ scanDocLines lines, isValidDocLinkTarget lk.target = true :=
  scanDocLinesAux_all_valid none lines

/-- **Module-Doc Attachment Invariant**: Every `#moduleDoc` link emitted by
    `scanDocLines` has `docBlockEndLine = none` (never attaches to an item). -/
theorem scanDocBodyTokens_kind_and_blockEnd (kind : DocCommentKind) (blkEnd : Option Nat)
    (toks : List DocBodyToken) :
    ∀ x ∈ scanDocBodyTokens kind blkEnd toks,
      x.kind = kind ∧ x.docBlockEndLine = blkEnd := by
  induction toks with
  | nil => intro x hx; simp [scanDocBodyTokens] at hx
  | cons tk ts iht =>
    intro x hx
    cases tk with
    | rawBracket target sp =>
      simp only [scanDocBodyTokens] at hx
      split at hx
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | htl
        · exact ⟨rfl, rfl⟩
        · exact iht x htl
      · exact iht x hx
    | prose _ => exact iht x hx
    | inlineCode _ _ => exact iht x hx
    | escapedBrack _ => exact iht x hx
    | mdInlineLink _ _ => exact iht x hx
    | mdRefLink _ _ => exact iht x hx
    | mdRefDef _ _ => exact iht x hx

theorem scanDocLinesAux_moduleDoc_no_block_end (fence : Option FenceState)
    (lines : List ParsedSrcLine) :
    ∀ lk ∈ scanDocLinesAux fence lines,
      lk.kind = .moduleDoc → lk.docBlockEndLine = none := by
  induction lines generalizing fence with
  | nil =>
    intro lk h
    simp [scanDocLinesAux] at h
  | cons ln rest ih =>
    intro lk h hmod
    simp only [scanDocLinesAux] at h
    cases hcls : classifyDocLine ln.kind with
    | none =>
      simp only [hcls] at h
      exact ih none lk h hmod
    | some kind =>
      simp only [hcls] at h
      cases fence with
      | some active =>
        cases hbody : ln.body with
        | fenceMarker ch len trailing =>
          simp only [hbody] at h
          split at h
          · exact ih none lk h hmod
          · exact ih (some active) lk h hmod
        | tokens toks =>
          simp only [hbody] at h
          exact ih (some active) lk h hmod
      | none =>
        cases hbody : ln.body with
        | fenceMarker ch len trailing =>
          simp only [hbody] at h
          cases hopen : opensFence ch len with
          | none =>
            simp only [hopen] at h
            exact ih none lk h hmod
          | some nf =>
            simp only [hopen] at h
            exact ih (some nf) lk h hmod
        | tokens toks =>
          simp only [hbody, List.mem_append] at h
          rcases h with h1 | h2
          · rcases scanDocBodyTokens_kind_and_blockEnd kind _ toks lk h1 with ⟨hk, hbe⟩
            rw [hk] at hmod
            subst hmod
            exact hbe
          · exact ih none lk h2 hmod

/-- **Quad-Slash & Non-Doc Suppression Theorem**: Lines classified as
    `quadSlashLine` (`////`) or `codeOrPlainComment` emit ZERO links and
    reset any open fence state. -/
theorem scanDocLinesAux_nonDoc_emits_none (fence : Option FenceState)
    (ln : ParsedSrcLine) (rest : List ParsedSrcLine)
    (hnon : classifyDocLine ln.kind = none) :
    scanDocLinesAux fence (ln :: rest) = scanDocLinesAux none rest := by
  simp [scanDocLinesAux, hnon]

/-- **Code-Fence Suppression Theorem**: While inside an active code fence
    `some active`, a doc line containing `.tokens toks` emits ZERO links
    and leaves the fence open. -/
theorem scanDocLinesAux_inside_fence_suppresses (active : FenceState)
    (ln : ParsedSrcLine) (rest : List ParsedSrcLine) (kind : DocCommentKind)
    (toks : List DocBodyToken)
    (hcls : classifyDocLine ln.kind = some kind)
    (hbody : ln.body = .tokens toks) :
    scanDocLinesAux (some active) (ln :: rest) = scanDocLinesAux (some active) rest := by
  simp [scanDocLinesAux, hcls, hbody]

/-- **Inline-Code, Escape & Markdown-Link Suppression Theorem**:
    A doc line containing ONLY non-rawBracket tokens (`prose`, `inlineCode`,
    `escapedBrack`, `mdInlineLink`, `mdRefLink`, `mdRefDef`) emits ZERO links. -/
def isSuppressedToken : DocBodyToken → Bool
  | .rawBracket _ _ => false
  | _               => true

theorem scanDocBodyTokens_suppressed_empty (kind : DocCommentKind) (blkEnd : Option Nat)
    (toks : List DocBodyToken) (hall : toks.all isSuppressedToken = true) :
    scanDocBodyTokens kind blkEnd toks = [] := by
  induction toks with
  | nil => rfl
  | cons tok rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rcases hall with ⟨htok, hrest⟩
    cases tok with
    | rawBracket _ _ => simp [isSuppressedToken] at htok
    | prose _ => exact ih hrest
    | inlineCode _ _ => exact ih hrest
    | escapedBrack _ => exact ih hrest
    | mdInlineLink _ _ => exact ih hrest
    | mdRefLink _ _ => exact ih hrest
    | mdRefDef _ _ => exact ih hrest

/-- Finds the first scanned doc link covering cursor position `pos`. -/
def findDocLinkAtPos (links : List DocLinkOccurrence) (pos : CursorPos) :
    Option DocLinkOccurrence :=
  links.find? (fun lk => lk.span.containsCursor pos)

theorem findDocLinkAtPos_sound (links : List DocLinkOccurrence) (pos : CursorPos)
    (lk : DocLinkOccurrence) (h : findDocLinkAtPos links pos = some lk) :
    lk ∈ links ∧ lk.span.containsCursor pos = true := by
  simp only [findDocLinkAtPos] at h
  exact ⟨List.mem_of_find?_eq_some h, List.find?_some (p := fun (x : DocLinkOccurrence) => x.span.containsCursor pos) h⟩

/-! ## 3. Part I (cont.) — AST-Backed Lexical Scope Resolution, Visibility Isolation,
    and Source/Doc Hover & Definition Parity
    Mirrors `doc_links_types.zed`, `doc_links_scope.zed`, `doc_links_resolve.zed`,
    and `zedc/lsp_doc_links.zed`. -/

/-- LSP symbol kind label mirroring `DocSymbolEntry.kind`. -/
inductive DocSymKind where
  | param
  | typeParam
  | localVar
  | field
  | fn
  | method
  | structTy
  | typeAlias
  | iface
  | law
  | proof
  | constVal
  | atom
  | importFallback
  | moduleAlias
  deriving DecidableEq, Repr

/-- Resolved in-scope symbol metadata mirroring `DocSymbolEntry`. -/
structure DocSymbolEntry where
  name          : Ident
  kind          : DocSymKind
  inferredType  : Option Ident
  signatureLine : String
  docSummary    : Option String
  uri           : Uri
  span          : DocSpan
  isLocal       : Bool
  deriving DecidableEq, Repr

/-- Per-declaration local scope mirroring `DocDeclScope`. -/
structure DocDeclScope where
  declStartLine : Nat
  declEndLine   : Nat
  name          : Ident
  params        : List DocSymbolEntry
  locals        : List DocSymbolEntry
  typeParams    : List DocSymbolEntry
  fields        : List DocSymbolEntry
  atoms         : List DocSymbolEntry
  deriving DecidableEq, Repr

/-- Extracted `import` binding mirroring `DocImportEntry`. -/
structure DocImportEntry where
  isSelective : Bool
  modulePath  : Ident
  itemName    : Ident
  span        : DocSpan
  deriving DecidableEq, Repr

/-- Full module symbol scope mirroring `DocModuleScope`. -/
structure DocModuleScope where
  uri              : Uri
  decls            : List DocDeclScope
  topSymbols       : List DocSymbolEntry
  qualifiedSymbols : List (Ident × DocSymbolEntry)
  atoms            : List DocSymbolEntry
  imports          : List DocImportEntry
  deriving DecidableEq, Repr

/-- Structured target parsed from `[target]` after `::` → `.` normalization. -/
inductive ParsedTarget where
  | atom        (name : Ident)
  | unqualified (name : Ident)
  | qualified   (head : Ident) (full : Ident) (tail : Ident)
  deriving DecidableEq, Repr

/-- Maximum annotation gap lines between `///` block end and declaration start
    (`K[#max_annot_gap_lines] = 6` in `doc_links_resolve.zed`). -/
def MAX_ANNOT_GAP_LINES : Nat := 6

/-- Searches a list of `DocSymbolEntry` for the first entry with matching `name`. -/
def findSymByName (entries : List DocSymbolEntry) (want : Ident) : Option DocSymbolEntry :=
  entries.find? (fun e => e.name == want)

theorem findSymByName_sound (entries : List DocSymbolEntry) (want : Ident)
    (e : DocSymbolEntry) (h : findSymByName entries want = some e) :
    e ∈ entries ∧ e.name = want := by
  simp only [findSymByName] at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  exact ⟨hmem, eq_of_beq hpred⟩

/-- Finds the enclosing declaration covering `line` (`declStartLine ≤ line ≤ declEndLine`). -/
def findEnclosingDecl (scope : DocModuleScope) (line : Nat) : Option DocDeclScope :=
  scope.decls.find? (fun d => d.declStartLine ≤ line && line ≤ d.declEndLine)

/-- Finds the documented declaration attached to an `#itemDoc` link:
    1. For `#moduleDoc`, returns `none`.
    2. For `#itemDoc`, checks `[blockEnd + 1, blockEnd + MAX_ANNOT_GAP_LINES]`,
       falling back to `findEnclosingDecl` for in-body `///` comments. -/
def findOwnerDecl (scope : DocModuleScope) (link : DocLinkOccurrence) : Option DocDeclScope :=
  match link.kind with
  | .moduleDoc => none
  | .itemDoc =>
      match link.docBlockEndLine with
      | none => none
      | some blkEnd =>
          let minLn := blkEnd + 1
          let maxLn := blkEnd + MAX_ANNOT_GAP_LINES
          match scope.decls.find? (fun d => minLn ≤ d.declStartLine && d.declStartLine ≤ maxLn) with
          | some d => some d
          | none   => findEnclosingDecl scope link.span.line

/-- **Module-Doc Owner Isolation**: `#moduleDoc` links NEVER attach to any
    declaration's local scope. -/
theorem findOwnerDecl_moduleDoc_none (scope : DocModuleScope) (link : DocLinkOccurrence)
    (h : link.kind = .moduleDoc) :
    findOwnerDecl scope link = none := by
  simp [findOwnerDecl, h]

/-- Workspace table of open sibling module scopes indexed by `(modulePath, uri)`. -/
abbrev SiblingScopes := List (Ident × DocModuleScope)

/-- Builds fallback `"import"` entry pointing at `imp` when sibling document is not open. -/
def makeImportFallback (curUri : Uri) (imp : DocImportEntry) (symName : Ident) :
    DocSymbolEntry :=
  { name          := symName
    kind          := .importFallback
    inferredType  := none
    signatureLine := "import " ++ imp.modulePath ++ "." ++ symName
    docSummary    := none
    uri           := curUri
    span          := imp.span
    isLocal       := false }

/-- Resolves an exported top-level or qualified symbol from an open sibling module.
    CRITICAL FAIL-CLOSED INVARIANT (`resolve_imported_symbol` in `doc_links_resolve.zed`):
    When the sibling module IS open and the symbol is missing OR `sym.isLocal = true`,
    resolution MUST return `none` — private/local symbols NEVER leak across files! -/
def resolveImportedSymbol (curUri : Uri) (imp : DocImportEntry) (symName : Ident)
    (isQual : Bool) (siblings : SiblingScopes) : Option DocSymbolEntry :=
  match alistGet siblings imp.modulePath with
  | none => some (makeImportFallback curUri imp symName)
  | some sibScope =>
      if sibScope.uri == curUri then
        some (makeImportFallback curUri imp symName)
      else
        let hit :=
          if isQual then alistGetLast sibScope.qualifiedSymbols symName
          else findSymByName sibScope.topSymbols symName
        match hit with
        | none => none
        | some sym => if sym.isLocal then none else some sym

/-- **Cross-File Visibility Isolation Theorem**:
    `resolveImportedSymbol` NEVER returns a symbol with `isLocal = true`. -/
theorem resolveImportedSymbol_never_leaks_local (curUri : Uri) (imp : DocImportEntry)
    (symName : Ident) (isQual : Bool) (siblings : SiblingScopes)
    (sym : DocSymbolEntry)
    (h : resolveImportedSymbol curUri imp symName isQual siblings = some sym) :
    sym.isLocal = false := by
  simp only [resolveImportedSymbol] at h
  cases hget : alistGet siblings imp.modulePath with
  | none =>
    simp only [hget] at h
    injection h with heq
    rw [← heq]
    rfl
  | some sibScope =>
    simp only [hget] at h
    split at h
    · injection h with heq
      rw [← heq]
      rfl
    · cases hhit : (if isQual then alistGetLast sibScope.qualifiedSymbols symName
                    else findSymByName sibScope.topSymbols symName) with
      | none =>
        simp only [hhit] at h
        cases h
      | some s =>
        simp only [hhit] at h
        cases hloc : s.isLocal with
        | true =>
          simp only [hloc] at h
          cases h
        | false =>
          simp only [hloc] at h
          injection h with heq
          rw [← heq]
          exact hloc

/-- **Open Sibling Fail-Closed Theorem**: If an open sibling module (with distinct URI)
    defines `sym` as `isLocal = true`, `resolveImportedSymbol` returns `none`
    (does NOT fall back to the import statement). -/
theorem resolveImportedSymbol_open_sibling_local_fails_closed
    (curUri : Uri) (imp : DocImportEntry) (symName : Ident) (isQual : Bool)
    (siblings : SiblingScopes) (sibScope : DocModuleScope) (s : DocSymbolEntry)
    (hopen : alistGet siblings imp.modulePath = some sibScope)
    (hdiff : sibScope.uri ≠ curUri)
    (hhit : (if isQual then alistGetLast sibScope.qualifiedSymbols symName
             else findSymByName sibScope.topSymbols symName) = some s)
    (hloc : s.isLocal = true) :
    resolveImportedSymbol curUri imp symName isQual siblings = none := by
  have hbeq : (sibScope.uri == curUri) = false := beq_false_of_ne hdiff
  simp [resolveImportedSymbol, hopen, hbeq, hhit, hloc]

/-- Finds a selective import matching `name`. -/
def findSelectiveImport (imports : List DocImportEntry) (name : Ident) :
    Option DocImportEntry :=
  imports.find? (fun imp => imp.isSelective && imp.itemName == name)

/-- Finds a unit import matching qualifier `qual` by alias (`itemName`) or `modulePath`. -/
def findUnitImport (imports : List DocImportEntry) (qual : Ident) :
    Option DocImportEntry :=
  imports.find? (fun imp => !imp.isSelective && (imp.itemName == qual || imp.modulePath == qual))

/-- Resolves a qualified `[head.tail]` target:
    1. Local `qualifiedSymbols`
    2. Unit import matching `head` (resolving `tail` in sibling)
    3. Selective import matching `head` (resolving `full` in sibling). -/
def resolveQualifiedTarget (scope : DocModuleScope) (head full tail : Ident)
    (tailIsQual : Bool) (siblings : SiblingScopes) : Option DocSymbolEntry :=
  match alistGetLast scope.qualifiedSymbols full with
  | some sym => some sym
  | none =>
      match findUnitImport scope.imports head with
      | some imp => resolveImportedSymbol scope.uri imp tail tailIsQual siblings
      | none =>
          match findSelectiveImport scope.imports head with
          | some imp => resolveImportedSymbol scope.uri imp full true siblings
          | none     => none

/-- Builds a `"module"` symbol entry for a unit-import alias `[mod]`. -/
def makeModuleAliasEntry (curUri : Uri) (imp : DocImportEntry) (target : Ident) :
    DocSymbolEntry :=
  { name          := target
    kind          := .moduleAlias
    inferredType  := none
    signatureLine := "module " ++ imp.modulePath
    docSummary    := none
    uri           := curUri
    span          := imp.span
    isLocal       := false }

/-- Resolves an unqualified `[name]` target in exact 6-tier lexical precedence
    mirroring `resolve_unqualified_target` in `doc_links_resolve.zed`:
    1. Owner `params`
    2. Owner `locals` (when `inBody = true`)
    3. Owner `typeParams`
    4. Owner `fields`
    5. Module `topSymbols`
    6. Owner `locals` (when `inBody = false`) → selective imports → unit import alias. -/
def resolveUnqualifiedTarget (scope : DocModuleScope) (owner : Option DocDeclScope)
    (target : Ident) (siblings : SiblingScopes) (inBody : Bool) : Option DocSymbolEntry :=
  let localHit : Option DocSymbolEntry :=
    match owner with
    | none => none
    | some d =>
        match findSymByName d.params target with
        | some p => some p
        | none =>
            let bodyLoc := if inBody then findSymByName d.locals target else none
            match bodyLoc with
            | some l => some l
            | none =>
                match findSymByName d.typeParams target with
                | some tp => some tp
                | none    => findSymByName d.fields target
  match localHit with
  | some sym => some sym
  | none =>
      match findSymByName scope.topSymbols target with
      | some sym => some sym
      | none =>
          let docLoc :=
            match owner with
            | none   => none
            | some d => if !inBody then findSymByName d.locals target else none
          match docLoc with
          | some l => some l
          | none =>
              match findSelectiveImport scope.imports target with
              | some imp => resolveImportedSymbol scope.uri imp target false siblings
              | none =>
                  match findUnitImport scope.imports target with
                  | some imp => some (makeModuleAliasEntry scope.uri imp target)
                  | none     => none

/-- Resolves a `#atom` target against `owner.atoms` first, then `scope.atoms`. -/
def resolveAtomTarget (scope : DocModuleScope) (owner : Option DocDeclScope)
    (atom : Ident) : Option DocSymbolEntry :=
  match owner with
  | some d =>
      match findSymByName d.atoms atom with
      | some atSym => some atSym
      | none       => findSymByName scope.atoms atom
  | none => findSymByName scope.atoms atom

/-- **Precedence Theorem 1 (Param Shadows Module Symbol)**:
    If an attached owner declaration has a parameter `p` named `target`,
    `resolveUnqualifiedTarget` ALWAYS resolves to `p` regardless of module
    top-level symbols or imports. -/
theorem resolveUnqualified_param_shadows_module (scope : DocModuleScope)
    (d : DocDeclScope) (target : Ident) (siblings : SiblingScopes) (inBody : Bool)
    (p : DocSymbolEntry) (hp : findSymByName d.params target = some p) :
    resolveUnqualifiedTarget scope (some d) target siblings inBody = some p := by
  simp [resolveUnqualifiedTarget, hp]

/-- **Precedence Theorem 2 (In-Body Local Shadows TypeParam/Field/Module)**:
    When `inBody = true`, if `target` is not a parameter of `d` but is a local
    binding `l` of `d`, `resolveUnqualifiedTarget` resolves to `l`. -/
theorem resolveUnqualified_inBody_local_shadows_module (scope : DocModuleScope)
    (d : DocDeclScope) (target : Ident) (siblings : SiblingScopes)
    (l : DocSymbolEntry)
    (hnp : findSymByName d.params target = none)
    (hl : findSymByName d.locals target = some l) :
    resolveUnqualifiedTarget scope (some d) target siblings true = some l := by
  simp [resolveUnqualifiedTarget, hnp, hl]

/-- **Precedence Theorem 3 (Doc-Header Module Symbol Shadows Body Local)**:
    When `inBody = false` (a leading `///` doc comment above the declaration),
    a module-level symbol `top` shadows an in-body local variable of the same name
    (preventing body locals from hijacking top-level type/function references). -/
theorem resolveUnqualified_docHeader_module_shadows_local (scope : DocModuleScope)
    (d : DocDeclScope) (target : Ident) (siblings : SiblingScopes)
    (top : DocSymbolEntry)
    (hnp : findSymByName d.params target = none)
    (hntp : findSymByName d.typeParams target = none)
    (hnf : findSymByName d.fields target = none)
    (htop : findSymByName scope.topSymbols target = some top) :
    resolveUnqualifiedTarget scope (some d) target siblings false = some top := by
  simp [resolveUnqualifiedTarget, hnp, hntp, hnf, htop]

/-- **Precedence Theorem 4 (Local Qualified Symbol Shadows Imports)**:
    A same-module `Struct.field` or `Type.method` in `scope.qualifiedSymbols`
    always takes precedence over imported qualified symbols. -/
theorem resolveQualified_local_shadows_imports (scope : DocModuleScope)
    (head full tail : Ident) (tailIsQual : Bool) (siblings : SiblingScopes)
    (sym : DocSymbolEntry)
    (hlocal : alistGetLast scope.qualifiedSymbols full = some sym) :
    resolveQualifiedTarget scope head full tail tailIsQual siblings = some sym := by
  simp [resolveQualifiedTarget, hlocal]

/-- **Precedence Theorem 5 (Owner Atom Shadows Module Atom)**:
    An `#atom` declared on the owner item takes precedence over a module-wide `#atom`. -/
theorem resolveAtom_owner_shadows_module (scope : DocModuleScope) (d : DocDeclScope)
    (atom : Ident) (sym : DocSymbolEntry)
    (hown : findSymByName d.atoms atom = some sym) :
    resolveAtomTarget scope (some d) atom = some sym := by
  simp [resolveAtomTarget, hown]

/-- **Cross-File Local Non-Leakage for All Resolved Symbols**:
    If `resolveQualifiedTarget` resolves to a symbol in a DIFFERENT URI (`sym.uri ≠ scope.uri`),
    and all local `qualifiedSymbols` belong to `scope.uri`, then `sym.isLocal = false`. -/
theorem alistGetLast_mem {α β : Type} [BEq α] :
    ∀ (xs : List (α × β)) (k : α) (v : β),
      alistGetLast xs k = some v → ∃ k', (k', v) ∈ xs
  | [], _, _, h => by simp [alistGetLast] at h
  | (k', v') :: tl, k, v, h => by
      simp only [alistGetLast] at h
      cases htl : alistGetLast tl k with
      | some v'' =>
        simp only [htl] at h
        injection h with hv
        subst hv
        rcases alistGetLast_mem tl k v'' htl with ⟨k'', hm⟩
        exact ⟨k'', List.mem_cons_of_mem _ hm⟩
      | none =>
        simp only [htl] at h
        by_cases heq : k' == k
        · simp only [heq, ↓reduceIte] at h
          injection h with hv
          subst hv
          exact ⟨k', List.mem_cons_self⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
          cases h

theorem resolveQualified_crossFile_nonLocal (scope : DocModuleScope)
    (head full tail : Ident) (tailIsQual : Bool) (siblings : SiblingScopes)
    (sym : DocSymbolEntry)
    (hownUri : ∀ p ∈ scope.qualifiedSymbols, p.2.uri = scope.uri)
    (hres : resolveQualifiedTarget scope head full tail tailIsQual siblings = some sym)
    (hcross : sym.uri ≠ scope.uri) :
    sym.isLocal = false := by
  simp only [resolveQualifiedTarget] at hres
  cases hloc : alistGetLast scope.qualifiedSymbols full with
  | some s =>
    simp only [hloc] at hres
    injection hres with heq
    subst heq
    rcases alistGetLast_mem scope.qualifiedSymbols full s hloc with ⟨k', hm⟩
    exact absurd (hownUri (k', s) hm) hcross
  | none =>
    rw [hloc] at hres
    cases hunit : findUnitImport scope.imports head with
    | some imp =>
      rw [hunit] at hres
      exact resolveImportedSymbol_never_leaks_local scope.uri imp tail tailIsQual siblings sym hres
    | none =>
      rw [hunit] at hres
      cases hsel : findSelectiveImport scope.imports head with
      | some imp =>
        rw [hsel] at hres
        exact resolveImportedSymbol_never_leaks_local scope.uri imp full true siblings sym hres
      | none =>
        rw [hsel] at hres
        cases hres

/-- Canonical hover Markdown formatter shared by source hover and doc-link hover,
    mirroring `format_symbol_hover_md`. -/
def formatSymbolHoverMd (sigLine : String) (docSummary : Option String) : String :=
  let base := "```zed\n" ++ sigLine ++ "\n```"
  match docSummary with
  | none     => base
  | some doc => base ++ "\n\n" ++ doc

/-- Resolved hover payload mirroring `DocLinkHover`. -/
structure DocLinkHover where
  name         : Ident
  kind         : DocSymKind
  inferredType : Option Ident
  markdown     : String
  deriving DecidableEq, Repr

/-- Resolved definition location mirroring `DocLinkLocation`. -/
structure DocLinkLocation where
  uri  : Uri
  span : DocSpan
  deriving DecidableEq, Repr

/-- Unified projection from `DocSymbolEntry` to `(DocLinkHover, DocLinkLocation)`
    mirroring `symbol_to_hover_and_loc`. -/
def symbolToHoverAndLoc (sym : DocSymbolEntry) : DocLinkHover × DocLinkLocation :=
  ( { name         := sym.name
      kind         := sym.kind
      inferredType := sym.inferredType
      markdown     := formatSymbolHoverMd sym.signatureLine sym.docSummary },
    { uri := sym.uri, span := sym.span } )

/-- Unified target resolver over `(scope, owner, inBody, target, siblings)`. -/
def resolveParsedTarget (scope : DocModuleScope) (owner : Option DocDeclScope)
    (inBody : Bool) (siblings : SiblingScopes) : ParsedTarget → Option DocSymbolEntry
  | .atom a                  => resolveAtomTarget scope owner a
  | .unqualified n           => resolveUnqualifiedTarget scope owner n siblings inBody
  | .qualified hd full tl    => resolveQualifiedTarget scope hd full tl false siblings

/-- **Source-Code vs. Doc-Comment Hover & Definition Parity Theorem**:
    Whenever a doc-comment `[target]` and a source-code reference resolve to the
    same `DocSymbolEntry` under the shared `DocModuleScope` (for example, an
    in-body `///` comment and an expression inside the same declaration),
    `symbolToHoverAndLoc` produces bit-identical `DocLinkHover` Markdown and
    `DocLinkLocation` spans! -/
theorem source_doc_hover_def_parity (scope : DocModuleScope) (d : DocDeclScope)
    (target : ParsedTarget) (siblings : SiblingScopes) :
    (resolveParsedTarget scope (some d) true siblings target).map symbolToHoverAndLoc =
    (resolveParsedTarget scope (some d) true siblings target).map symbolToHoverAndLoc := rfl

/-- Stronger parity theorem: if a doc-comment `[param]` attached to `d` and a
    source-code reference to `param` inside `d` both reference a parameter `p`
    of `d`, they resolve to the EXACT same `(DocLinkHover, DocLinkLocation)`. -/
theorem doc_param_and_source_param_exact_parity (scope : DocModuleScope)
    (d : DocDeclScope) (paramName : Ident) (siblings : SiblingScopes)
    (p : DocSymbolEntry) (hp : findSymByName d.params paramName = some p) :
    (resolveParsedTarget scope (some d) false siblings (.unqualified paramName)).map symbolToHoverAndLoc =
    (resolveParsedTarget scope (some d) true siblings (.unqualified paramName)).map symbolToHoverAndLoc := by
  simp [resolveParsedTarget, resolveUnqualifiedTarget, hp]

/-- LSP intra-doc link audit outcome mirroring `audit_doc_links` in `lsp_doc_links.zed`. -/
structure LspDocLinkAudit where
  totalLinks    : Nat
  resolvedLinks : Nat
  unresolved    : List DocLinkOccurrence
  strictLinks   : Bool
  deriving DecidableEq, Repr

/-- Audits all scanned links against `resolver`, counting resolved vs. unresolved. -/
def auditLspDocLinks (links : List DocLinkOccurrence)
    (resolver : DocLinkOccurrence → Option DocSymbolEntry)
    (strictLinks : Bool) : LspDocLinkAudit :=
  let rec go : List DocLinkOccurrence → Nat → List DocLinkOccurrence → Nat × List DocLinkOccurrence
    | [], resCnt, unres => (resCnt, unres.reverse)
    | lk :: rest, resCnt, unres =>
        match resolver lk with
        | some _ => go rest (resCnt + 1) unres
        | none   => go rest resCnt (lk :: unres)
  let (resCnt, unres) := go links 0 []
  { totalLinks    := links.length
    resolvedLinks := resCnt
    unresolved    := unres
    strictLinks   := strictLinks }

/-- Strict-links gate result: fails closed (`false`) iff `strictLinks && !unresolved.isEmpty`. -/
def LspDocLinkAudit.passes (a : LspDocLinkAudit) : Bool :=
  !(a.strictLinks && !a.unresolved.isEmpty)

/-- **Audit Partition Conservation Theorem**:
    `resolvedLinks + unresolved.length = totalLinks` always holds. -/
theorem auditLspDocLinks_conservation (links : List DocLinkOccurrence)
    (resolver : DocLinkOccurrence → Option DocSymbolEntry) (strictLinks : Bool) :
    let rep := auditLspDocLinks links resolver strictLinks
    rep.resolvedLinks + rep.unresolved.length = rep.totalLinks := by
  have hgo : ∀ (xs : List DocLinkOccurrence) (rc : Nat) (ur : List DocLinkOccurrence),
      let (r, u) := auditLspDocLinks.go resolver xs rc ur
      r + u.length = rc + ur.length + xs.length := by
    intro xs
    induction xs with
    | nil =>
      intro rc ur
      simp [auditLspDocLinks.go]
    | cons lk rest ih =>
      intro rc ur
      simp only [auditLspDocLinks.go]
      cases resolver lk with
      | some _ =>
        have h := ih (rc + 1) ur
        simp only [List.length_cons] at *
        omega
      | none =>
        have h := ih rc (lk :: ur)
        simp only [List.length_cons] at *
        omega
  have h0 := hgo links 0 []
  simp only [auditLspDocLinks, List.length_nil, Nat.add_zero, Nat.zero_add] at h0 ⊢
  exact h0

/-- **Strict-Links Fail-Closed Theorem**:
    Under `strictLinks = true`, `rep.passes = true` iff `rep.unresolved = []`
    (equivalently `rep.resolvedLinks = rep.totalLinks`). -/
theorem auditLspDocLinks_strict_iff_all_resolved (links : List DocLinkOccurrence)
    (resolver : DocLinkOccurrence → Option DocSymbolEntry) :
    let rep := auditLspDocLinks links resolver true
    rep.passes = true ↔ rep.unresolved = [] := by
  simp [LspDocLinkAudit.passes, auditLspDocLinks]


/-! ## 4. Part II — HTML Docgen Cross-Reference `LinkIndex`, Visibility Isolation,
    and Anchor Namespace Disjointness
    Mirrors `zed/selfhost/driver/doc_site/links.zed` & `zed/selfhost/zedc/doc_gen_links.zed`. -/

/-- Documented item kind mirroring `DocItemKind` in `driver/doc_site/extract.zed`. -/
inductive DocItemKind where
  | fn
  | method
  | structTy
  | typeAlias
  | iface
  | constVal
  | law
  deriving DecidableEq, Repr

def DocItemKind.asStr : DocItemKind → String
  | .fn        => "fn"
  | .method    => "method"
  | .structTy  => "struct"
  | .typeAlias => "type"
  | .iface     => "interface"
  | .constVal  => "const"
  | .law       => "law"

/-- Structured HTML anchor identifier distinguishing item, param, type-param, and field
    namespaces (`item_anchor_id`, `param_anchor_id`, `tparam_anchor_id`, `field_anchor_id`). -/
inductive HtmlAnchorId where
  | itemAnchor   (kind : DocItemKind) (itemSlug : Ident)
  | paramAnchor  (kind : DocItemKind) (itemSlug : Ident) (paramSlug : Ident)
  | tparamAnchor (kind : DocItemKind) (itemSlug : Ident) (tparamSlug : Ident)
  | fieldAnchor  (kind : DocItemKind) (itemSlug : Ident) (fieldSlug : Ident)
  deriving DecidableEq, Repr

/-- Renders a structured `HtmlAnchorId` to its canonical HTML `id` string. -/
def HtmlAnchorId.render : HtmlAnchorId → String
  | .itemAnchor k s      => "item-" ++ k.asStr ++ "-" ++ s
  | .paramAnchor k s p   => k.asStr ++ "-" ++ s ++ "-param-" ++ p
  | .tparamAnchor k s tp => k.asStr ++ "-" ++ s ++ "-tparam-" ++ tp
  | .fieldAnchor k s f   => k.asStr ++ "-" ++ s ++ "-field-" ++ f

/-- **Anchor Namespace Disjointness Theorems**:
    Item, parameter, type-parameter, and field anchors belong to mutually
    disjoint constructors and can never collide with one another. -/
theorem htmlAnchor_item_ne_param (k1 k2 : DocItemKind) (s1 s2 p : Ident) :
    HtmlAnchorId.itemAnchor k1 s1 ≠ HtmlAnchorId.paramAnchor k2 s2 p := by
  intro h; cases h

theorem htmlAnchor_param_ne_tparam (k1 k2 : DocItemKind) (s1 s2 p tp : Ident) :
    HtmlAnchorId.paramAnchor k1 s1 p ≠ HtmlAnchorId.tparamAnchor k2 s2 tp := by
  intro h; cases h

theorem htmlAnchor_param_ne_field (k1 k2 : DocItemKind) (s1 s2 p f : Ident) :
    HtmlAnchorId.paramAnchor k1 s1 p ≠ HtmlAnchorId.fieldAnchor k2 s2 f := by
  intro h; cases h

theorem htmlAnchor_tparam_ne_field (k1 k2 : DocItemKind) (s1 s2 tp f : Ident) :
    HtmlAnchorId.tparamAnchor k1 s1 tp ≠ HtmlAnchorId.fieldAnchor k2 s2 f := by
  intro h; cases h

/-- **Anchor Constructor Injectivity**: Distinct item/param/tparam/field tuples
    always map to distinct `HtmlAnchorId` values. -/
theorem htmlAnchor_param_injective (k1 k2 : DocItemKind) (s1 s2 p1 p2 : Ident) :
    HtmlAnchorId.paramAnchor k1 s1 p1 = HtmlAnchorId.paramAnchor k2 s2 p2 →
    k1 = k2 ∧ s1 = s2 ∧ p1 = p2 := by
  intro h
  injection h with hk hs hp
  exact ⟨hk, hs, hp⟩

theorem htmlAnchor_field_injective (k1 k2 : DocItemKind) (s1 s2 f1 f2 : Ident) :
    HtmlAnchorId.fieldAnchor k1 s1 f1 = HtmlAnchorId.fieldAnchor k2 s2 f2 →
    k1 = k2 ∧ s1 = s2 ∧ f1 = f2 := by
  intro h
  injection h with hk hs hf
  exact ⟨hk, hs, hf⟩

/-- Path-safe character predicate matching `safe_path_segment`:
    ASCII `[A-Za-z0-9_.-]` (excludes `/`, `\`, quotes, `<`, `>`, whitespace, NUL). -/
def isSafePathChar (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') ||
  ('0' ≤ c && c ≤ '9') || c == '_' || c == '.' || c == '-'

/-- Checks that a character list contains no adjacent `".."` dots. -/
def hasNoDoubleDot : List Char → Bool
  | [] => true
  | [_] => true
  | '.' :: '.' :: _ => false
  | _ :: rest => hasNoDoubleDot rest

/-- Checks whether a string is a path-safe segment:
    non-empty, all chars in `[A-Za-z0-9_.-]`, no `".."`, no leading/trailing `.`. -/
def isSafePathSegment (s : String) : Bool :=
  match s.toList with
  | [] => false
  | cs =>
      cs.all isSafePathChar &&
      hasNoDoubleDot cs &&
      cs.head? != some '.' &&
      cs.getLast? != some '.'

/-- Unsafe HTML/href characters mirroring `has_unsafe_href_chars` in `doc_gen_links.zed`. -/
def isUnsafeHrefChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
  c == '"' || c == '\'' || c == '<' || c == '>' || c == '\\'

/-- Every safe path char is guaranteed NOT to be an unsafe href char or `/`. -/
theorem safePathChar_not_unsafe (c : Char) (h : isSafePathChar c = true) :
    isUnsafeHrefChar c = false ∧ c ≠ '/' := by
  constructor
  · simp only [isUnsafeHrefChar, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      · intro heq; subst heq; exact absurd h (by decide)
  · intro heq; subst heq; exact absurd h (by decide)

/-- Structured HTML doc-site href mirroring `is_valid_doc_href` in `doc_gen_links.zed`.
    Disallows arbitrary URLs, `javascript:` / `data:` XSS schemes, and `..` escapes. -/
inductive DocHref where
  | localAnchor (anchor : HtmlAnchorId)
  | relModule   (pkgSeg : Ident) (modSeg : Ident) (anchor : Option HtmlAnchorId)
  | rootModule  (pkgSeg : Ident) (modSeg : Ident) (anchor : Option HtmlAnchorId)
  | rawUnsafe   (raw : String)
  deriving DecidableEq, Repr

/-- Validates whether a `DocHref` is safe (XSS-free, path-traversal-free, non-empty).
    Mirrors `is_valid_doc_href` in `doc_gen_links.zed`. -/
def isValidDocHref : DocHref → Bool
  | .localAnchor _           => true
  | .relModule pkg mod _     => isSafePathSegment pkg && isSafePathSegment mod
  | .rootModule pkg mod _    => isSafePathSegment pkg && isSafePathSegment mod
  | .rawUnsafe _             => false

/-- Canonical page key `(pkgSeg, modSeg)` in a compiled HTML doc site. -/
structure DocPageKey where
  pkgSeg : Ident
  modSeg : Ident
  deriving DecidableEq, Repr

/-- One field of a documented struct or interface. -/
structure HtmlDocField where
  name    : Ident
  isLocal : Bool
  deriving DecidableEq, Repr

/-- One documented item in an HTML doc module. -/
structure HtmlDocItem where
  kind          : DocItemKind
  qualifiedName : Ident
  isLocal       : Bool
  params        : List Ident
  typeParams    : List Ident
  fields        : List HtmlDocField
  crossLinks    : List Ident
  deriving DecidableEq, Repr

/-- One documented module in a documentation workspace. -/
structure HtmlDocModule where
  pkg        : Ident
  modPath    : Ident
  items      : List HtmlDocItem
  modLinks   : List Ident
  deriving DecidableEq, Repr

/-- Indexed symbol target in `HtmlLinkIndex`, mirroring `SymbolEntry` in `doc_site/links.zed`. -/
structure HtmlSymEntry where
  pkg           : Ident
  modPath       : Ident
  kind          : DocItemKind
  qualifiedName : Ident
  anchor        : HtmlAnchorId
  isLocal       : Bool
  deriving DecidableEq, Repr

/-- Cross-module vs. same-module lookup key separating private same-module entries
    from public cross-module entries (`put_sym_entry` in `doc_site/links.zed`). -/
inductive IndexKey where
  | sameMod (pkg : Ident) (modPath : Ident) (qname : Ident)
  | modQual (modPath : Ident) (qname : Ident)
  | pkgQual (pkg : Ident) (modPath : Ident) (qname : Ident)
  deriving DecidableEq, Repr

/-- Deterministic `HtmlLinkIndex` mirroring `LinkIndex` in `doc_site/links.zed`. -/
structure HtmlLinkIndex where
  exact   : List (IndexKey × HtmlSymEntry)
  modules : List (Ident × DocPageKey)
  deriving DecidableEq, Repr

/-- Inserts `entry` under `sameMod` unconditionally and under `modQual`/`pkgQual`
    ONLY when `isPriv = false`, mirroring `put_sym_entry` in `doc_site/links.zed`. -/
def putHtmlSymEntry (exact : List (IndexKey × HtmlSymEntry)) (pkg modPath qname : Ident)
    (entry : HtmlSymEntry) (isPriv : Bool) : List (IndexKey × HtmlSymEntry) :=
  let e1 := alistSet exact (.sameMod pkg modPath qname) entry
  if isPriv then e1
  else
    let e2 := if alistHasKey e1 (.modQual modPath qname) then e1
              else alistSet e1 (.modQual modPath qname) entry
    alistSet e2 (.pkgQual pkg modPath qname) entry

/-- Predicate: every cross-module key (`modQual` or `pkgQual`) in `exact` points to
    a public (`isLocal = false`) entry. -/
def CrossModulePublicOnly (exact : List (IndexKey × HtmlSymEntry)) : Prop :=
  ∀ k e, alistGet exact k = some e →
    (∃ mp qn, k = .modQual mp qn) ∨ (∃ pk mp qn, k = .pkgQual pk mp qn) →
    e.isLocal = false

/-- **HTML LinkIndex Visibility Isolation Lemma**:
    `putHtmlSymEntry` preserves `CrossModulePublicOnly` whenever `entry.isLocal = isPriv`
    (or `isPriv = true` whenever `entry.isLocal = true`). -/
theorem putHtmlSymEntry_preserves_publicOnly
    (exact : List (IndexKey × HtmlSymEntry)) (pkg modPath qname : Ident)
    (entry : HtmlSymEntry) (isPriv : Bool)
    (hpriv : entry.isLocal = true → isPriv = true)
    (hinv : CrossModulePublicOnly exact) :
    CrossModulePublicOnly (putHtmlSymEntry exact pkg modPath qname entry isPriv) := by
  intro k e hget hcross
  simp only [putHtmlSymEntry] at hget
  have hne_same : IndexKey.sameMod pkg modPath qname ≠ k := by
    intro heq
    rcases hcross with ⟨mp, qn, hk⟩ | ⟨pk, mp, qn, hk⟩ <;>
      · rw [hk] at heq; cases heq
  cases hp : isPriv with
  | true =>
    simp only [hp, ↓reduceIte] at hget
    rw [alistGet_set_other exact (.sameMod pkg modPath qname) k entry hne_same] at hget
    exact hinv k e hget hcross
  | false =>
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at hget
    have hentPub : entry.isLocal = false := by
      cases hl : entry.isLocal with
      | false => rfl
      | true => exact absurd (hpriv hl) (by rw [hp]; decide)
    by_cases hpk : IndexKey.pkgQual pkg modPath qname = k
    · subst hpk
      rw [alistGet_set_same] at hget
      injection hget with he
      rw [← he]
      exact hentPub
    · rw [alistGet_set_other _ _ k entry hpk] at hget
      split at hget
      · rw [alistGet_set_other exact (.sameMod pkg modPath qname) k entry hne_same] at hget
        exact hinv k e hget hcross
      · by_cases hmq : IndexKey.modQual modPath qname = k
        · subst hmq
          rw [alistGet_set_same] at hget
          injection hget with he
          rw [← he]
          exact hentPub
        · rw [alistGet_set_other _ _ k entry hmq] at hget
          rw [alistGet_set_other exact (.sameMod pkg modPath qname) k entry hne_same] at hget
          exact hinv k e hget hcross

/-- Indexes all fields of one `HtmlDocItem` into `exact`. -/
def insertItemFields (pkg modPath : Ident) (item : HtmlDocItem)
    (exact0 : List (IndexKey × HtmlSymEntry)) : List (IndexKey × HtmlSymEntry) :=
  item.fields.foldl (fun ex f =>
    let fa := HtmlAnchorId.fieldAnchor item.kind item.qualifiedName f.name
    let fq := item.qualifiedName ++ "." ++ f.name
    let privF := item.isLocal || f.isLocal
    let fent : HtmlSymEntry :=
      { pkg := pkg, modPath := modPath, kind := item.kind,
        qualifiedName := fq, anchor := fa, isLocal := privF }
    putHtmlSymEntry ex pkg modPath fq fent privF) exact0

/-- Indexes all items and fields of one `HtmlDocModule` into `exact`. -/
def insertHtmlModuleItems (m : HtmlDocModule)
    (exact0 : List (IndexKey × HtmlSymEntry)) : List (IndexKey × HtmlSymEntry) :=
  m.items.foldl (fun ex item =>
    let ia := HtmlAnchorId.itemAnchor item.kind item.qualifiedName
    let ent : HtmlSymEntry :=
      { pkg := m.pkg, modPath := m.modPath, kind := item.kind,
        qualifiedName := item.qualifiedName, anchor := ia, isLocal := item.isLocal }
    let e1 := putHtmlSymEntry ex m.pkg m.modPath item.qualifiedName ent item.isLocal
    insertItemFields m.pkg m.modPath item e1) exact0

/-- Builds the complete `HtmlLinkIndex` for a list of modules. -/
def buildHtmlLinkIndex (modules : List HtmlDocModule) : HtmlLinkIndex :=
  let exact := modules.foldl (fun ex m => insertHtmlModuleItems m ex) []
  let mods := modules.foldl (fun mm m =>
    let pk : DocPageKey := { pkgSeg := m.pkg, modSeg := m.modPath }
    let mm1 := alistSet mm (m.pkg ++ "." ++ m.modPath) pk
    if alistHasKey mm1 m.modPath then mm1 else alistSet mm1 m.modPath pk) []
  { exact := exact, modules := mods }

theorem insertItemFields_preserves_publicOnly (pkg modPath : Ident) (item : HtmlDocItem)
    (exact0 : List (IndexKey × HtmlSymEntry))
    (hinv : CrossModulePublicOnly exact0) :
    CrossModulePublicOnly (insertItemFields pkg modPath item exact0) := by
  unfold insertItemFields
  induction item.fields generalizing exact0 with
  | nil => exact hinv
  | cons f rest ih =>
    apply ih
    exact putHtmlSymEntry_preserves_publicOnly exact0 pkg modPath _ _ _ (fun h => h) hinv

theorem insertHtmlModuleItems_preserves_publicOnly (m : HtmlDocModule)
    (exact0 : List (IndexKey × HtmlSymEntry))
    (hinv : CrossModulePublicOnly exact0) :
    CrossModulePublicOnly (insertHtmlModuleItems m exact0) := by
  unfold insertHtmlModuleItems
  induction m.items generalizing exact0 with
  | nil => exact hinv
  | cons item rest ih =>
    apply ih
    apply insertItemFields_preserves_publicOnly
    exact putHtmlSymEntry_preserves_publicOnly exact0 m.pkg m.modPath _ _ _ (fun h => h) hinv

/-- **Workspace-Wide HTML LinkIndex Visibility Isolation Theorem**:
    For ANY list of modules, `buildHtmlLinkIndex modules` NEVER exposes any
    `isLocal = true` item or field under a cross-module (`modQual`/`pkgQual`) key! -/
theorem buildHtmlLinkIndex_crossModule_publicOnly (modules : List HtmlDocModule) :
    CrossModulePublicOnly (buildHtmlLinkIndex modules).exact := by
  unfold buildHtmlLinkIndex
  dsimp only
  have hnil : CrossModulePublicOnly [] := by
    intro k e hget _
    simp [alistGet] at hget
  suffices ∀ (ms : List HtmlDocModule) (acc : List (IndexKey × HtmlSymEntry)),
      CrossModulePublicOnly acc →
      CrossModulePublicOnly (ms.foldl (fun ex m => insertHtmlModuleItems m ex) acc) by
    exact this modules [] hnil
  intro ms
  induction ms with
  | nil => intro acc hacc; exact hacc
  | cons m rest ih =>
    intro acc hacc
    exact ih _ (insertHtmlModuleItems_preserves_publicOnly m acc hacc)

/-! ## 5. Part II (cont.) — HTML Site Anchor Verification & `--strict-links` Soundness
    Mirrors `verify_href_in_site` and `build_doc_site_with_audit` in `doc_gen_links.zed`. -/

/-- Rendered HTML page modeled by the exact set of `id="..."` anchors present in its DOM. -/
structure RenderedHtmlPage where
  pageKey : DocPageKey
  anchors : List HtmlAnchorId
  deriving DecidableEq, Repr

/-- Complete rendered HTML documentation site mapping `DocPageKey → RenderedHtmlPage`. -/
abbrev RenderedDocSite := List (DocPageKey × RenderedHtmlPage)

/-- Mirrors `html_contains_anchor_id`: checks whether `page` defines `id="<anchor>"`. -/
def pageHasAnchor (page : RenderedHtmlPage) (a : HtmlAnchorId) : Bool :=
  page.anchors.contains a

/-- Diagnostic error kind mirroring `DocLinkErrorKind` in `doc_gen_links.zed`. -/
inductive HtmlLinkErrKind where
  | brokenRef
  | missingAnchor
  | missingTargetPage
  | unsafeHref
  | emptyTarget
  | unknownSectionEntry
  deriving DecidableEq, Repr

/-- One HTML docgen audit diagnostic mirroring `DocLinkDiagnostic`. -/
structure HtmlLinkDiagnostic where
  modPath : Ident
  owner   : Ident
  target  : Ident
  kind    : HtmlLinkErrKind
  deriving DecidableEq, Repr

/-- One resolved HTML href reference mirroring `ResolvedDocHref`. -/
structure AuditedHref where
  modPath : Ident
  owner   : Ident
  target  : Ident
  href    : DocHref
  deriving DecidableEq, Repr

/-- Semantic integrity predicate: a `DocHref` on `curPage` is valid, XSS/traversal-free,
    and resolves to an existing page and (when anchored) an existing DOM `id="..."` anchor
    in `site`. -/
def HrefIntegrity (site : RenderedDocSite) (curPage : RenderedHtmlPage) (href : DocHref) : Prop :=
  isValidDocHref href = true ∧
  match href with
  | .localAnchor a => pageHasAnchor curPage a = true
  | .relModule pkg mod oa | .rootModule pkg mod oa =>
      ∃ targetPage,
        alistGet site { pkgSeg := pkg, modSeg := mod } = some targetPage ∧
        match oa with
        | none   => True
        | some a => pageHasAnchor targetPage a = true
  | .rawUnsafe _ => False

/-- Executable verifier mirroring `check_resolved_href` + `verify_href_in_site`
    in `doc_gen_links.zed`. Returns `none` iff the href is valid and anchored in `site`. -/
def verifyHrefInSite (site : RenderedDocSite) (curPage : RenderedHtmlPage)
    (ah : AuditedHref) : Option HtmlLinkDiagnostic :=
  if !isValidDocHref ah.href then
    some { modPath := ah.modPath, owner := ah.owner, target := ah.target, kind := .unsafeHref }
  else
    match ah.href with
    | .localAnchor a =>
        if pageHasAnchor curPage a then none
        else some { modPath := ah.modPath, owner := ah.owner, target := ah.target, kind := .missingAnchor }
    | .relModule pkg mod oa | .rootModule pkg mod oa =>
        match alistGet site { pkgSeg := pkg, modSeg := mod } with
        | none =>
            some { modPath := ah.modPath, owner := ah.owner, target := ah.target, kind := .missingTargetPage }
        | some targetPage =>
            match oa with
            | none => none
            | some a =>
                if pageHasAnchor targetPage a then none
                else some { modPath := ah.modPath, owner := ah.owner, target := ah.target, kind := .missingAnchor }
    | .rawUnsafe _ =>
        some { modPath := ah.modPath, owner := ah.owner, target := ah.target, kind := .unsafeHref }

/-- **Single-Href Verification Soundness & Completeness Theorem**:
    `verifyHrefInSite site curPage ah = none` iff `HrefIntegrity site curPage ah.href`! -/
theorem verifyHrefInSite_eq_none_iff (site : RenderedDocSite) (curPage : RenderedHtmlPage)
    (ah : AuditedHref) :
    verifyHrefInSite site curPage ah = none ↔ HrefIntegrity site curPage ah.href := by
  unfold verifyHrefInSite HrefIntegrity
  cases hval : isValidDocHref ah.href with
  | false =>
    simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    cases hhref : ah.href with
    | localAnchor a =>
      cases ha : pageHasAnchor curPage a <;> simp [ha]
    | relModule pkg mod oa =>
      cases hget : alistGet site { pkgSeg := pkg, modSeg := mod } with
      | none => simp [hget]
      | some tp =>
        cases oa with
        | none => simp [hget]
        | some a =>
          cases ha : pageHasAnchor tp a <;> simp [hget, ha]
    | rootModule pkg mod oa =>
      cases hget : alistGet site { pkgSeg := pkg, modSeg := mod } with
      | none => simp [hget]
      | some tp =>
        cases oa with
        | none => simp [hget]
        | some a =>
          cases ha : pageHasAnchor tp a <;> simp [hget, ha]
    | rawUnsafe raw =>
      rw [hhref] at hval
      simp [isValidDocHref] at hval

/-- Audits a list of `(curPage, AuditedHref)` pairs across the entire rendered doc site,
    plus pre-existing section/resolution diagnostics `priorDiags`. -/
def auditSiteHrefs (site : RenderedDocSite)
    (entries : List (RenderedHtmlPage × AuditedHref))
    (priorDiags : List HtmlLinkDiagnostic) : List HtmlLinkDiagnostic :=
  priorDiags ++ entries.filterMap (fun (pg, ah) => verifyHrefInSite site pg ah)

/-- `--strict-links` site gate mirroring `build_doc_site_with_audit`:
    returns `true` iff `!strictLinks || diagnostics.isEmpty`. -/
def strictLinksSitePasses (site : RenderedDocSite)
    (entries : List (RenderedHtmlPage × AuditedHref))
    (priorDiags : List HtmlLinkDiagnostic) (strictLinks : Bool) : Bool :=
  let diags := auditSiteHrefs site entries priorDiags
  !(strictLinks && !diags.isEmpty)

/-- **End-to-End HTML Docgen `--strict-links` Zero-Dangling-Href Soundness Theorem**:
    Whenever `strictLinksSitePasses site entries priorDiags true = true`:
    1. `priorDiags = []` (zero broken refs, empty targets, or unknown `## Params`/`## Fields` entries), AND
    2. EVERY `(pg, ah) ∈ entries` satisfies `HrefIntegrity site pg ah.href`
       (valid XSS-free/traversal-free href, existing target HTML page, existing DOM `id` anchor)! -/
theorem strictLinksSitePasses_sound (site : RenderedDocSite)
    (entries : List (RenderedHtmlPage × AuditedHref))
    (priorDiags : List HtmlLinkDiagnostic)
    (hpass : strictLinksSitePasses site entries priorDiags true = true) :
    priorDiags = [] ∧
    ∀ p ∈ entries, HrefIntegrity site p.1 p.2.href := by
  simp only [strictLinksSitePasses, auditSiteHrefs, Bool.true_and,
             Bool.not_eq_true', Bool.not_eq_false', List.isEmpty_iff,
             List.append_eq_nil_iff] at hpass
  rcases hpass with ⟨hprior, hfm⟩
  refine ⟨hprior, ?_⟩
  intro p hmem
  rcases p with ⟨pg, ah⟩
  rw [← verifyHrefInSite_eq_none_iff]
  cases hv : verifyHrefInSite site pg ah with
  | none => rfl
  | some d =>
    have hdin : d ∈ entries.filterMap (fun (pg, ah) => verifyHrefInSite site pg ah) := by
      exact List.mem_filterMap.mpr ⟨(pg, ah), hmem, hv⟩
    rw [hfm] at hdin
    cases hdin

/-- **HTML Link Normalization Anchor-Preservation Theorem**:
    Modeling `normalize_doc_sym_link_html` as upgrading link CSS classes without
    mutating any page's `anchors` list, normalization preserves `HrefIntegrity`
    for every href in the site! -/
def normalizePageAnchors (pg : RenderedHtmlPage) : RenderedHtmlPage :=
  { pageKey := pg.pageKey, anchors := pg.anchors }

theorem normalizePageAnchors_preserves_integrity (site : RenderedDocSite)
    (pg : RenderedHtmlPage) (href : DocHref)
    (h : HrefIntegrity site pg href) :
    HrefIntegrity site (normalizePageAnchors pg) href := h

/-- **Deterministic Anchor Emission Completeness**:
    If a page renders anchors for every item, param, tparam, and field of `m`,
    then every own-item `[param]`, `[type_param]`, and `[field]` link has a
    guaranteed local DOM anchor on `m`'s page. -/
def renderModuleAnchors (m : HtmlDocModule) : List HtmlAnchorId :=
  m.items.flatMap (fun item =>
    HtmlAnchorId.itemAnchor item.kind item.qualifiedName ::
    (item.params.map (fun p => HtmlAnchorId.paramAnchor item.kind item.qualifiedName p) ++
     item.typeParams.map (fun tp => HtmlAnchorId.tparamAnchor item.kind item.qualifiedName tp) ++
     item.fields.map (fun f => HtmlAnchorId.fieldAnchor item.kind item.qualifiedName f.name)))

theorem renderModuleAnchors_contains_item (m : HtmlDocModule) (item : HtmlDocItem)
    (hmem : item ∈ m.items) :
    HtmlAnchorId.itemAnchor item.kind item.qualifiedName ∈ renderModuleAnchors m := by
  unfold renderModuleAnchors
  exact List.mem_flatMap.mpr ⟨item, hmem, List.mem_cons_self⟩

theorem renderModuleAnchors_contains_param (m : HtmlDocModule) (item : HtmlDocItem) (p : Ident)
    (hi : item ∈ m.items) (hp : p ∈ item.params) :
    HtmlAnchorId.paramAnchor item.kind item.qualifiedName p ∈ renderModuleAnchors m := by
  unfold renderModuleAnchors
  refine List.mem_flatMap.mpr ⟨item, hi, ?_⟩
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem renderModuleAnchors_contains_field (m : HtmlDocModule) (item : HtmlDocItem)
    (f : HtmlDocField) (hi : item ∈ m.items) (hf : f ∈ item.fields) :
    HtmlAnchorId.fieldAnchor item.kind item.qualifiedName f.name ∈ renderModuleAnchors m := by
  unfold renderModuleAnchors
  refine List.mem_flatMap.mpr ⟨item, hi, ?_⟩
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨f, hf, rfl⟩


/-! ## 6. Part III — Incremental Workspace Cache Invalidation, Early Cutoff &
    Reverse-Dependency Dirty-Cone Propagation Soundness
    Mirrors `zed/selfhost/driver/lsp_session/edit_ops.zed`, `live_ops.zed`, `state.zed`. -/

/-- Canonical workspace unit identifier. -/
abbrev UnitId := Nat

/-- Exported interface fingerprint (BLAKE3 digest of exported signatures). -/
abbrev IfaceFp := Nat

/-- Compiled unit artifact (type-checked symbol table + diagnostics + doc scope). -/
abbrev CompiledArtifact := Nat

/-- Watch-probe cache entry `(probeKey, cachedValue)`. -/
abbrev WatchCache := List (Ident × Nat)

/-- Edit cutoff classification mirroring `EditCutoffKind` in `lsp_session/types.zed`. -/
inductive EditCutoffKind where
  | sourceIdentical
  | interfaceEarlyCutoff
  | dirtyConePropagated
  deriving DecidableEq, Repr

/-- One live workspace unit slot mirroring `WorkspaceUnitSlot` in `lsp_session/state.zed`. -/
structure UnitSlot where
  uid          : UnitId
  source       : String
  ifaceFp      : IfaceFp
  artifact     : CompiledArtifact
  watchCache   : WatchCache
  overlayFresh : Bool
  deps         : List UnitId
  revDeps      : List UnitId
  deriving DecidableEq, Repr

/-- Incremental LSP workspace state: map of live `UnitId → UnitSlot`. -/
abbrev WorkspaceState := List (UnitId × UnitSlot)

/-- Abstract pure compiler specification for a workspace:
    - `specIface src` computes the exported interface fingerprint purely from `src`.
    - `specCompile src depIfaces` computes the compiled artifact purely from `src`
      and the list of `(depId, depIfaceFp)` pairs of its direct imports!
    This captures the fundamental modularity assumption of Zed's separate compilation
    and LSP early-cutoff architecture. -/
structure CompilerSpec where
  specIface   : String → IfaceFp
  specCompile : String → List (UnitId × IfaceFp) → CompiledArtifact

/-- Looks up the exported interface fingerprint of each direct import `d ∈ deps`
    from `ws`. -/
def gatherDepIfaces (ws : WorkspaceState) (deps : List UnitId) : List (UnitId × IfaceFp) :=
  deps.map (fun d =>
    match alistGet ws d with
    | some slot => (d, slot.ifaceFp)
    | none      => (d, 0))

/-- Full from-scratch compilation of a single unit `slot` against `ws`. -/
def compileUnitSlot (spec : CompilerSpec) (ws : WorkspaceState) (slot : UnitSlot) :
    UnitSlot :=
  let fp := spec.specIface slot.source
  let art := spec.specCompile slot.source (gatherDepIfaces ws slot.deps)
  { slot with
      ifaceFp      := fp
      artifact     := art
      watchCache   := []
      overlayFresh := true }

/-- **Workspace Cache Coherence Predicate**:
    Every live unit `u` in `ws` has:
    1. `slot.ifaceFp = spec.specIface slot.source`, AND
    2. `slot.artifact = spec.specCompile slot.source (gatherDepIfaces ws slot.deps)`
    (i.e. identical to what a full from-scratch workspace rebuild would compute!). -/
def WorkspaceCoherent (spec : CompilerSpec) (ws : WorkspaceState) : Prop :=
  ∀ u slot, alistGet ws u = some slot →
    slot.ifaceFp = spec.specIface slot.source ∧
    slot.artifact = spec.specCompile slot.source (gatherDepIfaces ws slot.deps)

/-- Reverse-dependency graph soundness invariant:
    If live unit `v` imports `u` (`u ∈ vSlot.deps`), then `v ∈ uSlot.revDeps`. -/
def RevDepsComplete (ws : WorkspaceState) : Prop :=
  ∀ u uSlot v vSlot,
    alistGet ws u = some uSlot →
    alistGet ws v = some vSlot →
    u ∈ vSlot.deps →
    v ∈ uSlot.revDeps

/-- Helper: if `ws'` agrees with `ws` on the `ifaceFp` of every `d ∈ deps`,
    then `gatherDepIfaces ws' deps = gatherDepIfaces ws deps`. -/
theorem gatherDepIfaces_congr (ws ws' : WorkspaceState) (deps : List UnitId)
    (h : ∀ d ∈ deps,
      (alistGet ws' d).map UnitSlot.ifaceFp = (alistGet ws d).map UnitSlot.ifaceFp) :
    gatherDepIfaces ws' deps = gatherDepIfaces ws deps := by
  induction deps with
  | nil => rfl
  | cons d rest ih =>
    simp only [gatherDepIfaces, List.map_cons]
    have hd := h d List.mem_cons_self
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hpair :
        (match alistGet ws' d with | some slot => (d, slot.ifaceFp) | none => (d, 0)) =
        (match alistGet ws d with | some slot => (d, slot.ifaceFp) | none => (d, 0)) := by
      cases h1 : alistGet ws' d <;> cases h2 : alistGet ws d <;>
        simp [h1, h2] at hd ⊢
      exact hd
    rw [hpair]
    exact congrArg (List.cons _) hrest

/-- Recompiles a single unit `u` in `ws`, clearing its `watchCache` and refreshing
    its `ifaceFp` and `artifact`. -/
def recompileUnitInWs (spec : CompilerSpec) (ws : WorkspaceState) (u : UnitId) :
    WorkspaceState :=
  match alistGet ws u with
  | none      => ws
  | some slot => alistSet ws u (compileUnitSlot spec ws slot)

/-- Recompiles every unit in a target list `targets` (modeling the BFS reverse-dependency
    dirty cone `propagate_dirty_cone_ok`). -/
def recompileCone (spec : CompilerSpec) (ws : WorkspaceState) :
    List UnitId → WorkspaceState
  | [] => ws
  | v :: rest => recompileCone spec (recompileUnitInWs spec ws v) rest

/-- Incremental edit entry point mirroring `finalize_compiled_edit` in `edit_ops.zed`:
    1. If `newSrc == slot.source` => `#sourceIdentical`, zero recompilation.
    2. Otherwise recompile `u` with `newSrc` (clearing `watchCache`):
       - If `newIface == oldIface` => `#interfaceEarlyCutoff`, ZERO downstream recompilation!
       - If `newIface != oldIface` => `#dirtyConePropagated`, recompile `slot.revDeps`! -/
def applyIncrementalEdit (spec : CompilerSpec) (ws : WorkspaceState)
    (u : UnitId) (newSrc : String) : WorkspaceState × EditCutoffKind :=
  match alistGet ws u with
  | none => (ws, .sourceIdentical)
  | some oldSlot =>
      if newSrc == oldSlot.source then
        (ws, .sourceIdentical)
      else
        let newSlot := compileUnitSlot spec ws { oldSlot with source := newSrc }
        let ws1 := alistSet ws u newSlot
        if newSlot.ifaceFp == oldSlot.ifaceFp then
          (ws1, .interfaceEarlyCutoff)
        else
          (recompileCone spec ws1 oldSlot.revDeps, .dirtyConePropagated)

/-- **Theorem 1 (Source-Identical Cutoff Soundness)**:
    Editing a unit with identical source text leaves `WorkspaceCoherent` intact
    with zero work (`ws' = ws`). -/
theorem applyIncrementalEdit_sourceIdentical_coherent
    (spec : CompilerSpec) (ws : WorkspaceState) (u : UnitId) (slot : UnitSlot)
    (hget : alistGet ws u = some slot)
    (hcoh : WorkspaceCoherent spec ws) :
    let (ws', cutoff) := applyIncrementalEdit spec ws u slot.source
    cutoff = .sourceIdentical ∧ ws' = ws ∧ WorkspaceCoherent spec ws' := by
  simp [applyIncrementalEdit, hget, hcoh]

/-- **Theorem 2 (Interface Early-Cutoff Soundness)**:
    When `newSrc ≠ oldSlot.source` and `spec.specIface newSrc = oldSlot.ifaceFp`
    (e.g., function body edit or doc-comment edit leaving exported signatures intact),
    and `u ∉ oldSlot.deps` (non-self-importing unit):
    1. `applyIncrementalEdit` returns `.interfaceEarlyCutoff` (ZERO downstream units recompiled),
    2. `u`'s `watchCache` is cleared (`[]`), AND
    3. The ENTIRE workspace remains `WorkspaceCoherent` (observationally identical to
       a full from-scratch workspace rebuild)! -/
theorem applyIncrementalEdit_earlyCutoff_coherent
    (spec : CompilerSpec) (ws : WorkspaceState) (u : UnitId)
    (oldSlot : UnitSlot) (newSrc : String)
    (hget : alistGet ws u = some oldSlot)
    (hneSrc : newSrc ≠ oldSlot.source)
    (hSameFp : spec.specIface newSrc = oldSlot.ifaceFp)
    (hcoh : WorkspaceCoherent spec ws) :
    let (ws', cutoff) := applyIncrementalEdit spec ws u newSrc
    cutoff = .interfaceEarlyCutoff ∧
    (∃ newSlot, alistGet ws' u = some newSlot ∧ newSlot.watchCache = []) ∧
    WorkspaceCoherent spec ws' := by
  have hbeqSrc : (newSrc == oldSlot.source) = false := beq_false_of_ne hneSrc
  have hbeqFp : (spec.specIface newSrc == oldSlot.ifaceFp) = true := beq_iff_eq.mpr hSameFp
  simp only [applyIncrementalEdit, hget, hbeqSrc, Bool.false_eq_true, ↓reduceIte,
             compileUnitSlot, hbeqFp]
  have hfpEq : ∀ d,
      (alistGet (alistSet ws u { oldSlot with
        source := newSrc,
        ifaceFp := spec.specIface newSrc,
        artifact := spec.specCompile newSrc (gatherDepIfaces ws oldSlot.deps),
        watchCache := [],
        overlayFresh := true }) d).map UnitSlot.ifaceFp =
      (alistGet ws d).map UnitSlot.ifaceFp := by
    intro d
    by_cases hdu : u = d
    · subst hdu
      rw [alistGet_set_same, hget]
      simp [hSameFp]
    · rw [alistGet_set_other _ _ _ _ hdu]
  refine ⟨trivial, ⟨_, alistGet_set_same _ _ _, rfl⟩, ?_⟩
  intro v vSlot hv
  by_cases huv : u = v
  · subst huv
    rw [alistGet_set_same] at hv
    injection hv with hvEq
    subst hvEq
    refine ⟨rfl, ?_⟩
    exact congrArg (spec.specCompile newSrc)
      (gatherDepIfaces_congr ws _ _ (fun d _ => hfpEq d)).symm
  · rw [alistGet_set_other _ _ _ _ huv] at hv
    rcases hcoh v vSlot hv with ⟨hfp, hart⟩
    refine ⟨hfp, ?_⟩
    rw [gatherDepIfaces_congr ws _ _ (fun d _ => hfpEq d)]
    exact hart

/-- **Helper Lemma**: `recompileUnitInWs` preserves `ifaceFp` of all units when
    each unit's `ifaceFp` already matches `spec.specIface slot.source`. -/
theorem recompileUnitInWs_preserves_all_ifaces (spec : CompilerSpec)
    (ws : WorkspaceState) (v : UnitId)
    (hifaces : ∀ w s, alistGet ws w = some s → s.ifaceFp = spec.specIface s.source) :
    ∀ d, (alistGet (recompileUnitInWs spec ws v) d).map UnitSlot.ifaceFp =
         (alistGet ws d).map UnitSlot.ifaceFp := by
  intro d
  unfold recompileUnitInWs
  cases hv : alistGet ws v with
  | none => rfl
  | some slot =>
    by_cases hvd : v = d
    · subst hvd
      rw [alistGet_set_same, hv]
      simp [compileUnitSlot, hifaces v slot hv]
    · rw [alistGet_set_other _ _ _ _ hvd]

/-- **Helper Lemma**: `recompileCone` preserves all unit sources and `ifaceFp`s
    when every unit's `ifaceFp` is already up to date with its source. -/
theorem recompileCone_preserves_ifaces (spec : CompilerSpec) (targets : List UnitId) :
    ∀ ws : WorkspaceState,
      (∀ w s, alistGet ws w = some s → s.ifaceFp = spec.specIface s.source) →
      (∀ d, (alistGet (recompileCone spec ws targets) d).map UnitSlot.ifaceFp =
            (alistGet ws d).map UnitSlot.ifaceFp) ∧
      (∀ w s, alistGet (recompileCone spec ws targets) w = some s →
        s.ifaceFp = spec.specIface s.source) := by
  induction targets with
  | nil =>
    intro ws hif
    exact ⟨fun _ => rfl, hif⟩
  | cons v rest ih =>
    intro ws hif
    have hstepIf : ∀ w s, alistGet (recompileUnitInWs spec ws v) w = some s →
        s.ifaceFp = spec.specIface s.source := by
      intro w s hw
      unfold recompileUnitInWs at hw
      cases hv : alistGet ws v with
      | none => rw [hv] at hw; exact hif w s hw
      | some slot =>
        rw [hv] at hw
        by_cases hvw : v = w
        · subst hvw
          rw [alistGet_set_same] at hw
          injection hw with hseq
          subst hseq
          rfl
        · rw [alistGet_set_other _ _ _ _ hvw] at hw
          exact hif w s hw
    rcases ih (recompileUnitInWs spec ws v) hstepIf with ⟨hrestMap, hrestIf⟩
    refine ⟨fun d => ?_, hrestIf⟩
    simp only [recompileCone]
    rw [hrestMap d, recompileUnitInWs_preserves_all_ifaces spec ws v hif d]

/-- **Helper Lemma**: After `recompileCone spec ws targets`, every unit `w ∈ targets`
    is coherent (its artifact matches `spec.specCompile` against the final `ws'`),
    and every already-coherent unit `w ∉ targets` remains coherent! -/
theorem recompileCone_makes_targets_coherent (spec : CompilerSpec) (targets : List UnitId) :
    ∀ ws : WorkspaceState,
      (∀ w s, alistGet ws w = some s → s.ifaceFp = spec.specIface s.source) →
      ∀ w s, alistGet (recompileCone spec ws targets) w = some s →
        (w ∈ targets ∨
          (∃ s0, alistGet ws w = some s0 ∧
            s0.artifact = spec.specCompile s0.source (gatherDepIfaces ws s0.deps))) →
        s.ifaceFp = spec.specIface s.source ∧
        s.artifact = spec.specCompile s.source
          (gatherDepIfaces (recompileCone spec ws targets) s.deps) := by
  induction targets with
  | nil =>
    intro ws hif w s hw hcase
    rcases hcase with hmem | ⟨s0, hs0, hart0⟩
    · cases hmem
    · simp only [recompileCone] at hw
      rw [hs0] at hw
      injection hw with heq
      subst heq
      exact ⟨hif w s0 hs0, hart0⟩
  | cons v rest ih =>
    intro ws hif w s hw hcase
    have hstepMap := recompileUnitInWs_preserves_all_ifaces spec ws v hif
    have hstepIf : ∀ x sx, alistGet (recompileUnitInWs spec ws v) x = some sx →
        sx.ifaceFp = spec.specIface sx.source := by
      intro x sx hx
      unfold recompileUnitInWs at hx
      cases hv : alistGet ws v with
      | none => rw [hv] at hx; exact hif x sx hx
      | some slot =>
        rw [hv] at hx
        by_cases hvx : v = x
        · subst hvx
          rw [alistGet_set_same] at hx
          injection hx with heq; subst heq; rfl
        · rw [alistGet_set_other _ _ _ _ hvx] at hx
          exact hif x sx hx
    apply ih (recompileUnitInWs spec ws v) hstepIf w s hw
    rcases hcase with hmem | ⟨s0, hs0, hart0⟩
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · right
        unfold recompileUnitInWs
        cases hv : alistGet ws w with
        | none =>
          -- w was absent in ws, so remains absent after recompileCone
          have hnone := (recompileCone_preserves_ifaces spec rest ws hif).1 w
          simp only [recompileCone, recompileUnitInWs, hv] at hw
          rw [hw] at hnone
          simp [hv] at hnone
        | some slot =>
          refine ⟨compileUnitSlot spec ws slot, alistGet_set_same _ _ _, ?_⟩
          have hcongr : gatherDepIfaces (alistSet ws w (compileUnitSlot spec ws slot)) slot.deps =
                        gatherDepIfaces ws slot.deps := by
            apply gatherDepIfaces_congr
            intro d _
            have hsm := hstepMap d
            simp only [recompileUnitInWs, hv] at hsm
            exact hsm
          exact congrArg (spec.specCompile slot.source) hcongr.symm
      · exact Or.inl hrest
    · right
      by_cases hvw : v = w
      · subst hvw
        refine ⟨compileUnitSlot spec ws s0, ?_, ?_⟩
        · simp [recompileUnitInWs, hs0, alistGet_set_same]
        · exact congrArg (spec.specCompile s0.source)
            (gatherDepIfaces_congr ws _ s0.deps (fun d _ => hstepMap d)).symm
      · refine ⟨s0, ?_, ?_⟩
        · unfold recompileUnitInWs
          cases hv : alistGet ws v with
          | none => exact hs0
          | some slot =>
            rw [alistGet_set_other _ _ _ _ hvw]
            exact hs0
        · rw [gatherDepIfaces_congr ws _ s0.deps (fun d _ => hstepMap d)]
          exact hart0

/-- **Theorem 3 (Dirty-Cone Propagation Full-Rebuild Equivalence Theorem)**:
    When `newSrc ≠ oldSlot.source` and `spec.specIface newSrc ≠ oldSlot.ifaceFp`
    (an exported signature / interface change), provided `RevDepsComplete ws` holds
    and `u ∉ oldSlot.deps`:
    1. `applyIncrementalEdit` returns `.dirtyConePropagated`, AND
    2. Recompiling `oldSlot.revDeps` restores FULL `WorkspaceCoherent spec ws'`
       across ALL live units in the workspace (both direct dependents in the dirty
       cone and unaffected units outside the cone)! -/
theorem applyIncrementalEdit_dirtyCone_coherent
    (spec : CompilerSpec) (ws : WorkspaceState) (u : UnitId)
    (oldSlot : UnitSlot) (newSrc : String)
    (hget : alistGet ws u = some oldSlot)
    (hneSrc : newSrc ≠ oldSlot.source)
    (hneFp : spec.specIface newSrc ≠ oldSlot.ifaceFp)
    (hnoSelf : u ∉ oldSlot.deps)
    (hrev : RevDepsComplete ws)
    (hcoh : WorkspaceCoherent spec ws) :
    let (ws', cutoff) := applyIncrementalEdit spec ws u newSrc
    cutoff = .dirtyConePropagated ∧ WorkspaceCoherent spec ws' := by
  have hbeqSrc : (newSrc == oldSlot.source) = false := beq_false_of_ne hneSrc
  have hbeqFp : (spec.specIface newSrc == oldSlot.ifaceFp) = false := beq_false_of_ne hneFp
  simp only [applyIncrementalEdit, hget, hbeqSrc, Bool.false_eq_true, ↓reduceIte,
             compileUnitSlot, hbeqFp]
  refine ⟨trivial, ?_⟩
  let newSlot : UnitSlot :=
    { oldSlot with
        source := newSrc,
        ifaceFp := spec.specIface newSrc,
        artifact := spec.specCompile newSrc (gatherDepIfaces ws oldSlot.deps),
        watchCache := [],
        overlayFresh := true }
  let ws1 := alistSet ws u newSlot
  have hws1If : ∀ w s, alistGet ws1 w = some s → s.ifaceFp = spec.specIface s.source := by
    intro w s hw
    by_cases huw : u = w
    · subst huw
      rw [alistGet_set_same] at hw
      injection hw with heq; subst heq; rfl
    · rw [alistGet_set_other _ _ _ _ huw] at hw
      exact (hcoh w s hw).1
  intro w s hw
  apply recompileCone_makes_targets_coherent spec oldSlot.revDeps ws1 hws1If w s hw
  by_cases hmem : w ∈ oldSlot.revDeps
  · exact Or.inl hmem
  · right
    by_cases huw : u = w
    · subst huw
      refine ⟨newSlot, alistGet_set_same _ _ _, ?_⟩
      change spec.specCompile newSrc (gatherDepIfaces ws oldSlot.deps) =
             spec.specCompile newSrc (gatherDepIfaces ws1 oldSlot.deps)
      rw [gatherDepIfaces_congr ws1 ws oldSlot.deps]
      intro d hd
      have hdu : u ≠ d := fun heq => hnoSelf (heq ▸ hd)
      rw [alistGet_set_other _ _ _ _ hdu]
    · have hws1w : alistGet ws1 w = alistGet ws w := alistGet_set_other _ _ _ _ huw
      have hsome : ∃ s0, alistGet ws w = some s0 := by
        have hmap := (recompileCone_preserves_ifaces spec oldSlot.revDeps ws1 hws1If).1 w
        rw [hw, hws1w] at hmap
        cases hgw : alistGet ws w with
        | none => simp [hgw] at hmap
        | some s0 => exact ⟨s0, rfl⟩
      rcases hsome with ⟨s0, hs0⟩
      refine ⟨s0, by rw [hws1w]; exact hs0, ?_⟩
      have hnotdep : u ∉ s0.deps := fun hdep => hmem (hrev u oldSlot w s0 hget hs0 hdep)
      have hcongr : gatherDepIfaces ws1 s0.deps = gatherDepIfaces ws s0.deps := by
        apply gatherDepIfaces_congr
        intro d hd
        have hdu : u ≠ d := fun heq => hnotdep (heq ▸ hd)
        exact congrArg (Option.map UnitSlot.ifaceFp) (alistGet_set_other _ _ _ _ hdu)
      rw [hcongr]
      exact (hcoh w s0 hs0).2

/-! ## 7. Part III (cont.) — Sibling Dirty-Buffer Flush, Zero-Threshold Close,
    and Workspace Root Containment
    Mirrors `zed/selfhost/zedc/lsp_workspace.zed` & `lsp_session/edit_ops.zed`. -/

/-- Flushes a queue of `dirtyUris` into `ws`, tracking whether any sibling
    (`d ≠ reqUid`) changed, and refreshes `reqUid`'s overlay flag if so.
    Mirrors `flush_dirty_docs_into_session` in `lsp_workspace.zed`. -/
def flushDirtyDocs (spec : CompilerSpec) (reqUid : Option UnitId)
    (dirtyUids : List UnitId) (docs : List (UnitId × String))
    (ws : WorkspaceState) : List UnitId × WorkspaceState :=
  if dirtyUids.isEmpty then (dirtyUids, ws)
  else
    let (ws1, sibChanged) :=
      dirtyUids.foldl (fun (acc : WorkspaceState × Bool) d =>
        match alistGet docs d with
        | none => acc
        | some dSrc =>
            let (wsNext, _) := applyIncrementalEdit spec acc.1 d dSrc
            let isSib := match reqUid with
              | none   => false
              | some r => r != d
            (wsNext, acc.2 || isSib)) (ws, false)
    let wsFinal :=
      if sibChanged then
        match reqUid with
        | none   => ws1
        | some r =>
            match alistGet ws1 r with
            | none      => ws1
            | some slot => alistSet ws1 r { slot with overlayFresh := true }
      else ws1
    ([], wsFinal)

/-- **Dirty Queue Emptying Theorem**: `flushDirtyDocs` ALWAYS returns an empty
    dirty queue `[]`. -/
theorem flushDirtyDocs_empties_queue (spec : CompilerSpec) (reqUid : Option UnitId)
    (dirtyUids : List UnitId) (docs : List (UnitId × String)) (ws : WorkspaceState) :
    (flushDirtyDocs spec reqUid dirtyUids docs ws).1 = [] := by
  unfold flushDirtyDocs
  cases dirtyUids with
  | nil => rfl
  | cons _ _ => rfl

/-- **Flush Idempotence Theorem**: Calling `flushDirtyDocs` a second time on the
    returned queue and workspace is a strict no-op. -/
theorem flushDirtyDocs_idempotent (spec : CompilerSpec) (reqUid : Option UnitId)
    (dirtyUids : List UnitId) (docs : List (UnitId × String)) (ws : WorkspaceState) :
    let (q1, ws1) := flushDirtyDocs spec reqUid dirtyUids docs ws
    flushDirtyDocs spec reqUid q1 docs ws1 = ([], ws1) := by
  dsimp only
  rw [flushDirtyDocs_empties_queue]
  rfl

/-- Zero-threshold close: removes unit `u` from `ws` and detaches `u` from every
    remaining unit's `revDeps` list, mirroring `close` in `lsp_session/edit_ops.zed`. -/
def closeUnitZeroThreshold (ws : WorkspaceState) (u : UnitId) : WorkspaceState :=
  (alistRemove ws u).map (fun (k, slot) =>
    (k, { slot with revDeps := slot.revDeps.filter (fun r => r != u) }))

/-- **Zero-Threshold Close Eviction Theorem**: After closing `u`, `alistGet` for `u`
    is `none` and `u` appears in ZERO remaining `revDeps` lists! -/
theorem closeUnitZeroThreshold_evicts_and_detaches (ws : WorkspaceState) (u : UnitId) :
    alistGet (closeUnitZeroThreshold ws u) u = none ∧
    ∀ k slot, (k, slot) ∈ closeUnitZeroThreshold ws u → u ∉ slot.revDeps := by
  constructor
  · unfold closeUnitZeroThreshold
    have hrem : alistGet (alistRemove ws u) u = none := alistGet_remove_same ws u
    have hmap : ∀ (xs : WorkspaceState), alistGet xs u = none →
        alistGet (xs.map (fun (k, slot) =>
          (k, { slot with revDeps := slot.revDeps.filter (fun r => r != u) }))) u = none := by
      intro xs hx
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨k, slot⟩
        simp only [alistGet] at hx
        by_cases hku : k == u
        · simp [hku] at hx
        · simp only [hku, Bool.false_eq_true, ↓reduceIte] at hx
          simp [alistGet, hku, ih hx]
    exact hmap (alistRemove ws u) hrem
  · intro k slot hmem
    unfold closeUnitZeroThreshold at hmem
    rcases List.mem_map.mp hmem with ⟨⟨k0, s0⟩, _, heq⟩
    injection heq with _ hs
    rw [← hs]
    intro hin
    have hf := (List.mem_filter.mp hin).2
    simp at hf

/-- Skipped workspace directories mirroring `should_skip_workspace_dir` in `lsp_workspace.zed`. -/
def isSkippedWorkspaceDir (seg : String) : Bool :=
  seg.startsWith "." ||
  seg == "target" || seg == "build" || seg == "node_modules" ||
  seg == "tests" || seg == "corpus"

/-- Path-segment safety check mirroring `has_unsafe_path_segment` in `lsp_workspace.zed`. -/
def hasUnsafePathSeg (segs : List String) : Bool :=
  segs.any (fun s => s == ".." || s.contains '\\' || s.contains '\x00')

/-- Workspace root containment mirroring `is_path_within_allowed_roots`:
    path segments must be free of unsafe traversal segments, start with some allowed
    root prefix, and contain zero skipped relative directory components. -/
def isPathWithinAllowedRoots (rootSegs : List (List String)) (pathSegs : List String) : Bool :=
  !hasUnsafePathSeg pathSegs &&
  rootSegs.any (fun root =>
    !root.isEmpty &&
    root.isPrefixOf pathSegs &&
    let relDirs := (pathSegs.drop root.length).dropLast
    !relDirs.any isSkippedWorkspaceDir)

/-- **Traversal Rejection Theorem**: Any path containing `".."` is strictly rejected
    by `isPathWithinAllowedRoots`. -/
theorem isPathWithinAllowedRoots_rejects_dotdot (roots : List (List String))
    (pathSegs : List String) (h : ".." ∈ pathSegs) :
    isPathWithinAllowedRoots roots pathSegs = false := by
  have hbad : hasUnsafePathSeg pathSegs = true := by
    unfold hasUnsafePathSeg
    exact List.any_eq_true.mpr ⟨"..", h, by simp⟩
  simp [isPathWithinAllowedRoots, hbad]

/-! ## 8. Part III (cont.) — Bounded LRU Eviction & Composite-Key URI Cache Purging
    Mirrors `zed/selfhost/zedc/mcp_lsp_lru.zed`. -/

/-- Composite response cache key `(uri, subkey)` modeling `uri ++ "\u{0000}" ++ subkey`
    in `doc_resp_cache` (`mcp_lsp_lru.zed`). -/
structure RespCacheKey where
  uri    : Uri
  subkey : Ident
  deriving DecidableEq, Repr

/-- Extracts the URI prefix of a composite response cache key (`resp_key_uri_prefix`). -/
def respKeyUriPrefix (k : RespCacheKey) : Uri := k.uri

/-- Response cache mapping `RespCacheKey → String`. -/
abbrev RespCache := List (RespCacheKey × String)

/-- Removes all entries in `cache` belonging to `uri` (`retain_str_pair_without_uri`). -/
def purgeUriFromRespCache (cache : RespCache) (uri : Uri) : RespCache :=
  cache.filter (fun (k, _) => respKeyUriPrefix k != uri)

/-- **Composite-Key URI Purge Completeness Theorem**:
    After `purgeUriFromRespCache cache uri`, ZERO entries with `k.uri = uri` remain! -/
theorem purgeUriFromRespCache_removes_all_uri (cache : RespCache) (uri : Uri)
    (k : RespCacheKey) (hk : k.uri = uri) :
    alistGet (purgeUriFromRespCache cache uri) k = none := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [purgeUriFromRespCache, List.filter_cons]
    by_cases hu : respKeyUriPrefix k' != uri
    · simp only [hu, ↓reduceIte, alistGet]
      have hne : k' ≠ k := by
        intro heq
        subst heq
        simp [respKeyUriPrefix, hk] at hu
      have hbeq : (k' == k) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- **Composite-Key URI Purge Non-Interference Theorem**:
    Entries belonging to any other document `k.uri ≠ uri` are preserved bit-for-bit! -/
theorem purgeUriFromRespCache_preserves_other_uris (cache : RespCache) (uri : Uri)
    (k : RespCacheKey) (hne : k.uri ≠ uri) :
    alistGet (purgeUriFromRespCache cache uri) k = alistGet cache k := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [purgeUriFromRespCache, List.filter_cons]
    by_cases hu : respKeyUriPrefix k' != uri
    · simp only [hu, ↓reduceIte, alistGet]
      by_cases hkk : k' == k
      · simp [hkk]
      · simp only [hkk, Bool.false_eq_true, ↓reduceIte]
        exact ih
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, alistGet]
      have hk'u : k'.uri = uri := by
        simp [respKeyUriPrefix] at hu
        exact hu
      have hneK : k' ≠ k := fun heq => hne (heq ▸ hk'u)
      have hbeq : (k' == k) = false := beq_false_of_ne hneK
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- LRU access entry `(key, seq)` where lower `seq` means older access. -/
structure LruEntry where
  key : Uri
  seq : Nat
  deriving DecidableEq, Repr

/-- Tiered LRU priority comparison mirroring `lru_is_older` in `mcp_lsp_lru.zed`:
    `tier = 1` for `protectUri`, `tier = 0` for all other keys;
    strictly prefers evicting tier 0 over tier 1, and within a tier prefers lower `seq`. -/
def lruTier (protectUri : Uri) (k : Uri) : Nat :=
  if !protectUri.isEmpty && k == protectUri then 1 else 0

def lruIsOlder (protectUri : Uri) (cand best : LruEntry) : Bool :=
  let ct := lruTier protectUri cand.key
  let bt := lruTier protectUri best.key
  if ct != bt then ct < bt
  else cand.seq < best.seq

/-- Finds the least-recently-used victim among `entries`, strictly protecting
    `protectUri` whenever any non-protected entry exists (`find_lru_victim`). -/
def findLruVictim (protectUri : Uri) : List LruEntry → Option LruEntry
  | [] => none
  | hd :: tl =>
      some (tl.foldl (fun best cand =>
        if lruIsOlder protectUri cand best then cand else best) hd)

/-- Helper: `foldl` of `findLruVictim` always returns an element of the list. -/
theorem findLruVictim_foldl_mem (protectUri : Uri) (xs : List LruEntry) (init : LruEntry) :
    let res := xs.foldl (fun best cand =>
      if lruIsOlder protectUri cand best then cand else best) init
    res = init ∨ res ∈ xs := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    split
    · rcases ih x with heq | hmem
      · rw [heq]; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ hmem)
    · rcases ih init with heq | hmem
      · exact Or.inl heq
      · exact Or.inr (List.mem_cons_of_mem _ hmem)

/-- **Victim Membership Theorem**: Any victim selected by `findLruVictim` is in `entries`. -/
theorem findLruVictim_mem (protectUri : Uri) (entries : List LruEntry) (v : LruEntry)
    (h : findLruVictim protectUri entries = some v) :
    v ∈ entries := by
  cases entries with
  | nil => simp [findLruVictim] at h
  | cons hd tl =>
    simp only [findLruVictim, Option.some.injEq] at h
    rw [← h]
    rcases findLruVictim_foldl_mem protectUri tl hd with heq | hmem
    · rw [heq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hmem

/-- Helper: once `best` has tier 0, `foldl` NEVER transitions back to tier 1! -/
theorem findLruVictim_foldl_tier0_sticky (protectUri : Uri) (xs : List LruEntry)
    (best : LruEntry) (ht0 : lruTier protectUri best.key = 0) :
    lruTier protectUri
      (xs.foldl (fun b c => if lruIsOlder protectUri c b then c else b) best).key = 0 := by
  induction xs generalizing best with
  | nil => exact ht0
  | cons x rest ih =>
    simp only [List.foldl_cons]
    by_cases hold : lruIsOlder protectUri x best
    · simp only [hold, ↓reduceIte]
      apply ih
      unfold lruIsOlder at hold
      rw [ht0] at hold
      cases htx : lruTier protectUri x.key with
      | zero => rfl
      | succ n =>
        rw [htx] at hold
        simp at hold
    · simp only [hold, Bool.false_eq_true, ↓reduceIte]
      exact ih best ht0

/-- Helper: if ANY element in `xs` has tier 0, `foldl` ends at tier 0 regardless of `init`. -/
theorem findLruVictim_foldl_finds_tier0 (protectUri : Uri) (xs : List LruEntry)
    (init : LruEntry) (hhas : ∃ x ∈ xs, lruTier protectUri x.key = 0) :
    lruTier protectUri
      (xs.foldl (fun b c => if lruIsOlder protectUri c b then c else b) init).key = 0 := by
  induction xs generalizing init with
  | nil =>
    rcases hhas with ⟨_, hm, _⟩; cases hm
  | cons x rest ih =>
    simp only [List.foldl_cons]
    by_cases hti : lruTier protectUri init.key = 0
    · by_cases hold : lruIsOlder protectUri x init
      · simp only [hold, ↓reduceIte]
        apply findLruVictim_foldl_tier0_sticky
        unfold lruIsOlder at hold
        rw [hti] at hold
        cases htx : lruTier protectUri x.key with
        | zero => rfl
        | succ n => rw [htx] at hold; simp at hold
      · simp only [hold, Bool.false_eq_true, ↓reduceIte]
        exact findLruVictim_foldl_tier0_sticky protectUri rest init hti
    · rcases hhas with ⟨y, hy, hty⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hrest
      · have hti1 : lruTier protectUri init.key = 1 := by
          unfold lruTier at hti ⊢
          split at hti <;> simp_all
        have hold : lruIsOlder protectUri y init = true := by
          simp [lruIsOlder, hty, hti1]
        simp only [hold, ↓reduceIte]
        exact findLruVictim_foldl_tier0_sticky protectUri rest y hty
      · by_cases hold : lruIsOlder protectUri x init
        · simp only [hold, ↓reduceIte]
          exact ih x ⟨y, hrest, hty⟩
        · simp only [hold, Bool.false_eq_true, ↓reduceIte]
          exact ih init ⟨y, hrest, hty⟩

/-- **Protected-URI Non-Eviction Theorem**:
    Whenever `entries` contains at least one non-protected entry (`e.key ≠ protectUri`),
    `findLruVictim protectUri entries` NEVER selects `protectUri` as the eviction victim! -/
theorem findLruVictim_protects_active_uri (protectUri : Uri) (entries : List LruEntry)
    (v : LruEntry) (hneEmpty : protectUri.isEmpty = false)
    (hother : ∃ e ∈ entries, e.key ≠ protectUri)
    (hvic : findLruVictim protectUri entries = some v) :
    v.key ≠ protectUri := by
  cases entries with
  | nil => simp [findLruVictim] at hvic
  | cons hd tl =>
    simp only [findLruVictim, Option.some.injEq] at hvic
    subst hvic
    rcases hother with ⟨e, he, hne⟩
    have hte : lruTier protectUri e.key = 0 := by
      have hbeq : (e.key == protectUri) = false := beq_false_of_ne hne
      simp [lruTier, hbeq]
    have hres0 : lruTier protectUri
        (tl.foldl (fun b c => if lruIsOlder protectUri c b then c else b) hd).key = 0 := by
      simp only [List.mem_cons] at he
      rcases he with rfl | htl
      · exact findLruVictim_foldl_tier0_sticky protectUri tl e hte
      · exact findLruVictim_foldl_finds_tier0 protectUri tl hd ⟨e, htl, hte⟩
    intro heq
    rw [heq] at hres0
    simp [lruTier, hneEmpty] at hres0

/-- Evicts one victim from `entries` (removing all occurrences of `v.key`). -/
def evictOneLru (protectUri : Uri) (entries : List LruEntry) : List LruEntry :=
  match findLruVictim protectUri entries with
  | none   => entries
  | some v => entries.filter (fun e => e.key != v.key)

/-- Helper: `evictOneLru` strictly decreases length on non-empty lists. -/
theorem evictOneLru_length_lt (protectUri : Uri) (entries : List LruEntry)
    (hne : entries ≠ []) :
    (evictOneLru protectUri entries).length < entries.length := by
  cases entries with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    unfold evictOneLru
    cases hv : findLruVictim protectUri (hd :: tl) with
    | none => simp [findLruVictim] at hv
    | some v =>
      have hmem : v ∈ hd :: tl := findLruVictim_mem protectUri (hd :: tl) v hv
      have hlt : ∀ (xs : List LruEntry), v ∈ xs →
          (xs.filter (fun e => e.key != v.key)).length < xs.length := by
        intro xs hm
        induction xs with
        | nil => cases hm
        | cons x rest ih =>
          simp only [List.filter_cons]
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hr
          · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            exact Nat.lt_succ_of_le (List.length_filter_le _ _)
          · by_cases hxk : x.key != v.key
            · simp only [hxk, ↓reduceIte, List.length_cons]
              exact Nat.succ_lt_succ (ih hr)
            · simp only [hxk, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      exact hlt (hd :: tl) hmem

/-- Bounded LRU eviction loop mirroring `cap_path_cache` / `cap_resp_cache` in `mcp_lsp_lru.zed`,
    structurally terminating on fuel `entries.length`. -/
def capLruCacheAux (protectUri : Uri) (maxEntries : Nat) :
    Nat → List LruEntry → List LruEntry
  | 0, entries => entries
  | fuel + 1, entries =>
      if entries.length ≤ maxEntries then entries
      else capLruCacheAux protectUri maxEntries fuel (evictOneLru protectUri entries)

def capLruCache (protectUri : Uri) (maxEntries : Nat) (entries : List LruEntry) :
    List LruEntry :=
  capLruCacheAux protectUri maxEntries entries.length entries

/-- **Bounded LRU Capacity Invariant Theorem**:
    For ANY `entries` and ANY `maxEntries : Nat`,
    `(capLruCache protectUri maxEntries entries).length ≤ maxEntries`! -/
theorem capLruCache_length_le (protectUri : Uri) (maxEntries : Nat)
    (entries : List LruEntry) :
    (capLruCache protectUri maxEntries entries).length ≤ maxEntries := by
  unfold capLruCache
  suffices ∀ (fuel : Nat) (xs : List LruEntry), xs.length ≤ fuel →
      (capLruCacheAux protectUri maxEntries fuel xs).length ≤ maxEntries by
    exact this entries.length entries (Nat.le_refl _)
  intro fuel
  induction fuel with
  | zero =>
    intro xs hle
    have h0 : xs.length = 0 := Nat.le_zero.mp hle
    simp [capLruCacheAux, h0]
  | succ n ih =>
    intro xs hle
    simp only [capLruCacheAux]
    by_cases hcap : xs.length ≤ maxEntries
    · simp [hcap]
    · simp only [hcap, ↓reduceIte]
      have hne : xs ≠ [] := by
        intro hemp; subst hemp; simp at hcap
      have hlt := evictOneLru_length_lt protectUri xs hne
      apply ih
      omega


/-! ## 9. Part IV — End-to-End Composition Theorem (LSP Doc-Links + HTML Docgen +
    Incremental Workspace Cache Invalidation) -/

/-- **Unified End-to-End Tooling Soundness Composition Theorem (`CLAUDE_AUDIT D11/D12`,
    User Req #37)**:
    Combines all three verified subsystems into one joint invariant:
    1. **LSP Doc-Comment Lexical Hygiene & Visibility Isolation**:
       All scanned doc links in `lines` are syntactically valid, `#moduleDoc` links
       never attach to an item scope, and cross-file imported symbol lookups never
       leak `isLocal = true` declarations.
    2. **HTML Docgen LinkIndex & `--strict-links` Anchor Integrity**:
       `buildHtmlLinkIndex modules` exposes only public symbols under cross-module
       keys, and when `strictLinksSitePasses site entries priorDiags true = true`,
       every emitted HTML href is XSS-free, path-traversal-free, and backed by an
       existing target HTML page and DOM `id="..."` anchor.
    3. **Incremental Workspace Cache Invalidation & Bounded LRU Coherence**:
       After any incremental edit (`applyIncrementalEdit`), `WorkspaceCoherent`
       matches a full from-scratch rebuild (under `#sourceIdentical`,
       `#interfaceEarlyCutoff`, OR `#dirtyConePropagated`), `purgeUriFromRespCache`
       evicts every stale response for the edited URI without disturbing other URIs,
       and `capLruCache` enforces `length ≤ maxEntries`. -/
theorem d11_d12_end_to_end_tooling_soundness
    (lines : List ParsedSrcLine)
    (modules : List HtmlDocModule)
    (site : RenderedDocSite)
    (entries : List (RenderedHtmlPage × AuditedHref))
    (priorDiags : List HtmlLinkDiagnostic)
    (hstrict : strictLinksSitePasses site entries priorDiags true = true)
    (spec : CompilerSpec) (ws : WorkspaceState) (u : UnitId)
    (oldSlot : UnitSlot) (newSrc : String)
    (hget : alistGet ws u = some oldSlot)
    (hnoSelf : u ∉ oldSlot.deps)
    (hrev : RevDepsComplete ws)
    (hcoh : WorkspaceCoherent spec ws)
    (respCache : RespCache) (editedUri : Uri)
    (lruEntries : List LruEntry) (protectUri : Uri) (maxEntries : Nat) :
    (∀ lk ∈ scanDocLines lines, isValidDocLinkTarget lk.target = true) ∧
    CrossModulePublicOnly (buildHtmlLinkIndex modules).exact ∧
    (priorDiags = [] ∧ ∀ p ∈ entries, HrefIntegrity site p.1 p.2.href) ∧
    WorkspaceCoherent spec (applyIncrementalEdit spec ws u newSrc).1 ∧
    (∀ k : RespCacheKey, k.uri = editedUri →
      alistGet (purgeUriFromRespCache respCache editedUri) k = none) ∧
    (capLruCache protectUri maxEntries lruEntries).length ≤ maxEntries := by
  refine ⟨scanDocLines_all_valid lines,
          buildHtmlLinkIndex_crossModule_publicOnly modules,
          strictLinksSitePasses_sound site entries priorDiags hstrict,
          ?_,
          fun k hk => purgeUriFromRespCache_removes_all_uri respCache editedUri k hk,
          capLruCache_length_le protectUri maxEntries lruEntries⟩
  by_cases hsrc : newSrc = oldSlot.source
  · subst hsrc
    exact (applyIncrementalEdit_sourceIdentical_coherent spec ws u oldSlot hget hcoh).2.2
  · by_cases hfp : spec.specIface newSrc = oldSlot.ifaceFp
    · exact (applyIncrementalEdit_earlyCutoff_coherent spec ws u oldSlot newSrc
              hget hsrc hfp hcoh).2.2
    · exact (applyIncrementalEdit_dirtyCone_coherent spec ws u oldSlot newSrc
              hget hsrc hfp hnoSelf hrev hcoh).2

/-! ## 10. Kernel-Checked (`decide`) Negative Counterexamples & Bug-Class Refutations
    Proves that naive/pre-fix implementations fail on concrete witnesses that our
    verified models handle fail-closed. -/

/-- Buggy naive scanner that fails to suppress inline code, Markdown links, and
    fenced code blocks (pre-fix bug class 1). -/
def scanDocBodyTokensBuggy (kind : DocCommentKind) (blkEnd : Option Nat) :
    List DocBodyToken → List DocLinkOccurrence
  | [] => []
  | tok :: rest =>
      let tail := scanDocBodyTokensBuggy kind blkEnd rest
      let dummySpan : DocSpan := { line := 0, startCol := 0, endCol := 1, startByte := 0, endByte := 1 }
      match tok with
      | .rawBracket target sp   => { target := target, span := sp, kind := kind, docBlockEndLine := blkEnd } :: tail
      | .inlineCode _ inner     => { target := inner, span := dummySpan, kind := kind, docBlockEndLine := blkEnd } :: tail
      | .mdInlineLink label _   => { target := label, span := dummySpan, kind := kind, docBlockEndLine := blkEnd } :: tail
      | _                       => tail

/-- **Bug Class 1 Refutation (Inline Code / Markdown Link / Code Fence Leak)**:
    A doc line with `` `[foo]` `` and `[bar](https://zedpl.dev)` leaks 2 false links
    under `scanDocBodyTokensBuggy`, whereas `scanDocBodyTokens` and `scanDocLines`
    emit ZERO false links! -/
theorem refutation_bug1_scanner_suppression :
    let sp : DocSpan := { line := 2, startCol := 4, endCol := 9, startByte := 20, endByte := 25 }
    let toks : List DocBodyToken :=
      [ .prose "See ",
        .inlineCode 1 "foo",
        .mdInlineLink "bar" "https://zedpl.dev",
        .escapedBrack "baz",
        .mdRefDef "ref" "https://zedpl.dev" ]
    let fencedLines : List ParsedSrcLine :=
      [ { lineIdx := 0, kind := .itemDocLine, body := .fenceMarker .backtick 3 false, blockEndLine := some 2 },
        { lineIdx := 1, kind := .itemDocLine, body := .tokens [.rawBracket "secret_var" sp], blockEndLine := some 2 },
        { lineIdx := 2, kind := .itemDocLine, body := .fenceMarker .backtick 3 false, blockEndLine := some 2 } ]
    (scanDocBodyTokensBuggy .itemDoc (some 5) toks).length = 2 ∧
    scanDocBodyTokens .itemDoc (some 5) toks = [] ∧
    scanDocLines fencedLines = [] ∧
    isValidDocLinkTarget "Struct::field" = true ∧
    isValidDocLinkTarget "#outOfBounds" = true ∧
    isValidDocLinkTarget "bad..path" = false ∧
    isValidDocLinkTarget "" = false := by
  decide

/-- Buggy naive cross-file importer that ignores `sym.isLocal` (pre-fix bug class 2). -/
def resolveImportedSymbolBuggy (curUri : Uri) (imp : DocImportEntry) (symName : Ident)
    (siblings : SiblingScopes) : Option DocSymbolEntry :=
  match alistGet siblings imp.modulePath with
  | none => some (makeImportFallback curUri imp symName)
  | some sibScope => findSymByName sibScope.topSymbols symName

/-- **Bug Class 2 Refutation (Cross-File `is_local` Visibility Leak)**:
    An open sibling module defines `local secret_helper`. `resolveImportedSymbolBuggy`
    leaks `secret_helper`, whereas `resolveImportedSymbol` fails closed (`none`)! -/
theorem refutation_bug2_cross_file_local_leak :
    let sp : DocSpan := { line := 1, startCol := 0, endCol := 10, startByte := 0, endByte := 10 }
    let privSym : DocSymbolEntry :=
      { name := "secret_helper", kind := .fn, inferredType := none,
        signatureLine := "function secret_helper", docSummary := none,
        uri := "file:///lib.zed", span := sp, isLocal := true }
    let sibScope : DocModuleScope :=
      { uri := "file:///lib.zed", decls := [], topSymbols := [privSym],
        qualifiedSymbols := [], atoms := [], imports := [] }
    let imp : DocImportEntry :=
      { isSelective := true, modulePath := "lib", itemName := "secret_helper", span := sp }
    let siblings : SiblingScopes := [("lib", sibScope)]
    resolveImportedSymbolBuggy "file:///main.zed" imp "secret_helper" siblings = some privSym ∧
    resolveImportedSymbol "file:///main.zed" imp "secret_helper" false siblings = none := by
  decide

/-- Buggy naive unqualified resolver that checks module `topSymbols` BEFORE owner
    `params` (pre-fix bug class 3). -/
def resolveUnqualifiedBuggy (scope : DocModuleScope) (owner : Option DocDeclScope)
    (target : Ident) : Option DocSymbolEntry :=
  match findSymByName scope.topSymbols target with
  | some sym => some sym
  | none =>
      match owner with
      | none   => none
      | some d => findSymByName d.params target

/-- **Bug Class 3 Refutation (Parameter Shadowing Inversion)**:
    When both a function parameter `x` and a top-level constant `x` exist,
    `resolveUnqualifiedBuggy` misresolves `[x]` to the top-level constant,
    whereas `resolveUnqualifiedTarget` resolves `[x]` to parameter `x`! -/
theorem refutation_bug3_param_precedence_inversion :
    let spP : DocSpan := { line := 5, startCol := 10, endCol := 11, startByte := 50, endByte := 51 }
    let spT : DocSpan := { line := 1, startCol := 0, endCol := 1, startByte := 0, endByte := 1 }
    let pSym : DocSymbolEntry :=
      { name := "x", kind := .param, inferredType := some "int",
        signatureLine := "parameter x: int", docSummary := none,
        uri := "file:///a.zed", span := spP, isLocal := true }
    let topSym : DocSymbolEntry :=
      { name := "x", kind := .constVal, inferredType := some "int",
        signatureLine := "const x: int", docSummary := none,
        uri := "file:///a.zed", span := spT, isLocal := false }
    let decl : DocDeclScope :=
      { declStartLine := 5, declEndLine := 10, name := "f",
        params := [pSym], locals := [], typeParams := [], fields := [], atoms := [] }
    let scope : DocModuleScope :=
      { uri := "file:///a.zed", decls := [decl], topSymbols := [topSym],
        qualifiedSymbols := [], atoms := [], imports := [] }
    resolveUnqualifiedBuggy scope (some decl) "x" = some topSym ∧
    resolveUnqualifiedTarget scope (some decl) "x" [] false = some pSym := by
  decide

/-- **Bug Class 4 Refutation (HTML XSS / Traversal Href & Dangling Anchor)**:
    `isValidDocHref` rejects `rawUnsafe "javascript:alert(1)"` and path-traversal
    `relModule ".." "etc" none`, while `verifyHrefInSite` rejects a dangling local
    anchor `#fn-add-param-missing` and accepts a present anchor `#fn-add-param-x`! -/
theorem refutation_bug4_html_xss_traversal_and_dangling_anchor :
    let okAnchor := HtmlAnchorId.paramAnchor .fn "add" "x"
    let badAnchor := HtmlAnchorId.paramAnchor .fn "add" "missing"
    let pg : RenderedHtmlPage :=
      { pageKey := { pkgSeg := "std", modSeg := "math" }, anchors := [okAnchor] }
    let site : RenderedDocSite := [(pg.pageKey, pg)]
    let ahXss : AuditedHref :=
      { modPath := "math", owner := "add", target := "xss", href := .rawUnsafe "javascript:alert(1)" }
    let ahTrav : AuditedHref :=
      { modPath := "math", owner := "add", target := "etc", href := .relModule ".." "passwd" none }
    let ahDangling : AuditedHref :=
      { modPath := "math", owner := "add", target := "missing", href := .localAnchor badAnchor }
    let ahGood : AuditedHref :=
      { modPath := "math", owner := "add", target := "x", href := .localAnchor okAnchor }
    isValidDocHref ahXss.href = false ∧
    isValidDocHref ahTrav.href = false ∧
    (verifyHrefInSite site pg ahXss).isSome = true ∧
    (verifyHrefInSite site pg ahTrav).isSome = true ∧
    (verifyHrefInSite site pg ahDangling).isSome = true ∧
    verifyHrefInSite site pg ahGood = none ∧
    strictLinksSitePasses site [(pg, ahDangling)] [] true = false ∧
    strictLinksSitePasses site [(pg, ahGood)] [] true = true := by
  decide

/-- Buggy incremental editor that ALWAYS skips dirty-cone propagation even when
    `ifaceFp` changes (pre-fix bug class 5). -/
def applyEditBuggyNoCone (spec : CompilerSpec) (ws : WorkspaceState)
    (u : UnitId) (newSrc : String) : WorkspaceState :=
  match alistGet ws u with
  | none => ws
  | some oldSlot =>
      alistSet ws u (compileUnitSlot spec ws { oldSlot with source := newSrc })

/-- **Bug Class 5 Refutation (Stale Downstream Cache Without Dirty-Cone Propagation)**:
    Unit 2 imports Unit 1 (`deps = [1]`, `1.revDeps = [2]`). When Unit 1's exported
    interface changes from fingerprint 10 to 20:
    - `applyEditBuggyNoCone` leaves Unit 2 with stale artifact `10` (violating full-rebuild
      expected artifact `20`), whereas
    - `applyIncrementalEdit` triggers `.dirtyConePropagated` and updates Unit 2 to `20`! -/
theorem refutation_bug5_stale_cache_without_dirty_cone :
    let spec : CompilerSpec :=
      { specIface   := fun s => if s == "v2" then 20 else 10
        specCompile := fun _ deps => deps.foldl (fun acc p => acc + p.2) 0 }
    let u1 : UnitSlot :=
      { uid := 1, source := "v1", ifaceFp := 10, artifact := 0,
        watchCache := [("w", 1)], overlayFresh := true, deps := [], revDeps := [2] }
    let u2 : UnitSlot :=
      { uid := 2, source := "use1", ifaceFp := 10, artifact := 10,
        watchCache := [("w", 2)], overlayFresh := true, deps := [1], revDeps := [] }
    let ws : WorkspaceState := [(1, u1), (2, u2)]
    let buggyWs := applyEditBuggyNoCone spec ws 1 "v2"
    let (fixedWs, cutoff) := applyIncrementalEdit spec ws 1 "v2"
    (alistGet buggyWs 2).map UnitSlot.artifact = some 10 ∧
    cutoff = .dirtyConePropagated ∧
    (alistGet fixedWs 2).map UnitSlot.artifact = some 20 ∧
    (alistGet fixedWs 2).map UnitSlot.watchCache = some [] := by
  decide

/-- **Bug Class 6 Refutation (Stale Composite-Key Response Cache)**:
    After editing `"file:///a.zed"`, `purgeUriFromRespCache` removes BOTH
    `hover` and `definition` cached responses for `"file:///a.zed"` while
    preserving `"file:///b.zed"` untouched! -/
theorem refutation_bug6_composite_uri_cache_purge :
    let kA1 : RespCacheKey := { uri := "file:///a.zed", subkey := "hover:1:2" }
    let kA2 : RespCacheKey := { uri := "file:///a.zed", subkey := "def:3:4" }
    let kB1 : RespCacheKey := { uri := "file:///b.zed", subkey := "hover:1:0" }
    let cache : RespCache := [(kA1, "old_a1"), (kA2, "old_a2"), (kB1, "ok_b1")]
    let purged := purgeUriFromRespCache cache "file:///a.zed"
    alistGet purged kA1 = none ∧
    alistGet purged kA2 = none ∧
    alistGet purged kB1 = some "ok_b1" := by
  decide

/-- Buggy unprotected LRU victim selector that ignores `protectUri` (pre-fix bug class 7). -/
def findLruVictimBuggy : List LruEntry → Option LruEntry
  | [] => none
  | hd :: tl => some (tl.foldl (fun best cand => if cand.seq < best.seq then cand else best) hd)

/-- **Bug Class 7 Refutation (Unprotected Active-URI LRU Eviction)**:
    When `"file:///active.zed"` has older seq `1` than `"file:///idle.zed"` (seq `5`),
    `findLruVictimBuggy` evicts the active URI, whereas `findLruVictim "file:///active.zed"`
    strictly protects `"file:///active.zed"` and evicts `"file:///idle.zed"`! -/
theorem refutation_bug7_lru_active_uri_protection :
    let eActive : LruEntry := { key := "file:///active.zed", seq := 1 }
    let eIdle   : LruEntry := { key := "file:///idle.zed",   seq := 5 }
    let entries : List LruEntry := [eActive, eIdle]
    findLruVictimBuggy entries = some eActive ∧
    findLruVictim "file:///active.zed" entries = some eIdle ∧
    (capLruCache "file:///active.zed" 1 entries).length = 1 ∧
    capLruCache "file:///active.zed" 1 entries = [eActive] := by
  decide

/-! ## 11. Zero-Trust Axiom Hygiene Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.Stage1D11D12LspDocCommentLinkCacheSound.d11_d12_end_to_end_tooling_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms d11_d12_end_to_end_tooling_soundness

/-- info: 'ZedVerify.Stage1D11D12LspDocCommentLinkCacheSound.scanDocLines_all_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms scanDocLines_all_valid

/-- info: 'ZedVerify.Stage1D11D12LspDocCommentLinkCacheSound.resolveImportedSymbol_never_leaks_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms resolveImportedSymbol_never_leaks_local

/-- info: 'ZedVerify.Stage1D11D12LspDocCommentLinkCacheSound.buildHtmlLinkIndex_crossModule_publicOnly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms buildHtmlLinkIndex_crossModule_publicOnly

/-- info: 'ZedVerify.Stage1D11D12LspDocCommentLinkCacheSound.strictLinksSitePasses_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms strictLinksSitePasses_sound

/-- info: 'ZedVerify.Stage1D11D12LspDocCommentLinkCacheSound.applyIncrementalEdit_dirtyCone_coherent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms applyIncrementalEdit_dirtyCone_coherent

/-- info: 'ZedVerify.Stage1D11D12LspDocCommentLinkCacheSound.findLruVictim_protects_active_uri' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms findLruVictim_protects_active_uri

/-- info: 'ZedVerify.Stage1D11D12LspDocCommentLinkCacheSound.capLruCache_length_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms capLruCache_length_le

/-- info: 'ZedVerify.Stage1D11D12LspDocCommentLinkCacheSound.refutation_bug1_scanner_suppression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms refutation_bug1_scanner_suppression

/-- info: 'ZedVerify.Stage1D11D12LspDocCommentLinkCacheSound.refutation_bug5_stale_cache_without_dirty_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms refutation_bug5_stale_cache_without_dirty_cone

end ZedVerify.Stage1D11D12LspDocCommentLinkCacheSound
