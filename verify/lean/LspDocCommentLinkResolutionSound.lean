/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Structured Doc-Comment `[symbol]` Link Resolution & Fenced/Inline Code Exclusion Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/LspDocCommentLinkResolutionSound.lean
  Wave: w83_lean_09_lsp_doc_links
  Mirrors:
    - `zed/selfhost/lsp/doc_link_scan.zed`
        (`DocCommentKind`, `DocLinkSpan`, `classify_doc_comment_line`,
         `detect_fence_open`, `is_fence_close`, `skip_code_span`,
         `scan_line_spans`, `scan_doc_comment_links`, `scan_doc_text_links`)
    - `zed/selfhost/lsp/doc_links_types.zed`
        (`DocSymbolEntry`, `DocDeclScope`, `DocImportEntry`, `DocModuleScope`)
    - `zed/selfhost/lsp/doc_links_resolve.zed`
        (`find_owner_decl`, `resolve_imported_symbol`, `resolve_qualified_target`,
         `resolve_unqualified_target`, `resolve_atom_target`,
         `resolve_doc_link_symbol`, `resolve_doc_link_at_pos`,
         `resolve_doc_definition_link_at_pos`)
    - `zed/selfhost/zedc/doc_html_links.zed`
        (`doc_symbol_anchor_id`, `doc_symbol_href`, `render_scanned_link`,
         `render_doc_text_html_links_with_anchors`)

  Zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:
    Part 1 — Source Coordinates, Doc-Comment Classification & Normalized Target Grammar
    Part 2 — Fenced Code Block & Inline Code Span Exclusion Scanner Soundness
    Part 3 — Lexical Scope Stack, Innermost-Scope Shadowing & Visibility Barrier
    Part 4 — LSP F12 Go-to-Definition, LSP Hover & HTML Docgen Target Identity
    Part 5 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    Part 6 — Kernel-Checked Executable Positive Witnesses (`rfl`)
    Part 7 — Master Soundness Theorem & Zero-Trust Axiom Audit (`#print axioms`)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/LspDocCommentLinkResolutionSound.lean
-/

namespace ZedVerify.LspDocCommentLinkResolutionSound

/-! ============================================================================
    PART 1 — Source Coordinates, Doc-Comment Classification & Target Grammar
    ============================================================================ -/

/-- Canonical symbol identifier. -/
abbrev SymName := String

/-- Document URI (e.g. `"file:///src/math.zed"`). -/
abbrev Uri := String

/-- Dotted module path segments (e.g. `["std", "math"]`). -/
abbrev ModPath := List SymName

/-- Zero-based line number. -/
abbrev LineNo := Nat

/-- Zero-based Unicode scalar column index. -/
abbrev ColNo := Nat

/-- Zero-based UTF-8 byte offset. -/
abbrev ByteOff := Nat

/-- Half-open single-line source span matching `DocLinkSpan` / `DocLinkOriginSpan`. -/
structure Span where
  line      : LineNo
  startCol  : ColNo
  endCol    : ColNo
  startByte : ByteOff
  endByte   : ByteOff
  deriving DecidableEq, Repr

/-- Well-formed non-empty span invariant. -/
def Span.wf (s : Span) : Prop :=
  s.startCol < s.endCol ∧ s.startByte < s.endByte

/-- Cursor containment on a single-line span. -/
def Span.containsCursor (s : Span) (line : LineNo) (col : ColNo) : Prop :=
  s.line = line ∧ s.startCol ≤ col ∧ col ≤ s.endCol

/-- Doc-comment attachment kind (`///` item doc vs `//!` module doc). -/
inductive DocCommentKind where
  | itemDoc
  | moduleDoc
  deriving DecidableEq, Repr

/-- Symbol kind tag mirroring `DocSymbolEntry.kind` in `doc_links_types.zed`. -/
inductive SymbolKind where
  | parameter
  | localVar
  | typeParam
  | field
  | function
  | method
  | structDecl
  | typeAlias
  | interfaceDecl
  | lawDecl
  | proofDecl
  | constVal
  | atom
  | moduleAlias
  | importFallback
  deriving DecidableEq, Repr

/-- Canonical anchor kind slug mirroring `doc_anchor_kind_slug` in `doc_html_links.zed`. -/
def SymbolKind.anchorSlug : SymbolKind → String
  | .function       => "fn"
  | .method         => "method"
  | .structDecl     => "struct"
  | .typeAlias      => "type"
  | .interfaceDecl  => "interface"
  | .lawDecl        => "law"
  | .proofDecl      => "proof"
  | .constVal       => "const"
  | .parameter      => "param"
  | .localVar       => "local"
  | .typeParam      => "tparam"
  | .field          => "field"
  | .atom           => "atom"
  | .moduleAlias    => "module"
  | .importFallback => "import"

/-- Raw separator kind in a qualified doc link (`Owner.member` vs `Owner::member`). -/
inductive QualSep where
  | dot
  | doubleColon
  deriving DecidableEq, Repr

/-- Raw parsed `[target]` syntax prior to separator normalization. -/
inductive RawTarget where
  | rawAtom   (name : SymName)
  | rawUnqual (name : SymName)
  | rawQual   (qual : SymName) (sep : QualSep) (member : SymName)
  deriving DecidableEq, Repr

/-- Canonical normalized `[target]` reference (`::` normalized to `.`,
    mirroring `link.target.replace("::", ".")` in `doc_links_resolve.zed`). -/
inductive TargetRef where
  | atom   (name : SymName)
  | unqual (name : SymName)
  | qual   (qual : SymName) (member : SymName)
  deriving DecidableEq, Repr

/-- Normalizes `RawTarget` to `TargetRef`. -/
def normalizeTarget : RawTarget → TargetRef
  | .rawAtom a        => .atom a
  | .rawUnqual n      => .unqual n
  | .rawQual q _ m    => .qual q m

/-- `Owner::member` and `Owner.member` normalize to the exact same `TargetRef`. -/
theorem normalizeTarget_sep_invariant (q m : SymName) :
    normalizeTarget (.rawQual q .doubleColon m) = normalizeTarget (.rawQual q .dot m) :=
  rfl

/-- Leading comment prefix classification mirroring `classify_doc_comment_line`. -/
inductive LinePrefix where
  | tripleSlash  -- `///` (not `////`)
  | quadSlash    -- `////` (ordinary comment, NOT doc comment)
  | bangDoc      -- `//!` (module doc comment)
  | plainCode    -- ordinary source line
  deriving DecidableEq, Repr

/-- Classifies a line prefix into `Option DocCommentKind`. -/
def classifyLinePrefix : LinePrefix → Option DocCommentKind
  | .tripleSlash => some .itemDoc
  | .bangDoc     => some .moduleDoc
  | .quadSlash   => none
  | .plainCode   => none

theorem classifyLinePrefix_quadSlash_none :
    classifyLinePrefix .quadSlash = none := rfl

theorem classifyLinePrefix_plainCode_none :
    classifyLinePrefix .plainCode = none := rfl

/-! ============================================================================
    PART 2 — Fenced Code Block & Inline Code Span Exclusion Scanner Soundness
    ============================================================================ -/

/-- Fence delimiter character kind (```` ``` ```` vs `~~~`). -/
inductive FenceChar where
  | backtick
  | tilde
  deriving DecidableEq, Repr

/-- Active fenced code block state threaded across doc-comment lines. -/
inductive FenceState where
  | outside
  | inside (ch : FenceChar) (width : Nat)
  deriving DecidableEq, Repr

/-- Structured inline segment on a single doc-comment line, mirroring
    `scan_line_spans` in `doc_link_scan.zed`.
    `inlineCode` explicitly records any bracketed `(Span × RawTarget)` tokens
    that appear inside the backtick span so we can formally prove they are skipped. -/
inductive InlineSeg where
  | prose          (text : String)
  | inlineCode     (backtickWidth : Nat) (trappedRefs : List (Span × RawTarget))
  | escapedBracket (raw : String)
  | mdExternalLink (label : String) (url : String)
  | mdRefLink      (label : String) (ref : String)
  | mdRefDef       (ref : String) (url : String)
  | symRef         (span : Span) (target : RawTarget)
  deriving DecidableEq, Repr

/-- One scanned `[symbol]` occurrence produced by the shared doc-comment scanner. -/
structure DocLinkOcc where
  span            : Span
  target          : TargetRef
  kind            : DocCommentKind
  docBlockEndLine : Option LineNo
  deriving DecidableEq, Repr

/-- One line event in a source file's doc-comment stream. -/
inductive DocLineItem where
  | fenceOpen   (ch : FenceChar) (width : Nat)
  | fenceClose  (ch : FenceChar) (width : Nat)
  | nonDocBreak
  | docLine     (kind : DocCommentKind) (line : LineNo)
                (docBlockEnd : Option LineNo) (segs : List InlineSeg)
  deriving DecidableEq, Repr

/-- Predicate: `w` is a valid Markdown fence opening width (`≥ 3`). -/
def isValidFenceWidth (w : Nat) : Bool :=
  decide (3 ≤ w)

/-- Predicate: `(ch', w')` closes an active fence `(ch, w)` iff the delimiter
    character matches and the closing run is at least as wide as the opener
    (mirroring `is_fence_close` in `doc_link_scan.zed`). -/
def closesFence (ch : FenceChar) (w : Nat) (ch' : FenceChar) (w' : Nat) : Bool :=
  decide (ch = ch' ∧ w ≤ w')

/-- Scans a single non-fenced doc-comment line's inline segments, extracting ONLY
    top-level `.symRef` items and skipping inline code spans, escaped brackets,
    Markdown external links, reference links, and reference definitions. -/
def scanInlineSegs (kind : DocCommentKind) (blkEnd : Option LineNo) :
    List InlineSeg → List DocLinkOcc
  | [] => []
  | seg :: rest =>
    let tail := scanInlineSegs kind blkEnd rest
    match seg with
    | .symRef sp raw =>
      { span := sp
        target := normalizeTarget raw
        kind := kind
        docBlockEndLine := blkEnd } :: tail
    | .inlineCode _ _    => tail
    | .escapedBracket _  => tail
    | .mdExternalLink _ _ => tail
    | .mdRefLink _ _     => tail
    | .mdRefDef _ _      => tail
    | .prose _           => tail

/-- Advances the fence state and extracts `[symbol]` links for one line item. -/
def scanDocLineStep (st : FenceState) (item : DocLineItem) :
    FenceState × List DocLinkOcc :=
  match st with
  | .outside =>
    match item with
    | .fenceOpen ch w =>
      if isValidFenceWidth w then (.inside ch w, []) else (.outside, [])
    | .fenceClose _ _ => (.outside, [])
    | .nonDocBreak    => (.outside, [])
    | .docLine k _ blkEnd segs => (.outside, scanInlineSegs k blkEnd segs)
  | .inside ch w =>
    match item with
    | .fenceClose ch' w' =>
      if closesFence ch w ch' w' then (.outside, []) else (.inside ch w, [])
    | .nonDocBreak => (.outside, [])
    | .fenceOpen _ _ => (.inside ch w, [])
    | .docLine _ _ _ _ => (.inside ch w, [])

/-- Multi-line doc-comment scanner returning final fence state and all extracted
    `DocLinkOcc`s in document order. -/
def scanDocLinesAux : FenceState → List DocLineItem → FenceState × List DocLinkOcc
  | st, [] => (st, [])
  | st, item :: rest =>
    let (st1, emitted) := scanDocLineStep st item
    let (st2, restEmitted) := scanDocLinesAux st1 rest
    (st2, emitted ++ restEmitted)

/-- Top-level doc-comment link scanner starting outside any fenced block. -/
def scanDocLines (lines : List DocLineItem) : List DocLinkOcc :=
  (scanDocLinesAux .outside lines).2

/-- Predicate: a line item does NOT close an active fence `(ch, w)` and is NOT
    a non-doc break. -/
def staysInsideFence (ch : FenceChar) (w : Nat) : DocLineItem → Prop
  | .docLine _ _ _ _  => True
  | .fenceOpen _ _    => True
  | .fenceClose ch' w' => ¬ (ch = ch' ∧ w ≤ w')
  | .nonDocBreak      => False

/-! ### Scanner Soundness Theorems -/

/-- `scanInlineSegs` distributes over list concatenation. -/
theorem scanInlineSegs_append (k : DocCommentKind) (blk : Option LineNo)
    (xs ys : List InlineSeg) :
    scanInlineSegs k blk (xs ++ ys) =
      scanInlineSegs k blk xs ++ scanInlineSegs k blk ys := by
  induction xs with
  | nil => rfl
  | cons seg rest ih =>
    cases seg <;> simp [scanInlineSegs, ih]

/-- **Inline Code Exclusion Soundness**: an inline code span `` `...` ``
    never produces any `[symbol]` link, regardless of its backtick width or
    trapped `[symbol]` references. -/
theorem scanInlineSegs_skips_inlineCode (k : DocCommentKind) (blk : Option LineNo)
    (w : Nat) (trapped : List (Span × RawTarget)) :
    scanInlineSegs k blk [.inlineCode w trapped] = [] :=
  rfl

/-- Inserting an inline code span anywhere on a line leaves extracted links unchanged. -/
theorem scanInlineSegs_insert_inlineCode (k : DocCommentKind) (blk : Option LineNo)
    (pre post : List InlineSeg) (w : Nat) (trapped : List (Span × RawTarget)) :
    scanInlineSegs k blk (pre ++ [.inlineCode w trapped] ++ post) =
      scanInlineSegs k blk (pre ++ post) := by
  simp [scanInlineSegs_append, scanInlineSegs]

/-- Escaped brackets `\[sym]`, Markdown external links `[text](url)`,
    reference links `[text][ref]`, and reference definitions `[ref]: url`
    never emit any doc link. -/
theorem scanInlineSegs_skips_non_doclink_constructs (k : DocCommentKind) (blk : Option LineNo)
    (s t u : String) :
    scanInlineSegs k blk [.escapedBracket s] = [] ∧
    scanInlineSegs k blk [.mdExternalLink s t] = [] ∧
    scanInlineSegs k blk [.mdRefLink s t] = [] ∧
    scanInlineSegs k blk [.mdRefDef s u] = [] ∧
    scanInlineSegs k blk [.prose s] = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `scanDocLinesAux` decomposes cleanly over `List.append`. -/
theorem scanDocLinesAux_append (st : FenceState) (xs ys : List DocLineItem) :
    scanDocLinesAux st (xs ++ ys) =
      let (st1, out1) := scanDocLinesAux st xs
      let (st2, out2) := scanDocLinesAux st1 ys
      (st2, out1 ++ out2) := by
  induction xs generalizing st with
  | nil => simp [scanDocLinesAux]
  | cons x rest ih =>
    simp only [List.cons_append, scanDocLinesAux]
    cases h1 : scanDocLineStep st x with
    | mk st1 e1 =>
      rw [ih st1]
      simp [List.append_assoc]

/-- Stepping one line that `staysInsideFence ch w` preserves `.inside ch w` and emits `[]`. -/
theorem scanDocLineStep_inside_stays (ch : FenceChar) (w : Nat) (item : DocLineItem)
    (h : staysInsideFence ch w item) :
    scanDocLineStep (.inside ch w) item = (.inside ch w, []) := by
  cases item with
  | docLine k ln blk segs => rfl
  | fenceOpen ch' w' => rfl
  | nonDocBreak => cases h
  | fenceClose ch' w' =>
    simp only [scanDocLineStep, closesFence]
    have hfalse : decide (ch = ch' ∧ w ≤ w') = false := by
      exact decide_eq_false h
    simp [hfalse]

/-- **Fenced Code Exclusion Soundness**: any block of lines inside an active
    fenced code block (`staysInsideFence ch w` for all lines in `body`) emits
    ZERO `[symbol]` links and remains in `.inside ch w`. -/
theorem scanDocLinesAux_inside_fence_emits_empty (ch : FenceChar) (w : Nat)
    (body : List DocLineItem)
    (hbody : ∀ item, item ∈ body → staysInsideFence ch w item) :
    scanDocLinesAux (.inside ch w) body = (.inside ch w, []) := by
  induction body with
  | nil => rfl
  | cons item rest ih =>
    have hItem : staysInsideFence ch w item := hbody item (List.Mem.head rest)
    have hRest : ∀ x, x ∈ rest → staysInsideFence ch w x :=
      fun x hx => hbody x (List.Mem.tail item hx)
    simp only [scanDocLinesAux, scanDocLineStep_inside_stays ch w item hItem, ih hRest,
      List.nil_append]

/-- **Complete Fenced Block Transparency**: wrapping any `body` satisfying
    `staysInsideFence ch w` between a valid `fenceOpen ch w` (`3 ≤ w`) and a
    matching `fenceClose ch w'` (`w ≤ w'`) produces the EXACT same links as
    omitting the entire fenced block! -/
theorem scanDocLines_fenced_block_excluded (pre body post : List DocLineItem)
    (ch : FenceChar) (w w' : Nat)
    (hw : 3 ≤ w) (hw' : w ≤ w')
    (hpreOutside : (scanDocLinesAux .outside pre).1 = .outside)
    (hbody : ∀ item, item ∈ body → staysInsideFence ch w item) :
    scanDocLines (pre ++ [.fenceOpen ch w] ++ body ++ [.fenceClose ch w'] ++ post) =
      scanDocLines (pre ++ post) := by
  unfold scanDocLines
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  rw [scanDocLinesAux_append .outside pre]
  rw [scanDocLinesAux_append .outside pre post]
  cases hpre : scanDocLinesAux .outside pre with
  | mk stPre outPre =>
    have hst : stPre = .outside := by
      rw [hpre] at hpreOutside
      exact hpreOutside
    subst hst
    have hopen : isValidFenceWidth w = true := decide_eq_true hw
    have hclose : closesFence ch w ch w' = true := decide_eq_true ⟨rfl, hw'⟩
    simp only [List.cons_append, List.nil_append, scanDocLinesAux, scanDocLineStep,
      hopen, ↓reduceIte]
    rw [scanDocLinesAux_append (.inside ch w) body (.fenceClose ch w' :: post)]
    rw [scanDocLinesAux_inside_fence_emits_empty ch w body hbody]
    simp only [scanDocLinesAux, scanDocLineStep, hclose, ↓reduceIte, List.nil_append]

/-- A mismatched fence closer (wrong delimiter char or narrower width) does NOT
    close the active fence and emits `[]`. -/
theorem scanDocLineStep_mismatch_fence_stays_inside
    (ch ch' : FenceChar) (w w' : Nat)
    (hmis : ch ≠ ch' ∨ w' < w) :
    scanDocLineStep (.inside ch w) (.fenceClose ch' w') = (.inside ch w, []) := by
  apply scanDocLineStep_inside_stays
  intro ⟨hch, hle⟩
  cases hmis with
  | inl hne => exact hne hch
  | inr hlt => exact Nat.not_lt_of_ge hle hlt

/-- A non-doc source line resets an unclosed fence back to `.outside` and emits `[]`,
    preventing an unclosed fence in one doc comment from poisoning subsequent items. -/
theorem scanDocLineStep_nonDocBreak_resets_fence (st : FenceState) :
    scanDocLineStep st .nonDocBreak = (.outside, []) := by
  cases st <;> rfl

/-- Scanner determinism: identical input line streams always produce identical
    `DocLinkOcc` lists. -/
theorem scanDocLines_deterministic {l₁ l₂ : List DocLineItem} (h : l₁ = l₂) :
    scanDocLines l₁ = scanDocLines l₂ :=
  congrArg scanDocLines h

/-! ============================================================================
    PART 3 — Lexical Scope Stack, Innermost-Scope Shadowing & Visibility Barrier
    ============================================================================ -/

/-- Canonical definition target location shared by LSP F12, LSP Hover, and HTML docgen. -/
structure TargetLocation where
  uri       : Uri
  line      : LineNo
  col       : ColNo
  startByte : ByteOff
  endByte   : ByteOff
  deriving DecidableEq, Repr

/-- Resolved in-scope symbol entry mirroring `DocSymbolEntry` in `doc_links_types.zed`. -/
structure DocSymbolEntry where
  name          : SymName
  kind          : SymbolKind
  signatureLine : String
  docSummary    : Option String
  loc           : TargetLocation
  isLocal       : Bool
  deriving DecidableEq, Repr

/-- Per-declaration local scope mirroring `DocDeclScope` in `doc_links_types.zed`. -/
structure DocDeclScope where
  declStartLine : LineNo
  declEndLine   : LineNo
  name          : SymName
  params        : List DocSymbolEntry
  locals        : List DocSymbolEntry
  typeParams    : List DocSymbolEntry
  fields        : List DocSymbolEntry
  atoms         : List DocSymbolEntry
  deriving DecidableEq, Repr

/-- Import declaration entry mirroring `DocImportEntry` in `doc_links_types.zed`. -/
structure DocImportEntry where
  isSelective : Bool
  modPath     : ModPath
  itemName    : SymName
  loc         : TargetLocation
  deriving DecidableEq, Repr

/-- Full module symbol scope mirroring `DocModuleScope` in `doc_links_types.zed`. -/
structure DocModuleScope where
  uri              : Uri
  decls            : List DocDeclScope
  topSymbols       : List DocSymbolEntry
  qualifiedSymbols : List (SymName × SymName × DocSymbolEntry)
  atoms            : List DocSymbolEntry
  imports          : List DocImportEntry
  deriving DecidableEq, Repr

/-- Open workspace mapping module paths to parsed `DocModuleScope`s. -/
abbrev WorkspaceEnv := ModPath → Option DocModuleScope

/-! ### General Lexical Scope Stack Model -/

/-- A single lexical scope frame: ordered list of symbol entries. -/
abbrev ScopeFrame := List DocSymbolEntry

/-- A nested lexical scope stack ordered from **innermost** (head) to **outermost** (tail). -/
abbrev LexicalScopeStack := List ScopeFrame

/-- Searches a single scope frame for the first symbol with `entry.name = want`
    (mirroring `find_sym_in_list` in `doc_links_resolve.zed`). -/
def findSymInFrame (want : SymName) : ScopeFrame → Option DocSymbolEntry
  | [] => none
  | e :: rest => if e.name == want then some e else findSymInFrame want rest

/-- Searches a lexical scope stack from innermost frame to outermost frame. -/
def lookupStack (want : SymName) : LexicalScopeStack → Option DocSymbolEntry
  | [] => none
  | frame :: outer =>
    match findSymInFrame want frame with
    | some sym => some sym
    | none     => lookupStack want outer

/-- First-match soundness: if `findSymInFrame` returns `some sym`, then
    `sym.name = want` and `sym ∈ frame`. -/
theorem findSymInFrame_sound {want : SymName} {frame : ScopeFrame} {sym : DocSymbolEntry}
    (h : findSymInFrame want frame = some sym) :
    sym.name = want ∧ sym ∈ frame := by
  induction frame with
  | nil => simp [findSymInFrame] at h
  | cons e rest ih =>
    simp only [findSymInFrame] at h
    by_cases heq : (e.name == want) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨eq_of_beq heq, List.Mem.head rest⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨hn, hm⟩ := ih h
      exact ⟨hn, List.Mem.tail e hm⟩

/-- **General Innermost-Scope Shadowing Theorem**: if the innermost frame binds
    `want` to `sym`, then `lookupStack` ALWAYS returns `some sym`, shadowing any
    binding in all enclosing outer scopes. -/
theorem lookupStack_innermost_shadows (want : SymName) (inner : ScopeFrame)
    (outer : LexicalScopeStack) (sym : DocSymbolEntry)
    (h : findSymInFrame want inner = some sym) :
    lookupStack want (inner :: outer) = some sym := by
  simp [lookupStack, h]

/-- **General Scope Fallthrough Theorem**: if the innermost frame has no binding
    for `want`, `lookupStack` falls through transparently to `outer`. -/
theorem lookupStack_fallthrough (want : SymName) (inner : ScopeFrame)
    (outer : LexicalScopeStack)
    (h : findSymInFrame want inner = none) :
    lookupStack want (inner :: outer) = lookupStack want outer := by
  simp [lookupStack, h]

/-- `lookupStack` over concatenated scope stacks respects strict left-to-right
    innermost-first precedence. -/
theorem lookupStack_append (want : SymName) (s₁ s₂ : LexicalScopeStack) :
    lookupStack want (s₁ ++ s₂) =
      match lookupStack want s₁ with
      | some sym => some sym
      | none     => lookupStack want s₂ := by
  induction s₁ with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.cons_append, lookupStack]
    cases findSymInFrame want f with
    | some sym => rfl
    | none     => exact ih

/-- `lookupStack` is sound: any returned symbol has the requested name and belongs
    to some frame in the stack. -/
theorem lookupStack_sound {want : SymName} {stk : LexicalScopeStack} {sym : DocSymbolEntry}
    (h : lookupStack want stk = some sym) :
    sym.name = want ∧ ∃ frame, frame ∈ stk ∧ sym ∈ frame := by
  induction stk with
  | nil => simp [lookupStack] at h
  | cons f rest ih =>
    simp only [lookupStack] at h
    cases hf : findSymInFrame want f with
    | some s =>
      rw [hf] at h
      injection h with hEq
      subst hEq
      have ⟨hn, hm⟩ := findSymInFrame_sound hf
      exact ⟨hn, f, List.Mem.head rest, hm⟩
    | none =>
      rw [hf] at h
      have ⟨hn, f', hf', hm⟩ := ih h
      exact ⟨hn, f', List.Mem.tail f hf', hm⟩

/-- `lookupStack` is deterministic. -/
theorem lookupStack_deterministic {w₁ w₂ : SymName} {s₁ s₂ : LexicalScopeStack}
    (hw : w₁ = w₂) (hs : s₁ = s₂) :
    lookupStack w₁ s₁ = lookupStack w₂ s₂ := by
  subst hw; subst hs; rfl

/-! ### Concrete Zed `DocModuleScope` Resolver (Mirroring `doc_links_resolve.zed`) -/

/-- Attachment window for preceding `///` doc comments (annotations gap ≤ 6 lines,
    mirroring `K[#max_annot_gap_lines] = 6` in `doc_links_resolve.zed`). -/
def maxAnnotGapLines : Nat := 6

/-- Finds the first enclosing declaration covering `line` (`declStartLine ≤ line ≤ declEndLine`). -/
def findEnclosingDecl (line : LineNo) : List DocDeclScope → Option DocDeclScope
  | [] => none
  | d :: rest =>
    if d.declStartLine ≤ line ∧ line ≤ d.declEndLine then some d
    else findEnclosingDecl line rest

/-- Finds the first declaration starting within `[blkEnd + 1, blkEnd + maxAnnotGapLines]`. -/
def findAttachedDecl (blkEnd : LineNo) : List DocDeclScope → Option DocDeclScope
  | [] => none
  | d :: rest =>
    if blkEnd + 1 ≤ d.declStartLine ∧ d.declStartLine ≤ blkEnd + maxAnnotGapLines then some d
    else findAttachedDecl blkEnd rest

/-- Finds the owning declaration for a `DocLinkOcc` (mirroring `find_owner_decl`).
    `//!` module doc comments NEVER attach to any item declaration. -/
def findOwnerDecl (scope : DocModuleScope) (occ : DocLinkOcc) : Option DocDeclScope :=
  match occ.kind with
  | .moduleDoc => none
  | .itemDoc =>
    match findEnclosingDecl occ.span.line scope.decls with
    | some enc => some enc
    | none =>
      match occ.docBlockEndLine with
      | none        => none
      | some blkEnd => findAttachedDecl blkEnd scope.decls

/-- Searches qualified `(qual, member, entry)` tuples for the first matching pair. -/
def findQualEntry (q m : SymName) :
    List (SymName × SymName × DocSymbolEntry) → Option DocSymbolEntry
  | [] => none
  | (q', m', e) :: rest =>
    if q' == q && m' == m then some e else findQualEntry q m rest

/-- Searches selective imports for a matching `itemName`. -/
def findSelectiveImport (want : SymName) : List DocImportEntry → Option DocImportEntry
  | [] => none
  | imp :: rest =>
    if imp.isSelective && (imp.itemName == want) then some imp
    else findSelectiveImport want rest

/-- Searches unit imports (`!isSelective`) for a matching alias `qual`. -/
def findUnitImport (qual : SymName) : List DocImportEntry → Option DocImportEntry
  | [] => none
  | imp :: rest =>
    if !imp.isSelective && (imp.itemName == qual) then some imp
    else findUnitImport qual rest

/-- Constructs the fallback `"import"` entry when a sibling module is not open in `ws`. -/
def makeImportFallback (imp : DocImportEntry) (symName : SymName) : DocSymbolEntry :=
  { name := symName
    kind := .importFallback
    signatureLine := "import " ++ symName
    docSummary := none
    loc := imp.loc
    isLocal := false }

/-- Constructs the `"module"` entry for a bare unit-import alias `[mod]`. -/
def makeModuleAliasEntry (imp : DocImportEntry) (aliasName : SymName) : DocSymbolEntry :=
  { name := aliasName
    kind := .moduleAlias
    signatureLine := "module " ++ aliasName
    docSummary := none
    loc := imp.loc
    isLocal := false }

/-- Resolves an imported unqualified symbol against `ws`, enforcing the `isLocal`
    visibility barrier: if the sibling module IS open and the symbol is missing
    or marked `isLocal = true`, resolution fails closed (`none`). -/
def resolveImportedUnqual (ws : WorkspaceEnv) (imp : DocImportEntry) (symName : SymName) :
    Option DocSymbolEntry :=
  match ws imp.modPath with
  | none => some (makeImportFallback imp symName)
  | some sibScope =>
    match findSymInFrame symName sibScope.topSymbols with
    | none     => none
    | some sym => if sym.isLocal then none else some sym

/-- Resolves an imported qualified symbol `q.m` against `ws`, enforcing the
    `isLocal` visibility barrier. -/
def resolveImportedQual (ws : WorkspaceEnv) (imp : DocImportEntry) (q m : SymName) :
    Option DocSymbolEntry :=
  match ws imp.modPath with
  | none => some (makeImportFallback imp (q ++ "." ++ m))
  | some sibScope =>
    match findQualEntry q m sibScope.qualifiedSymbols with
    | none     => none
    | some sym => if sym.isLocal then none else some sym

/-- Builds the exact local-and-module lexical scope stack for unqualified `[name]`
    resolution, mirroring `resolve_unqualified_target` in `doc_links_resolve.zed`:
    - When `inBody = true`:  `[params, locals, typeParams, fields, topSymbols]`
    - When `inBody = false`: `[params, typeParams, fields, topSymbols, locals]` -/
def unqualifiedScopeStack (scope : DocModuleScope) (owner : Option DocDeclScope)
    (inBody : Bool) : LexicalScopeStack :=
  match owner with
  | none   => [scope.topSymbols]
  | some d =>
    if inBody then
      [d.params, d.locals, d.typeParams, d.fields, scope.topSymbols]
    else
      [d.params, d.typeParams, d.fields, scope.topSymbols, d.locals]

/-- Resolves an unqualified `[name]` target: first searches `unqualifiedScopeStack`
    (innermost-to-outermost), then selective imports, then unit-import aliases. -/
def resolveUnqualified (scope : DocModuleScope) (owner : Option DocDeclScope)
    (ws : WorkspaceEnv) (inBody : Bool) (name : SymName) : Option DocSymbolEntry :=
  match lookupStack name (unqualifiedScopeStack scope owner inBody) with
  | some sym => some sym
  | none =>
    match findSelectiveImport name scope.imports with
    | some imp => resolveImportedUnqual ws imp name
    | none =>
      match findUnitImport name scope.imports with
      | some imp => some (makeModuleAliasEntry imp name)
      | none     => none

/-- Resolves a qualified `[q.m]` (or normalized `[q::m]`) target:
    1. Local module `qualifiedSymbols` (e.g. `Struct.field`, `Type.method`)
    2. Unit import `[mod.sym]`
    3. Selective import `[Struct.field]` -/
def resolveQualified (scope : DocModuleScope) (ws : WorkspaceEnv) (q m : SymName) :
    Option DocSymbolEntry :=
  match findQualEntry q m scope.qualifiedSymbols with
  | some sym => some sym
  | none =>
    match findUnitImport q scope.imports with
    | some imp => resolveImportedUnqual ws imp m
    | none =>
      match findSelectiveImport q scope.imports with
      | some imp => resolveImportedQual ws imp q m
      | none     => none

/-- Resolves a `#atom` target: owner declaration atoms first, then module-wide atoms. -/
def resolveAtom (scope : DocModuleScope) (owner : Option DocDeclScope) (atom : SymName) :
    Option DocSymbolEntry :=
  let stk : LexicalScopeStack :=
    match owner with
    | none   => [scope.atoms]
    | some d => [d.atoms, scope.atoms]
  lookupStack atom stk

/-- Unified doc-comment symbol resolver mirroring `resolve_doc_link_symbol` in
    `doc_links_resolve.zed`. Shared verbatim by LSP F12, LSP Hover, and HTML docgen. -/
def resolveDocLink (scope : DocModuleScope) (ws : WorkspaceEnv) (occ : DocLinkOcc) :
    Option DocSymbolEntry :=
  let owner := findOwnerDecl scope occ
  let inBody :=
    match owner with
    | none   => false
    | some d => decide (d.declStartLine < occ.span.line)
  match occ.target with
  | .atom a     => resolveAtom scope owner a
  | .qual q m   => resolveQualified scope ws q m
  | .unqual n   => resolveUnqualified scope owner ws inBody n

/-! ### Lexical Scope Shadowing & Visibility Theorems -/

/-- `//!` module doc comments NEVER attach to an item declaration. -/
theorem findOwnerDecl_moduleDoc_none (scope : DocModuleScope) (occ : DocLinkOcc)
    (hk : occ.kind = .moduleDoc) :
    findOwnerDecl scope occ = none := by
  simp [findOwnerDecl, hk]

/-- **Parameter Shadowing Theorem**: an owner's parameter ALWAYS shadows any
    local variable, type parameter, field, top-level declaration, or import of
    the same name (both in preceding `///` docs and in-body `///` docs). -/
theorem resolveUnqualified_param_shadows_all
    (scope : DocModuleScope) (d : DocDeclScope) (ws : WorkspaceEnv)
    (inBody : Bool) (name : SymName) (p : DocSymbolEntry)
    (hp : findSymInFrame name d.params = some p) :
    resolveUnqualified scope (some d) ws inBody name = some p := by
  cases inBody <;> simp [resolveUnqualified, unqualifiedScopeStack, lookupStack, hp]

/-- **In-Body Local Variable Shadowing Theorem**: inside a declaration body,
    a local binding shadows type parameters, fields, top-level symbols, and
    imports whenever no parameter of the same name exists. -/
theorem resolveUnqualified_local_shadows_outer_inBody
    (scope : DocModuleScope) (d : DocDeclScope) (ws : WorkspaceEnv)
    (name : SymName) (locSym : DocSymbolEntry)
    (hNoParam : findSymInFrame name d.params = none)
    (hLoc : findSymInFrame name d.locals = some locSym) :
    resolveUnqualified scope (some d) ws true name = some locSym := by
  simp [resolveUnqualified, unqualifiedScopeStack, lookupStack, hNoParam, hLoc]

/-- **Type Parameter Shadowing Theorem**: a declaration's type parameter shadows
    fields, top-level symbols, and imports (when not shadowed by a parameter or
    in-body local). -/
theorem resolveUnqualified_typeParam_shadows_field_and_top
    (scope : DocModuleScope) (d : DocDeclScope) (ws : WorkspaceEnv)
    (name : SymName) (tp : DocSymbolEntry)
    (hNoParam : findSymInFrame name d.params = none)
    (hTp : findSymInFrame name d.typeParams = some tp) :
    resolveUnqualified scope (some d) ws false name = some tp := by
  simp [resolveUnqualified, unqualifiedScopeStack, lookupStack, hNoParam, hTp]

/-- **Field Shadowing Theorem**: a struct/interface field shadows top-level
    declarations and imports (when not shadowed by a parameter or type param). -/
theorem resolveUnqualified_field_shadows_top
    (scope : DocModuleScope) (d : DocDeclScope) (ws : WorkspaceEnv)
    (name : SymName) (fld : DocSymbolEntry)
    (hNoParam : findSymInFrame name d.params = none)
    (hNoTp : findSymInFrame name d.typeParams = none)
    (hFld : findSymInFrame name d.fields = some fld) :
    resolveUnqualified scope (some d) ws false name = some fld := by
  simp [resolveUnqualified, unqualifiedScopeStack, lookupStack, hNoParam, hNoTp, hFld]

/-- **Top-Level Shadows Imports Theorem**: a module top-level symbol shadows
    selective and unit imports when no owner-local symbol matches. -/
theorem resolveUnqualified_top_shadows_imports
    (scope : DocModuleScope) (ws : WorkspaceEnv) (inBody : Bool)
    (name : SymName) (topSym : DocSymbolEntry)
    (hTop : findSymInFrame name scope.topSymbols = some topSym) :
    resolveUnqualified scope none ws inBody name = some topSym := by
  simp [resolveUnqualified, unqualifiedScopeStack, lookupStack, hTop]

/-- **Atom Innermost-Scope Shadowing Theorem**: an owner declaration's `#atom`
    shadows a module-wide `#atom` of the same name. -/
theorem resolveAtom_owner_shadows_module
    (scope : DocModuleScope) (d : DocDeclScope) (atom : SymName) (a : DocSymbolEntry)
    (ha : findSymInFrame atom d.atoms = some a) :
    resolveAtom scope (some d) atom = some a := by
  simp [resolveAtom, lookupStack, ha]

/-- **Qualified Local-Shadows-Import Theorem**: a locally declared `Owner.member`
    shadows any imported `Owner.member`. -/
theorem resolveQualified_local_shadows_imports
    (scope : DocModuleScope) (ws : WorkspaceEnv) (q m : SymName) (sym : DocSymbolEntry)
    (hl : findQualEntry q m scope.qualifiedSymbols = some sym) :
    resolveQualified scope ws q m = some sym := by
  simp [resolveQualified, hl]

/-- **Cross-Module `local` Visibility Barrier (Unqualified)**: when a sibling
    module is open in `ws`, a `local` (`isLocal = true`) symbol NEVER leaks
    across module boundaries. -/
theorem resolveImportedUnqual_local_blocked
    (ws : WorkspaceEnv) (imp : DocImportEntry) (symName : SymName)
    (sibScope : DocModuleScope) (sym : DocSymbolEntry)
    (hOpen : ws imp.modPath = some sibScope)
    (hFound : findSymInFrame symName sibScope.topSymbols = some sym)
    (hLoc : sym.isLocal = true) :
    resolveImportedUnqual ws imp symName = none := by
  simp [resolveImportedUnqual, hOpen, hFound, hLoc]

/-- **Cross-Module `local` Visibility Barrier (Qualified)**: when a sibling
    module is open in `ws`, a `local` (`isLocal = true`) qualified member NEVER
    leaks across module boundaries. -/
theorem resolveImportedQual_local_blocked
    (ws : WorkspaceEnv) (imp : DocImportEntry) (q m : SymName)
    (sibScope : DocModuleScope) (sym : DocSymbolEntry)
    (hOpen : ws imp.modPath = some sibScope)
    (hFound : findQualEntry q m sibScope.qualifiedSymbols = some sym)
    (hLoc : sym.isLocal = true) :
    resolveImportedQual ws imp q m = none := by
  simp [resolveImportedQual, hOpen, hFound, hLoc]

/-- **Resolver Determinism Theorem**: `resolveDocLink` is a pure, deterministic
    function of `(scope, ws, occ)`. -/
theorem resolveDocLink_deterministic
    {s₁ s₂ : DocModuleScope} {w₁ w₂ : WorkspaceEnv} {o₁ o₂ : DocLinkOcc}
    (hs : s₁ = s₂) (hw : w₁ = w₂) (ho : o₁ = o₂) :
    resolveDocLink s₁ w₁ o₁ = resolveDocLink s₂ w₂ o₂ := by
  subst hs; subst hw; subst ho; rfl

/-! ============================================================================
    PART 4 — LSP F12 Go-to-Definition, LSP Hover & HTML Docgen Target Identity
    ============================================================================ -/

/-- LSP 3.17 `LocationLink` payload returned by F12 go-to-definition. -/
structure LspLocationLink where
  origin : Span
  target : TargetLocation
  deriving DecidableEq, Repr

/-- LSP `textDocument/hover` payload carrying formatted Markdown and canonical target. -/
structure LspHoverPayload where
  name     : SymName
  kind     : SymbolKind
  markdown : String
  target   : TargetLocation
  deriving DecidableEq, Repr

/-- Canonical hover Markdown formatter mirroring `format_symbol_hover_md`. -/
def formatHoverMarkdown (sym : DocSymbolEntry) : String :=
  let base := "```zed\n" ++ sym.signatureLine ++ "\n```"
  match sym.docSummary with
  | none     => base
  | some doc => base ++ "\n\n" ++ doc

/-- HTML docgen anchor ID formatter mirroring `doc_symbol_anchor_id`. -/
def formatHtmlAnchor (ownerSlug : String) (sym : DocSymbolEntry) : String :=
  match sym.kind with
  | .parameter => ownerSlug ++ "-param-" ++ sym.name
  | .typeParam => ownerSlug ++ "-tparam-" ++ sym.name
  | .field     => ownerSlug ++ "-field-" ++ sym.name
  | _          => "item-" ++ sym.kind.anchorSlug ++ "-" ++ sym.name

/-- HTML docgen resolved hyperlink target carrying the canonical `TargetLocation`
    and rendered HTML `href` anchor. -/
structure HtmlDocLink where
  origin   : Span
  target   : TargetLocation
  anchorId : String
  href     : String
  deriving DecidableEq, Repr

/-- **LSP F12 Go-to-Definition** on a scanned doc-comment occurrence. -/
def lspGotoDefinition (scope : DocModuleScope) (ws : WorkspaceEnv) (occ : DocLinkOcc) :
    Option LspLocationLink :=
  match resolveDocLink scope ws occ with
  | none     => none
  | some sym => some { origin := occ.span, target := sym.loc }

/-- **LSP Hover** on a scanned doc-comment occurrence. -/
def lspHover (scope : DocModuleScope) (ws : WorkspaceEnv) (occ : DocLinkOcc) :
    Option LspHoverPayload :=
  match resolveDocLink scope ws occ with
  | none     => none
  | some sym =>
    some { name := sym.name
           kind := sym.kind
           markdown := formatHoverMarkdown sym
           target := sym.loc }

/-- **HTML Docgen Link Resolver** on a scanned doc-comment occurrence,
    sharing `resolveDocLink` directly (mirroring `render_scanned_link` in
    `doc_html_links.zed`). -/
def htmlDocgenLink (scope : DocModuleScope) (ws : WorkspaceEnv)
    (ownerSlug : String) (pageHref : Uri → String) (occ : DocLinkOcc) :
    Option HtmlDocLink :=
  match resolveDocLink scope ws occ with
  | none     => none
  | some sym =>
    let anc := formatHtmlAnchor ownerSlug sym
    let href :=
      if sym.loc.uri == scope.uri then "#" ++ anc
      else pageHref sym.loc.uri ++ "#" ++ anc
    some { origin := occ.span, target := sym.loc, anchorId := anc, href := href }

/-- **LSP F12 / LSP Hover Exact Target Agreement**:
    For every scope, workspace, and doc link occurrence, F12 and Hover resolve
    to the exact same `Option TargetLocation`. -/
theorem lsp_f12_hover_target_agreement
    (scope : DocModuleScope) (ws : WorkspaceEnv) (occ : DocLinkOcc) :
    (lspGotoDefinition scope ws occ).map LspLocationLink.target =
      (lspHover scope ws occ).map LspHoverPayload.target := by
  unfold lspGotoDefinition lspHover
  cases resolveDocLink scope ws occ <;> rfl

/-- **LSP F12 / HTML Docgen Exact Target Identity**:
    For every scope, workspace, owner slug, page href map, and doc link
    occurrence, LSP F12 and HTML docgen resolve to the exact same
    `Option TargetLocation`. -/
theorem lsp_f12_html_docgen_target_identity
    (scope : DocModuleScope) (ws : WorkspaceEnv)
    (ownerSlug : String) (pageHref : Uri → String) (occ : DocLinkOcc) :
    (lspGotoDefinition scope ws occ).map LspLocationLink.target =
      (htmlDocgenLink scope ws ownerSlug pageHref occ).map HtmlDocLink.target := by
  unfold lspGotoDefinition htmlDocgenLink
  cases resolveDocLink scope ws occ <;> rfl

/-- **LSP Hover / HTML Docgen Exact Target Identity**:
    For every scope, workspace, owner slug, page href map, and doc link
    occurrence, LSP Hover and HTML docgen resolve to the exact same
    `Option TargetLocation`. -/
theorem lsp_hover_html_docgen_target_identity
    (scope : DocModuleScope) (ws : WorkspaceEnv)
    (ownerSlug : String) (pageHref : Uri → String) (occ : DocLinkOcc) :
    (lspHover scope ws occ).map LspHoverPayload.target =
      (htmlDocgenLink scope ws ownerSlug pageHref occ).map HtmlDocLink.target := by
  rw [← lsp_f12_hover_target_agreement]
  exact lsp_f12_html_docgen_target_identity scope ws ownerSlug pageHref occ

/-- **Origin Span Exact Parity**: whenever LSP F12 and HTML docgen resolve a
    link, both preserve the exact same `[symbol]` origin span. -/
theorem lsp_f12_html_docgen_origin_identity
    (scope : DocModuleScope) (ws : WorkspaceEnv)
    (ownerSlug : String) (pageHref : Uri → String) (occ : DocLinkOcc) :
    (lspGotoDefinition scope ws occ).map LspLocationLink.origin =
      (htmlDocgenLink scope ws ownerSlug pageHref occ).map HtmlDocLink.origin := by
  unfold lspGotoDefinition htmlDocgenLink
  cases resolveDocLink scope ws occ <;> rfl

/-- Document-level LSP F12 target pipeline. -/
def docPipelineF12 (scope : DocModuleScope) (ws : WorkspaceEnv)
    (lines : List DocLineItem) : List (Option TargetLocation) :=
  (scanDocLines lines).map (fun occ => (lspGotoDefinition scope ws occ).map LspLocationLink.target)

/-- Document-level LSP Hover target pipeline. -/
def docPipelineHover (scope : DocModuleScope) (ws : WorkspaceEnv)
    (lines : List DocLineItem) : List (Option TargetLocation) :=
  (scanDocLines lines).map (fun occ => (lspHover scope ws occ).map LspHoverPayload.target)

/-- Document-level HTML Docgen target pipeline. -/
def docPipelineHtml (scope : DocModuleScope) (ws : WorkspaceEnv)
    (ownerSlug : String) (pageHref : Uri → String)
    (lines : List DocLineItem) : List (Option TargetLocation) :=
  (scanDocLines lines).map
    (fun occ => (htmlDocgenLink scope ws ownerSlug pageHref occ).map HtmlDocLink.target)

/-- **Full-Document Triple Pipeline Target Identity**:
    Across any source document, LSP F12, LSP Hover, and HTML docgen produce
    identically ordered, element-wise identical `Option TargetLocation` lists! -/
theorem triple_pipeline_document_parity
    (scope : DocModuleScope) (ws : WorkspaceEnv)
    (ownerSlug : String) (pageHref : Uri → String)
    (lines : List DocLineItem) :
    docPipelineF12 scope ws lines = docPipelineHover scope ws lines ∧
    docPipelineF12 scope ws lines = docPipelineHtml scope ws ownerSlug pageHref lines := by
  unfold docPipelineF12 docPipelineHover docPipelineHtml
  constructor
  · apply List.map_congr_left
    intro occ _
    exact lsp_f12_hover_target_agreement scope ws occ
  · apply List.map_congr_left
    intro occ _
    exact lsp_f12_html_docgen_target_identity scope ws ownerSlug pageHref occ

/-- **End-to-End Fenced-Block Exclusion Across All Three Consumers**:
    Adding any fenced code block (```` ``` ```` or `~~~`) anywhere outside an
    active fence leaves LSP F12, LSP Hover, and HTML docgen target lists
    completely unchanged. -/
theorem triple_pipeline_fenced_exclusion
    (scope : DocModuleScope) (ws : WorkspaceEnv)
    (ownerSlug : String) (pageHref : Uri → String)
    (pre body post : List DocLineItem)
    (ch : FenceChar) (w w' : Nat)
    (hw : 3 ≤ w) (hw' : w ≤ w')
    (hpreOutside : (scanDocLinesAux .outside pre).1 = .outside)
    (hbody : ∀ item, item ∈ body → staysInsideFence ch w item) :
    docPipelineF12 scope ws (pre ++ [.fenceOpen ch w] ++ body ++ [.fenceClose ch w'] ++ post) =
      docPipelineF12 scope ws (pre ++ post) ∧
    docPipelineHover scope ws (pre ++ [.fenceOpen ch w] ++ body ++ [.fenceClose ch w'] ++ post) =
      docPipelineHover scope ws (pre ++ post) ∧
    docPipelineHtml scope ws ownerSlug pageHref
        (pre ++ [.fenceOpen ch w] ++ body ++ [.fenceClose ch w'] ++ post) =
      docPipelineHtml scope ws ownerSlug pageHref (pre ++ post) := by
  have hscan := scanDocLines_fenced_block_excluded pre body post ch w w' hw hw' hpreOutside hbody
  refine ⟨?_, ?_, ?_⟩
  · unfold docPipelineF12; rw [hscan]
  · unfold docPipelineHover; rw [hscan]
  · unfold docPipelineHtml; rw [hscan]

/-! ============================================================================
    PART 5 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Sample location for a parameter `x`. -/
def sampleParamLoc : TargetLocation :=
  { uri := "file:///src/demo.zed", line := 5, col := 8, startByte := 80, endByte := 81 }

/-- Sample location for a top-level function `x` shadowed by the parameter. -/
def sampleTopLoc : TargetLocation :=
  { uri := "file:///src/demo.zed", line := 1, col := 0, startByte := 10, endByte := 25 }

/-- Sample parameter symbol `x`. -/
def sampleParamSym : DocSymbolEntry :=
  { name := "x"
    kind := .parameter
    signatureLine := "parameter x: int"
    docSummary := some "Input value."
    loc := sampleParamLoc
    isLocal := true }

/-- Sample top-level symbol `x`. -/
def sampleTopSym : DocSymbolEntry :=
  { name := "x"
    kind := .function
    signatureLine := "function x -> int"
    docSummary := some "Top-level x."
    loc := sampleTopLoc
    isLocal := false }

/-- Sample private (`local`) symbol in a sibling module. -/
def samplePrivateSibSym : DocSymbolEntry :=
  { name := "secret"
    kind := .function
    signatureLine := "function secret -> int"
    docSummary := none
    loc := { uri := "file:///src/sib.zed", line := 2, col := 0, startByte := 20, endByte := 40 }
    isLocal := true }

/-- Buggy outermost-first lookup (reverses the scope stack). -/
def buggyOutermostLookup (want : SymName) (stk : LexicalScopeStack) : Option DocSymbolEntry :=
  lookupStack want stk.reverse

/-- **Negative Control 1**: an outermost-first lookup violates innermost-scope
    shadowing by resolving to `sampleTopSym` instead of `sampleParamSym`. -/
theorem neg_ctrl_outermost_lookup_breaks_shadowing :
    ¬ (buggyOutermostLookup "x" [[sampleParamSym], [sampleTopSym]] = some sampleParamSym) := by
  decide

/-- Buggy scanner that ignores fenced code blocks. -/
def buggyNaiveScanDocLines : List DocLineItem → List DocLinkOcc
  | [] => []
  | item :: rest =>
    let tail := buggyNaiveScanDocLines rest
    match item with
    | .docLine k _ blk segs => scanInlineSegs k blk segs ++ tail
    | _ => tail

/-- Sample span inside a fenced code block. -/
def sampleFenceSpan : Span :=
  { line := 3, startCol := 4, endCol := 7, startByte := 40, endByte := 43 }

/-- **Negative Control 2**: a naive scanner that ignores fence state falsely
    extracts `[x]` from inside a fenced code block (whereas `scanDocLines` emits `[]`). -/
theorem neg_ctrl_naive_scanner_leaks_fenced_code :
    let doc := [
      DocLineItem.fenceOpen .backtick 3,
      DocLineItem.docLine .itemDoc 3 (some 4) [.symRef sampleFenceSpan (.rawUnqual "x")],
      DocLineItem.fenceClose .backtick 3
    ]
    ¬ (buggyNaiveScanDocLines doc = []) ∧ scanDocLines doc = [] := by
  constructor
  · decide
  · rfl

/-- Buggy inline scanner that extracts trapped references from inline code spans `` `...` ``. -/
def buggyNaiveInlineScan (k : DocCommentKind) (blk : Option LineNo) :
    List InlineSeg → List DocLinkOcc
  | [] => []
  | seg :: rest =>
    let tail := buggyNaiveInlineScan k blk rest
    match seg with
    | .symRef sp raw =>
      { span := sp, target := normalizeTarget raw, kind := k, docBlockEndLine := blk } :: tail
    | .inlineCode _ trapped =>
      trapped.map (fun (sp, raw) =>
        { span := sp, target := normalizeTarget raw, kind := k, docBlockEndLine := blk }) ++ tail
    | _ => tail

/-- **Negative Control 3**: a naive inline scanner that descends into backtick
    code spans falsely extracts `[x]` from `` `[x]` `` (whereas `scanInlineSegs` emits `[]`). -/
theorem neg_ctrl_naive_scanner_leaks_inline_code :
    let segs := [InlineSeg.inlineCode 1 [(sampleFenceSpan, .rawUnqual "x")]]
    ¬ (buggyNaiveInlineScan .itemDoc (some 4) segs = []) ∧
      scanInlineSegs .itemDoc (some 4) segs = [] := by
  constructor
  · decide
  · rfl

/-- **Negative Control 4**: a `local` symbol in an open sibling module cannot
    be resolved via selective import (fails closed to `none`). -/
theorem neg_ctrl_private_sibling_blocked :
    let sibScope : DocModuleScope :=
      { uri := "file:///src/sib.zed"
        decls := []
        topSymbols := [samplePrivateSibSym]
        qualifiedSymbols := []
        atoms := []
        imports := [] }
    let ws : WorkspaceEnv := fun mp => if mp == ["sib"] then some sibScope else none
    let imp : DocImportEntry :=
      { isSelective := true
        modPath := ["sib"]
        itemName := "secret"
        loc := { uri := "file:///src/demo.zed", line := 0, col := 0, startByte := 0, endByte := 15 } }
    ¬ (resolveImportedUnqual ws imp "secret" = some samplePrivateSibSym) ∧
      resolveImportedUnqual ws imp "secret" = none := by
  constructor
  · decide
  · rfl

/-! ============================================================================
    PART 6 — Kernel-Checked Executable Positive Witnesses (`rfl`)
    ============================================================================ -/

/-- Witness declaration scope: `fn compute(x: int)` starting at line 5, shadowing top-level `x`. -/
def witnessDeclScope : DocDeclScope :=
  { declStartLine := 5
    declEndLine := 10
    name := "compute"
    params := [sampleParamSym]
    locals := []
    typeParams := []
    fields := []
    atoms := [] }

/-- Witness module scope containing both top-level `x` and `compute(x)`. -/
def witnessModuleScope : DocModuleScope :=
  { uri := "file:///src/demo.zed"
    decls := [witnessDeclScope]
    topSymbols := [sampleTopSym]
    qualifiedSymbols := []
    atoms := []
    imports := [] }

/-- Witness spans for module doc (`//!`) and item doc (`///`). -/
def witnessSpanMod : Span :=
  { line := 0, startCol := 4, endCol := 7, startByte := 4, endByte := 7 }

def witnessSpanItem : Span :=
  { line := 4, startCol := 4, endCol := 7, startByte := 60, endByte := 63 }

/-- Witness document combining:
    - Line 0: `//!` module doc referencing `[x]` (resolves to top-level `x`)
    - Line 1: `///` item doc with inline code `` `[x]` ``, `[x](https://zed.dev)`, `\[x]` (all skipped)
    - Line 2: opening ```` ``` ```` fence
    - Line 3: fenced `[x]` (skipped)
    - Line 4: closing ```` ``` ```` fence
    - Line 4 (prose after fence): `///` item doc referencing `[x]` (resolves to param `x`, shadowing top-level `x`) -/
def witnessDocument : List DocLineItem :=
  [ .docLine .moduleDoc 0 none [.symRef witnessSpanMod (.rawUnqual "x")]
  , .docLine .itemDoc 1 (some 4)
      [ .inlineCode 1 [(sampleFenceSpan, .rawUnqual "x")]
      , .mdExternalLink "x" "https://zed.dev"
      , .escapedBracket "x" ]
  , .fenceOpen .backtick 3
  , .docLine .itemDoc 3 (some 4) [.symRef sampleFenceSpan (.rawUnqual "x")]
  , .fenceClose .backtick 3
  , .docLine .itemDoc 4 (some 4) [.symRef witnessSpanItem (.rawUnqual "x")]
  ]

def emptyWs : WorkspaceEnv := fun _ => none

/-- Witness: `scanDocLines` extracts ONLY the 2 real prose links (skipping inline code,
    Markdown external link, escaped bracket, and fenced code block). -/
theorem witness_scan_extracts_only_real_links :
    (scanDocLines witnessDocument).length = 2 :=
  rfl

/-- Witness: `//!` module doc `[x]` resolves to `sampleTopLoc`, while `///` item
    doc `[x]` resolves to `sampleParamLoc` (innermost-scope shadowing), and all
    three pipelines (LSP F12, LSP Hover, HTML docgen) produce the EXACT same
    target list `[some sampleTopLoc, some sampleParamLoc]`. -/
theorem witness_triple_pipeline_exact_targets :
    docPipelineF12 witnessModuleScope emptyWs witnessDocument =
      [some sampleTopLoc, some sampleParamLoc] ∧
    docPipelineHover witnessModuleScope emptyWs witnessDocument =
      [some sampleTopLoc, some sampleParamLoc] ∧
    docPipelineHtml witnessModuleScope emptyWs "fn-compute" id witnessDocument =
      [some sampleTopLoc, some sampleParamLoc] :=
  ⟨rfl, rfl, rfl⟩

/-! ============================================================================
    PART 7 — Master Soundness Theorem & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- **Master Soundness Theorem (`lsp_doc_comment_link_resolution_sound`)**:
    Certifies all four core properties of structured doc-comment `[symbol]`
    hyperlink resolution in ZedPL/zedc:
    1. **Determinism**: Both the doc-comment scanner (`scanDocLines`) and the
       lexical resolver (`resolveDocLink`) are pure deterministic functions.
    2. **Innermost-Scope Shadowing & Visibility**: General lexical scope stacks
       resolve innermost-first; item parameters shadow all outer scopes; owner
       atoms shadow module atoms; local qualified symbols shadow imports; and
       `local` symbols in open sibling modules never leak across module boundaries.
    3. **Fenced & Inline Code Exclusion**: Any fenced code block (```` ``` ````
       or `~~~`) and any inline code span (`` `...` ``) is completely skipped by
       the scanner and never emits a target in LSP F12, LSP Hover, or HTML docgen.
    4. **LSP F12 / LSP Hover / HTML Docgen Target Identity**: Every scanned link
       and every full document produces identical `Option TargetLocation` targets
       across LSP F12 go-to-definition, LSP Hover, and HTML docgen. -/
theorem lsp_doc_comment_link_resolution_sound :
    -- (1) Determinism of scanning and resolution
    (∀ l₁ l₂ : List DocLineItem, l₁ = l₂ → scanDocLines l₁ = scanDocLines l₂) ∧
    (∀ (s₁ s₂ : DocModuleScope) (w₁ w₂ : WorkspaceEnv) (o₁ o₂ : DocLinkOcc),
      s₁ = s₂ → w₁ = w₂ → o₁ = o₂ → resolveDocLink s₁ w₁ o₁ = resolveDocLink s₂ w₂ o₂) ∧
    -- (2) Innermost-scope shadowing (general stack, params, atoms, qualified) + visibility barrier
    (∀ (want : SymName) (inner : ScopeFrame) (outer : LexicalScopeStack) (sym : DocSymbolEntry),
      findSymInFrame want inner = some sym →
      lookupStack want (inner :: outer) = some sym) ∧
    (∀ (scope : DocModuleScope) (d : DocDeclScope) (ws : WorkspaceEnv)
       (inBody : Bool) (name : SymName) (p : DocSymbolEntry),
      findSymInFrame name d.params = some p →
      resolveUnqualified scope (some d) ws inBody name = some p) ∧
    (∀ (scope : DocModuleScope) (d : DocDeclScope) (atom : SymName) (a : DocSymbolEntry),
      findSymInFrame atom d.atoms = some a →
      resolveAtom scope (some d) atom = some a) ∧
    (∀ (ws : WorkspaceEnv) (imp : DocImportEntry) (symName : SymName)
       (sibScope : DocModuleScope) (sym : DocSymbolEntry),
      ws imp.modPath = some sibScope →
      findSymInFrame symName sibScope.topSymbols = some sym →
      sym.isLocal = true →
      resolveImportedUnqual ws imp symName = none) ∧
    -- (3) Inline code span & fenced code block exclusion soundness
    (∀ (k : DocCommentKind) (blk : Option LineNo) (w : Nat) (trapped : List (Span × RawTarget)),
      scanInlineSegs k blk [.inlineCode w trapped] = []) ∧
    (∀ (pre body post : List DocLineItem) (ch : FenceChar) (w w' : Nat),
      3 ≤ w → w ≤ w' →
      (scanDocLinesAux .outside pre).1 = .outside →
      (∀ item, item ∈ body → staysInsideFence ch w item) →
      scanDocLines (pre ++ [.fenceOpen ch w] ++ body ++ [.fenceClose ch w'] ++ post) =
        scanDocLines (pre ++ post)) ∧
    -- (4) Exact target identity across LSP F12, LSP Hover, and HTML docgen
    (∀ (scope : DocModuleScope) (ws : WorkspaceEnv)
       (ownerSlug : String) (pageHref : Uri → String) (lines : List DocLineItem),
      docPipelineF12 scope ws lines = docPipelineHover scope ws lines ∧
      docPipelineF12 scope ws lines = docPipelineHtml scope ws ownerSlug pageHref lines) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h; exact scanDocLines_deterministic h
  · intro _ _ _ _ _ _ hs hw ho; exact resolveDocLink_deterministic hs hw ho
  · intro want inner outer sym h; exact lookupStack_innermost_shadows want inner outer sym h
  · intro scope d ws inBody name p hp
    exact resolveUnqualified_param_shadows_all scope d ws inBody name p hp
  · intro scope d atom a ha; exact resolveAtom_owner_shadows_module scope d atom a ha
  · intro ws imp symName sibScope sym hOpen hFound hLoc
    exact resolveImportedUnqual_local_blocked ws imp symName sibScope sym hOpen hFound hLoc
  · intro k blk w trapped; exact scanInlineSegs_skips_inlineCode k blk w trapped
  · intro pre body post ch w w' hw hw' hpre hbody
    exact scanDocLines_fenced_block_excluded pre body post ch w w' hw hw' hpre hbody
  · intro scope ws ownerSlug pageHref lines
    exact triple_pipeline_document_parity scope ws ownerSlug pageHref lines

#print axioms ZedVerify.LspDocCommentLinkResolutionSound.lsp_doc_comment_link_resolution_sound

end ZedVerify.LspDocCommentLinkResolutionSound
