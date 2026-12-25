/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Structured Doc-Comment `[symbol]` Hyperlink Resolution in Zed LSP & HTML Doc Compiler
  — Lexical Scope Resolution, Zero Dangling Targets & Go-to-Definition / Hover Consistency
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/LspDocCommentSymbolLinkSound.lean
  Mirrors:
    - zed/tooling/lsp_handlers/doc_links.zed
        (`DocLinkSpan`, `DocSymDef`, `is_valid_doc_link_name`, `dl_classify_doc_line`,
         `dl_is_ref_def_line`, `dl_scan_doc_line`, `extract_doc_links`,
         `dl_bsearch_link`, `doc_link_at_offset`, `doc_link_at_line_col`,
         `resolve_doc_link_target`, `format_doc_link_hover`)
    - zed/tooling/lsp_handlers/doc_dispatch.zed
        (`DocItemParams`, `LspDocContext`, `LspHoverResult`, `LspDefResult`,
         `dd_params_for_link`, `lsp_definition_with_docs`,
         `lsp_definition_sealed_with_docs`, `lsp_hover_with_docs`,
         `lsp_hover_sealed_with_docs`, `lsp_definition_at_line_col`,
         `lsp_hover_at_line_col`)
    - zed/tooling/doc_cover/doc_html_links.zed
        (`BrokenDocLink`, `DocHtmlResult`, `html_escape_doc`, `is_safe_href`,
         `normalize_owner_anchor`, `render_param_link`, `render_sym_link`,
         `render_doc_comment_html`, `doc_html_deny_warnings_exit_code`)
    - zed/tooling/doc_cover/doc_gen.zed
        (`dg_build_scope_maps`, `dg_render_param_anchors`, `doc_render_html_with_scope`)
    - zed/tooling/doc_cover/api_site_gen.zed
        (`item_anchor_id`, `index_mod_items`, `render_item_card`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Character Predicates, Link-Name Validation & Doc-Line Classification
    Part 2 — Structured Doc-Comment Scanner Operational Semantics & Cursor Lookup
    Part 3 — Lexical Scope Model, Precedence Hierarchy & Big-Step Resolution Semantics
    Part 4 — HTML Doc Compiler, Anchor Registry, Escaping & Zero-Dangling-Target Proofs
    Part 5 — LSP Go-To-Definition & Hover Operational Semantics (Unsealed & Sealed)
    Part 6 — Go-To-Definition / Hover Consistency & Cross-Compiler LSP <-> HTML Equivalence
    Part 7 — Executable Negative-Control Counterexample Theorems
    Part 8 — Kernel-Checked Executable Positive Witnesses
    Part 9 — Zero-Trust Foundation Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/LspDocCommentSymbolLinkSound.lean
-/

namespace ZedVerify.LspDocCommentSymbolLinkSound

/-! ============================================================================
    PART 1 — Character Predicates, Link-Name Validation & Doc-Line Classification
    ============================================================================ -/

/-- ASCII horizontal whitespace (`' '` or `'\t'`). Mirrors `dl_is_ws`. -/
def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t'

/-- ASCII uppercase letter `'A'..'Z'`. -/
def isUpper (c : Char) : Bool :=
  'A'.toNat ≤ c.toNat && c.toNat ≤ 'Z'.toNat

/-- ASCII lowercase letter `'a'..'z'`. -/
def isLower (c : Char) : Bool :=
  'a'.toNat ≤ c.toNat && c.toNat ≤ 'z'.toNat

/-- ASCII alphabetic character. Mirrors `is_ascii_alpha`. -/
def isAsciiAlpha (c : Char) : Bool :=
  isUpper c || isLower c

/-- ASCII decimal digit `'0'..'9'`. -/
def isAsciiDigit (c : Char) : Bool :=
  '0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat

/-- Identifier start character (`[A-Za-z_]`). Mirrors `dl_is_ident_start` / `is_ident_start`. -/
def isIdentStart (c : Char) : Bool :=
  isAsciiAlpha c || c == '_'

/-- Identifier continuation character (`[A-Za-z0-9_]`). Mirrors `dl_is_ident_cont`. -/
def isIdentCont (c : Char) : Bool :=
  isIdentStart c || isAsciiDigit c

/-- ASCII case-folding to lowercase. Mirrors `ascii_lower`. -/
def asciiLower (c : Char) : Char :=
  if isUpper c then Char.ofNat (c.toNat + 32) else c

/-- Classification of a source line for doc-comment scanning. Mirrors `dl_classify_doc_line`. -/
inductive DocCommentKind where
  | nonDoc    : DocCommentKind
  | itemDoc   : DocCommentKind
  | moduleDoc : DocCommentKind
  deriving DecidableEq, Repr

/-- Drop leading ASCII horizontal whitespace (`' '`, `'\t'`). -/
def skipWsChars : List Char → List Char
  | [] => []
  | c :: rest => if isWs c then skipWsChars rest else c :: rest

/-- Count length of a leading run of character `ch`. -/
def countRunChars (ch : Char) : List Char → Nat
  | [] => 0
  | c :: rest => if c == ch then 1 + countRunChars ch rest else 0

/-- Drop a leading run of character `ch`. -/
def dropRunChars (ch : Char) : List Char → List Char
  | [] => []
  | c :: rest => if c == ch then dropRunChars ch rest else c :: rest

/-- Classify a source line into `(DocCommentKind, contentChars)`.
    Mirrors `dl_classify_doc_line`:
    - `//!...` -> `(moduleDoc, rest)`
    - `///...` (where 4th char is not `'/'`) -> `(itemDoc, rest)`
    - `////...` or non-comment -> `(nonDoc, trimmed)`. -/
def classifyDocLineTrimmed (p : List Char) : DocCommentKind × List Char :=
  match p with
  | '/' :: '/' :: '!' :: rest => (.moduleDoc, rest)
  | '/' :: '/' :: '/' :: rest =>
    match rest with
    | '/' :: _ => (.nonDoc, p)
    | _ => (.itemDoc, rest)
  | _ => (.nonDoc, p)

def classifyDocLineChars (cs : List Char) : DocCommentKind × List Char :=
  classifyDocLineTrimmed (skipWsChars cs)

/-- Validate dot-separated identifier segments (`ident`, `pkg.ident`, `Type.method`).
    `segStart = true` means we expect an `isIdentStart` next. -/
def validDotPathLoop : List Char → Bool → Bool
  | [], segStart => !segStart
  | c :: rest, segStart =>
    if c == '.' then
      if segStart then false else validDotPathLoop rest true
    else if segStart then
      if isIdentStart c then validDotPathLoop rest false else false
    else
      if isIdentCont c then validDotPathLoop rest false else false

/-- Validate `#atom` identifier suffix after `'#'`. -/
def validAtomTail : List Char → Bool
  | [] => false
  | c :: rest => isIdentStart c && rest.all isIdentCont

/-- LSP doc-link name validator: `ident`, `pkg.ident`, `Type.method`, or `#atom`.
    Mirrors `is_valid_doc_link_name`. -/
def isValidDocLinkNameChars : List Char → Bool
  | [] => false
  | c :: rest =>
    if c == '#' then validAtomTail rest
    else validDotPathLoop (c :: rest) true

/-- String wrapper for `isValidDocLinkNameChars`. -/
def isValidDocLinkName (s : String) : Bool :=
  isValidDocLinkNameChars s.toList

/-- HTML doc compiler symbol-reference validator: `ident`, `Mod.sym`, `pkg.Mod.sym`.
    Mirrors `is_valid_sym_ref` in `doc_html_links.zed`. -/
def isValidHtmlSymRefChars : List Char → Bool
  | [] => false
  | cs => validDotPathLoop cs true

/-- String wrapper for `isValidHtmlSymRefChars`. -/
def isValidHtmlSymRef (s : String) : Bool :=
  isValidHtmlSymRefChars s.toList

/-- True iff `cs` is a Markdown fenced-code toggle (` ``` ` or `~~~` with optional leading spaces). -/
def isFenceToggleChars (cs : List Char) : Bool :=
  let p := skipWsChars cs
  countRunChars '`' p ≥ 3 || countRunChars '~' p ≥ 3

/-- Helper for `isRefDefLineChars`: after opening `'['`, scan for `']'` followed by `':'`. -/
def hasRefDefColonAfter (seenNonEmpty : Bool) : List Char → Bool
  | [] => false
  | ']' :: ':' :: _ => seenNonEmpty
  | ']' :: _ => false
  | '[' :: _ => false
  | '\\' :: _ => false
  | _ :: rest => hasRefDefColonAfter true rest

/-- True iff a doc-comment line is a Markdown reference-link definition (`[label]: url`).
    Mirrors `dl_is_ref_def_line`. -/
def isRefDefLineChars (cs : List Char) : Bool :=
  match skipWsChars cs with
  | '[' :: rest => hasRefDefColonAfter false rest
  | _ => false

/-! ### Part 1 Lemmas & Theorems -/

theorem isIdentStart_implies_isIdentCont (c : Char) (h : isIdentStart c = true) :
    isIdentCont c = true := by
  simp [isIdentCont, h]

theorem isIdentStart_hash_false : isIdentStart '#' = false := by decide
theorem isIdentStart_dot_false : isIdentStart '.' = false := by decide
theorem isIdentCont_dot_false : isIdentCont '.' = false := by decide
theorem isIdentCont_hash_false : isIdentCont '#' = false := by decide

theorem isValidDocLinkName_empty : isValidDocLinkName "" = false := by rfl

theorem isValidHtmlSymRef_empty : isValidHtmlSymRef "" = false := by rfl

theorem isValidDocLinkName_leading_dot (rest : List Char) :
    isValidDocLinkNameChars ('.' :: rest) = false := by
  simp [isValidDocLinkNameChars, validDotPathLoop]

theorem isValidDocLinkName_hash_only :
    isValidDocLinkNameChars ['#'] = false := by rfl

theorem validDotPathLoop_false_on_trailing_dot :
    ∀ cs, validDotPathLoop (cs ++ ['.']) true = false := by
  intro cs
  suffices h : ∀ (b : Bool), validDotPathLoop (cs ++ ['.']) b = false from h true
  induction cs with
  | nil =>
    intro b
    cases b <;> simp [validDotPathLoop]
  | cons c rest ih =>
    intro b
    simp only [List.cons_append, validDotPathLoop]
    split
    · split
      · rfl
      · exact ih true
    · split
      · split
        · exact ih false
        · rfl
      · split
        · exact ih false
        · rfl

theorem validDotPathLoop_false_on_double_dot :
    ∀ pre suf, validDotPathLoop (pre ++ '.' :: '.' :: suf) true = false := by
  intro pre suf
  suffices h : ∀ (b : Bool), validDotPathLoop (pre ++ '.' :: '.' :: suf) b = false from h true
  induction pre with
  | nil =>
    intro b
    cases b <;> simp [validDotPathLoop]
  | cons c rest ih =>
    intro b
    simp only [List.cons_append, validDotPathLoop]
    split
    · split
      · rfl
      · exact ih true
    · split
      · split
        · exact ih false
        · rfl
      · split
        · exact ih false
        · rfl

/-- Every valid HTML symbol reference is also a valid LSP doc-link name. -/
theorem isValidHtmlSymRef_implies_isValidDocLinkName (cs : List Char)
    (h : isValidHtmlSymRefChars cs = true) :
    isValidDocLinkNameChars cs = true := by
  cases cs with
  | nil => simp [isValidHtmlSymRefChars] at h
  | cons c rest =>
    cases hEq : (c == '#') with
    | true =>
      have hc : c = '#' := by simpa using hEq
      subst hc
      simp [isValidHtmlSymRefChars, validDotPathLoop, isIdentStart_hash_false] at h
    | false =>
      simp [isValidDocLinkNameChars, hEq]
      simpa [isValidHtmlSymRefChars] using h

/-- Exact characterization: for non-`#` names, LSP and HTML symbol-name validators agree identically. -/
theorem lsp_html_sym_name_equiv_non_atom (c : Char) (rest : List Char) (hNotHash : c ≠ '#') :
    isValidDocLinkNameChars (c :: rest) = isValidHtmlSymRefChars (c :: rest) := by
  have hEq : (c == '#') = false := by simpa using hNotHash
  simp [isValidDocLinkNameChars, isValidHtmlSymRefChars, hEq]

/-- Four slashes `////` is classified as `nonDoc`, never as `itemDoc`. -/
theorem classifyDocLine_four_slashes (rest : List Char) :
    (classifyDocLineChars ('/' :: '/' :: '/' :: '/' :: rest)).1 = .nonDoc := by
  simp [classifyDocLineChars, classifyDocLineTrimmed, skipWsChars, isWs]

/-- `//!` is classified as `moduleDoc`. -/
theorem classifyDocLine_module_doc (rest : List Char) :
    (classifyDocLineChars ('/' :: '/' :: '!' :: rest)).1 = .moduleDoc := by
  simp [classifyDocLineChars, classifyDocLineTrimmed, skipWsChars, isWs]

/-- `///` followed by non-`/` is classified as `itemDoc`. -/
theorem classifyDocLine_item_doc (c : Char) (rest : List Char) (h : c ≠ '/') :
    (classifyDocLineChars ('/' :: '/' :: '/' :: c :: rest)).1 = .itemDoc := by
  have hskip : skipWsChars ('/' :: '/' :: '/' :: c :: rest) = '/' :: '/' :: '/' :: c :: rest := by
    simp [skipWsChars, isWs]
  unfold classifyDocLineChars
  rw [hskip]
  simp only [classifyDocLineTrimmed]
  split
  · rename_i heq; injection heq with hc; exact absurd hc h
  · rfl

/-- Leading whitespace does not change doc-line classification. -/
theorem classifyDocLine_leading_space (cs : List Char) :
    classifyDocLineChars (' ' :: cs) = classifyDocLineChars cs := by
  simp [classifyDocLineChars, classifyDocLineTrimmed, skipWsChars, isWs]

theorem classifyDocLine_leading_tab (cs : List Char) :
    classifyDocLineChars ('\t' :: cs) = classifyDocLineChars cs := by
  simp [classifyDocLineChars, classifyDocLineTrimmed, skipWsChars, isWs]

/-! ============================================================================
    PART 2 — Structured Doc-Comment Scanner Operational Semantics & Cursor Lookup
    ============================================================================ -/

/-- Byte-accurate span and raw target name of a `[symbol]` link inside `///` or `//!`.
    Mirrors `DocLinkSpan` in `zed/tooling/lsp_handlers/doc_links.zed`. -/
structure DocLinkSpan where
  startByte   : Nat
  endByte     : Nat
  line        : Nat
  col         : Nat
  rawName     : String
  isModuleDoc : Bool
  deriving DecidableEq, Repr

/-- Well-formedness predicate for a single `DocLinkSpan`. -/
def DocLinkSpan.WellFormed (lk : DocLinkSpan) : Prop :=
  lk.startByte < lk.endByte ∧ isValidDocLinkName lk.rawName = true

/-- Strictly ordered, pairwise-disjoint invariant on a list of `DocLinkSpan`s. -/
def SpansSortedDisjoint : List DocLinkSpan → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.endByte ≤ b.startByte ∧ SpansSortedDisjoint (b :: rest)

/-- Helper lemma: `dropRunChars` length bound. -/
theorem dropRunChars_length_le (ch : Char) :
    ∀ cs, (dropRunChars ch cs).length + countRunChars ch cs = cs.length := by
  intro cs
  induction cs with
  | nil => simp [dropRunChars, countRunChars]
  | cons c rest ih =>
    simp only [dropRunChars, countRunChars]
    split
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]

/-- Structurally recursive helper to find closing backtick run of exact length `tickLen` in `cs`,
    advancing offset `pos`. Returns `(remainingChars, newPos)` if closed, or `none` if unclosed. -/
def skipCodeSpanBodyFuel (tickLen : Nat) : Nat → List Char → Nat → Option (List Char × Nat)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, c :: rest, pos =>
    if c == '`' then
      let run := 1 + countRunChars '`' rest
      let after := dropRunChars '`' rest
      if run == tickLen then
        some (after, pos + run)
      else
        skipCodeSpanBodyFuel tickLen fuel after (pos + run)
    else
      skipCodeSpanBodyFuel tickLen fuel rest (pos + 1)

/-- Find closing backtick run of exact length `tickLen` in `cs`, advancing offset `pos`. -/
def skipCodeSpanBody (tickLen : Nat) (cs : List Char) (pos : Nat) : Option (List Char × Nat) :=
  skipCodeSpanBodyFuel tickLen cs.length cs pos

/-- Scan inside `[...]` starting immediately after `'['`, stopping at `']'`.
    Rejects nested `'['`, `` '`' ``, or `'\\'`. Mirrors `dl_find_close_bracket`.
    Returns `some (innerChars, afterCloseBracket, closePos)` or `none`. -/
def scanCloseBracket : List Char → Nat → List Char → Option (List Char × List Char × Nat)
  | [], _, _ => none
  | c :: rest, pos, acc =>
    if c == ']' then
      some (acc.reverse, rest, pos)
    else if c == '[' || c == '`' || c == '\\' then
      none
    else
      scanCloseBracket rest (pos + 1) (c :: acc)

/-- Helper lemma: `scanCloseBracket` advances `pos` monotonically and shrinks remaining list. -/
theorem scanCloseBracket_spec :
    ∀ cs pos acc inner after closePos,
      scanCloseBracket cs pos acc = some (inner, after, closePos) →
      pos ≤ closePos ∧ after.length < cs.length ∧ closePos + 1 + after.length = pos + cs.length := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _ _ h; simp [scanCloseBracket] at h
  | cons c rest ih =>
    intro pos acc inner after closePos h
    simp only [scanCloseBracket] at h
    split at h
    · injection h with h1
      injection h1 with _ h2
      injection h2 with ha hp
      subst ha; subst hp
      simp only [List.length_cons]
      omega
    · split at h
      · simp at h
      · have ⟨h1, h2, h3⟩ := ih (pos + 1) (c :: acc) inner after closePos h
        simp only [List.length_cons]
        omega

/-- Helper lemma: `skipCodeSpanBodyFuel` preserves `pos + cs.length` and strictly shrinks `cs`. -/
theorem skipCodeSpanBodyFuel_spec (tickLen : Nat) :
    ∀ fuel cs pos after newPos,
      skipCodeSpanBodyFuel tickLen fuel cs pos = some (after, newPos) →
      pos < newPos ∧ after.length < cs.length ∧ newPos + after.length = pos + cs.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro cs pos after newPos h
    simp [skipCodeSpanBodyFuel] at h
  | succ fuel ih =>
    intro cs pos after newPos h
    cases cs with
    | nil => simp [skipCodeSpanBodyFuel] at h
    | cons c rest =>
      simp only [skipCodeSpanBodyFuel] at h
      split at h
      · have hrun := dropRunChars_length_le '`' rest
        split at h
        · injection h with h1
          injection h1 with ha hp
          subst ha; subst hp
          simp only [List.length_cons]
          omega
        · have ⟨h1, h2, h3⟩ := ih (dropRunChars '`' rest) (pos + (1 + countRunChars '`' rest)) after newPos h
          simp only [List.length_cons]
          omega
      · have ⟨h1, h2, h3⟩ := ih rest (pos + 1) after newPos h
        simp only [List.length_cons]
        omega

/-- Helper lemma: `skipCodeSpanBody` preserves `pos + cs.length` and strictly shrinks `cs`. -/
theorem skipCodeSpanBody_spec (tickLen : Nat) :
    ∀ cs pos after newPos,
      skipCodeSpanBody tickLen cs pos = some (after, newPos) →
      pos < newPos ∧ after.length < cs.length ∧ newPos + after.length = pos + cs.length := by
  intro cs pos after newPos h
  exact skipCodeSpanBodyFuel_spec tickLen cs.length cs pos after newPos h

/-- Structurally recursive scanner over one doc-comment line's content characters.
    Mirrors `dl_scan_doc_line`:
    - skips `\` + next char (escaped bracket)
    - skips inline code spans (matching backtick runs)
    - skips Markdown reference links `[text][ref]` and inline links `[text](url)`
    - emits `DocLinkSpan` for valid `[symbol]` links. -/
def scanDocContentFuel (lineIdx : Nat) (lineStart : Nat) (isModDoc : Bool) :
    Nat → List Char → Nat → List DocLinkSpan
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | fuel + 1, c :: rest, pos =>
    if c == '\\' then
      match rest with
      | [] => []
      | _ :: rest2 => scanDocContentFuel lineIdx lineStart isModDoc fuel rest2 (pos + 2)
    else if c == '`' then
      let run := 1 + countRunChars '`' rest
      let afterOpen := dropRunChars '`' rest
      match skipCodeSpanBody run afterOpen (pos + run) with
      | some (afterClose, newPos) =>
        scanDocContentFuel lineIdx lineStart isModDoc fuel afterClose newPos
      | none =>
        scanDocContentFuel lineIdx lineStart isModDoc fuel afterOpen (pos + run)
    else if c == '[' then
      match scanCloseBracket rest (pos + 1) [] with
      | none =>
        scanDocContentFuel lineIdx lineStart isModDoc fuel rest (pos + 1)
      | some (inner, afterRb, closePos) =>
        match afterRb with
        | '[' :: afterLb2 =>
          match scanCloseBracket afterLb2 (closePos + 2) [] with
          | some (_, afterRef, refClosePos) =>
            scanDocContentFuel lineIdx lineStart isModDoc fuel afterRef (refClosePos + 1)
          | none =>
            scanDocContentFuel lineIdx lineStart isModDoc fuel ('[' :: afterLb2) (closePos + 1)
        | '(' :: afterLp =>
          scanDocContentFuel lineIdx lineStart isModDoc fuel ('(' :: afterLp) (closePos + 1)
        | _ =>
          let raw := String.ofList inner
          let tail := scanDocContentFuel lineIdx lineStart isModDoc fuel afterRb (closePos + 1)
          if isValidDocLinkName raw then
            { startByte := pos
              endByte := closePos + 1
              line := lineIdx
              col := pos - lineStart
              rawName := raw
              isModuleDoc := isModDoc } :: tail
          else
            tail
    else
      scanDocContentFuel lineIdx lineStart isModDoc fuel rest (pos + 1)

/-- Line-content scanner supplied with sufficient fuel (`cs.length + 1`). -/
def scanDocContent (lineIdx : Nat) (lineStart : Nat) (isModDoc : Bool)
    (cs : List Char) (pos : Nat) : List DocLinkSpan :=
  scanDocContentFuel lineIdx lineStart isModDoc (cs.length + 1) cs pos

/-- Scan one doc-comment line, skipping Markdown reference-link definitions `[label]: url`. -/
def scanDocLine (lineIdx lineStart contentStart : Nat) (isModDoc : Bool) (content : List Char) :
    List DocLinkSpan :=
  if isRefDefLineChars content then []
  else scanDocContent lineIdx lineStart isModDoc content contentStart

/-- Multi-line source representation: each line carries its text and starting byte offset. -/
structure SourceLine where
  lineIdx   : Nat
  lineStart : Nat
  chars     : List Char
  deriving DecidableEq, Repr

/-- Extract all valid `[symbol]` links across a sequence of lines with fence-state tracking.
    Mirrors `extract_doc_links` in `doc_links.zed`. -/
def extractDocLinksLoop (inFence : Bool) : List SourceLine → List DocLinkSpan
  | [] => []
  | ln :: rest =>
    let (kind, content) := classifyDocLineChars ln.chars
    let contentStart := ln.lineStart + (ln.chars.length - content.length)
    match kind with
    | .nonDoc =>
      extractDocLinksLoop false rest
    | .itemDoc =>
      if isFenceToggleChars content then
        extractDocLinksLoop (!inFence) rest
      else if inFence then
        extractDocLinksLoop true rest
      else
        scanDocLine ln.lineIdx ln.lineStart contentStart false content ++
          extractDocLinksLoop false rest
    | .moduleDoc =>
      if isFenceToggleChars content then
        extractDocLinksLoop (!inFence) rest
      else if inFence then
        extractDocLinksLoop true rest
      else
        scanDocLine ln.lineIdx ln.lineStart contentStart true content ++
          extractDocLinksLoop false rest

/-- Top-level doc-link extractor starting outside any code fence. -/
def extractDocLinks (lines : List SourceLine) : List DocLinkSpan :=
  extractDocLinksLoop false lines

/-! ### Part 2 Scanner Invariants: Well-Formedness, Disjointness & Universal Exclusions -/

/-- Helper: every span emitted by `scanDocContentFuel` lies within `[pos, pos + cs.length]`,
    is well-formed (`startByte < endByte` and valid link name), and the list is sorted/disjoint. -/
theorem scanDocContentFuel_invariants (lineIdx lineStart : Nat) (isModDoc : Bool) :
    ∀ (fuel : Nat) (cs : List Char) (pos : Nat),
      let res := scanDocContentFuel lineIdx lineStart isModDoc fuel cs pos
      (∀ lk ∈ res, pos ≤ lk.startByte ∧ lk.endByte ≤ pos + cs.length ∧ lk.WellFormed) ∧
      SpansSortedDisjoint res := by
  intro fuel
  induction fuel with
  | zero =>
    intro cs pos
    simp [scanDocContentFuel, SpansSortedDisjoint]
  | succ fuel ih =>
    intro cs pos
    cases cs with
    | nil =>
      simp [scanDocContentFuel, SpansSortedDisjoint]
    | cons c rest =>
      simp only [scanDocContentFuel]
      split
      · cases rest with
        | nil => simp [SpansSortedDisjoint]
        | cons _ rest2 =>
          have ⟨hMem, hSort⟩ := ih rest2 (pos + 2)
          refine ⟨?_, hSort⟩
          intro lk hlk
          have ⟨h1, h2, h3⟩ := hMem lk hlk
          simp only [List.length_cons]
          exact ⟨by omega, by omega, h3⟩
      · split
        · have hrun := dropRunChars_length_le '`' rest
          cases hsp : skipCodeSpanBody (1 + countRunChars '`' rest) (dropRunChars '`' rest)
              (pos + (1 + countRunChars '`' rest)) with
          | none =>
            have ⟨hMem, hSort⟩ := ih (dropRunChars '`' rest) (pos + (1 + countRunChars '`' rest))
            refine ⟨?_, hSort⟩
            intro lk hlk
            have ⟨h1, h2, h3⟩ := hMem lk hlk
            simp only [List.length_cons]
            exact ⟨by omega, by omega, h3⟩
          | some pair =>
            rcases pair with ⟨afterClose, newPos⟩
            have hspec := skipCodeSpanBody_spec (1 + countRunChars '`' rest)
              (dropRunChars '`' rest) (pos + (1 + countRunChars '`' rest)) afterClose newPos hsp
            have ⟨hMem, hSort⟩ := ih afterClose newPos
            refine ⟨?_, hSort⟩
            intro lk hlk
            have ⟨h1, h2, h3⟩ := hMem lk hlk
            simp only [List.length_cons]
            exact ⟨by omega, by omega, h3⟩
        · split
          · cases hcb : scanCloseBracket rest (pos + 1) [] with
            | none =>
              have ⟨hMem, hSort⟩ := ih rest (pos + 1)
              refine ⟨?_, hSort⟩
              intro lk hlk
              have ⟨h1, h2, h3⟩ := hMem lk hlk
              simp only [List.length_cons]
              exact ⟨by omega, by omega, h3⟩
            | some triple =>
              rcases triple with ⟨inner, afterRb, closePos⟩
              have h1 := scanCloseBracket_spec rest (pos + 1) [] inner afterRb closePos hcb
              cases afterRb with
              | nil =>
                have ⟨hMem, hSort⟩ := ih [] (closePos + 1)
                dsimp only
                split
                · rename_i hval
                  constructor
                  · intro lk hlk
                    simp only [List.mem_cons] at hlk
                    rcases hlk with rfl | htl
                    · simp only [List.length_cons, List.length_nil] at h1 ⊢
                      exact ⟨Nat.le_refl _, by omega, ⟨by dsimp only; omega, hval⟩⟩
                    · have ⟨ha, hb, hw⟩ := hMem lk htl
                      simp only [List.length_cons, List.length_nil] at h1 ha hb ⊢
                      exact ⟨by omega, by omega, hw⟩
                  · cases htl : scanDocContentFuel lineIdx lineStart isModDoc fuel [] (closePos + 1) with
                    | nil => simp [SpansSortedDisjoint]
                    | cons b bs =>
                      rw [htl] at hMem hSort
                      have ⟨ha, _, _⟩ := hMem b (List.mem_cons_self ..)
                      exact ⟨ha, hSort⟩
                · refine ⟨?_, hSort⟩
                  intro lk hlk
                  have ⟨ha, hb, hw⟩ := hMem lk hlk
                  simp only [List.length_cons, List.length_nil] at h1 ha hb ⊢
                  exact ⟨by omega, by omega, hw⟩
              | cons c2 afterLb2 =>
                dsimp only
                by_cases hc2lb : c2 = '['
                · subst hc2lb
                  simp only []
                  cases hcb2 : scanCloseBracket afterLb2 (closePos + 2) [] with
                  | none =>
                    have ⟨hMem, hSort⟩ := ih ('[' :: afterLb2) (closePos + 1)
                    refine ⟨?_, hSort⟩
                    intro lk hlk
                    have ⟨ha, hb, hw⟩ := hMem lk hlk
                    simp only [List.length_cons] at h1 ha hb ⊢
                    exact ⟨by omega, by omega, hw⟩
                  | some triple2 =>
                    rcases triple2 with ⟨inner2, afterRef, refClosePos⟩
                    have h2 := scanCloseBracket_spec afterLb2 (closePos + 2) [] inner2 afterRef refClosePos hcb2
                    have ⟨hMem, hSort⟩ := ih afterRef (refClosePos + 1)
                    refine ⟨?_, hSort⟩
                    intro lk hlk
                    have ⟨ha, hb, hw⟩ := hMem lk hlk
                    simp only [List.length_cons] at h1 h2 ha hb ⊢
                    exact ⟨by omega, by omega, hw⟩
                · by_cases hc2lp : c2 = '('
                  · subst hc2lp
                    have ⟨hMem, hSort⟩ := ih ('(' :: afterLb2) (closePos + 1)
                    refine ⟨?_, hSort⟩
                    intro lk hlk
                    have ⟨ha, hb, hw⟩ := hMem lk hlk
                    simp only [List.length_cons] at h1 ha hb ⊢
                    exact ⟨by omega, by omega, hw⟩
                  · have ⟨hMem, hSort⟩ := ih (c2 :: afterLb2) (closePos + 1)
                    have hbranch :
                        (match c2 :: afterLb2 with
                        | '[' :: afterLb2 =>
                          match scanCloseBracket afterLb2 (closePos + 2) [] with
                          | some (_, afterRef, refClosePos) =>
                            scanDocContentFuel lineIdx lineStart isModDoc fuel afterRef (refClosePos + 1)
                          | none =>
                            scanDocContentFuel lineIdx lineStart isModDoc fuel ('[' :: afterLb2) (closePos + 1)
                        | '(' :: afterLp =>
                          scanDocContentFuel lineIdx lineStart isModDoc fuel ('(' :: afterLp) (closePos + 1)
                        | _ =>
                          let raw := String.ofList inner
                          let tail := scanDocContentFuel lineIdx lineStart isModDoc fuel (c2 :: afterLb2) (closePos + 1)
                          if isValidDocLinkName raw then
                            { startByte := pos, endByte := closePos + 1, line := lineIdx,
                              col := pos - lineStart, rawName := raw, isModuleDoc := isModDoc } :: tail
                          else tail) =
                        (let raw := String.ofList inner
                         let tail := scanDocContentFuel lineIdx lineStart isModDoc fuel (c2 :: afterLb2) (closePos + 1)
                         if isValidDocLinkName raw then
                           { startByte := pos, endByte := closePos + 1, line := lineIdx,
                             col := pos - lineStart, rawName := raw, isModuleDoc := isModDoc } :: tail
                         else tail) := by
                      split
                      · rename_i heq; injection heq with hc; exact absurd hc hc2lb
                      · rename_i heq; injection heq with hc; exact absurd hc hc2lp
                      · rfl
                    rw [hbranch]
                    dsimp only
                    split
                    · rename_i hval
                      constructor
                      · intro lk hlk
                        simp only [List.mem_cons] at hlk
                        rcases hlk with rfl | htl
                        · simp only [List.length_cons] at h1 ⊢
                          exact ⟨Nat.le_refl _, by omega, ⟨by dsimp only; omega, hval⟩⟩
                        · have ⟨ha, hb, hw⟩ := hMem lk htl
                          simp only [List.length_cons] at h1 ha hb ⊢
                          exact ⟨by omega, by omega, hw⟩
                      · cases htl : scanDocContentFuel lineIdx lineStart isModDoc fuel (c2 :: afterLb2) (closePos + 1) with
                        | nil => simp [SpansSortedDisjoint]
                        | cons b bs =>
                          rw [htl] at hMem hSort
                          have ⟨ha, _, _⟩ := hMem b (List.mem_cons_self ..)
                          exact ⟨ha, hSort⟩
                    · refine ⟨?_, hSort⟩
                      intro lk hlk
                      have ⟨ha, hb, hw⟩ := hMem lk hlk
                      simp only [List.length_cons] at h1 ha hb ⊢
                      exact ⟨by omega, by omega, hw⟩
          · have ⟨hMem, hSort⟩ := ih rest (pos + 1)
            refine ⟨?_, hSort⟩
            intro lk hlk
            have ⟨h1, h2, h3⟩ := hMem lk hlk
            simp only [List.length_cons]
            exact ⟨by omega, by omega, h3⟩

theorem scanDocContent_invariants (lineIdx lineStart : Nat) (isModDoc : Bool)
    (cs : List Char) (pos : Nat) :
    let res := scanDocContent lineIdx lineStart isModDoc cs pos
    (∀ lk ∈ res, pos ≤ lk.startByte ∧ lk.endByte ≤ pos + cs.length ∧ lk.WellFormed) ∧
    SpansSortedDisjoint res :=
  scanDocContentFuel_invariants lineIdx lineStart isModDoc (cs.length + 1) cs pos

/-- Every span emitted by `scanDocLine` is well-formed and sorted/disjoint. -/
theorem scanDocLine_sound (lineIdx lineStart contentStart : Nat) (isModDoc : Bool)
    (content : List Char) :
    let res := scanDocLine lineIdx lineStart contentStart isModDoc content
    (∀ lk ∈ res, contentStart ≤ lk.startByte ∧ lk.endByte ≤ contentStart + content.length ∧ lk.WellFormed) ∧
    SpansSortedDisjoint res := by
  unfold scanDocLine
  split
  · simp [SpansSortedDisjoint]
  · exact scanDocContent_invariants lineIdx lineStart isModDoc content contentStart

/-- Helper: appending two sorted/disjoint lists where all left endBytes ≤ all right startBytes
    preserves `SpansSortedDisjoint`. -/
theorem spansSortedDisjoint_append :
    ∀ (xs ys : List DocLinkSpan),
      SpansSortedDisjoint xs →
      SpansSortedDisjoint ys →
      (∀ x ∈ xs, ∀ y ∈ ys, x.endByte ≤ y.startByte) →
      SpansSortedDisjoint (xs ++ ys) := by
  intro xs
  induction xs with
  | nil => intro ys _ hys _; exact hys
  | cons a rest ih =>
    intro ys hxs hys hsep
    cases rest with
    | nil =>
      cases ys with
      | nil => simp [SpansSortedDisjoint]
      | cons b bs =>
        exact ⟨hsep a (List.mem_cons_self ..) b (List.mem_cons_self ..), hys⟩
    | cons a2 rest2 =>
      rcases hxs with ⟨h12, hrest⟩
      refine ⟨h12, ih ys hrest hys ?_⟩
      intro x hx y hy
      exact hsep x (List.mem_cons_of_mem a hx) y hy

/-- Non-overlapping line layout invariant for a source document. -/
def LinesMonotone : List SourceLine → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.lineStart + a.chars.length ≤ b.lineStart ∧ LinesMonotone (b :: rest)

/-- Helper: `classifyDocLineChars` always returns a content list no longer than the input line. -/
theorem classifyDocLineChars_content_le (cs : List Char) :
    (classifyDocLineChars cs).2.length ≤ cs.length := by
  have hskip : ∀ l, (skipWsChars l).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp [skipWsChars]
    | cons c rest ih =>
      simp only [skipWsChars]
      split
      · exact Nat.le_trans ih (Nat.le_succ _)
      · exact Nat.le_refl _
  have hs := hskip cs
  have htrim : ∀ p, (classifyDocLineTrimmed p).2.length ≤ p.length := by
    intro p
    unfold classifyDocLineTrimmed
    cases p with
    | nil => simp
    | cons a1 r1 =>
      cases r1 with
      | nil => simp
      | cons a2 r2 =>
        cases r2 with
        | nil => simp
        | cons a3 r3 =>
          split
          · rename_i rest h; injection h with _ h2; injection h2 with _ h3; injection h3 with _ hr
            subst hr; simp only [List.length_cons]; omega
          · rename_i rest h; injection h with _ h2; injection h2 with _ h3; injection h3 with _ hr
            subst hr
            cases r3 with
            | nil => simp only [List.length_cons]; omega
            | cons a4 r4 =>
              split
              · exact Nat.le_refl _
              · simp only [List.length_cons]; omega
          · exact Nat.le_refl _
  exact Nat.le_trans (htrim (skipWsChars cs)) hs

/-- Helper: in a monotone line list starting at or above `b`, every line starts at or above `b`. -/
theorem linesMonotone_all_ge :
    ∀ (ls : List SourceLine) (b : Nat),
      LinesMonotone ls →
      (match ls with | [] => True | h :: _ => b ≤ h.lineStart) →
      ∀ r ∈ ls, b ≤ r.lineStart := by
  intro ls
  induction ls with
  | nil => intro _ _ _ _ hr; cases hr
  | cons x xs ih =>
    intro b hm hbx r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hxs
    · exact hbx
    · cases xs with
      | nil => cases hxs
      | cons y ys =>
        have hby : b ≤ y.lineStart := by
          have := hm.1
          omega
        exact ih b hm.2 hby r hxs

/-- Master scanner invariant: on any monotone-layout source document, `extractDocLinks`
    produces well-formed, strictly sorted, pairwise-disjoint `DocLinkSpan`s. -/
theorem extractDocLinksLoop_sound :
    ∀ (lines : List SourceLine) (inFence : Bool),
      LinesMonotone lines →
      let res := extractDocLinksLoop inFence lines
      (∀ lk ∈ res, lk.WellFormed) ∧
      (∀ bound, (∀ ln ∈ lines, bound ≤ ln.lineStart) → ∀ lk ∈ res, bound ≤ lk.startByte) ∧
      SpansSortedDisjoint res := by
  intro lines
  induction lines with
  | nil =>
    intro inFence _
    simp [extractDocLinksLoop, SpansSortedDisjoint]
  | cons ln rest ih =>
    intro inFence hMono
    have hRestMono : LinesMonotone rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hMono.2
    have hRestAfter : ∀ r ∈ rest, ln.lineStart + ln.chars.length ≤ r.lineStart := by
      cases rest with
      | nil => intro _ hr; cases hr
      | cons r0 rs => exact linesMonotone_all_ge (r0 :: rs) (ln.lineStart + ln.chars.length) hRestMono hMono.1
    have hcle := classifyDocLineChars_content_le ln.chars
    unfold extractDocLinksLoop
    cases hcls : classifyDocLineChars ln.chars with
    | mk kind content =>
      rw [hcls] at hcle
      dsimp only at hcle ⊢
      cases kind with
      | nonDoc =>
        have ⟨hwf, hlo, hsd⟩ := ih false hRestMono
        refine ⟨hwf, ?_, hsd⟩
        intro bound hb lk hlk
        exact hlo bound (fun r hr => hb r (List.mem_cons_of_mem ln hr)) lk hlk
      | itemDoc =>
        by_cases htog : isFenceToggleChars content = true
        · simp only [htog, ↓reduceIte]
          have ⟨hwf, hlo, hsd⟩ := ih (!inFence) hRestMono
          refine ⟨hwf, ?_, hsd⟩
          intro bound hb lk hlk
          exact hlo bound (fun r hr => hb r (List.mem_cons_of_mem ln hr)) lk hlk
        · have htogF : isFenceToggleChars content = false := Bool.eq_false_iff.mpr htog
          simp only [htogF, Bool.false_eq_true, ↓reduceIte]
          by_cases hf : inFence = true
          · simp only [hf, ↓reduceIte]
            have ⟨hwf, hlo, hsd⟩ := ih true hRestMono
            refine ⟨hwf, ?_, hsd⟩
            intro bound hb lk hlk
            exact hlo bound (fun r hr => hb r (List.mem_cons_of_mem ln hr)) lk hlk
          · have hfF : inFence = false := Bool.eq_false_iff.mpr hf
            simp only [hfF, Bool.false_eq_true, ↓reduceIte]
            have ⟨hLineMem, hLineSort⟩ :=
              scanDocLine_sound ln.lineIdx ln.lineStart
                (ln.lineStart + (ln.chars.length - content.length)) false content
            have ⟨hTailWf, hTailLo, hTailSort⟩ := ih false hRestMono
            refine ⟨?_, ?_, ?_⟩
            · intro lk hlk
              simp only [List.mem_append] at hlk
              rcases hlk with h1 | h2
              · exact (hLineMem lk h1).2.2
              · exact hTailWf lk h2
            · intro bound hb lk hlk
              simp only [List.mem_append] at hlk
              rcases hlk with h1 | h2
              · have := (hLineMem lk h1).1
                have hbl := hb ln (List.mem_cons_self ..)
                omega
              · exact hTailLo bound (fun r hr => hb r (List.mem_cons_of_mem ln hr)) lk h2
            · refine spansSortedDisjoint_append _ _ hLineSort hTailSort ?_
              intro x hx y hy
              have hxe := (hLineMem x hx).2.1
              have hys := hTailLo (ln.lineStart + ln.chars.length) hRestAfter y hy
              omega
      | moduleDoc =>
        by_cases htog : isFenceToggleChars content = true
        · simp only [htog, ↓reduceIte]
          have ⟨hwf, hlo, hsd⟩ := ih (!inFence) hRestMono
          refine ⟨hwf, ?_, hsd⟩
          intro bound hb lk hlk
          exact hlo bound (fun r hr => hb r (List.mem_cons_of_mem ln hr)) lk hlk
        · have htogF : isFenceToggleChars content = false := Bool.eq_false_iff.mpr htog
          simp only [htogF, Bool.false_eq_true, ↓reduceIte]
          by_cases hf : inFence = true
          · simp only [hf, ↓reduceIte]
            have ⟨hwf, hlo, hsd⟩ := ih true hRestMono
            refine ⟨hwf, ?_, hsd⟩
            intro bound hb lk hlk
            exact hlo bound (fun r hr => hb r (List.mem_cons_of_mem ln hr)) lk hlk
          · have hfF : inFence = false := Bool.eq_false_iff.mpr hf
            simp only [hfF, Bool.false_eq_true, ↓reduceIte]
            have ⟨hLineMem, hLineSort⟩ :=
              scanDocLine_sound ln.lineIdx ln.lineStart
                (ln.lineStart + (ln.chars.length - content.length)) true content
            have ⟨hTailWf, hTailLo, hTailSort⟩ := ih false hRestMono
            refine ⟨?_, ?_, ?_⟩
            · intro lk hlk
              simp only [List.mem_append] at hlk
              rcases hlk with h1 | h2
              · exact (hLineMem lk h1).2.2
              · exact hTailWf lk h2
            · intro bound hb lk hlk
              simp only [List.mem_append] at hlk
              rcases hlk with h1 | h2
              · have := (hLineMem lk h1).1
                have hbl := hb ln (List.mem_cons_self ..)
                omega
              · exact hTailLo bound (fun r hr => hb r (List.mem_cons_of_mem ln hr)) lk h2
            · refine spansSortedDisjoint_append _ _ hLineSort hTailSort ?_
              intro x hx y hy
              have hxe := (hLineMem x hx).2.1
              have hys := hTailLo (ln.lineStart + ln.chars.length) hRestAfter y hy
              omega

theorem extractDocLinks_sound (lines : List SourceLine) (hMono : LinesMonotone lines) :
    (∀ lk ∈ extractDocLinks lines, lk.WellFormed) ∧
    SpansSortedDisjoint (extractDocLinks lines) := by
  have ⟨h1, _, h3⟩ := extractDocLinksLoop_sound lines false hMono
  exact ⟨h1, h3⟩

/-! ### Universal Exclusion Theorems for Scanner -/

/-- Reference-link definition lines (`[label]: url`) never emit any `[symbol]` links. -/
theorem scanDocLine_ignores_ref_def (lineIdx lineStart contentStart : Nat) (isModDoc : Bool)
    (content : List Char) (hRef : isRefDefLineChars content = true) :
    scanDocLine lineIdx lineStart contentStart isModDoc content = [] := by
  simp [scanDocLine, hRef]

/-- Escaped bracket `\[` is skipped without emitting a link for the bracketed text. -/
theorem scanDocContentFuel_ignores_escaped_bracket (lineIdx lineStart : Nat) (isModDoc : Bool)
    (fuel : Nat) (rest : List Char) (pos : Nat) :
    scanDocContentFuel lineIdx lineStart isModDoc (fuel + 1) ('\\' :: '[' :: rest) pos =
    scanDocContentFuel lineIdx lineStart isModDoc fuel rest (pos + 2) := by
  simp [scanDocContentFuel]

/-- Inline code spans with balanced backticks are skipped verbatim. -/
theorem scanDocContentFuel_ignores_inline_code (lineIdx lineStart : Nat) (isModDoc : Bool)
    (fuel : Nat) (rest afterClose : List Char) (pos newPos : Nat)
    (hClosed : skipCodeSpanBody (1 + countRunChars '`' rest) (dropRunChars '`' rest)
      (pos + (1 + countRunChars '`' rest)) = some (afterClose, newPos)) :
    scanDocContentFuel lineIdx lineStart isModDoc (fuel + 1) ('`' :: rest) pos =
    scanDocContentFuel lineIdx lineStart isModDoc fuel afterClose newPos := by
  simp [scanDocContentFuel, hClosed]

/-- Markdown inline URL links `[label](url)` never emit a symbol link for `label`. -/
theorem scanDocContentFuel_ignores_md_inline_link (lineIdx lineStart : Nat) (isModDoc : Bool)
    (fuel : Nat) (rest inner urlTail : List Char) (pos closePos : Nat)
    (hCb : scanCloseBracket rest (pos + 1) [] = some (inner, '(' :: urlTail, closePos)) :
    scanDocContentFuel lineIdx lineStart isModDoc (fuel + 1) ('[' :: rest) pos =
    scanDocContentFuel lineIdx lineStart isModDoc fuel ('(' :: urlTail) (closePos + 1) := by
  simp [scanDocContentFuel, hCb]

/-- Markdown reference links `[label][ref]` never emit a symbol link for `label` or `ref`. -/
theorem scanDocContentFuel_ignores_md_ref_link (lineIdx lineStart : Nat) (isModDoc : Bool)
    (fuel : Nat) (rest inner refInner afterRef : List Char) (pos closePos refClosePos : Nat)
    (hCb1 : scanCloseBracket rest (pos + 1) [] = some (inner, '[' :: afterRef, closePos))
    (hCb2 : scanCloseBracket afterRef (closePos + 2) [] = some (refInner, [], refClosePos)) :
    scanDocContentFuel lineIdx lineStart isModDoc (fuel + 1) ('[' :: rest) pos = [] := by
  simp [scanDocContentFuel, hCb1, hCb2]
  cases fuel <;> rfl

/-- Fenced code blocks (`inFence = true`) emit zero links on non-toggle doc lines. -/
theorem extractDocLinksLoop_ignores_fenced_item_line (ln : SourceLine) (rest : List SourceLine)
    (hKind : (classifyDocLineChars ln.chars).1 = .itemDoc)
    (hNotToggle : isFenceToggleChars (classifyDocLineChars ln.chars).2 = false) :
    extractDocLinksLoop true (ln :: rest) = extractDocLinksLoop true rest := by
  simp [extractDocLinksLoop, hKind, hNotToggle]

/-- A non-doc line resets fence state to `false` (preventing unclosed fences from poisoning later docs). -/
theorem extractDocLinksLoop_resets_fence_on_non_doc (ln : SourceLine) (rest : List SourceLine)
    (hKind : (classifyDocLineChars ln.chars).1 = .nonDoc) :
    extractDocLinksLoop true (ln :: rest) = extractDocLinksLoop false rest := by
  simp [extractDocLinksLoop, hKind]

/-! ### Cursor Lookup: Linear Scan & Binary Search Equivalence -/

/-- True iff byte offset `pos` falls within half-open span `[lk.startByte, lk.endByte)`. -/
def spanCoversOffset (lk : DocLinkSpan) (pos : Nat) : Bool :=
  decide (lk.startByte ≤ pos ∧ pos < lk.endByte)

/-- Linear cursor lookup over extracted doc links. -/
def docLinkAtOffsetLinear (links : List DocLinkSpan) (pos : Nat) : Option DocLinkSpan :=
  links.find? (fun lk => spanCoversOffset lk pos)

/-- Binary search cursor lookup over an array of `DocLinkSpan`s. Mirrors `dl_bsearch_link`. -/
def docLinkBsearchRec (arr : Array DocLinkSpan) (pos : Nat) (lo hi : Nat) :
    Option DocLinkSpan :=
  if h : lo ≤ hi then
    if hhi : hi < arr.size then
      let mid := lo + (hi - lo) / 2
      have hmid : mid < arr.size := by omega
      let lk := arr[mid]
      if pos < lk.startByte then
        if mid ≤ lo then none
        else docLinkBsearchRec arr pos lo (mid - 1)
      else if lk.endByte ≤ pos then
        docLinkBsearchRec arr pos (mid + 1) hi
      else
        some lk
    else none
  else none
termination_by hi + 1 - lo
decreasing_by
  all_goals omega

/-- Top-level binary search cursor lookup. Mirrors `doc_link_at_offset`. -/
def docLinkAtOffsetBsearch (links : List DocLinkSpan) (pos : Nat) : Option DocLinkSpan :=
  let arr := links.toArray
  if arr.size == 0 then none
  else docLinkBsearchRec arr pos 0 (arr.size - 1)

/-- Line-and-column cursor lookup. Mirrors `doc_link_at_line_col`. -/
def docLinkAtLineCol (links : List DocLinkSpan) (line col : Nat) : Option DocLinkSpan :=
  links.find? (fun lk =>
    let width := lk.endByte - lk.startByte
    lk.line == line && lk.col ≤ col && col < lk.col + width)

/-- Helper: in a sorted-disjoint list, if `i < j`, then `links[i].endByte ≤ links[j].startByte`. -/
theorem spansSortedDisjoint_index_order :
    ∀ (links : List DocLinkSpan),
      SpansSortedDisjoint links →
      (∀ lk ∈ links, lk.startByte < lk.endByte) →
      ∀ (i j : Nat) (hi : i < links.length) (hj : j < links.length),
        i < j → (links[i]'hi).endByte ≤ (links[j]'hj).startByte := by
  intro links
  induction links with
  | nil => intro _ _ i _ hi; simp at hi
  | cons a rest ih =>
    intro hsd hwf i j hi hj hij
    cases rest with
    | nil => simp at hj; omega
    | cons b bs =>
      rcases hsd with ⟨hab, hrest⟩
      have hwfRest : ∀ lk ∈ (b :: bs), lk.startByte < lk.endByte :=
        fun lk hlk => hwf lk (List.mem_cons_of_mem a hlk)
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => exact hab
          | succ j'' =>
            have hj' : j'' + 1 < (b :: bs).length := by simp at hj ⊢; omega
            have hbj : (b :: bs)[0].endByte ≤ ((b :: bs)[j'' + 1]'hj').startByte :=
              ih hrest hwfRest 0 (j'' + 1) (by simp) hj' (by omega)
            have hb_lt : b.startByte < b.endByte := hwf b (by simp)
            simpa using Nat.le_trans hab (Nat.le_trans (Nat.le_of_lt hb_lt) hbj)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih hrest hwfRest i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-- Uniqueness: in a sorted-disjoint list of well-formed spans, at most one span covers `pos`. -/
theorem spanCoversOffset_unique (links : List DocLinkSpan)
    (hsd : SpansSortedDisjoint links)
    (hwf : ∀ lk ∈ links, lk.startByte < lk.endByte)
    (i j : Nat) (hi : i < links.length) (hj : j < links.length) (pos : Nat)
    (hci : spanCoversOffset (links[i]'hi) pos = true)
    (hcj : spanCoversOffset (links[j]'hj) pos = true) :
    i = j := by
  simp only [spanCoversOffset, decide_eq_true_eq] at hci hcj
  by_cases hlt : i < j
  · have := spansSortedDisjoint_index_order links hsd hwf i j hi hj hlt
    omega
  · by_cases hgt : j < i
    · have := spansSortedDisjoint_index_order links hsd hwf j i hj hi hgt
      omega
    · omega

/-- Soundness of `docLinkBsearchRec`: if it returns `some lk`, then `lk` is in `arr[lo..hi]`
    and covers `pos`; if it returns `none`, then no element in `arr[lo..hi]` covers `pos`. -/
theorem docLinkBsearchRec_spec (links : List DocLinkSpan)
    (hsd : SpansSortedDisjoint links)
    (hwf : ∀ lk ∈ links, lk.startByte < lk.endByte)
    (pos : Nat) :
    ∀ (lo hi : Nat), hi < links.length →
      match docLinkBsearchRec links.toArray pos lo hi with
      | some lk =>
        ∃ k, lo ≤ k ∧ k ≤ hi ∧ ∃ hk : k < links.length,
          links[k]'hk = lk ∧ spanCoversOffset lk pos = true
      | none =>
        ∀ k, lo ≤ k → k ≤ hi → ∀ hk : k < links.length,
          spanCoversOffset (links[k]'hk) pos = false := by
  intro lo hi
  induction hdiff : hi + 1 - lo using Nat.strongRecOn generalizing lo hi with
  | _ d ih =>
    intro hhi
    rw [docLinkBsearchRec.eq_def]
    by_cases hle : lo ≤ hi
    · have hhiArr : hi < links.toArray.size := by simpa using hhi
      simp only [hle, ↓reduceDIte, hhiArr]
      let mid := lo + (hi - lo) / 2
      have hmid : mid < links.length := by omega
      have hget : links.toArray[mid]'(by simpa using hmid) = links[mid]'hmid := by simp
      change match
        if pos < (links.toArray[mid]'(by simpa using hmid)).startByte then
          if mid ≤ lo then none else docLinkBsearchRec links.toArray pos lo (mid - 1)
        else if (links.toArray[mid]'(by simpa using hmid)).endByte ≤ pos then
          docLinkBsearchRec links.toArray pos (mid + 1) hi
        else some (links.toArray[mid]'(by simpa using hmid))
        with
        | some lk => ∃ k, lo ≤ k ∧ k ≤ hi ∧ ∃ hk : k < links.length, links[k]'hk = lk ∧ spanCoversOffset lk pos = true
        | none => ∀ k, lo ≤ k → k ≤ hi → ∀ hk : k < links.length, spanCoversOffset (links[k]'hk) pos = false
      rw [hget]
      by_cases hltStart : pos < (links[mid]'hmid).startByte
      · simp only [hltStart, ↓reduceIte]
        by_cases hmidLe : mid ≤ lo
        · simp only [hmidLe, ↓reduceIte]
          intro k hlo _ hk
          by_cases hkeq : k = mid
          · subst hkeq; simp [spanCoversOffset]; omega
          · have hord := spansSortedDisjoint_index_order links hsd hwf mid k hmid hk (by omega)
            have hmwf := hwf (links[mid]'hmid) (List.getElem_mem hmid)
            simp [spanCoversOffset]; omega
        · simp only [hmidLe, ↓reduceIte]
          have hd : (mid - 1) + 1 - lo < d := by omega
          have hrec := ih ((mid - 1) + 1 - lo) hd lo (mid - 1) rfl (by omega)
          cases hres : docLinkBsearchRec links.toArray pos lo (mid - 1) with
          | some lk =>
            rw [hres] at hrec
            rcases hrec with ⟨k, h1, h2, hk, heq, hcov⟩
            exact ⟨k, h1, by omega, hk, heq, hcov⟩
          | none =>
            rw [hres] at hrec
            intro k hlo hhiK hk
            by_cases hkle : k ≤ mid - 1
            · exact hrec k hlo hkle hk
            · by_cases hkeq : k = mid
              · subst hkeq; simp [spanCoversOffset]; omega
              · have hord := spansSortedDisjoint_index_order links hsd hwf mid k hmid hk (by omega)
                have hmwf := hwf (links[mid]'hmid) (List.getElem_mem hmid)
                simp [spanCoversOffset]; omega
      · simp only [hltStart, ↓reduceIte]
        by_cases hgeEnd : (links[mid]'hmid).endByte ≤ pos
        · simp only [hgeEnd, ↓reduceIte]
          have hd : hi + 1 - (mid + 1) < d := by omega
          have hrec := ih (hi + 1 - (mid + 1)) hd (mid + 1) hi rfl hhi
          cases hres : docLinkBsearchRec links.toArray pos (mid + 1) hi with
          | some lk =>
            rw [hres] at hrec
            rcases hrec with ⟨k, h1, h2, hk, heq, hcov⟩
            exact ⟨k, by omega, h2, hk, heq, hcov⟩
          | none =>
            rw [hres] at hrec
            intro k hlo hhiK hk
            by_cases hkge : mid + 1 ≤ k
            · exact hrec k hkge hhiK hk
            · by_cases hkeq : k = mid
              · subst hkeq; simp [spanCoversOffset]; omega
              · have hord := spansSortedDisjoint_index_order links hsd hwf k mid hk hmid (by omega)
                have hmwf := hwf (links[mid]'hmid) (List.getElem_mem hmid)
                simp [spanCoversOffset]; omega
        · simp only [hgeEnd, ↓reduceIte]
          refine ⟨mid, by omega, by omega, hmid, rfl, ?_⟩
          simp [spanCoversOffset]; omega
    · simp only [hle, ↓reduceDIte]
      intro k hlo hhiK _
      omega

/-- Master Cursor-Lookup Equivalence: binary search (`dl_bsearch_link`) returns the exact
    same result as linear search on any sorted-disjoint list of well-formed spans. -/
theorem docLinkAtOffsetBsearch_eq_linear (links : List DocLinkSpan)
    (hsd : SpansSortedDisjoint links)
    (hwf : ∀ lk ∈ links, lk.startByte < lk.endByte)
    (pos : Nat) :
    docLinkAtOffsetBsearch links pos = docLinkAtOffsetLinear links pos := by
  unfold docLinkAtOffsetBsearch docLinkAtOffsetLinear
  cases hlen : links.length with
  | zero =>
    have hnil : links = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil; simp
  | succ m =>
    have hspec := docLinkBsearchRec_spec links hsd hwf pos 0 m (by omega)
    have hif : ((links.toArray.size == 0) = false) := by simp [hlen]
    simp only [List.size_toArray, hlen, Nat.add_sub_cancel]
    have hneq : (m + 1 == 0) = false := by simp
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    cases hres : docLinkBsearchRec links.toArray pos 0 m with
    | some lk =>
      rw [hres] at hspec
      rcases hspec with ⟨k, _, _, hk, heq, hcov⟩
      symm
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨hcov, k, hk, heq, ?_⟩
      intro j hj
      by_cases hcovj : spanCoversOffset (links[j]'(Nat.lt_trans hj hk)) pos = true
      · have := spanCoversOffset_unique links hsd hwf j k (Nat.lt_trans hj hk) hk pos hcovj
          (by rw [heq]; exact hcov)
        omega
      · simp [Bool.eq_false_iff.mpr hcovj]
    | none =>
      rw [hres] at hspec
      symm
      rw [List.find?_eq_none]
      intro lk hlk
      rcases List.getElem_of_mem hlk with ⟨k, hk, heq⟩
      subst heq
      have hf := hspec k (Nat.zero_le _) (by omega) hk
      simp [hf]

/-! ============================================================================
    PART 3 — Lexical Scope Model, Precedence Hierarchy & Resolution Semantics
    ============================================================================ -/

/-- Semantic symbol kind for doc-comment targets. -/
inductive SymKind where
  | param       : SymKind
  | field       : SymKind
  | fn          : SymKind
  | method      : SymKind
  | structDecl  : SymKind
  | enumDecl    : SymKind
  | moduleDecl  : SymKind
  | importAlias : SymKind
  | atom        : SymKind
  deriving DecidableEq, Repr

/-- Canonical string name of `SymKind` (mirrors `DocSymDef.kind` and `KIND_STR`). -/
def SymKind.toKindStr : SymKind → String
  | .param       => "param"
  | .field       => "field"
  | .fn          => "function"
  | .method      => "method"
  | .structDecl  => "struct"
  | .enumDecl    => "enum"
  | .moduleDecl  => "module"
  | .importAlias => "import"
  | .atom        => "atom"

/-- Anchor prefix for HTML doc generation (mirrors `KIND_STR` in `api_site_gen.zed`). -/
def SymKind.anchorPrefix : SymKind → String
  | .param       => "param"
  | .field       => "field"
  | .fn          => "fn"
  | .method      => "method"
  | .structDecl  => "struct"
  | .enumDecl    => "enum"
  | .moduleDecl  => "mod"
  | .importAlias => "import"
  | .atom        => "atom"

/-- Visible symbol definition entry used by both LSP and HTML doc compiler.
    Mirrors `DocSymDef` in `doc_links.zed` and `ApiDocItem` in `api_site_gen.zed`. -/
structure DocSymDef where
  name        : String
  kind        : SymKind
  signature   : String
  doc         : String
  fileId      : Nat
  line        : Nat
  col         : Nat
  startByte   : Nat
  endByte     : Nat
  isLocal     : Bool
  ownerModule : String
  deriving DecidableEq, Repr

/-- Well-formedness predicate for a `DocSymDef`: non-empty name and non-empty definition byte span. -/
def DocSymDef.WellFormed (s : DocSymDef) : Prop :=
  s.name ≠ "" ∧ s.startByte < s.endByte

/-- Associates a `///` item doc-comment line window `[docStartLine, docEndLine]` with its
    in-scope parameter symbols and owning HTML anchor prefix.
    Mirrors `DocItemParams` in `doc_dispatch.zed`. -/
structure DocItemParams where
  docStartLine : Nat
  docEndLine   : Nat
  ownerAnchor  : String
  params       : List DocSymDef
  deriving DecidableEq, Repr

/-- Structured lexical scope environment for a Zed module.
    Separates the 3 lexical tiers explicitly:
    - Tier 1: `itemParams` (owning item's parameters, `///` only)
    - Tier 2: `localDecls` (current module's top-level declarations, including local items)
    - Tier 3: `importedDecls` (cross-module visible declarations; private items gated out). -/
structure LexicalScope where
  moduleName    : String
  itemParams    : List DocItemParams
  localDecls    : List DocSymDef
  importedDecls : List DocSymDef
  deriving DecidableEq, Repr

/-- Resolution tier tag recording which lexical tier resolved a link. -/
inductive ResolveTier where
  | tier1Param    : ResolveTier
  | tier2Local    : ResolveTier
  | tier3Imported : ResolveTier
  deriving DecidableEq, Repr

/-- Numeric precedence rank: lower rank strictly shadows higher rank. -/
def ResolveTier.rank : ResolveTier → Nat
  | .tier1Param    => 1
  | .tier2Local    => 2
  | .tier3Imported => 3

/-- Look up the first symbol matching `target` in a list. Mirrors `dl_find_sym_idx`. -/
def findSymByName (syms : List DocSymDef) (target : String) : Option DocSymDef :=
  syms.find? (fun s => s.name == target)

/-- Look up the first exported (non-local) symbol matching `target` in an imported list.
    Enforces private encapsulation (`isLocal = false`). -/
def findPublicSymByName (syms : List DocSymDef) (target : String) : Option DocSymDef :=
  syms.find? (fun s => s.name == target && !s.isLocal)

/-- Active parameter list for doc link `lk`: empty for `//!` module docs, otherwise the
    first `DocItemParams` whose line window `[docStartLine, docEndLine]` contains `lk.line`.
    Mirrors `dd_params_for_link` in `doc_dispatch.zed`. -/
def activeItemParams (scope : LexicalScope) (lk : DocLinkSpan) : Option DocItemParams :=
  if lk.isModuleDoc then none
  else scope.itemParams.find? (fun ip => ip.docStartLine ≤ lk.line && lk.line ≤ ip.docEndLine)

/-- Active parameter symbols for `lk`. -/
def paramsForLink (scope : LexicalScope) (lk : DocLinkSpan) : List DocSymDef :=
  match activeItemParams scope lk with
  | some ip => ip.params
  | none    => []

/-- Executable lexical-scope resolver returning `(ResolveTier, DocSymDef)`.
    Mirrors `resolve_doc_link_target` with explicit private-encapsulation guard on imports. -/
def resolveLexical (scope : LexicalScope) (lk : DocLinkSpan) :
    Option (ResolveTier × DocSymDef) :=
  match findSymByName (paramsForLink scope lk) lk.rawName with
  | some p => some (.tier1Param, p)
  | none =>
    match findSymByName scope.localDecls lk.rawName with
    | some d => some (.tier2Local, d)
    | none =>
      match findPublicSymByName scope.importedDecls lk.rawName with
      | some imp => some (.tier3Imported, imp)
      | none => none

/-- Convenience projection returning just the resolved `DocSymDef`. -/
def resolveDocLinkTarget (scope : LexicalScope) (lk : DocLinkSpan) : Option DocSymDef :=
  (resolveLexical scope lk).map Prod.snd

/-- Relational big-step operational semantics for lexical doc-link resolution. -/
inductive LexResolvesTo (scope : LexicalScope) (lk : DocLinkSpan) :
    ResolveTier → DocSymDef → Prop where
  | fromParam (sym : DocSymDef) :
      lk.isModuleDoc = false →
      findSymByName (paramsForLink scope lk) lk.rawName = some sym →
      LexResolvesTo scope lk .tier1Param sym
  | fromLocal (sym : DocSymDef) :
      findSymByName (paramsForLink scope lk) lk.rawName = none →
      findSymByName scope.localDecls lk.rawName = some sym →
      LexResolvesTo scope lk .tier2Local sym
  | fromImport (sym : DocSymDef) :
      findSymByName (paramsForLink scope lk) lk.rawName = none →
      findSymByName scope.localDecls lk.rawName = none →
      findPublicSymByName scope.importedDecls lk.rawName = some sym →
      LexResolvesTo scope lk .tier3Imported sym

/-! ### Part 3 Soundness, Completeness, Determinism & Lexical Shadowing Theorems -/

/-- `paramsForLink` is always empty for `//!` module doc comments. -/
theorem paramsForLink_moduleDoc_nil (scope : LexicalScope) (lk : DocLinkSpan)
    (hMod : lk.isModuleDoc = true) :
    paramsForLink scope lk = [] := by
  simp [paramsForLink, activeItemParams, hMod]

/-- Exact soundness & completeness: big-step `LexResolvesTo` iff executable `resolveLexical`. -/
theorem lexResolvesTo_iff_resolveLexical (scope : LexicalScope) (lk : DocLinkSpan)
    (tier : ResolveTier) (sym : DocSymDef) :
    LexResolvesTo scope lk tier sym ↔ resolveLexical scope lk = some (tier, sym) := by
  constructor
  · intro h
    cases h with
    | fromParam _ _ hp =>
      simp [resolveLexical, hp]
    | fromLocal _ hp hl =>
      simp [resolveLexical, hp, hl]
    | fromImport _ hp hl hi =>
      simp [resolveLexical, hp, hl, hi]
  · intro h
    unfold resolveLexical at h
    cases hp : findSymByName (paramsForLink scope lk) lk.rawName with
    | some p =>
      rw [hp] at h
      injection h with hpair
      injection hpair with ht hs
      subst ht; subst hs
      have hNotMod : lk.isModuleDoc = false := by
        cases hm : lk.isModuleDoc with
        | false => rfl
        | true =>
          rw [paramsForLink_moduleDoc_nil scope lk hm] at hp
          simp [findSymByName] at hp
      exact .fromParam p hNotMod hp
    | none =>
      rw [hp] at h
      cases hl : findSymByName scope.localDecls lk.rawName with
      | some d =>
        rw [hl] at h
        injection h with hpair
        injection hpair with ht hs
        subst ht; subst hs
        exact .fromLocal d hp hl
      | none =>
        rw [hl] at h
        cases hi : findPublicSymByName scope.importedDecls lk.rawName with
        | some imp =>
          rw [hi] at h
          injection h with hpair
          injection hpair with ht hs
          subst ht; subst hs
          exact .fromImport imp hp hl hi
        | none =>
          rw [hi] at h
          simp at h

/-- Determinism of big-step lexical resolution. -/
theorem lexResolvesTo_deterministic (scope : LexicalScope) (lk : DocLinkSpan)
    (t1 t2 : ResolveTier) (s1 s2 : DocSymDef)
    (h1 : LexResolvesTo scope lk t1 s1) (h2 : LexResolvesTo scope lk t2 s2) :
    t1 = t2 ∧ s1 = s2 := by
  rw [lexResolvesTo_iff_resolveLexical] at h1 h2
  rw [h1] at h2
  injection h2 with hp
  injection hp with ht hs
  exact ⟨ht, hs⟩

/-- Tier 1 dominates Tier 2 and Tier 3: an in-scope parameter strictly shadows local & imported items. -/
theorem tier1_param_shadows_local_and_import (scope : LexicalScope) (lk : DocLinkSpan)
    (p : DocSymDef)
    (hp : findSymByName (paramsForLink scope lk) lk.rawName = some p) :
    resolveLexical scope lk = some (.tier1Param, p) := by
  simp [resolveLexical, hp]

/-- Tier 2 dominates Tier 3: when no parameter matches, a local declaration shadows imports. -/
theorem tier2_local_shadows_import (scope : LexicalScope) (lk : DocLinkSpan)
    (d : DocSymDef)
    (hNoParam : findSymByName (paramsForLink scope lk) lk.rawName = none)
    (hLocal : findSymByName scope.localDecls lk.rawName = some d) :
    resolveLexical scope lk = some (.tier2Local, d) := by
  simp [resolveLexical, hNoParam, hLocal]

/-- Zero parameter leakage into `//!` module doc comments. -/
theorem moduleDoc_never_resolves_param (scope : LexicalScope) (lk : DocLinkSpan)
    (hMod : lk.isModuleDoc = true) (sym : DocSymDef) :
    ¬ LexResolvesTo scope lk .tier1Param sym := by
  intro h
  cases h with
  | fromParam _ hNotMod _ =>
    rw [hMod] at hNotMod
    cases hNotMod

/-- Zero parameter leakage when a `///` link lies outside every item's `[docStartLine, docEndLine]`. -/
theorem out_of_window_never_resolves_param (scope : LexicalScope) (lk : DocLinkSpan)
    (hOut : ∀ ip ∈ scope.itemParams, lk.line < ip.docStartLine ∨ ip.docEndLine < lk.line)
    (sym : DocSymDef) :
    ¬ LexResolvesTo scope lk .tier1Param sym := by
  intro h
  have hNone : activeItemParams scope lk = none := by
    unfold activeItemParams
    split
    · rfl
    · rw [List.find?_eq_none]
      intro ip hip
      have := hOut ip hip
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  have hNil : paramsForLink scope lk = [] := by simp [paramsForLink, hNone]
  cases h with
  | fromParam _ _ hp =>
    rw [hNil] at hp
    simp [findSymByName] at hp

/-- Private encapsulation: a cross-module symbol with `isLocal = true` can NEVER be resolved
    through Tier 3 (`importedDecls`). -/
theorem private_import_never_resolves (scope : LexicalScope) (lk : DocLinkSpan) (sym : DocSymDef)
    (hPriv : sym.isLocal = true) :
    ¬ LexResolvesTo scope lk .tier3Imported sym := by
  intro h
  cases h with
  | fromImport _ _ _ hi =>
    unfold findPublicSymByName at hi
    have hpred := List.find?_some hi
    simp [hPriv] at hpred

/-- Well-formedness of a `LexicalScope`: every symbol in every tier is well-formed. -/
def LexicalScope.WellFormed (scope : LexicalScope) : Prop :=
  (∀ ip ∈ scope.itemParams, ∀ p ∈ ip.params, p.WellFormed ∧ p.kind = .param) ∧
  (∀ d ∈ scope.localDecls, d.WellFormed) ∧
  (∀ imp ∈ scope.importedDecls, imp.WellFormed)

/-- Every resolved symbol originates in an authorized scope list, matches `lk.rawName`,
    and inherits `WellFormed` (non-empty name and valid byte span `startByte < endByte`). -/
theorem resolveLexical_preserves_wellformed (scope : LexicalScope) (lk : DocLinkSpan)
    (tier : ResolveTier) (sym : DocSymDef)
    (hWf : scope.WellFormed)
    (hRes : resolveLexical scope lk = some (tier, sym)) :
    sym.name = lk.rawName ∧ sym.WellFormed ∧
    (tier = .tier3Imported → sym.isLocal = false) := by
  rw [← lexResolvesTo_iff_resolveLexical] at hRes
  cases hRes with
  | fromParam _ _ hp =>
    have hmem := List.mem_of_find?_eq_some hp
    have hpred := List.find?_some hp
    have hName : sym.name = lk.rawName := by simpa using hpred
    unfold paramsForLink at hmem
    cases hip : activeItemParams scope lk with
    | none => simp [hip] at hmem
    | some ip =>
      rw [hip] at hmem
      unfold activeItemParams at hip
      split at hip
      · simp at hip
      · have hipMem := List.mem_of_find?_eq_some hip
        exact ⟨hName, (hWf.1 ip hipMem sym hmem).1, fun hc => by cases hc⟩
  | fromLocal _ _ hl =>
    have hmem := List.mem_of_find?_eq_some hl
    have hpred := List.find?_some hl
    exact ⟨by simpa using hpred, hWf.2.1 sym hmem, fun hc => by cases hc⟩
  | fromImport _ _ _ hi =>
    have hmem := List.mem_of_find?_eq_some hi
    have hpred := List.find?_some hi
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hpred
    exact ⟨hpred.1, hWf.2.2 sym hmem, fun _ => hpred.2⟩

/-! ============================================================================
    PART 4 — HTML Doc Compiler, Anchor Registry, Escaping & Zero-Dangling Proofs
    ============================================================================ -/

/-- Strictly HTML-escape a single character (`&`, `<`, `>`, `"`, `'`).
    Mirrors `html_escape_doc` in `zed/tooling/doc_cover/doc_html_links.zed`. -/
def htmlEscapeChar (c : Char) : List Char :=
  match c with
  | '&'  => ['&', 'a', 'm', 'p', ';']
  | '<'  => ['&', 'l', 't', ';']
  | '>'  => ['&', 'g', 't', ';']
  | '"'  => ['&', 'q', 'u', 'o', 't', ';']
  | '\'' => ['&', '#', '3', '9', ';']
  | _    => [c]

/-- Strictly HTML-escape a character list. -/
def htmlEscapeChars : List Char → List Char
  | [] => []
  | c :: rest => htmlEscapeChar c ++ htmlEscapeChars rest

/-- Strictly HTML-escape a `String`. Mirrors `html_escape_doc`. -/
def htmlEscapeDoc (s : String) : String :=
  String.ofList (htmlEscapeChars s.toList)

/-- Raw HTML meta-characters that must never appear unescaped in text or attribute values. -/
def isRawHtmlMeta (c : Char) : Bool :=
  c == '<' || c == '>' || c == '"' || c == '\''

/-- `htmlEscapeChar` never outputs any raw HTML meta-character (`<`, `>`, `"`, `'`). -/
theorem htmlEscapeChar_no_raw_meta (c : Char) :
    ∀ ch ∈ htmlEscapeChar c, isRawHtmlMeta ch = false := by
  intro ch hch
  unfold htmlEscapeChar at hch
  split at hch
  · simp at hch; rcases hch with rfl | rfl | rfl | rfl | rfl <;> decide
  · simp at hch; rcases hch with rfl | rfl | rfl | rfl <;> decide
  · simp at hch; rcases hch with rfl | rfl | rfl | rfl <;> decide
  · simp at hch; rcases hch with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp at hch; rcases hch with rfl | rfl | rfl | rfl | rfl <;> decide
  · rename_i h1 h2 h3 h4 h5
    simp at hch; subst hch
    unfold isRawHtmlMeta
    have hn2 : (ch == '<') = false := by
      cases h : (ch == '<') with
      | false => rfl
      | true => exact absurd (by simpa using h) h2
    have hn3 : (ch == '>') = false := by
      cases h : (ch == '>') with
      | false => rfl
      | true => exact absurd (by simpa using h) h3
    have hn4 : (ch == '"') = false := by
      cases h : (ch == '"') with
      | false => rfl
      | true => exact absurd (by simpa using h) h4
    have hn5 : (ch == '\'') = false := by
      cases h : (ch == '\'') with
      | false => rfl
      | true => exact absurd (by simpa using h) h5
    simp [hn2, hn3, hn4, hn5]

/-- Universal XSS-escaping invariant: `htmlEscapeChars` never emits `<`, `>`, `"`, or `'`. -/
theorem htmlEscapeChars_no_raw_meta :
    ∀ cs, ∀ ch ∈ htmlEscapeChars cs, isRawHtmlMeta ch = false := by
  intro cs
  induction cs with
  | nil => intro _ h; cases h
  | cons c rest ih =>
    intro ch hch
    simp only [htmlEscapeChars, List.mem_append] at hch
    rcases hch with h1 | h2
    · exact htmlEscapeChar_no_raw_meta c ch h1
    · exact ih ch h2

/-- ASCII control-character check (`< 32` or `== 127`). Mirrors `is_safe_href` control scan. -/
def isAsciiCtrl (c : Char) : Bool :=
  c.toNat < 32 || c.toNat == 127

/-- Extract the lowercase URL scheme prefix before the first `':'`, stopping early at
    `'/'`, `'?'`, or `'#'` (which indicate a relative URL or fragment with no scheme). -/
def extractSchemePrefix : List Char → List Char → Option (List Char)
  | [], _ => none
  | c :: rest, acc =>
    if c == ':' then some acc.reverse
    else if c == '/' || c == '?' || c == '#' then none
    else extractSchemePrefix rest (asciiLower c :: acc)

/-- Safe-href sanitizer matching `is_safe_href` in `doc_html_links.zed`:
    - rejects empty URLs and any ASCII control characters (`< 32` or `127`)
    - allows relative URLs and `#fragment` anchors (no scheme before `/`, `?`, `#`)
    - when a scheme is present, allows ONLY `http`, `https`, or `mailto` (case-insensitive). -/
def isSafeHrefChars (cs : List Char) : Bool :=
  if cs.isEmpty then false
  else if cs.any isAsciiCtrl then false
  else
    match extractSchemePrefix cs [] with
    | none => true
    | some sch =>
      sch == ['h', 't', 't', 'p'] ||
      sch == ['h', 't', 't', 'p', 's'] ||
      sch == ['m', 'a', 'i', 'l', 't', 'o']

/-- String wrapper for `isSafeHrefChars`. -/
def isSafeHref (url : String) : Bool :=
  isSafeHrefChars url.toList

theorem isSafeHref_empty : isSafeHref "" = false := by decide
theorem isSafeHref_rejects_javascript : isSafeHref "javascript:alert(1)" = false := by decide
theorem isSafeHref_rejects_javascript_upper : isSafeHref "JaVaScRiPt:alert(1)" = false := by decide
theorem isSafeHref_rejects_data_uri : isSafeHref "data:text/html,<script>" = false := by decide
theorem isSafeHref_rejects_vbscript : isSafeHref "vbscript:msgbox(1)" = false := by decide
theorem isSafeHref_accepts_fragment : isSafeHref "#fn-parse" = true := by decide
theorem isSafeHref_accepts_relative_page : isSafeHref "lexer.html#fn-next" = true := by decide
theorem isSafeHref_accepts_https : isSafeHref "https://zedlang.org/docs" = true := by decide

/-- Any URL containing a control character is rejected by `isSafeHrefChars`. -/
theorem isSafeHrefChars_rejects_ctrl (cs : List Char) (c : Char)
    (hMem : c ∈ cs) (hCtrl : isAsciiCtrl c = true) :
    isSafeHrefChars cs = false := by
  have hNonEmpty : cs.isEmpty = false := by
    cases cs with
    | nil => cases hMem
    | cons _ _ => rfl
  have hAny : cs.any isAsciiCtrl = true := by
    rw [List.any_eq_true]
    exact ⟨c, hMem, hCtrl⟩
  simp [isSafeHrefChars, hNonEmpty, hAny]

/-- Any non-empty `#fragment` anchor without control characters is accepted by `isSafeHrefChars`. -/
theorem isSafeHrefChars_accepts_clean_fragment (rest : List Char)
    (hNoCtrl : ∀ c ∈ rest, isAsciiCtrl c = false) :
    isSafeHrefChars ('#' :: rest) = true := by
  have hHashCtrl : isAsciiCtrl '#' = false := by decide
  have hAny : ('#' :: rest).any isAsciiCtrl = false := by
    simp only [List.any_cons, hHashCtrl, Bool.false_or]
    rw [List.any_eq_false]
    intro c hc
    simp [hNoCtrl c hc]
  simp [isSafeHrefChars, hAny, extractSchemePrefix]

/-- Normalize an owning item's anchor by stripping a leading `'#'`.
    Mirrors `normalize_owner_anchor`. -/
def normalizeOwnerAnchor (anchor : String) : String :=
  match anchor.toList with
  | '#' :: rest => String.ofList rest
  | _ => anchor

/-- Deterministic HTML anchor ID for a declaration. Mirrors `item_anchor_id`. -/
def itemAnchorId (kind : SymKind) (name : String) : String :=
  kind.anchorPrefix ++ "-" ++ name

/-- Deterministic HTML parameter anchor ID. Mirrors `render_param_link` / `dg_render_param_anchors`. -/
def paramAnchorId (normOwner : String) (paramName : String) : String :=
  if normOwner != "" then normOwner ++ "-param-" ++ paramName
  else "param-" ++ paramName

/-- Canonical HTML href for a target `(page, anchor)`.
    Empty `page` denotes a same-page `#anchor`; non-empty `page` denotes `page ++ "#" ++ anchor`. -/
def canonicalHtmlHref (page anchor : String) : String :=
  if page == "" then "#" ++ anchor else page ++ "#" ++ anchor

/-- Registered HTML target entry in the compiled documentation site. -/
structure HtmlTargetEntry where
  symName : String
  page    : String
  anchor  : String
  sig     : String
  deriving DecidableEq, Repr

/-- The href string for an `HtmlTargetEntry`. -/
def HtmlTargetEntry.href (e : HtmlTargetEntry) : String :=
  canonicalHtmlHref e.page e.anchor

/-- Diagnostic for an unresolved or disallowed `[symbol]` doc-comment reference.
    Mirrors `BrokenDocLink` in `doc_html_links.zed`. -/
structure BrokenDocLink where
  symbol      : String
  ownerAnchor : String
  byteOffset  : Nat
  message     : String
  deriving DecidableEq, Repr

/-- Structured representation of a compiled HTML hyperlink for verification of targets. -/
structure RenderedHtmlLink where
  symbol   : String
  page     : String
  anchor   : String
  href     : String
  titleSig : String
  isParam  : Bool
  html     : String
  deriving DecidableEq, Repr

/-- Output of compiling doc-comment `[symbol]` links to HTML.
    Mirrors `DocHtmlResult` in `doc_html_links.zed` with structured link witnesses. -/
structure DocHtmlCompileResult where
  emittedLinks  : List RenderedHtmlLink
  resolvedCount : Nat
  brokenLinks   : List BrokenDocLink
  deriving DecidableEq, Repr

/-- CLI exit code for `--deny-warnings`. Mirrors `doc_html_deny_warnings_exit_code`. -/
def docHtmlDenyWarningsExitCode (res : DocHtmlCompileResult) : Nat :=
  if res.brokenLinks.isEmpty then 0 else 1

/-- Render an HTML `<a>` tag for a `[param]` link. Mirrors `render_param_link`. -/
def renderParamLinkHtml (normOwner paramName : String) : String :=
  let href := "#" ++ paramAnchorId normOwner paramName
  "<a class=\"doc-sym doc-param\" href=\"" ++ htmlEscapeDoc href ++
    "\"><code>" ++ htmlEscapeDoc paramName ++ "</code></a>"

/-- Render an HTML `<a>` tag for a `[symbol]` link. Mirrors `render_sym_link`. -/
def renderSymLinkHtml (sym href sig : String) : String :=
  let titleAttr := if sig != "" then " title=\"" ++ htmlEscapeDoc sig ++ "\"" else ""
  "<a class=\"doc-sym\" href=\"" ++ htmlEscapeDoc href ++ "\"" ++
    titleAttr ++ "><code>" ++ htmlEscapeDoc sym ++ "</code></a>"

/-- HTML doc compiler scope map for one documented item or module doc. -/
structure HtmlDocScope where
  currentPage : String
  ownerAnchor : String
  paramNames  : List String
  symTable    : List HtmlTargetEntry
  deriving DecidableEq, Repr

/-- Look up a symbol in `symTable` by name. -/
def findHtmlTarget (tbl : List HtmlTargetEntry) (name : String) : Option HtmlTargetEntry :=
  tbl.find? (fun e => e.symName == name)

/-- Single-link compilation step in the HTML doc compiler.
    Mirrors `handle_sym_ref` in `doc_html_links.zed`:
    1. Check `paramNames` first (for item docs, `isModuleDoc = false`).
    2. Otherwise look up `lk.rawName` in `symTable`.
    3. Gate every symbol href with `isSafeHref`; reject missing or disallowed hrefs as `BrokenDocLink`. -/
def compileSingleHtmlLink (hscope : HtmlDocScope) (lk : DocLinkSpan) :
    Sum BrokenDocLink RenderedHtmlLink :=
  let normOwner := normalizeOwnerAnchor hscope.ownerAnchor
  if !lk.isModuleDoc && hscope.paramNames.contains lk.rawName then
    let anc := paramAnchorId normOwner lk.rawName
    let href := "#" ++ anc
    if isSafeHref href then
      Sum.inr
        { symbol   := lk.rawName
          page     := hscope.currentPage
          anchor   := anc
          href     := href
          titleSig := ""
          isParam  := true
          html     := renderParamLinkHtml normOwner lk.rawName }
    else
      Sum.inl
        { symbol      := lk.rawName
          ownerAnchor := normOwner
          byteOffset  := lk.startByte
          message     := "disallowed param href for doc link [" ++ lk.rawName ++ "]" }
  else
    match findHtmlTarget hscope.symTable lk.rawName with
    | none =>
      Sum.inl
        { symbol      := lk.rawName
          ownerAnchor := normOwner
          byteOffset  := lk.startByte
          message     := "unresolved doc link [" ++ lk.rawName ++ "]" }
    | some entry =>
      let href := entry.href
      if isSafeHref href then
        Sum.inr
          { symbol   := lk.rawName
            page     := if entry.page == "" then hscope.currentPage else entry.page
            anchor   := entry.anchor
            href     := href
            titleSig := entry.sig
            isParam  := false
            html     := renderSymLinkHtml lk.rawName href entry.sig }
      else
        Sum.inl
          { symbol      := lk.rawName
            ownerAnchor := normOwner
            byteOffset  := lk.startByte
            message     := "disallowed href for doc link [" ++ lk.rawName ++ "]" }

/-- Compile a list of doc-comment `[symbol]` spans into `DocHtmlCompileResult`. -/
def compileDocLinksHtml (hscope : HtmlDocScope) : List DocLinkSpan → DocHtmlCompileResult
  | [] => { emittedLinks := [], resolvedCount := 0, brokenLinks := [] }
  | lk :: rest =>
    let tail := compileDocLinksHtml hscope rest
    match compileSingleHtmlLink hscope lk with
    | Sum.inr rlink =>
      { emittedLinks  := rlink :: tail.emittedLinks
        resolvedCount := tail.resolvedCount + 1
        brokenLinks   := tail.brokenLinks }
    | Sum.inl diag =>
      { emittedLinks  := tail.emittedLinks
        resolvedCount := tail.resolvedCount
        brokenLinks   := diag :: tail.brokenLinks }

/-- Registry of all `(page, anchor)` targets actually emitted by the HTML site generator
    (declaration cards + parameter anchor chips from `dg_render_param_anchors` / `render_item_card`). -/
abbrev AnchorRegistry := List (String × String)

/-- Well-formedness of an `HtmlDocScope` against an emitted `AnchorRegistry`:
    1. Every parameter anchor `(currentPage, paramAnchorId (normalizeOwnerAnchor ownerAnchor) p)`
       is present in `registry`.
    2. Every `entry ∈ symTable` has its target `(resolvedPage, entry.anchor)` in `registry`
       AND its canonical `href` passes `isSafeHref`. -/
def HtmlDocScope.AnchoredIn (hscope : HtmlDocScope) (registry : AnchorRegistry) : Prop :=
  (∀ p ∈ hscope.paramNames,
    (hscope.currentPage, paramAnchorId (normalizeOwnerAnchor hscope.ownerAnchor) p) ∈ registry) ∧
  (∀ e ∈ hscope.symTable,
    ((if e.page == "" then hscope.currentPage else e.page), e.anchor) ∈ registry ∧
    isSafeHref e.href = true)

/-! ### Part 4 HTML Doc Compiler Soundness & Zero-Dangling-Target Theorems -/

/-- Exact conservation law: every candidate `[symbol]` link is either resolved into an `<a>`
    hyperlink or recorded as a `BrokenDocLink` diagnostic. -/
theorem html_compile_conservation (hscope : HtmlDocScope) (links : List DocLinkSpan) :
    let res := compileDocLinksHtml hscope links
    res.resolvedCount = res.emittedLinks.length ∧
    res.resolvedCount + res.brokenLinks.length = links.length := by
  induction links with
  | nil => simp [compileDocLinksHtml]
  | cons lk rest ih =>
    dsimp only at ih ⊢
    unfold compileDocLinksHtml
    cases compileSingleHtmlLink hscope lk with
    | inl diag =>
      simp only [List.length_cons]
      omega
    | inr rlink =>
      simp only [List.length_cons]
      omega

/-- `--deny-warnings` returns exit code `0` iff there are zero `BrokenDocLink` diagnostics. -/
theorem denyWarningsExitCode_zero_iff (res : DocHtmlCompileResult) :
    docHtmlDenyWarningsExitCode res = 0 ↔ res.brokenLinks = [] := by
  unfold docHtmlDenyWarningsExitCode
  cases h : res.brokenLinks with
  | nil => simp
  | cons _ _ => simp

/-- Every emitted HTML link unconditionally passes `isSafeHref`. -/
theorem compileSingleHtmlLink_safe_href (hscope : HtmlDocScope) (lk : DocLinkSpan)
    (rlink : RenderedHtmlLink)
    (hOk : compileSingleHtmlLink hscope lk = Sum.inr rlink) :
    isSafeHref rlink.href = true := by
  unfold compileSingleHtmlLink at hOk
  dsimp only at hOk
  split at hOk
  · split at hOk
    · rename_i hSafe
      injection hOk with heq; subst heq; exact hSafe
    · cases hOk
  · cases hfind : findHtmlTarget hscope.symTable lk.rawName with
    | none => rw [hfind] at hOk; cases hOk
    | some entry =>
      rw [hfind] at hOk
      dsimp only at hOk
      split at hOk
      · rename_i hSafe
        injection hOk with heq; subst heq; exact hSafe
      · cases hOk

/-- Single-link Zero-Dangling-Target Theorem: whenever `hscope` is anchored in `registry`,
    any emitted `RenderedHtmlLink` points to a real `(page, anchor) ∈ registry`. -/
theorem compileSingleHtmlLink_zero_dangling (hscope : HtmlDocScope) (registry : AnchorRegistry)
    (hAnch : hscope.AnchoredIn registry) (lk : DocLinkSpan) (rlink : RenderedHtmlLink)
    (hOk : compileSingleHtmlLink hscope lk = Sum.inr rlink) :
    (rlink.page, rlink.anchor) ∈ registry ∧ isSafeHref rlink.href = true := by
  have hSafe := compileSingleHtmlLink_safe_href hscope lk rlink hOk
  unfold compileSingleHtmlLink at hOk
  dsimp only at hOk
  split at hOk
  · rename_i hParamCond
    have hMem : lk.rawName ∈ hscope.paramNames := by
      simp only [Bool.and_eq_true, List.contains_iff_exists_mem_beq] at hParamCond
      rcases hParamCond.2 with ⟨p, hp, hpeq⟩
      have : lk.rawName = p := by simpa using hpeq
      subst this; exact hp
    split at hOk
    · injection hOk with heq; subst heq
      exact ⟨hAnch.1 lk.rawName hMem, hSafe⟩
    · cases hOk
  · cases hfind : findHtmlTarget hscope.symTable lk.rawName with
    | none => rw [hfind] at hOk; cases hOk
    | some entry =>
      rw [hfind] at hOk
      dsimp only at hOk
      have hEntryMem := List.mem_of_find?_eq_some hfind
      split at hOk
      · injection hOk with heq; subst heq
        exact ⟨(hAnch.2 entry hEntryMem).1, hSafe⟩
      · cases hOk

/-- Master HTML Zero-Dangling-Target Theorem: across an entire doc comment, EVERY emitted
    `<a>` hyperlink resolves to an existing `(page, anchor)` in `registry` with a safe href. -/
theorem compileDocLinksHtml_zero_dangling (hscope : HtmlDocScope) (registry : AnchorRegistry)
    (hAnch : hscope.AnchoredIn registry) (links : List DocLinkSpan) :
    ∀ rlink ∈ (compileDocLinksHtml hscope links).emittedLinks,
      (rlink.page, rlink.anchor) ∈ registry ∧ isSafeHref rlink.href = true := by
  induction links with
  | nil => intro _ h; cases h
  | cons lk rest ih =>
    intro rlink hr
    unfold compileDocLinksHtml at hr
    cases hstep : compileSingleHtmlLink hscope lk with
    | inl diag =>
      rw [hstep] at hr
      exact ih rlink hr
    | inr rl =>
      rw [hstep] at hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | htail
      · exact compileSingleHtmlLink_zero_dangling hscope registry hAnch lk rlink hstep
      · exact ih rlink htail

/-! ============================================================================
    PART 5 — LSP Go-To-Definition & Hover Operational Semantics (`doc_dispatch.zed`)
    ============================================================================ -/

/-- Definition location returned by `textDocument/definition`. Mirrors `DefLocation`. -/
structure DefLocation where
  ok     : Bool
  fileId : Nat
  line   : Nat
  col    : Nat
  kind   : SymKind
  deriving DecidableEq, Repr

/-- Source-code span hover payload. Mirrors `HoverResponse`. -/
structure SpanHoverFact where
  ok        : Bool
  startByte : Nat
  endByte   : Nat
  tyName    : String
  symOpt    : Option DocSymDef
  deriving DecidableEq, Repr

/-- Source-code definition reference entry (for code spans outside doc comments). -/
structure SourceDefEntry where
  startByte : Nat
  endByte   : Nat
  target    : DocSymDef
  deriving DecidableEq, Repr

/-- Unsealed source definition index. Mirrors `DefIndex`. -/
structure DefIndex where
  fileId  : Nat
  valid   : Bool
  entries : List SourceDefEntry
  deriving DecidableEq, Repr

/-- Sealed `O(log N)` source definition index. Mirrors `SealedDefIndex`. -/
structure SealedDefIndex where
  idx     : DefIndex
  sorted  : Bool
  deriving DecidableEq, Repr

/-- Unsealed source span-fact index. Mirrors `SpanFactIndex`. -/
structure SpanFactIndex where
  fileId : Nat
  valid  : Bool
  facts  : List SpanHoverFact
  deriving DecidableEq, Repr

/-- Sealed `O(log N)` source span-fact index. Mirrors `SealedSpanIndex`. -/
structure SealedSpanIndex where
  idx    : SpanFactIndex
  sorted : Bool
  deriving DecidableEq, Repr

/-- Unified `textDocument/definition` result. Mirrors `LspDefResult` in `doc_dispatch.zed`. -/
structure LspDefResult where
  ok           : Bool
  fromDocLink  : Bool
  linkStart    : Nat
  linkEnd      : Nat
  targetName   : String
  defStartByte : Nat
  defEndByte   : Nat
  location     : Option DefLocation
  deriving DecidableEq, Repr

/-- Unified `textDocument/hover` result. Mirrors `LspHoverResult` in `doc_dispatch.zed`. -/
structure LspHoverResult where
  ok          : Bool
  fromDocLink : Bool
  linkStart   : Nat
  linkEnd     : Nat
  targetName  : String
  markdown    : String
  deriving DecidableEq, Repr

/-- LSP document context bundling parsed source lines and lexical scope.
    Mirrors `LspDocContext` in `doc_dispatch.zed`. -/
structure LspDocContext where
  lines : List SourceLine
  scope : LexicalScope
  deriving DecidableEq, Repr

/-- Format LSP hover Markdown tooltip for a resolved `DocSymDef`.
    Mirrors `format_doc_link_hover` in `doc_links.zed`. -/
def formatDocLinkHover (sym : DocSymDef) : String :=
  let ks := sym.kind.toKindStr
  let header :=
    if ks != "" && sym.signature != "" then "(" ++ ks ++ ") " ++ sym.signature
    else if sym.signature != "" then sym.signature
    else if ks != "" then "(" ++ ks ++ ") " ++ sym.name
    else sym.name
  let base := "```zed\n" ++ header ++ "\n```"
  if sym.doc != "" then base ++ "\n\n" ++ sym.doc else base

/-- Failed `LspDefResult`. Mirrors `dd_fail_def`. -/
def failDefResult : LspDefResult :=
  { ok := false, fromDocLink := false, linkStart := 0, linkEnd := 0,
    targetName := "", defStartByte := 0, defEndByte := 0, location := none }

/-- Failed `LspHoverResult`. Mirrors `dd_fail_hover`. -/
def failHoverResult : LspHoverResult :=
  { ok := false, fromDocLink := false, linkStart := 0, linkEnd := 0,
    targetName := "", markdown := "" }

/-- Source-code definition lookup in `DefIndex`. Mirrors `lsp_handle_definition`. -/
def lookupSourceDef (defs : DefIndex) (reqFile pos : Nat) : Option SourceDefEntry :=
  if reqFile != defs.fileId || !defs.valid then none
  else defs.entries.find? (fun e => e.startByte ≤ pos && pos < e.endByte)

/-- Sealed source-code definition lookup (identical semantics when `s.idx.valid = true`). -/
def lookupSourceDefSealed (s : SealedDefIndex) (reqFile pos : Nat) : Option SourceDefEntry :=
  if reqFile != s.idx.fileId then none
  else s.idx.entries.find? (fun e => e.startByte ≤ pos && pos < e.endByte)

/-- Source-code hover lookup in `SpanFactIndex`. Mirrors `lsp_handle_hover`. -/
def lookupSourceHover (spans : SpanFactIndex) (reqFile pos : Nat) : Option SpanHoverFact :=
  if reqFile != spans.fileId || !spans.valid then none
  else spans.facts.find? (fun f => f.ok && f.startByte ≤ pos && pos < f.endByte)

/-- Sealed source-code hover lookup. -/
def lookupSourceHoverSealed (s : SealedSpanIndex) (reqFile pos : Nat) : Option SpanHoverFact :=
  if reqFile != s.idx.fileId then none
  else s.idx.facts.find? (fun f => f.ok && f.startByte ≤ pos && pos < f.endByte)

/-- Build `LspDefResult` from a doc-comment `[symbol]` link. Mirrors `dd_def_from_doc_link`. -/
def defFromDocLink (ctx : LspDocContext) (lk : DocLinkSpan) : LspDefResult :=
  match resolveDocLinkTarget ctx.scope lk with
  | none => failDefResult
  | some sym =>
    { ok := true
      fromDocLink := true
      linkStart := lk.startByte
      linkEnd := lk.endByte
      targetName := sym.name
      defStartByte := sym.startByte
      defEndByte := sym.endByte
      location := some
        { ok := true
          fileId := sym.fileId
          line := sym.line
          col := sym.col
          kind := sym.kind } }

/-- Build `LspHoverResult` from a doc-comment `[symbol]` link. Mirrors `dd_hover_from_doc_link`. -/
def hoverFromDocLink (ctx : LspDocContext) (lk : DocLinkSpan) : LspHoverResult :=
  match resolveDocLinkTarget ctx.scope lk with
  | none => failHoverResult
  | some sym =>
    { ok := true
      fromDocLink := true
      linkStart := lk.startByte
      linkEnd := lk.endByte
      targetName := sym.name
      markdown := formatDocLinkHover sym }

/-- Build `LspHoverResult` from a source-code span fact. Mirrors `dd_hover_from_source`. -/
def hoverFromSource (fact : SpanHoverFact) : LspHoverResult :=
  match fact.symOpt with
  | some sym =>
    { ok := true
      fromDocLink := false
      linkStart := 0
      linkEnd := 0
      targetName := sym.name
      markdown := formatDocLinkHover sym }
  | none =>
    { ok := true
      fromDocLink := false
      linkStart := 0
      linkEnd := 0
      targetName := ""
      markdown := "```zed\n" ++ fact.tyName ++ "\n```" }

/-- Unified `textDocument/definition` at UTF-8 byte offset `pos`.
    Mirrors `lsp_definition_with_docs` in `doc_dispatch.zed`. -/
def lspDefinitionWithDocs (defs : DefIndex) (reqFile pos : Nat) (ctx : LspDocContext) :
    LspDefResult :=
  match lookupSourceDef defs reqFile pos with
  | some entry =>
    { ok := true
      fromDocLink := false
      linkStart := 0
      linkEnd := 0
      targetName := entry.target.name
      defStartByte := entry.target.startByte
      defEndByte := entry.target.endByte
      location := some
        { ok := true
          fileId := entry.target.fileId
          line := entry.target.line
          col := entry.target.col
          kind := entry.target.kind } }
  | none =>
    if reqFile != defs.fileId || !defs.valid then failDefResult
    else
      match docLinkAtOffsetBsearch (extractDocLinks ctx.lines) pos with
      | none => failDefResult
      | some lk => defFromDocLink ctx lk

/-- Sealed `O(log N)` variant of `lspDefinitionWithDocs`.
    Mirrors `lsp_definition_sealed_with_docs`. -/
def lspDefinitionSealedWithDocs (s : SealedDefIndex) (reqFile pos : Nat) (ctx : LspDocContext) :
    LspDefResult :=
  match lookupSourceDefSealed s reqFile pos with
  | some entry =>
    { ok := true
      fromDocLink := false
      linkStart := 0
      linkEnd := 0
      targetName := entry.target.name
      defStartByte := entry.target.startByte
      defEndByte := entry.target.endByte
      location := some
        { ok := true
          fileId := entry.target.fileId
          line := entry.target.line
          col := entry.target.col
          kind := entry.target.kind } }
  | none =>
    if reqFile != s.idx.fileId then failDefResult
    else
      match docLinkAtOffsetBsearch (extractDocLinks ctx.lines) pos with
      | none => failDefResult
      | some lk => defFromDocLink ctx lk

/-- Unified `textDocument/hover` at UTF-8 byte offset `pos`.
    Mirrors `lsp_hover_with_docs` in `doc_dispatch.zed`. -/
def lspHoverWithDocs (spans : SpanFactIndex) (reqFile pos : Nat) (ctx : LspDocContext) :
    LspHoverResult :=
  match lookupSourceHover spans reqFile pos with
  | some fact => hoverFromSource fact
  | none =>
    if reqFile != spans.fileId || !spans.valid then failHoverResult
    else
      match docLinkAtOffsetBsearch (extractDocLinks ctx.lines) pos with
      | none => failHoverResult
      | some lk => hoverFromDocLink ctx lk

/-- Sealed `O(log N)` variant of `lspHoverWithDocs`.
    Mirrors `lsp_hover_sealed_with_docs`. -/
def lspHoverSealedWithDocs (s : SealedSpanIndex) (reqFile pos : Nat) (ctx : LspDocContext) :
    LspHoverResult :=
  match lookupSourceHoverSealed s reqFile pos with
  | some fact => hoverFromSource fact
  | none =>
    if reqFile != s.idx.fileId then failHoverResult
    else
      match docLinkAtOffsetBsearch (extractDocLinks ctx.lines) pos with
      | none => failHoverResult
      | some lk => hoverFromDocLink ctx lk

/-- Unified `textDocument/definition` at 0-based `(line, col)`.
    Mirrors `lsp_definition_at_line_col`. -/
def lspDefinitionAtLineCol (defs : DefIndex) (reqFile line col : Nat) (ctx : LspDocContext) :
    LspDefResult :=
  if reqFile != defs.fileId || !defs.valid then failDefResult
  else
    match docLinkAtLineCol (extractDocLinks ctx.lines) line col with
    | none => failDefResult
    | some lk => defFromDocLink ctx lk

/-- Unified `textDocument/hover` at 0-based `(line, col)`.
    Mirrors `lsp_hover_at_line_col`. -/
def lspHoverAtLineCol (spans : SpanFactIndex) (reqFile line col : Nat) (ctx : LspDocContext) :
    LspHoverResult :=
  if reqFile != spans.fileId || !spans.valid then failHoverResult
  else
    match docLinkAtLineCol (extractDocLinks ctx.lines) line col with
    | none => failHoverResult
    | some lk => hoverFromDocLink ctx lk

/-! ### Part 5 Preservation, Progress, Zero-Dangling & Sealed Equivalence Theorems -/

/-- Progress for `textDocument/definition`: on any resolvable doc-comment `[symbol]` outside
    source spans, `lspDefinitionWithDocs` succeeds with a non-dangling, well-formed location. -/
theorem lsp_def_progress_on_doc_link (defs : DefIndex) (reqFile pos : Nat) (ctx : LspDocContext)
    (lk : DocLinkSpan) (tier : ResolveTier) (sym : DocSymDef)
    (hFile : reqFile = defs.fileId) (hValid : defs.valid = true)
    (hNoSrc : lookupSourceDef defs reqFile pos = none)
    (hHit : docLinkAtOffsetBsearch (extractDocLinks ctx.lines) pos = some lk)
    (hWf : ctx.scope.WellFormed)
    (hRes : resolveLexical ctx.scope lk = some (tier, sym)) :
    let res := lspDefinitionWithDocs defs reqFile pos ctx
    res.ok = true ∧ res.fromDocLink = true ∧
    res.linkStart = lk.startByte ∧ res.linkEnd = lk.endByte ∧
    res.targetName = sym.name ∧ res.defStartByte < res.defEndByte ∧
    res.location = some { ok := true, fileId := sym.fileId, line := sym.line, col := sym.col, kind := sym.kind } := by
  have ⟨_, hSymWf, _⟩ := resolveLexical_preserves_wellformed ctx.scope lk tier sym hWf hRes
  have hTgt : resolveDocLinkTarget ctx.scope lk = some sym := by
    simp [resolveDocLinkTarget, hRes]
  unfold lspDefinitionWithDocs
  rw [hNoSrc]
  simp [hFile, hValid, hHit, defFromDocLink, hTgt, hSymWf.2]

/-- Progress for `textDocument/hover`: on any resolvable doc-comment `[symbol]` outside
    source spans, `lspHoverWithDocs` succeeds and renders `formatDocLinkHover sym`. -/
theorem lsp_hover_progress_on_doc_link (spans : SpanFactIndex) (reqFile pos : Nat) (ctx : LspDocContext)
    (lk : DocLinkSpan) (tier : ResolveTier) (sym : DocSymDef)
    (hFile : reqFile = spans.fileId) (hValid : spans.valid = true)
    (hNoSrc : lookupSourceHover spans reqFile pos = none)
    (hHit : docLinkAtOffsetBsearch (extractDocLinks ctx.lines) pos = some lk)
    (hRes : resolveLexical ctx.scope lk = some (tier, sym)) :
    let res := lspHoverWithDocs spans reqFile pos ctx
    res.ok = true ∧ res.fromDocLink = true ∧
    res.linkStart = lk.startByte ∧ res.linkEnd = lk.endByte ∧
    res.targetName = sym.name ∧ res.markdown = formatDocLinkHover sym := by
  have hTgt : resolveDocLinkTarget ctx.scope lk = some sym := by
    simp [resolveDocLinkTarget, hRes]
  unfold lspHoverWithDocs
  rw [hNoSrc]
  simp [hFile, hValid, hHit, hoverFromDocLink, hTgt]

/-- Zero-Dangling-Target Theorem for LSP Go-to-Definition: whenever `lspDefinitionWithDocs`
    succeeds via a doc-comment link, the returned `DefLocation` and byte span come directly
    from a well-formed, authorized `DocSymDef` in `ctx.scope`. -/
theorem lsp_def_zero_dangling_target (defs : DefIndex) (reqFile pos : Nat) (ctx : LspDocContext)
    (hWf : ctx.scope.WellFormed)
    (hOk : (lspDefinitionWithDocs defs reqFile pos ctx).ok = true)
    (hFromDoc : (lspDefinitionWithDocs defs reqFile pos ctx).fromDocLink = true) :
    ∃ (lk : DocLinkSpan) (tier : ResolveTier) (sym : DocSymDef),
      docLinkAtOffsetBsearch (extractDocLinks ctx.lines) pos = some lk ∧
      LexResolvesTo ctx.scope lk tier sym ∧
      sym.WellFormed ∧
      (lspDefinitionWithDocs defs reqFile pos ctx).location =
        some { ok := true, fileId := sym.fileId, line := sym.line, col := sym.col, kind := sym.kind } ∧
      (lspDefinitionWithDocs defs reqFile pos ctx).defStartByte = sym.startByte ∧
      (lspDefinitionWithDocs defs reqFile pos ctx).defEndByte = sym.endByte := by
  unfold lspDefinitionWithDocs at hOk hFromDoc ⊢
  cases hSrc : lookupSourceDef defs reqFile pos with
  | some entry =>
    rw [hSrc] at hFromDoc
    simp at hFromDoc
  | none =>
    rw [hSrc] at hOk hFromDoc
    dsimp only at hOk hFromDoc ⊢
    by_cases hBad : (reqFile != defs.fileId || !defs.valid) = true
    · rw [hBad] at hOk; simp [failDefResult] at hOk
    · have hBadF : (reqFile != defs.fileId || !defs.valid) = false := Bool.eq_false_iff.mpr hBad
      rw [hBadF] at hOk hFromDoc ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk hFromDoc ⊢
      cases hLk : docLinkAtOffsetBsearch (extractDocLinks ctx.lines) pos with
      | none => rw [hLk] at hOk; simp [failDefResult] at hOk
      | some lk =>
        rw [hLk] at hOk hFromDoc
        dsimp only at hOk hFromDoc ⊢
        unfold defFromDocLink at hOk hFromDoc ⊢
        cases hLex : resolveLexical ctx.scope lk with
        | none =>
          have hTgt : resolveDocLinkTarget ctx.scope lk = none := by simp [resolveDocLinkTarget, hLex]
          rw [hTgt] at hOk; simp [failDefResult] at hOk
        | some pair =>
          rcases pair with ⟨tier, sym⟩
          have hTgt : resolveDocLinkTarget ctx.scope lk = some sym := by simp [resolveDocLinkTarget, hLex]
          rw [hTgt]
          have ⟨_, hSymWf, _⟩ := resolveLexical_preserves_wellformed ctx.scope lk tier sym hWf hLex
          refine ⟨lk, tier, sym, rfl, (lexResolvesTo_iff_resolveLexical ..).mpr hLex, hSymWf, rfl, rfl, rfl⟩

/-- Sealed `O(log N)` definition dispatch is observationally identical to unsealed dispatch
    whenever `s.idx.valid = true`. -/
theorem sealed_unsealed_def_equiv (s : SealedDefIndex) (reqFile pos : Nat) (ctx : LspDocContext)
    (hValid : s.idx.valid = true) :
    lspDefinitionSealedWithDocs s reqFile pos ctx =
    lspDefinitionWithDocs s.idx reqFile pos ctx := by
  have hLookup : lookupSourceDefSealed s reqFile pos = lookupSourceDef s.idx reqFile pos := by
    simp [lookupSourceDefSealed, lookupSourceDef, hValid]
  simp [lspDefinitionSealedWithDocs, lspDefinitionWithDocs, hLookup, hValid]

/-- Sealed `O(log N)` hover dispatch is observationally identical to unsealed dispatch
    whenever `s.idx.valid = true`. -/
theorem sealed_unsealed_hover_equiv (s : SealedSpanIndex) (reqFile pos : Nat) (ctx : LspDocContext)
    (hValid : s.idx.valid = true) :
    lspHoverSealedWithDocs s reqFile pos ctx =
    lspHoverWithDocs s.idx reqFile pos ctx := by
  have hLookup : lookupSourceHoverSealed s reqFile pos = lookupSourceHover s.idx reqFile pos := by
    simp [lookupSourceHoverSealed, lookupSourceHover, hValid]
  simp [lspHoverSealedWithDocs, lspHoverWithDocs, hLookup, hValid]

/-! ============================================================================
    PART 6 — Go-To-Definition / Hover Consistency & Cross-Compiler Equivalence
    ============================================================================ -/

/-- Exact Go-to-Definition / Hover Success Biconditional:
    On any doc-comment cursor position (outside source spans, with valid indices for `reqFile`),
    `textDocument/definition` succeeds **if and only if** `textDocument/hover` succeeds. -/
theorem lsp_def_hover_ok_iff (defs : DefIndex) (spans : SpanFactIndex)
    (reqFile pos : Nat) (ctx : LspDocContext)
    (hFileDef : reqFile = defs.fileId) (hValidDef : defs.valid = true)
    (hFileSpan : reqFile = spans.fileId) (hValidSpan : spans.valid = true)
    (hNoSrcDef : lookupSourceDef defs reqFile pos = none)
    (hNoSrcSpan : lookupSourceHover spans reqFile pos = none) :
    (lspDefinitionWithDocs defs reqFile pos ctx).ok = true ↔
    (lspHoverWithDocs spans reqFile pos ctx).ok = true := by
  unfold lspDefinitionWithDocs lspHoverWithDocs
  rw [hNoSrcDef, hNoSrcSpan]
  have hf1 : (reqFile != defs.fileId) = false := by simp [hFileDef]
  have hf2 : (reqFile != spans.fileId) = false := by simp [hFileSpan]
  simp only [hf1, hf2, hValidDef, hValidSpan, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases docLinkAtOffsetBsearch (extractDocLinks ctx.lines) pos with
  | none => simp [failDefResult, failHoverResult]
  | some lk =>
    simp only [defFromDocLink, hoverFromDocLink]
    cases resolveDocLinkTarget ctx.scope lk with
    | none => simp [failDefResult, failHoverResult]
    | some _ => simp

/-- Exact Go-to-Definition / Hover Target Agreement:
    Whenever `textDocument/definition` and `textDocument/hover` are invoked on a doc-comment
    position and succeed, they resolve to the **exact same** `DocLinkSpan` and `DocSymDef`:
    identical `linkStart`, `linkEnd`, `targetName`, and hover Markdown formatted from the
    exact symbol whose `DefLocation` is returned by F12. -/
theorem lsp_def_hover_exact_target_agreement (defs : DefIndex) (spans : SpanFactIndex)
    (reqFile pos : Nat) (ctx : LspDocContext)
    (hFileDef : reqFile = defs.fileId) (hValidDef : defs.valid = true)
    (hFileSpan : reqFile = spans.fileId) (hValidSpan : spans.valid = true)
    (hNoSrcDef : lookupSourceDef defs reqFile pos = none)
    (hNoSrcSpan : lookupSourceHover spans reqFile pos = none)
    (hDefOk : (lspDefinitionWithDocs defs reqFile pos ctx).ok = true) :
    let d := lspDefinitionWithDocs defs reqFile pos ctx
    let h := lspHoverWithDocs spans reqFile pos ctx
    h.ok = true ∧
    d.fromDocLink = true ∧ h.fromDocLink = true ∧
    d.linkStart = h.linkStart ∧
    d.linkEnd = h.linkEnd ∧
    d.targetName = h.targetName ∧
    ∃ (sym : DocSymDef),
      d.targetName = sym.name ∧
      h.markdown = formatDocLinkHover sym ∧
      d.location = some { ok := true, fileId := sym.fileId, line := sym.line, col := sym.col, kind := sym.kind } := by
  unfold lspDefinitionWithDocs at hDefOk ⊢
  unfold lspHoverWithDocs
  rw [hNoSrcDef] at hDefOk ⊢
  rw [hNoSrcSpan]
  have hf1 : (reqFile != defs.fileId) = false := by simp [hFileDef]
  have hf2 : (reqFile != spans.fileId) = false := by simp [hFileSpan]
  simp only [hf1, hf2, hValidDef, hValidSpan, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hDefOk ⊢
  cases hLk : docLinkAtOffsetBsearch (extractDocLinks ctx.lines) pos with
  | none =>
    rw [hLk] at hDefOk; simp [failDefResult] at hDefOk
  | some lk =>
    rw [hLk] at hDefOk
    simp only [defFromDocLink, hoverFromDocLink] at hDefOk ⊢
    cases hRes : resolveDocLinkTarget ctx.scope lk with
    | none =>
      rw [hRes] at hDefOk; simp [failDefResult] at hDefOk
    | some sym =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, sym, rfl, rfl, rfl⟩

/-- Source-Hover Parity Theorem: hovering a `[symbol]` inside a doc comment yields the
    **exact same Markdown tooltip** as hovering a source-code span referencing `sym`. -/
theorem lsp_doc_hover_matches_source_hover (spans : SpanFactIndex) (ctx : LspDocContext)
    (reqFile docPos : Nat) (lk : DocLinkSpan) (sym : DocSymDef) (srcFact : SpanHoverFact)
    (hFile : reqFile = spans.fileId) (hValid : spans.valid = true)
    (hNoSrc : lookupSourceHover spans reqFile docPos = none)
    (hHit : docLinkAtOffsetBsearch (extractDocLinks ctx.lines) docPos = some lk)
    (hRes : resolveDocLinkTarget ctx.scope lk = some sym)
    (hSrcSym : srcFact.symOpt = some sym) :
    (lspHoverWithDocs spans reqFile docPos ctx).markdown = (hoverFromSource srcFact).markdown := by
  unfold lspHoverWithDocs
  rw [hNoSrc]
  simp [hFile, hValid, hHit, hoverFromDocLink, hRes, hoverFromSource, hSrcSym]

/-- Line/Column Consistency: `lspDefinitionAtLineCol` and `lspHoverAtLineCol` agree
    on success, span bounds, and target symbol name. -/
theorem lsp_def_hover_line_col_consistency (defs : DefIndex) (spans : SpanFactIndex)
    (reqFile line col : Nat) (ctx : LspDocContext)
    (hFileDef : reqFile = defs.fileId) (hValidDef : defs.valid = true)
    (hFileSpan : reqFile = spans.fileId) (hValidSpan : spans.valid = true) :
    let d := lspDefinitionAtLineCol defs reqFile line col ctx
    let h := lspHoverAtLineCol spans reqFile line col ctx
    d.ok = h.ok ∧ d.linkStart = h.linkStart ∧ d.linkEnd = h.linkEnd ∧ d.targetName = h.targetName := by
  unfold lspDefinitionAtLineCol lspHoverAtLineCol
  have hf1 : (reqFile != defs.fileId) = false := by simp [hFileDef]
  have hf2 : (reqFile != spans.fileId) = false := by simp [hFileSpan]
  simp only [hf1, hf2, hValidDef, hValidSpan, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases docLinkAtLineCol (extractDocLinks ctx.lines) line col with
  | none => simp [failDefResult, failHoverResult]
  | some lk =>
    simp only [defFromDocLink, hoverFromDocLink]
    cases resolveDocLinkTarget ctx.scope lk with
    | none => simp [failDefResult, failHoverResult]
    | some _ => simp

/-! ### Cross-Compiler Synchronization: Zed LSP <-> HTML Doc Compiler -/

/-- Synchronized workspace invariant tying a single item/module doc context in the Zed LSP
    (`lscope`, for a fixed `lk` line window) to the compiled `HtmlDocScope` (`hscope`) and
    the site's emitted `AnchorRegistry`.

    This formalizes the exact construction performed by `doc_gen.zed` (`dg_build_scope_maps`)
    and `api_site_gen.zed` (`index_mod_items` + `render_item_card`):
    1. `hscope` is anchored in `registry` (all hrefs exist and pass `isSafeHref`).
    2. For item docs (`isModuleDoc = false`), `hscope.paramNames` is the exact list of
       parameter names in `paramsForLink lscope lk`, and every parameter anchor href is safe.
    3. `hscope.symTable` contains an entry for `name` iff `localDecls` or public `importedDecls`
       contains `name`, with Tier 2 (`localDecls`) shadowing Tier 3 (`importedDecls`), and
       the entry's `sig` equals `sym.signature`. -/
structure WorkspaceSync (lscope : LexicalScope) (hscope : HtmlDocScope)
    (registry : AnchorRegistry) (lk : DocLinkSpan) : Prop where
  anchored : hscope.AnchoredIn registry
  paramsSync :
    lk.isModuleDoc = false →
    (∀ name, hscope.paramNames.contains name = true ↔ (findSymByName (paramsForLink lscope lk) name).isSome = true) ∧
    (∀ name, hscope.paramNames.contains name = true →
      isSafeHref ("#" ++ paramAnchorId (normalizeOwnerAnchor hscope.ownerAnchor) name) = true)
  symTableSync :
    ∀ name,
      match findSymByName lscope.localDecls name with
      | some d =>
        ∃ e, findHtmlTarget hscope.symTable name = some e ∧ e.sig = d.signature
      | none =>
        match findPublicSymByName lscope.importedDecls name with
        | some imp =>
          ∃ e, findHtmlTarget hscope.symTable name = some e ∧ e.sig = imp.signature
        | none =>
          findHtmlTarget hscope.symTable name = none

/-- Cross-Compiler Resolution Bijection:
    Under `WorkspaceSync`, a doc-comment `[symbol]` resolves in the Zed LSP **if and only if**
    the HTML doc compiler resolves it into a non-dangling, safe `<a>` hyperlink (with zero
    `BrokenDocLink` diagnostics), and for non-parameter symbols the HTML tooltip signature
    matches the LSP symbol's `signature` verbatim. -/
theorem lsp_html_resolution_bijection (lscope : LexicalScope) (hscope : HtmlDocScope)
    (registry : AnchorRegistry) (lk : DocLinkSpan)
    (hSync : WorkspaceSync lscope hscope registry lk) :
    ((resolveLexical lscope lk).isSome = true ↔
      ∃ rlink, compileSingleHtmlLink hscope lk = Sum.inr rlink) ∧
    (∀ rlink, compileSingleHtmlLink hscope lk = Sum.inr rlink →
      (rlink.page, rlink.anchor) ∈ registry ∧ isSafeHref rlink.href = true) ∧
    (∀ sym, resolveLexical lscope lk = some (.tier2Local, sym) →
      ∃ rlink, compileSingleHtmlLink hscope lk = Sum.inr rlink ∧ rlink.titleSig = sym.signature) ∧
    (∀ sym, resolveLexical lscope lk = some (.tier3Imported, sym) →
      ∃ rlink, compileSingleHtmlLink hscope lk = Sum.inr rlink ∧ rlink.titleSig = sym.signature) := by
  have hNoDang : ∀ rlink, compileSingleHtmlLink hscope lk = Sum.inr rlink →
      (rlink.page, rlink.anchor) ∈ registry ∧ isSafeHref rlink.href = true :=
    fun rlink hOk => compileSingleHtmlLink_zero_dangling hscope registry hSync.anchored lk rlink hOk
  refine ⟨?_, hNoDang, ?_, ?_⟩
  · -- Biconditional: LSP resolves iff HTML resolves
    cases hMod : lk.isModuleDoc with
    | true =>
      have hParamsNil : paramsForLink lscope lk = [] := paramsForLink_moduleDoc_nil lscope lk hMod
      have hFindP : findSymByName (paramsForLink lscope lk) lk.rawName = none := by
        simp [hParamsNil, findSymByName]
      have hSt := hSync.symTableSync lk.rawName
      unfold resolveLexical compileSingleHtmlLink
      simp only [hFindP, hMod, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases hLoc : findSymByName lscope.localDecls lk.rawName with
      | some d =>
        rw [hLoc] at hSt
        rcases hSt with ⟨e, heFind, _⟩
        have hSafe := (hSync.anchored.2 e (List.mem_of_find?_eq_some heFind)).2
        rw [heFind]
        simp [hSafe]
      | none =>
        rw [hLoc] at hSt
        cases hImp : findPublicSymByName lscope.importedDecls lk.rawName with
        | some imp =>
          rw [hImp] at hSt
          rcases hSt with ⟨e, heFind, _⟩
          have hSafe := (hSync.anchored.2 e (List.mem_of_find?_eq_some heFind)).2
          rw [heFind]
          simp [hSafe]
        | none =>
          rw [hImp] at hSt
          rw [hSt]
          simp
    | false =>
      have ⟨hPSync, hPSafe⟩ := hSync.paramsSync hMod
      have hSt := hSync.symTableSync lk.rawName
      unfold resolveLexical compileSingleHtmlLink
      simp only [hMod, Bool.not_false, Bool.true_and]
      cases hFindP : findSymByName (paramsForLink lscope lk) lk.rawName with
      | some p =>
        have hCont : hscope.paramNames.contains lk.rawName = true :=
          (hPSync lk.rawName).mpr (by simp [hFindP])
        have hSafeP := hPSafe lk.rawName hCont
        rw [hCont]
        simp [hSafeP]
      | none =>
        have hNotCont : hscope.paramNames.contains lk.rawName = false := by
          cases hc : hscope.paramNames.contains lk.rawName with
          | false => rfl
          | true =>
            have hSome := (hPSync lk.rawName).mp hc
            rw [hFindP] at hSome; simp at hSome
        simp only [hNotCont, Bool.false_eq_true, ↓reduceIte]
        cases hLoc : findSymByName lscope.localDecls lk.rawName with
        | some d =>
          rw [hLoc] at hSt
          rcases hSt with ⟨e, heFind, _⟩
          have hSafe := (hSync.anchored.2 e (List.mem_of_find?_eq_some heFind)).2
          rw [heFind]
          simp [hSafe]
        | none =>
          rw [hLoc] at hSt
          cases hImp : findPublicSymByName lscope.importedDecls lk.rawName with
          | some imp =>
            rw [hImp] at hSt
            rcases hSt with ⟨e, heFind, _⟩
            have hSafe := (hSync.anchored.2 e (List.mem_of_find?_eq_some heFind)).2
            rw [heFind]
            simp [hSafe]
          | none =>
            rw [hImp] at hSt
            rw [hSt]
            simp
  · -- Tier 2 local signature agreement
    intro sym hLex
    unfold resolveLexical at hLex
    cases hFindP : findSymByName (paramsForLink lscope lk) lk.rawName with
    | some _ => rw [hFindP] at hLex; simp at hLex
    | none =>
      rw [hFindP] at hLex
      cases hLoc : findSymByName lscope.localDecls lk.rawName with
      | none =>
        rw [hLoc] at hLex
        cases hImp : findPublicSymByName lscope.importedDecls lk.rawName <;> rw [hImp] at hLex <;> simp at hLex
      | some d =>
        rw [hLoc] at hLex
        injection hLex with hp; injection hp with _ hs; subst hs
        have hSt := hSync.symTableSync lk.rawName
        rw [hLoc] at hSt
        rcases hSt with ⟨e, heFind, heSig⟩
        have hSafe := (hSync.anchored.2 e (List.mem_of_find?_eq_some heFind)).2
        have hNotParam : (!lk.isModuleDoc && hscope.paramNames.contains lk.rawName) = false := by
          cases hMod : lk.isModuleDoc with
          | true => simp
          | false =>
            simp only [Bool.not_false, Bool.true_and]
            cases hc : hscope.paramNames.contains lk.rawName with
            | false => rfl
            | true =>
              have hSome := ((hSync.paramsSync hMod).1 lk.rawName).mp hc
              rw [hFindP] at hSome; simp at hSome
        unfold compileSingleHtmlLink
        simp only [hNotParam, Bool.false_eq_true, ↓reduceIte, heFind, hSafe]
        exact ⟨_, rfl, heSig⟩
  · -- Tier 3 imported signature agreement
    intro sym hLex
    unfold resolveLexical at hLex
    cases hFindP : findSymByName (paramsForLink lscope lk) lk.rawName with
    | some _ => rw [hFindP] at hLex; simp at hLex
    | none =>
      rw [hFindP] at hLex
      cases hLoc : findSymByName lscope.localDecls lk.rawName with
      | some _ => rw [hLoc] at hLex; simp at hLex
      | none =>
        rw [hLoc] at hLex
        cases hImp : findPublicSymByName lscope.importedDecls lk.rawName with
        | none => rw [hImp] at hLex; simp at hLex
        | some imp =>
          rw [hImp] at hLex
          injection hLex with hp; injection hp with _ hs; subst hs
          have hSt := hSync.symTableSync lk.rawName
          rw [hLoc, hImp] at hSt
          rcases hSt with ⟨e, heFind, heSig⟩
          have hSafe := (hSync.anchored.2 e (List.mem_of_find?_eq_some heFind)).2
          have hNotParam : (!lk.isModuleDoc && hscope.paramNames.contains lk.rawName) = false := by
            cases hMod : lk.isModuleDoc with
            | true => simp
            | false =>
              simp only [Bool.not_false, Bool.true_and]
              cases hc : hscope.paramNames.contains lk.rawName with
              | false => rfl
              | true =>
                have hSome := ((hSync.paramsSync hMod).1 lk.rawName).mp hc
                rw [hFindP] at hSome; simp at hSome
          unfold compileSingleHtmlLink
          simp only [hNotParam, Bool.false_eq_true, ↓reduceIte, heFind, hSafe]
          exact ⟨_, rfl, heSig⟩

/-- Unresolved Equivalence: a doc-comment `[symbol]` is unresolved in the LSP
    **if and only if** the HTML doc compiler emits a `BrokenDocLink` diagnostic and
    `--deny-warnings` exits with code `1`. -/
theorem lsp_unresolved_iff_html_broken_link (lscope : LexicalScope) (hscope : HtmlDocScope)
    (registry : AnchorRegistry) (lk : DocLinkSpan)
    (hSync : WorkspaceSync lscope hscope registry lk) :
    resolveLexical lscope lk = none ↔
      (∃ diag, compileSingleHtmlLink hscope lk = Sum.inl diag) ∧
      docHtmlDenyWarningsExitCode (compileDocLinksHtml hscope [lk]) = 1 := by
  have hBij := (lsp_html_resolution_bijection lscope hscope registry lk hSync).1
  constructor
  · intro hNone
    cases hHtml : compileSingleHtmlLink hscope lk with
    | inr rlink =>
      have hSome := hBij.mpr ⟨rlink, hHtml⟩
      rw [hNone] at hSome; simp at hSome
    | inl diag =>
      refine ⟨⟨diag, rfl⟩, ?_⟩
      simp [compileDocLinksHtml, hHtml, docHtmlDenyWarningsExitCode]
  · intro ⟨⟨diag, hHtml⟩, _⟩
    cases hLex : resolveLexical lscope lk with
    | none => rfl
    | some pair =>
      have ⟨rlink, hOk⟩ := hBij.mp (by simp [hLex])
      rw [hHtml] at hOk
      cases hOk

/-- MASTER END-TO-END SOUNDNESS THEOREM:
    For any well-formed, monotone-layout Zed document and synchronized LSP + HTML doc workspace:
    1. Scanner emits well-formed, strictly sorted, pairwise-disjoint `[symbol]` spans, and
       `O(log N)` binary search cursor lookup equals linear scan.
    2. Lexical scope resolution is deterministic and respects strict tier shadowing
       (`param > local > public import`) with zero private-symbol leakage.
    3. Zero dangling targets in BOTH LSP (`DefLocation` backed by well-formed `DocSymDef`)
       and HTML doc compiler (every emitted `<a>` hits `registry` and passes `isSafeHref`).
    4. Exact Go-to-Definition / Hover consistency: F12 and Hover agree on success, span,
       target symbol, and Markdown tooltip.
    5. Cross-compiler LSP <-> HTML equivalence: a `[symbol]` resolves in LSP iff it resolves
       without `BrokenDocLink` in HTML. -/
theorem lsp_and_html_doc_comment_symbol_link_sound
    (defs : DefIndex) (spans : SpanFactIndex) (ctx : LspDocContext)
    (hscope : HtmlDocScope) (registry : AnchorRegistry)
    (reqFile pos : Nat) (lk : DocLinkSpan) (tier : ResolveTier) (sym : DocSymDef)
    (hMono : LinesMonotone ctx.lines)
    (hWf : ctx.scope.WellFormed)
    (hFileDef : reqFile = defs.fileId) (hValidDef : defs.valid = true)
    (hFileSpan : reqFile = spans.fileId) (hValidSpan : spans.valid = true)
    (hNoSrcDef : lookupSourceDef defs reqFile pos = none)
    (hNoSrcSpan : lookupSourceHover spans reqFile pos = none)
    (hHit : docLinkAtOffsetLinear (extractDocLinks ctx.lines) pos = some lk)
    (hRes : resolveLexical ctx.scope lk = some (tier, sym))
    (hSync : WorkspaceSync ctx.scope hscope registry lk) :
    let d := lspDefinitionWithDocs defs reqFile pos ctx
    let h := lspHoverWithDocs spans reqFile pos ctx
    -- (1) Binary search cursor lookup agrees with linear lookup
    docLinkAtOffsetBsearch (extractDocLinks ctx.lines) pos = some lk ∧
    -- (2) Big-step lexical soundness & well-formed target
    LexResolvesTo ctx.scope lk tier sym ∧
    sym.WellFormed ∧
    (tier = .tier3Imported → sym.isLocal = false) ∧
    -- (3) Exact Go-to-Definition / Hover consistency & zero dangling LSP target
    d.ok = true ∧ h.ok = true ∧
    d.fromDocLink = true ∧ h.fromDocLink = true ∧
    d.linkStart = h.linkStart ∧ d.linkEnd = h.linkEnd ∧
    d.targetName = sym.name ∧ h.targetName = sym.name ∧
    h.markdown = formatDocLinkHover sym ∧
    d.location = some { ok := true, fileId := sym.fileId, line := sym.line, col := sym.col, kind := sym.kind } ∧
    -- (4) Zero dangling HTML target & `--deny-warnings` exit code 0
    (∃ rlink, compileSingleHtmlLink hscope lk = Sum.inr rlink ∧
      (rlink.page, rlink.anchor) ∈ registry ∧ isSafeHref rlink.href = true) ∧
    docHtmlDenyWarningsExitCode (compileDocLinksHtml hscope [lk]) = 0 := by
  have ⟨hScanWf, hScanSort⟩ := extractDocLinks_sound ctx.lines hMono
  have hBsearch : docLinkAtOffsetBsearch (extractDocLinks ctx.lines) pos = some lk := by
    rw [docLinkAtOffsetBsearch_eq_linear (extractDocLinks ctx.lines) hScanSort
      (fun x hx => (hScanWf x hx).1) pos]
    exact hHit
  have ⟨_, hSymWf, hPub⟩ := resolveLexical_preserves_wellformed ctx.scope lk tier sym hWf hRes
  have hDefProg := lsp_def_progress_on_doc_link defs reqFile pos ctx lk tier sym
    hFileDef hValidDef hNoSrcDef hBsearch hWf hRes
  have hHovProg := lsp_hover_progress_on_doc_link spans reqFile pos ctx lk tier sym
    hFileSpan hValidSpan hNoSrcSpan hBsearch hRes
  have hBij := lsp_html_resolution_bijection ctx.scope hscope registry lk hSync
  have ⟨rlink, hHtmlOk⟩ := hBij.1.mp (by simp [hRes])
  have ⟨hReg, hSafe⟩ := hBij.2.1 rlink hHtmlOk
  refine ⟨hBsearch, (lexResolvesTo_iff_resolveLexical ..).mpr hRes, hSymWf, hPub,
    hDefProg.1, hHovProg.1, hDefProg.2.1, hHovProg.2.1,
    by rw [hDefProg.2.2.1, hHovProg.2.2.1],
    by rw [hDefProg.2.2.2.1, hHovProg.2.2.2.1],
    hDefProg.2.2.2.2.1, hHovProg.2.2.2.2.1,
    hHovProg.2.2.2.2.2, hDefProg.2.2.2.2.2.2,
    ⟨rlink, hHtmlOk, hReg, hSafe⟩,
    ?_⟩
  simp [compileDocLinksHtml, hHtmlOk, docHtmlDenyWarningsExitCode]

/-! ============================================================================
    PART 7 — Executable Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Shared concrete symbols for negative-control counterexamples. -/
def ncParamX : DocSymDef :=
  { name := "x", kind := .param, signature := "x: int", doc := "Input parameter x",
    fileId := 1, line := 5, col := 8, startByte := 80, endByte := 81,
    isLocal := true, ownerModule := "math" }

def ncLocalX : DocSymDef :=
  { name := "x", kind := .fn, signature := "fn x() -> int", doc := "Module-level fn x",
    fileId := 1, line := 20, col := 0, startByte := 200, endByte := 210,
    isLocal := false, ownerModule := "math" }

def ncPrivateHelper : DocSymDef :=
  { name := "secret_helper", kind := .fn, signature := "local fn secret_helper() -> int",
    doc := "Internal helper", fileId := 2, line := 3, col := 0, startByte := 30, endByte := 43,
    isLocal := true, ownerModule := "internal" }

def ncPublicApi : DocSymDef :=
  { name := "parse", kind := .fn, signature := "fn parse(src: Utf8String) -> Ast",
    doc := "Parses Zed source", fileId := 2, line := 10, col := 0, startByte := 100, endByte := 105,
    isLocal := false, ownerModule := "parser" }

def ncItemDocSpanX : DocLinkSpan :=
  { startByte := 10, endByte := 13, line := 3, col := 10, rawName := "x", isModuleDoc := false }

def ncModDocSpanX : DocLinkSpan :=
  { startByte := 10, endByte := 13, line := 3, col := 10, rawName := "x", isModuleDoc := true }

def ncOutOfWindowSpanX : DocLinkSpan :=
  { startByte := 40, endByte := 43, line := 12, col := 5, rawName := "x", isModuleDoc := false }

def ncScopeWithShadow : LexicalScope :=
  { moduleName := "math"
    itemParams := [{ docStartLine := 2, docEndLine := 4, ownerAnchor := "fn-compute", params := [ncParamX] }]
    localDecls := [ncLocalX]
    importedDecls := [ncPrivateHelper, ncPublicApi] }

/-- Negative Control 1: Skipping Tier-1 parameter lookup violates lexical shadowing!
    A buggy resolver that jumps straight to `localDecls` resolves `[x]` to module-level `ncLocalX`
    instead of the owning function's parameter `ncParamX`. -/
def buggyResolveSkipParam (scope : LexicalScope) (lk : DocLinkSpan) : Option DocSymDef :=
  match findSymByName scope.localDecls lk.rawName with
  | some d => some d
  | none => findPublicSymByName scope.importedDecls lk.rawName

theorem neg_ctrl_skip_param_tier_breaks_shadowing :
    ¬ (∀ scope lk, buggyResolveSkipParam scope lk = resolveDocLinkTarget scope lk) := by
  intro h
  have hEq := h ncScopeWithShadow ncItemDocSpanX
  have hBug : buggyResolveSkipParam ncScopeWithShadow ncItemDocSpanX = some ncLocalX := by decide
  have hGood : resolveDocLinkTarget ncScopeWithShadow ncItemDocSpanX = some ncParamX := by decide
  rw [hBug, hGood] at hEq
  cases hEq

/-- Negative Control 2: Omitting the `isModuleDoc = false` guard on Tier-1 parameters
    leaks an item's local parameter into a `//!` module doc comment. -/
def buggyParamsIgnoreModDoc (scope : LexicalScope) (lk : DocLinkSpan) : List DocSymDef :=
  match scope.itemParams.find? (fun ip => ip.docStartLine ≤ lk.line && lk.line ≤ ip.docEndLine) with
  | some ip => ip.params
  | none => []

theorem neg_ctrl_param_in_module_doc_causes_leakage :
    ¬ (∀ scope lk, lk.isModuleDoc = true → buggyParamsIgnoreModDoc scope lk = []) := by
  intro h
  have hEq := h ncScopeWithShadow ncModDocSpanX rfl
  have hLeak : buggyParamsIgnoreModDoc ncScopeWithShadow ncModDocSpanX = [ncParamX] := by decide
  rw [hLeak] at hEq
  cases hEq

/-- Negative Control 3: Omitting the `[docStartLine, docEndLine]` window check leaks
    item A's parameter `x` into an unrelated item B's `///` doc comment at line 12. -/
def buggyParamsIgnoreWindow (scope : LexicalScope) : List DocSymDef :=
  match scope.itemParams with
  | [] => []
  | ip :: _ => ip.params

theorem neg_ctrl_drop_window_guard_causes_cross_item_leak :
    ¬ (∀ scope lk, buggyParamsIgnoreWindow scope = paramsForLink scope lk) := by
  intro h
  have hEq := h ncScopeWithShadow ncOutOfWindowSpanX
  have hBug : buggyParamsIgnoreWindow ncScopeWithShadow = [ncParamX] := by decide
  have hGood : paramsForLink ncScopeWithShadow ncOutOfWindowSpanX = [] := by decide
  rw [hBug, hGood] at hEq
  cases hEq

/-- Negative Control 4: Omitting the `!s.isLocal` encapsulation guard on Tier-3 imports
    leaks private helper `secret_helper` across module boundaries. -/
def buggyFindImportNoPrivGuard (syms : List DocSymDef) (target : String) : Option DocSymDef :=
  findSymByName syms target

theorem neg_ctrl_drop_local_guard_leaks_private_sym :
    ¬ (∀ syms target s, buggyFindImportNoPrivGuard syms target = some s → s.isLocal = false) := by
  intro h
  have hLeak : buggyFindImportNoPrivGuard [ncPrivateHelper] "secret_helper" = some ncPrivateHelper := by decide
  have hFalse := h [ncPrivateHelper] "secret_helper" ncPrivateHelper hLeak
  have hTrue : ncPrivateHelper.isLocal = true := rfl
  rw [hTrue] at hFalse
  cases hFalse

/-- Negative Control 5: Omitting fenced-code exclusion in the scanner erroneously extracts
    `[Vec]` from inside a ` ``` ` fenced code block. -/
def buggyExtractNoFence : List SourceLine → List DocLinkSpan
  | [] => []
  | ln :: rest =>
    let (kind, content) := classifyDocLineChars ln.chars
    let contentStart := ln.lineStart + (ln.chars.length - content.length)
    match kind with
    | .nonDoc => buggyExtractNoFence rest
    | .itemDoc => scanDocLine ln.lineIdx ln.lineStart contentStart false content ++ buggyExtractNoFence rest
    | .moduleDoc => scanDocLine ln.lineIdx ln.lineStart contentStart true content ++ buggyExtractNoFence rest

def ncFencedLines : List SourceLine :=
  [ { lineIdx := 0, lineStart := 0,  chars := "/// ```zed".toList }
  , { lineIdx := 1, lineStart := 11, chars := "/// [Vec]".toList }
  , { lineIdx := 2, lineStart := 21, chars := "/// ```".toList } ]

theorem neg_ctrl_skip_fence_guard_links_code_block :
    ¬ (∀ lines, buggyExtractNoFence lines = extractDocLinks lines) := by
  intro h
  have hEq := h ncFencedLines
  have hBug : (buggyExtractNoFence ncFencedLines).length = 1 := by decide
  have hGood : (extractDocLinks ncFencedLines).length = 0 := by decide
  have hLen := congrArg List.length hEq
  omega

/-- Negative Control 6: Omitting inline-code exclusion erroneously links `[x]` inside `` `[x]` ``. -/
def buggyScanNoInlineCode (lineIdx lineStart : Nat) (isModDoc : Bool) :
    Nat → List Char → Nat → List DocLinkSpan
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | fuel + 1, c :: rest, pos =>
    if c == '[' then
      match scanCloseBracket rest (pos + 1) [] with
      | some (inner, afterRb, closePos) =>
        let raw := String.ofList inner
        let tail := buggyScanNoInlineCode lineIdx lineStart isModDoc fuel afterRb (closePos + 1)
        if isValidDocLinkName raw then
          { startByte := pos, endByte := closePos + 1, line := lineIdx,
            col := pos - lineStart, rawName := raw, isModuleDoc := isModDoc } :: tail
        else tail
      | none => buggyScanNoInlineCode lineIdx lineStart isModDoc fuel rest (pos + 1)
    else buggyScanNoInlineCode lineIdx lineStart isModDoc fuel rest (pos + 1)

theorem neg_ctrl_skip_inline_code_guard_links_backticks :
    ¬ (∀ cs, buggyScanNoInlineCode 0 0 false (cs.length + 1) cs 0 = scanDocContent 0 0 false cs 0) := by
  intro h
  let cs := "`[x]`".toList
  have hEq := h cs
  have hBug : (buggyScanNoInlineCode 0 0 false (cs.length + 1) cs 0).length = 1 := by decide
  have hGood : (scanDocContent 0 0 false cs 0).length = 0 := by decide
  have hLen := congrArg List.length hEq
  omega

/-- Negative Control 7: Omitting `isSafeHref` allows `javascript:alert(1)` into rendered `<a>` links. -/
def buggyCompileNoHrefGuard (hscope : HtmlDocScope) (lk : DocLinkSpan) :
    Sum BrokenDocLink RenderedHtmlLink :=
  match findHtmlTarget hscope.symTable lk.rawName with
  | none => Sum.inl { symbol := lk.rawName, ownerAnchor := hscope.ownerAnchor,
                      byteOffset := lk.startByte, message := "unresolved" }
  | some entry =>
    Sum.inr { symbol := lk.rawName, page := entry.page, anchor := entry.anchor,
              href := entry.href, titleSig := entry.sig, isParam := false,
              html := renderSymLinkHtml lk.rawName entry.href entry.sig }

theorem neg_ctrl_skip_safe_href_allows_xss :
    ¬ (∀ hscope lk rl, buggyCompileNoHrefGuard hscope lk = Sum.inr rl → isSafeHref rl.href = true) := by
  intro h
  let xssEntry : HtmlTargetEntry :=
    { symName := "evil", page := "javascript:alert(1)", anchor := "x", sig := "" }
  let xssScope : HtmlDocScope :=
    { currentPage := "index.html", ownerAnchor := "fn-main", paramNames := [], symTable := [xssEntry] }
  let lk : DocLinkSpan :=
    { startByte := 0, endByte := 6, line := 0, col := 0, rawName := "evil", isModuleDoc := false }
  have hRes : buggyCompileNoHrefGuard xssScope lk =
      Sum.inr { symbol := "evil", page := "javascript:alert(1)", anchor := "x",
                href := "javascript:alert(1)#x", titleSig := "", isParam := false,
                html := renderSymLinkHtml "evil" "javascript:alert(1)#x" "" } := by decide
  have hSafe := h xssScope lk _ hRes
  have hUnsafe : isSafeHref "javascript:alert(1)#x" = false := by decide
  rw [hUnsafe] at hSafe
  cases hSafe

/-- Negative Control 8: Without the `SpansSortedDisjoint` invariant, binary search (`dl_bsearch_link`)
    fails to find a valid covering span that linear search finds. -/
theorem neg_ctrl_unsorted_spans_breaks_bsearch :
    ¬ (∀ links pos, docLinkAtOffsetBsearch links pos = docLinkAtOffsetLinear links pos) := by
  intro h
  let s1 : DocLinkSpan := { startByte := 20, endByte := 25, line := 1, col := 0, rawName := "b", isModuleDoc := false }
  let s2 : DocLinkSpan := { startByte := 5,  endByte := 10, line := 0, col := 0, rawName := "a", isModuleDoc := false }
  have hEq := h [s1, s2] 7
  have hBs : docLinkAtOffsetBsearch [s1, s2] 7 = none := by simp [docLinkAtOffsetBsearch, docLinkBsearchRec, s1, s2]
  have hLin : docLinkAtOffsetLinear [s1, s2] 7 = some s2 := by decide
  rw [hBs, hLin] at hEq
  cases hEq

/-- Negative Control 9: Without `HtmlDocScope.AnchoredIn registry`, an emitted HTML link
    can point to a dangling `(page, anchor)` absent from `registry`. -/
theorem neg_ctrl_unregistered_anchor_causes_dangling_html :
    ¬ (∀ hscope (registry : AnchorRegistry) lk rl,
        compileSingleHtmlLink hscope lk = Sum.inr rl → (rl.page, rl.anchor) ∈ registry) := by
  intro h
  let entry : HtmlTargetEntry := { symName := "ghost", page := "missing.html", anchor := "fn-ghost", sig := "" }
  let hscope : HtmlDocScope := { currentPage := "mod.html", ownerAnchor := "fn-a", paramNames := [], symTable := [entry] }
  let lk : DocLinkSpan := { startByte := 0, endByte := 7, line := 0, col := 0, rawName := "ghost", isModuleDoc := false }
  have hOk : compileSingleHtmlLink hscope lk =
      Sum.inr { symbol := "ghost", page := "missing.html", anchor := "fn-ghost",
                href := "missing.html#fn-ghost", titleSig := "", isParam := false,
                html := renderSymLinkHtml "ghost" "missing.html#fn-ghost" "" } := by decide
  have hMem := h hscope [] lk _ hOk
  cases hMem

/-- Negative Control 10: If Go-to-Definition and Hover use divergent scope resolvers (e.g.
    hover skips Tier-1 params while definition respects them), they disagree on target markdown/symbol. -/
def buggyHoverFromDocLink (ctx : LspDocContext) (lk : DocLinkSpan) : LspHoverResult :=
  match buggyResolveSkipParam ctx.scope lk with
  | none => failHoverResult
  | some sym =>
    { ok := true, fromDocLink := true, linkStart := lk.startByte, linkEnd := lk.endByte,
      targetName := sym.name, markdown := formatDocLinkHover sym }

theorem neg_ctrl_divergent_scope_breaks_def_hover_consistency :
    ¬ (∀ ctx lk,
        (defFromDocLink ctx lk).ok = true →
        (buggyHoverFromDocLink ctx lk).markdown =
          match resolveDocLinkTarget ctx.scope lk with
          | some sym => formatDocLinkHover sym
          | none => "") := by
  intro h
  let ctx : LspDocContext := { lines := [], scope := ncScopeWithShadow }
  have hOk : (defFromDocLink ctx ncItemDocSpanX).ok = true := by decide
  have hEq := h ctx ncItemDocSpanX hOk
  have hBug : (buggyHoverFromDocLink ctx ncItemDocSpanX).markdown = formatDocLinkHover ncLocalX := by decide
  have hGood : (match resolveDocLinkTarget ctx.scope ncItemDocSpanX with
      | some sym => formatDocLinkHover sym | none => "") = formatDocLinkHover ncParamX := by decide
  rw [hBug, hGood] at hEq
  have hNe : formatDocLinkHover ncLocalX ≠ formatDocLinkHover ncParamX := by decide
  exact hNe hEq

/-- Negative Control 11: Omitting `htmlEscapeDoc` allows raw `<` HTML injection into doc output. -/
theorem neg_ctrl_drop_escape_allows_raw_html_injection :
    ∃ s : String, (∃ c ∈ s.toList, isRawHtmlMeta c = true) ∧
      (∀ c ∈ (htmlEscapeDoc s).toList, isRawHtmlMeta c = false) := by
  refine ⟨"<script>", ⟨'<', by decide, by decide⟩, ?_⟩
  intro c hc
  exact htmlEscapeChars_no_raw_meta "<script>".toList c (by simpa [htmlEscapeDoc] using hc)

/-- Negative Control 12: Four slashes `//// [parse]` is an ordinary comment, NOT a doc comment;
    extracting links from `////` yields `[]`. -/
theorem neg_ctrl_four_slashes_is_not_doc_comment :
    extractDocLinks [{ lineIdx := 0, lineStart := 0, chars := "//// [parse]".toList }] = [] := by
  decide

/-! ============================================================================
    PART 8 — Kernel-Checked Executable Positive Witnesses (`decide`)
    ============================================================================ -/

/-- Concrete multi-line Zed source snippet exercising `//!` module docs, `///` item docs,
    fenced code blocks, inline code spans, Markdown links, parameter shadowing, and `#atom`s. -/
def witnessLines : List SourceLine :=
  [ { lineIdx := 0, lineStart := 0,  chars := ['/', '/', '!', ' ', '[', 'p', 'a', 'r', 's', 'e', ']', ' ', '[', 'x', ']'] }
  , { lineIdx := 1, lineStart := 20, chars := ['/', '/', '/', ' ', '[', 'x', ']', ' ', '`', '[', 'a', ']', '`', ' ', '[', 'm', ']', '(', 'u', ')'] }
  , { lineIdx := 2, lineStart := 45, chars := ['/', '/', '/', ' ', '`', '`', '`'] }
  , { lineIdx := 3, lineStart := 55, chars := ['/', '/', '/', ' ', '[', 'f', 'e', 'n', 'c', 'e', 'd', ']'] }
  , { lineIdx := 4, lineStart := 70, chars := ['/', '/', '/', ' ', '`', '`', '`'] }
  , { lineIdx := 5, lineStart := 80, chars := ['/', '/', '/', ' ', '[', '#', 'o', 'k', ']', ' ', '[', 'p', 'a', 'r', 's', 'e', ']'] } ]

def witnessAtomOk : DocSymDef :=
  { name := "#ok", kind := .atom, signature := "#ok", doc := "Success atom",
    fileId := 1, line := 1, col := 0, startByte := 1, endByte := 4,
    isLocal := false, ownerModule := "math" }

def witnessScope : LexicalScope :=
  { moduleName := "math"
    itemParams := [{ docStartLine := 1, docEndLine := 5, ownerAnchor := "fn-compute", params := [ncParamX] }]
    localDecls := [ncLocalX, witnessAtomOk]
    importedDecls := [ncPrivateHelper, ncPublicApi] }

def witnessCtx : LspDocContext := { lines := witnessLines, scope := witnessScope }
def witnessDefs : DefIndex := { fileId := 1, valid := true, entries := [] }
def witnessSpans : SpanFactIndex := { fileId := 1, valid := true, facts := [] }

/-- Witness 1: Scanner extracts exact 5 valid links, ignoring inline code, Markdown URL, and fenced code. -/
theorem witness_scanner_exact_links :
    (extractDocLinks witnessLines).map (fun lk => (lk.line, lk.rawName, lk.isModuleDoc)) =
    [ (0, "parse", true)
    , (0, "x", true)
    , (1, "x", false)
    , (5, "#ok", false)
    , (5, "parse", false) ] := by
  decide

/-- Witness 2: `//!` module doc `[x]` resolves to module-level `ncLocalX` (Tier 2),
    whereas `///` item doc `[x]` resolves to parameter `ncParamX` (Tier 1 shadowing). -/
theorem witness_lexical_shadowing_and_module_doc_isolation :
    let links := extractDocLinks witnessLines
    (links.map (fun lk => resolveLexical witnessScope lk)) =
    [ some (.tier3Imported, ncPublicApi)
    , some (.tier2Local, ncLocalX)
    , some (.tier1Param, ncParamX)
    , some (.tier2Local, witnessAtomOk)
    , some (.tier3Imported, ncPublicApi) ] := by
  decide

/-- Witness 3: LSP `textDocument/definition` and `textDocument/hover` agree identically on
    the shadowed parameter `[x]` at line 1 (byte offset 24). -/
theorem witness_lsp_def_hover_exact_agreement :
    let d := lspDefinitionWithDocs witnessDefs 1 24 witnessCtx
    let h := lspHoverWithDocs witnessSpans 1 24 witnessCtx
    d.ok = true ∧ h.ok = true ∧
    d.fromDocLink = true ∧ h.fromDocLink = true ∧
    d.linkStart = 24 ∧ d.linkEnd = 27 ∧
    h.linkStart = 24 ∧ h.linkEnd = 27 ∧
    d.targetName = "x" ∧ h.targetName = "x" ∧
    h.markdown = formatDocLinkHover ncParamX ∧
    d.location = some { ok := true, fileId := 1, line := 5, col := 8, kind := .param } := by
  have hMono : LinesMonotone witnessLines := by
    simp [LinesMonotone, witnessLines]
  have hSound := extractDocLinks_sound witnessLines hMono
  have hBs : docLinkAtOffsetBsearch (extractDocLinks witnessLines) 24 =
      docLinkAtOffsetLinear (extractDocLinks witnessLines) 24 :=
    docLinkAtOffsetBsearch_eq_linear (extractDocLinks witnessLines) hSound.2
      (fun lk hlk => (hSound.1 lk hlk).1) 24
  dsimp only [lspDefinitionWithDocs, lspHoverWithDocs, witnessCtx]
  rw [hBs]
  decide

/-- Witness 4: HTML doc compiler resolves `[x]` (param) and `[parse]` (imported fn) with
    zero broken links and `--deny-warnings` exit code `0`. -/
theorem witness_html_compile_zero_broken :
    let hscope : HtmlDocScope :=
      { currentPage := "math.html"
        ownerAnchor := "#fn-compute"
        paramNames  := ["x"]
        symTable    :=
          [ { symName := "x", page := "", anchor := "fn-x", sig := "fn x() -> int" }
          , { symName := "parse", page := "parser.html", anchor := "fn-parse",
              sig := "fn parse(src: Utf8String) -> Ast" } ] }
    let l1 : DocLinkSpan := { startByte := 63, endByte := 66, line := 1, col := 19, rawName := "x", isModuleDoc := false }
    let l2 : DocLinkSpan := { startByte := 176, endByte := 183, line := 5, col := 22, rawName := "parse", isModuleDoc := false }
    let res := compileDocLinksHtml hscope [l1, l2]
    res.resolvedCount = 2 ∧
    res.brokenLinks = [] ∧
    docHtmlDenyWarningsExitCode res = 0 := by
  decide

/-- Witness 5: Unresolved `[missing_sym]` produces a `BrokenDocLink` and `--deny-warnings` exit code `1`. -/
theorem witness_html_compile_unresolved_fails_deny_warnings :
    let hscope : HtmlDocScope :=
      { currentPage := "math.html", ownerAnchor := "fn-compute", paramNames := ["x"], symTable := [] }
    let bad : DocLinkSpan := { startByte := 10, endByte := 23, line := 1, col := 10, rawName := "missing_sym", isModuleDoc := false }
    let res := compileDocLinksHtml hscope [bad]
    res.resolvedCount = 0 ∧
    res.brokenLinks.length = 1 ∧
    docHtmlDenyWarningsExitCode res = 1 := by
  decide

end ZedVerify.LspDocCommentSymbolLinkSound

/-! ============================================================================
    PART 9 — Zero-Trust Foundation Audit (`#guard_msgs`)
    ============================================================================ -/

/--
info: 'ZedVerify.LspDocCommentSymbolLinkSound.isValidHtmlSymRef_implies_isValidDocLinkName' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentSymbolLinkSound.isValidHtmlSymRef_implies_isValidDocLinkName

/--
info: 'ZedVerify.LspDocCommentSymbolLinkSound.extractDocLinks_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentSymbolLinkSound.extractDocLinks_sound

/--
info: 'ZedVerify.LspDocCommentSymbolLinkSound.docLinkAtOffsetBsearch_eq_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentSymbolLinkSound.docLinkAtOffsetBsearch_eq_linear

/--
info: 'ZedVerify.LspDocCommentSymbolLinkSound.lexResolvesTo_iff_resolveLexical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentSymbolLinkSound.lexResolvesTo_iff_resolveLexical

/--
info: 'ZedVerify.LspDocCommentSymbolLinkSound.resolveLexical_preserves_wellformed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentSymbolLinkSound.resolveLexical_preserves_wellformed

/--
info: 'ZedVerify.LspDocCommentSymbolLinkSound.compileDocLinksHtml_zero_dangling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentSymbolLinkSound.compileDocLinksHtml_zero_dangling

/--
info: 'ZedVerify.LspDocCommentSymbolLinkSound.lsp_def_zero_dangling_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentSymbolLinkSound.lsp_def_zero_dangling_target

/--
info: 'ZedVerify.LspDocCommentSymbolLinkSound.lsp_def_hover_exact_target_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentSymbolLinkSound.lsp_def_hover_exact_target_agreement

/--
info: 'ZedVerify.LspDocCommentSymbolLinkSound.lsp_html_resolution_bijection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentSymbolLinkSound.lsp_html_resolution_bijection

/--
info: 'ZedVerify.LspDocCommentSymbolLinkSound.lsp_and_html_doc_comment_symbol_link_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentSymbolLinkSound.lsp_and_html_doc_comment_symbol_link_sound

/--
info: 'ZedVerify.LspDocCommentSymbolLinkSound.neg_ctrl_skip_param_tier_breaks_shadowing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentSymbolLinkSound.neg_ctrl_skip_param_tier_breaks_shadowing

/--
info: 'ZedVerify.LspDocCommentSymbolLinkSound.neg_ctrl_skip_safe_href_allows_xss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentSymbolLinkSound.neg_ctrl_skip_safe_href_allows_xss
