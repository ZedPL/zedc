/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Structured Doc-Comment `[symbol]` Reference Resolution for LSP Hover Tooltips
  and F12 Go-to-Definition — Lexical/Parameter/Import Scope Shadowing Determinism,
  Span Accuracy, Sealed/Unsealed Equivalence & Fail-Closed Unresolved Link Handling
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/LspDocCommentHoverGotoSound.lean
  Mirrors:
    - `zed/tooling/lsp_handlers/doc_links.zed`
        (`DocLinkSpan`, `DocSymDef`, `is_valid_doc_link_name`, `dl_scan_doc_line`,
         `extract_doc_links`, `dl_bsearch_link`, `doc_link_at_offset`,
         `doc_link_at_line_col`, `resolve_doc_link_target`, `format_doc_link_hover`)
    - `zed/tooling/lsp_handlers/doc_dispatch.zed`
        (`DocItemParams`, `LspDocContext`, `LspHoverResult`, `LspDefResult`,
         `dd_params_for_link`, `lsp_definition_with_docs`,
         `lsp_definition_sealed_with_docs`, `lsp_hover_with_docs`,
         `lsp_hover_sealed_with_docs`, `lsp_definition_at_line_col`,
         `lsp_hover_at_line_col`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Source Coordinates, Half-Open Byte Spans, Line/Column Tables & Disjointness
    Part 2 — Structured Doc-Comment Scanner Operational Semantics, Guards & Span Accuracy
    Part 3 — Sorted-Span Binary Search Soundness, Completeness & Cursor Uniqueness
    Part 4 — Multi-Tier Lexical / Parameter / Import Scope Model & Shadowing Determinism
    Part 5 — LSP Hover & F12 Go-to-Definition Operational Semantics (Unsealed & Sealed)
    Part 6 — Small-Step Request State Machine: Preservation, Progress & Bounded Termination
    Part 7 — Hover / F12 Agreement, Span Exactness, Fail-Closed Soundness & Master Theorem
    Part 8 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    Part 9 — Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`)
    Part 10 — Zero-Trust Kernel Foundation Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/LspDocCommentHoverGotoSound.lean
-/

namespace ZedVerify.LspDocCommentHoverGotoSound

/-! ============================================================================
    PART 1 — Source Coordinates, Half-Open Byte Spans, Line/Column Tables &
             Span Disjointness Algebra
    ============================================================================ -/

/-- Stable numeric identifier for a source file in the workspace. -/
abbrev FileId := Nat

/-- Zero-based UTF-8 byte offset within a source file. -/
abbrev ByteOff := Nat

/-- Zero-based line number (LSP `Position.line`). -/
abbrev LineNo := Nat

/-- Zero-based column index (LSP `Position.character`). -/
abbrev ColNo := Nat

/-- Stable numeric identifier for a symbol definition. -/
abbrev SymId := Nat

/-- Stable numeric identifier for a module in the compilation unit. -/
abbrev ModuleId := Nat

/-- Half-open byte span `[start, stop)` within a source buffer. -/
structure ByteSpan where
  start : ByteOff
  stop  : ByteOff
  deriving Repr, DecidableEq, BEq

/-- A byte span is well-formed (non-empty) when `start < stop`. -/
def ByteSpan.wf (s : ByteSpan) : Prop :=
  s.start < s.stop

/-- Decidable check for non-empty well-formed byte span. -/
def ByteSpan.wfBool (s : ByteSpan) : Bool :=
  decide (s.start < s.stop)

/-- Half-open byte-offset membership: `s.start ≤ pos ∧ pos < s.stop`. -/
def ByteSpan.contains (s : ByteSpan) (pos : ByteOff) : Prop :=
  s.start ≤ pos ∧ pos < s.stop

/-- Executable half-open byte-offset membership. -/
def ByteSpan.containsBool (s : ByteSpan) (pos : ByteOff) : Bool :=
  decide (s.start ≤ pos ∧ pos < s.stop)

/-- A span lies entirely within a source buffer of byte length `fileLen`. -/
def ByteSpan.withinFile (s : ByteSpan) (fileLen : Nat) : Prop :=
  s.wf ∧ s.stop ≤ fileLen

/-- Executable check that a span is non-empty and within `[0, fileLen]`. -/
def ByteSpan.withinFileBool (s : ByteSpan) (fileLen : Nat) : Bool :=
  decide (s.start < s.stop ∧ s.stop ≤ fileLen)

/-- Strict left-to-right non-overlapping precedence: `s1.stop ≤ s2.start`. -/
def ByteSpan.precedes (s1 s2 : ByteSpan) : Prop :=
  s1.stop ≤ s2.start

/-- Two spans are disjoint if they share no byte offset. -/
def ByteSpan.disjoint (s1 s2 : ByteSpan) : Prop :=
  ∀ pos : ByteOff, ¬ (s1.contains pos ∧ s2.contains pos)

/-- Zero-based single-line LSP range `(line, colStart, colEnd)`. -/
structure LineColSpan where
  line     : LineNo
  colStart : ColNo
  colEnd   : ColNo
  deriving Repr, DecidableEq, BEq

/-- A single-line LSP range is well-formed when `colStart < colEnd`. -/
def LineColSpan.wf (r : LineColSpan) : Prop :=
  r.colStart < r.colEnd

/-- Decidable check for well-formed single-line LSP range. -/
def LineColSpan.wfBool (r : LineColSpan) : Bool :=
  decide (r.colStart < r.colEnd)

/-- Cursor `(line, col)` falls inside a single-line LSP range. -/
def LineColSpan.contains (r : LineColSpan) (line : LineNo) (col : ColNo) : Prop :=
  r.line = line ∧ r.colStart ≤ col ∧ col < r.colEnd

/-- Executable cursor containment on a single-line LSP range. -/
def LineColSpan.containsBool (r : LineColSpan) (line : LineNo) (col : ColNo) : Bool :=
  decide (r.line = line ∧ r.colStart ≤ col ∧ col < r.colEnd)

theorem byteSpan_wfBool_iff (s : ByteSpan) :
    s.wfBool = true ↔ s.wf := by
  simp [ByteSpan.wfBool, ByteSpan.wf]

theorem lineColSpan_wfBool_iff (r : LineColSpan) :
    r.wfBool = true ↔ r.wf := by
  simp [LineColSpan.wfBool, LineColSpan.wf]

theorem byteSpan_containsBool_iff (s : ByteSpan) (pos : ByteOff) :
    s.containsBool pos = true ↔ s.contains pos := by
  simp [ByteSpan.containsBool, ByteSpan.contains]

theorem byteSpan_withinFileBool_iff (s : ByteSpan) (fileLen : Nat) :
    s.withinFileBool fileLen = true ↔ s.withinFile fileLen := by
  simp [ByteSpan.withinFileBool, ByteSpan.withinFile, ByteSpan.wf]

theorem lineColSpan_containsBool_iff (r : LineColSpan) (l : LineNo) (c : ColNo) :
    r.containsBool l c = true ↔ r.contains l c := by
  simp [LineColSpan.containsBool, LineColSpan.contains]

theorem byteSpan_contains_implies_wf {s : ByteSpan} {pos : ByteOff}
    (h : s.contains pos) : s.wf := by
  exact Nat.lt_of_le_of_lt h.1 h.2

theorem byteSpan_precedes_implies_disjoint {s1 s2 : ByteSpan}
    (h : s1.precedes s2) : s1.disjoint s2 := by
  intro pos ⟨h1, h2⟩
  have hlt : pos < s2.start := Nat.lt_of_lt_of_le h1.2 h
  exact Nat.not_lt_of_ge h2.1 hlt

theorem byteSpan_precedes_trans {s1 s2 s3 : ByteSpan}
    (h12 : s1.precedes s2) (hwf2 : s2.wf) (h23 : s2.precedes s3) :
    s1.precedes s3 := by
  exact Nat.le_trans h12 (Nat.le_trans (Nat.le_of_lt hwf2) h23)

theorem byteSpan_precedes_not_both_contains {s1 s2 : ByteSpan} {pos : ByteOff}
    (h : s1.precedes s2) (h1 : s1.contains pos) (h2 : s2.contains pos) : False :=
  byteSpan_precedes_implies_disjoint h pos ⟨h1, h2⟩

/-- A line table records the starting byte offset and byte length of each line
    (excluding the trailing newline delimiter of 1 byte). -/
structure LineEntry where
  lineStart : ByteOff
  lineLen   : Nat
  deriving Repr, DecidableEq, BEq

/-- Line table for a source file. -/
abbrev LineTable := List LineEntry

/-- Well-formedness of a line table: consecutive lines are separated by at least
    the line length plus 1 byte for `\n`, and all lines fit within `fileLen`. -/
def LineTableWf (lt : LineTable) (fileLen : Nat) : Prop :=
  (∀ i (hi : i < lt.length), (lt[i]'hi).lineStart + (lt[i]'hi).lineLen ≤ fileLen) ∧
  (∀ i j (hi : i < lt.length) (hj : j < lt.length), i < j →
    (lt[i]'hi).lineStart + (lt[i]'hi).lineLen + 1 ≤ (lt[j]'hj).lineStart)

/-- Converts a 0-based `(line, col)` coordinate to a UTF-8 byte offset using `lt`.
    Fails closed (`none`) when `line` is out of range or `col ≥ lineLen`. -/
def lineColToOffset (lt : LineTable) (line : LineNo) (col : ColNo) : Option ByteOff :=
  match lt[line]? with
  | none => none
  | some entry =>
    if col < entry.lineLen then
      some (entry.lineStart + col)
    else
      none

/-- Inverts a byte offset back to `(line, col)` by linear scan over `lt`. -/
def offsetToLineColAux (lt : LineTable) (idx : Nat) (pos : ByteOff) : Option (LineNo × ColNo) :=
  match lt with
  | [] => none
  | e :: rest =>
    if e.lineStart ≤ pos ∧ pos < e.lineStart + e.lineLen then
      some (idx, pos - e.lineStart)
    else
      offsetToLineColAux rest (idx + 1) pos

/-- Converts a byte offset to `(line, col)` when it lies on a valid line body. -/
def offsetToLineCol (lt : LineTable) (pos : ByteOff) : Option (LineNo × ColNo) :=
  offsetToLineColAux lt 0 pos

private theorem getElem?_some_elim {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : ∃ hi : i < xs.length, xs[i]'hi = x := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt =>
    rw [List.getElem?_eq_getElem hlt] at h
    exact ⟨hlt, Option.some.inj h⟩
  | inr hge =>
    rw [List.getElem?_eq_none hge] at h
    cases h

theorem lineColToOffset_within_file {lt : LineTable} {fileLen : Nat}
    {line : LineNo} {col : ColNo} {off : ByteOff}
    (hwf : LineTableWf lt fileLen)
    (h : lineColToOffset lt line col = some off) :
    off < fileLen := by
  unfold lineColToOffset at h
  cases hget : lt[line]? with
  | none => simp [hget] at h
  | some e =>
    rw [hget] at h
    dsimp only at h
    split at h
    · rename_i hcol
      cases h
      rcases getElem?_some_elim hget with ⟨hlt, heq⟩
      have hbound := hwf.1 line hlt
      rw [heq] at hbound
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcol e.lineStart) hbound
    · cases h

theorem lineColToOffset_injective {lt : LineTable} {fileLen : Nat}
    {l1 l2 : LineNo} {c1 c2 : ColNo} {off : ByteOff}
    (hwf : LineTableWf lt fileLen)
    (h1 : lineColToOffset lt l1 c1 = some off)
    (h2 : lineColToOffset lt l2 c2 = some off) :
    l1 = l2 ∧ c1 = c2 := by
  unfold lineColToOffset at h1 h2
  cases hg1 : lt[l1]? with
  | none => simp [hg1] at h1
  | some e1 =>
    rw [hg1] at h1
    dsimp only at h1
    split at h1
    · rename_i hc1
      cases h1
      cases hg2 : lt[l2]? with
      | none => simp [hg2] at h2
      | some e2 =>
        rw [hg2] at h2
        dsimp only at h2
        split at h2
        · rename_i hc2
          have ho : e2.lineStart + c2 = e1.lineStart + c1 := Option.some.inj h2
          rcases getElem?_some_elim hg1 with ⟨hl1, he1⟩
          rcases getElem?_some_elim hg2 with ⟨hl2, he2⟩
          cases Nat.lt_trichotomy l1 l2 with
          | inl hlt =>
            have hsep := hwf.2 l1 l2 hl1 hl2 hlt
            rw [he1, he2] at hsep
            have hlt1 : e1.lineStart + c1 < e1.lineStart + e1.lineLen :=
              Nat.add_lt_add_left hc1 e1.lineStart
            have hle2 : e2.lineStart ≤ e2.lineStart + c2 := Nat.le_add_right _ _
            have hlt2 : e1.lineStart + c1 < e2.lineStart :=
              Nat.lt_of_lt_of_le hlt1 (Nat.le_trans (Nat.le_succ _) hsep)
            have hlt3 : e1.lineStart + c1 < e2.lineStart + c2 := Nat.lt_of_lt_of_le hlt2 hle2
            rw [ho] at hlt3
            exact False.elim (Nat.lt_irrefl _ hlt3)
          | inr hge =>
            cases hge with
            | inl heq =>
              subst heq
              rw [hg1] at hg2
              have := Option.some.inj hg2
              subst this
              exact ⟨rfl, Nat.add_left_cancel ho.symm⟩
            | inr hgt =>
              have hsep := hwf.2 l2 l1 hl2 hl1 hgt
              rw [he1, he2] at hsep
              have hlt2 : e2.lineStart + c2 < e2.lineStart + e2.lineLen :=
                Nat.add_lt_add_left hc2 e2.lineStart
              have hlt3 : e2.lineStart + c2 < e1.lineStart :=
                Nat.lt_of_lt_of_le hlt2 (Nat.le_trans (Nat.le_succ _) hsep)
              have hle1 : e1.lineStart ≤ e1.lineStart + c1 := Nat.le_add_right _ _
              have hlt4 : e2.lineStart + c2 < e1.lineStart + c1 := Nat.lt_of_lt_of_le hlt3 hle1
              rw [ho] at hlt4
              exact False.elim (Nat.lt_irrefl _ hlt4)
        · cases h2
    · cases h1

/-- A `ByteSpan` and `LineColSpan` are consistent with `lt` when the byte span
    is the exact image of `[colStart, colEnd)` on `r.line`. -/
def SpanLineColConsistent (lt : LineTable) (bs : ByteSpan) (r : LineColSpan) : Prop :=
  ∃ e : LineEntry,
    lt[r.line]? = some e ∧
    r.colStart < r.colEnd ∧
    r.colEnd ≤ e.lineLen ∧
    bs.start = e.lineStart + r.colStart ∧
    bs.stop = e.lineStart + r.colEnd

theorem spanLineColConsistent_contains_iff {lt : LineTable} {fileLen : Nat}
    {bs : ByteSpan} {r : LineColSpan} {line : LineNo} {col : ColNo} {off : ByteOff}
    (hwf : LineTableWf lt fileLen)
    (hcons : SpanLineColConsistent lt bs r)
    (hoff : lineColToOffset lt line col = some off) :
    bs.contains off ↔ r.contains line col := by
  rcases hcons with ⟨e, hget, hltc, hle, hst, hsp⟩
  constructor
  · intro hcont
    unfold lineColToOffset at hoff
    cases hg : lt[line]? with
    | none => simp [hg] at hoff
    | some e' =>
      rw [hg] at hoff
      dsimp only at hoff
      split at hoff
      · rename_i hcol
        cases hoff
        rcases getElem?_some_elim hget with ⟨hl1, he1⟩
        rcases getElem?_some_elim hg with ⟨hl2, he2⟩
        have hlineEq : r.line = line := by
          cases Nat.lt_trichotomy r.line line with
          | inl hlt =>
            have hsep := hwf.2 r.line line hl1 hl2 hlt
            rw [he1, he2] at hsep
            have hstop : bs.stop ≤ e.lineStart + e.lineLen := by
              rw [hsp]; exact Nat.add_le_add_left hle e.lineStart
            have hlt1 : e'.lineStart + col < e.lineStart + e.lineLen :=
              Nat.lt_of_lt_of_le hcont.2 hstop
            have hlt2 : e'.lineStart + col < e'.lineStart :=
              Nat.lt_of_lt_of_le hlt1 (Nat.le_trans (Nat.le_succ _) hsep)
            exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right e'.lineStart col) hlt2)
          | inr hge =>
            cases hge with
            | inl heq => exact heq
            | inr hgt =>
              have hsep := hwf.2 line r.line hl2 hl1 hgt
              rw [he1, he2] at hsep
              have hlt' : e'.lineStart + col < e'.lineStart + e'.lineLen :=
                Nat.add_lt_add_left hcol e'.lineStart
              have h1 := hcont.1
              have h2 : e.lineStart ≤ bs.start := by
                rw [hst]; exact Nat.le_add_right _ _
              have hlt2 : e'.lineStart + col < e.lineStart :=
                Nat.lt_of_lt_of_le hlt' (Nat.le_trans (Nat.le_succ _) hsep)
              have hlt3 : e'.lineStart + col < bs.start := Nat.lt_of_lt_of_le hlt2 h2
              exact False.elim (Nat.not_lt_of_ge h1 hlt3)
        subst hlineEq
        rw [hget] at hg
        have := Option.some.inj hg
        subst this
        have h1 : e.lineStart + r.colStart ≤ e.lineStart + col := by
          rw [← hst]; exact hcont.1
        have h2 : e.lineStart + col < e.lineStart + r.colEnd := by
          rw [← hsp]; exact hcont.2
        exact ⟨rfl, Nat.le_of_add_le_add_left h1, Nat.lt_of_add_lt_add_left h2⟩
      · cases hoff
  · intro ⟨hlineEq, hc1, hc2⟩
    subst hlineEq
    unfold lineColToOffset at hoff
    rw [hget] at hoff
    dsimp only at hoff
    have hcLt : col < e.lineLen := Nat.lt_of_lt_of_le hc2 hle
    simp only [hcLt, ↓reduceIte] at hoff
    cases hoff
    exact ⟨by rw [hst]; exact Nat.add_le_add_left hc1 e.lineStart,
           by rw [hsp]; exact Nat.add_lt_add_left hc2 e.lineStart⟩

/-! ============================================================================
    PART 2 — Structured Doc-Comment Scanner Operational Semantics, Guards &
             Span Accuracy
    ============================================================================ -/

/-- Whether a doc comment is an item doc comment (`///`) or a module doc comment (`//!`). -/
inductive DocKind where
  | itemDoc
  | moduleDoc
  deriving Repr, DecidableEq, BEq

/-- Structured symbol target name extracted from `[...]` in a doc comment.
    Supports simple identifiers (`[foo]`) and dot-qualified paths (`[Mod.foo]`,
    `[Type.field]`). -/
inductive LinkTargetName where
  | ident     (name : String)
  | qualified (qualifier : String) (member : String)
  deriving Repr, DecidableEq, BEq

/-- ASCII identifier start character `[A-Za-z_]`. -/
def isIdentStart (c : Char) : Bool :=
  ('A'.toNat ≤ c.toNat && c.toNat ≤ 'Z'.toNat) ||
  ('a'.toNat ≤ c.toNat && c.toNat ≤ 'z'.toNat) ||
  c == '_'

/-- ASCII identifier continuation character `[A-Za-z0-9_]`. -/
def isIdentCont (c : Char) : Bool :=
  isIdentStart c || ('0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat)

/-- Decidable check that a non-empty string is a valid Zed identifier. -/
def isValidIdentChars : List Char → Bool
  | [] => false
  | c :: rest => isIdentStart c && rest.all isIdentCont

/-- Decidable check that a string is a valid Zed identifier. -/
def isValidIdent (s : String) : Bool :=
  isValidIdentChars s.toList

/-- Decidable check that a `LinkTargetName` is syntactically valid. -/
def isValidTargetName : LinkTargetName → Bool
  | .ident n => isValidIdent n
  | .qualified q m => isValidIdent q && isValidIdent m

/-- Structured doc-comment `[symbol]` reference span extracted by the scanner. -/
structure DocLinkSpan where
  span         : ByteSpan
  lcSpan       : LineColSpan
  target       : LinkTargetName
  docKind      : DocKind
  ownerItemId  : Option SymId
  deriving Repr, DecidableEq, BEq

/-- A `DocLinkSpan` is syntactically and geometrically well-formed within a file of length `fileLen`. -/
def DocLinkSpan.wf (fileLen : Nat) (lk : DocLinkSpan) : Prop :=
  lk.span.withinFile fileLen ∧
  lk.lcSpan.wf ∧
  isValidTargetName lk.target = true ∧
  (lk.docKind = .moduleDoc → lk.ownerItemId = none)

/-- Lexer token stream over a single doc-comment block, preserving exact byte spans. -/
inductive DocToken where
  | plainText      (span : ByteSpan)
  | fenceToggle    (span : ByteSpan)
  | backtickToggle (span : ByteSpan)
  | escapedBracket (span : ByteSpan)
  | refDefHeader   (span : ByteSpan)
  | mdInlineLink   (span : ByteSpan) (label : String) (url : String)
  | bracketSym     (span : ByteSpan) (lcSpan : LineColSpan) (target : LinkTargetName)
  deriving Repr, DecidableEq, BEq

/-- Byte span carried by any doc token. -/
def DocToken.span : DocToken → ByteSpan
  | .plainText s => s
  | .fenceToggle s => s
  | .backtickToggle s => s
  | .escapedBracket s => s
  | .refDefHeader s => s
  | .mdInlineLink s _ _ => s
  | .bracketSym s _ _ => s

/-- Scanner state tracking code-fence and inline-code-span suppression guards. -/
structure ScanState where
  inFence      : Bool
  inInlineCode : Bool
  docKind      : DocKind
  ownerItemId  : Option SymId
  deriving Repr, DecidableEq, BEq

/-- Initial scanner state for a doc-comment block.
    Enforces that module doc comments (`//!`) never attach an `ownerItemId`. -/
def ScanState.init (kind : DocKind) (owner : Option SymId) : ScanState :=
  { inFence      := false
    inInlineCode := false
    docKind      := kind
    ownerItemId  := match kind with
                    | .moduleDoc => none
                    | .itemDoc   => owner }

/-- Single-token scanner transition producing the updated state and an optional `DocLinkSpan`.
    Suppresses `[symbol]` emission inside fenced code blocks, inside inline backticks,
    on escaped brackets `\[sym]`, on Markdown reference definitions `[ref]: url`,
    on Markdown inline links `[text](url)`, and on syntactically invalid symbol names. -/
def scanStep (st : ScanState) (tok : DocToken) : ScanState × Option DocLinkSpan :=
  match tok with
  | .fenceToggle _ =>
    ({ st with inFence := !st.inFence, inInlineCode := false }, none)
  | .backtickToggle _ =>
    if st.inFence then
      (st, none)
    else
      ({ st with inInlineCode := !st.inInlineCode }, none)
  | .plainText _ => (st, none)
  | .escapedBracket _ => (st, none)
  | .refDefHeader _ => (st, none)
  | .mdInlineLink _ _ _ => (st, none)
  | .bracketSym sp lc target =>
    if st.inFence || st.inInlineCode then
      (st, none)
    else if isValidTargetName target && sp.wfBool && lc.wfBool then
      let owner := match st.docKind with
        | .moduleDoc => none
        | .itemDoc   => st.ownerItemId
      (st, some { span := sp, lcSpan := lc, target := target, docKind := st.docKind, ownerItemId := owner })
    else
      (st, none)

/-- Runs the scanner over a list of doc tokens, collecting emitted `DocLinkSpan`s in order. -/
def scanTokens (st : ScanState) : List DocToken → List DocLinkSpan
  | [] => []
  | t :: ts =>
    let (st', out) := scanStep st t
    match out with
    | none => scanTokens st' ts
    | some lk => lk :: scanTokens st' ts

/-- Predicate stating that a list of byte spans is strictly ordered left-to-right
    (each span's `stop` is `≤` the next span's `start`) and all spans are well-formed. -/
def StrictlyOrderedSpans : List ByteSpan → Prop
  | [] => True
  | [s] => s.wf
  | s1 :: s2 :: rest => s1.wf ∧ s1.precedes s2 ∧ StrictlyOrderedSpans (s2 :: rest)

/-- Strictly ordered `DocLinkSpan` list. -/
def StrictlyOrderedLinks (lks : List DocLinkSpan) : Prop :=
  StrictlyOrderedSpans (lks.map (·.span))

/-- Strictly ordered `DocToken` list whose spans all fit within `fileLen`. -/
def ValidTokenStream (fileLen : Nat) (toks : List DocToken) : Prop :=
  StrictlyOrderedSpans (toks.map DocToken.span) ∧
  ∀ t ∈ toks, t.span.withinFile fileLen

theorem strictlyOrderedSpans_head_wf {s : ByteSpan} {rest : List ByteSpan}
    (h : StrictlyOrderedSpans (s :: rest)) : s.wf := by
  cases rest with
  | nil => exact h
  | cons s2 tl => exact h.1

theorem strictlyOrderedSpans_tail {s : ByteSpan} {rest : List ByteSpan}
    (h : StrictlyOrderedSpans (s :: rest)) : StrictlyOrderedSpans rest := by
  cases rest with
  | nil => trivial
  | cons s2 tl => exact h.2.2

theorem strictlyOrderedSpans_head_precedes_all {s : ByteSpan} {rest : List ByteSpan}
    (h : StrictlyOrderedSpans (s :: rest)) :
    ∀ s' ∈ rest, s.precedes s' := by
  induction rest generalizing s with
  | nil =>
    intro s' hmem
    cases hmem
  | cons s2 tl ih =>
    intro s' hmem
    have hwf2 : s2.wf := strictlyOrderedSpans_head_wf h.2.2
    cases hmem with
    | head => exact h.2.1
    | tail _ hmem' =>
      have h2s' := ih h.2.2 s' hmem'
      exact byteSpan_precedes_trans h.2.1 hwf2 h2s'

theorem strictlyOrderedSpans_all_wf {spans : List ByteSpan}
    (h : StrictlyOrderedSpans spans) :
    ∀ s ∈ spans, s.wf := by
  induction spans with
  | nil => intro s hm; cases hm
  | cons s rest ih =>
    intro x hm
    cases hm with
    | head => exact strictlyOrderedSpans_head_wf h
    | tail _ hm' => exact ih (strictlyOrderedSpans_tail h) x hm'

theorem strictlyOrderedSpans_cons_of_precedes {s : ByteSpan} {rest : List ByteSpan}
    (hwf : s.wf)
    (hprec : ∀ s' ∈ rest, s.precedes s')
    (hrest : StrictlyOrderedSpans rest) :
    StrictlyOrderedSpans (s :: rest) := by
  cases rest with
  | nil => exact hwf
  | cons s2 tl =>
    exact ⟨hwf, hprec s2 (List.mem_cons_self ..), hrest⟩

/-- Every link emitted by `scanStep` comes from the current token with identical `ByteSpan`. -/
theorem scanStep_emits_token_span {st st' : ScanState} {tok : DocToken} {lk : DocLinkSpan}
    (h : scanStep st tok = (st', some lk)) :
    lk.span = tok.span ∧ isValidTargetName lk.target = true ∧ lk.span.wf ∧ lk.lcSpan.wf ∧
    (lk.docKind = .moduleDoc → lk.ownerItemId = none) := by
  cases tok with
  | plainText _ => simp [scanStep] at h
  | fenceToggle _ => simp [scanStep] at h
  | backtickToggle _ =>
    simp only [scanStep] at h
    split at h <;> cases h
  | escapedBracket _ => simp [scanStep] at h
  | refDefHeader _ => simp [scanStep] at h
  | mdInlineLink _ _ _ => simp [scanStep] at h
  | bracketSym sp lc target =>
    simp only [scanStep] at h
    split at h
    · cases h
    · split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true] at hcond
        refine ⟨rfl, hcond.1.1, (byteSpan_wfBool_iff sp).mp hcond.1.2,
                (lineColSpan_wfBool_iff lc).mp hcond.2, ?_⟩
        intro hmod
        dsimp only at hmod
        rw [hmod]
      · cases h

/-- Every link emitted by `scanTokens` has its span among the input token spans. -/
theorem scanTokens_span_mem {st : ScanState} {toks : List DocToken} {lk : DocLinkSpan}
    (hmem : lk ∈ scanTokens st toks) :
    ∃ t ∈ toks, lk.span = t.span := by
  induction toks generalizing st with
  | nil => simp [scanTokens] at hmem
  | cons t ts ih =>
    unfold scanTokens at hmem
    cases hstep : scanStep st t with
    | mk st' out =>
      rw [hstep] at hmem
      cases out with
      | none =>
        rcases ih hmem with ⟨t', ht', hsp⟩
        exact ⟨t', List.mem_cons_of_mem t ht', hsp⟩
      | some lk0 =>
        cases hmem with
        | head =>
          have hinfo := scanStep_emits_token_span hstep
          exact ⟨t, List.mem_cons_self .., hinfo.1⟩
        | tail _ hmem' =>
          rcases ih hmem' with ⟨t', ht', hsp⟩
          exact ⟨t', List.mem_cons_of_mem t ht', hsp⟩

/-- **Scanner Soundness (Well-Formedness & Bounds)**:
    Every `DocLinkSpan` emitted by `scanTokens` on a valid token stream is well-formed,
    within file bounds, has a valid target name, and respects module-doc owner isolation. -/
theorem scanTokens_emits_wf {fileLen : Nat} {st : ScanState} {toks : List DocToken}
    (hvalid : ValidTokenStream fileLen toks) :
    ∀ lk ∈ scanTokens st toks, lk.wf fileLen := by
  induction toks generalizing st with
  | nil =>
    intro lk hmem
    simp [scanTokens] at hmem
  | cons t ts ih =>
    have htail : ValidTokenStream fileLen ts :=
      ⟨strictlyOrderedSpans_tail hvalid.1,
       fun x hx => hvalid.2 x (List.mem_cons_of_mem t hx)⟩
    intro lk hmem
    unfold scanTokens at hmem
    cases hstep : scanStep st t with
    | mk st' out =>
      rw [hstep] at hmem
      cases out with
      | none => exact ih htail lk hmem
      | some lk0 =>
        cases hmem with
        | head =>
          have hinfo := scanStep_emits_token_span hstep
          have htInFile := hvalid.2 t (List.mem_cons_self ..)
          refine ⟨?_, hinfo.2.2.2.1, hinfo.2.1, hinfo.2.2.2.2⟩
          rw [hinfo.1]
          exact htInFile
        | tail _ hmem' =>
          exact ih htail lk hmem'

/-- **Scanner Soundness (Strict Left-to-Right Ordering)**:
    If the input token stream has strictly ordered spans, then the emitted `DocLinkSpan`
    list is strictly ordered (and hence pairwise disjoint). -/
theorem scanTokens_emits_strictly_ordered {st : ScanState} {toks : List DocToken}
    (hord : StrictlyOrderedSpans (toks.map DocToken.span)) :
    StrictlyOrderedLinks (scanTokens st toks) := by
  unfold StrictlyOrderedLinks
  induction toks generalizing st with
  | nil =>
    simp [scanTokens, StrictlyOrderedSpans]
  | cons t ts ih =>
    have htailOrd : StrictlyOrderedSpans (ts.map DocToken.span) :=
      strictlyOrderedSpans_tail hord
    have hprecAll : ∀ s' ∈ ts.map DocToken.span, t.span.precedes s' :=
      strictlyOrderedSpans_head_precedes_all hord
    unfold scanTokens
    cases hstep : scanStep st t with
    | mk st' out =>
      cases out with
      | none => exact ih htailOrd
      | some lk =>
        simp only [List.map_cons]
        have hinfo := scanStep_emits_token_span hstep
        apply strictlyOrderedSpans_cons_of_precedes hinfo.2.2.1
        · intro s' hs'
          rw [List.mem_map] at hs'
          rcases hs' with ⟨lk', hlk', rfl⟩
          rcases scanTokens_span_mem hlk' with ⟨t', ht', hsp'⟩
          rw [hinfo.1, hsp']
          exact hprecAll t'.span (List.mem_map_of_mem ht')
        · exact ih htailOrd

/-- **Code-Fence & Inline-Code Suppression Theorem**:
    When `st.inFence = true` or `st.inInlineCode = true`, `scanStep` never emits a
    `DocLinkSpan` on a `bracketSym` token. -/
theorem scanStep_suppresses_in_code_or_fence (st : ScanState) (sp : ByteSpan)
    (lc : LineColSpan) (target : LinkTargetName)
    (hguard : st.inFence = true ∨ st.inInlineCode = true) :
    (scanStep st (.bracketSym sp lc target)).2 = none := by
  cases hguard with
  | inl hf => simp [scanStep, hf]
  | inr hc => simp [scanStep, hc]

/-- **Markdown Link / Escaped Bracket / Ref-Def Suppression Theorem**:
    `scanStep` never emits a `DocLinkSpan` on escaped brackets, reference definitions,
    or Markdown `[label](url)` inline links. -/
theorem scanStep_suppresses_non_sym_constructs (st : ScanState) (sp : ByteSpan)
    (label url : String) :
    (scanStep st (.escapedBracket sp)).2 = none ∧
    (scanStep st (.refDefHeader sp)).2 = none ∧
    (scanStep st (.mdInlineLink sp label url)).2 = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- **Span Accuracy Theorem**:
    If `scanTokens` emits `lk`, then there is an exact `bracketSym` token in the input
    stream with identical `span`, `lcSpan`, and `target`. -/
theorem scanTokens_span_accuracy {st : ScanState} {toks : List DocToken} {lk : DocLinkSpan}
    (hmem : lk ∈ scanTokens st toks) :
    DocToken.bracketSym lk.span lk.lcSpan lk.target ∈ toks := by
  induction toks generalizing st with
  | nil => simp [scanTokens] at hmem
  | cons t ts ih =>
    unfold scanTokens at hmem
    cases hstep : scanStep st t with
    | mk st' out =>
      rw [hstep] at hmem
      cases out with
      | none => exact List.mem_cons_of_mem t (ih hmem)
      | some lk0 =>
        cases hmem with
        | head =>
          cases t with
          | plainText _ => simp [scanStep] at hstep
          | fenceToggle _ => simp [scanStep] at hstep
          | backtickToggle _ =>
            simp only [scanStep] at hstep
            split at hstep <;> cases hstep
          | escapedBracket _ => simp [scanStep] at hstep
          | refDefHeader _ => simp [scanStep] at hstep
          | mdInlineLink _ _ _ => simp [scanStep] at hstep
          | bracketSym sp lc target =>
            simp only [scanStep] at hstep
            split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
                exact List.mem_cons_self ..
              · cases hstep
        | tail _ hmem' =>
          exact List.mem_cons_of_mem t (ih hmem')

/-! ============================================================================
    PART 3 — Sorted-Span Binary Search Soundness, Completeness & Cursor Uniqueness
    ============================================================================ -/

/-- Index-level characterization of strictly ordered `DocLinkSpan` lists. -/
theorem strictlyOrderedSpans_index_precedes {spans : List ByteSpan}
    (hord : StrictlyOrderedSpans spans) :
    ∀ i j (hi : i < spans.length) (hj : j < spans.length),
      i < j → (spans[i]'hi).precedes (spans[j]'hj) := by
  induction spans with
  | nil =>
    intro i j hi
    exact absurd hi (Nat.not_lt_zero i)
  | cons s rest ih =>
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd hij (Nat.lt_irrefl 0)
      | succ j' =>
        have hprec := strictlyOrderedSpans_head_precedes_all hord
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        exact hprec (rest[j']'hj') (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ j' =>
        have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        have hij' : i' < j' := Nat.lt_of_succ_lt_succ hij
        exact ih (strictlyOrderedSpans_tail hord) i' j' hi' hj' hij'

/-- **Cursor Uniqueness Theorem**:
    In any strictly ordered `DocLinkSpan` list, at most one index contains a given
    byte offset `pos`. -/
theorem strictlyOrderedLinks_unique_at_pos {lks : List DocLinkSpan}
    (hord : StrictlyOrderedLinks lks)
    {i j : Nat} (hi : i < lks.length) (hj : j < lks.length)
    {pos : ByteOff}
    (h1 : (lks[i]'hi).span.contains pos)
    (h2 : (lks[j]'hj).span.contains pos) :
    i = j := by
  have hi' : i < (lks.map (·.span)).length := by simpa using hi
  have hj' : j < (lks.map (·.span)).length := by simpa using hj
  cases Nat.lt_trichotomy i j with
  | inl hlt =>
    have hprec := strictlyOrderedSpans_index_precedes hord i j hi' hj' hlt
    simp only [List.getElem_map] at hprec
    exact False.elim (byteSpan_precedes_not_both_contains hprec h1 h2)
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt =>
      have hprec := strictlyOrderedSpans_index_precedes hord j i hj' hi' hgt
      simp only [List.getElem_map] at hprec
      exact False.elim (byteSpan_precedes_not_both_contains hprec h2 h1)

/-- Linear reference lookup of a `DocLinkSpan` containing `pos`. -/
def linearLinkAtOffset (lks : List DocLinkSpan) (pos : ByteOff) : Option DocLinkSpan :=
  match lks with
  | [] => none
  | lk :: rest =>
    if lk.span.containsBool pos then some lk else linearLinkAtOffset rest pos

/-- Total structurally-recursive binary search over an array/list of `DocLinkSpan`s
    on the half-open index interval `[lo, hi)`. Mirrors `dl_bsearch_link`. -/
def bsearchLinkAux (arr : Array DocLinkSpan) (pos : ByteOff) (lo hi : Nat) :
    Option DocLinkSpan :=
  if hlt : lo < hi then
    if hmid : lo + (hi - lo) / 2 < arr.size then
      if pos < (arr[lo + (hi - lo) / 2]'hmid).span.start then
        bsearchLinkAux arr pos lo (lo + (hi - lo) / 2)
      else if (arr[lo + (hi - lo) / 2]'hmid).span.stop ≤ pos then
        bsearchLinkAux arr pos (lo + (hi - lo) / 2 + 1) hi
      else
        some (arr[lo + (hi - lo) / 2]'hmid)
    else
      none
  else
    none
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Binary-search cursor lookup over a sorted `DocLinkSpan` list. -/
def bsearchLinkAtOffset (lks : List DocLinkSpan) (pos : ByteOff) : Option DocLinkSpan :=
  let arr := lks.toArray
  bsearchLinkAux arr pos 0 arr.size

/-- Soundness of `bsearchLinkAux`: any returned link belongs to `arr[lo..hi)` and contains `pos`. -/
theorem bsearchLinkAux_sound (arr : Array DocLinkSpan) (pos : ByteOff) (lo hi : Nat)
    (lk : DocLinkSpan)
    (h : bsearchLinkAux arr pos lo hi = some lk) :
    ∃ idx : Nat, ∃ hidx : idx < arr.size, lo ≤ idx ∧ idx < hi ∧ arr[idx]'hidx = lk ∧ lk.span.contains pos := by
  unfold bsearchLinkAux at h
  split at h
  · rename_i hlt
    split at h
    · rename_i hmid
      split at h
      · rcases bsearchLinkAux_sound arr pos lo (lo + (hi - lo) / 2) lk h with
          ⟨idx, hidx, hlo, hhi, heq, hcont⟩
        exact ⟨idx, hidx, hlo, by omega, heq, hcont⟩
      · rename_i hnotleft
        split at h
        · rcases bsearchLinkAux_sound arr pos (lo + (hi - lo) / 2 + 1) hi lk h with
            ⟨idx, hidx, hlo, hhi, heq, hcont⟩
          exact ⟨idx, hidx, by omega, hhi, heq, hcont⟩
        · rename_i hnotright
          cases h
          refine ⟨lo + (hi - lo) / 2, hmid, by omega, by omega, rfl, ?_⟩
          exact ⟨Nat.le_of_not_lt hnotleft, Nat.lt_of_not_ge hnotright⟩
    · cases h
  · cases h
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Completeness of `bsearchLinkAux` on strictly ordered arrays: if `arr[target]`
    lies in `[lo, hi)` and contains `pos`, binary search returns `some arr[target]`. -/
theorem bsearchLinkAux_complete (lks : List DocLinkSpan)
    (hord : StrictlyOrderedLinks lks) (pos : ByteOff)
    (lo hi target : Nat) (ht : target < lks.toArray.size)
    (hhiBound : hi ≤ lks.toArray.size)
    (hlo : lo ≤ target) (hhi : target < hi)
    (hcont : (lks.toArray[target]'ht).span.contains pos) :
    bsearchLinkAux lks.toArray pos lo hi = some (lks.toArray[target]'ht) := by
  unfold bsearchLinkAux
  have hlt : lo < hi := Nat.lt_of_le_of_lt hlo hhi
  have hmidLtHi : lo + (hi - lo) / 2 < hi := by omega
  have hmid : lo + (hi - lo) / 2 < lks.toArray.size := Nat.lt_of_lt_of_le hmidLtHi hhiBound
  simp only [hlt, hmid, ↓reduceDIte]
  have hmidBound1 : lo ≤ lo + (hi - lo) / 2 := Nat.le_add_right _ _
  generalize hmidDef : lo + (hi - lo) / 2 = mid at hmidLtHi hmid hmidBound1 ⊢
  have htList : target < lks.length := by simpa using ht
  have hmidList : mid < lks.length := by simpa using hmid
  have hprecFn := strictlyOrderedSpans_index_precedes hord
  by_cases hleft : pos < (lks.toArray[mid]'hmid).span.start
  · simp only [hleft, ↓reduceIte]
    have htargetLtMid : target < mid := by
      cases Nat.lt_or_ge target mid with
      | inl h => exact h
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl heq =>
          subst heq
          exact False.elim (Nat.not_lt_of_ge hcont.1 hleft)
        | inr hgt =>
          have hmidMap : mid < (lks.map (·.span)).length := by simpa using hmidList
          have htMap : target < (lks.map (·.span)).length := by simpa using htList
          have hp := hprecFn mid target hmidMap htMap hgt
          simp only [List.getElem_map] at hp
          have hmidWf : (lks[mid]'hmidList).span.wf := by
            have hall := strictlyOrderedSpans_all_wf hord
            exact hall (lks[mid]'hmidList).span (List.mem_map_of_mem (List.getElem_mem hmidList))
          have h1 : (lks[mid]'hmidList).span.start < (lks[target]'htList).span.start :=
            Nat.lt_of_lt_of_le hmidWf hp
          have h2 : (lks.toArray[mid]'hmid).span.start < (lks.toArray[target]'ht).span.start := h1
          exact False.elim (Nat.not_lt_of_ge hcont.1 (Nat.lt_trans hleft h2))
    exact bsearchLinkAux_complete lks hord pos lo mid target ht (Nat.le_of_lt hmid) hlo htargetLtMid hcont
  · simp only [hleft, ↓reduceIte]
    by_cases hright : (lks.toArray[mid]'hmid).span.stop ≤ pos
    · simp only [hright, ↓reduceIte]
      have hmidLtTarget : mid < target := by
        cases Nat.lt_or_ge mid target with
        | inl h => exact h
        | inr hge =>
          cases Nat.eq_or_lt_of_le hge with
          | inl heq =>
            subst heq
            exact False.elim (Nat.not_lt_of_ge hright hcont.2)
          | inr hgt =>
            have hmidMap : mid < (lks.map (·.span)).length := by simpa using hmidList
            have htMap : target < (lks.map (·.span)).length := by simpa using htList
            have hp := hprecFn target mid htMap hmidMap hgt
            simp only [List.getElem_map] at hp
            have hwfM : (lks[mid]'hmidList).span.wf :=
              strictlyOrderedSpans_all_wf hord _ (List.mem_map_of_mem (List.getElem_mem hmidList))
            have hstop : (lks.toArray[target]'ht).span.stop < (lks.toArray[mid]'hmid).span.stop :=
              Nat.lt_of_le_of_lt hp hwfM
            exact False.elim (Nat.not_lt_of_ge hright (Nat.lt_trans hcont.2 hstop))
      exact bsearchLinkAux_complete lks hord pos (mid + 1) hi target ht hhiBound (by omega) hhi hcont
    · simp only [hright, ↓reduceIte]
      have hmidCont : (lks[mid]'hmidList).span.contains pos :=
        ⟨Nat.le_of_not_lt hleft, Nat.lt_of_not_ge hright⟩
      have htCont : (lks[target]'htList).span.contains pos := hcont
      have heqIdx : mid = target :=
        strictlyOrderedLinks_unique_at_pos hord hmidList htList hmidCont htCont
      subst heqIdx
      rfl
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- **Binary-Search Soundness & Completeness Equivalence**:
    On any strictly ordered `DocLinkSpan` list, `bsearchLinkAtOffset lks pos = some lk`
    iff `lk ∈ lks` and `lk.span.contains pos`. -/
theorem bsearchLinkAtOffset_iff {lks : List DocLinkSpan}
    (hord : StrictlyOrderedLinks lks) (pos : ByteOff) (lk : DocLinkSpan) :
    bsearchLinkAtOffset lks pos = some lk ↔ lk ∈ lks ∧ lk.span.contains pos := by
  constructor
  · intro h
    unfold bsearchLinkAtOffset at h
    rcases bsearchLinkAux_sound lks.toArray pos 0 lks.toArray.size lk h with
      ⟨idx, hidx, _, _, heq, hcont⟩
    have hidxL : idx < lks.length := by simpa using hidx
    have hmem : lk ∈ lks := by
      rw [← heq]
      exact List.getElem_mem hidxL
    exact ⟨hmem, hcont⟩
  · intro ⟨hmem, hcont⟩
    rcases List.getElem_of_mem hmem with ⟨idx, hidx, rfl⟩
    have hidxA : idx < lks.toArray.size := by simpa using hidx
    unfold bsearchLinkAtOffset
    exact bsearchLinkAux_complete lks hord pos 0 lks.toArray.size idx hidxA
      (Nat.le_refl _) (Nat.zero_le idx) hidxA hcont

/-- **Linear vs Binary Search Equivalence**:
    On strictly ordered `DocLinkSpan` lists, `bsearchLinkAtOffset` and `linearLinkAtOffset`
    agree identically at every byte offset. -/
theorem linearLinkAtOffset_iff {lks : List DocLinkSpan}
    (hord : StrictlyOrderedLinks lks) (pos : ByteOff) (lk : DocLinkSpan) :
    linearLinkAtOffset lks pos = some lk ↔ lk ∈ lks ∧ lk.span.contains pos := by
  induction lks with
  | nil =>
    simp [linearLinkAtOffset]
  | cons hd tl ih =>
    unfold linearLinkAtOffset
    by_cases hcb : hd.span.containsBool pos = true
    · simp only [hcb, ↓reduceIte]
      have hhdCont : hd.span.contains pos := (byteSpan_containsBool_iff hd.span pos).mp hcb
      constructor
      · intro heq
        cases heq
        exact ⟨List.mem_cons_self .., hhdCont⟩
      · intro ⟨hmem, hlkCont⟩
        cases hmem with
        | head => rfl
        | tail _ htl =>
          have hprec := strictlyOrderedSpans_head_precedes_all hord lk.span (List.mem_map_of_mem htl)
          exact False.elim (byteSpan_precedes_not_both_contains hprec hhdCont hlkCont)
    · have hcbF : hd.span.containsBool pos = false := Bool.eq_false_iff.mpr hcb
      simp only [hcbF, Bool.false_eq_true, ↓reduceIte]
      have hhdNotCont : ¬ hd.span.contains pos := by
        intro hc
        exact hcb ((byteSpan_containsBool_iff hd.span pos).mpr hc)
      have htailOrd : StrictlyOrderedLinks tl := strictlyOrderedSpans_tail hord
      rw [ih htailOrd]
      constructor
      · intro ⟨hmem, hcont⟩
        exact ⟨List.mem_cons_of_mem hd hmem, hcont⟩
      · intro ⟨hmem, hcont⟩
        cases hmem with
        | head => exact False.elim (hhdNotCont hcont)
        | tail _ htl => exact ⟨htl, hcont⟩

theorem bsearch_equiv_linear {lks : List DocLinkSpan}
    (hord : StrictlyOrderedLinks lks) (pos : ByteOff) :
    bsearchLinkAtOffset lks pos = linearLinkAtOffset lks pos := by
  cases hb : bsearchLinkAtOffset lks pos with
  | none =>
    cases hl : linearLinkAtOffset lks pos with
    | none => rfl
    | some lk =>
      have hpair := (linearLinkAtOffset_iff hord pos lk).mp hl
      have := (bsearchLinkAtOffset_iff hord pos lk).mpr hpair
      rw [hb] at this
      cases this
  | some lk =>
    have hpair := (bsearchLinkAtOffset_iff hord pos lk).mp hb
    exact ((linearLinkAtOffset_iff hord pos lk).mpr hpair).symm

/-! ============================================================================
    PART 4 — Multi-Tier Lexical / Parameter / Import Scope Model &
             Shadowing Determinism
    ============================================================================ -/

/-- Symbol category carried by a resolved `SymDef` for hover formatting and F12 metadata. -/
inductive SymKind where
  | param
  | typeParam
  | localBinding
  | fnItem
  | typeItem
  | constItem
  | fieldItem
  | variantItem
  | moduleItem
  deriving Repr, DecidableEq, BEq

/-- Resolution tier witnessing which lexical/parameter/import scope layer won shadowing. -/
inductive ScopeTier where
  | paramTier
  | typeParamTier
  | lexicalTier (depth : Nat)
  | moduleTier
  | explicitImportTier
  | globImportTier
  | preludeTier
  deriving Repr, DecidableEq, BEq

/-- Reason why doc-comment `[symbol]` resolution or LSP dispatch failed closed. -/
inductive FailReason where
  | invalidLinkName
  | notInScope
  | ambiguousGlobImport
  | privateImportedSym
  | cursorOutOfBounds
  | noLinkAtCursor
  | danglingTargetDef
  | fileMismatch
  deriving Repr, DecidableEq, BEq

/-- Resolved symbol definition metadata in the workspace index. -/
structure SymDef where
  symId      : SymId
  name       : LinkTargetName
  kind       : SymKind
  defFile    : FileId
  defSpan    : ByteSpan
  defLineCol : LineColSpan
  moduleId   : ModuleId
  isPublic   : Bool
  signature  : String
  docBody    : String
  deriving Repr, DecidableEq, BEq

/-- Outcome of resolving a `DocLinkSpan` against a `ScopeEnv`. -/
inductive ResolveOutcome where
  | resolved   (sym : SymDef) (tier : ScopeTier)
  | unresolved (reason : FailReason)
  deriving Repr, DecidableEq, BEq

/-- Parameters and type parameters attached to an item (function, method, struct, enum). -/
structure ItemParamEntry where
  ownerItemId : SymId
  params      : List SymDef
  typeParams  : List SymDef
  deriving Repr, DecidableEq, BEq

/-- Multi-tier lexical, parameter, module, and import scope environment.
    `lexicalBlocks` is ordered from innermost block (`depth = 0`) to outermost block. -/
structure ScopeEnv where
  currentModule   : ModuleId
  itemParams      : List ItemParamEntry
  lexicalBlocks   : List (List SymDef)
  moduleItems     : List SymDef
  explicitImports : List SymDef
  globImports     : List SymDef
  preludeItems    : List SymDef
  deriving Repr, DecidableEq, BEq

/-- Finds the first symbol in a scope layer matching `target`. -/
def findFirstByName (syms : List SymDef) (target : LinkTargetName) : Option SymDef :=
  match syms with
  | [] => none
  | s :: rest => if s.name == target then some s else findFirstByName rest target

/-- Collects all symbols in a scope layer matching `target`. -/
def findAllByName (syms : List SymDef) (target : LinkTargetName) : List SymDef :=
  syms.filter (fun s => s.name == target)

/-- Looks up the parameter & type-parameter entry for an item ID. -/
def findItemParams (entries : List ItemParamEntry) (ownerId : SymId) : Option ItemParamEntry :=
  match entries with
  | [] => none
  | e :: rest => if e.ownerItemId == ownerId then some e else findItemParams rest ownerId

/-- Extracts the active parameter list for a `DocLinkSpan`.
    Mirrors `dd_params_for_link`: module doc comments (`//!`) NEVER inherit item parameters. -/
def activeParamsForLink (env : ScopeEnv) (lk : DocLinkSpan) : List SymDef × List SymDef :=
  match lk.docKind, lk.ownerItemId with
  | .moduleDoc, _ => ([], [])
  | .itemDoc, none => ([], [])
  | .itemDoc, some oid =>
    match findItemParams env.itemParams oid with
    | none => ([], [])
    | some entry => (entry.params, entry.typeParams)

/-- Walks lexical blocks from innermost (`depth`) to outermost, returning the first match
    together with its nesting depth. -/
def lookupLexicalAux (blocks : List (List SymDef)) (depth : Nat) (target : LinkTargetName) :
    Option (SymDef × Nat) :=
  match blocks with
  | [] => none
  | blk :: rest =>
    match findFirstByName blk target with
    | some sym => some (sym, depth)
    | none => lookupLexicalAux rest (depth + 1) target

/-- Looks up a symbol across nested lexical blocks starting at depth `0`. -/
def lookupLexical (blocks : List (List SymDef)) (target : LinkTargetName) :
    Option (SymDef × Nat) :=
  lookupLexicalAux blocks 0 target

/-- Visibility check for an imported symbol: either it belongs to `currentModule`
    or it is declared public (`isPublic = true`). -/
def isVisibleFrom (currentMod : ModuleId) (sym : SymDef) : Bool :=
  sym.isPublic || (sym.moduleId == currentMod)

/-- Checks whether two symbol lists agree on a unique `symId` across all matches. -/
def allSameSymId (id : SymId) (syms : List SymDef) : Bool :=
  syms.all (fun s => s.symId == id)

/-- Resolves a symbol in the explicit-import layer, enforcing cross-module visibility. -/
def resolveExplicitImport (currentMod : ModuleId) (explicitImports : List SymDef)
    (target : LinkTargetName) : Option ResolveOutcome :=
  match findFirstByName explicitImports target with
  | none => none
  | some sym =>
    if isVisibleFrom currentMod sym then
      some (.resolved sym .explicitImportTier)
    else
      some (.unresolved .privateImportedSym)

/-- Resolves a symbol in the glob-import layer, enforcing:
    (1) ambiguity rejection if two distinct `symId`s match `target`, and
    (2) cross-module visibility (`isVisibleFrom`). -/
def resolveGlobImport (currentMod : ModuleId) (globImports : List SymDef)
    (target : LinkTargetName) : Option ResolveOutcome :=
  match findAllByName globImports target with
  | [] => none
  | [sym] =>
    if isVisibleFrom currentMod sym then
      some (.resolved sym .globImportTier)
    else
      some (.unresolved .privateImportedSym)
  | sym :: rest =>
    if allSameSymId sym.symId rest then
      if isVisibleFrom currentMod sym then
        some (.resolved sym .globImportTier)
      else
        some (.unresolved .privateImportedSym)
    else
      some (.unresolved .ambiguousGlobImport)

/-- Total deterministic multi-tier doc-comment `[symbol]` scope resolver.
    Strict precedence hierarchy:
      0. Syntax guard (`isValidTargetName lk.target = true`)
      1. Item parameters (only for `///` `itemDoc` with `ownerItemId`)
      2. Item type parameters (only for `///` `itemDoc` with `ownerItemId`)
      3. Lexical blocks (innermost to outermost)
      4. Current module items
      5. Explicit imports (with visibility guard)
      6. Glob imports (with ambiguity + visibility guards)
      7. Prelude items
      8. Fail closed (`unresolved .notInScope`) -/
def resolveDocLink (env : ScopeEnv) (lk : DocLinkSpan) : ResolveOutcome :=
  if !isValidTargetName lk.target then
    .unresolved .invalidLinkName
  else
    let (params, tparams) := activeParamsForLink env lk
    match findFirstByName params lk.target with
    | some sym => .resolved sym .paramTier
    | none =>
      match findFirstByName tparams lk.target with
      | some sym => .resolved sym .typeParamTier
      | none =>
        match lookupLexical env.lexicalBlocks lk.target with
        | some (sym, depth) => .resolved sym (.lexicalTier depth)
        | none =>
          match findFirstByName env.moduleItems lk.target with
          | some sym => .resolved sym .moduleTier
          | none =>
            match resolveExplicitImport env.currentModule env.explicitImports lk.target with
            | some out => out
            | none =>
              match resolveGlobImport env.currentModule env.globImports lk.target with
              | some out => out
              | none =>
                match findFirstByName env.preludeItems lk.target with
                | some sym => .resolved sym .preludeTier
                | none => .unresolved .notInScope

/-- Big-step inductive specification of doc-comment `[symbol]` scope resolution.
    Every rule explicitly encodes the negative shadowing premises of all higher-precedence
    tiers so that the relation is provably deterministic. -/
inductive ResolveRel (env : ScopeEnv) (lk : DocLinkSpan) : ResolveOutcome → Prop where
  | invalidName
      (hinv : isValidTargetName lk.target = false) :
      ResolveRel env lk (.unresolved .invalidLinkName)
  | fromParam
      (hval : isValidTargetName lk.target = true)
      (sym : SymDef)
      (hparam : findFirstByName (activeParamsForLink env lk).1 lk.target = some sym) :
      ResolveRel env lk (.resolved sym .paramTier)
  | fromTypeParam
      (hval : isValidTargetName lk.target = true)
      (hnoParam : findFirstByName (activeParamsForLink env lk).1 lk.target = none)
      (sym : SymDef)
      (htparam : findFirstByName (activeParamsForLink env lk).2 lk.target = some sym) :
      ResolveRel env lk (.resolved sym .typeParamTier)
  | fromLexical
      (hval : isValidTargetName lk.target = true)
      (hnoParam : findFirstByName (activeParamsForLink env lk).1 lk.target = none)
      (hnoTParam : findFirstByName (activeParamsForLink env lk).2 lk.target = none)
      (sym : SymDef) (depth : Nat)
      (hlex : lookupLexical env.lexicalBlocks lk.target = some (sym, depth)) :
      ResolveRel env lk (.resolved sym (.lexicalTier depth))
  | fromModule
      (hval : isValidTargetName lk.target = true)
      (hnoParam : findFirstByName (activeParamsForLink env lk).1 lk.target = none)
      (hnoTParam : findFirstByName (activeParamsForLink env lk).2 lk.target = none)
      (hnoLex : lookupLexical env.lexicalBlocks lk.target = none)
      (sym : SymDef)
      (hmod : findFirstByName env.moduleItems lk.target = some sym) :
      ResolveRel env lk (.resolved sym .moduleTier)
  | fromExplicitImport
      (hval : isValidTargetName lk.target = true)
      (hnoParam : findFirstByName (activeParamsForLink env lk).1 lk.target = none)
      (hnoTParam : findFirstByName (activeParamsForLink env lk).2 lk.target = none)
      (hnoLex : lookupLexical env.lexicalBlocks lk.target = none)
      (hnoMod : findFirstByName env.moduleItems lk.target = none)
      (out : ResolveOutcome)
      (hexp : resolveExplicitImport env.currentModule env.explicitImports lk.target = some out) :
      ResolveRel env lk out
  | fromGlobImport
      (hval : isValidTargetName lk.target = true)
      (hnoParam : findFirstByName (activeParamsForLink env lk).1 lk.target = none)
      (hnoTParam : findFirstByName (activeParamsForLink env lk).2 lk.target = none)
      (hnoLex : lookupLexical env.lexicalBlocks lk.target = none)
      (hnoMod : findFirstByName env.moduleItems lk.target = none)
      (hnoExp : resolveExplicitImport env.currentModule env.explicitImports lk.target = none)
      (out : ResolveOutcome)
      (hglob : resolveGlobImport env.currentModule env.globImports lk.target = some out) :
      ResolveRel env lk out
  | fromPrelude
      (hval : isValidTargetName lk.target = true)
      (hnoParam : findFirstByName (activeParamsForLink env lk).1 lk.target = none)
      (hnoTParam : findFirstByName (activeParamsForLink env lk).2 lk.target = none)
      (hnoLex : lookupLexical env.lexicalBlocks lk.target = none)
      (hnoMod : findFirstByName env.moduleItems lk.target = none)
      (hnoExp : resolveExplicitImport env.currentModule env.explicitImports lk.target = none)
      (hnoGlob : resolveGlobImport env.currentModule env.globImports lk.target = none)
      (sym : SymDef)
      (hpre : findFirstByName env.preludeItems lk.target = some sym) :
      ResolveRel env lk (.resolved sym .preludeTier)
  | notFound
      (hval : isValidTargetName lk.target = true)
      (hnoParam : findFirstByName (activeParamsForLink env lk).1 lk.target = none)
      (hnoTParam : findFirstByName (activeParamsForLink env lk).2 lk.target = none)
      (hnoLex : lookupLexical env.lexicalBlocks lk.target = none)
      (hnoMod : findFirstByName env.moduleItems lk.target = none)
      (hnoExp : resolveExplicitImport env.currentModule env.explicitImports lk.target = none)
      (hnoGlob : resolveGlobImport env.currentModule env.globImports lk.target = none)
      (hnoPre : findFirstByName env.preludeItems lk.target = none) :
      ResolveRel env lk (.unresolved .notInScope)

/-- **Soundness of `resolveDocLink` with respect to `ResolveRel`**. -/
theorem resolveDocLink_sound (env : ScopeEnv) (lk : DocLinkSpan) :
    ResolveRel env lk (resolveDocLink env lk) := by
  unfold resolveDocLink
  cases hval : isValidTargetName lk.target with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact ResolveRel.invalidName hval
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hp : findFirstByName (activeParamsForLink env lk).1 lk.target with
    | some sym =>
      exact ResolveRel.fromParam hval sym hp
    | none =>
      cases htp : findFirstByName (activeParamsForLink env lk).2 lk.target with
      | some sym =>
        exact ResolveRel.fromTypeParam hval hp sym htp
      | none =>
        cases hlex : lookupLexical env.lexicalBlocks lk.target with
        | some p =>
          rcases p with ⟨sym, depth⟩
          exact ResolveRel.fromLexical hval hp htp sym depth hlex
        | none =>
          cases hmod : findFirstByName env.moduleItems lk.target with
          | some sym =>
            exact ResolveRel.fromModule hval hp htp hlex sym hmod
          | none =>
            cases hexp : resolveExplicitImport env.currentModule env.explicitImports lk.target with
            | some out =>
              exact ResolveRel.fromExplicitImport hval hp htp hlex hmod out hexp
            | none =>
              cases hglob : resolveGlobImport env.currentModule env.globImports lk.target with
              | some out =>
                exact ResolveRel.fromGlobImport hval hp htp hlex hmod hexp out hglob
              | none =>
                cases hpre : findFirstByName env.preludeItems lk.target with
                | some sym =>
                  exact ResolveRel.fromPrelude hval hp htp hlex hmod hexp hglob sym hpre
                | none =>
                  exact ResolveRel.notFound hval hp htp hlex hmod hexp hglob hpre

/-- **Completeness of `resolveDocLink` with respect to `ResolveRel`**. -/
theorem resolveDocLink_complete {env : ScopeEnv} {lk : DocLinkSpan} {out : ResolveOutcome}
    (h : ResolveRel env lk out) :
    resolveDocLink env lk = out := by
  cases h with
  | invalidName hinv =>
    simp [resolveDocLink, hinv]
  | fromParam hval sym hparam =>
    simp [resolveDocLink, hval, hparam]
  | fromTypeParam hval hnoParam sym htparam =>
    simp [resolveDocLink, hval, hnoParam, htparam]
  | fromLexical hval hnoParam hnoTParam sym depth hlex =>
    simp [resolveDocLink, hval, hnoParam, hnoTParam, hlex]
  | fromModule hval hnoParam hnoTParam hnoLex sym hmod =>
    simp [resolveDocLink, hval, hnoParam, hnoTParam, hnoLex, hmod]
  | fromExplicitImport hval hnoParam hnoTParam hnoLex hnoMod out hexp =>
    simp [resolveDocLink, hval, hnoParam, hnoTParam, hnoLex, hnoMod, hexp]
  | fromGlobImport hval hnoParam hnoTParam hnoLex hnoMod hnoExp out hglob =>
    simp [resolveDocLink, hval, hnoParam, hnoTParam, hnoLex, hnoMod, hnoExp, hglob]
  | fromPrelude hval hnoParam hnoTParam hnoLex hnoMod hnoExp hnoGlob sym hpre =>
    simp [resolveDocLink, hval, hnoParam, hnoTParam, hnoLex, hnoMod, hnoExp, hnoGlob, hpre]
  | notFound hval hnoParam hnoTParam hnoLex hnoMod hnoExp hnoGlob hnoPre =>
    simp [resolveDocLink, hval, hnoParam, hnoTParam, hnoLex, hnoMod, hnoExp, hnoGlob, hnoPre]

/-- **Equivalence between executable `resolveDocLink` and relational `ResolveRel`**. -/
theorem resolveDocLink_iff_resolveRel (env : ScopeEnv) (lk : DocLinkSpan) (out : ResolveOutcome) :
    resolveDocLink env lk = out ↔ ResolveRel env lk out := by
  constructor
  · intro h
    rw [← h]
    exact resolveDocLink_sound env lk
  · exact resolveDocLink_complete

/-- **Scope Shadowing Determinism Theorem**:
    `ResolveRel` is a deterministic function — every `(env, lk)` pair has a unique
    resolution outcome. -/
theorem resolveRel_deterministic {env : ScopeEnv} {lk : DocLinkSpan}
    {o1 o2 : ResolveOutcome}
    (h1 : ResolveRel env lk o1)
    (h2 : ResolveRel env lk o2) :
    o1 = o2 := by
  have e1 := resolveDocLink_complete h1
  have e2 := resolveDocLink_complete h2
  rw [← e1, e2]

/-- **Shadowing Rule 1 (Parameter Shadows All Lower Tiers in `///` Item Doc Comments)**:
    If `lk` is an `itemDoc` attached to `ownerId` with a matching parameter `sym`,
    then `resolveDocLink` resolves to `sym` at `.paramTier` regardless of any
    type parameters, lexical blocks, module items, imports, or prelude entries. -/
theorem itemDoc_param_shadows_all (env : ScopeEnv) (lk : DocLinkSpan)
    (oid : SymId) (entry : ItemParamEntry) (sym : SymDef)
    (hval : isValidTargetName lk.target = true)
    (hkind : lk.docKind = .itemDoc)
    (howner : lk.ownerItemId = some oid)
    (hentry : findItemParams env.itemParams oid = some entry)
    (hparam : findFirstByName entry.params lk.target = some sym) :
    resolveDocLink env lk = .resolved sym .paramTier := by
  have hact : (activeParamsForLink env lk).1 = entry.params := by
    simp [activeParamsForLink, hkind, howner, hentry]
  apply resolveDocLink_complete
  apply ResolveRel.fromParam hval sym
  rw [hact]
  exact hparam

/-- **Shadowing Rule 2 (`//!` Module Doc Comments Never Inherit Item Parameters)**:
    For any `moduleDoc`, `activeParamsForLink` returns `([], [])`, so item parameters
    cannot shadow lexical, module, or import bindings. -/
theorem moduleDoc_excludes_item_params (env : ScopeEnv) (lk : DocLinkSpan)
    (hmod : lk.docKind = .moduleDoc) :
    activeParamsForLink env lk = ([], []) := by
  simp [activeParamsForLink, hmod]

/-- **Shadowing Rule 3 (Inner Lexical Block Shadows Outer Lexical Blocks)**:
    If `inner` contains `sym` matching `target`, then `lookupLexical (inner :: outer) target`
    resolves to `(sym, 0)` independently of `outer`. -/
theorem inner_lexical_shadows_outer (inner : List SymDef) (outer : List (List SymDef))
    (target : LinkTargetName) (sym : SymDef)
    (h : findFirstByName inner target = some sym) :
    lookupLexical (inner :: outer) target = some (sym, 0) := by
  simp [lookupLexical, lookupLexicalAux, h]

/-- **Shadowing Rule 4 (Lexical Binding Shadows Module & Imports)**:
    When no parameter or type-parameter matches, a lexical match at `depth` shadows
    module items, explicit imports, glob imports, and prelude. -/
theorem lexical_shadows_module_and_imports (env : ScopeEnv) (lk : DocLinkSpan)
    (sym : SymDef) (depth : Nat)
    (hval : isValidTargetName lk.target = true)
    (hnoParam : findFirstByName (activeParamsForLink env lk).1 lk.target = none)
    (hnoTParam : findFirstByName (activeParamsForLink env lk).2 lk.target = none)
    (hlex : lookupLexical env.lexicalBlocks lk.target = some (sym, depth)) :
    resolveDocLink env lk = .resolved sym (.lexicalTier depth) :=
  resolveDocLink_complete (ResolveRel.fromLexical hval hnoParam hnoTParam sym depth hlex)

/-- **Shadowing Rule 5 (Module Item Shadows Explicit & Glob Imports)**:
    When no parameter, type parameter, or lexical binding matches, a current-module item
    shadows all imports and prelude items. -/
theorem module_item_shadows_imports (env : ScopeEnv) (lk : DocLinkSpan) (sym : SymDef)
    (hval : isValidTargetName lk.target = true)
    (hnoParam : findFirstByName (activeParamsForLink env lk).1 lk.target = none)
    (hnoTParam : findFirstByName (activeParamsForLink env lk).2 lk.target = none)
    (hnoLex : lookupLexical env.lexicalBlocks lk.target = none)
    (hmod : findFirstByName env.moduleItems lk.target = some sym) :
    resolveDocLink env lk = .resolved sym .moduleTier :=
  resolveDocLink_complete (ResolveRel.fromModule hval hnoParam hnoTParam hnoLex sym hmod)

/-- **Shadowing Rule 6 (Explicit Import Shadows Glob Import & Prelude)**:
    A visible explicit import shadows any glob import (even an ambiguous glob import)
    and any prelude symbol. -/
theorem explicit_import_shadows_glob_and_prelude (env : ScopeEnv) (lk : DocLinkSpan) (sym : SymDef)
    (hval : isValidTargetName lk.target = true)
    (hnoParam : findFirstByName (activeParamsForLink env lk).1 lk.target = none)
    (hnoTParam : findFirstByName (activeParamsForLink env lk).2 lk.target = none)
    (hnoLex : lookupLexical env.lexicalBlocks lk.target = none)
    (hnoMod : findFirstByName env.moduleItems lk.target = none)
    (hexp : findFirstByName env.explicitImports lk.target = some sym)
    (hvis : isVisibleFrom env.currentModule sym = true) :
    resolveDocLink env lk = .resolved sym .explicitImportTier := by
  apply resolveDocLink_complete
  apply ResolveRel.fromExplicitImport hval hnoParam hnoTParam hnoLex hnoMod
  simp [resolveExplicitImport, hexp, hvis]

/-- **Fail-Closed Rule 1 (Ambiguous Glob Import Fails Closed)**:
    If two glob-imported symbols with distinct `symId`s match `lk.target` and no higher
    tier shadows them, resolution fails closed with `.unresolved .ambiguousGlobImport`. -/
theorem ambiguous_glob_import_fails_closed (env : ScopeEnv) (lk : DocLinkSpan)
    (s1 s2 : SymDef) (rest : List SymDef)
    (hval : isValidTargetName lk.target = true)
    (hnoParam : findFirstByName (activeParamsForLink env lk).1 lk.target = none)
    (hnoTParam : findFirstByName (activeParamsForLink env lk).2 lk.target = none)
    (hnoLex : lookupLexical env.lexicalBlocks lk.target = none)
    (hnoMod : findFirstByName env.moduleItems lk.target = none)
    (hnoExp : resolveExplicitImport env.currentModule env.explicitImports lk.target = none)
    (hmatches : findAllByName env.globImports lk.target = s1 :: s2 :: rest)
    (hdiff : s2.symId ≠ s1.symId) :
    resolveDocLink env lk = .unresolved .ambiguousGlobImport := by
  have hallFalse : allSameSymId s1.symId (s2 :: rest) = false := by
    simp [allSameSymId, hdiff]
  apply resolveDocLink_complete
  apply ResolveRel.fromGlobImport hval hnoParam hnoTParam hnoLex hnoMod hnoExp
  simp [resolveGlobImport, hmatches, hallFalse]

/-- **Fail-Closed Rule 2 (Private Explicit Import Fails Closed)**:
    A non-public symbol imported from another module fails closed with
    `.unresolved .privateImportedSym`. -/
theorem private_explicit_import_fails_closed (env : ScopeEnv) (lk : DocLinkSpan) (sym : SymDef)
    (hval : isValidTargetName lk.target = true)
    (hnoParam : findFirstByName (activeParamsForLink env lk).1 lk.target = none)
    (hnoTParam : findFirstByName (activeParamsForLink env lk).2 lk.target = none)
    (hnoLex : lookupLexical env.lexicalBlocks lk.target = none)
    (hnoMod : findFirstByName env.moduleItems lk.target = none)
    (hexp : findFirstByName env.explicitImports lk.target = some sym)
    (hpriv : sym.isPublic = false)
    (hotherMod : sym.moduleId ≠ env.currentModule) :
    resolveDocLink env lk = .unresolved .privateImportedSym := by
  have hvis : isVisibleFrom env.currentModule sym = false := by
    simp [isVisibleFrom, hpriv, hotherMod]
  apply resolveDocLink_complete
  apply ResolveRel.fromExplicitImport hval hnoParam hnoTParam hnoLex hnoMod
  simp [resolveExplicitImport, hexp, hvis]

/-- **Fail-Closed Rule 3 (Invalid Target Name Fails Closed)**:
    Any link with a syntactically invalid target name fails closed immediately
    without consulting any scope layer. -/
theorem invalid_target_name_fails_closed (env : ScopeEnv) (lk : DocLinkSpan)
    (hinv : isValidTargetName lk.target = false) :
    resolveDocLink env lk = .unresolved .invalidLinkName :=
  resolveDocLink_complete (ResolveRel.invalidName hinv)

/-- **Visibility Invariant of Resolved Imports**:
    Whenever `resolveDocLink` resolves at `.explicitImportTier` or `.globImportTier`,
    the returned symbol satisfies `isVisibleFrom env.currentModule sym = true`. -/
theorem resolveDocLink_import_always_visible {env : ScopeEnv} {lk : DocLinkSpan}
    {sym : SymDef} {tier : ScopeTier}
    (h : resolveDocLink env lk = .resolved sym tier)
    (himp : tier = .explicitImportTier ∨ tier = .globImportTier) :
    isVisibleFrom env.currentModule sym = true := by
  have hrel := (resolveDocLink_iff_resolveRel env lk _).mp h
  cases hrel with
  | fromExplicitImport _ _ _ _ _ out hexp =>
    unfold resolveExplicitImport at hexp
    cases hfind : findFirstByName env.explicitImports lk.target with
    | none => simp [hfind] at hexp
    | some s =>
      simp only [hfind] at hexp
      split at hexp
      · rename_i hvis
        cases hexp
        exact hvis
      · cases hexp
  | fromGlobImport _ _ _ _ _ _ out hglob =>
    unfold resolveGlobImport at hglob
    cases hall : findAllByName env.globImports lk.target with
    | nil => simp [hall] at hglob
    | cons s rest =>
      cases rest with
      | nil =>
        simp only [hall] at hglob
        split at hglob
        · rename_i hvis
          cases hglob
          exact hvis
        · cases hglob
      | cons s2 tl =>
        simp only [hall] at hglob
        split at hglob
        · split at hglob
          · rename_i hvis
            cases hglob
            exact hvis
          · cases hglob
        · cases hglob
  | fromParam _ _ _ => cases himp with | inl h1 => cases h1 | inr h2 => cases h2
  | fromTypeParam _ _ _ _ => cases himp with | inl h1 => cases h1 | inr h2 => cases h2
  | fromLexical _ _ _ _ _ _ => cases himp with | inl h1 => cases h1 | inr h2 => cases h2
  | fromModule _ _ _ _ _ _ => cases himp with | inl h1 => cases h1 | inr h2 => cases h2
  | fromPrelude _ _ _ _ _ _ _ _ _ => cases himp with | inl h1 => cases h1 | inr h2 => cases h2

/-! ============================================================================
    PART 5 — LSP Hover Tooltip & F12 Go-to-Definition Operational Semantics
             (Unsealed & Sealed)
    ============================================================================ -/

/-- A source-code reference entry mapping a source-code byte span to its target `SymDef`. -/
structure SourceRefEntry where
  refSpan   : ByteSpan
  refLcSpan : LineColSpan
  targetSym : SymDef
  deriving Repr, DecidableEq, BEq

/-- Workspace definition index supporting both source-code references and
    fail-closed target-span bounds validation across all files. -/
structure DefIndex where
  fileId        : FileId
  fileLen       : Nat
  sourceRefs    : List SourceRefEntry
  fileLengthOf  : FileId → Nat

/-- Context for doc-comment LSP dispatch on a single open buffer.
    Mirrors `LspDocContext` in `doc_dispatch.zed`. -/
structure LspDocContext where
  fileId    : FileId
  fileLen   : Nat
  lineTable : LineTable
  docLinks  : List DocLinkSpan
  scope     : ScopeEnv
  deriving Repr, DecidableEq, BEq

/-- Well-formedness invariant for an `LspDocContext` paired with a `DefIndex`. -/
def LspContextWf (idx : DefIndex) (ctx : LspDocContext) : Prop :=
  idx.fileId = ctx.fileId ∧
  idx.fileLen = ctx.fileLen ∧
  LineTableWf ctx.lineTable ctx.fileLen ∧
  StrictlyOrderedLinks ctx.docLinks ∧
  (∀ lk ∈ ctx.docLinks, lk.wf ctx.fileLen ∧ SpanLineColConsistent ctx.lineTable lk.span lk.lcSpan)

/-- Whether an LSP hover or F12 result originated from source code or a doc-comment `[symbol]`. -/
inductive OriginKind where
  | sourceCode
  | docCommentLink
  deriving Repr, DecidableEq, BEq

/-- Unified F12 `textDocument/definition` response. -/
inductive LspGotoResult where
  | found
      (targetFile   : FileId)
      (targetSpan   : ByteSpan)
      (targetLcSpan : LineColSpan)
      (sym          : SymDef)
      (origin       : OriginKind)
      (tier         : Option ScopeTier)
  | failed (reason : FailReason)
  deriving Repr, DecidableEq, BEq

/-- Unified `textDocument/hover` response. -/
inductive LspHoverResult where
  | found
      (hoverSpan   : ByteSpan)
      (hoverLcSpan : LineColSpan)
      (header      : String)
      (docBody     : String)
      (sym         : SymDef)
      (origin      : OriginKind)
      (tier        : Option ScopeTier)
  | failed (reason : FailReason)
  deriving Repr, DecidableEq, BEq

/-- Formats the canonical Markdown hover header for a resolved symbol.
    Mirrors `format_doc_link_hover`. -/
def formatHoverHeader (sym : SymDef) : String :=
  "```zed\n" ++ sym.signature ++ "\n```"

/-- Fail-closed target definition bounds guard: verifies that `sym.defSpan` is non-empty
    and lies within the known byte length of `sym.defFile`, and `sym.defLineCol` is well-formed. -/
def isValidTargetDef (idx : DefIndex) (sym : SymDef) : Bool :=
  sym.defSpan.withinFileBool (idx.fileLengthOf sym.defFile) && sym.defLineCol.wfBool

/-- Linear lookup of a source-code reference at byte offset `pos`. -/
def findSourceRefAtOffset (refs : List SourceRefEntry) (pos : ByteOff) : Option SourceRefEntry :=
  match refs with
  | [] => none
  | r :: rest =>
    if r.refSpan.containsBool pos then some r else findSourceRefAtOffset rest pos

/-- Resolves F12 go-to-definition from a located `DocLinkSpan`, enforcing both
    scope resolution and target-definition bounds validation (fail-closed). -/
def gotoFromDocLink (idx : DefIndex) (ctx : LspDocContext) (lk : DocLinkSpan) : LspGotoResult :=
  match resolveDocLink ctx.scope lk with
  | .unresolved reason => .failed reason
  | .resolved sym tier =>
    if isValidTargetDef idx sym then
      .found sym.defFile sym.defSpan sym.defLineCol sym .docCommentLink (some tier)
    else
      .failed .danglingTargetDef

/-- Resolves hover tooltip from a located `DocLinkSpan`, enforcing the exact same
    scope resolution and target-definition bounds validation as F12 (fail-closed). -/
def hoverFromDocLink (idx : DefIndex) (ctx : LspDocContext) (lk : DocLinkSpan) : LspHoverResult :=
  match resolveDocLink ctx.scope lk with
  | .unresolved reason => .failed reason
  | .resolved sym tier =>
    if isValidTargetDef idx sym then
      .found lk.span lk.lcSpan (formatHoverHeader sym) sym.docBody sym .docCommentLink (some tier)
    else
      .failed .danglingTargetDef

/-- Pure doc-comment F12 go-to-definition (unsealed linear link scan). -/
def lspDocGotoUnsealed (idx : DefIndex) (ctx : LspDocContext) (reqFile : FileId) (pos : ByteOff) :
    LspGotoResult :=
  if reqFile != ctx.fileId then
    .failed .fileMismatch
  else if pos ≥ ctx.fileLen then
    .failed .cursorOutOfBounds
  else
    match linearLinkAtOffset ctx.docLinks pos with
    | none => .failed .noLinkAtCursor
    | some lk => gotoFromDocLink idx ctx lk

/-- Pure doc-comment F12 go-to-definition (sealed O(log N) binary-search scan). -/
def lspDocGotoSealed (idx : DefIndex) (ctx : LspDocContext) (reqFile : FileId) (pos : ByteOff) :
    LspGotoResult :=
  if reqFile != ctx.fileId then
    .failed .fileMismatch
  else if pos ≥ ctx.fileLen then
    .failed .cursorOutOfBounds
  else
    match bsearchLinkAtOffset ctx.docLinks pos with
    | none => .failed .noLinkAtCursor
    | some lk => gotoFromDocLink idx ctx lk

/-- Pure doc-comment hover tooltip (unsealed linear link scan). -/
def lspDocHoverUnsealed (idx : DefIndex) (ctx : LspDocContext) (reqFile : FileId) (pos : ByteOff) :
    LspHoverResult :=
  if reqFile != ctx.fileId then
    .failed .fileMismatch
  else if pos ≥ ctx.fileLen then
    .failed .cursorOutOfBounds
  else
    match linearLinkAtOffset ctx.docLinks pos with
    | none => .failed .noLinkAtCursor
    | some lk => hoverFromDocLink idx ctx lk

/-- Pure doc-comment hover tooltip (sealed O(log N) binary-search scan). -/
def lspDocHoverSealed (idx : DefIndex) (ctx : LspDocContext) (reqFile : FileId) (pos : ByteOff) :
    LspHoverResult :=
  if reqFile != ctx.fileId then
    .failed .fileMismatch
  else if pos ≥ ctx.fileLen then
    .failed .cursorOutOfBounds
  else
    match bsearchLinkAtOffset ctx.docLinks pos with
    | none => .failed .noLinkAtCursor
    | some lk => hoverFromDocLink idx ctx lk

/-- Combined source-first + doc-comment fallback F12 handler (unsealed).
    Mirrors `lsp_definition_with_docs`. -/
def lspGotoWithDocs (idx : DefIndex) (ctx : LspDocContext) (reqFile : FileId) (pos : ByteOff) :
    LspGotoResult :=
  if reqFile != ctx.fileId then
    .failed .fileMismatch
  else if pos ≥ ctx.fileLen then
    .failed .cursorOutOfBounds
  else
    match findSourceRefAtOffset idx.sourceRefs pos with
    | some sref =>
      if isValidTargetDef idx sref.targetSym then
        .found sref.targetSym.defFile sref.targetSym.defSpan sref.targetSym.defLineCol
          sref.targetSym .sourceCode none
      else
        .failed .danglingTargetDef
    | none =>
      match linearLinkAtOffset ctx.docLinks pos with
      | none => .failed .noLinkAtCursor
      | some lk => gotoFromDocLink idx ctx lk

/-- Combined source-first + doc-comment fallback F12 handler (sealed).
    Mirrors `lsp_definition_sealed_with_docs`. -/
def lspGotoSealedWithDocs (idx : DefIndex) (ctx : LspDocContext) (reqFile : FileId) (pos : ByteOff) :
    LspGotoResult :=
  if reqFile != ctx.fileId then
    .failed .fileMismatch
  else if pos ≥ ctx.fileLen then
    .failed .cursorOutOfBounds
  else
    match findSourceRefAtOffset idx.sourceRefs pos with
    | some sref =>
      if isValidTargetDef idx sref.targetSym then
        .found sref.targetSym.defFile sref.targetSym.defSpan sref.targetSym.defLineCol
          sref.targetSym .sourceCode none
      else
        .failed .danglingTargetDef
    | none =>
      match bsearchLinkAtOffset ctx.docLinks pos with
      | none => .failed .noLinkAtCursor
      | some lk => gotoFromDocLink idx ctx lk

/-- Combined source-first + doc-comment fallback hover handler (unsealed).
    Mirrors `lsp_hover_with_docs`. -/
def lspHoverWithDocs (idx : DefIndex) (ctx : LspDocContext) (reqFile : FileId) (pos : ByteOff) :
    LspHoverResult :=
  if reqFile != ctx.fileId then
    .failed .fileMismatch
  else if pos ≥ ctx.fileLen then
    .failed .cursorOutOfBounds
  else
    match findSourceRefAtOffset idx.sourceRefs pos with
    | some sref =>
      if isValidTargetDef idx sref.targetSym then
        .found sref.refSpan sref.refLcSpan (formatHoverHeader sref.targetSym)
          sref.targetSym.docBody sref.targetSym .sourceCode none
      else
        .failed .danglingTargetDef
    | none =>
      match linearLinkAtOffset ctx.docLinks pos with
      | none => .failed .noLinkAtCursor
      | some lk => hoverFromDocLink idx ctx lk

/-- Combined source-first + doc-comment fallback hover handler (sealed).
    Mirrors `lsp_hover_sealed_with_docs`. -/
def lspHoverSealedWithDocs (idx : DefIndex) (ctx : LspDocContext) (reqFile : FileId) (pos : ByteOff) :
    LspHoverResult :=
  if reqFile != ctx.fileId then
    .failed .fileMismatch
  else if pos ≥ ctx.fileLen then
    .failed .cursorOutOfBounds
  else
    match findSourceRefAtOffset idx.sourceRefs pos with
    | some sref =>
      if isValidTargetDef idx sref.targetSym then
        .found sref.refSpan sref.refLcSpan (formatHoverHeader sref.targetSym)
          sref.targetSym.docBody sref.targetSym .sourceCode none
      else
        .failed .danglingTargetDef
    | none =>
      match bsearchLinkAtOffset ctx.docLinks pos with
      | none => .failed .noLinkAtCursor
      | some lk => hoverFromDocLink idx ctx lk

/-- `(line, col)` F12 dispatch using the file's `LineTable`. Mirrors `lsp_definition_at_line_col`. -/
def lspDocGotoAtLineCol (idx : DefIndex) (ctx : LspDocContext)
    (reqFile : FileId) (line : LineNo) (col : ColNo) : LspGotoResult :=
  match lineColToOffset ctx.lineTable line col with
  | none => .failed .cursorOutOfBounds
  | some off => lspDocGotoSealed idx ctx reqFile off

/-- `(line, col)` hover dispatch using the file's `LineTable`. Mirrors `lsp_hover_at_line_col`. -/
def lspDocHoverAtLineCol (idx : DefIndex) (ctx : LspDocContext)
    (reqFile : FileId) (line : LineNo) (col : ColNo) : LspHoverResult :=
  match lineColToOffset ctx.lineTable line col with
  | none => .failed .cursorOutOfBounds
  | some off => lspDocHoverSealed idx ctx reqFile off

/-- **Sealed / Unsealed F12 Doc-Link Equivalence**. -/
theorem lspDocGoto_sealed_equiv_unsealed {idx : DefIndex} {ctx : LspDocContext}
    (hord : StrictlyOrderedLinks ctx.docLinks) (reqFile : FileId) (pos : ByteOff) :
    lspDocGotoSealed idx ctx reqFile pos = lspDocGotoUnsealed idx ctx reqFile pos := by
  unfold lspDocGotoSealed lspDocGotoUnsealed
  rw [bsearch_equiv_linear hord pos]

/-- **Sealed / Unsealed Hover Doc-Link Equivalence**. -/
theorem lspDocHover_sealed_equiv_unsealed {idx : DefIndex} {ctx : LspDocContext}
    (hord : StrictlyOrderedLinks ctx.docLinks) (reqFile : FileId) (pos : ByteOff) :
    lspDocHoverSealed idx ctx reqFile pos = lspDocHoverUnsealed idx ctx reqFile pos := by
  unfold lspDocHoverSealed lspDocHoverUnsealed
  rw [bsearch_equiv_linear hord pos]

/-- **Sealed / Unsealed Combined F12 Equivalence**. -/
theorem lspGotoWithDocs_sealed_equiv_unsealed {idx : DefIndex} {ctx : LspDocContext}
    (hord : StrictlyOrderedLinks ctx.docLinks) (reqFile : FileId) (pos : ByteOff) :
    lspGotoSealedWithDocs idx ctx reqFile pos = lspGotoWithDocs idx ctx reqFile pos := by
  unfold lspGotoSealedWithDocs lspGotoWithDocs
  rw [bsearch_equiv_linear hord pos]

/-- **Sealed / Unsealed Combined Hover Equivalence**. -/
theorem lspHoverWithDocs_sealed_equiv_unsealed {idx : DefIndex} {ctx : LspDocContext}
    (hord : StrictlyOrderedLinks ctx.docLinks) (reqFile : FileId) (pos : ByteOff) :
    lspHoverSealedWithDocs idx ctx reqFile pos = lspHoverWithDocs idx ctx reqFile pos := by
  unfold lspHoverSealedWithDocs lspHoverWithDocs
  rw [bsearch_equiv_linear hord pos]

/-! ============================================================================
    PART 6 — Small-Step Request State Machine: Preservation, Progress &
             Bounded Termination
    ============================================================================ -/

/-- Request mode for the small-step doc-link LSP state machine. -/
inductive ReqKind where
  | hoverReq
  | gotoReq
  deriving Repr, DecidableEq, BEq

/-- Small-step execution states of an LSP doc-comment hover or F12 request. -/
inductive ReqState where
  | sInit            (kind : ReqKind) (reqFile : FileId) (pos : ByteOff)
  | sBoundsChecked   (kind : ReqKind) (pos : ByteOff)
  | sLinkLocated     (kind : ReqKind) (lk : DocLinkSpan)
  | sScopeResolved   (kind : ReqKind) (lk : DocLinkSpan) (sym : SymDef) (tier : ScopeTier)
  | sDoneHover       (res : LspHoverResult)
  | sDoneGoto        (res : LspGotoResult)
  deriving Repr, DecidableEq, BEq

/-- Terminal predicate on `ReqState`. -/
def ReqState.isTerminal : ReqState → Prop
  | .sDoneHover _ => True
  | .sDoneGoto _ => True
  | _ => False

/-- Helper to package a fail-closed error into the matching terminal state for `kind`. -/
def failState (kind : ReqKind) (reason : FailReason) : ReqState :=
  match kind with
  | .hoverReq => .sDoneHover (.failed reason)
  | .gotoReq  => .sDoneGoto  (.failed reason)

/-- Single deterministic small-step transition of the LSP doc-comment request machine. -/
def reqStep (idx : DefIndex) (ctx : LspDocContext) : ReqState → Option ReqState
  | .sInit kind reqFile pos =>
    if reqFile != ctx.fileId then
      some (failState kind .fileMismatch)
    else if pos ≥ ctx.fileLen then
      some (failState kind .cursorOutOfBounds)
    else
      some (.sBoundsChecked kind pos)
  | .sBoundsChecked kind pos =>
    match bsearchLinkAtOffset ctx.docLinks pos with
    | none => some (failState kind .noLinkAtCursor)
    | some lk => some (.sLinkLocated kind lk)
  | .sLinkLocated kind lk =>
    match resolveDocLink ctx.scope lk with
    | .unresolved reason => some (failState kind reason)
    | .resolved sym tier => some (.sScopeResolved kind lk sym tier)
  | .sScopeResolved kind lk sym tier =>
    if isValidTargetDef idx sym then
      match kind with
      | .hoverReq =>
        some (.sDoneHover (.found lk.span lk.lcSpan (formatHoverHeader sym)
          sym.docBody sym .docCommentLink (some tier)))
      | .gotoReq =>
        some (.sDoneGoto (.found sym.defFile sym.defSpan sym.defLineCol
          sym .docCommentLink (some tier)))
    else
      some (failState kind .danglingTargetDef)
  | .sDoneHover _ => none
  | .sDoneGoto _ => none

/-- Multi-step fuel-bounded execution of the small-step request machine. -/
def reqRun (idx : DefIndex) (ctx : LspDocContext) : Nat → ReqState → ReqState
  | 0, st => st
  | n + 1, st =>
    match reqStep idx ctx st with
    | none => st
    | some st' => reqRun idx ctx n st'

/-- Well-formedness invariant preserved across every step of `reqStep`. -/
def ReqStateWf (idx : DefIndex) (ctx : LspDocContext) : ReqState → Prop
  | .sInit _ _ _ => True
  | .sBoundsChecked _ pos => pos < ctx.fileLen
  | .sLinkLocated _ lk => lk ∈ ctx.docLinks ∧ lk.wf ctx.fileLen
  | .sScopeResolved _ lk sym tier =>
    lk ∈ ctx.docLinks ∧ lk.wf ctx.fileLen ∧ resolveDocLink ctx.scope lk = .resolved sym tier
  | .sDoneHover (.found hsp hlc _ _ sym .docCommentLink (some tier)) =>
    ∃ lk ∈ ctx.docLinks,
      lk.wf ctx.fileLen ∧
      lk.span = hsp ∧
      lk.lcSpan = hlc ∧
      resolveDocLink ctx.scope lk = .resolved sym tier ∧
      isValidTargetDef idx sym = true
  | .sDoneHover (.failed _) => True
  | .sDoneHover _ => False
  | .sDoneGoto (.found tfile tspan tlc sym .docCommentLink (some tier)) =>
    ∃ lk ∈ ctx.docLinks,
      lk.wf ctx.fileLen ∧
      resolveDocLink ctx.scope lk = .resolved sym tier ∧
      isValidTargetDef idx sym = true ∧
      sym.defFile = tfile ∧
      sym.defSpan = tspan ∧
      sym.defLineCol = tlc
  | .sDoneGoto (.failed _) => True
  | .sDoneGoto _ => False

/-- **Small-Step Determinism**: `reqStep` returns `Option ReqState`, hence is deterministic. -/
theorem reqStep_deterministic {idx : DefIndex} {ctx : LspDocContext}
    {st st1 st2 : ReqState}
    (h1 : reqStep idx ctx st = some st1)
    (h2 : reqStep idx ctx st = some st2) :
    st1 = st2 := by
  rw [h1] at h2
  exact Option.some.inj h2

/-- **Small-Step Preservation Theorem**:
    Every transition `reqStep idx ctx st = some st'` preserves `ReqStateWf idx ctx`. -/
theorem reqStep_preserves_wf {idx : DefIndex} {ctx : LspDocContext}
    (hwfCtx : LspContextWf idx ctx)
    {st st' : ReqState}
    (hwf : ReqStateWf idx ctx st)
    (hstep : reqStep idx ctx st = some st') :
    ReqStateWf idx ctx st' := by
  cases st with
  | sInit kind reqFile pos =>
    simp only [reqStep] at hstep
    split at hstep
    · cases hstep
      cases kind <;> trivial
    · split at hstep
      · cases hstep
        cases kind <;> trivial
      · rename_i hlt
        cases hstep
        exact Nat.lt_of_not_ge hlt
  | sBoundsChecked kind pos =>
    simp only [reqStep] at hstep
    cases hbs : bsearchLinkAtOffset ctx.docLinks pos with
    | none =>
      simp only [hbs] at hstep
      cases hstep
      cases kind <;> trivial
    | some lk =>
      simp only [hbs] at hstep
      cases hstep
      have hpair := (bsearchLinkAtOffset_iff hwfCtx.2.2.2.1 pos lk).mp hbs
      exact ⟨hpair.1, (hwfCtx.2.2.2.2 lk hpair.1).1⟩
  | sLinkLocated kind lk =>
    simp only [reqStep] at hstep
    cases hres : resolveDocLink ctx.scope lk with
    | unresolved reason =>
      simp only [hres] at hstep
      cases hstep
      cases kind <;> trivial
    | resolved sym tier =>
      simp only [hres] at hstep
      cases hstep
      exact ⟨hwf.1, hwf.2, hres⟩
  | sScopeResolved kind lk sym tier =>
    simp only [reqStep] at hstep
    split at hstep
    · rename_i hvalid
      cases kind with
      | hoverReq =>
        cases hstep
        exact ⟨lk, hwf.1, hwf.2.1, rfl, rfl, hwf.2.2, hvalid⟩
      | gotoReq =>
        cases hstep
        exact ⟨lk, hwf.1, hwf.2.1, hwf.2.2, hvalid, rfl, rfl, rfl⟩
    · cases hstep
      cases kind <;> trivial
  | sDoneHover _ => simp [reqStep] at hstep
  | sDoneGoto _ => simp [reqStep] at hstep

/-- **Small-Step Progress Theorem**:
    Every non-terminal `ReqState` makes a transition under `reqStep`. -/
theorem reqStep_progress (idx : DefIndex) (ctx : LspDocContext) (st : ReqState)
    (hnonterm : ¬ st.isTerminal) :
    ∃ st' : ReqState, reqStep idx ctx st = some st' := by
  cases st with
  | sInit kind reqFile pos =>
    simp only [reqStep]
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  | sBoundsChecked kind pos =>
    simp only [reqStep]
    cases bsearchLinkAtOffset ctx.docLinks pos <;> exact ⟨_, rfl⟩
  | sLinkLocated kind lk =>
    simp only [reqStep]
    cases resolveDocLink ctx.scope lk <;> exact ⟨_, rfl⟩
  | sScopeResolved kind lk sym tier =>
    simp only [reqStep]
    split
    · cases kind <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | sDoneHover _ => exact False.elim (hnonterm trivial)
  | sDoneGoto _ => exact False.elim (hnonterm trivial)

/-- **Small-Step / Big-Step Exact Correspondence (F12 Goto-Definition)** and
    **Bounded Termination in ≤ 4 Steps**. -/
theorem reqRun_goto_matches_bigStep (idx : DefIndex) (ctx : LspDocContext)
    (reqFile : FileId) (pos : ByteOff) :
    reqRun idx ctx 4 (.sInit .gotoReq reqFile pos) =
      .sDoneGoto (lspDocGotoSealed idx ctx reqFile pos) := by
  unfold lspDocGotoSealed gotoFromDocLink
  unfold reqRun
  by_cases hf : (reqFile != ctx.fileId) = true
  · simp [reqStep, failState, hf, reqRun]
  · have hfF : (reqFile != ctx.fileId) = false := Bool.eq_false_iff.mpr hf
    by_cases hb : pos ≥ ctx.fileLen
    · simp [reqStep, failState, hfF, hb, reqRun]
    · simp only [reqStep, hfF, Bool.false_eq_true, ↓reduceIte, hb]
      cases hbs : bsearchLinkAtOffset ctx.docLinks pos with
      | none =>
        simp [reqRun, reqStep, hbs, failState]
      | some lk =>
        simp only [reqRun, reqStep, hbs]
        cases hres : resolveDocLink ctx.scope lk with
        | unresolved reason =>
          simp [failState]
        | resolved sym tier =>
          by_cases hv : isValidTargetDef idx sym = true
          · simp [hv]
          · have hvF : isValidTargetDef idx sym = false := Bool.eq_false_iff.mpr hv
            simp [hvF, failState]

/-- **Small-Step / Big-Step Exact Correspondence (Hover Tooltip)** and
    **Bounded Termination in ≤ 4 Steps**. -/
theorem reqRun_hover_matches_bigStep (idx : DefIndex) (ctx : LspDocContext)
    (reqFile : FileId) (pos : ByteOff) :
    reqRun idx ctx 4 (.sInit .hoverReq reqFile pos) =
      .sDoneHover (lspDocHoverSealed idx ctx reqFile pos) := by
  unfold lspDocHoverSealed hoverFromDocLink
  unfold reqRun
  by_cases hf : (reqFile != ctx.fileId) = true
  · simp [reqStep, failState, hf, reqRun]
  · have hfF : (reqFile != ctx.fileId) = false := Bool.eq_false_iff.mpr hf
    by_cases hb : pos ≥ ctx.fileLen
    · simp [reqStep, failState, hfF, hb, reqRun]
    · simp only [reqStep, hfF, Bool.false_eq_true, ↓reduceIte, hb]
      cases hbs : bsearchLinkAtOffset ctx.docLinks pos with
      | none =>
        simp [reqRun, reqStep, hbs, failState]
      | some lk =>
        simp only [reqRun, reqStep, hbs]
        cases hres : resolveDocLink ctx.scope lk with
        | unresolved reason =>
          simp [failState]
        | resolved sym tier =>
          by_cases hv : isValidTargetDef idx sym = true
          · simp [hv]
          · have hvF : isValidTargetDef idx sym = false := Bool.eq_false_iff.mpr hv
            simp [hvF, failState]

/-! ============================================================================
    PART 7 — Hover / F12 Agreement, Span Exactness, Fail-Closed Soundness &
             Master End-to-End Theorem
    ============================================================================ -/

/-- **Hover / F12 Goto-Definition Target Agreement Theorem (Forward)**:
    Whenever a doc-comment hover resolves to `sym` at `(reqFile, pos)` with tier `tier`,
    F12 go-to-definition at the exact same `(reqFile, pos)` resolves to the exact same
    `sym`, `sym.defFile`, `sym.defSpan`, `sym.defLineCol`, and `tier`. -/
theorem hover_implies_goto_same_target {idx : DefIndex} {ctx : LspDocContext}
    {reqFile : FileId} {pos : ByteOff}
    {hsp : ByteSpan} {hlc : LineColSpan} {hdr body : String}
    {sym : SymDef} {tier : Option ScopeTier}
    (hhov : lspDocHoverSealed idx ctx reqFile pos =
              .found hsp hlc hdr body sym .docCommentLink tier) :
    lspDocGotoSealed idx ctx reqFile pos =
      .found sym.defFile sym.defSpan sym.defLineCol sym .docCommentLink tier := by
  unfold lspDocHoverSealed hoverFromDocLink at hhov
  unfold lspDocGotoSealed gotoFromDocLink
  split at hhov
  · cases hhov
  · rename_i hne
    simp only [hne]
    split at hhov
    · cases hhov
    · rename_i hlt
      simp only [hlt, ↓reduceIte]
      cases hbs : bsearchLinkAtOffset ctx.docLinks pos with
      | none => simp [hbs] at hhov
      | some lk =>
        simp only [hbs] at hhov ⊢
        cases hres : resolveDocLink ctx.scope lk with
        | unresolved _ => simp [hres] at hhov
        | resolved sym' tier' =>
          simp only [hres] at hhov ⊢
          split at hhov
          · rename_i hv
            cases hhov
            simp [hv]
          · cases hhov

/-- **Hover / F12 Goto-Definition Target Agreement Theorem (Reverse)**:
    Whenever F12 go-to-definition resolves to `sym` at `(reqFile, pos)` with tier `tier`,
    hover at the exact same `(reqFile, pos)` succeeds with the exact same `sym`, `tier`,
    formatted header, and doc body. -/
theorem goto_implies_hover_same_target {idx : DefIndex} {ctx : LspDocContext}
    {reqFile : FileId} {pos : ByteOff}
    {tfile : FileId} {tspan : ByteSpan} {tlc : LineColSpan}
    {sym : SymDef} {tier : Option ScopeTier}
    (hgoto : lspDocGotoSealed idx ctx reqFile pos =
               .found tfile tspan tlc sym .docCommentLink tier) :
    ∃ hsp hlc,
      lspDocHoverSealed idx ctx reqFile pos =
        .found hsp hlc (formatHoverHeader sym) sym.docBody sym .docCommentLink tier ∧
      tfile = sym.defFile ∧ tspan = sym.defSpan ∧ tlc = sym.defLineCol := by
  unfold lspDocGotoSealed gotoFromDocLink at hgoto
  unfold lspDocHoverSealed hoverFromDocLink
  split at hgoto
  · cases hgoto
  · rename_i hne
    simp only [hne]
    split at hgoto
    · cases hgoto
    · rename_i hlt
      simp only [hlt, ↓reduceIte]
      cases hbs : bsearchLinkAtOffset ctx.docLinks pos with
      | none => simp [hbs] at hgoto
      | some lk =>
        simp only [hbs] at hgoto ⊢
        cases hres : resolveDocLink ctx.scope lk with
        | unresolved _ => simp [hres] at hgoto
        | resolved sym' tier' =>
          simp only [hres] at hgoto ⊢
          split at hgoto
          · rename_i hv
            cases hgoto
            exact ⟨lk.span, lk.lcSpan, by simp [hv], rfl, rfl, rfl⟩
          · cases hgoto

/-- **Hover / F12 Failure Agreement Theorem**:
    Doc-comment hover fails with `reason` if and only if F12 go-to-definition fails
    with the exact same `reason`. -/
theorem hover_goto_failure_iff (idx : DefIndex) (ctx : LspDocContext)
    (reqFile : FileId) (pos : ByteOff) (reason : FailReason) :
    lspDocHoverSealed idx ctx reqFile pos = .failed reason ↔
    lspDocGotoSealed idx ctx reqFile pos = .failed reason := by
  unfold lspDocHoverSealed lspDocGotoSealed hoverFromDocLink gotoFromDocLink
  by_cases hf : (reqFile != ctx.fileId) = true
  · simp [hf]
  · have hfF : (reqFile != ctx.fileId) = false := Bool.eq_false_iff.mpr hf
    simp only [hfF, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : pos ≥ ctx.fileLen
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      cases hbs : bsearchLinkAtOffset ctx.docLinks pos with
      | none => simp
      | some lk =>
        cases hres : resolveDocLink ctx.scope lk with
        | unresolved r => simp [hres]
        | resolved sym tier =>
          by_cases hv : isValidTargetDef idx sym = true
          · simp [hres, hv]
          · have hvF : isValidTargetDef idx sym = false := Bool.eq_false_iff.mpr hv
            simp [hres, hvF]

/-- **Span Exactness Theorem (Hover Highlight & F12 Destination)**:
    When hover succeeds at `(reqFile, pos)` under `LspContextWf`, the hover highlight
    span `hsp` is the exact `DocLinkSpan.span` containing `pos` (strictly within file
    bounds), and the F12 destination span `sym.defSpan` is strictly within the target
    file's byte length. -/
theorem hover_goto_span_exactness {idx : DefIndex} {ctx : LspDocContext}
    (hwf : LspContextWf idx ctx)
    {reqFile : FileId} {pos : ByteOff}
    {hsp : ByteSpan} {hlc : LineColSpan} {hdr body : String}
    {sym : SymDef} {tier : Option ScopeTier}
    (hhov : lspDocHoverSealed idx ctx reqFile pos =
              .found hsp hlc hdr body sym .docCommentLink tier) :
    ∃ lk ∈ ctx.docLinks,
      lk.span = hsp ∧
      lk.lcSpan = hlc ∧
      hsp.contains pos ∧
      hsp.withinFile ctx.fileLen ∧
      sym.defSpan.withinFile (idx.fileLengthOf sym.defFile) ∧
      sym.defLineCol.wf := by
  unfold lspDocHoverSealed hoverFromDocLink at hhov
  split at hhov
  · cases hhov
  · split at hhov
    · cases hhov
    · cases hbs : bsearchLinkAtOffset ctx.docLinks pos with
      | none => simp [hbs] at hhov
      | some lk =>
        simp only [hbs] at hhov
        cases hres : resolveDocLink ctx.scope lk with
        | unresolved _ => simp [hres] at hhov
        | resolved sym' tier' =>
          simp only [hres] at hhov
          split at hhov
          · rename_i hv
            cases hhov
            have hpair := (bsearchLinkAtOffset_iff hwf.2.2.2.1 pos lk).mp hbs
            have hlkWf := (hwf.2.2.2.2 lk hpair.1).1
            unfold isValidTargetDef at hv
            simp only [Bool.and_eq_true] at hv
            exact ⟨lk, hpair.1, rfl, rfl, hpair.2, hlkWf.1,
                   (byteSpan_withinFileBool_iff sym.defSpan _).mp hv.1,
                   (lineColSpan_wfBool_iff sym.defLineCol).mp hv.2⟩
          · cases hhov

/-- **Fail-Closed Theorem 1 (Unresolved Scope Link Fails Closed on Both Hover & F12)**:
    If the unique `[symbol]` link at `pos` fails scope resolution with `reason`,
    both hover and F12 return `.failed reason`. -/
theorem unresolved_doc_link_fail_closed {idx : DefIndex} {ctx : LspDocContext}
    (hwf : LspContextWf idx ctx)
    {pos : ByteOff} {lk : DocLinkSpan} {reason : FailReason}
    (hmem : lk ∈ ctx.docLinks)
    (hcont : lk.span.contains pos)
    (hunres : resolveDocLink ctx.scope lk = .unresolved reason) :
    lspDocHoverSealed idx ctx ctx.fileId pos = .failed reason ∧
    lspDocGotoSealed idx ctx ctx.fileId pos = .failed reason := by
  have hposLt : pos < ctx.fileLen := by
    have hwfLk := (hwf.2.2.2.2 lk hmem).1.1
    exact Nat.lt_of_lt_of_le hcont.2 hwfLk.2
  have hbs : bsearchLinkAtOffset ctx.docLinks pos = some lk :=
    (bsearchLinkAtOffset_iff hwf.2.2.2.1 pos lk).mpr ⟨hmem, hcont⟩
  have hnotGe : ¬ (pos ≥ ctx.fileLen) := Nat.not_le_of_gt hposLt
  constructor
  · simp [lspDocHoverSealed, hoverFromDocLink, hnotGe, hbs, hunres]
  · simp [lspDocGotoSealed, gotoFromDocLink, hnotGe, hbs, hunres]

/-- **Fail-Closed Theorem 2 (Dangling / Out-of-Bounds Target Definition Fails Closed)**:
    Even when scope resolution succeeds, if the resolved symbol's `defSpan` is empty
    or exceeds the target file's byte length, both hover and F12 fail closed with
    `.failed .danglingTargetDef`. -/
theorem dangling_def_fail_closed {idx : DefIndex} {ctx : LspDocContext}
    (hwf : LspContextWf idx ctx)
    {pos : ByteOff} {lk : DocLinkSpan} {sym : SymDef} {tier : ScopeTier}
    (hmem : lk ∈ ctx.docLinks)
    (hcont : lk.span.contains pos)
    (hres : resolveDocLink ctx.scope lk = .resolved sym tier)
    (hdangling : ¬ sym.defSpan.withinFile (idx.fileLengthOf sym.defFile)) :
    lspDocHoverSealed idx ctx ctx.fileId pos = .failed .danglingTargetDef ∧
    lspDocGotoSealed idx ctx ctx.fileId pos = .failed .danglingTargetDef := by
  have hposLt : pos < ctx.fileLen := by
    have hwfLk := (hwf.2.2.2.2 lk hmem).1.1
    exact Nat.lt_of_lt_of_le hcont.2 hwfLk.2
  have hbs : bsearchLinkAtOffset ctx.docLinks pos = some lk :=
    (bsearchLinkAtOffset_iff hwf.2.2.2.1 pos lk).mpr ⟨hmem, hcont⟩
  have hnotGe : ¬ (pos ≥ ctx.fileLen) := Nat.not_le_of_gt hposLt
  have hwfFalse : sym.defSpan.withinFileBool (idx.fileLengthOf sym.defFile) = false := by
    cases h : sym.defSpan.withinFileBool (idx.fileLengthOf sym.defFile) with
    | false => rfl
    | true => exact False.elim (hdangling ((byteSpan_withinFileBool_iff _ _).mp h))
  have hvalidFalse : isValidTargetDef idx sym = false := by
    simp [isValidTargetDef, hwfFalse]
  constructor
  · simp [lspDocHoverSealed, hoverFromDocLink, hnotGe, hbs, hres, hvalidFalse]
  · simp [lspDocGotoSealed, gotoFromDocLink, hnotGe, hbs, hres, hvalidFalse]

/-- **Fail-Closed Theorem 3 (Out-of-Bounds Cursor or Missing Link Fails Closed)**:
    If `pos ≥ ctx.fileLen`, both hover and F12 return `.failed .cursorOutOfBounds`.
    If `pos < ctx.fileLen` and no link contains `pos`, both return `.failed .noLinkAtCursor`. -/
theorem out_of_bounds_or_gap_fail_closed (idx : DefIndex) (ctx : LspDocContext)
    (hwf : LspContextWf idx ctx) (pos : ByteOff) :
    (pos ≥ ctx.fileLen →
      lspDocHoverSealed idx ctx ctx.fileId pos = .failed .cursorOutOfBounds ∧
      lspDocGotoSealed idx ctx ctx.fileId pos = .failed .cursorOutOfBounds) ∧
    (pos < ctx.fileLen → (∀ lk ∈ ctx.docLinks, ¬ lk.span.contains pos) →
      lspDocHoverSealed idx ctx ctx.fileId pos = .failed .noLinkAtCursor ∧
      lspDocGotoSealed idx ctx ctx.fileId pos = .failed .noLinkAtCursor) := by
  constructor
  · intro hge
    simp [lspDocHoverSealed, lspDocGotoSealed, hge]
  · intro hlt hnone
    have hbs : bsearchLinkAtOffset ctx.docLinks pos = none := by
      cases h : bsearchLinkAtOffset ctx.docLinks pos with
      | none => rfl
      | some lk =>
        have hpair := (bsearchLinkAtOffset_iff hwf.2.2.2.1 pos lk).mp h
        exact False.elim (hnone lk hpair.1 hpair.2)
    have hnotGe : ¬ (pos ≥ ctx.fileLen) := Nat.not_le_of_gt hlt
    simp [lspDocHoverSealed, lspDocGotoSealed, hnotGe, hbs]

/-- **Master End-to-End Soundness Theorem (`lsp_doc_comment_hover_goto_sound`)**:
    For any well-formed workspace `DefIndex` and `LspDocContext`:
      1. **Sealed / Unsealed Equivalence**: O(log N) binary-search hover and F12 handlers
         agree identically with linear scan at every `(reqFile, pos)`.
      2. **Shadowing Determinism**: `ResolveRel` is a deterministic function across all
         parameter, type-parameter, lexical, module, import, and prelude tiers.
      3. **Hover / F12 Consistency**: Hover and F12 succeed on the exact same cursors,
         fail with the exact same `FailReason`, and resolve to the exact same `SymDef`.
      4. **Span Exactness**: Every successful hover highlights the exact `[symbol]` span
         containing `pos` within `ctx.fileLen`, and every successful F12 target lies
         strictly within its destination file's byte length.
      5. **Fail-Closed Unresolved Handling**: Every unresolved `[symbol]` link fails
         closed with its exact `FailReason` on both hover and F12.
      6. **Small-Step Correspondence**: The 4-step request state machine terminates and
         matches the big-step hover and F12 semantics identically. -/
theorem lsp_doc_comment_hover_goto_sound (idx : DefIndex) (ctx : LspDocContext)
    (hwf : LspContextWf idx ctx) :
    (∀ rf pos,
      lspDocGotoSealed idx ctx rf pos = lspDocGotoUnsealed idx ctx rf pos ∧
      lspDocHoverSealed idx ctx rf pos = lspDocHoverUnsealed idx ctx rf pos) ∧
    (∀ lk o1 o2, ResolveRel ctx.scope lk o1 → ResolveRel ctx.scope lk o2 → o1 = o2) ∧
    (∀ rf pos r,
      lspDocHoverSealed idx ctx rf pos = .failed r ↔
      lspDocGotoSealed idx ctx rf pos = .failed r) ∧
    (∀ rf pos hsp hlc hdr body sym tier,
      lspDocHoverSealed idx ctx rf pos = .found hsp hlc hdr body sym .docCommentLink tier →
      lspDocGotoSealed idx ctx rf pos = .found sym.defFile sym.defSpan sym.defLineCol sym .docCommentLink tier ∧
      hsp.contains pos ∧
      hsp.withinFile ctx.fileLen ∧
      sym.defSpan.withinFile (idx.fileLengthOf sym.defFile)) ∧
    (∀ pos lk reason,
      lk ∈ ctx.docLinks → lk.span.contains pos →
      resolveDocLink ctx.scope lk = .unresolved reason →
      lspDocHoverSealed idx ctx ctx.fileId pos = .failed reason ∧
      lspDocGotoSealed idx ctx ctx.fileId pos = .failed reason) ∧
    (∀ rf pos,
      reqRun idx ctx 4 (.sInit .gotoReq rf pos) = .sDoneGoto (lspDocGotoSealed idx ctx rf pos) ∧
      reqRun idx ctx 4 (.sInit .hoverReq rf pos) = .sDoneHover (lspDocHoverSealed idx ctx rf pos)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rf pos
    exact ⟨lspDocGoto_sealed_equiv_unsealed hwf.2.2.2.1 rf pos,
           lspDocHover_sealed_equiv_unsealed hwf.2.2.2.1 rf pos⟩
  · intro lk o1 o2 h1 h2
    exact resolveRel_deterministic h1 h2
  · intro rf pos r
    exact hover_goto_failure_iff idx ctx rf pos r
  · intro rf pos hsp hlc hdr body sym tier hhov
    have hgoto := hover_implies_goto_same_target hhov
    rcases hover_goto_span_exactness hwf hhov with ⟨_, _, _, _, hcont, hwfH, hwfT, _⟩
    exact ⟨hgoto, hcont, hwfH, hwfT⟩
  · intro pos lk reason hmem hcont hunres
    exact unresolved_doc_link_fail_closed hwf hmem hcont hunres
  · intro rf pos
    exact ⟨reqRun_goto_matches_bigStep idx ctx rf pos,
           reqRun_hover_matches_bigStep idx ctx rf pos⟩

/-! ============================================================================
    PART 8 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
             Proving Strict Necessity of Each Guard and Side-Condition
    ============================================================================ -/

/-- Helper constructor for sample `SymDef`s used in negative-control and witness proofs. -/
private def mkSym (id : SymId) (name : String) (kind : SymKind)
    (file : FileId) (st sp : ByteOff) (line c1 c2 : Nat)
    (modId : ModuleId) (pub : Bool) (sig doc : String) : SymDef :=
  { symId      := id
    name       := .ident name
    kind       := kind
    defFile    := file
    defSpan    := { start := st, stop := sp }
    defLineCol := { line := line, colStart := c1, colEnd := c2 }
    moduleId   := modId
    isPublic   := pub
    signature  := sig
    docBody    := doc }

/-- Helper constructor for sample `DocLinkSpan`s. -/
private def mkLink (st sp : ByteOff) (line c1 c2 : Nat)
    (name : String) (kind : DocKind) (owner : Option SymId) : DocLinkSpan :=
  { span        := { start := st, stop := sp }
    lcSpan      := { line := line, colStart := c1, colEnd := c2 }
    target      := .ident name
    docKind     := kind
    ownerItemId := owner }

/-- Buggy resolver variant 1: omits the item-parameter shadowing tier. -/
private def buggyResolveNoParamShadow (env : ScopeEnv) (lk : DocLinkSpan) : ResolveOutcome :=
  if !isValidTargetName lk.target then
    .unresolved .invalidLinkName
  else
    match findFirstByName env.moduleItems lk.target with
    | some sym => .resolved sym .moduleTier
    | none => .unresolved .notInScope

/-- **Negative Control 1 (Necessity of Parameter Shadowing Tier)**:
    Omitting parameter shadowing in `///` item doc comments does NOT preserve
    correct resolution: there exists `(env, lk)` where `[x]` should resolve to
    parameter `x` (symId 1), but `buggyResolveNoParamShadow` resolves to the
    module global `x` (symId 2). -/
theorem neg_ctrl_missing_param_shadowing_breaks_determinism :
    ¬ (∀ env lk, buggyResolveNoParamShadow env lk = resolveDocLink env lk) := by
  intro hall
  let paramX := mkSym 1 "x" .param 0 20 21 1 10 11 10 true "x: int" "parameter x"
  let modX   := mkSym 2 "x" .constItem 0 50 51 4 0 1 10 true "const x: int" "module const x"
  let env : ScopeEnv :=
    { currentModule   := 10
      itemParams      := [{ ownerItemId := 100, params := [paramX], typeParams := [] }]
      lexicalBlocks   := []
      moduleItems     := [modX]
      explicitImports := []
      globImports     := []
      preludeItems    := [] }
  let lk := mkLink 4 7 0 4 7 "x" .itemDoc (some 100)
  have h := hall env lk
  have hne : buggyResolveNoParamShadow env lk ≠ resolveDocLink env lk := by decide
  exact hne h

/-- Buggy parameter extractor variant 2: leaks `ownerItemId` parameters into `//!` module docs. -/
private def buggyActiveParamsLeaky (env : ScopeEnv) (lk : DocLinkSpan) : List SymDef × List SymDef :=
  match lk.ownerItemId with
  | none => ([], [])
  | some oid =>
    match findItemParams env.itemParams oid with
    | none => ([], [])
    | some entry => (entry.params, entry.typeParams)

/-- **Negative Control 2 (Necessity of `//!` Module-Doc Parameter Exclusion Guard)**:
    Allowing `//!` module doc comments to consult `itemParams` is unsound:
    even when `lk.docKind = .moduleDoc`, a leaky extractor exposes an item parameter
    that MUST be excluded (`activeParamsForLink = ([], [])`). -/
theorem neg_ctrl_module_doc_leaking_item_params_unsound :
    ¬ (∀ env lk, lk.docKind = .moduleDoc → buggyActiveParamsLeaky env lk = ([], [])) := by
  intro hall
  let paramX := mkSym 1 "x" .param 0 20 21 1 10 11 10 true "x: int" "parameter x"
  let env : ScopeEnv :=
    { currentModule   := 10
      itemParams      := [{ ownerItemId := 100, params := [paramX], typeParams := [] }]
      lexicalBlocks   := []
      moduleItems     := []
      explicitImports := []
      globImports     := []
      preludeItems    := [] }
  let lk := mkLink 4 7 0 4 7 "x" .moduleDoc (some 100)
  have h := hall env lk rfl
  have hne : buggyActiveParamsLeaky env lk ≠ ([], []) := by decide
  exact hne h

/-- Buggy glob-import resolver variant 3: takes the first match without checking ambiguity. -/
private def buggyResolveGlobFirst (currentMod : ModuleId) (globs : List SymDef)
    (target : LinkTargetName) : Option ResolveOutcome :=
  match findFirstByName globs target with
  | none => none
  | some sym =>
    if isVisibleFrom currentMod sym then
      some (.resolved sym .globImportTier)
    else
      some (.unresolved .privateImportedSym)

/-- **Negative Control 3 (Necessity of Glob-Import Ambiguity Guard)**:
    Without the ambiguity check, glob-import resolution is order-dependent:
    swapping two glob imports `[sA, sB]` vs `[sB, sA]` yields different F12 targets,
    whereas the sound `resolveGlobImport` fails closed identically on both orders. -/
theorem neg_ctrl_missing_glob_ambiguity_guard_order_dependent :
    ¬ (∀ currentMod s1 s2 target,
        buggyResolveGlobFirst currentMod [s1, s2] target =
        buggyResolveGlobFirst currentMod [s2, s1] target) := by
  intro hall
  let sA := mkSym 10 "Item" .typeItem 1 10 14 0 10 14 20 true "type Item (mod A)" "from A"
  let sB := mkSym 11 "Item" .typeItem 2 10 14 0 10 14 21 true "type Item (mod B)" "from B"
  have h := hall 10 sA sB (.ident "Item")
  have hne : buggyResolveGlobFirst 10 [sA, sB] (.ident "Item") ≠
             buggyResolveGlobFirst 10 [sB, sA] (.ident "Item") := by decide
  exact hne h

/-- Buggy explicit-import resolver variant 4: drops the `isVisibleFrom` visibility guard. -/
private def buggyResolveExplicitNoVis (exps : List SymDef) (target : LinkTargetName) :
    Option ResolveOutcome :=
  match findFirstByName exps target with
  | none => none
  | some sym => some (.resolved sym .explicitImportTier)

/-- **Negative Control 4 (Necessity of Cross-Module Visibility Guard)**:
    Dropping `isVisibleFrom` exposes private symbols from foreign modules (`isPublic = false`,
    `moduleId ≠ currentModule`), violating visibility isolation. -/
theorem neg_ctrl_missing_visibility_guard_exposes_private_import :
    ¬ (∀ currentMod exps target sym tier,
        buggyResolveExplicitNoVis exps target = some (.resolved sym tier) →
        isVisibleFrom currentMod sym = true) := by
  intro hall
  let secret := mkSym 99 "internal_helper" .fnItem 2 30 45 2 0 15 20 false
                  "local internal_helper()" "private helper"
  have h := hall 10 [secret] (.ident "internal_helper") secret .explicitImportTier rfl
  have hne : isVisibleFrom 10 secret ≠ true := by decide
  exact hne h

/-- Buggy scanner step variant 5: omits the `inInlineCode` guard on `bracketSym`. -/
private def buggyScanStepNoInlineCodeGuard (st : ScanState) (tok : DocToken) :
    ScanState × Option DocLinkSpan :=
  match tok with
  | .bracketSym sp lc target =>
    if st.inFence then
      (st, none)
    else if isValidTargetName target && sp.wfBool && lc.wfBool then
      (st, some { span := sp, lcSpan := lc, target := target, docKind := st.docKind, ownerItemId := st.ownerItemId })
    else
      (st, none)
  | other => scanStep st other

/-- **Negative Control 5 (Necessity of Inline-Code Suppression Guard)**:
    Omitting the `inInlineCode` guard causes `` `[Foo]` `` inside inline backticks to
    be falsely emitted as a live clickable link. -/
theorem neg_ctrl_missing_inline_code_guard_false_positive_link :
    ¬ (∀ st sp lc target, st.inInlineCode = true →
        (buggyScanStepNoInlineCodeGuard st (.bracketSym sp lc target)).2 = none) := by
  intro hall
  let st : ScanState := { inFence := false, inInlineCode := true, docKind := .itemDoc, ownerItemId := none }
  let sp : ByteSpan := { start := 10, stop := 15 }
  let lc : LineColSpan := { line := 0, colStart := 10, colEnd := 15 }
  have h := hall st sp lc (.ident "Foo") rfl
  have hne : (buggyScanStepNoInlineCodeGuard st (.bracketSym sp lc (.ident "Foo"))).2 ≠ none := by
    decide
  exact hne h

/-- **Negative Control 6 (Necessity of `StrictlyOrderedLinks` for Binary Search Completeness)**:
    If `docLinks` is NOT strictly ordered, `bsearchLinkAtOffset` fails to locate an existing
    link containing cursor `pos` (whereas `linearLinkAtOffset` finds it). -/
theorem neg_ctrl_unsorted_spans_breaks_bsearch_completeness :
    ¬ (∀ lks pos lk, lk ∈ lks → lk.span.contains pos → bsearchLinkAtOffset lks pos = some lk) := by
  intro hall
  let lkMid   := mkLink 20 25 1 0 5 "Mid"   .itemDoc none
  let lkLate  := mkLink 40 45 2 0 5 "Late"  .itemDoc none
  let lkEarly := mkLink 10 15 0 10 15 "Early" .itemDoc none
  let unsorted := [lkMid, lkLate, lkEarly]
  have hmem : lkEarly ∈ unsorted :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hcont : lkEarly.span.contains 12 := ⟨by decide, by decide⟩
  have h := hall unsorted 12 lkEarly hmem hcont
  have hval : bsearchLinkAtOffset unsorted 12 = none := by
    unfold bsearchLinkAtOffset
    rw [bsearchLinkAux]
    simp only [unsorted, lkMid, lkLate, lkEarly, mkLink]
    have h1 : (0 : Nat) < 3 := by decide
    have h2 : (0 + (3 - 0) / 2 : Nat) = 1 := by decide
    simp only [List.size_toArray, List.length_cons, List.length_nil, h1, h2, ↓reduceDIte]
    have h3 : (12 : Nat) < 40 := by decide
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, h3, ↓reduceIte]
    rw [bsearchLinkAux]
    have h4 : (0 : Nat) < 1 := by decide
    have h5 : (0 + (1 - 0) / 2 : Nat) = 0 := by decide
    simp only [List.size_toArray, List.length_cons, List.length_nil, h4, h5, ↓reduceDIte]
    have h6 : (12 : Nat) < 20 := by decide
    simp only [List.getElem_toArray, List.getElem_cons_zero, h6, ↓reduceIte]
    rw [bsearchLinkAux]
    simp
  rw [hval] at h
  cases h

/-- Buggy F12 fallback variant 7: returns a default zero-span jump instead of failing closed
    when a doc-comment `[symbol]` is unresolved. -/
private def buggyGotoDefaultZero (idx : DefIndex) (ctx : LspDocContext) (lk : DocLinkSpan) :
    LspGotoResult :=
  match resolveDocLink ctx.scope lk with
  | .resolved sym tier =>
    if isValidTargetDef idx sym then
      .found sym.defFile sym.defSpan sym.defLineCol sym .docCommentLink (some tier)
    else
      .failed .danglingTargetDef
  | .unresolved _ =>
    let zeroSym := mkSym 0 "" .fnItem 0 0 0 0 0 0 0 true "" ""
    .found 0 { start := 0, stop := 0 } { line := 0, colStart := 0, colEnd := 0 }
      zeroSym .docCommentLink none

/-- **Negative Control 7 (Necessity of Fail-Closed Unresolved Link Handling)**:
    Replacing fail-closed `.failed` with a default-zero fallback on an unresolved `[Ghost]`
    link produces a dangling empty target span (`0..0`, violating `ByteSpan.wf`). -/
theorem neg_ctrl_permissive_fallback_jumps_to_zero_span :
    ¬ (∀ idx ctx lk f sp lc sym orig tier,
        buggyGotoDefaultZero idx ctx lk = .found f sp lc sym orig tier → sp.wf) := by
  intro hall
  let idx : DefIndex := { fileId := 0, fileLen := 100, sourceRefs := [], fileLengthOf := fun _ => 100 }
  let emptyScope : ScopeEnv :=
    { currentModule := 1, itemParams := [], lexicalBlocks := [],
      moduleItems := [], explicitImports := [], globImports := [], preludeItems := [] }
  let ctx : LspDocContext :=
    { fileId := 0, fileLen := 100, lineTable := [{ lineStart := 0, lineLen := 99 }],
      docLinks := [], scope := emptyScope }
  let ghostLk := mkLink 4 11 0 4 11 "Ghost" .itemDoc none
  let zeroSym := mkSym 0 "" .fnItem 0 0 0 0 0 0 0 true "" ""
  have hwf : ({ start := 0, stop := 0 } : ByteSpan).wf :=
    hall idx ctx ghostLk 0 { start := 0, stop := 0 } { line := 0, colStart := 0, colEnd := 0 }
      zeroSym .docCommentLink none rfl
  exact Nat.lt_irrefl 0 hwf

/-- Buggy F12 handler variant 8: drops the `isValidTargetDef` target-bounds check. -/
private def buggyGotoNoBoundsGuard (ctx : LspDocContext) (lk : DocLinkSpan) : LspGotoResult :=
  match resolveDocLink ctx.scope lk with
  | .unresolved reason => .failed reason
  | .resolved sym tier =>
    .found sym.defFile sym.defSpan sym.defLineCol sym .docCommentLink (some tier)

/-- **Negative Control 8 (Necessity of Target Definition Bounds Guard)**:
    Dropping `isValidTargetDef` allows a stale symbol record whose `defSpan` exceeds
    `idx.fileLengthOf sym.defFile` to produce an out-of-bounds F12 jump. -/
theorem neg_ctrl_missing_def_bounds_guard_dangling_goto :
    ¬ (∀ (idx : DefIndex) ctx lk f sp lc sym orig tier,
        buggyGotoNoBoundsGuard ctx lk = .found f sp lc sym orig tier →
        sp.withinFile (idx.fileLengthOf f)) := by
  intro hall
  let staleSym := mkSym 55 "StaleFn" .fnItem 1 500 520 20 0 20 10 true "StaleFn()" "stale"
  let idx : DefIndex := { fileId := 0, fileLen := 100, sourceRefs := [], fileLengthOf := fun _ => 100 }
  let scope : ScopeEnv :=
    { currentModule := 10, itemParams := [], lexicalBlocks := [],
      moduleItems := [staleSym], explicitImports := [], globImports := [], preludeItems := [] }
  let ctx : LspDocContext :=
    { fileId := 0, fileLen := 100, lineTable := [{ lineStart := 0, lineLen := 99 }],
      docLinks := [], scope := scope }
  let lk := mkLink 4 13 0 4 13 "StaleFn" .itemDoc none
  have hwf := hall idx ctx lk 1 { start := 500, stop := 520 } { line := 20, colStart := 0, colEnd := 20 }
    staleSym .docCommentLink (some .moduleTier) rfl
  have hle : 520 ≤ 100 := hwf.2
  omega

/-! ============================================================================
    PART 9 — Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`)
    ============================================================================ -/

private def wParamX : SymDef :=
  mkSym 101 "x" .param 0 40 41 2 10 11 1 true "x: int" "function parameter x"

private def wInnerLocalX : SymDef :=
  mkSym 102 "x" .localBinding 0 60 61 3 4 5 1 true "let x: int" "inner lexical x"

private def wOuterLocalX : SymDef :=
  mkSym 103 "x" .localBinding 0 50 51 2 4 5 1 true "let x: int" "outer lexical x"

private def wModuleX : SymDef :=
  mkSym 104 "x" .constItem 0 10 11 0 6 7 1 true "const x: int" "module const x"

private def wExplicitImp : SymDef :=
  mkSym 105 "Widget" .typeItem 2 10 16 0 5 11 2 true "type Widget" "explicitly imported Widget"

private def wGlobA : SymDef :=
  mkSym 106 "Clash" .typeItem 3 10 15 0 5 10 3 true "type Clash (A)" "glob A"

private def wGlobB : SymDef :=
  mkSym 107 "Clash" .typeItem 4 10 15 0 5 10 4 true "type Clash (B)" "glob B"

private def wPrivImp : SymDef :=
  mkSym 108 "Secret" .fnItem 5 10 16 0 0 6 5 false "local Secret()" "private fn"

private def wScopeEnv : ScopeEnv :=
  { currentModule   := 1
    itemParams      := [{ ownerItemId := 500, params := [wParamX], typeParams := [] }]
    lexicalBlocks   := [[wInnerLocalX], [wOuterLocalX]]
    moduleItems     := [wModuleX]
    explicitImports := [wExplicitImp, wPrivImp]
    globImports     := [wGlobA, wGlobB]
    preludeItems    := [] }

private def wIdx : DefIndex :=
  { fileId       := 0
    fileLen      := 200
    sourceRefs   := []
    fileLengthOf := fun _ => 200 }

/-- Witness 1: `///` item doc `[x]` resolves to parameter `wParamX` at `.paramTier`,
    shadowing inner lexical, outer lexical, and module `x`. -/
theorem witness_param_shadows_lexical_and_module :
    resolveDocLink wScopeEnv (mkLink 4 7 0 4 7 "x" .itemDoc (some 500)) =
      .resolved wParamX .paramTier := rfl

/-- Witness 2: `//!` module doc `[x]` ignores `itemParams` and resolves to inner lexical
    or module scope (here inner lexical `wInnerLocalX` at `.lexicalTier 0`). -/
theorem witness_module_doc_excludes_params :
    resolveDocLink wScopeEnv (mkLink 4 7 0 4 7 "x" .moduleDoc (some 500)) =
      .resolved wInnerLocalX (.lexicalTier 0) := rfl

/-- Witness 3: Explicit import `[Widget]` resolves at `.explicitImportTier`. -/
theorem witness_explicit_import_resolves :
    resolveDocLink wScopeEnv (mkLink 10 18 0 10 18 "Widget" .itemDoc none) =
      .resolved wExplicitImp .explicitImportTier := rfl

/-- Witness 4: Ambiguous glob import `[Clash]` fails closed with `.ambiguousGlobImport`. -/
theorem witness_ambiguous_glob_fails_closed :
    resolveDocLink wScopeEnv (mkLink 20 27 0 20 27 "Clash" .itemDoc none) =
      .unresolved .ambiguousGlobImport := rfl

/-- Witness 5: Private cross-module import `[Secret]` fails closed with `.privateImportedSym`. -/
theorem witness_private_import_fails_closed :
    resolveDocLink wScopeEnv (mkLink 30 38 0 30 38 "Secret" .itemDoc none) =
      .unresolved .privateImportedSym := rfl

/-- Witness 6: Scanner suppresses `` `[Widget]` `` inside backticks and emits `[Widget]`
    outside backticks with exact byte and line/col spans. -/
theorem witness_scanner_suppresses_backticks_and_emits_exact_span :
    let toks : List DocToken :=
      [ .backtickToggle { start := 0, stop := 1 }
      , .bracketSym { start := 1, stop := 9 } { line := 0, colStart := 1, colEnd := 9 } (.ident "Widget")
      , .backtickToggle { start := 9, stop := 10 }
      , .plainText { start := 10, stop := 11 }
      , .bracketSym { start := 11, stop := 19 } { line := 0, colStart := 11, colEnd := 19 } (.ident "Widget") ]
    scanTokens (ScanState.init .itemDoc none) toks =
      [ mkLink 11 19 0 11 19 "Widget" .itemDoc none ] := rfl

/-- Witness 7: End-to-end sealed hover and F12 agree on `[Widget]` and both fail closed
    on `[Clash]` at exact cursor byte offsets. -/
theorem witness_end_to_end_hover_goto_and_fail_closed :
    let lkOk    := mkLink 11 19 0 11 19 "Widget" .itemDoc none
    let lkClash := mkLink 25 32 0 25 32 "Clash"  .itemDoc none
    let ctx : LspDocContext :=
      { fileId    := 0
        fileLen   := 200
        lineTable := [{ lineStart := 0, lineLen := 199 }]
        docLinks  := [lkOk, lkClash]
        scope     := wScopeEnv }
    lspDocGotoSealed wIdx ctx 0 14 =
      .found 2 { start := 10, stop := 16 } { line := 0, colStart := 5, colEnd := 11 }
        wExplicitImp .docCommentLink (some .explicitImportTier) ∧
    lspDocHoverSealed wIdx ctx 0 14 =
      .found { start := 11, stop := 19 } { line := 0, colStart := 11, colEnd := 19 }
        (formatHoverHeader wExplicitImp) wExplicitImp.docBody
        wExplicitImp .docCommentLink (some .explicitImportTier) ∧
    lspDocGotoSealed wIdx ctx 0 28 = .failed .ambiguousGlobImport ∧
    lspDocHoverSealed wIdx ctx 0 28 = .failed .ambiguousGlobImport := by
  dsimp only
  have hord : StrictlyOrderedLinks
      [mkLink 11 19 0 11 19 "Widget" .itemDoc none,
       mkLink 25 32 0 25 32 "Clash" .itemDoc none] := by
    simp [StrictlyOrderedLinks, StrictlyOrderedSpans, ByteSpan.wf, ByteSpan.precedes, mkLink]
  rw [lspDocGoto_sealed_equiv_unsealed hord, lspDocHover_sealed_equiv_unsealed hord,
      lspDocGoto_sealed_equiv_unsealed hord, lspDocHover_sealed_equiv_unsealed hord]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    PART 10 — Zero-Trust Kernel Foundation Audit (`#guard_msgs`)
    ============================================================================ -/

end ZedVerify.LspDocCommentHoverGotoSound

/-- info: 'ZedVerify.LspDocCommentHoverGotoSound.scanTokens_emits_strictly_ordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentHoverGotoSound.scanTokens_emits_strictly_ordered

/-- info: 'ZedVerify.LspDocCommentHoverGotoSound.scanTokens_span_accuracy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentHoverGotoSound.scanTokens_span_accuracy

/-- info: 'ZedVerify.LspDocCommentHoverGotoSound.bsearchLinkAtOffset_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentHoverGotoSound.bsearchLinkAtOffset_iff

/-- info: 'ZedVerify.LspDocCommentHoverGotoSound.resolveRel_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentHoverGotoSound.resolveRel_deterministic

/-- info: 'ZedVerify.LspDocCommentHoverGotoSound.reqStep_preserves_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentHoverGotoSound.reqStep_preserves_wf

/-- info: 'ZedVerify.LspDocCommentHoverGotoSound.reqStep_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentHoverGotoSound.reqStep_progress

/-- info: 'ZedVerify.LspDocCommentHoverGotoSound.lsp_doc_comment_hover_goto_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentHoverGotoSound.lsp_doc_comment_hover_goto_sound

/-- info: 'ZedVerify.LspDocCommentHoverGotoSound.neg_ctrl_missing_param_shadowing_breaks_determinism' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentHoverGotoSound.neg_ctrl_missing_param_shadowing_breaks_determinism

/-- info: 'ZedVerify.LspDocCommentHoverGotoSound.neg_ctrl_missing_glob_ambiguity_guard_order_dependent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentHoverGotoSound.neg_ctrl_missing_glob_ambiguity_guard_order_dependent

/-- info: 'ZedVerify.LspDocCommentHoverGotoSound.neg_ctrl_missing_def_bounds_guard_dangling_goto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspDocCommentHoverGotoSound.neg_ctrl_missing_def_bounds_guard_dangling_goto
