/-
  Wave 72 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/ZediReplSyntaxHighlightAutoIndentSound.lean

  Formalizes `zedi` REPL incremental ANSI syntax highlighting and smart 4-space
  auto-indent / electric-dedent / bracketed-paste preservation
  (`zed/selfhost/zedc_full/repl_highlight.zed`,
   `zed/selfhost/zedc_full/repl_highlight_lex.zed`,
   `zed/selfhost/zedc_full/repl_autoindent.zed`):

    1. ANSI SGR escape-sequence grammar (`HlStyle`, `hlStyleSgr`, `hlSgrReset`,
       `IsValidSgrSeq`) and structurally recursive byte-level `stripAnsiSgr` scanner.
    2. Contiguous lexical span partitions (`SpansPartition`), adjacent-style run
       coalescing (`coalesceRuns`), active cursor delimiter-pair highlight
       override (`effectiveSpanStyle`), `NO_COLOR` pass-through, and the main
       byte-for-byte round-trip identity theorem
       (`highlightReplLines_strip_byte_identity`) establishing terminal cursor
       and line-wrap geometry invariance (`highlightReplLine_wrap_geometry_invariant`).
    3. Stateful lexical delimiter scanner (`scanLineAux`) respecting `//` line
       comments, nested `/* ... */` block comments, and `"..."` strings with
       `\` escapes, with balance and comment/string isolation theorems.
    4. Smart 4-space auto-indent (`opSmartNewline` including `{|}` / `[|]` / `(|)`
       pair expansion), atomic electric dedent (`opInsertCharSmart`), 4-space
       tab-stop `Tab` / `Shift-Tab` / `Backspace` (`opTabSmart`, `opBacktab`,
       `opBackspaceSmart`), cursor bounds well-formedness (`EditorState.wf`),
       and bracketed-paste verbatim preservation (`bracketed_paste_verbatim_roundtrip`).
    5. Six fail-closed negative-control counterexample theorems proving each
       safety guard (`HasNoEsc`, SGR termination, `MAX_INDENT` clamp, `inPaste`
       guard, `inBlockOrStr` guard, and comment/string lexical isolation) cannot
       be weakened.
    6. Zero-trust kernel axiom audits via `#guard_msgs in #print axioms`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/ZediReplSyntaxHighlightAutoIndentSound.lean
-/

namespace ZedVerify.ZediReplSyntaxHighlightAutoIndentSound

/-! ## Section 1: ASCII / ANSI SGR Constants & Syntax Highlight Styles -/

/-- Raw UTF-8 / ASCII byte modeled as `Nat`. -/
abbrev Byte := Nat

def BYTE_NL     : Byte := 10   -- '\n'
def BYTE_ESC    : Byte := 27   -- '\x1b'
def BYTE_SPACE  : Byte := 32   -- ' '
def BYTE_QUOTE  : Byte := 34   -- '"'
def BYTE_LPAREN : Byte := 40   -- '('
def BYTE_RPAREN : Byte := 41   -- ')'
def BYTE_STAR   : Byte := 42   -- '*'
def BYTE_SLASH  : Byte := 47   -- '/'
def BYTE_D0     : Byte := 48   -- '0'
def BYTE_D9     : Byte := 57   -- '9'
def BYTE_SEMI   : Byte := 59   -- ';'
def BYTE_LBRACK : Byte := 91   -- '['
def BYTE_BSLASH : Byte := 92   -- '\\'
def BYTE_RBRACK : Byte := 93   -- ']'
def BYTE_LO_M   : Byte := 109  -- 'm'
def BYTE_LBRACE : Byte := 123  -- '{'
def BYTE_RBRACE : Byte := 125  -- '}'

/-- Canonical 4-space tab stop and maximum auto-indent clamp (matches `IK` in `repl_autoindent.zed`). -/
def TAB_STOP   : Nat := 4
def MAX_INDENT : Nat := 64

/-- Highlight token style category (matches `HlStyle` in `repl_highlight_lex.zed`). -/
inductive HlStyle where
  | hlPlain
  | hlComment
  | hlString
  | hlEscape
  | hlInterpDelim
  | hlAnnot
  | hlAtom
  | hlKeyword
  | hlType
  | hlNumber
  | hlDelimMatch
  deriving DecidableEq, Repr

/-- Byte predicate for ANSI SGR parameter bytes (`'0'..'9'` or `';'`). -/
def isSgrParamByte (b : Byte) : Bool :=
  (decide (BYTE_D0 ≤ b) && decide (b ≤ BYTE_D9)) || decide (b = BYTE_SEMI)

/-- Exact ANSI SGR opening escape sequence for each `HlStyle` (matches `hl_style_sgr`). -/
def hlStyleSgr : HlStyle → List Byte
  | .hlPlain       => []
  | .hlComment     => [BYTE_ESC, BYTE_LBRACK, 51, BYTE_SEMI, 57, 48, BYTE_LO_M] -- \x1b[3;90m
  | .hlString      => [BYTE_ESC, BYTE_LBRACK, 51, 50, BYTE_LO_M]                -- \x1b[32m
  | .hlEscape      => [BYTE_ESC, BYTE_LBRACK, 57, 51, BYTE_LO_M]                -- \x1b[93m
  | .hlInterpDelim => [BYTE_ESC, BYTE_LBRACK, 49, BYTE_SEMI, 51, 54, BYTE_LO_M] -- \x1b[1;36m
  | .hlAnnot       => [BYTE_ESC, BYTE_LBRACK, 49, BYTE_SEMI, 51, 53, BYTE_LO_M] -- \x1b[1;35m
  | .hlAtom        => [BYTE_ESC, BYTE_LBRACK, 49, BYTE_SEMI, 51, 51, BYTE_LO_M] -- \x1b[1;33m
  | .hlKeyword     => [BYTE_ESC, BYTE_LBRACK, 49, BYTE_SEMI, 51, 52, BYTE_LO_M] -- \x1b[1;34m
  | .hlType        => [BYTE_ESC, BYTE_LBRACK, 51, 54, BYTE_LO_M]                -- \x1b[36m
  | .hlNumber      => [BYTE_ESC, BYTE_LBRACK, 51, 53, BYTE_LO_M]                -- \x1b[35m
  | .hlDelimMatch  => [BYTE_ESC, BYTE_LBRACK, 49, BYTE_SEMI, 52, BYTE_LO_M]     -- \x1b[1;4m

/-- ANSI SGR reset sequence `\x1b[0m` (matches `hl_sgr_reset`). -/
def hlSgrReset : List Byte :=
  [BYTE_ESC, BYTE_LBRACK, BYTE_D0, BYTE_LO_M]

/-- Valid ANSI SGR sequence: `\x1b[` followed by parameter bytes (`0-9`, `;`) and terminating `'m'`. -/
def IsValidSgrSeq (seq : List Byte) : Prop :=
  ∃ params : List Byte,
    (∀ b ∈ params, isSgrParamByte b = true) ∧
    seq = BYTE_ESC :: BYTE_LBRACK :: (params ++ [BYTE_LO_M])

theorem hlSgrReset_valid : IsValidSgrSeq hlSgrReset :=
  ⟨[BYTE_D0], by intro b hb; simp at hb; subst hb; decide, rfl⟩

theorem hlStyleSgr_valid_when_nonplain (st : HlStyle) (hne : st ≠ .hlPlain) :
    IsValidSgrSeq (hlStyleSgr st) := by
  cases st with
  | hlPlain => exact False.elim (hne rfl)
  | hlComment =>
    exact ⟨[51, BYTE_SEMI, 57, 48], by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide, rfl⟩
  | hlString =>
    exact ⟨[51, 50], by intro b hb; simp at hb; rcases hb with rfl | rfl <;> decide, rfl⟩
  | hlEscape =>
    exact ⟨[57, 51], by intro b hb; simp at hb; rcases hb with rfl | rfl <;> decide, rfl⟩
  | hlInterpDelim =>
    exact ⟨[49, BYTE_SEMI, 51, 54], by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide, rfl⟩
  | hlAnnot =>
    exact ⟨[49, BYTE_SEMI, 51, 53], by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide, rfl⟩
  | hlAtom =>
    exact ⟨[49, BYTE_SEMI, 51, 51], by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide, rfl⟩
  | hlKeyword =>
    exact ⟨[49, BYTE_SEMI, 51, 52], by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide, rfl⟩
  | hlType =>
    exact ⟨[51, 54], by intro b hb; simp at hb; rcases hb with rfl | rfl <;> decide, rfl⟩
  | hlNumber =>
    exact ⟨[51, 53], by intro b hb; simp at hb; rcases hb with rfl | rfl <;> decide, rfl⟩
  | hlDelimMatch =>
    exact ⟨[49, BYTE_SEMI, 52], by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl <;> decide, rfl⟩

/-! ## Section 2: Structurally Recursive `stripAnsiSgr` Scanner & Exact Algebraic Laws -/

/-- State of the single-pass byte-level ANSI SGR stripper.
    - `normal`: outside any CSI sequence
    - `afterEsc`: just saw `\x1b`
    - `inParams pending`: inside `\x1b[` collecting parameter bytes in `pending` -/
inductive StripState where
  | normal
  | afterEsc
  | inParams (pending : List Byte)
  deriving DecidableEq, Repr

/-- Single-pass structurally recursive ANSI SGR stripper (exact model of `strip_ansi_sgr` in
    `repl_highlight.zed`). Drops well-formed `\x1b[...m` sequences and preserves every other
    byte verbatim, including incomplete or non-SGR CSI sequences. -/
def stripAnsiSgrLoop : StripState → List Byte → List Byte
  | .normal, [] => []
  | .afterEsc, [] => [BYTE_ESC]
  | .inParams pending, [] => pending
  | .normal, b :: rest =>
    if b = BYTE_ESC then stripAnsiSgrLoop .afterEsc rest
    else b :: stripAnsiSgrLoop .normal rest
  | .afterEsc, b :: rest =>
    if b = BYTE_LBRACK then stripAnsiSgrLoop (.inParams [BYTE_ESC, BYTE_LBRACK]) rest
    else if b = BYTE_ESC then BYTE_ESC :: stripAnsiSgrLoop .afterEsc rest
    else BYTE_ESC :: b :: stripAnsiSgrLoop .normal rest
  | .inParams pending, b :: rest =>
    if isSgrParamByte b then stripAnsiSgrLoop (.inParams (pending ++ [b])) rest
    else if b = BYTE_LO_M then stripAnsiSgrLoop .normal rest
    else if b = BYTE_ESC then pending ++ stripAnsiSgrLoop .afterEsc rest
    else pending ++ b :: stripAnsiSgrLoop .normal rest

/-- Top-level ANSI SGR stripper (`strip_ansi_sgr`). -/
def stripAnsiSgr (bs : List Byte) : List Byte :=
  stripAnsiSgrLoop .normal bs

/-- Predicate asserting a raw byte sequence contains no ESC (`0x1b`) control byte. -/
def HasNoEsc (bs : List Byte) : Prop :=
  ∀ b ∈ bs, b ≠ BYTE_ESC

/-- Decidable check for `HasNoEsc`. -/
def hasNoEsc (bs : List Byte) : Bool :=
  bs.all (fun b => decide (b ≠ BYTE_ESC))

theorem hasNoEsc_iff (bs : List Byte) : hasNoEsc bs = true ↔ HasNoEsc bs := by
  simp [hasNoEsc, HasNoEsc, List.all_eq_true]

theorem hasNoEsc_append {xs ys : List Byte} (hx : HasNoEsc xs) (hy : HasNoEsc ys) :
    HasNoEsc (xs ++ ys) := by
  intro b hb
  rcases List.mem_append.mp hb with h1 | h2
  · exact hx b h1
  · exact hy b h2

theorem hasNoEsc_take {xs : List Byte} (hx : HasNoEsc xs) (n : Nat) : HasNoEsc (xs.take n) :=
  fun b hb => hx b (List.mem_of_mem_take hb)

theorem hasNoEsc_drop {xs : List Byte} (hx : HasNoEsc xs) (n : Nat) : HasNoEsc (xs.drop n) :=
  fun b hb => hx b (List.mem_of_mem_drop hb)

/-- Stripping ANSI SGR from an ESC-free prefix followed by any suffix preserves the prefix verbatim. -/
theorem stripAnsiSgr_noEsc_append (raw rest : List Byte) (hraw : HasNoEsc raw) :
    stripAnsiSgr (raw ++ rest) = raw ++ stripAnsiSgr rest := by
  unfold stripAnsiSgr
  induction raw with
  | nil => simp
  | cons b bs ih =>
    have hb : b ≠ BYTE_ESC := hraw b (List.mem_cons_self ..)
    have hbs : HasNoEsc bs := fun x hx => hraw x (List.mem_cons_of_mem b hx)
    simp only [List.cons_append, stripAnsiSgrLoop, hb, ↓reduceIte]
    rw [ih hbs]

/-- Stripping ANSI SGR from any ESC-free raw line is the identity function. -/
theorem stripAnsiSgr_noEsc (raw : List Byte) (hraw : HasNoEsc raw) :
    stripAnsiSgr raw = raw := by
  have h := stripAnsiSgr_noEsc_append raw [] hraw
  simp [stripAnsiSgr, stripAnsiSgrLoop] at h
  exact h

theorem stripAnsiSgrLoop_inParams_params_m (pending params rest : List Byte)
    (hp : ∀ b ∈ params, isSgrParamByte b = true) :
    stripAnsiSgrLoop (.inParams pending) (params ++ BYTE_LO_M :: rest) =
      stripAnsiSgrLoop .normal rest := by
  induction params generalizing pending with
  | nil =>
    simp [stripAnsiSgrLoop, isSgrParamByte, BYTE_LO_M, BYTE_D0, BYTE_D9, BYTE_SEMI]
  | cons b bs ih =>
    have hb : isSgrParamByte b = true := hp b (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, isSgrParamByte x = true := fun x hx => hp x (List.mem_cons_of_mem b hx)
    simp only [List.cons_append, stripAnsiSgrLoop, hb, ↓reduceIte]
    exact ih (pending ++ [b]) hbs

/-- Any valid ANSI SGR sequence prefix is completely eliminated by `stripAnsiSgr`. -/
theorem stripAnsiSgr_validSgr_append (sgr rest : List Byte) (hvalid : IsValidSgrSeq sgr) :
    stripAnsiSgr (sgr ++ rest) = stripAnsiSgr rest := by
  rcases hvalid with ⟨params, hparams, rfl⟩
  unfold stripAnsiSgr
  have happ : (BYTE_ESC :: BYTE_LBRACK :: (params ++ [BYTE_LO_M])) ++ rest =
      BYTE_ESC :: BYTE_LBRACK :: (params ++ BYTE_LO_M :: rest) := by
    simp [List.append_assoc]
  rw [happ]
  simp only [stripAnsiSgrLoop, ↓reduceIte]
  exact stripAnsiSgrLoop_inParams_params_m [BYTE_ESC, BYTE_LBRACK] params rest hparams

/-- Wrap a raw segment with ANSI SGR opening and reset sequences (no-op for `hlPlain`). -/
def wrapSgr (st : HlStyle) (seg : List Byte) : List Byte :=
  match st with
  | .hlPlain => seg
  | _ => hlStyleSgr st ++ seg ++ hlSgrReset

/-- Wrapping an ESC-free segment in any `HlStyle` is a strict right-inverse of `stripAnsiSgr`. -/
theorem stripAnsiSgr_wrapSgr_append (st : HlStyle) (seg rest : List Byte) (hseg : HasNoEsc seg) :
    stripAnsiSgr (wrapSgr st seg ++ rest) = seg ++ stripAnsiSgr rest := by
  cases st with
  | hlPlain =>
    simp only [wrapSgr]
    exact stripAnsiSgr_noEsc_append seg rest hseg
  | hlComment | hlString | hlEscape | hlInterpDelim | hlAnnot | hlAtom | hlKeyword | hlType | hlNumber | hlDelimMatch =>
    simp only [wrapSgr, List.append_assoc]
    rw [stripAnsiSgr_validSgr_append _ _ (hlStyleSgr_valid_when_nonplain _ (by decide))]
    rw [stripAnsiSgr_noEsc_append seg _ hseg]
    rw [stripAnsiSgr_validSgr_append _ _ hlSgrReset_valid]

/-! ## Section 3: Incremental Line Highlighter, Span Coalescing & Geometry Invariance -/

/-- A lexical byte span `[lo, hi)` within a single line plus its flat buffer offset. -/
structure HlSpan where
  lo        : Nat
  hi        : Nat
  style     : HlStyle
  flatStart : Nat
  deriving DecidableEq, Repr

/-- Checked slice `[lo, hi)` of a byte list (returns `[]` if `hi ≤ lo`, matching `safe_sub`). -/
def safeSlice (line : List Byte) (lo hi : Nat) : List Byte :=
  if hi ≤ lo then [] else (line.drop lo).take (hi - lo)

theorem safeSlice_hasNoEsc {line : List Byte} (h : HasNoEsc line) (lo hi : Nat) :
    HasNoEsc (safeSlice line lo hi) := by
  unfold safeSlice
  split
  · intro b hb; cases hb
  · exact hasNoEsc_take (hasNoEsc_drop h lo) (hi - lo)

theorem safeSlice_concat (line : List Byte) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ line.length) :
    safeSlice line a b ++ safeSlice line b c = safeSlice line a c := by
  unfold safeSlice
  by_cases h1 : b ≤ a
  · have heq : a = b := Nat.le_antisymm hab h1
    subst heq
    simp
  · by_cases h2 : c ≤ b
    · have heq : b = c := Nat.le_antisymm hbc h2
      subst heq
      simp [h1]
    · have h3 : ¬ c ≤ a := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      have hd : line.drop b = (line.drop a).drop (b - a) := by
        rw [List.drop_drop]
        congr 1
        omega
      rw [hd]
      have htake : ((line.drop a).take (b - a)) ++ (((line.drop a).drop (b - a)).take (c - b)) =
          (line.drop a).take ((b - a) + (c - b)) := by
        have hsum : (line.drop a).take ((b - a) + (c - b)) =
            (line.drop a).take (b - a) ++ ((line.drop a).drop (b - a)).take (c - b) :=
          List.take_add
        exact hsum.symm
      rw [htake]
      congr 1
      omega

theorem safeSlice_full (line : List Byte) :
    safeSlice line 0 line.length = line := by
  unfold safeSlice
  by_cases h : line.length ≤ 0
  · have hnil : line = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp
  · simp [h]

/-- Effective span style after applying active cursor delimiter-pair highlight override
    (matches `effective_span_style` in `repl_highlight.zed`). -/
def effectiveSpanStyle (sp : HlSpan) (matchA matchB : Option Nat) : HlStyle :=
  if sp.hi - sp.lo == 1 && (matchA == some sp.flatStart || matchB == some sp.flatStart) then
    .hlDelimMatch
  else
    sp.style

/-- A coalesced style run covering `[lo, hi)` with a single `HlStyle`. -/
structure StyleRun where
  lo    : Nat
  hi    : Nat
  style : HlStyle
  deriving DecidableEq, Repr

/-- Convert spans to runs with effective styles, coalescing adjacent contiguous spans that share
    the same effective `HlStyle` (exact model of `render_highlighted_line`'s coalescing loop). -/
def coalesceRunsAux (cur : StyleRun) (rest : List HlSpan) (matchA matchB : Option Nat) :
    List StyleRun :=
  match rest with
  | [] => [cur]
  | sp :: sps =>
    let eff := effectiveSpanStyle sp matchA matchB
    if sp.lo == cur.hi && eff == cur.style then
      coalesceRunsAux { cur with hi := sp.hi } sps matchA matchB
    else
      cur :: coalesceRunsAux { lo := sp.lo, hi := sp.hi, style := eff } sps matchA matchB

def coalesceRuns (spans : List HlSpan) (matchA matchB : Option Nat) : List StyleRun :=
  match spans with
  | [] => []
  | sp :: sps =>
    coalesceRunsAux { lo := sp.lo, hi := sp.hi, style := effectiveSpanStyle sp matchA matchB }
      sps matchA matchB

/-- Render a list of coalesced runs into ANSI-highlighted bytes. -/
def renderRuns (line : List Byte) : List StyleRun → List Byte
  | [] => []
  | r :: rs => wrapSgr r.style (safeSlice line r.lo r.hi) ++ renderRuns line rs

/-- Render a single highlighted line (matches `render_highlighted_line` in `repl_highlight.zed`). -/
def renderHighlightedLine (line : List Byte) (spans : List HlSpan)
    (matchA matchB : Option Nat) : List Byte :=
  if line.isEmpty || spans.isEmpty then line
  else renderRuns line (coalesceRuns spans matchA matchB)

/-- Concatenate the raw byte slices of a run list. -/
def rawRunsBytes (line : List Byte) : List StyleRun → List Byte
  | [] => []
  | r :: rs => safeSlice line r.lo r.hi ++ rawRunsBytes line rs

/-- Predicate stating that a span list contiguously covers `[pos, totalLen)` with `lo ≤ hi`. -/
def SpansCoverFrom (totalLen : Nat) : Nat → List HlSpan → Prop
  | pos, [] => pos = totalLen
  | pos, sp :: sps => sp.lo = pos ∧ pos ≤ sp.hi ∧ sp.hi ≤ totalLen ∧ SpansCoverFrom totalLen sp.hi sps

/-- Predicate stating that `spans` is a valid contiguous partition of `[0, line.length)`. -/
def SpansPartition (line : List Byte) (spans : List HlSpan) : Prop :=
  SpansCoverFrom line.length 0 spans

theorem stripAnsiSgr_renderRuns (line : List Byte) (runs : List StyleRun) (hline : HasNoEsc line) :
    stripAnsiSgr (renderRuns line runs) = rawRunsBytes line runs := by
  induction runs with
  | nil => simp [renderRuns, rawRunsBytes, stripAnsiSgr, stripAnsiSgrLoop]
  | cons r rs ih =>
    simp only [renderRuns, rawRunsBytes]
    rw [stripAnsiSgr_wrapSgr_append r.style _ _ (safeSlice_hasNoEsc hline r.lo r.hi)]
    rw [ih]

theorem rawRunsBytes_coalesceRunsAux (line : List Byte) (cur : StyleRun) (sps : List HlSpan)
    (matchA matchB : Option Nat)
    (hcurLo : cur.lo ≤ cur.hi) (hcurHi : cur.hi ≤ line.length)
    (hcov : SpansCoverFrom line.length cur.hi sps) :
    rawRunsBytes line (coalesceRunsAux cur sps matchA matchB) =
      safeSlice line cur.lo line.length := by
  induction sps generalizing cur with
  | nil =>
    simp only [SpansCoverFrom] at hcov
    simp [coalesceRunsAux, rawRunsBytes, hcov]
  | cons sp rest ih =>
    rcases hcov with ⟨hspLo, hspLe, hspHi, hrest⟩
    simp only [coalesceRunsAux]
    split
    · have hcur' : cur.lo ≤ sp.hi := by omega
      exact ih { cur with hi := sp.hi } hcur' hspHi hrest
    · simp only [rawRunsBytes]
      have hspLoLe : sp.lo ≤ sp.hi := by omega
      have htail := ih { lo := sp.lo, hi := sp.hi, style := effectiveSpanStyle sp matchA matchB }
        hspLoLe hspHi hrest
      rw [htail, hspLo]
      exact safeSlice_concat line hcurLo (by omega) (Nat.le_refl line.length)

theorem rawRunsBytes_coalesceRuns (line : List Byte) (spans : List HlSpan)
    (matchA matchB : Option Nat) (hpart : SpansPartition line spans) (hne : spans ≠ []) :
    rawRunsBytes line (coalesceRuns spans matchA matchB) = line := by
  cases spans with
  | nil => exact False.elim (hne rfl)
  | cons sp sps =>
    rcases hpart with ⟨hlo, hle, hhi, hrest⟩
    simp only [coalesceRuns]
    have hspLoLe : sp.lo ≤ sp.hi := by omega
    have h := rawRunsBytes_coalesceRunsAux line
      { lo := sp.lo, hi := sp.hi, style := effectiveSpanStyle sp matchA matchB }
      sps matchA matchB hspLoLe hhi hrest
    rw [h, hlo, safeSlice_full]

/-- Single-Line Highlight Round-Trip Identity: for any ESC-free line with a valid contiguous
    span partition and ANY active delimiter-pair highlight `(matchA, matchB)`, stripping ANSI SGR
    sequences recovers the raw line byte-for-byte. -/
theorem renderHighlightedLine_strip_identity (line : List Byte) (spans : List HlSpan)
    (matchA matchB : Option Nat) (hline : HasNoEsc line) (hpart : SpansPartition line spans) :
    stripAnsiSgr (renderHighlightedLine line spans matchA matchB) = line := by
  unfold renderHighlightedLine
  by_cases hempty : line.isEmpty || spans.isEmpty
  · simp only [hempty, ↓reduceIte]
    exact stripAnsiSgr_noEsc line hline
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    have hne : spans ≠ [] := by
      intro hnil
      subst hnil
      simp at hempty
    rw [stripAnsiSgr_renderRuns line _ hline]
    exact rawRunsBytes_coalesceRuns line spans matchA matchB hpart hne

/-- Multi-line REPL highlighter (matches `highlight_repl_lines` in `repl_highlight.zed`). -/
def highlightReplLines (lines : List (List Byte)) (spansPerLine : List (List HlSpan))
    (matchA matchB : Option Nat) (colorEnabled : Bool) : List (List Byte) :=
  if !colorEnabled then lines
  else List.zipWith (fun ln sps => renderHighlightedLine ln sps matchA matchB) lines spansPerLine

/-- `NO_COLOR` Invariant: when `colorEnabled = false`, `highlightReplLines` returns the raw
    lines verbatim with zero ANSI escape sequences injected. -/
theorem highlightReplLines_noColor_identity (lines : List (List Byte))
    (spansPerLine : List (List HlSpan)) (matchA matchB : Option Nat) :
    highlightReplLines lines spansPerLine matchA matchB false = lines := rfl

/-- Multi-Line Byte-for-Byte Highlight Soundness: across an entire multi-line REPL buffer,
    stripping ANSI SGR from every highlighted line recovers the exact raw line byte-for-byte,
    regardless of `colorEnabled` or active cursor delimiter-pair highlights. -/
theorem highlightReplLines_strip_byte_identity
    (lines : List (List Byte)) (spansPerLine : List (List HlSpan))
    (matchA matchB : Option Nat) (colorEnabled : Bool)
    (hlen : lines.length = spansPerLine.length)
    (hnoEsc : ∀ i (hi : i < lines.length), HasNoEsc lines[i])
    (hpart : ∀ i (hi : i < lines.length) (hsi : i < spansPerLine.length),
      SpansPartition lines[i] spansPerLine[i]) :
    (highlightReplLines lines spansPerLine matchA matchB colorEnabled).map stripAnsiSgr = lines := by
  cases colorEnabled with
  | false =>
    simp only [highlightReplLines, Bool.not_false, ↓reduceIte]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map]
      exact stripAnsiSgr_noEsc lines[i] (hnoEsc i h2)
  | true =>
    simp only [highlightReplLines, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      have hsi : i < spansPerLine.length := by omega
      simp only [List.getElem_map, List.getElem_zipWith]
      exact renderHighlightedLine_strip_identity lines[i] spansPerLine[i] matchA matchB
        (hnoEsc i h2) (hpart i h2 hsi)

/-- Terminal wrap geometry `(wrappedRows, finalCol)` for a visible byte width on a terminal
    of width `termCols > 0`. -/
def terminalWrapGeometry (visibleLen termCols : Nat) : Nat × Nat :=
  (visibleLen / termCols, visibleLen % termCols)

/-- Terminal Cursor & Wrap Geometry Invariance: highlighting a line (with any style or active
    delimiter-pair match) leaves its stripped visible length and terminal wrap geometry
    identical to the raw line. -/
theorem highlightReplLine_wrap_geometry_invariant
    (line : List Byte) (spans : List HlSpan) (matchA matchB : Option Nat) (termCols : Nat)
    (hline : HasNoEsc line) (hpart : SpansPartition line spans) :
    let hl := renderHighlightedLine line spans matchA matchB
    (stripAnsiSgr hl).length = line.length ∧
    terminalWrapGeometry (stripAnsiSgr hl).length termCols =
      terminalWrapGeometry line.length termCols := by
  have hid := renderHighlightedLine_strip_identity line spans matchA matchB hline hpart
  simp [hid]

/-! ## Section 4: Stateful Lexical Delimiter Scanner for Auto-Indent -/

/-- Code delimiter categories tracked by the auto-indent stack. -/
inductive DelimKind where
  | dkParen
  | dkBrack
  | dkBrace
  deriving DecidableEq, Repr

/-- Open delimiter frame recorded on the indentation stack (matches `AiOpen`). -/
structure AiOpen where
  kind       : DelimKind
  lineIdx    : Nat
  lineIndent : Nat
  bytePos    : Nat
  deriving DecidableEq, Repr

/-- Result of lexically scanning lines up to cursor (matches `AiScanRes`). -/
structure AiScanRes where
  stack         : List AiOpen
  inBlockOrStr  : Bool
  inLineComment : Bool
  deriving DecidableEq, Repr

/-- Line-level lexical scan state (comment depth, string flag, delimiter stack, line comment). -/
structure LexScanState where
  commentDepth  : Nat
  inString      : Bool
  stack         : List AiOpen
  inLineComment : Bool
  deriving DecidableEq, Repr

def popIfKind (stk : List AiOpen) (k : DelimKind) : List AiOpen :=
  match stk with
  | top :: rest => if top.kind == k then rest else stk
  | [] => []

/-- Structurally recursive scanner updating lexical comment/string/delimiter state across a line
    prefix, ignoring delimiters inside `//`, nested `/* ... */`, and `"..."` with `\` escapes. -/
def scanLineAux (rowIdx rowLead : Nat) : Nat → LexScanState → List Byte → LexScanState
  | _, st, [] => st
  | pos, st, b :: rest =>
    if st.inLineComment then
      st
    else if st.commentDepth > 0 then
      match rest with
      | b2 :: tail =>
        if b = BYTE_SLASH ∧ b2 = BYTE_STAR then
          scanLineAux rowIdx rowLead (pos + 2) { st with commentDepth := st.commentDepth + 1 } tail
        else if b = BYTE_STAR ∧ b2 = BYTE_SLASH then
          scanLineAux rowIdx rowLead (pos + 2) { st with commentDepth := st.commentDepth - 1 } tail
        else
          scanLineAux rowIdx rowLead (pos + 1) st (b2 :: tail)
      | [] => st
    else if st.inString then
      if b = BYTE_BSLASH then
        match rest with
        | _ :: tail => scanLineAux rowIdx rowLead (pos + 2) st tail
        | [] => st
      else if b = BYTE_QUOTE then
        scanLineAux rowIdx rowLead (pos + 1) { st with inString := false } rest
      else
        scanLineAux rowIdx rowLead (pos + 1) st rest
    else
      match rest with
      | b2 :: tail =>
        if b = BYTE_SLASH ∧ b2 = BYTE_SLASH then
          { st with inLineComment := true }
        else if b = BYTE_SLASH ∧ b2 = BYTE_STAR then
          scanLineAux rowIdx rowLead (pos + 2) { st with commentDepth := 1 } tail
        else if b = BYTE_QUOTE then
          scanLineAux rowIdx rowLead (pos + 1) { st with inString := true } (b2 :: tail)
        else if b = BYTE_LPAREN then
          scanLineAux rowIdx rowLead (pos + 1)
            { st with stack := ⟨.dkParen, rowIdx, rowLead, pos⟩ :: st.stack } (b2 :: tail)
        else if b = BYTE_LBRACK then
          scanLineAux rowIdx rowLead (pos + 1)
            { st with stack := ⟨.dkBrack, rowIdx, rowLead, pos⟩ :: st.stack } (b2 :: tail)
        else if b = BYTE_LBRACE then
          scanLineAux rowIdx rowLead (pos + 1)
            { st with stack := ⟨.dkBrace, rowIdx, rowLead, pos⟩ :: st.stack } (b2 :: tail)
        else if b = BYTE_RPAREN then
          scanLineAux rowIdx rowLead (pos + 1)
            { st with stack := popIfKind st.stack .dkParen } (b2 :: tail)
        else if b = BYTE_RBRACK then
          scanLineAux rowIdx rowLead (pos + 1)
            { st with stack := popIfKind st.stack .dkBrack } (b2 :: tail)
        else if b = BYTE_RBRACE then
          scanLineAux rowIdx rowLead (pos + 1)
            { st with stack := popIfKind st.stack .dkBrace } (b2 :: tail)
        else
          scanLineAux rowIdx rowLead (pos + 1) st (b2 :: tail)
      | [] =>
        if b = BYTE_QUOTE then { st with inString := true }
        else if b = BYTE_LPAREN then { st with stack := ⟨.dkParen, rowIdx, rowLead, pos⟩ :: st.stack }
        else if b = BYTE_LBRACK then { st with stack := ⟨.dkBrack, rowIdx, rowLead, pos⟩ :: st.stack }
        else if b = BYTE_LBRACE then { st with stack := ⟨.dkBrace, rowIdx, rowLead, pos⟩ :: st.stack }
        else if b = BYTE_RPAREN then { st with stack := popIfKind st.stack .dkParen }
        else if b = BYTE_RBRACK then { st with stack := popIfKind st.stack .dkBrack }
        else if b = BYTE_RBRACE then { st with stack := popIfKind st.stack .dkBrace }
        else st

/-- Line-comment isolation: once in a `//` line comment, any trailing bytes (including `{`, `(`, `[`)
    never mutate the delimiter stack. -/
theorem scanLineAux_lineComment_preserves_stack (rowIdx rowLead pos : Nat)
    (st : LexScanState) (bs : List Byte) (hcom : st.inLineComment = true) :
    (scanLineAux rowIdx rowLead pos st bs).stack = st.stack := by
  cases bs with
  | nil => rfl
  | cons b rest => unfold scanLineAux; simp [hcom]

/-- Block-comment isolation: inside a `/* ... */` block comment (`commentDepth > 0`) containing
    no `*`, delimiters never mutate the delimiter stack. -/
theorem scanLineAux_blockComment_noStar_preserves_stack (rowIdx rowLead : Nat)
    (bs : List Byte) :
    ∀ pos (st : LexScanState),
      st.inLineComment = false →
      st.commentDepth > 0 →
      (∀ b ∈ bs, b ≠ BYTE_STAR) →
      (scanLineAux rowIdx rowLead pos st bs).stack = st.stack := by
  induction bs with
  | nil =>
    intro pos st _ _ _
    rfl
  | cons b rest ih =>
    intro pos st hlc hcd hns
    cases rest with
    | nil =>
      simp [scanLineAux, hlc, hcd]
    | cons b2 tail =>
      have hb1 : b ≠ BYTE_STAR := hns b (List.mem_cons_self ..)
      have hb2 : b2 ≠ BYTE_STAR := hns b2 (List.mem_cons_of_mem b (List.mem_cons_self ..))
      have hrest : ∀ x ∈ (b2 :: tail), x ≠ BYTE_STAR := fun x hx => hns x (List.mem_cons_of_mem b hx)
      have hcond1 : ¬ (b = BYTE_SLASH ∧ b2 = BYTE_STAR) := fun h => hb2 h.2
      have hcond2 : ¬ (b = BYTE_STAR ∧ b2 = BYTE_SLASH) := fun h => hb1 h.1
      simp only [scanLineAux, hlc, Bool.false_eq_true, ↓reduceIte, hcd, hcond1, hcond2]
      exact ih (pos + 1) st hlc hcd hrest

/-- String-literal isolation: inside a `"..."` string containing no `"` or `\`,
    delimiters never mutate the delimiter stack. -/
theorem scanLineAux_string_noQuoteBslash_preserves_stack (rowIdx rowLead : Nat)
    (bs : List Byte) :
    ∀ pos (st : LexScanState),
      st.inLineComment = false →
      st.commentDepth = 0 →
      st.inString = true →
      (∀ b ∈ bs, b ≠ BYTE_QUOTE ∧ b ≠ BYTE_BSLASH) →
      (scanLineAux rowIdx rowLead pos st bs).stack = st.stack := by
  induction bs with
  | nil =>
    intro pos st _ _ _ _
    rfl
  | cons b rest ih =>
    intro pos st hlc hcd hstr hclean
    have ⟨hq, hbs⟩ := hclean b (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x ≠ BYTE_QUOTE ∧ x ≠ BYTE_BSLASH :=
      fun x hx => hclean x (List.mem_cons_of_mem b hx)
    unfold scanLineAux
    simp only [hlc, Bool.false_eq_true, ↓reduceIte, hcd, Nat.lt_irrefl, hstr, hbs, hq]
    exact ih (pos + 1) st hlc hcd hstr hrest

/-- Balanced pair cancellation: scanning `"{}"`, `"[]"`, or `"()"` in normal code mode leaves the
    delimiter stack unchanged. -/
theorem scanLineAux_balanced_pairs (rowIdx rowLead pos : Nat) (st : LexScanState)
    (hlc : st.inLineComment = false) (hcd : st.commentDepth = 0) (hstr : st.inString = false) :
    (scanLineAux rowIdx rowLead pos st [BYTE_LBRACE, BYTE_RBRACE]).stack = st.stack ∧
    (scanLineAux rowIdx rowLead pos st [BYTE_LBRACK, BYTE_RBRACK]).stack = st.stack ∧
    (scanLineAux rowIdx rowLead pos st [BYTE_LPAREN, BYTE_RPAREN]).stack = st.stack := by
  refine ⟨?_, ?_, ?_⟩
  · simp [scanLineAux, hlc, hcd, hstr, popIfKind, BYTE_LBRACE, BYTE_RBRACE,
          BYTE_SLASH, BYTE_STAR, BYTE_QUOTE, BYTE_LPAREN, BYTE_LBRACK, BYTE_RPAREN, BYTE_RBRACK]
  · simp [scanLineAux, hlc, hcd, hstr, popIfKind, BYTE_LBRACE,
          BYTE_SLASH, BYTE_STAR, BYTE_QUOTE, BYTE_LPAREN, BYTE_LBRACK, BYTE_RPAREN, BYTE_RBRACK]
  · simp [scanLineAux, hlc, hcd, hstr, popIfKind, BYTE_LBRACE,
          BYTE_SLASH, BYTE_STAR, BYTE_QUOTE, BYTE_LPAREN, BYTE_LBRACK, BYTE_RPAREN]

/-! ## Section 5: 4-Space Auto-Indent, Electric Dedent & Tab-Stop Operations -/

/-- Count leading ASCII space (`' '`) bytes in a line (matches `ai_leading_spaces`). -/
def leadingSpaces : List Byte → Nat
  | [] => 0
  | b :: bs => if b = BYTE_SPACE then 1 + leadingSpaces bs else 0

/-- Strip leading ASCII spaces from a line (matches `strip_lead_spaces`). -/
def stripLeadSpaces (line : List Byte) : List Byte :=
  line.drop (leadingSpaces line)

/-- Return `true` iff every byte in `line[0..col)` is an ASCII space (matches `ai_only_spaces_before`). -/
def onlySpacesBefore (line : List Byte) (col : Nat) : Bool :=
  (line.take col).all (fun b => decide (b = BYTE_SPACE))

/-- Create `min n MAX_INDENT` ASCII space bytes (matches `ai_make_spaces`). -/
def makeSpaces (n : Nat) : List Byte :=
  List.replicate (min n MAX_INDENT) BYTE_SPACE

theorem makeSpaces_length (n : Nat) : (makeSpaces n).length = min n MAX_INDENT := by
  simp [makeSpaces]

theorem makeSpaces_length_le_max (n : Nat) : (makeSpaces n).length ≤ MAX_INDENT := by
  rw [makeSpaces_length]
  exact Nat.min_le_right n MAX_INDENT

theorem makeSpaces_all_spaces (n : Nat) : ∀ b ∈ makeSpaces n, b = BYTE_SPACE := by
  intro b hb
  simp [makeSpaces] at hb
  exact hb.2

theorem leadingSpaces_replicate (n : Nat) :
    leadingSpaces (List.replicate n BYTE_SPACE) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, leadingSpaces, ih]
    omega

theorem leadingSpaces_makeSpaces (n : Nat) :
    leadingSpaces (makeSpaces n) = min n MAX_INDENT :=
  leadingSpaces_replicate (min n MAX_INDENT)

theorem leadingSpaces_le_length (line : List Byte) :
    leadingSpaces line ≤ line.length := by
  induction line with
  | nil => simp [leadingSpaces]
  | cons b bs ih =>
    simp only [leadingSpaces, List.length_cons]
    split <;> omega

/-- Multi-line REPL editor state tracking bracketed-paste mode (matches `ReplEditor`). -/
structure EditorState where
  lines   : List (List Byte)
  row     : Nat
  col     : Nat
  inPaste : Bool
  deriving DecidableEq, Repr

/-- Core cursor and buffer bounds invariant. -/
def EditorState.wf (ed : EditorState) : Prop :=
  ed.lines.length > 0 ∧
  ed.row < ed.lines.length ∧
  ed.col ≤ (ed.lines.getD ed.row []).length

/-- Replace element at index `idx` in `xs` with `v`. -/
def replaceAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: replaceAt xs n v

theorem replaceAt_length {α : Type} (xs : List α) (idx : Nat) (v : α) :
    (replaceAt xs idx v).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x rest ih =>
    cases idx with
    | zero => rfl
    | succ k => simp [replaceAt, ih]

theorem replaceAt_getD_same {α : Type} (xs : List α) (idx : Nat) (v d : α)
    (hlt : idx < xs.length) :
    (replaceAt xs idx v).getD idx d = v := by
  induction xs generalizing idx with
  | nil => simp at hlt
  | cons x rest ih =>
    cases idx with
    | zero => simp [replaceAt]
    | succ k =>
      simp only [replaceAt, List.getD_cons_succ]
      exact ih k (by simp at hlt; omega)

/-- Replace element at index `idx` with a list of replacement elements (`rep`). -/
def spliceAt {α : Type} : List α → Nat → List α → List α
  | [], _, _ => []
  | _ :: xs, 0, rep => rep ++ xs
  | x :: xs, n + 1, rep => x :: spliceAt xs n rep

theorem spliceAt_length {α : Type} (xs : List α) (idx : Nat) (rep : List α)
    (hlt : idx < xs.length) :
    (spliceAt xs idx rep).length = xs.length - 1 + rep.length := by
  induction xs generalizing idx with
  | nil => simp at hlt
  | cons x rest ih =>
    cases idx with
    | zero => simp [spliceAt]; omega
    | succ k =>
      have hk : k < rest.length := by simp at hlt; omega
      simp [spliceAt, ih k hk]
      omega

theorem spliceAt_getD_offset {α : Type} (xs : List α) (idx off : Nat) (rep : List α) (d : α)
    (hlt : idx < xs.length) (hoff : off < rep.length) :
    (spliceAt xs idx rep).getD (idx + off) d = rep.getD off d := by
  induction xs generalizing idx with
  | nil => simp at hlt
  | cons x rest ih =>
    cases idx with
    | zero =>
      simp only [spliceAt, Nat.zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hoff]
    | succ k =>
      have hk : k < rest.length := by simp at hlt; omega
      have hsucc : k + 1 + off = (k + off) + 1 := by omega
      rw [hsucc]
      simp only [spliceAt, List.getD_cons_succ]
      exact ih k hk

/-- Closing delimiter classification (matches `close_delim_kind`). -/
def closeDelimKind (b : Byte) : Option DelimKind :=
  if b = BYTE_RPAREN then some .dkParen
  else if b = BYTE_RBRACK then some .dkBrack
  else if b = BYTE_RBRACE then some .dkBrace
  else none

/-- Check whether `left` ends with `op` (ignoring trailing spaces) and `right` begins with
    its matching closer after optional leading spaces (matches `is_split_delim_pair`). -/
def isSplitDelimPair (left right : List Byte) (op : AiOpen) : Bool :=
  let rTrim := stripLeadSpaces right
  match rTrim with
  | [] => false
  | rb :: _ =>
    let trimmedLeftLen := left.length - leadingSpaces left.reverse
    decide (trimmedLeftLen > 0) &&
    decide (trimmedLeftLen - 1 = op.bytePos) &&
    (closeDelimKind rb == some op.kind)

/-- Raw newline: splits `lines[row]` at `col` with zero auto-indent (used in bracketed paste). -/
def opRawNewline (ed : EditorState) : EditorState :=
  let line := ed.lines.getD ed.row []
  let left := line.take ed.col
  let right := line.drop ed.col
  { ed with
    lines := spliceAt ed.lines ed.row [left, right]
    row := ed.row + 1
    col := 0 }

theorem opRawNewline_wf {ed : EditorState} (hwf : ed.wf) :
    (opRawNewline ed).wf := by
  rcases hwf with ⟨hne, hrow, _⟩
  unfold opRawNewline EditorState.wf
  dsimp only
  have hlen := spliceAt_length ed.lines ed.row
    [(ed.lines.getD ed.row []).take ed.col, (ed.lines.getD ed.row []).drop ed.col] hrow
  refine ⟨by rw [hlen]; simp, by rw [hlen]; simp; omega, Nat.zero_le _⟩

/-- Smart newline with canonical 4-space auto-indent and `{|}` / `[|]` / `(|)` pair expansion
    (matches `ed_op_smart_newline`, with `inPaste` guard dispatching to `opRawNewline`). -/
def opSmartNewline (ed : EditorState) (scan : AiScanRes) : EditorState :=
  if ed.inPaste then
    opRawNewline ed
  else
    let line := ed.lines.getD ed.row []
    let left := line.take ed.col
    let right := line.drop ed.col
    let curLead := leadingSpaces left
    match scan.stack with
    | top :: _ =>
      if !scan.inBlockOrStr && !scan.inLineComment && top.lineIdx == ed.row &&
          isSplitDelimPair left right top then
        let innerInd := makeSpaces (top.lineIndent + TAB_STOP)
        let closeLn := makeSpaces top.lineIndent ++ stripLeadSpaces right
        { ed with
          lines := spliceAt ed.lines ed.row [left, innerInd, closeLn]
          row := ed.row + 1
          col := innerInd.length }
      else
        let target :=
          if !scan.inBlockOrStr && top.lineIdx == ed.row then top.lineIndent + TAB_STOP
          else curLead
        let ind := makeSpaces target
        { ed with
          lines := spliceAt ed.lines ed.row [left, ind ++ right]
          row := ed.row + 1
          col := ind.length }
    | [] =>
      let ind := makeSpaces curLead
      { ed with
        lines := spliceAt ed.lines ed.row [left, ind ++ right]
        row := ed.row + 1
        col := ind.length }

private theorem splice2_wf (ed : EditorState) (l1 l2 : List Byte) (c : Nat)
    (hrow : ed.row < ed.lines.length) (hc : c ≤ l2.length) :
    EditorState.wf { ed with lines := spliceAt ed.lines ed.row [l1, l2], row := ed.row + 1, col := c } := by
  unfold EditorState.wf
  dsimp only
  have hlen := spliceAt_length ed.lines ed.row [l1, l2] hrow
  have hget := spliceAt_getD_offset ed.lines ed.row 1 [l1, l2] [] hrow (by simp)
  refine ⟨by rw [hlen]; simp, by rw [hlen]; simp; omega, ?_⟩
  rw [hget]
  simpa using hc

private theorem splice3_wf (ed : EditorState) (l1 l2 l3 : List Byte) (c : Nat)
    (hrow : ed.row < ed.lines.length) (hc : c ≤ l2.length) :
    EditorState.wf { ed with lines := spliceAt ed.lines ed.row [l1, l2, l3], row := ed.row + 1, col := c } := by
  unfold EditorState.wf
  dsimp only
  have hlen := spliceAt_length ed.lines ed.row [l1, l2, l3] hrow
  have hget := spliceAt_getD_offset ed.lines ed.row 1 [l1, l2, l3] [] hrow (by simp)
  refine ⟨by rw [hlen]; simp, by rw [hlen]; simp; omega, ?_⟩
  rw [hget]
  simpa using hc

/-- `opSmartNewline` preserves `EditorState.wf` across all branches (paste, pair-split,
    open-delimiter +4 indent, and fallback `curLead`). -/
theorem opSmartNewline_wf {ed : EditorState} (scan : AiScanRes) (hwf : ed.wf) :
    (opSmartNewline ed scan).wf := by
  unfold opSmartNewline
  split
  · exact opRawNewline_wf hwf
  · rcases hwf with ⟨_, hrow, _⟩
    dsimp only
    cases scan.stack with
    | nil =>
      exact splice2_wf ed _ _ _ hrow (by simp)
    | cons top rest =>
      dsimp only
      split
      · exact splice3_wf ed _ _ _ _ hrow (Nat.le_refl _)
      · exact splice2_wf ed _ _ _ hrow (by simp)

/-- Every smart newline clamps the resulting indentation column to `MAX_INDENT = 64`. -/
theorem opSmartNewline_col_bounded (ed : EditorState) (scan : AiScanRes) :
    (opSmartNewline ed scan).col ≤ MAX_INDENT := by
  unfold opSmartNewline
  split
  · simp [opRawNewline, MAX_INDENT]
  · dsimp only
    cases scan.stack with
    | nil => exact makeSpaces_length_le_max _
    | cons top rest =>
      dsimp only
      split
      · exact makeSpaces_length_le_max _
      · exact makeSpaces_length_le_max _

/-- When an open delimiter sits on the current row outside comments/strings and `baseInd + 4 ≤ 64`,
    `opSmartNewline` indents the next line by exactly `baseInd + 4` spaces. -/
theorem opSmartNewline_open_delim_adds_4 (ed : EditorState) (top : AiOpen) (rest : List AiOpen)
    (hlc : Bool)
    (hnp : ed.inPaste = false)
    (hrowEq : top.lineIdx = ed.row)
    (hcap : top.lineIndent + TAB_STOP ≤ MAX_INDENT) :
    (opSmartNewline ed ⟨top :: rest, false, hlc⟩).col = top.lineIndent + TAB_STOP := by
  unfold opSmartNewline
  simp only [hnp, Bool.false_eq_true, ↓reduceIte, Bool.not_false, hrowEq, beq_self_eq_true,
    Bool.and_self, Bool.true_and]
  split
  · rw [makeSpaces_length]
    exact Nat.min_eq_left hcap
  · rw [makeSpaces_length]
    exact Nat.min_eq_left hcap

/-- Compute electric-dedent target column for closing delimiter `dk` in leading whitespace. -/
def electricDedentTarget (col : Nat) (dk : DelimKind) (stk : List AiOpen) : Nat :=
  match stk with
  | top :: _ =>
    if top.kind == dk then min top.lineIndent col
    else if col ≥ TAB_STOP then col - TAB_STOP else col
  | [] =>
    if col ≥ TAB_STOP then col - TAB_STOP else col

theorem electricDedentTarget_le_col (col : Nat) (dk : DelimKind) (stk : List AiOpen) :
    electricDedentTarget col dk stk ≤ col := by
  unfold electricDedentTarget
  cases stk with
  | nil =>
    dsimp only
    split <;> omega
  | cons top rest =>
    dsimp only
    split
    · exact Nat.min_le_right top.lineIndent col
    · split <;> omega

/-- Smart character insertion with atomic electric dedent for `}`, `]`, `)` in leading whitespace
    when not inside bracketed paste, comments, or strings (matches `ed_op_insert_char_smart`). -/
def opInsertCharSmart (ed : EditorState) (ch : Byte) (scan : AiScanRes) : EditorState :=
  let line := ed.lines.getD ed.row []
  if ed.inPaste then
    let nl := line.take ed.col ++ [ch] ++ line.drop ed.col
    { ed with lines := replaceAt ed.lines ed.row nl, col := ed.col + 1 }
  else
    match closeDelimKind ch with
    | some dk =>
      if ed.col > 0 && onlySpacesBefore line ed.col &&
          !scan.inBlockOrStr && !scan.inLineComment then
        let target := electricDedentTarget ed.col dk scan.stack
        let sp := makeSpaces target
        let nl := sp ++ [ch] ++ line.drop ed.col
        { ed with lines := replaceAt ed.lines ed.row nl, col := sp.length + 1 }
      else
        let nl := line.take ed.col ++ [ch] ++ line.drop ed.col
        { ed with lines := replaceAt ed.lines ed.row nl, col := ed.col + 1 }
    | none =>
      let nl := line.take ed.col ++ [ch] ++ line.drop ed.col
      { ed with lines := replaceAt ed.lines ed.row nl, col := ed.col + 1 }

/-- `opInsertCharSmart` preserves `EditorState.wf` in every branch (paste, electric dedent,
    comment/string bypass, and regular character insertion). -/
theorem opInsertCharSmart_wf {ed : EditorState} (ch : Byte) (scan : AiScanRes) (hwf : ed.wf) :
    (opInsertCharSmart ed ch scan).wf := by
  rcases hwf with ⟨hne, hrow, hcol⟩
  unfold opInsertCharSmart
  dsimp only
  split
  · unfold EditorState.wf
    dsimp only
    refine ⟨by rw [replaceAt_length]; exact hne, by rw [replaceAt_length]; exact hrow, ?_⟩
    rw [replaceAt_getD_same _ _ _ _ hrow]
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
    omega
  · cases hdk : closeDelimKind ch with
    | none =>
      unfold EditorState.wf
      dsimp only
      refine ⟨by rw [replaceAt_length]; exact hne, by rw [replaceAt_length]; exact hrow, ?_⟩
      rw [replaceAt_getD_same _ _ _ _ hrow]
      simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
      omega
    | some dk =>
      dsimp only
      split
      · unfold EditorState.wf
        dsimp only
        refine ⟨by rw [replaceAt_length]; exact hne, by rw [replaceAt_length]; exact hrow, ?_⟩
        rw [replaceAt_getD_same _ _ _ _ hrow]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · unfold EditorState.wf
        dsimp only
        refine ⟨by rw [replaceAt_length]; exact hne, by rw [replaceAt_length]; exact hrow, ?_⟩
        rw [replaceAt_getD_same _ _ _ _ hrow]
        simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
        omega

/-- Electric Dedent Alignment Soundness: typing a matching closer in leading whitespace outside
    paste/comments/strings snaps the line to the opener's `lineIndent` (when `opIndent ≤ col`
    and `opIndent ≤ 64`) and places the cursor immediately after the closer (`opIndent + 1`). -/
theorem opInsertCharSmart_electric_dedent_matches_opener
    (ed : EditorState) (ch : Byte) (dk : DelimKind) (top : AiOpen) (rest : List AiOpen)
    (hnp : ed.inPaste = false)
    (hdk : closeDelimKind ch = some dk)
    (hkind : top.kind = dk)
    (hpos : ed.col > 0)
    (hws : onlySpacesBefore (ed.lines.getD ed.row []) ed.col = true)
    (hle : top.lineIndent ≤ ed.col)
    (hcap : top.lineIndent ≤ MAX_INDENT) :
    let ed' := opInsertCharSmart ed ch ⟨top :: rest, false, false⟩
    ed'.col = top.lineIndent + 1 ∧
    (ed'.lines.getD ed.row [] =
      makeSpaces top.lineIndent ++ [ch] ++ (ed.lines.getD ed.row []).drop ed.col ∨ ed.row ≥ ed.lines.length) := by
  unfold opInsertCharSmart
  simp only [hnp, Bool.false_eq_true, ↓reduceIte, hdk, hws, Bool.not_false, Bool.and_true,
    decide_eq_true hpos, electricDedentTarget, hkind, beq_self_eq_true,
    Nat.min_eq_left hle]
  constructor
  · rw [makeSpaces_length, Nat.min_eq_left hcap]
  · by_cases hrow : ed.row < ed.lines.length
    · left; exact replaceAt_getD_same _ _ _ _ hrow
    · right; omega

/-- Smart `Tab`: inserts 4 spaces verbatim in paste mode; otherwise advances to next 4-space
    tab stop (matches `ed_op_tab_smart` non-meta-command path). -/
def opTabSmart (ed : EditorState) : EditorState :=
  let line := ed.lines.getD ed.row []
  let add := if ed.inPaste then TAB_STOP else TAB_STOP - ed.col % TAB_STOP
  let sp := makeSpaces add
  let nl := line.take ed.col ++ sp ++ line.drop ed.col
  { ed with lines := replaceAt ed.lines ed.row nl, col := ed.col + add }

theorem opTabSmart_wf {ed : EditorState} (hwf : ed.wf) : (opTabSmart ed).wf := by
  rcases hwf with ⟨hne, hrow, hcol⟩
  unfold opTabSmart EditorState.wf
  dsimp only
  refine ⟨by rw [replaceAt_length]; exact hne, by rw [replaceAt_length]; exact hrow, ?_⟩
  rw [replaceAt_getD_same _ _ _ _ hrow]
  simp only [List.length_append, List.length_take, makeSpaces_length, TAB_STOP, MAX_INDENT]
  split <;> omega

theorem opTabSmart_aligns_tabstop (ed : EditorState) (hnp : ed.inPaste = false) :
    (opTabSmart ed).col % TAB_STOP = 0 := by
  unfold opTabSmart
  simp only [hnp, Bool.false_eq_true, ↓reduceIte, TAB_STOP]
  omega

/-- `Shift-Tab` (`\x1b[Z`): removes up to 4 leading spaces and shifts cursor left (matches `ed_op_backtab`). -/
def opBacktab (ed : EditorState) : EditorState :=
  let line := ed.lines.getD ed.row []
  let lead := leadingSpaces line
  if lead == 0 then ed
  else
    let rem := min TAB_STOP lead
    let nl := line.drop rem
    { ed with lines := replaceAt ed.lines ed.row nl, col := ed.col - rem }

theorem opBacktab_wf {ed : EditorState} (hwf : ed.wf) : (opBacktab ed).wf := by
  rcases hwf with ⟨hne, hrow, hcol⟩
  unfold opBacktab
  dsimp only
  split
  · exact ⟨hne, hrow, hcol⟩
  · unfold EditorState.wf
    dsimp only
    refine ⟨by rw [replaceAt_length]; exact hne, by rw [replaceAt_length]; exact hrow, ?_⟩
    rw [replaceAt_getD_same _ _ _ _ hrow]
    simp only [List.length_drop]
    have hlead := leadingSpaces_le_length (ed.lines.getD ed.row [])
    omega

/-- Indent-aware `Backspace`: in leading whitespace (`col > 0`), deletes back to previous 4-space
    tab stop; otherwise deletes 1 byte left of cursor (matches `ed_op_backspace_smart` intra-line). -/
def opBackspaceSmart (ed : EditorState) : EditorState :=
  let line := ed.lines.getD ed.row []
  if ed.col > 0 && onlySpacesBefore line ed.col then
    let rem := ed.col % TAB_STOP
    let delCnt := if rem == 0 then TAB_STOP else rem
    let nc := ed.col - delCnt
    let nl := line.take nc ++ line.drop ed.col
    { ed with lines := replaceAt ed.lines ed.row nl, col := nc }
  else if ed.col > 0 then
    let nc := ed.col - 1
    let nl := line.take nc ++ line.drop ed.col
    { ed with lines := replaceAt ed.lines ed.row nl, col := nc }
  else
    ed

theorem opBackspaceSmart_wf {ed : EditorState} (hwf : ed.wf) : (opBackspaceSmart ed).wf := by
  rcases hwf with ⟨hne, hrow, hcol⟩
  unfold opBackspaceSmart
  dsimp only
  split
  · unfold EditorState.wf
    dsimp only
    refine ⟨by rw [replaceAt_length]; exact hne, by rw [replaceAt_length]; exact hrow, ?_⟩
    rw [replaceAt_getD_same _ _ _ _ hrow]
    simp only [List.length_append, List.length_take, TAB_STOP]
    omega
  · split
    · unfold EditorState.wf
      dsimp only
      refine ⟨by rw [replaceAt_length]; exact hne, by rw [replaceAt_length]; exact hrow, ?_⟩
      rw [replaceAt_getD_same _ _ _ _ hrow]
      simp only [List.length_append, List.length_take]
      omega
    · exact ⟨hne, hrow, hcol⟩

theorem opBackspaceSmart_aligns_tabstop (ed : EditorState)
    (hpos : ed.col > 0) (hws : onlySpacesBefore (ed.lines.getD ed.row []) ed.col = true) :
    (opBackspaceSmart ed).col % TAB_STOP = 0 := by
  unfold opBackspaceSmart
  simp only [decide_eq_true hpos, hws, Bool.and_self, ↓reduceIte, TAB_STOP]
  by_cases hmod : ed.col % 4 = 0
  · simp [hmod]; omega
  · simp [hmod]; omega

/-! ## Section 6: Bracketed-Paste Verbatim Preservation -/

/-- Join multi-line buffer with `'\n'` (`BYTE_NL`) separators. -/
def flattenLines : List (List Byte) → List Byte
  | [] => []
  | [l] => l
  | l :: rest => l ++ [BYTE_NL] ++ flattenLines rest

/-- Step a single byte in bracketed-paste mode (`inPaste = true`), dispatching `\n` to
    `opSmartNewline` (which delegates to `opRawNewline`) and any other byte to
    `opInsertCharSmart` (which inserts verbatim without electric dedent). -/
def stepPasteByte (ed : EditorState) (scan : AiScanRes) (b : Byte) : EditorState :=
  if b = BYTE_NL then opSmartNewline ed scan
  else opInsertCharSmart ed b scan

/-- Replay an arbitrary byte stream under bracketed-paste mode with an arbitrary scanner oracle. -/
def pasteBytes (ed : EditorState) (scan : AiScanRes) : List Byte → EditorState
  | [] => ed
  | b :: bs => pasteBytes (stepPasteByte ed scan b) scan bs

theorem stepPasteByte_preserves_inPaste (ed : EditorState) (scan : AiScanRes) (b : Byte)
    (hp : ed.inPaste = true) :
    (stepPasteByte ed scan b).inPaste = true := by
  unfold stepPasteByte
  split
  · simp [opSmartNewline, hp, opRawNewline]
  · simp [opInsertCharSmart, hp]

theorem stepPasteByte_wf {ed : EditorState} (scan : AiScanRes) (b : Byte) (hwf : ed.wf) :
    (stepPasteByte ed scan b).wf := by
  unfold stepPasteByte
  split
  · exact opSmartNewline_wf scan hwf
  · exact opInsertCharSmart_wf b scan hwf

theorem pasteBytes_wf (bs : List Byte) (scan : AiScanRes) :
    ∀ {ed : EditorState}, ed.wf → (pasteBytes ed scan bs).wf := by
  induction bs with
  | nil => intro ed hwf; exact hwf
  | cons b rest ih =>
    intro ed hwf
    exact ih (stepPasteByte_wf scan b hwf)

theorem flattenLines_append_last (pfx : List (List Byte)) (last : List Byte) (ch : Byte) :
    flattenLines (pfx ++ [last ++ [ch]]) = flattenLines (pfx ++ [last]) ++ [ch] := by
  induction pfx with
  | nil => simp [flattenLines]
  | cons l rest ih =>
    cases rest with
    | nil => simp [flattenLines, List.append_assoc]
    | cons r rs =>
      simp only [List.cons_append, flattenLines]
      rw [← List.cons_append, ih]
      simp [List.append_assoc]

theorem flattenLines_append_nl (pfx : List (List Byte)) (last : List Byte) :
    flattenLines (pfx ++ [last, []]) = flattenLines (pfx ++ [last]) ++ [BYTE_NL] := by
  induction pfx with
  | nil => simp [flattenLines]
  | cons l rest ih =>
    cases rest with
    | nil => simp [flattenLines, List.append_assoc]
    | cons r rs =>
      simp only [List.cons_append, flattenLines]
      rw [← List.cons_append, ih]
      simp [List.append_assoc]

theorem replaceAt_append_singleton {α : Type} (pfx : List α) (x y : α) :
    replaceAt (pfx ++ [x]) pfx.length y = pfx ++ [y] := by
  induction pfx with
  | nil => rfl
  | cons a rest ih => simp [replaceAt, ih]

theorem spliceAt_append_singleton {α : Type} (pfx : List α) (x : α) (rep : List α) :
    spliceAt (pfx ++ [x]) pfx.length rep = pfx ++ rep := by
  induction pfx with
  | nil => simp [spliceAt]
  | cons a rest ih => simp [spliceAt, ih]

theorem getD_append_singleton {α : Type} (pfx : List α) (x d : α) :
    (pfx ++ [x]).getD pfx.length d = x := by
  induction pfx with
  | nil => rfl
  | cons a rest _ => simp

/-- Inductive cursor-at-end-of-buffer invariant for bracketed-paste verbatim preservation. -/
theorem pasteBytes_end_of_buffer_exact (bs : List Byte) (scan : AiScanRes) :
    ∀ (pfx : List (List Byte)) (last : List Byte),
      let ed0 : EditorState := ⟨pfx ++ [last], pfx.length, last.length, true⟩
      flattenLines (pasteBytes ed0 scan bs).lines = flattenLines (pfx ++ [last]) ++ bs := by
  induction bs with
  | nil =>
    intro pfx last
    simp [pasteBytes]
  | cons b rest ih =>
    intro pfx last
    simp only [pasteBytes, stepPasteByte]
    by_cases hnl : b = BYTE_NL
    · subst hnl
      simp only [↓reduceIte, opSmartNewline, opRawNewline]
      rw [getD_append_singleton, List.take_length, List.drop_length, spliceAt_append_singleton]
      have heq : pfx ++ [last, []] = (pfx ++ [last]) ++ [[]] := by simp [List.append_assoc]
      have hlen : (pfx ++ [last]).length = pfx.length + 1 := by simp
      have hih := ih (pfx ++ [last]) []
      simp only [heq, hlen, List.length_nil] at hih ⊢
      rw [hih, ← heq, flattenLines_append_nl]
      simp [List.append_assoc]
    · simp only [hnl, ↓reduceIte, opInsertCharSmart]
      rw [getD_append_singleton, List.take_length, List.drop_length, List.append_nil,
          replaceAt_append_singleton]
      have hih := ih pfx (last ++ [b])
      simp only [List.length_append, List.length_cons, List.length_nil] at hih ⊢
      rw [hih, flattenLines_append_last]
      simp [List.append_assoc]

/-- Bracketed-Paste Verbatim Round-Trip Theorem: pasting any arbitrary multi-line payload `bs`
    (even containing `{`, `}`, `]`, `)`, spaces, and `\n`) into an empty REPL buffer with
    `inPaste = true` preserves every single byte verbatim with zero auto-indent or electric dedent. -/
theorem bracketed_paste_verbatim_roundtrip (bs : List Byte) (scan : AiScanRes) :
    let emptyPaste : EditorState := ⟨[[]], 0, 0, true⟩
    (pasteBytes emptyPaste scan bs).wf ∧
    flattenLines (pasteBytes emptyPaste scan bs).lines = bs := by
  constructor
  · exact pasteBytes_wf bs scan (by simp [EditorState.wf])
  · have h := pasteBytes_end_of_buffer_exact bs scan [] []
    simpa [flattenLines] using h

/-! ## Section 7: Negative-Control Counterexample Theorems -/

/-- Negative Control 1: Dropping `HasNoEsc` allows raw text containing an embedded ANSI SGR
    sequence (`\x1b[31mA`) to be modified by `stripAnsiSgr`, breaking byte-for-byte identity. -/
theorem neg_ctrl_1_raw_esc_breaks_strip_identity :
    let rawWithEsc : List Byte := [BYTE_ESC, BYTE_LBRACK, 51, 49, BYTE_LO_M, 65]
    ¬ HasNoEsc rawWithEsc ∧
    stripAnsiSgr rawWithEsc = [65] ∧
    stripAnsiSgr rawWithEsc ≠ rawWithEsc := by
  refine ⟨?_, rfl, by decide⟩
  intro h
  exact h BYTE_ESC (List.mem_cons_self ..) rfl

/-- Negative Control 2: Emitting a non-SGR CSI sequence (e.g., erase-line `\x1b[2K`, ending in
    `'K' = 75` instead of `'m' = 109`) is NOT stripped by `stripAnsiSgr`, violating visible-length
    and cursor-geometry invariance. -/
theorem neg_ctrl_2_non_sgr_csi_corrupts_geometry :
    let badCsi : List Byte := [BYTE_ESC, BYTE_LBRACK, 50, 75]
    let raw : List Byte := [120]
    stripAnsiSgr (badCsi ++ raw) ≠ raw ∧
    (stripAnsiSgr (badCsi ++ raw)).length ≠ raw.length := by
  decide

/-- Negative Control 3: Dropping the `MAX_INDENT = 64` clamp on `baseInd + TAB_STOP` allows
    computed target column `64 + 4 = 68` to exceed the clamped `makeSpaces` length (`64`),
    violating `EditorState.wf` (`col ≤ line.length`). -/
theorem neg_ctrl_3_unclamped_col_violates_wf :
    let unclampedEd : EditorState := ⟨[makeSpaces (MAX_INDENT + TAB_STOP)], 0, MAX_INDENT + TAB_STOP, false⟩
    ¬ unclampedEd.wf := by
  intro unclampedEd hwf
  have hcol := hwf.2.2
  simp [unclampedEd, makeSpaces_length, MAX_INDENT, TAB_STOP] at hcol

/-- Negative Control 4: Without the `ed.inPaste` guard in `opInsertCharSmart`, pasting `}` after
    4 spaces (`"    }"`) triggers electric dedent and corrupts the pasted line to `"}"`. -/
theorem neg_ctrl_4_missing_paste_guard_corrupts_pasted_closer :
    let line := [BYTE_SPACE, BYTE_SPACE, BYTE_SPACE, BYTE_SPACE]
    let edUnprotected : EditorState := ⟨[line], 0, 4, false⟩
    let edProtected   : EditorState := ⟨[line], 0, 4, true⟩
    let scan : AiScanRes := ⟨[], false, false⟩
    (opInsertCharSmart edProtected BYTE_RBRACE scan).lines = [line ++ [BYTE_RBRACE]] ∧
    (opInsertCharSmart edUnprotected BYTE_RBRACE scan).lines = [[BYTE_RBRACE]] ∧
    (opInsertCharSmart edUnprotected BYTE_RBRACE scan).lines ≠ [line ++ [BYTE_RBRACE]] := by
  decide

/-- Negative Control 5: Without the `!scan.inBlockOrStr` guard, typing `}` in leading whitespace
    inside a multi-line string or block comment would wrongly dedent instead of preserving the
    literal text verbatim. -/
theorem neg_ctrl_5_string_guard_prevents_literal_corruption :
    let line := [BYTE_SPACE, BYTE_SPACE, BYTE_SPACE, BYTE_SPACE]
    let ed : EditorState := ⟨[line], 0, 4, false⟩
    let scanInStr   : AiScanRes := ⟨[], true, false⟩
    let scanNoGuard : AiScanRes := ⟨[], false, false⟩
    (opInsertCharSmart ed BYTE_RBRACE scanInStr).lines = [line ++ [BYTE_RBRACE]] ∧
    (opInsertCharSmart ed BYTE_RBRACE scanNoGuard).lines = [[BYTE_RBRACE]] ∧
    (opInsertCharSmart ed BYTE_RBRACE scanNoGuard).lines ≠
      (opInsertCharSmart ed BYTE_RBRACE scanInStr).lines := by
  decide

/-- Negative Control 6: A naive delimiter scanner that ignores `//` line comments pushes a
    spurious `{` from `"x // {"` onto the stack, whereas `scanLineAux` keeps the stack empty. -/
def naiveScanBraces : List Byte → Nat
  | [] => 0
  | b :: bs => (if b = BYTE_LBRACE then 1 else 0) + naiveScanBraces bs

theorem neg_ctrl_6_comment_delimiter_isolation :
    let commentedLine : List Byte := [120, BYTE_SPACE, BYTE_SLASH, BYTE_SLASH, BYTE_SPACE, BYTE_LBRACE]
    let initSt : LexScanState := ⟨0, false, [], false⟩
    (scanLineAux 0 0 0 initSt commentedLine).stack = [] ∧
    naiveScanBraces commentedLine = 1 ∧
    (scanLineAux 0 0 0 initSt commentedLine).stack.length ≠ naiveScanBraces commentedLine := by
  decide

end ZedVerify.ZediReplSyntaxHighlightAutoIndentSound

/-! ## Section 8: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.renderHighlightedLine_strip_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.renderHighlightedLine_strip_identity

/-- info: 'ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.highlightReplLines_strip_byte_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.highlightReplLines_strip_byte_identity

/-- info: 'ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.highlightReplLine_wrap_geometry_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.highlightReplLine_wrap_geometry_invariant

/-- info: 'ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.opSmartNewline_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.opSmartNewline_wf

/-- info: 'ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.opInsertCharSmart_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.opInsertCharSmart_wf

/-- info: 'ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.opInsertCharSmart_electric_dedent_matches_opener' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.opInsertCharSmart_electric_dedent_matches_opener

/-- info: 'ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.bracketed_paste_verbatim_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.bracketed_paste_verbatim_roundtrip

/-- info: 'ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.neg_ctrl_1_raw_esc_breaks_strip_identity' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.neg_ctrl_1_raw_esc_breaks_strip_identity

/-- info: 'ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.neg_ctrl_4_missing_paste_guard_corrupts_pasted_closer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.ZediReplSyntaxHighlightAutoIndentSound.neg_ctrl_4_missing_paste_guard_corrupts_pasted_closer
