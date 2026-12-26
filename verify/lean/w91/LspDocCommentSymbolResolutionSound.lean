/-!
# Soundness and Hygiene of `[symbol]` Doc-Comment Cross-Reference Resolution

Mechanized zero-trust Lean 4 proof modeling ZedC's LSP and docgen `[symbol]`
cross-reference scanner and scoped lexical resolver
(`zed/selfhost/lsp/doc_link_scan.zed`, `zed/selfhost/lsp/doc_comment_symbol_links.zed`).

## What is proved
1. **Symbol-reference lexical grammar**: Valid `[symbol]` targets (`ident`,
   `Type.field`, `Type::field`, `mod.sym`, `#atom`) are structurally disjoint
   from non-empty ASCII numeric array indices (`[0]`, `[42]`).
2. **Scanner state-machine hygiene & fence isolation**:
   - Inside an open fenced code block (```` ``` ```` or `~~~` with width `>= 3`),
     no candidate `[symbol]` reference can ever be emitted; a mismatched fence
     delimiter or shorter closing fence cannot prematurely close the block.
   - Markdown inline links `[text](url)`, reference links `[text][ref]`, and
     reference definitions `[ref]: url` (when preceded only by whitespace) are
     strictly excluded.
   - Array indexing expressions (`arr[i]` where the preceding character is an
     array base, or numeric indices `[0]`) are strictly excluded.
   - Backslash-escaped brackets (`\[sym]`) and inline code spans (`` `[sym]` ``)
     are strictly excluded.
   - Inductive preservation: every emitted reference from `runScanner` satisfies
     `RefHygieneValid` (outside fences, valid symbol grammar, not markdown, not
     array index, not escaped/inline-code).
3. **Scoped lexical resolution soundness & visibility hygiene**:
   - Every resolved target exists in some frame of the active `ScopeStack`,
     matches the requested symbol name, and is visible from the requesting
     module (`isPublic = true ∨ ownerModule = currentModule`).
   - Innermost lexical shadowing is respected deterministically.
   - Foreign private symbols are never leaked; a negative-control separation
     theorem shows a naive resolver without visibility checks leaks them.
4. **End-to-end soundness, negative counterexamples, and executable witnesses**:
   - `scanAndResolve_sound` composes scanner hygiene with resolver soundness.
   - 7 negative counterexample theorems + kernel-checked `rfl`/`decide` witnesses.

Pure core Lean 4 (`Init` only): zero imports, zero `sorry`, zero `axiom`,
zero `unsafe`, zero `partial`, zero `native_decide`.
-/

namespace ZedVerify.W91.LspDocCommentSymbolResolutionSound

/-! ## Part 1: Lexical Grammar of `[symbol]` Targets vs. Numeric Array Indices -/

def isIdentStart (c : Char) : Bool :=
  let n := c.toNat
  (65 <= n && n <= 90) || (97 <= n && n <= 122) || n == 95

def isAsciiDigit (c : Char) : Bool :=
  let n := c.toNat
  48 <= n && n <= 57

def isIdentCont (c : Char) : Bool :=
  isIdentStart c || isAsciiDigit c

/-- True iff `cs` is a non-empty all-digit token such as `"0"` or `"42"`. -/
def isNumericIndex (cs : List Char) : Bool :=
  match cs with
  | [] => false
  | _ :: _ => cs.all isAsciiDigit

/-- Validates `ident`, `Type.field`, `Type::field`, `mod.sym` after the first
identifier-start character. `expectStart = true` means we just saw `.` or `::`
and require another identifier-start character (forbidding trailing separators
or consecutive separators). -/
def isValidIdentPathAux (expectStart : Bool) : List Char → Bool
  | [] => !expectStart
  | c :: rest =>
    if expectStart then
      isIdentStart c && isValidIdentPathAux false rest
    else if isIdentCont c then
      isValidIdentPathAux false rest
    else if c == '.' then
      isValidIdentPathAux true rest
    else if c == ':' then
      match rest with
      | ':' :: tail => isValidIdentPathAux true tail
      | _ => false
    else
      false

/-- Validates a `[symbol]` target string in doc comments:
- `#atom` (leading `#` followed by valid identifier characters), or
- `ident` / `Type.field` / `Type::field` / `mod.sym`. -/
def isValidSymbolRef (cs : List Char) : Bool :=
  match cs with
  | [] => false
  | c :: rest =>
    if c == '#' then
      match rest with
      | [] => false
      | a :: tail => isIdentStart a && tail.all isIdentCont
    else
      isIdentStart c && isValidIdentPathAux false rest

theorem digit_not_identStart (c : Char) (hd : isAsciiDigit c = true) :
    isIdentStart c = false := by
  unfold isAsciiDigit at hd
  unfold isIdentStart
  simp only [Bool.and_eq_true, decide_eq_true_eq,
             Bool.or_eq_false_iff, Bool.and_eq_false_iff,
             decide_eq_false_iff_not, beq_eq_false_iff_ne] at hd ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · left; omega
  · left; omega
  · omega

theorem digit_ne_hash (c : Char) (hd : isAsciiDigit c = true) :
    (c == '#') = false := by
  unfold isAsciiDigit at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  have hne : c ≠ '#' := by
    intro heq
    subst heq
    have : ('#').toNat = 35 := rfl
    omega
  exact beq_false_of_ne hne

/-- Any non-empty numeric index (`[0]`, `[123]`) is strictly rejected by
`isValidSymbolRef`. -/
theorem numericIndex_not_validSymbolRef (cs : List Char)
    (hnum : isNumericIndex cs = true) :
    isValidSymbolRef cs = false := by
  cases cs with
  | nil =>
    simp [isNumericIndex] at hnum
  | cons c rest =>
    simp only [isNumericIndex, List.all_cons, Bool.and_eq_true] at hnum
    have hhd := hnum.1
    have hnh : (c == '#') = false := digit_ne_hash c hhd
    have hni : isIdentStart c = false := digit_not_identStart c hhd
    simp [isValidSymbolRef, hnh, hni]

/-! ## Part 2: Doc-Comment Scanner State Machine & Exclusion Predicates -/

inductive DocCommentKind where
  | itemDoc   -- `///` (excluding `////`)
  | moduleDoc -- `//!`
  deriving DecidableEq, Repr

inductive FenceKind where
  | backtick -- `` ``` ``
  | tilde    -- `~~~`
  deriving DecidableEq, Repr

inductive FenceState where
  | closed
  | openFence (kind : FenceKind) (width : Nat) (hge : width ≥ 3)
  deriving DecidableEq, Repr

/-- Local syntactic context surrounding a `[target]` bracket span on a doc-comment
line, mirroring `scan_line_spans` in `zed/selfhost/lsp/doc_link_scan.zed`. -/
structure BracketContext where
  isEscaped       : Bool        -- preceded by unescaped `\`
  inInlineCode    : Bool        -- inside inline backtick span `` `...` ``
  prevIsArrayBase : Bool        -- preceded by ident/digit/`)`/`]`/`}` (e.g. `arr[i]`)
  onlyWsBefore    : Bool        -- only whitespace precedes `[` on the line
  afterChar       : Option Char -- first character immediately after `]`
  deriving DecidableEq, Repr

/-- Markdown link/reference exclusion:
- `[text](url)` inline link (`afterChar = some '('`),
- `[text][ref]` reference link (`afterChar = some '['`),
- `[ref]: url` reference definition (`onlyWsBefore = true ∧ afterChar = some ':'`). -/
def isMarkdownLink (ctx : BracketContext) : Bool :=
  match ctx.afterChar with
  | some '(' => true
  | some '[' => true
  | some ':' => ctx.onlyWsBefore
  | _ => false

/-- Array-indexing exclusion: either immediately follows an array base
(`arr[idx]`, `f()[i]`, `m[a][b]`) or contains a pure numeric index (`[0]`). -/
def isArrayIndex (ctx : BracketContext) (target : List Char) : Bool :=
  ctx.prevIsArrayBase || isNumericIndex target

/-- Escaped bracket (`\[sym]`) or inline code span (`` `[sym]` ``) exclusion. -/
def isCodeOrEscapeExcluded (ctx : BracketContext) : Bool :=
  ctx.isEscaped || ctx.inInlineCode

/-- Complete per-candidate hygiene gate when the scanner is outside any fenced
code block. -/
def isHygieneEligible (ctx : BracketContext) (target : List Char) : Bool :=
  !isCodeOrEscapeExcluded ctx &&
  !isMarkdownLink ctx &&
  !isArrayIndex ctx target &&
  isValidSymbolRef target

structure ScannedRef where
  line   : Nat
  col    : Nat
  kind   : DocCommentKind
  target : List Char
  ctx    : BracketContext
  deriving DecidableEq, Repr

/-- Stream of line/token events produced while scanning a doc-comment block. -/
inductive DocEvent where
  | fenceDelimiter (kind : FenceKind) (width : Nat) (hge : width ≥ 3)
  | bracketCandidate (line col : Nat) (kind : DocCommentKind)
      (target : List Char) (ctx : BracketContext)
  | endDocBlock
  deriving DecidableEq, Repr

structure ScannerState where
  fence   : FenceState
  emitted : List ScannedRef
  deriving DecidableEq, Repr

def initScanner : ScannerState :=
  { fence := .closed, emitted := [] }

/-- Single-step state transition of the doc-comment link scanner.
- A fence delimiter opens a fence when closed, or closes an open fence iff
  `kind == openKind` and `width >= openWidth` (CommonMark rule).
- A bracket candidate is emitted iff `fence = .closed` and
  `isHygieneEligible ctx target = true`.
- `endDocBlock` resets the fence state at the boundary of a doc comment block. -/
def stepScanner (st : ScannerState) (ev : DocEvent) : ScannerState :=
  match ev with
  | .fenceDelimiter k w hge =>
    match st.fence with
    | .closed => { st with fence := .openFence k w hge }
    | .openFence openK openW _ =>
      if k == openK && openW <= w then
        { st with fence := .closed }
      else
        st
  | .bracketCandidate line col kind target ctx =>
    match st.fence with
    | .openFence _ _ _ => st
    | .closed =>
      if isHygieneEligible ctx target then
        { st with emitted := st.emitted ++ [{ line, col, kind, target, ctx }] }
      else
        st
  | .endDocBlock =>
    { st with fence := .closed }

def runScanner (st : ScannerState) (evs : List DocEvent) : ScannerState :=
  evs.foldl stepScanner st

/-! ## Part 3: Scanner Hygiene, Fence Isolation & Preservation Theorems -/

/-- Hygiene invariant guaranteed for every emitted `ScannedRef`. -/
def RefHygieneValid (r : ScannedRef) : Prop :=
  isValidSymbolRef r.target = true ∧
  isMarkdownLink r.ctx = false ∧
  isArrayIndex r.ctx r.target = false ∧
  isCodeOrEscapeExcluded r.ctx = false ∧
  isNumericIndex r.target = false

theorem hygieneEligible_implies_valid (ctx : BracketContext) (target : List Char)
    (h : isHygieneEligible ctx target = true) :
    isValidSymbolRef target = true ∧
    isMarkdownLink ctx = false ∧
    isArrayIndex ctx target = false ∧
    isCodeOrEscapeExcluded ctx = false ∧
    isNumericIndex target = false := by
  unfold isHygieneEligible at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨hcode, hmd⟩, harr⟩, hval⟩
  have hnum : isNumericIndex target = false := by
    unfold isArrayIndex at harr
    simp only [Bool.or_eq_false_iff] at harr
    exact harr.2
  exact ⟨hval, hmd, harr, hcode, hnum⟩

/-- Inside an open fenced code block, any bracket candidate is ignored and
leaves the scanner state completely unchanged. -/
theorem stepScanner_open_fence_blocks_candidate
    (st : ScannerState) (k : FenceKind) (w : Nat) (hge : w ≥ 3)
    (hf : st.fence = .openFence k w hge)
    (line col : Nat) (kind : DocCommentKind) (target : List Char) (ctx : BracketContext) :
    stepScanner st (.bracketCandidate line col kind target ctx) = st := by
  simp [stepScanner, hf]

/-- Predicate expressing that an event cannot close an open fence `(k, w)`. -/
def NotMatchingFenceClose (k : FenceKind) (w : Nat) : DocEvent → Prop
  | .fenceDelimiter k' w' _ => k' ≠ k ∨ w' < w
  | .bracketCandidate _ _ _ _ _ => True
  | .endDocBlock => False

/-- Mismatched fence delimiter kinds (`~~~` inside `` ``` `` or vice versa)
cannot close an open fence. -/
theorem mismatched_fence_kind_cannot_close
    (st : ScannerState) (k k' : FenceKind) (w w' : Nat)
    (hge : w ≥ 3) (hge' : w' ≥ 3)
    (hf : st.fence = .openFence k w hge) (hne : k' ≠ k) :
    (stepScanner st (.fenceDelimiter k' w' hge')).fence = .openFence k w hge := by
  have hbeq : (k' == k) = false := beq_false_of_ne hne
  simp [stepScanner, hf, hbeq]

/-- A shorter closing fence (e.g. `` ``` `` inside ```` ```` ````) cannot close
an open fence. -/
theorem shorter_fence_cannot_close
    (st : ScannerState) (k : FenceKind) (w w' : Nat)
    (hge : w ≥ 3) (hge' : w' ≥ 3)
    (hf : st.fence = .openFence k w hge) (hlt : w' < w) :
    (stepScanner st (.fenceDelimiter k w' hge')).fence = .openFence k w hge := by
  have hle : (decide (w ≤ w')) = false := by
    simp only [decide_eq_false_iff_not]
    omega
  simp [stepScanner, hf, hle]

/-- Multi-step fence isolation: while a fence `(k, w)` is open, no sequence of
events lacking a matching closing fence (or `endDocBlock`) can close the fence
or emit any `ScannedRef`. -/
theorem runScanner_open_fence_no_emit
    (evs : List DocEvent) (st : ScannerState) (k : FenceKind) (w : Nat) (hge : w ≥ 3)
    (hf : st.fence = .openFence k w hge)
    (hnoClose : ∀ ev ∈ evs, NotMatchingFenceClose k w ev) :
    runScanner st evs = st := by
  induction evs generalizing st with
  | nil => rfl
  | cons ev rest ih =>
    have hev : NotMatchingFenceClose k w ev := hnoClose ev (List.mem_cons_self ..)
    have hrest : ∀ e ∈ rest, NotMatchingFenceClose k w e :=
      fun e he => hnoClose e (List.mem_cons_of_mem _ he)
    cases ev with
    | endDocBlock =>
      simp [NotMatchingFenceClose] at hev
    | bracketCandidate line col kind target ctx =>
      have hstep : stepScanner st (.bracketCandidate line col kind target ctx) = st :=
        stepScanner_open_fence_blocks_candidate st k w hge hf line col kind target ctx
      simp only [runScanner, List.foldl_cons, hstep]
      exact ih st hf hrest
    | fenceDelimiter k' w' hge' =>
      have hstep : stepScanner st (.fenceDelimiter k' w' hge') = st := by
        simp only [NotMatchingFenceClose] at hev
        rcases hev with hne | hlt
        · have hbeq : (k' == k) = false := beq_false_of_ne hne
          simp [stepScanner, hf, hbeq]
        · have hle : (decide (w ≤ w')) = false := by
            simp only [decide_eq_false_iff_not]
            omega
          simp [stepScanner, hf, hle]
      simp only [runScanner, List.foldl_cons, hstep]
      exact ih st hf hrest

/-- Markdown links (`[text](url)`, `[text][ref]`, `[ref]: url`) are never
emitted by `stepScanner`. -/
theorem stepScanner_markdown_link_excluded
    (st : ScannerState) (line col : Nat) (kind : DocCommentKind)
    (target : List Char) (ctx : BracketContext)
    (hmd : isMarkdownLink ctx = true) :
    (stepScanner st (.bracketCandidate line col kind target ctx)).emitted = st.emitted := by
  cases hf : st.fence with
  | openFence k w hge =>
    simp [stepScanner, hf]
  | closed =>
    have helig : isHygieneEligible ctx target = false := by
      simp [isHygieneEligible, hmd]
    simp [stepScanner, hf, helig]

/-- Array indexing expressions (`arr[i]` or `[0]`) are never emitted by
`stepScanner`. -/
theorem stepScanner_array_index_excluded
    (st : ScannerState) (line col : Nat) (kind : DocCommentKind)
    (target : List Char) (ctx : BracketContext)
    (harr : isArrayIndex ctx target = true) :
    (stepScanner st (.bracketCandidate line col kind target ctx)).emitted = st.emitted := by
  cases hf : st.fence with
  | openFence k w hge =>
    simp [stepScanner, hf]
  | closed =>
    have helig : isHygieneEligible ctx target = false := by
      simp [isHygieneEligible, harr]
    simp [stepScanner, hf, helig]

/-- Escaped brackets or inline code spans are never emitted by `stepScanner`. -/
theorem stepScanner_inline_or_escaped_excluded
    (st : ScannerState) (line col : Nat) (kind : DocCommentKind)
    (target : List Char) (ctx : BracketContext)
    (hcode : isCodeOrEscapeExcluded ctx = true) :
    (stepScanner st (.bracketCandidate line col kind target ctx)).emitted = st.emitted := by
  cases hf : st.fence with
  | openFence k w hge =>
    simp [stepScanner, hf]
  | closed =>
    have helig : isHygieneEligible ctx target = false := by
      simp [isHygieneEligible, hcode]
    simp [stepScanner, hf, helig]

/-- Single-step preservation of `RefHygieneValid` across all `DocEvent` transitions. -/
theorem stepScanner_preserves_hygiene (st : ScannerState) (ev : DocEvent)
    (hinv : ∀ r ∈ st.emitted, RefHygieneValid r) :
    ∀ r ∈ (stepScanner st ev).emitted, RefHygieneValid r := by
  cases ev with
  | endDocBlock =>
    simpa [stepScanner] using hinv
  | fenceDelimiter k w hge =>
    cases hf : st.fence with
    | closed =>
      simpa [stepScanner, hf] using hinv
    | openFence openK openW hopen =>
      by_cases hcond : (k == openK && openW <= w) = true
      · simpa [stepScanner, hf, hcond] using hinv
      · have hfalse : (k == openK && openW <= w) = false := Bool.eq_false_iff.mpr hcond
        simpa [stepScanner, hf, hfalse] using hinv
  | bracketCandidate line col kind target ctx =>
    cases hf : st.fence with
    | openFence openK openW hopen =>
      simpa [stepScanner, hf] using hinv
    | closed =>
      by_cases helig : isHygieneEligible ctx target = true
      · intro r hr
        simp only [stepScanner, hf, helig, ↓reduceIte, List.mem_append,
                   List.mem_singleton] at hr
        rcases hr with hold | rfl
        · exact hinv r hold
        · exact hygieneEligible_implies_valid ctx target helig
      · have hfalse : isHygieneEligible ctx target = false := Bool.eq_false_iff.mpr helig
        simpa [stepScanner, hf, hfalse] using hinv

/-- Multi-step preservation: every `ScannedRef` emitted by `runScanner` from
`initScanner` satisfies `RefHygieneValid`. -/
theorem runScanner_hygiene_sound (evs : List DocEvent) :
    ∀ r ∈ (runScanner initScanner evs).emitted, RefHygieneValid r := by
  suffices ∀ (st : ScannerState),
      (∀ r ∈ st.emitted, RefHygieneValid r) →
      ∀ r ∈ (runScanner st evs).emitted, RefHygieneValid r by
    exact this initScanner (fun _ h => by cases h)
  induction evs with
  | nil =>
    intro st hinv
    exact hinv
  | cons ev rest ih =>
    intro st hinv
    simp only [runScanner, List.foldl_cons]
    exact ih (stepScanner st ev) (stepScanner_preserves_hygiene st ev hinv)

/-- Emitted list monotonicity: once emitted, a `ScannedRef` is never dropped
by subsequent scanner transitions. -/
theorem stepScanner_emitted_monotone (st : ScannerState) (ev : DocEvent) (r : ScannedRef)
    (hr : r ∈ st.emitted) :
    r ∈ (stepScanner st ev).emitted := by
  cases ev with
  | endDocBlock =>
    simpa [stepScanner] using hr
  | fenceDelimiter k w hge =>
    cases hf : st.fence with
    | closed =>
      simpa [stepScanner, hf] using hr
    | openFence openK openW hopen =>
      by_cases hcond : (k == openK && openW <= w) = true
      · simpa [stepScanner, hf, hcond] using hr
      · have hfalse : (k == openK && openW <= w) = false := Bool.eq_false_iff.mpr hcond
        simpa [stepScanner, hf, hfalse] using hr
  | bracketCandidate line col kind target ctx =>
    cases hf : st.fence with
    | openFence openK openW hopen =>
      simpa [stepScanner, hf] using hr
    | closed =>
      by_cases helig : isHygieneEligible ctx target = true
      · simp [stepScanner, hf, helig, hr]
      · have hfalse : isHygieneEligible ctx target = false := Bool.eq_false_iff.mpr helig
        simpa [stepScanner, hf, hfalse] using hr

theorem runScanner_emitted_monotone (evs : List DocEvent) (st : ScannerState) (r : ScannedRef)
    (hr : r ∈ st.emitted) :
    r ∈ (runScanner st evs).emitted := by
  induction evs generalizing st with
  | nil => exact hr
  | cons ev rest ih =>
    simp only [runScanner, List.foldl_cons]
    exact ih (stepScanner st ev) (stepScanner_emitted_monotone st ev r hr)

/-! ## Part 4: Scoped Lexical Symbol Resolution & Visibility Hygiene -/

structure SymbolEntry where
  name        : List Char
  symId       : Nat
  ownerModule : Nat
  isPublic    : Bool
  deriving DecidableEq, Repr

abbrev ScopeFrame := List SymbolEntry
abbrev ScopeStack := List ScopeFrame -- head is innermost lexical scope

/-- Visibility rule: a symbol is accessible from `currentMod` iff it is public
or defined in `currentMod`. -/
def isVisibleFrom (currentMod : Nat) (e : SymbolEntry) : Bool :=
  e.isPublic || (e.ownerModule == currentMod)

def resolveInFrame (currentMod : Nat) (target : List Char) :
    ScopeFrame → Option SymbolEntry
  | [] => none
  | e :: rest =>
    if e.name == target && isVisibleFrom currentMod e then
      some e
    else
      resolveInFrame currentMod target rest

def resolveInStack (currentMod : Nat) (target : List Char) :
    ScopeStack → Option SymbolEntry
  | [] => none
  | frame :: outer =>
    match resolveInFrame currentMod target frame with
    | some e => some e
    | none => resolveInStack currentMod target outer

structure ResolvedLink where
  ref   : ScannedRef
  entry : SymbolEntry
  deriving DecidableEq, Repr

/-- End-to-end doc-comment cross-reference pipeline: scan events with hygiene
filtering, then resolve each emitted reference against the active `ScopeStack`. -/
def scanAndResolve (currentMod : Nat) (stack : ScopeStack)
    (evs : List DocEvent) : List ResolvedLink :=
  (runScanner initScanner evs).emitted.filterMap fun r =>
    match resolveInStack currentMod r.target stack with
    | some e => some { ref := r, entry := e }
    | none => none

theorem resolveInFrame_sound (currentMod : Nat) (target : List Char)
    (frame : ScopeFrame) (e : SymbolEntry)
    (h : resolveInFrame currentMod target frame = some e) :
    e ∈ frame ∧ e.name = target ∧ isVisibleFrom currentMod e = true := by
  induction frame with
  | nil =>
    simp [resolveInFrame] at h
  | cons x rest ih =>
    simp only [resolveInFrame] at h
    by_cases hcond : (x.name == target && isVisibleFrom currentMod x) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact ⟨List.mem_cons_self .., hcond.1, hcond.2⟩
    · have hfalse : (x.name == target && isVisibleFrom currentMod x) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨hmem, hname, hvis⟩
      exact ⟨List.mem_cons_of_mem _ hmem, hname, hvis⟩

theorem resolveInStack_sound (currentMod : Nat) (target : List Char)
    (stack : ScopeStack) (e : SymbolEntry)
    (h : resolveInStack currentMod target stack = some e) :
    (∃ frame ∈ stack, e ∈ frame) ∧
    e.name = target ∧
    (e.isPublic = true ∨ e.ownerModule = currentMod) := by
  induction stack with
  | nil =>
    simp [resolveInStack] at h
  | cons frame outer ih =>
    simp only [resolveInStack] at h
    cases hfr : resolveInFrame currentMod target frame with
    | some x =>
      simp only [hfr, Option.some.injEq] at h
      subst h
      rcases resolveInFrame_sound currentMod target frame x hfr with ⟨hmem, hname, hvis⟩
      unfold isVisibleFrom at hvis
      simp only [Bool.or_eq_true, beq_iff_eq] at hvis
      exact ⟨⟨frame, List.mem_cons_self .., hmem⟩, hname, hvis⟩
    | none =>
      simp only [hfr] at h
      rcases ih h with ⟨⟨f, hf, hmem⟩, hname, hvis⟩
      exact ⟨⟨f, List.mem_cons_of_mem _ hf, hmem⟩, hname, hvis⟩

/-- Innermost lexical scope strictly shadows outer frames when a visible match
exists in the inner frame. -/
theorem resolveInStack_innermost_shadowing (currentMod : Nat) (target : List Char)
    (inner : ScopeFrame) (outer : ScopeStack) (e : SymbolEntry)
    (hinner : resolveInFrame currentMod target inner = some e) :
    resolveInStack currentMod target (inner :: outer) = some e := by
  simp [resolveInStack, hinner]

/-- Visibility hygiene: a private symbol owned by a foreign module is never
returned by `resolveInStack`. -/
theorem resolveInStack_blocks_foreign_private (currentMod : Nat) (target : List Char)
    (stack : ScopeStack) (e : SymbolEntry)
    (hpriv : e.isPublic = false) (hforeign : e.ownerModule ≠ currentMod) :
    resolveInStack currentMod target stack ≠ some e := by
  intro hres
  rcases resolveInStack_sound currentMod target stack e hres with ⟨_, _, hvis⟩
  rcases hvis with hpub | hsame
  · rw [hpriv] at hpub
    cases hpub
  · exact hforeign hsame

/-- Resolution is deterministic. -/
theorem resolveInStack_deterministic (currentMod : Nat) (target : List Char)
    (stack : ScopeStack) (e1 e2 : SymbolEntry)
    (h1 : resolveInStack currentMod target stack = some e1)
    (h2 : resolveInStack currentMod target stack = some e2) :
    e1 = e2 := by
  rw [h1] at h2
  exact Option.some.inj h2

/-- End-to-end soundness & hygiene theorem: every `ResolvedLink` produced by
`scanAndResolve` originates from an emitted `ScannedRef` that passed all
scanner hygiene invariants (outside fences, valid symbol grammar, not a
markdown link, not an array index, not escaped/inline-code) and resolves to a
visible symbol in `stack` with matching name. -/
theorem scanAndResolve_sound (currentMod : Nat) (stack : ScopeStack)
    (evs : List DocEvent) (link : ResolvedLink)
    (hlink : link ∈ scanAndResolve currentMod stack evs) :
    RefHygieneValid link.ref ∧
    (∃ frame ∈ stack, link.entry ∈ frame) ∧
    link.entry.name = link.ref.target ∧
    (link.entry.isPublic = true ∨ link.entry.ownerModule = currentMod) := by
  unfold scanAndResolve at hlink
  rw [List.mem_filterMap] at hlink
  rcases hlink with ⟨r, hrMem, hmap⟩
  cases hres : resolveInStack currentMod r.target stack with
  | none =>
    simp [hres] at hmap
  | some e =>
    simp only [hres, Option.some.injEq] at hmap
    subst hmap
    have hhyg : RefHygieneValid r := runScanner_hygiene_sound evs r hrMem
    have hsol := resolveInStack_sound currentMod r.target stack e hres
    exact ⟨hhyg, hsol⟩

/-! ## Part 5: Negative Counterexample Theorems -/

private def sampleCtxClean : BracketContext :=
  { isEscaped := false
  , inInlineCode := false
  , prevIsArrayBase := false
  , onlyWsBefore := false
  , afterChar := some ' ' }

private def sampleStack : ScopeStack :=
  [ [ { name := ['P', 'a', 'r', 's', 'e', 'r', '.', 'p', 'a', 'r', 's', 'e'], symId := 101, ownerModule := 1, isPublic := true }
    , { name := ['i', 'd', 'x'],          symId := 102, ownerModule := 1, isPublic := true }
    , { name := ['s', 'e', 'c', 'r', 'e', 't'],       symId := 103, ownerModule := 2, isPublic := false } ]
  , [ { name := ['P', 'a', 'r', 's', 'e', 'r', '.', 'p', 'a', 'r', 's', 'e'], symId := 201, ownerModule := 1, isPublic := true }
    , { name := ['#', 'o', 'k'],          symId := 202, ownerModule := 1, isPublic := true } ] ]

/-- Counterexample 1: Markdown inline link `[Parser.parse](https://example.com)`
must NOT resolve to any symbol even when `Parser.parse` is in scope. -/
theorem neg_markdown_inline_link_not_resolved :
    scanAndResolve 1 sampleStack
      [ .bracketCandidate 1 4 .itemDoc ['P', 'a', 'r', 's', 'e', 'r', '.', 'p', 'a', 'r', 's', 'e']
          { sampleCtxClean with afterChar := some '(' } ] = [] := by
  rfl

/-- Counterexample 2: Markdown reference link `[Parser.parse][ref]` and
reference definition `[Parser.parse]: https://example.com` must NOT resolve. -/
theorem neg_markdown_ref_link_and_def_not_resolved :
    scanAndResolve 1 sampleStack
      [ .bracketCandidate 1 4 .itemDoc ['P', 'a', 'r', 's', 'e', 'r', '.', 'p', 'a', 'r', 's', 'e']
          { sampleCtxClean with afterChar := some '[' }
      , .bracketCandidate 2 0 .itemDoc ['P', 'a', 'r', 's', 'e', 'r', '.', 'p', 'a', 'r', 's', 'e']
          { sampleCtxClean with onlyWsBefore := true, afterChar := some ':' } ] = [] := by
  rfl

/-- Counterexample 3: Identifier array index `arr[idx]` must NOT resolve even
though `idx` is a public symbol in scope. -/
theorem neg_array_index_ident_not_resolved :
    scanAndResolve 1 sampleStack
      [ .bracketCandidate 3 7 .itemDoc ['i', 'd', 'x']
          { sampleCtxClean with prevIsArrayBase := true } ] = [] := by
  rfl

/-- Counterexample 4: Numeric array index `[0]` or `[42]` is rejected even
without a preceding array base character. -/
theorem neg_numeric_array_index_rejected :
    isValidSymbolRef ['0'] = false ∧
    isValidSymbolRef ['4', '2'] = false ∧
    isHygieneEligible sampleCtxClean ['4', '2'] = false := by
  decide

/-- Counterexample 5: A `[Parser.parse]` inside a fenced code block (including
after an invalid shorter closing fence and a mismatched `~~~` delimiter) must
NOT resolve. -/
theorem neg_fenced_code_block_not_resolved :
    scanAndResolve 1 sampleStack
      [ .fenceDelimiter .backtick 4 (by omega)
      , .fenceDelimiter .backtick 3 (by omega) -- too short to close width 4
      , .fenceDelimiter .tilde 4 (by omega)    -- wrong delimiter kind
      , .bracketCandidate 5 2 .itemDoc ['P', 'a', 'r', 's', 'e', 'r', '.', 'p', 'a', 'r', 's', 'e'] sampleCtxClean
      , .fenceDelimiter .backtick 4 (by omega) ] = [] := by
  rfl

/-- Counterexample 6: A private symbol `secret` owned by module 2 is NOT leaked
when resolving from module 1. -/
theorem neg_foreign_private_symbol_not_leaked :
    scanAndResolve 1 sampleStack
      [ .bracketCandidate 6 4 .itemDoc ['s', 'e', 'c', 'r', 'e', 't'] sampleCtxClean ] = [] := by
  rfl

/-- Naive resolver omitting visibility checks (for negative-control separation). -/
def naiveResolveInFrame (target : List Char) : ScopeFrame → Option SymbolEntry
  | [] => none
  | e :: rest =>
    if e.name == target then some e else naiveResolveInFrame target rest

/-- Counterexample 7 (separation theorem): Without `isVisibleFrom`, a naive
resolver leaks foreign private symbol `secret` (owned by module 2) to module 1,
whereas `resolveInStack` strictly blocks it. -/
theorem neg_naive_resolver_leaks_foreign_private :
    (∃ e, naiveResolveInFrame ['s', 'e', 'c', 'r', 'e', 't']
            [ { name := ['s', 'e', 'c', 'r', 'e', 't'], symId := 103, ownerModule := 2, isPublic := false } ]
          = some e ∧ e.isPublic = false ∧ e.ownerModule ≠ 1) ∧
    resolveInStack 1 ['s', 'e', 'c', 'r', 'e', 't'] sampleStack = none := by
  refine ⟨⟨{ name := ['s', 'e', 'c', 'r', 'e', 't'], symId := 103, ownerModule := 2, isPublic := false },
           rfl, rfl, by decide⟩, rfl⟩

/-! ## Part 6: Concrete Executable Positive Witnesses (`rfl` / `decide`) -/

/-- Mixed realistic doc comment containing:
1. Valid `[Parser.parse]` (resolves to innermost shadowing `symId = 101`, NOT 201),
2. Excluded Markdown link `[Parser.parse](url)`,
3. Excluded array index `buf[idx]`,
4. Excluded fenced code block containing `[#ok]`,
5. Valid `[#ok]` after the fence properly closes (resolves to `symId = 202`),
6. Excluded inline code `` `[idx]` `` and escaped `\[idx]`,
7. Excluded foreign private `[secret]`. -/
theorem witness_mixed_doc_comment_exact :
    (scanAndResolve 1 sampleStack
      [ .bracketCandidate 1 4 .itemDoc ['P', 'a', 'r', 's', 'e', 'r', '.', 'p', 'a', 'r', 's', 'e'] sampleCtxClean
      , .bracketCandidate 2 4 .itemDoc ['P', 'a', 'r', 's', 'e', 'r', '.', 'p', 'a', 'r', 's', 'e']
          { sampleCtxClean with afterChar := some '(' }
      , .bracketCandidate 3 8 .itemDoc ['i', 'd', 'x']
          { sampleCtxClean with prevIsArrayBase := true }
      , .fenceDelimiter .backtick 3 (by omega)
      , .bracketCandidate 5 2 .itemDoc ['#', 'o', 'k'] sampleCtxClean
      , .fenceDelimiter .backtick 3 (by omega)
      , .bracketCandidate 7 4 .moduleDoc ['#', 'o', 'k'] sampleCtxClean
      , .bracketCandidate 8 4 .itemDoc ['i', 'd', 'x']
          { sampleCtxClean with inInlineCode := true }
      , .bracketCandidate 9 4 .itemDoc ['i', 'd', 'x']
          { sampleCtxClean with isEscaped := true }
      , .bracketCandidate 10 4 .itemDoc ['s', 'e', 'c', 'r', 'e', 't'] sampleCtxClean
      ]).map (fun l => (l.ref.line, l.entry.symId))
    = [(1, 101), (7, 202)] := by
  rfl

/-- Executable grammar witnesses covering valid forms (`ident`, `Type.field`,
`Type::field`, `#atom`) and invalid forms (`""`, `"0"`, `"Foo."`, `"Foo::"`,
`"Foo:bar"`, `"#"`). -/
theorem witness_symbol_grammar_cases :
    isValidSymbolRef ['p', 'a', 'r', 's', 'e'] = true ∧
    isValidSymbolRef ['P', 'a', 'r', 's', 'e', 'r', '.', 'p', 'a', 'r', 's', 'e'] = true ∧
    isValidSymbolRef ['P', 'a', 'r', 's', 'e', 'r', ':', ':', 'p', 'a', 'r', 's', 'e'] = true ∧
    isValidSymbolRef ['#', 'o', 'k', '_', '1'] = true ∧
    isValidSymbolRef [] = false ∧
    isValidSymbolRef ['0'] = false ∧
    isValidSymbolRef ['F', 'o', 'o', '.'] = false ∧
    isValidSymbolRef ['F', 'o', 'o', ':', ':'] = false ∧
    isValidSymbolRef ['F', 'o', 'o', ':', 'b', 'a', 'r'] = false ∧
    isValidSymbolRef ['#'] = false := by
  decide

/-! ## Part 7: Master Soundness & Hygiene Theorem -/

/-- Master theorem packaging all core soundness and hygiene guarantees for
ZedC's `[symbol]` doc-comment cross-reference resolution. -/
theorem master_lsp_doc_comment_symbol_resolution_sound :
    -- (1) Numeric array indices are disjoint from valid symbol references
    (∀ cs, isNumericIndex cs = true → isValidSymbolRef cs = false) ∧
    -- (2) Open fenced code blocks cannot emit references until properly closed
    (∀ evs st k w hge,
      st.fence = .openFence k w hge →
      (∀ ev ∈ evs, NotMatchingFenceClose k w ev) →
      runScanner st evs = st) ∧
    -- (3) Markdown links, array indices, and inline/escaped brackets are excluded
    (∀ st line col kind target ctx,
      (isMarkdownLink ctx = true ∨ isArrayIndex ctx target = true ∨
       isCodeOrEscapeExcluded ctx = true) →
      (stepScanner st (.bracketCandidate line col kind target ctx)).emitted = st.emitted) ∧
    -- (4) Foreign private symbols are never leaked by scoped resolution
    (∀ currentMod target stack e,
      e.isPublic = false → e.ownerModule ≠ currentMod →
      resolveInStack currentMod target stack ≠ some e) ∧
    -- (5) End-to-end scan-and-resolve soundness & hygiene
    (∀ currentMod stack evs link,
      link ∈ scanAndResolve currentMod stack evs →
      RefHygieneValid link.ref ∧
      (∃ frame ∈ stack, link.entry ∈ frame) ∧
      link.entry.name = link.ref.target ∧
      (link.entry.isPublic = true ∨ link.entry.ownerModule = currentMod)) := by
  refine ⟨numericIndex_not_validSymbolRef, ?_, ?_, ?_, ?_⟩
  · intro evs st k w hge hf hno
    exact runScanner_open_fence_no_emit evs st k w hge hf hno
  · intro st line col kind target ctx hexcl
    rcases hexcl with h | h | h
    · exact stepScanner_markdown_link_excluded st line col kind target ctx h
    · exact stepScanner_array_index_excluded st line col kind target ctx h
    · exact stepScanner_inline_or_escaped_excluded st line col kind target ctx h
  · intro currentMod target stack e hpriv hforeign
    exact resolveInStack_blocks_foreign_private currentMod target stack e hpriv hforeign
  · intro currentMod stack evs link hlink
    exact scanAndResolve_sound currentMod stack evs link hlink

end ZedVerify.W91.LspDocCommentSymbolResolutionSound
