/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  ZedDoc `[param]` / `[Symbol]` Resolution in LSP (F12 / Hover / DocumentLink) & HTML Docgen
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/LspDocLinkResolveSound.lean
  Mirrors:
    - zed/selfhost/lsp/doc_links_types.zed
    - zed/selfhost/lsp/doc_links_parse.zed
    - zed/selfhost/lsp/doc_links_scope.zed
    - zed/selfhost/lsp/doc_links_resolve.zed
    - zed/selfhost/driver/doc_site/links.zed
    - zed/selfhost/zedc/doc_gen_links.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Character Predicates, Target Validation & Doc-Line Classification
      - `isIdentStart`, `isIdentCont`, `isValidTargetChars`, `isValidTarget`
      - `DocCommentKind` (`itemDoc` for `///`, `moduleDoc` for `//!`)
      - `classifyDocLineChars` (rejects `////` and non-doc lines)
      - `isFenceToggleChars` (recognizes ` ``` ` and `~~~` fence delimiters)

    Part 2 — Structurally Recursive Scanner Semantics & Universal Exclusion Theorems
      - `takeBacktickRun`, `skipCodeSpanBody`, `skipUntilChar`, `scanBracketInner`
      - `scanLineChars`, `scanDocLines`, `findDocLinkAtPos`
      - Determinism of scanning & cursor lookup
      - Universal exclusion of inline code spans (arbitrary backtick width `w ≥ 1`)
      - Universal exclusion of fenced code blocks (` ``` ` and `~~~`, fence reset on non-doc lines)
      - Universal exclusion of Markdown inline URLs `[text](url)`, reference links `[text][ref]`,
        and reference definitions `[ref]: url`
      - Universal exclusion of escaped brackets `\[...`
      - Validity invariant: every emitted occurrence has a valid target & well-formed span

    Part 3 — LSP Scope Resolution, Cross-Endpoint Coherence & Non-Leakage
      - `SymKind`, `DocSymbolEntry`, `DocDeclScope`, `DocImportEntry`, `DocModuleScope`
      - `resolveDocLinkSymbol`, `resolveDocLinkAtPos` (F12 + Hover), `collectDocLinksInSource`
        (DocumentLink)
      - Determinism of all three LSP endpoints
      - Cross-endpoint coherence: F12, Hover, and DocumentLink agree on URI, line, col, signature
      - Zero parameter/field leakage to module docs (`//!`) and out-of-window item docs
      - Zero private (`isLocal = true`) symbol leakage cross-module (qualified & unqualified)
      - Strict lexical precedence (`param > field > top-level > selective import > unit alias`)

    Part 4 — HTML Docgen Link Index, Anchors & Path-Safety Soundness
      - `HtmlItemKind`, `HtmlDocItem`, `HtmlDocModule`, `HtmlLinkIndex`, `HtmlResolvedLink`
      - `htmlLinkIndexBuild` (filters out `isLocal = true` items), `htmlLinkIndexResolve`
      - Determinism of HTML docgen index construction & link resolution
      - Zero parameter/type-param/field leakage to module docs (`ctx.item = none`)
      - Zero private symbol leakage cross-module in HTML docgen
      - `safePathSegmentChars` / `safePathSegment` path-safety: non-empty, ASCII `[A-Za-z0-9_.-]`,
        zero consecutive dots (`..`), zero unsafe HTML/XSS characters

    Part 5 — Unified LSP ↔ HTML Docgen Parity & End-to-End Soundness Bundle
      - `lsp_html_moduleDoc_param_isolation_parity`
      - `lsp_html_private_encapsulation_parity`

    Part 6 — Concrete Executable/Decidable Negative-Control Counterexamples (`¬ ...`)
      - 9 kernel-decidable counterexamples proving dropping each key precondition breaks soundness.

    Part 7 — Kernel-Checked Executable Witnesses (`decide`)
-/

namespace ZedVerify.LspDocLinkResolveSound

/-! ============================================================================
    Part 1: Character Predicates, Target Validation & Doc-Line Classification
    ============================================================================ -/

/-- ASCII identifier start (`A-Z`, `a-z`, `_`), mirroring `doc_links_parse.zed:74`. -/
def isIdentStart (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '_'

/-- ASCII identifier continuation (`A-Z`, `a-z`, `0-9`, `_`), mirroring `doc_links_parse.zed:79`. -/
def isIdentCont (c : Char) : Bool :=
  isIdentStart c || ('0' ≤ c && c ≤ '9')

/-- ASCII horizontal whitespace (`' '` or `'\t'`). -/
def isHorizWs (c : Char) : Bool :=
  c == ' ' || c == '\t'

/-- Strips leading horizontal whitespace. -/
def dropHorizWs : List Char → List Char
  | c :: cs => if isHorizWs c then dropHorizWs cs else c :: cs
  | [] => []

/-- ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`). -/
def isAsciiWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Strips leading ASCII whitespace (modeling `str_trim` prefix). -/
def dropLeadingWs : List Char → List Char
  | c :: cs => if isAsciiWs c then dropLeadingWs cs else c :: cs
  | [] => []

/-- Validates remaining characters of a `#atom` target after `#` and first ident char. -/
def isValidAtomTail : List Char → Bool
  | [] => true
  | c :: cs => isIdentCont c && isValidAtomTail cs

/-- Validates a dotted identifier path `ident(.ident)*` with `segStart` tracking whether
    the next character must begin a new segment. -/
def isValidPathAux (segStart : Bool) : List Char → Bool
  | [] => !segStart
  | c :: cs =>
    if c == '.' then
      if segStart then false else isValidPathAux true cs
    else if segStart then
      if isIdentStart c then isValidPathAux false cs else false
    else
      if isIdentCont c then isValidPathAux false cs else false

/-- Validates a candidate ZedDoc target (`ident`, `a.b.c`, or `#atom`),
    mirroring `is_valid_doc_link_target` in `doc_links_parse.zed:123`. -/
def isValidTargetChars : List Char → Bool
  | [] => false
  | '#' :: c :: cs => isIdentStart c && isValidAtomTail cs
  | '#' :: [] => false
  | cs => isValidPathAux true cs

/-- String-level wrapper for `isValidTargetChars`. -/
def isValidTarget (s : String) : Bool :=
  isValidTargetChars s.toList

theorem isValidTargetChars_nil : isValidTargetChars [] = false := rfl

theorem isValidTargetChars_hash_only : isValidTargetChars ['#'] = false := rfl

theorem isValidTargetChars_leading_dot (cs : List Char) :
    isValidTargetChars ('.' :: cs) = false := by
  simp [isValidTargetChars, isValidPathAux]

theorem isValidTargetChars_nonempty {cs : List Char} (h : isValidTargetChars cs = true) :
    cs ≠ [] := by
  intro hnil; subst hnil; simp [isValidTargetChars] at h

/-- Doc-comment attachment kind (`///` item doc vs. `//!` module doc). -/
inductive DocCommentKind where
  | itemDoc
  | moduleDoc
  deriving DecidableEq, Repr

/-- Classifies a source line into `(DocCommentKind, bodyChars)` or `none`,
    mirroring `classify_doc_line` in `doc_links_parse.zed:167`.
    Explicitly rejects `////` comments as non-doc lines. -/
def classifyDocLineChars (cs : List Char) : Option (DocCommentKind × List Char) :=
  match dropHorizWs cs with
  | '/' :: '/' :: '/' :: '/' :: _ => none
  | '/' :: '/' :: '/' :: rest => some (.itemDoc, rest)
  | '/' :: '/' :: '!' :: rest => some (.moduleDoc, rest)
  | _ => none

/-- Recognizes fenced code block opening/closing delimiters (` ``` ` or `~~~`),
    mirroring `is_fence_toggle` in `doc_links_parse.zed:183`. -/
def isFenceToggleChars (body : List Char) : Bool :=
  match dropLeadingWs body with
  | '`' :: '`' :: '`' :: _ => true
  | '~' :: '~' :: '~' :: _ => true
  | _ => false

theorem classifyDocLineChars_four_slashes (rest : List Char) :
    classifyDocLineChars ('/' :: '/' :: '/' :: '/' :: rest) = none := by
  simp [classifyDocLineChars, dropHorizWs, isHorizWs]

theorem classifyDocLineChars_itemDoc (rest : List Char) (h : ∀ r, rest ≠ '/' :: r) :
    classifyDocLineChars ('/' :: '/' :: '/' :: rest) = some (.itemDoc, rest) := by
  cases rest with
  | nil => simp [classifyDocLineChars, dropHorizWs, isHorizWs]
  | cons c cs =>
    have hc : c ≠ '/' := fun heq => h cs (heq ▸ rfl)
    have hdrop : dropHorizWs ('/' :: '/' :: '/' :: c :: cs) = '/' :: '/' :: '/' :: c :: cs := by
      simp [dropHorizWs, isHorizWs]
    unfold classifyDocLineChars
    rw [hdrop]
    split
    · rename_i r heq; cases heq; exact absurd rfl hc
    · rename_i r heq; cases heq; rfl
    · rename_i r heq; cases heq
    · rename_i _ h2 _; exact absurd rfl (h2 (c :: cs))

theorem classifyDocLineChars_moduleDoc (rest : List Char) :
    classifyDocLineChars ('/' :: '/' :: '!' :: rest) = some (.moduleDoc, rest) := by
  simp [classifyDocLineChars, dropHorizWs, isHorizWs]

theorem isFenceToggleChars_backticks (rest : List Char) :
    isFenceToggleChars ('`' :: '`' :: '`' :: rest) = true := by
  simp [isFenceToggleChars, dropLeadingWs, isAsciiWs]

theorem isFenceToggleChars_tildes (rest : List Char) :
    isFenceToggleChars ('~' :: '~' :: '~' :: rest) = true := by
  simp [isFenceToggleChars, dropLeadingWs, isAsciiWs]

/-! ============================================================================
    Part 2: Structurally Recursive Scanner Operational Semantics & Exclusions
    ============================================================================ -/

/-- One parsed intra-doc `[target]` occurrence, mirroring `DocLinkOccurrence`
    in `doc_links_parse.zed:56`. -/
structure DocLinkOccurrence where
  target : String
  line : Nat
  startCol : Nat
  endCol : Nat
  kind : DocCommentKind
  docBlockEndLine : Int
  deriving DecidableEq, Repr

/-- Counts a leading run of backticks and returns `(count, remainingChars)`. -/
def takeBacktickRun : List Char → Nat × List Char
  | '`' :: cs =>
    let r := takeBacktickRun cs
    (r.1 + 1, r.2)
  | cs => (0, cs)

theorem takeBacktickRun_length_le : ∀ cs : List Char,
    (takeBacktickRun cs).2.length ≤ cs.length
  | [] => Nat.le_refl 0
  | c :: cs => by
    by_cases h : c = '`'
    · subst h; exact Nat.le_trans (takeBacktickRun_length_le cs) (Nat.le_succ _)
    · unfold takeBacktickRun
      split
      · rename_i _ heq; cases heq; exact absurd rfl h
      · exact Nat.le_refl _

/-- Structurally recursive inline code span body skipper (fuel-indexed on `Nat` for
    direct kernel evaluation via `decide`). -/
def skipCodeSpanBodyFuel (width : Nat) : Nat → List Char → Nat × List Char
  | 0, cs => (0, cs)
  | _, [] => (0, [])
  | fuel + 1, '`' :: cs =>
    let r := takeBacktickRun cs
    let runLen := r.1 + 1
    if runLen == width then
      (runLen, r.2)
    else
      let recRes := skipCodeSpanBodyFuel width fuel r.2
      (runLen + recRes.1, recRes.2)
  | fuel + 1, _ :: cs =>
    let recRes := skipCodeSpanBodyFuel width fuel cs
    (recRes.1 + 1, recRes.2)

def skipCodeSpanBody (width : Nat) (cs : List Char) : Nat × List Char :=
  skipCodeSpanBodyFuel width cs.length cs

/-- Advances past the first occurrence of `closeChar` (inclusive), or to end of line.
    Mirrors `skip_until_byte` in `doc_links_parse.zed:221`. -/
def skipUntilChar (closeChar : Char) : List Char → Nat × List Char
  | [] => (0, [])
  | c :: cs =>
    if c == closeChar then (1, cs)
    else
      let r := skipUntilChar closeChar cs
      (r.1 + 1, r.2)

theorem skipUntilChar_length_le (closeChar : Char) : ∀ cs : List Char,
    (skipUntilChar closeChar cs).2.length ≤ cs.length
  | [] => Nat.le_refl 0
  | c :: cs => by
    simp only [skipUntilChar]
    split
    · exact Nat.le_succ _
    · exact Nat.le_trans (skipUntilChar_length_le closeChar cs) (Nat.le_succ _)

/-- Collects candidate target characters inside `[...]` up to `]`, aborting on nested `[` or `` ` ``. -/
def scanBracketInner (acc : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c == ']' then some (acc.reverse, cs)
    else if c == '[' || c == '`' then none
    else scanBracketInner (c :: acc) cs

/-- Structurally recursive single-line ZedDoc scanner (fuel-indexed on `Nat` for
    direct kernel decidability), mirroring `scan_doc_line_links` in `doc_links_parse.zed:234`. -/
def scanLineCharsFuel (lineIdx : Nat) (kind : DocCommentKind) (docBlockEnd : Int) :
    Nat → Nat → List Char → List DocLinkOccurrence
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, col, '`' :: cs =>
    let r := takeBacktickRun cs
    let width := r.1 + 1
    let sp := skipCodeSpanBody width r.2
    scanLineCharsFuel lineIdx kind docBlockEnd fuel (col + width + sp.1) sp.2
  | _ + 1, _, '\\' :: [] => []
  | fuel + 1, col, '\\' :: _ :: cs =>
    scanLineCharsFuel lineIdx kind docBlockEnd fuel (col + 2) cs
  | fuel + 1, col, '[' :: cs =>
    match scanBracketInner [] cs with
    | none =>
      scanLineCharsFuel lineIdx kind docBlockEnd fuel (col + 1) cs
    | some (targetChars, afterClose) =>
      let targetLen := targetChars.length
      if targetLen == 0 then
        scanLineCharsFuel lineIdx kind docBlockEnd fuel (col + 1) cs
      else
        match afterClose with
        | '[' :: restAfter =>
          let sk := skipUntilChar ']' restAfter
          scanLineCharsFuel lineIdx kind docBlockEnd fuel (col + targetLen + 3 + sk.1) sk.2
        | '(' :: restAfter =>
          let sk := skipUntilChar ')' restAfter
          scanLineCharsFuel lineIdx kind docBlockEnd fuel (col + targetLen + 3 + sk.1) sk.2
        | ':' :: restAfter =>
          scanLineCharsFuel lineIdx kind docBlockEnd fuel (col + targetLen + 2) (':' :: restAfter)
        | otherAfter =>
          let emitted : List DocLinkOccurrence :=
            if isValidTargetChars targetChars then
              [{ target := String.ofList targetChars
                 line := lineIdx
                 startCol := col
                 endCol := col + targetLen + 2
                 kind := kind
                 docBlockEndLine := docBlockEnd }]
            else []
          emitted ++ scanLineCharsFuel lineIdx kind docBlockEnd fuel (col + targetLen + 2) otherAfter
  | fuel + 1, col, _ :: cs =>
    scanLineCharsFuel lineIdx kind docBlockEnd fuel (col + 1) cs

def scanLineChars (lineIdx : Nat) (kind : DocCommentKind) (docBlockEnd : Int)
    (col : Nat) (cs : List Char) : List DocLinkOccurrence :=
  scanLineCharsFuel lineIdx kind docBlockEnd cs.length col cs

/-- Computes the last contiguous `///` line index starting from `idx` in `lines`. -/
def findItemDocBlockEndRec : List (List Char) → Nat → Nat
  | [], cur => cur
  | ln :: lns, cur =>
    match classifyDocLineChars ln with
    | some (.itemDoc, _) => findItemDocBlockEndRec lns (cur + 1)
    | _ => cur

def findItemDocBlockEndAux (lines : List (List Char)) (idx : Nat) : Nat :=
  findItemDocBlockEndRec (lines.drop (idx + 1)) idx

/-- Scans all source lines with fenced-block state `inFence`, mirroring `scan_doc_links`
    in `doc_links_parse.zed:326`. -/
def scanDocLinesAux (allLines : List (List Char)) (lineIdx : Nat) (inFence : Bool) :
    List (List Char) → List DocLinkOccurrence
  | [] => []
  | ln :: rest =>
    match classifyDocLineChars ln with
    | none => scanDocLinesAux allLines (lineIdx + 1) false rest
    | some (kind, body) =>
      if isFenceToggleChars body then
        scanDocLinesAux allLines (lineIdx + 1) (!inFence) rest
      else if inFence then
        scanDocLinesAux allLines (lineIdx + 1) true rest
      else
        let blkEnd : Int :=
          match kind with
          | .itemDoc => Int.ofNat (findItemDocBlockEndAux allLines lineIdx)
          | .moduleDoc => -1
        let bodyStartCol := ln.length - body.length
        let found := scanLineChars lineIdx kind blkEnd bodyStartCol body
        found ++ scanDocLinesAux allLines (lineIdx + 1) false rest

def scanDocLines (lines : List (List Char)) : List DocLinkOccurrence :=
  scanDocLinesAux lines 0 false lines

/-- Finds the first link covering 0-based `(line, col)` (inclusive on both ends),
    mirroring `find_doc_link_at_pos` in `doc_links_parse.zed:366`. -/
def findLinkAtPosInList (line col : Nat) : List DocLinkOccurrence → Option DocLinkOccurrence
  | [] => none
  | lk :: rest =>
    if lk.line == line && lk.startCol ≤ col && col ≤ lk.endCol then some lk
    else findLinkAtPosInList line col rest

def findDocLinkAtPos (lines : List (List Char)) (line col : Nat) : Option DocLinkOccurrence :=
  findLinkAtPosInList line col (scanDocLines lines)

/-! --- Scanner Determinism & Universal Exclusion Theorems --- -/

theorem scanLineChars_deterministic (lineIdx : Nat) (kind : DocCommentKind) (blkEnd : Int)
    (col : Nat) (cs : List Char) :
    ∀ r₁ r₂,
      scanLineChars lineIdx kind blkEnd col cs = r₁ →
      scanLineChars lineIdx kind blkEnd col cs = r₂ →
      r₁ = r₂ := by
  intro r₁ r₂ h₁ h₂; rw [← h₁, ← h₂]

theorem scanDocLines_deterministic (lines : List (List Char)) :
    ∀ r₁ r₂, scanDocLines lines = r₁ → scanDocLines lines = r₂ → r₁ = r₂ := by
  intro r₁ r₂ h₁ h₂; rw [← h₁, ← h₂]

theorem findDocLinkAtPos_deterministic (lines : List (List Char)) (line col : Nat) :
    ∀ r₁ r₂,
      findDocLinkAtPos lines line col = r₁ →
      findDocLinkAtPos lines line col = r₂ →
      r₁ = r₂ := by
  intro r₁ r₂ h₁ h₂; rw [← h₁, ← h₂]

/-- Universal Escaped-Bracket Exclusion: `\[` skips the bracket and emits nothing for it,
    continuing directly on the suffix `cs` for any sufficient fuel `fuel + 1`. -/
theorem escaped_bracket_exclusion_sound (lineIdx : Nat) (kind : DocCommentKind) (blkEnd : Int)
    (fuel col : Nat) (cs : List Char) :
    scanLineCharsFuel lineIdx kind blkEnd (fuel + 1) col ('\\' :: '[' :: cs) =
      scanLineCharsFuel lineIdx kind blkEnd fuel (col + 2) cs := rfl

theorem takeBacktickRun_replicate_append (k : Nat) (rest : List Char)
    (hhead : ∀ r, rest ≠ '`' :: r) :
    takeBacktickRun (List.replicate k '`' ++ rest) = (k, rest) := by
  induction k with
  | zero =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      have hc : c ≠ '`' := fun heq => hhead cs (heq ▸ rfl)
      simp only [List.replicate, List.nil_append]
      unfold takeBacktickRun
      split
      · rename_i _ heq; cases heq; exact absurd rfl hc
      · rfl
  | succ k ih =>
    simp [List.replicate, takeBacktickRun, ih]

/-- Helper: `skipCodeSpanBodyFuel` skips any backtick-free inner payload `inner` followed by
    `width ≥ 1` closing backticks when `fuel ≥ inner.length + 1`. -/
theorem skipCodeSpanBodyFuel_skips_backtick_free (width : Nat) (hw : width ≥ 1)
    (inner rest : List Char)
    (hinner : ∀ c ∈ inner, c ≠ '`')
    (hrest : ∀ r, rest ≠ '`' :: r) :
    ∀ fuel, inner.length + 1 ≤ fuel →
      skipCodeSpanBodyFuel width fuel (inner ++ List.replicate width '`' ++ rest) =
        (inner.length + width, rest) := by
  induction inner with
  | nil =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      cases width with
      | zero => omega
      | succ k =>
        simp only [List.nil_append, List.length_nil, Nat.zero_add, List.replicate, List.cons_append]
        rw [skipCodeSpanBodyFuel]
        simp only [takeBacktickRun_replicate_append k rest hrest, beq_self_eq_true, ite_true]
  | cons c cs ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have hc : c ≠ '`' := hinner c (List.mem_cons_self ..)
      have hcs : ∀ x ∈ cs, x ≠ '`' := fun x hx => hinner x (List.mem_cons_of_mem _ hx)
      have hf : cs.length + 1 ≤ f := by simp only [List.length_cons] at hfuel; omega
      simp only [List.cons_append, List.length_cons]
      rw [skipCodeSpanBodyFuel]
      · rw [ih hcs f hf]; simp [Nat.add_assoc, Nat.add_comm]
      · exact hc

/-- Universal Inline Code Span Exclusion (arbitrary backtick width `w ≥ 1`):
    Any non-empty backtick-free inline code span `` `inner` ``, ``` ``inner`` ```, etc.
    (even when `inner` contains `[param]` or `[Symbol]`) emits ZERO links and resumes
    cleanly on `rest`. -/
theorem inline_code_span_exclusion_sound (lineIdx : Nat) (kind : DocCommentKind) (blkEnd : Int)
    (fuel col w : Nat) (hw : w ≥ 1) (inner rest : List Char)
    (hnonempty : inner ≠ [])
    (hinner : ∀ c ∈ inner, c ≠ '`')
    (hrest : ∀ r, rest ≠ '`' :: r) :
    scanLineCharsFuel lineIdx kind blkEnd (fuel + 1) col
      (List.replicate w '`' ++ inner ++ List.replicate w '`' ++ rest) =
      scanLineCharsFuel lineIdx kind blkEnd fuel (col + w + (inner.length + w)) rest := by
  cases w with
  | zero => omega
  | succ k =>
    have hhead : ∀ r, (inner ++ '`' :: List.replicate k '`' ++ rest) ≠ '`' :: r := by
      cases inner with
      | nil => exact absurd rfl hnonempty
      | cons c _ =>
        intro r heq
        simp only [List.cons_append] at heq
        cases heq
        exact hinner '`' (List.mem_cons_self ..) rfl
    have hrun := takeBacktickRun_replicate_append k
      (inner ++ '`' :: List.replicate k '`' ++ rest) hhead
    have hlen : inner.length + 1 ≤ (inner ++ List.replicate (k + 1) '`' ++ rest).length := by
      simp [List.length_append, List.length_replicate]; omega
    have hskip := skipCodeSpanBodyFuel_skips_backtick_free (k + 1) (Nat.succ_pos k)
      inner rest hinner hrest _ hlen
    simp only [List.replicate, List.cons_append, List.append_assoc] at hrun hskip ⊢
    rw [scanLineCharsFuel]
    simp only [hrun, skipCodeSpanBody, hskip]

theorem scanBracketInner_complete (acc label afterClose : List Char)
    (hclean : ∀ c ∈ label, c ≠ ']' ∧ c ≠ '[' ∧ c ≠ '`') :
    scanBracketInner acc (label ++ ']' :: afterClose) =
      some (acc.reverse ++ label, afterClose) := by
  induction label generalizing acc with
  | nil => simp [scanBracketInner]
  | cons c cs ih =>
    have hc := hclean c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x ≠ ']' ∧ x ≠ '[' ∧ x ≠ '`' :=
      fun x hx => hclean x (List.mem_cons_of_mem _ hx)
    have h1 : (c == ']') = false := beq_false_of_ne hc.1
    have h2 : (c == '[') = false := beq_false_of_ne hc.2.1
    have h3 : (c == '`') = false := beq_false_of_ne hc.2.2
    simp only [List.cons_append, scanBracketInner, h1, h2, h3, Bool.or_false,
      Bool.false_eq_true, ite_false]
    rw [ih (c :: acc) hcs]
    simp [List.reverse_cons, List.append_assoc]

theorem skipUntilChar_complete (closeChar : Char) (payload rest : List Char)
    (hclean : ∀ c ∈ payload, c ≠ closeChar) :
    skipUntilChar closeChar (payload ++ closeChar :: rest) = (payload.length + 1, rest) := by
  induction payload with
  | nil => simp [skipUntilChar]
  | cons c cs ih =>
    have hc : (c == closeChar) = false := beq_false_of_ne (hclean c (List.mem_cons_self ..))
    have hcs : ∀ x ∈ cs, x ≠ closeChar := fun x hx => hclean x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append, skipUntilChar, hc, Bool.false_eq_true, ite_false, List.length_cons]
    rw [ih hcs]

/-- Universal Markdown Inline URL Exclusion: `[label](url)` emits ZERO doc links and skips
    past the closing `)` for all non-empty `label` and `url`. -/
theorem markdown_inline_url_exclusion_sound (lineIdx : Nat) (kind : DocCommentKind) (blkEnd : Int)
    (fuel col : Nat) (label url rest : List Char)
    (hnonempty : label ≠ [])
    (hlabel : ∀ c ∈ label, c ≠ ']' ∧ c ≠ '[' ∧ c ≠ '`')
    (hurl : ∀ c ∈ url, c ≠ ')') :
    scanLineCharsFuel lineIdx kind blkEnd (fuel + 1) col
      ('[' :: (label ++ ']' :: '(' :: (url ++ ')' :: rest))) =
      scanLineCharsFuel lineIdx kind blkEnd fuel (col + label.length + 3 + (url.length + 1)) rest := by
  have hbr := scanBracketInner_complete [] label ('(' :: (url ++ ')' :: rest)) hlabel
  simp only [List.reverse_nil, List.nil_append] at hbr
  have hsk := skipUntilChar_complete ')' url rest hurl
  have hlen : (label.length == 0) = false := by
    cases label with
    | nil => exact absurd rfl hnonempty
    | cons _ _ => rfl
  simp only [scanLineCharsFuel, hbr, hlen, Bool.false_eq_true, ite_false, hsk]

/-- Universal Markdown Reference Link Exclusion: `[label][ref]` emits ZERO doc links and skips
    past the closing `]` of `[ref]`. -/
theorem markdown_ref_link_exclusion_sound (lineIdx : Nat) (kind : DocCommentKind) (blkEnd : Int)
    (fuel col : Nat) (label ref rest : List Char)
    (hnonempty : label ≠ [])
    (hlabel : ∀ c ∈ label, c ≠ ']' ∧ c ≠ '[' ∧ c ≠ '`')
    (href : ∀ c ∈ ref, c ≠ ']') :
    scanLineCharsFuel lineIdx kind blkEnd (fuel + 1) col
      ('[' :: (label ++ ']' :: '[' :: (ref ++ ']' :: rest))) =
      scanLineCharsFuel lineIdx kind blkEnd fuel (col + label.length + 3 + (ref.length + 1)) rest := by
  have hbr := scanBracketInner_complete [] label ('[' :: (ref ++ ']' :: rest)) hlabel
  simp only [List.reverse_nil, List.nil_append] at hbr
  have hsk := skipUntilChar_complete ']' ref rest href
  have hlen : (label.length == 0) = false := by
    cases label with
    | nil => exact absurd rfl hnonempty
    | cons _ _ => rfl
  simp only [scanLineCharsFuel, hbr, hlen, Bool.false_eq_true, ite_false, hsk]

/-- Universal Markdown Reference Definition Exclusion: `[ref]: url` emits ZERO doc links. -/
theorem markdown_ref_def_exclusion_sound (lineIdx : Nat) (kind : DocCommentKind) (blkEnd : Int)
    (fuel col : Nat) (label rest : List Char)
    (hnonempty : label ≠ [])
    (hlabel : ∀ c ∈ label, c ≠ ']' ∧ c ≠ '[' ∧ c ≠ '`') :
    scanLineCharsFuel lineIdx kind blkEnd (fuel + 1) col
      ('[' :: (label ++ ']' :: ':' :: rest)) =
      scanLineCharsFuel lineIdx kind blkEnd fuel (col + label.length + 2) (':' :: rest) := by
  have hbr := scanBracketInner_complete [] label (':' :: rest) hlabel
  simp only [List.reverse_nil, List.nil_append] at hbr
  have hlen : (label.length == 0) = false := by
    cases label with
    | nil => exact absurd rfl hnonempty
    | cons _ _ => rfl
  simp only [scanLineCharsFuel, hbr, hlen, Bool.false_eq_true, ite_false]

/-- Non-doc lines emit zero links and reset `inFence` to `false`. -/
theorem non_doc_line_resets_fence (allLines : List (List Char)) (lineIdx : Nat) (inFence : Bool)
    (ln : List Char) (rest : List (List Char))
    (hnon : classifyDocLineChars ln = none) :
    scanDocLinesAux allLines lineIdx inFence (ln :: rest) =
      scanDocLinesAux allLines (lineIdx + 1) false rest := by
  simp [scanDocLinesAux, hnon]

/-- A fence toggle line (` ``` ` or `~~~`) emits zero links and flips `inFence`. -/
theorem fence_toggle_line_emits_no_links (allLines : List (List Char)) (lineIdx : Nat)
    (inFence : Bool) (ln : List Char) (rest : List (List Char))
    (kind : DocCommentKind) (body : List Char)
    (hcls : classifyDocLineChars ln = some (kind, body))
    (htog : isFenceToggleChars body = true) :
    scanDocLinesAux allLines lineIdx inFence (ln :: rest) =
      scanDocLinesAux allLines (lineIdx + 1) (!inFence) rest := by
  simp [scanDocLinesAux, hcls, htog]

/-- Any doc lines inside an open fence (`inFence = true`) emit ZERO links. -/
theorem in_fence_body_lines_emit_no_links (allLines : List (List Char)) (bodyLines rest : List (List Char))
    (hbody : ∀ ln ∈ bodyLines, ∃ kind body,
      classifyDocLineChars ln = some (kind, body) ∧ isFenceToggleChars body = false) :
    ∀ lineIdx,
      scanDocLinesAux allLines lineIdx true (bodyLines ++ rest) =
        scanDocLinesAux allLines (lineIdx + bodyLines.length) true rest := by
  induction bodyLines with
  | nil => intro lineIdx; simp
  | cons ln lns ih =>
    intro lineIdx
    obtain ⟨kind, body, hcls, htog⟩ := hbody ln (List.mem_cons_self ..)
    have hlns : ∀ l ∈ lns, ∃ k b,
        classifyDocLineChars l = some (k, b) ∧ isFenceToggleChars b = false :=
      fun l hl => hbody l (List.mem_cons_of_mem _ hl)
    simp only [List.cons_append, scanDocLinesAux, hcls, htog, Bool.false_eq_true, ite_false,
      ite_true, List.length_cons]
    rw [ih hlns (lineIdx + 1)]
    have hadd : lineIdx + 1 + lns.length = lineIdx + (lns.length + 1) := by omega
    rw [hadd]

/-- Universal Fenced Code Block Exclusion:
    An entire fenced code block (`openFence :: bodyLines ++ closeFence :: rest`) inside a doc
    comment emits ZERO links and restores `inFence = false` for `rest`. -/
theorem fenced_block_exclusion_sound (allLines : List (List Char)) (lineIdx : Nat)
    (openFence closeFence : List Char) (bodyLines rest : List (List Char))
    (kOpen kClose : DocCommentKind) (bOpen bClose : List Char)
    (hOpenCls : classifyDocLineChars openFence = some (kOpen, bOpen))
    (hOpenTog : isFenceToggleChars bOpen = true)
    (hBody : ∀ ln ∈ bodyLines, ∃ k b,
      classifyDocLineChars ln = some (k, b) ∧ isFenceToggleChars b = false)
    (hCloseCls : classifyDocLineChars closeFence = some (kClose, bClose))
    (hCloseTog : isFenceToggleChars bClose = true) :
    scanDocLinesAux allLines lineIdx false (openFence :: (bodyLines ++ closeFence :: rest)) =
      scanDocLinesAux allLines (lineIdx + bodyLines.length + 2) false rest := by
  rw [fence_toggle_line_emits_no_links allLines lineIdx false openFence _ kOpen bOpen hOpenCls hOpenTog]
  simp only [Bool.not_false]
  rw [in_fence_body_lines_emit_no_links allLines bodyLines (closeFence :: rest) hBody (lineIdx + 1)]
  rw [fence_toggle_line_emits_no_links allLines (lineIdx + 1 + bodyLines.length) true closeFence rest kClose bClose hCloseCls hCloseTog]
  simp only [Bool.not_true]
  have hadd : lineIdx + 1 + bodyLines.length + 1 = lineIdx + bodyLines.length + 2 := by omega
  rw [hadd]

/-- Validity Invariant: every occurrence emitted by `scanLineCharsFuel` has a valid target
    (`isValidTarget lk.target = true`) and non-empty bracket span (`lk.startCol < lk.endCol`). -/
theorem scanLineCharsFuel_emits_valid_targets (lineIdx : Nat) (kind : DocCommentKind) (blkEnd : Int) :
    ∀ (fuel col : Nat) (cs : List Char) (lk : DocLinkOccurrence),
      lk ∈ scanLineCharsFuel lineIdx kind blkEnd fuel col cs →
      isValidTarget lk.target = true ∧ lk.startCol < lk.endCol ∧ lk.kind = kind ∧ lk.line = lineIdx := by
  intro fuel
  induction fuel with
  | zero => intro col cs lk h; simp [scanLineCharsFuel] at h
  | succ f ih =>
    intro col cs lk h
    cases cs with
    | nil => simp [scanLineCharsFuel] at h
    | cons c tail =>
      by_cases hcBt : c = '`'
      · subst hcBt
        simp only [scanLineCharsFuel] at h
        exact ih _ _ lk h
      · by_cases hcBs : c = '\\'
        · subst hcBs
          cases tail with
          | nil => simp [scanLineCharsFuel] at h
          | cons _ tail2 =>
            simp only [scanLineCharsFuel] at h
            exact ih _ _ lk h
        · by_cases hcLb : c = '['
          · subst hcLb
            simp only [scanLineCharsFuel] at h
            split at h
            · exact ih _ _ lk h
            · rename_i tc _ _
              split at h
              · exact ih _ _ lk h
              · split at h
                · exact ih _ _ lk h
                · exact ih _ _ lk h
                · exact ih _ _ lk h
                · rw [List.mem_append] at h
                  cases h with
                  | inl hleft =>
                    by_cases hval : isValidTargetChars tc = true
                    · simp only [hval, ite_true, List.mem_singleton] at hleft
                      subst hleft
                      refine ⟨?_, by dsimp; omega, rfl, rfl⟩
                      simp [isValidTarget, String.toList_ofList, hval]
                    · simp [hval] at hleft
                  | inr hright => exact ih _ _ lk hright
          · rw [scanLineCharsFuel] at h
            · exact ih _ _ lk h
            · exact hcBt
            · intro h1 _; exact hcBs h1
            · intro _ _ h1 _; exact hcBs h1
            · exact hcLb

theorem scanDocLinesAux_emits_valid_targets (allLines : List (List Char)) :
    ∀ (lineIdx : Nat) (inFence : Bool) (rem : List (List Char)) (lk : DocLinkOccurrence),
      lk ∈ scanDocLinesAux allLines lineIdx inFence rem →
      isValidTarget lk.target = true ∧ lk.startCol < lk.endCol := by
  intro lineIdx inFence rem
  induction rem generalizing lineIdx inFence with
  | nil => intro lk h; simp [scanDocLinesAux] at h
  | cons ln rest ih =>
    intro lk h
    simp only [scanDocLinesAux] at h
    cases hcls : classifyDocLineChars ln with
    | none => rw [hcls] at h; exact ih (lineIdx + 1) false lk h
    | some pair =>
      rcases pair with ⟨kind, body⟩
      rw [hcls] at h; dsimp only at h
      by_cases htog : isFenceToggleChars body = true
      · simp only [htog, ite_true] at h; exact ih (lineIdx + 1) (!inFence) lk h
      · simp only [htog, Bool.false_eq_true, ite_false] at h
        cases inFence with
        | true => simp only [ite_true] at h; exact ih (lineIdx + 1) true lk h
        | false =>
          simp only [Bool.false_eq_true, ite_false, List.mem_append] at h
          cases h with
          | inl hleft =>
            have hv := scanLineCharsFuel_emits_valid_targets lineIdx kind _ _ _ body lk hleft
            exact ⟨hv.1, hv.2.1⟩
          | inr hright => exact ih (lineIdx + 1) false lk hright

theorem scanDocLines_emits_valid_targets (lines : List (List Char)) (lk : DocLinkOccurrence)
    (hmem : lk ∈ scanDocLines lines) :
    isValidTarget lk.target = true ∧ lk.startCol < lk.endCol :=
  scanDocLinesAux_emits_valid_targets lines 0 false lines lk hmem

/-! ============================================================================
    Part 3: LSP Scope Resolution, Cross-Endpoint Coherence & Non-Leakage
    ============================================================================ -/

/-- Symbol kind classification matching `doc_links_types.zed:12`. -/
inductive SymKind where
  | parameter | field | atom | func | method | structDecl
  | typeAlias | iface | law | proof | constDecl | imported | moduleAlias
  deriving DecidableEq, Repr

/-- Resolved in-scope symbol entry, mirroring `DocSymbolEntry` in `doc_links_types.zed:24`. -/
structure DocSymbolEntry where
  name : String
  kind : SymKind
  signatureLine : String
  docSummary : Option String
  uri : String
  line : Nat
  col : Nat
  startByte : Nat
  endByte : Nat
  isLocal : Bool
  deriving DecidableEq, Repr

/-- Per-declaration local scope, mirroring `DocDeclScope` in `doc_links_types.zed:47`. -/
structure DocDeclScope where
  declStartLine : Nat
  declEndLine : Nat
  name : String
  params : List DocSymbolEntry
  fields : List DocSymbolEntry
  atoms : List DocSymbolEntry
  deriving DecidableEq, Repr

/-- Extracted `import` entry, mirroring `DocImportEntry` in `doc_links_types.zed:66`. -/
structure DocImportEntry where
  isSelective : Bool
  modulePath : List String
  itemName : String
  line : Nat
  col : Nat
  startByte : Nat
  endByte : Nat
  deriving DecidableEq, Repr

/-- Full module symbol scope, mirroring `DocModuleScope` in `doc_links_types.zed:85`. -/
structure DocModuleScope where
  uri : String
  decls : List DocDeclScope
  topSymbols : List (String × DocSymbolEntry)
  qualifiedSymbols : List (String × DocSymbolEntry)
  atoms : List (String × DocSymbolEntry)
  imports : List DocImportEntry
  deriving DecidableEq, Repr

/-- Resolved LSP Hover payload (`doc_links_resolve.zed:34`). -/
structure DocLinkHover where
  name : String
  kind : SymKind
  markdown : String
  deriving DecidableEq, Repr

/-- Resolved LSP F12 definition location (`doc_links_resolve.zed:50`). -/
structure DocLinkLocation where
  uri : String
  line : Nat
  col : Nat
  startByte : Nat
  endByte : Nat
  deriving DecidableEq, Repr

/-- Resolved LSP `textDocument/documentLink` item (`doc_links_resolve.zed:62`). -/
structure DocLinkItem where
  line : Nat
  startCol : Nat
  endCol : Nat
  targetUri : String
  targetLine : Nat
  targetCol : Nat
  tooltip : String
  deriving DecidableEq, Repr

def MAX_ANNOT_GAP_LINES : Nat := 6

def lookupMap {α : Type} : List (String × α) → String → Option α
  | [], _ => none
  | (k, v) :: rest, key => if k == key then some v else lookupMap rest key

def findSymInList (want : String) : List DocSymbolEntry → Option DocSymbolEntry
  | [] => none
  | e :: rest => if e.name == want then some e else findSymInList want rest

def joinStr (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinStr sep xs

def formatSymbolHoverMd (sigLine : String) (docSummary : Option String) : String :=
  let base := "```zed\n" ++ sigLine ++ "\n```"
  match docSummary with
  | none => base
  | some doc => base ++ "\n\n" ++ doc

def findOwnerDeclInList (minLn maxLn : Nat) : List DocDeclScope → Option DocDeclScope
  | [] => none
  | d :: rest =>
    if minLn ≤ d.declStartLine && d.declStartLine ≤ maxLn then some d
    else findOwnerDeclInList minLn maxLn rest

def findOwnerDecl (scope : DocModuleScope) (link : DocLinkOccurrence) : Option DocDeclScope :=
  match link.kind with
  | .moduleDoc => none
  | .itemDoc =>
    if link.docBlockEndLine < 0 then none
    else
      let blk := link.docBlockEndLine.toNat
      findOwnerDeclInList (blk + 1) (blk + MAX_ANNOT_GAP_LINES) scope.decls

def strEndsWith (s suf : String) : Bool :=
  let sl := s.toList
  let sufl := suf.toList
  if sufl.length ≤ sl.length then sl.drop (sl.length - sufl.length) == sufl else false

abbrev WorkspaceScopes := List (String × DocModuleScope)

def findSiblingScope (curUri : String) (modulePath : List String) :
    WorkspaceScopes → Option DocModuleScope
  | [] => none
  | (u, sc) :: rest =>
    let rel := joinStr "/" modulePath ++ ".zed"
    let slashRel := "/" ++ rel
    if u != curUri && (u == rel || strEndsWith u slashRel) then some sc
    else findSiblingScope curUri modulePath rest

def mkImportFallback (curUri : String) (imp : DocImportEntry) (symName : String) : DocSymbolEntry :=
  { name := symName, kind := .imported,
    signatureLine := "import " ++ joinStr "." imp.modulePath ++ "." ++ symName,
    docSummary := none, uri := curUri, line := imp.line, col := imp.col,
    startByte := imp.startByte, endByte := imp.endByte, isLocal := false }

/-- Resolves an exported symbol `symName` from an imported module against `ws`.
    Blocks `sym.isLocal = true` by returning `fallback` (`doc_links_resolve.zed:163`). -/
def resolveImportedSymbol (curUri : String) (imp : DocImportEntry) (symName : String)
    (ws : WorkspaceScopes) : DocSymbolEntry :=
  let fallback := mkImportFallback curUri imp symName
  match findSiblingScope curUri imp.modulePath ws with
  | none => fallback
  | some sibScope =>
    match lookupMap sibScope.topSymbols symName with
    | none => fallback
    | some sym => if sym.isLocal then fallback else sym

def splitLastDotAux (before : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | '.' :: rest =>
    match splitLastDotAux ('.' :: before) rest with
    | some res => some res
    | none => some (before.reverse, rest)
  | c :: rest => splitLastDotAux (c :: before) rest

def splitLastDot (target : String) : Option (String × String) :=
  match splitLastDotAux [] target.toList with
  | none => none
  | some (q, m) => if q.isEmpty then none else some (String.ofList q, String.ofList m)

def findUnitImportForQual (qual : String) : List DocImportEntry → Option DocImportEntry
  | [] => none
  | imp :: rest =>
    if !imp.isSelective && (imp.itemName == qual || joinStr "." imp.modulePath == qual) then some imp
    else findUnitImportForQual qual rest

def findSelectiveImport (target : String) : List DocImportEntry → Option DocImportEntry
  | [] => none
  | imp :: rest =>
    if imp.isSelective && imp.itemName == target then some imp
    else findSelectiveImport target rest

def findUnitImportAlias (target : String) : List DocImportEntry → Option DocImportEntry
  | [] => none
  | imp :: rest =>
    if !imp.isSelective && imp.itemName == target then some imp
    else findUnitImportAlias target rest

def resolveQualifiedTarget (scope : DocModuleScope) (target : String)
    (ws : WorkspaceScopes) : Option DocSymbolEntry :=
  match lookupMap scope.qualifiedSymbols target with
  | some sym => some sym
  | none =>
    match splitLastDot target with
    | none => none
    | some (qual, member) =>
      match findUnitImportForQual qual scope.imports with
      | none => none
      | some imp => some (resolveImportedSymbol scope.uri imp member ws)

def resolveUnqualifiedTarget (scope : DocModuleScope) (owner : Option DocDeclScope)
    (target : String) (ws : WorkspaceScopes) : Option DocSymbolEntry :=
  let localHit : Option DocSymbolEntry :=
    match owner with
    | none => none
    | some d =>
      match findSymInList target d.params with
      | some p => some p
      | none => findSymInList target d.fields
  match localHit with
  | some sym => some sym
  | none =>
    match lookupMap scope.topSymbols target with
    | some sym => some sym
    | none =>
      match findSelectiveImport target scope.imports with
      | some imp => some (resolveImportedSymbol scope.uri imp target ws)
      | none =>
        match findUnitImportAlias target scope.imports with
        | none => none
        | some imp =>
          some { name := target, kind := .moduleAlias,
                 signatureLine := "module " ++ joinStr "." imp.modulePath,
                 docSummary := none, uri := scope.uri, line := imp.line, col := imp.col,
                 startByte := imp.startByte, endByte := imp.endByte, isLocal := false }

def resolveDocLinkSymbol (scope : DocModuleScope) (link : DocLinkOccurrence)
    (ws : WorkspaceScopes) : Option DocSymbolEntry :=
  let owner := findOwnerDecl scope link
  match link.target.toList with
  | '#' :: _ =>
    let ownerAtom :=
      match owner with
      | none => none
      | some d => findSymInList link.target d.atoms
    match ownerAtom with
    | some atSym => some atSym
    | none => lookupMap scope.atoms link.target
  | _ =>
    match splitLastDot link.target with
    | some _ => resolveQualifiedTarget scope link.target ws
    | none => resolveUnqualifiedTarget scope owner link.target ws

def symbolToHoverAndLoc (sym : DocSymbolEntry) : DocLinkHover × DocLinkLocation :=
  ( { name := sym.name, kind := sym.kind,
      markdown := formatSymbolHoverMd sym.signatureLine sym.docSummary }
  , { uri := sym.uri, line := sym.line, col := sym.col,
      startByte := sym.startByte, endByte := sym.endByte } )

def symbolToDocLinkItem (lk : DocLinkOccurrence) (sym : DocSymbolEntry) : DocLinkItem :=
  let frag := "#L" ++ toString (sym.line + 1) ++ "," ++ toString (sym.col + 1)
  { line := lk.line, startCol := lk.startCol, endCol := lk.endCol,
    targetUri := sym.uri ++ frag, targetLine := sym.line, targetCol := sym.col,
    tooltip := sym.signatureLine }

def resolveDocLinkAtPos (lines : List (List Char)) (scope : DocModuleScope)
    (ws : WorkspaceScopes) (line col : Nat) : Option (DocLinkHover × DocLinkLocation) :=
  match findDocLinkAtPos lines line col with
  | none => none
  | some lk =>
    match resolveDocLinkSymbol scope lk ws with
    | none => none
    | some sym => some (symbolToHoverAndLoc sym)

def collectDocLinksFromList (scope : DocModuleScope) (ws : WorkspaceScopes) :
    List DocLinkOccurrence → List DocLinkItem
  | [] => []
  | lk :: rest =>
    match resolveDocLinkSymbol scope lk ws with
    | none => collectDocLinksFromList scope ws rest
    | some sym => symbolToDocLinkItem lk sym :: collectDocLinksFromList scope ws rest

def collectDocLinksInSource (lines : List (List Char)) (scope : DocModuleScope)
    (ws : WorkspaceScopes) : List DocLinkItem :=
  collectDocLinksFromList scope ws (scanDocLines lines)

/-! --- LSP Determinism, Cross-Endpoint Coherence & Non-Leakage Theorems --- -/

theorem resolveDocLinkSymbol_deterministic (scope : DocModuleScope) (lk : DocLinkOccurrence)
    (ws : WorkspaceScopes) :
    ∀ r₁ r₂, resolveDocLinkSymbol scope lk ws = r₁ → resolveDocLinkSymbol scope lk ws = r₂ → r₁ = r₂ := by
  intro r₁ r₂ h₁ h₂; rw [← h₁, ← h₂]

theorem resolveDocLinkAtPos_deterministic (lines : List (List Char)) (scope : DocModuleScope)
    (ws : WorkspaceScopes) (line col : Nat) :
    ∀ r₁ r₂, resolveDocLinkAtPos lines scope ws line col = r₁ →
      resolveDocLinkAtPos lines scope ws line col = r₂ → r₁ = r₂ := by
  intro r₁ r₂ h₁ h₂; rw [← h₁, ← h₂]

theorem collectDocLinksInSource_deterministic (lines : List (List Char)) (scope : DocModuleScope)
    (ws : WorkspaceScopes) :
    ∀ r₁ r₂, collectDocLinksInSource lines scope ws = r₁ →
      collectDocLinksInSource lines scope ws = r₂ → r₁ = r₂ := by
  intro r₁ r₂ h₁ h₂; rw [← h₁, ← h₂]

theorem findLinkAtPosInList_mem {line col : Nat} {lks : List DocLinkOccurrence}
    {lk : DocLinkOccurrence} (h : findLinkAtPosInList line col lks = some lk) : lk ∈ lks := by
  induction lks with
  | nil => simp [findLinkAtPosInList] at h
  | cons x xs ih =>
    simp only [findLinkAtPosInList] at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem collectDocLinksFromList_mem_of_resolved (scope : DocModuleScope) (ws : WorkspaceScopes)
    {lks : List DocLinkOccurrence} {lk : DocLinkOccurrence} {sym : DocSymbolEntry}
    (hmem : lk ∈ lks) (hres : resolveDocLinkSymbol scope lk ws = some sym) :
    symbolToDocLinkItem lk sym ∈ collectDocLinksFromList scope ws lks := by
  induction lks with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [collectDocLinksFromList]
    cases List.mem_cons.mp hmem with
    | inl heq => subst heq; rw [hres]; exact List.mem_cons_self ..
    | inr htail =>
      cases resolveDocLinkSymbol scope x ws with
      | none => exact ih htail
      | some _ => exact List.mem_cons_of_mem _ (ih htail)

/-- Cross-Endpoint LSP Coherence Theorem (F12 Definition ↔ Hover ↔ DocumentLink):
    All three LSP endpoints resolve through the same `resolveDocLinkSymbol` and agree on
    target URI, line, column, and signature/tooltip. -/
theorem lsp_f12_hover_doclink_coherent (lines : List (List Char)) (scope : DocModuleScope)
    (ws : WorkspaceScopes) (line col : Nat) (lk : DocLinkOccurrence) (sym : DocSymbolEntry)
    (hpos : findDocLinkAtPos lines line col = some lk)
    (hres : resolveDocLinkSymbol scope lk ws = some sym) :
    resolveDocLinkAtPos lines scope ws line col = some (symbolToHoverAndLoc sym) ∧
    symbolToDocLinkItem lk sym ∈ collectDocLinksInSource lines scope ws ∧
    (symbolToHoverAndLoc sym).2.uri = sym.uri ∧
    (symbolToHoverAndLoc sym).2.line = (symbolToDocLinkItem lk sym).targetLine ∧
    (symbolToHoverAndLoc sym).2.col = (symbolToDocLinkItem lk sym).targetCol := by
  have hmem : lk ∈ scanDocLines lines := findLinkAtPosInList_mem hpos
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · simp [resolveDocLinkAtPos, hpos, hres]
  · exact collectDocLinksFromList_mem_of_resolved scope ws hmem hres

theorem findOwnerDecl_moduleDoc_none (scope : DocModuleScope) (link : DocLinkOccurrence)
    (hmod : link.kind = .moduleDoc) : findOwnerDecl scope link = none := by
  simp [findOwnerDecl, hmod]

/-- Non-Interference Theorem for Module Docs (`//!`):
    Changing `scope.decls` (all function params, fields, item atoms) has ZERO effect on
    `resolveDocLinkSymbol` for any `#moduleDoc` link. Function parameters NEVER leak to module docs. -/
theorem moduleDoc_noninterference_decls (scope : DocModuleScope) (decls₁ decls₂ : List DocDeclScope)
    (link : DocLinkOccurrence) (ws : WorkspaceScopes) (hmod : link.kind = .moduleDoc) :
    resolveDocLinkSymbol { scope with decls := decls₁ } link ws =
      resolveDocLinkSymbol { scope with decls := decls₂ } link ws := by
  simp only [resolveDocLinkSymbol, findOwnerDecl, hmod,
    resolveQualifiedTarget, resolveUnqualifiedTarget]

theorem findOwnerDeclInList_none_of_all_outside (minLn maxLn : Nat) (decls : List DocDeclScope)
    (hout : ∀ d ∈ decls, d.declStartLine < minLn ∨ maxLn < d.declStartLine) :
    findOwnerDeclInList minLn maxLn decls = none := by
  induction decls with
  | nil => rfl
  | cons d ds ih =>
    have hd := hout d (List.mem_cons_self ..)
    have hds : ∀ x ∈ ds, x.declStartLine < minLn ∨ maxLn < x.declStartLine :=
      fun x hx => hout x (List.mem_cons_of_mem _ hx)
    have hcond : (minLn ≤ d.declStartLine && d.declStartLine ≤ maxLn) = false := by
      cases hd with
      | inl hlt =>
        have h1 : decide (minLn ≤ d.declStartLine) = false := by simp [decide_eq_false_iff_not]; omega
        simp [h1]
      | inr hgt =>
        have h2 : decide (d.declStartLine ≤ maxLn) = false := by simp [decide_eq_false_iff_not]; omega
        simp [h2]
    simp only [findOwnerDeclInList, hcond, Bool.false_eq_true, ite_false]
    exact ih hds

theorem lookupMap_mem {α : Type} {m : List (String × α)} {k : String} {v : α}
    (h : lookupMap m k = some v) : ∃ k', (k', v) ∈ m := by
  induction m with
  | nil => simp [lookupMap] at h
  | cons kv rest ih =>
    rcases kv with ⟨k0, v0⟩
    simp only [lookupMap] at h
    split at h
    · cases h; exact ⟨k0, List.mem_cons_self ..⟩
    · obtain ⟨k', hk'⟩ := ih h; exact ⟨k', List.mem_cons_of_mem _ hk'⟩

theorem findSymInList_mem {want : String} {xs : List DocSymbolEntry} {sym : DocSymbolEntry}
    (h : findSymInList want xs = some sym) : sym ∈ xs := by
  induction xs with
  | nil => simp [findSymInList] at h
  | cons x rest ih =>
    simp only [findSymInList] at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem findOwnerDeclInList_mem {lo hi : Nat} {ds : List DocDeclScope} {d : DocDeclScope}
    (h : findOwnerDeclInList lo hi ds = some d) : d ∈ ds := by
  induction ds with
  | nil => cases h
  | cons x xs ih =>
    simp only [findOwnerDeclInList] at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem findOwnerDecl_mem {scope : DocModuleScope} {link : DocLinkOccurrence} {d : DocDeclScope}
    (h : findOwnerDecl scope link = some d) : d ∈ scope.decls := by
  unfold findOwnerDecl at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact findOwnerDeclInList_mem h

/-- Cross-Module Privacy Theorem 1: `resolveImportedSymbol` NEVER returns `isLocal = true`. -/
theorem resolveImportedSymbol_never_local (curUri : String) (imp : DocImportEntry)
    (symName : String) (ws : WorkspaceScopes) :
    (resolveImportedSymbol curUri imp symName ws).isLocal = false := by
  unfold resolveImportedSymbol
  split
  · rfl
  · split
    · rfl
    · rename_i sym _
      cases hloc : sym.isLocal
      · simp [hloc]
      · simp [mkImportFallback]

/-- Cross-Module Privacy Theorem 2: Private (`isLocal = true`) sibling symbols are blocked and
    fall back to the local import entry (`uri = curUri`, `kind = .imported`, `isLocal = false`). -/
theorem resolveImportedSymbol_blocks_private_sibling (curUri : String) (imp : DocImportEntry)
    (symName : String) (ws : WorkspaceScopes) (sibScope : DocModuleScope) (sibSym : DocSymbolEntry)
    (hsib : findSiblingScope curUri imp.modulePath ws = some sibScope)
    (hlook : lookupMap sibScope.topSymbols symName = some sibSym)
    (hpriv : sibSym.isLocal = true) :
    resolveImportedSymbol curUri imp symName ws = mkImportFallback curUri imp symName := by
  simp [resolveImportedSymbol, hsib, hlook, hpriv]

def ScopeOwnUriWellFormed (scope : DocModuleScope) : Prop :=
  (∀ k v, (k, v) ∈ scope.topSymbols → v.uri = scope.uri) ∧
  (∀ k v, (k, v) ∈ scope.qualifiedSymbols → v.uri = scope.uri) ∧
  (∀ k v, (k, v) ∈ scope.atoms → v.uri = scope.uri) ∧
  (∀ d ∈ scope.decls,
    (∀ p ∈ d.params, p.uri = scope.uri) ∧
    (∀ f ∈ d.fields, f.uri = scope.uri) ∧
    (∀ a ∈ d.atoms, a.uri = scope.uri))

/-- End-to-End Cross-Module Privacy Theorem for LSP:
    Under `ScopeOwnUriWellFormed scope`, ANY symbol resolved by `resolveDocLinkSymbol` whose
    URI is outside `scope.uri` MUST have `sym.isLocal = false`. -/
theorem resolveDocLinkSymbol_never_leaks_private_cross_module (scope : DocModuleScope)
    (link : DocLinkOccurrence) (ws : WorkspaceScopes) (sym : DocSymbolEntry)
    (hwf : ScopeOwnUriWellFormed scope)
    (hres : resolveDocLinkSymbol scope link ws = some sym)
    (hcross : sym.uri ≠ scope.uri) :
    sym.isLocal = false := by
  rcases hwf with ⟨htop, hqual, hatom, hdecls⟩
  unfold resolveDocLinkSymbol at hres
  split at hres
  · -- `#atom` branch
    dsimp only at hres
    split at hres
    · rename_i atSym hownAt
      cases hres
      split at hownAt
      · cases hownAt
      · rename_i d hown
        have ha := (hdecls d (findOwnerDecl_mem hown)).2.2 sym (findSymInList_mem hownAt)
        exact absurd ha hcross
    · obtain ⟨k, hk⟩ := lookupMap_mem hres
      exact absurd (hatom k sym hk) hcross
  · -- Non-atom branch
    split at hres
    · -- Qualified target
      unfold resolveQualifiedTarget at hres
      split at hres
      · rename_i _ hq; cases hres
        obtain ⟨k, hk⟩ := lookupMap_mem hq
        exact absurd (hqual k sym hk) hcross
      · split at hres
        · cases hres
        · split at hres
          · cases hres
          · rename_i imp _; cases hres
            exact resolveImportedSymbol_never_local scope.uri imp _ ws
    · -- Unqualified target
      unfold resolveUnqualifiedTarget at hres
      dsimp only at hres
      split at hres
      · rename_i _ hloc
        cases hres
        split at hloc
        · cases hloc
        · rename_i d hown
          split at hloc
          · rename_i _ hp; cases hloc
            exact absurd ((hdecls d (findOwnerDecl_mem hown)).1 sym (findSymInList_mem hp)) hcross
          · exact absurd ((hdecls d (findOwnerDecl_mem hown)).2.1 sym (findSymInList_mem hloc)) hcross
      · split at hres
        · rename_i _ ht; cases hres
          obtain ⟨k, hk⟩ := lookupMap_mem ht
          exact absurd (htop k sym hk) hcross
        · split at hres
          · rename_i imp _; cases hres
            exact resolveImportedSymbol_never_local scope.uri imp link.target ws
          · split at hres
            · cases hres
            · cases hres; rfl

/-- Strict Lexical Shadowing Precedence: owner parameter shadows owner field,
    same-module top-level symbol, and all imports. -/
theorem param_shadows_field_top_and_import (scope : DocModuleScope) (link : DocLinkOccurrence)
    (ws : WorkspaceScopes) (d : DocDeclScope) (p : DocSymbolEntry)
    (hnonAtom : ∀ cs, link.target.toList ≠ '#' :: cs)
    (hnoDot : splitLastDot link.target = none)
    (hown : findOwnerDecl scope link = some d)
    (hparam : findSymInList link.target d.params = some p) :
    resolveDocLinkSymbol scope link ws = some p := by
  unfold resolveDocLinkSymbol
  split
  · rename_i cs heq; exact absurd heq (hnonAtom cs)
  · simp only [hnoDot, resolveUnqualifiedTarget, hown, hparam]

/-! ============================================================================
    Part 4: HTML Docgen Link Index, Anchors & Path-Safety Soundness
    ============================================================================ -/

inductive HtmlItemKind where
  | fnItem | structItem | typeItem | ifaceItem | constItem
  deriving DecidableEq, Repr

def htmlItemKindStr : HtmlItemKind → String
  | .fnItem => "fn"
  | .structItem => "struct"
  | .typeItem => "type"
  | .ifaceItem => "interface"
  | .constItem => "const"

structure HtmlDocItem where
  name : String
  qualifiedName : String
  kind : HtmlItemKind
  params : List String
  typeParams : List String
  fields : List String
  signature : String
  isLocal : Bool
  deriving DecidableEq, Repr

structure HtmlDocModule where
  pkg : String
  modPath : String
  imports : List DocImportEntry
  items : List HtmlDocItem
  deriving DecidableEq, Repr

structure HtmlSymbolEntry where
  pkg : String
  modPath : String
  kind : HtmlItemKind
  qualifiedName : String
  hrefFromModule : String
  anchor : String
  signature : String
  deriving DecidableEq, Repr

inductive HtmlResolvedLink where
  | linkParam (name : String) (href : String)
  | linkTypeParam (name : String) (href : String)
  | linkField (name : String) (href : String)
  | linkAtom (atom : String)
  | linkItem (href : String) (kind : HtmlItemKind)
  | linkModule (href : String)
  | linkUnresolved (target : String)
  deriving DecidableEq, Repr

structure HtmlLinkContext where
  mod : HtmlDocModule
  item : Option HtmlDocItem
  deriving DecidableEq, Repr

structure HtmlLinkIndex where
  exact : List (String × HtmlSymbolEntry)
  modules : List (String × String)
  deriving DecidableEq, Repr

/-! --- Path-Safe Segment & Anchor Sanitizer (`doc_site/links.zed:408`) --- -/

def isAsciiAlnum (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9')

def isSafeSegChar (c : Char) : Bool :=
  isAsciiAlnum c || c == '_' || c == '-' || c == '.'

def isUnsafeHrefChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
  c == '"' || c == '\'' || c == '<' || c == '>' || c == '\\' || c == '/'

theorem safeSegChar_not_unsafe (c : Char) (h : isSafeSegChar c = true) :
    isUnsafeHrefChar c = false := by
  have hne : ∀ u : Char, (u = ' ' ∨ u = '\t' ∨ u = '\n' ∨ u = '\r' ∨ u = '"' ∨
      u = '\'' ∨ u = '<' ∨ u = '>' ∨ u = '\\' ∨ u = '/') → c ≠ u := by
    intro u hu heq
    subst heq
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [isSafeSegChar, isAsciiAlnum] at h
  simp only [isUnsafeHrefChar, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hne ' ' (Or.inl rfl), hne '\t' (Or.inr (Or.inl rfl))⟩,
    hne '\n' (Or.inr (Or.inr (Or.inl rfl)))⟩,
    hne '\r' (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
    hne '"' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩,
    hne '\'' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩,
    hne '<' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩,
    hne '>' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))⟩,
    hne '\\' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))⟩,
    hne '/' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))⟩

def safeSegLoop (hasOut prevDot : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
    if c == '.' then
      if hasOut && !prevDot then '.' :: safeSegLoop true true cs
      else safeSegLoop hasOut prevDot cs
    else
      let mapped := if isAsciiAlnum c || c == '_' || c == '-' then c else '-'
      mapped :: safeSegLoop true false cs

def dropTrailingDots (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (· == '.')).reverse

def safePathSegmentChars (cs : List Char) : List Char :=
  let cleaned := dropTrailingDots (safeSegLoop false false cs)
  if cleaned.isEmpty then ['i', 't', 'e', 'm'] else cleaned

def safePathSegment (s : String) : String :=
  String.ofList (safePathSegmentChars s.toList)

def hasNoDoubleDot : List Char → Bool
  | [] => true
  | [_] => true
  | '.' :: '.' :: _ => false
  | _ :: rest => hasNoDoubleDot rest

theorem safeSegLoop_all_safe (hasOut prevDot : Bool) (cs : List Char) :
    ∀ c ∈ safeSegLoop hasOut prevDot cs, isSafeSegChar c = true := by
  induction cs generalizing hasOut prevDot with
  | nil => intro c h; cases h
  | cons x xs ih =>
    intro c h
    simp only [safeSegLoop] at h
    split at h
    · split at h
      · cases List.mem_cons.mp h with
        | inl heq => subst heq; rfl
        | inr htail => exact ih true true c htail
      · exact ih hasOut prevDot c h
    · cases List.mem_cons.mp h with
      | inl heq =>
        subst heq
        split
        · rename_i hs
          simp only [isSafeSegChar, Bool.or_eq_true] at hs ⊢
          rcases hs with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inl (Or.inr h2))
          · exact Or.inl (Or.inr h3)
        · rfl
      | inr htail => exact ih true false c htail

theorem safeSegLoop_head_ne_dot_of_prevDot_or_empty (hasOut prevDot : Bool)
    (hguard : hasOut = false ∨ prevDot = true) (cs : List Char) :
    ∀ rest, safeSegLoop hasOut prevDot cs ≠ '.' :: rest := by
  induction cs generalizing hasOut prevDot with
  | nil => intro rest h; cases h
  | cons x xs ih =>
    intro rest h
    simp only [safeSegLoop] at h
    split at h
    · have hf : (hasOut && !prevDot) = false := by
        cases hguard with
        | inl h1 => simp [h1]
        | inr h2 => simp [h2]
      simp only [hf, Bool.false_eq_true, ite_false] at h
      exact ih hasOut prevDot hguard rest h
    · rename_i hneDot
      have hhead : (if isAsciiAlnum x || x == '_' || x == '-' then x else '-') = '.' :=
        (List.cons.inj h).1
      split at hhead
      · exact hneDot (by simp [hhead])
      · cases hhead

theorem safeSegLoop_no_double_dot (hasOut prevDot : Bool) (cs : List Char) :
    hasNoDoubleDot (safeSegLoop hasOut prevDot cs) = true := by
  induction cs generalizing hasOut prevDot with
  | nil => rfl
  | cons x xs ih =>
    simp only [safeSegLoop]
    split
    · split
      · have hne := safeSegLoop_head_ne_dot_of_prevDot_or_empty true true (Or.inr rfl) xs
        have hih := ih true true
        cases hrec : safeSegLoop true true xs with
        | nil => rfl
        | cons y ys =>
          have hy : y ≠ '.' := fun heq => hne ys (heq ▸ hrec)
          rw [hrec] at hih
          unfold hasNoDoubleDot
          split
          · rename_i heq; cases heq
          · rename_i _ heq; cases heq
          · rename_i _ heq; cases heq; exact absurd rfl hy
          · rename_i _ _ _ _ _ heq; cases heq; exact hih
      · exact ih hasOut prevDot
    · rename_i hneDot
      have hih := ih true false
      have hmapNe : (if isAsciiAlnum x || x == '_' || x == '-' then x else '-') ≠ '.' := by
        split
        · intro heq; exact hneDot (by simp [heq])
        · decide
      cases hrec : safeSegLoop true false xs with
      | nil => rfl
      | cons y ys =>
        rw [hrec] at hih
        generalize hm : (if isAsciiAlnum x || x == '_' || x == '-' then x else '-') = m at hmapNe ⊢
        unfold hasNoDoubleDot
        split
        · rename_i heq; cases heq
        · rename_i _ heq; cases heq
        · rename_i _ heq; cases heq; exact absurd rfl hmapNe
        · rename_i _ _ _ _ _ heq; cases heq; exact hih

theorem mem_dropWhile_imp {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : x ∈ xs.dropWhile p) : x ∈ xs := by
  induction xs with
  | nil => simp [List.dropWhile] at h
  | cons a as ih =>
    simp only [List.dropWhile] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact h

theorem hasNoDoubleDot_tail {c : Char} {cs : List Char}
    (h : hasNoDoubleDot (c :: cs) = true) : hasNoDoubleDot cs = true := by
  cases cs with
  | nil => rfl
  | cons d ds =>
    by_cases h1 : c = '.'
    · by_cases h2 : d = '.'
      · subst h1; subst h2; simp [hasNoDoubleDot] at h
      · subst h1
        unfold hasNoDoubleDot at h
        split at h
        · rename_i heq; cases heq
        · rename_i _ heq; cases heq
        · rename_i _ heq; cases heq; exact absurd rfl h2
        · rename_i _ _ _ _ _ heq; cases heq; exact h
    · unfold hasNoDoubleDot at h
      split at h
      · rename_i heq; cases heq
      · rename_i _ heq; cases heq
      · rename_i _ heq; cases heq; exact absurd rfl h1
      · rename_i _ _ _ _ _ heq; cases heq; exact h

theorem hasNoDoubleDot_reverse : ∀ cs : List Char,
    hasNoDoubleDot cs = true → hasNoDoubleDot cs.reverse = true := by
  suffices haux : ∀ (l : List Char), hasNoDoubleDot l = true →
      ∀ (acc : List Char), hasNoDoubleDot acc = true →
        (∀ x xs y ys, l = x :: xs → acc = y :: ys → ¬(x = '.' ∧ y = '.')) →
        hasNoDoubleDot (l.reverse ++ acc) = true by
    intro cs h
    have := haux cs h [] rfl (by intro _ _ _ _ _ hnil; cases hnil)
    simpa using this
  intro l
  induction l with
  | nil => intro _ acc hacc _; simpa using hacc
  | cons c cs ih =>
    intro hnd acc hacc hjoin
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hcs : hasNoDoubleDot cs = true := hasNoDoubleDot_tail hnd
    have hcacc : hasNoDoubleDot (c :: acc) = true := by
      cases acc with
      | nil => rfl
      | cons y ys =>
        have hnot := hjoin c cs y ys rfl rfl
        unfold hasNoDoubleDot
        split
        · rename_i heq; cases heq
        · rename_i _ heq; cases heq
        · rename_i _ heq; cases heq; exact absurd ⟨rfl, rfl⟩ hnot
        · rename_i _ _ _ _ _ heq; cases heq; exact hacc
    refine ih hcs (c :: acc) hcacc ?_
    intro x xs y ys hcsEq haccEq hboth
    cases haccEq
    rcases hboth with ⟨rfl, rfl⟩
    subst hcsEq
    simp [hasNoDoubleDot] at hnd

theorem hasNoDoubleDot_dropWhile_dot : ∀ cs : List Char,
    hasNoDoubleDot cs = true → hasNoDoubleDot (cs.dropWhile (· == '.')) = true := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro hnd
    simp only [List.dropWhile]
    split
    · exact ih (hasNoDoubleDot_tail hnd)
    · exact hnd

/-- Path-Safety Theorem 1: `safePathSegmentChars` is ALWAYS non-empty. -/
theorem safePathSegmentChars_nonempty (cs : List Char) :
    safePathSegmentChars cs ≠ [] := by
  unfold safePathSegmentChars
  dsimp only
  split
  · decide
  · rename_i hne
    intro hnil; rw [hnil] at hne; simp at hne

/-- Path-Safety Theorem 2: Every character in `safePathSegmentChars cs` is in `[A-Za-z0-9_.-]`
    and NEVER an unsafe HTML/XSS/path character. -/
theorem safePathSegmentChars_all_safe (cs : List Char) :
    ∀ c ∈ safePathSegmentChars cs, isSafeSegChar c = true ∧ isUnsafeHrefChar c = false := by
  intro c hc
  unfold safePathSegmentChars at hc
  dsimp only at hc
  split at hc
  · have hmem : c = 'i' ∨ c = 't' ∨ c = 'e' ∨ c = 'm' := by simpa using hc
    rcases hmem with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · have h1 : c ∈ (safeSegLoop false false cs).reverse.dropWhile (· == '.') := by
      simpa [dropTrailingDots] using hc
    have h2 : c ∈ (safeSegLoop false false cs).reverse := mem_dropWhile_imp h1
    have h3 : c ∈ safeSegLoop false false cs := List.mem_reverse.mp h2
    have hsafe := safeSegLoop_all_safe false false cs c h3
    exact ⟨hsafe, safeSegChar_not_unsafe c hsafe⟩

/-- Path-Safety Theorem 3: `safePathSegmentChars` NEVER contains `..` (no path traversal). -/
theorem safePathSegmentChars_no_double_dot (cs : List Char) :
    hasNoDoubleDot (safePathSegmentChars cs) = true := by
  unfold safePathSegmentChars
  dsimp only
  split
  · rfl
  · unfold dropTrailingDots
    exact hasNoDoubleDot_reverse _
      (hasNoDoubleDot_dropWhile_dot _
        (hasNoDoubleDot_reverse _ (safeSegLoop_no_double_dot false false cs)))

/-! --- HTML Docgen Anchor & Link Index Semantics --- -/

def moduleRelHref (pkg modPath : String) : String :=
  "../" ++ safePathSegment pkg ++ "/" ++ safePathSegment modPath ++ ".html"

def itemAnchorId (item : HtmlDocItem) : String :=
  "item-" ++ htmlItemKindStr item.kind ++ "-" ++ safePathSegment item.qualifiedName

def paramAnchorId (item : HtmlDocItem) (param : String) : String :=
  htmlItemKindStr item.kind ++ "-" ++ safePathSegment item.qualifiedName ++ "-param-" ++ safePathSegment param

def tparamAnchorId (item : HtmlDocItem) (tparam : String) : String :=
  htmlItemKindStr item.kind ++ "-" ++ safePathSegment item.qualifiedName ++ "-tparam-" ++ safePathSegment tparam

def fieldAnchorId (item : HtmlDocItem) (field : String) : String :=
  htmlItemKindStr item.kind ++ "-" ++ safePathSegment item.qualifiedName ++ "-field-" ++ safePathSegment field

/-- Inserts only PUBLIC (`isLocal = false`) items of module `m` into the HTML docgen index. -/
def insertPublicModuleItems (m : HtmlDocModule) (modHref : String) :
    List HtmlDocItem → List (String × HtmlSymbolEntry) → List (String × HtmlSymbolEntry)
  | [], acc => acc
  | item :: rest, acc =>
    if item.isLocal then
      insertPublicModuleItems m modHref rest acc
    else
      let anchor := itemAnchorId item
      let entry : HtmlSymbolEntry :=
        { pkg := m.pkg, modPath := m.modPath, kind := item.kind,
          qualifiedName := item.qualifiedName, hrefFromModule := modHref ++ "#" ++ anchor,
          anchor := anchor, signature := item.signature }
      let lkey := m.pkg ++ "::" ++ m.modPath ++ "::" ++ item.qualifiedName
      let mq := m.modPath ++ "." ++ item.qualifiedName
      let pq := m.pkg ++ "." ++ m.modPath ++ "." ++ item.qualifiedName
      insertPublicModuleItems m modHref rest ((lkey, entry) :: (mq, entry) :: (pq, entry) :: acc)

def htmlLinkIndexBuildAux : List HtmlDocModule → HtmlLinkIndex → HtmlLinkIndex
  | [], idx => idx
  | m :: rest, idx =>
    let modHref := moduleRelHref m.pkg m.modPath
    let pkgMod := m.pkg ++ "." ++ m.modPath
    let mods' := (pkgMod, modHref) :: (m.modPath, modHref) :: idx.modules
    let exact' := insertPublicModuleItems m modHref m.items idx.exact
    htmlLinkIndexBuildAux rest { exact := exact', modules := mods' }

def htmlLinkIndexBuild (mods : List HtmlDocModule) : HtmlLinkIndex :=
  htmlLinkIndexBuildAux mods { exact := [], modules := [] }

def htmlResolveSameModule (idx : HtmlLinkIndex) (m : HtmlDocModule) (target : String) :
    Option HtmlSymbolEntry :=
  lookupMap idx.exact (m.pkg ++ "::" ++ m.modPath ++ "::" ++ target)

def htmlResolveViaImports (idx : HtmlLinkIndex) (target : String) :
    List DocImportEntry → Option HtmlSymbolEntry
  | [] => none
  | imp :: rest =>
    let modDotted := joinStr "." imp.modulePath
    if imp.isSelective && imp.itemName == target then
      match lookupMap idx.exact (modDotted ++ "." ++ target) with
      | some e => some e
      | none => htmlResolveViaImports idx target rest
    else
      match splitLastDot target with
      | some (qual, member) =>
        if !imp.isSelective && (imp.itemName == qual || modDotted == qual) then
          match lookupMap idx.exact (modDotted ++ "." ++ member) with
          | some e => some e
          | none => htmlResolveViaImports idx target rest
        else htmlResolveViaImports idx target rest
      | none => htmlResolveViaImports idx target rest

def htmlLinkIndexResolve (idx : HtmlLinkIndex) (ctx : HtmlLinkContext) (target : String) :
    HtmlResolvedLink :=
  let own : Option HtmlResolvedLink :=
    match ctx.item with
    | none => none
    | some item =>
      if item.params.contains target then some (.linkParam target ("#" ++ paramAnchorId item target))
      else if item.typeParams.contains target then some (.linkTypeParam target ("#" ++ tparamAnchorId item target))
      else if item.fields.contains target then some (.linkField target ("#" ++ fieldAnchorId item target))
      else none
  match own with
  | some r => r
  | none =>
    match target.toList with
    | '#' :: _ :: _ => .linkAtom target
    | _ =>
      match htmlResolveSameModule idx ctx.mod target with
      | some e => .linkItem ("#" ++ e.anchor) e.kind
      | none =>
        match htmlResolveViaImports idx target ctx.mod.imports with
        | some e => .linkItem e.hrefFromModule e.kind
        | none =>
          match lookupMap idx.exact target with
          | some e => .linkItem e.hrefFromModule e.kind
          | none =>
            match lookupMap idx.modules target with
            | some href => .linkModule href
            | none => .linkUnresolved target

/-! --- HTML Docgen Determinism & Non-Leakage Theorems --- -/

theorem htmlLinkIndexBuild_deterministic (mods : List HtmlDocModule) :
    ∀ r₁ r₂, htmlLinkIndexBuild mods = r₁ → htmlLinkIndexBuild mods = r₂ → r₁ = r₂ := by
  intro r₁ r₂ h₁ h₂; rw [← h₁, ← h₂]

theorem htmlLinkIndexResolve_deterministic (idx : HtmlLinkIndex) (ctx : HtmlLinkContext)
    (target : String) :
    ∀ r₁ r₂, htmlLinkIndexResolve idx ctx target = r₁ →
      htmlLinkIndexResolve idx ctx target = r₂ → r₁ = r₂ := by
  intro r₁ r₂ h₁ h₂; rw [← h₁, ← h₂]

/-- Module-Doc Parameter/TypeParam/Field Isolation in HTML Docgen (`ctx.item = none`). -/
theorem html_moduleDoc_never_leaks_param_or_field (idx : HtmlLinkIndex) (m : HtmlDocModule)
    (target : String) :
    (∀ n h, htmlLinkIndexResolve idx { mod := m, item := none } target ≠ .linkParam n h) ∧
    (∀ n h, htmlLinkIndexResolve idx { mod := m, item := none } target ≠ .linkTypeParam n h) ∧
    (∀ n h, htmlLinkIndexResolve idx { mod := m, item := none } target ≠ .linkField n h) := by
  unfold htmlLinkIndexResolve
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> intro n h
  all_goals
    split
    · simp
    · cases htmlResolveSameModule idx m target <;>
      cases htmlResolveViaImports idx target m.imports <;>
      cases lookupMap idx.exact target <;>
      cases lookupMap idx.modules target <;> simp

theorem insertPublicModuleItems_only_public (m : HtmlDocModule) (modHref : String)
    (items : List HtmlDocItem) (acc : List (String × HtmlSymbolEntry))
    (k : String) (e : HtmlSymbolEntry)
    (hmem : (k, e) ∈ insertPublicModuleItems m modHref items acc) :
    (k, e) ∈ acc ∨
    ∃ item ∈ items, item.isLocal = false ∧ e.pkg = m.pkg ∧ e.modPath = m.modPath ∧
      e.qualifiedName = item.qualifiedName := by
  induction items generalizing acc with
  | nil => exact Or.inl hmem
  | cons item rest ih =>
    simp only [insertPublicModuleItems] at hmem
    split at hmem
    · cases ih acc hmem with
      | inl hacc => exact Or.inl hacc
      | inr hex =>
        rcases hex with ⟨it, hit, hpub, hp, hm, hq⟩
        exact Or.inr ⟨it, List.mem_cons_of_mem _ hit, hpub, hp, hm, hq⟩
    · rename_i hnotloc
      have hpubItem : item.isLocal = false := by
        cases h : item.isLocal
        · rfl
        · exact absurd h hnotloc
      cases ih _ hmem with
      | inl hacc =>
        simp only [List.mem_cons] at hacc
        rcases hacc with h1 | h2 | h3 | hrest
        · cases h1; exact Or.inr ⟨item, List.mem_cons_self .., hpubItem, rfl, rfl, rfl⟩
        · cases h2; exact Or.inr ⟨item, List.mem_cons_self .., hpubItem, rfl, rfl, rfl⟩
        · cases h3; exact Or.inr ⟨item, List.mem_cons_self .., hpubItem, rfl, rfl, rfl⟩
        · exact Or.inl hrest
      | inr hex =>
        rcases hex with ⟨it, hit, hpub, hp, hm, hq⟩
        exact Or.inr ⟨it, List.mem_cons_of_mem _ hit, hpub, hp, hm, hq⟩

theorem htmlLinkIndexBuildAux_only_public (mods : List HtmlDocModule) (acc : HtmlLinkIndex)
    (k : String) (e : HtmlSymbolEntry)
    (hmem : (k, e) ∈ (htmlLinkIndexBuildAux mods acc).exact) :
    (k, e) ∈ acc.exact ∨
    ∃ m ∈ mods, ∃ item ∈ m.items,
      item.isLocal = false ∧ e.pkg = m.pkg ∧ e.modPath = m.modPath ∧
      e.qualifiedName = item.qualifiedName := by
  induction mods generalizing acc with
  | nil => exact Or.inl hmem
  | cons m rest ih =>
    simp only [htmlLinkIndexBuildAux] at hmem
    cases ih _ hmem with
    | inl hmid =>
      cases insertPublicModuleItems_only_public m (moduleRelHref m.pkg m.modPath) m.items acc.exact k e hmid with
      | inl h0 => exact Or.inl h0
      | inr hex =>
        rcases hex with ⟨it, hit, hpub, hp, hm, hq⟩
        exact Or.inr ⟨m, List.mem_cons_self .., it, hit, hpub, hp, hm, hq⟩
    | inr hex =>
      rcases hex with ⟨m', hm', it, hit, hpub, hp, hm, hq⟩
      exact Or.inr ⟨m', List.mem_cons_of_mem _ hm', it, hit, hpub, hp, hm, hq⟩

/-- HTML Docgen Privacy Theorem: every symbol indexed in `(htmlLinkIndexBuild mods).exact`
    is exported (`isLocal = false`). Private (`local`) items never leak cross-module. -/
theorem htmlLinkIndexBuild_only_public (mods : List HtmlDocModule)
    (k : String) (e : HtmlSymbolEntry)
    (hmem : (k, e) ∈ (htmlLinkIndexBuild mods).exact) :
    ∃ m ∈ mods, ∃ item ∈ m.items,
      item.isLocal = false ∧ e.pkg = m.pkg ∧ e.modPath = m.modPath ∧
      e.qualifiedName = item.qualifiedName := by
  cases htmlLinkIndexBuildAux_only_public mods { exact := [], modules := [] } k e hmem with
  | inl hnil => cases hnil
  | inr hex => exact hex

/-! ============================================================================
    Part 5: Unified LSP ↔ HTML Docgen Parity & Master Soundness Bundle
    ============================================================================ -/

/-- Unified Module-Doc Parameter Isolation Parity across LSP and HTML Docgen. -/
theorem lsp_html_moduleDoc_param_isolation_parity
    (scope : DocModuleScope) (decls₁ decls₂ : List DocDeclScope)
    (link : DocLinkOccurrence) (ws : WorkspaceScopes) (hmod : link.kind = .moduleDoc)
    (idx : HtmlLinkIndex) (m : HtmlDocModule) (target : String) :
    resolveDocLinkSymbol { scope with decls := decls₁ } link ws =
      resolveDocLinkSymbol { scope with decls := decls₂ } link ws ∧
    (∀ n h, htmlLinkIndexResolve idx { mod := m, item := none } target ≠ .linkParam n h) ∧
    (∀ n h, htmlLinkIndexResolve idx { mod := m, item := none } target ≠ .linkField n h) := by
  have hhtml := html_moduleDoc_never_leaks_param_or_field idx m target
  exact ⟨moduleDoc_noninterference_decls scope decls₁ decls₂ link ws hmod, hhtml.1, hhtml.2.2⟩

/-- Unified Cross-Module Private Symbol Encapsulation Parity across LSP and HTML Docgen. -/
theorem lsp_html_private_encapsulation_parity
    (scope : DocModuleScope) (link : DocLinkOccurrence) (ws : WorkspaceScopes)
    (sym : DocSymbolEntry) (hwf : ScopeOwnUriWellFormed scope)
    (hres : resolveDocLinkSymbol scope link ws = some sym) (hcross : sym.uri ≠ scope.uri)
    (mods : List HtmlDocModule) (k : String) (e : HtmlSymbolEntry)
    (hhtmlMem : (k, e) ∈ (htmlLinkIndexBuild mods).exact) :
    sym.isLocal = false ∧
    ∃ m ∈ mods, ∃ item ∈ m.items,
      item.isLocal = false ∧ e.pkg = m.pkg ∧ e.modPath = m.modPath ∧
      e.qualifiedName = item.qualifiedName :=
  ⟨resolveDocLinkSymbol_never_leaks_private_cross_module scope link ws sym hwf hres hcross,
   htmlLinkIndexBuild_only_public mods k e hhtmlMem⟩

/-! ============================================================================
    Part 6: Concrete Executable/Decidable Negative-Control Counterexamples (`¬ ...`)
    ============================================================================ -/

/-- Buggy scanner 1: drops inline-code backtick skipping, markdown URL check, and escape guard. -/
def buggyScanNaiveFuel (lineIdx : Nat) (kind : DocCommentKind) (blkEnd : Int) :
    Nat → Nat → List Char → List DocLinkOccurrence
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, col, '[' :: cs =>
    match scanBracketInner [] cs with
    | none => buggyScanNaiveFuel lineIdx kind blkEnd fuel (col + 1) cs
    | some (tc, ac) =>
      if tc.isEmpty then buggyScanNaiveFuel lineIdx kind blkEnd fuel (col + 1) cs
      else
        let em := if isValidTargetChars tc then
          [{ target := String.ofList tc, line := lineIdx, startCol := col,
             endCol := col + tc.length + 2, kind := kind, docBlockEndLine := blkEnd }]
        else []
        em ++ buggyScanNaiveFuel lineIdx kind blkEnd fuel (col + tc.length + 2) ac
  | fuel + 1, col, _ :: cs => buggyScanNaiveFuel lineIdx kind blkEnd fuel (col + 1) cs

def buggyScanNaive (lineIdx : Nat) (kind : DocCommentKind) (blkEnd : Int)
    (col : Nat) (cs : List Char) : List DocLinkOccurrence :=
  buggyScanNaiveFuel lineIdx kind blkEnd cs.length col cs

/-- Negative Control 1: Dropping inline-code skipping leaks `[param]` inside `` `[param]` ``. -/
theorem neg_ctrl_dropping_inline_code_skip_leaks_param :
    let line := "`[param]`".toList
    scanLineChars 0 .itemDoc 0 0 line = [] ∧
    ¬ (buggyScanNaive 0 .itemDoc 0 0 line = []) := by
  decide

/-- Buggy scanner 2: drops fenced code block state tracking. -/
def buggyScanNoFenceTracking (allLines : List (List Char)) (lineIdx : Nat) :
    List (List Char) → List DocLinkOccurrence
  | [] => []
  | ln :: rest =>
    match classifyDocLineChars ln with
    | none => buggyScanNoFenceTracking allLines (lineIdx + 1) rest
    | some (kind, body) =>
      let blkEnd : Int :=
        match kind with
        | .itemDoc => Int.ofNat (findItemDocBlockEndAux allLines lineIdx)
        | .moduleDoc => -1
      scanLineChars lineIdx kind blkEnd (ln.length - body.length) body ++
        buggyScanNoFenceTracking allLines (lineIdx + 1) rest

/-- Negative Control 2: Dropping fence tracking leaks `[param]` inside a ` ``` ` fenced block. -/
theorem neg_ctrl_dropping_fence_tracking_leaks_param :
    let doc := [
      "/// ```zed".toList,
      "/// x = [param]".toList,
      "/// ```".toList
    ]
    scanDocLines doc = [] ∧
    ¬ (buggyScanNoFenceTracking doc 0 doc = []) := by
  decide

/-- Negative Control 3: Dropping the Markdown URL suffix guard leaks `[docs](https://zed.dev)`. -/
theorem neg_ctrl_dropping_md_url_guard_leaks_external_link :
    let line := "See [docs](https://zed.dev) and [ref][id]".toList
    scanLineChars 0 .itemDoc 0 0 line = [] ∧
    ¬ (buggyScanNaive 0 .itemDoc 0 0 line = []) := by
  decide

/-- Negative Control 4: Dropping backslash escape handling leaks `\[param]`. -/
theorem neg_ctrl_dropping_escape_guard_leaks_escaped_bracket :
    let line := "\\[param]".toList
    scanLineChars 0 .itemDoc 0 0 line = [] ∧
    ¬ (buggyScanNaive 0 .itemDoc 0 0 line = []) := by
  decide

def fxParamX : DocSymbolEntry :=
  { name := "x", kind := .parameter, signatureLine := "parameter x: int",
    docSummary := none, uri := "file:///a.zed", line := 4, col := 8,
    startByte := 40, endByte := 41, isLocal := true }

def fxPrivateHelper : DocSymbolEntry :=
  { name := "secret_helper", kind := .func, signatureLine := "local fn secret_helper() -> int",
    docSummary := none, uri := "file:///b.zed", line := 2, col := 0,
    startByte := 20, endByte := 33, isLocal := true }

def fxPublicHelper : DocSymbolEntry :=
  { name := "public_helper", kind := .func, signatureLine := "fn public_helper() -> int",
    docSummary := none, uri := "file:///b.zed", line := 5, col := 0,
    startByte := 60, endByte := 73, isLocal := false }

def fxImportB : DocImportEntry :=
  { isSelective := true, modulePath := ["b"], itemName := "secret_helper",
    line := 0, col := 0, startByte := 0, endByte := 24 }

def fxScopeA : DocModuleScope :=
  { uri := "file:///a.zed",
    decls := [{ declStartLine := 4, declEndLine := 8, name := "foo",
                params := [fxParamX], fields := [], atoms := [] }],
    topSymbols := [], qualifiedSymbols := [], atoms := [], imports := [fxImportB] }

def fxScopeB : DocModuleScope :=
  { uri := "file:///b.zed", decls := [],
    topSymbols := [("secret_helper", fxPrivateHelper), ("public_helper", fxPublicHelper)],
    qualifiedSymbols := [], atoms := [], imports := [] }

def fxWs : WorkspaceScopes :=
  [("file:///a.zed", fxScopeA), ("file:///b.zed", fxScopeB)]

def buggyFindOwnerNoModuleGuard (scope : DocModuleScope) (_link : DocLinkOccurrence) :
    Option DocDeclScope :=
  scope.decls.head?

/-- Negative Control 5 (LSP): Dropping `#moduleDoc` owner isolation leaks param `x` into `//!`. -/
theorem neg_ctrl_dropping_moduleDoc_isolation_leaks_param_lsp :
    let modLink : DocLinkOccurrence :=
      { target := "x", line := 0, startCol := 4, endCol := 7,
        kind := .moduleDoc, docBlockEndLine := -1 }
    resolveDocLinkSymbol fxScopeA modLink fxWs = none ∧
    ¬ (resolveUnqualifiedTarget fxScopeA (buggyFindOwnerNoModuleGuard fxScopeA modLink) "x" fxWs = none) := by
  decide

def buggyResolveImportedNoPrivacy (curUri : String) (imp : DocImportEntry) (symName : String)
    (ws : WorkspaceScopes) : DocSymbolEntry :=
  let fallback := mkImportFallback curUri imp symName
  match findSiblingScope curUri imp.modulePath ws with
  | none => fallback
  | some sibScope =>
    match lookupMap sibScope.topSymbols symName with
    | none => fallback
    | some sym => sym

/-- Negative Control 6 (LSP): Dropping `isLocal` guard leaks `file:///b.zed`'s private symbol. -/
theorem neg_ctrl_dropping_isLocal_guard_leaks_private_symbol_lsp :
    let soundSym := resolveImportedSymbol "file:///a.zed" fxImportB "secret_helper" fxWs
    let buggySym := buggyResolveImportedNoPrivacy "file:///a.zed" fxImportB "secret_helper" fxWs
    soundSym.isLocal = false ∧
    soundSym.uri = "file:///a.zed" ∧
    ¬ (buggySym.isLocal = false) ∧
    ¬ (buggySym.uri = "file:///a.zed") := by
  decide

/-- Negative Control 7 (LSP): Dropping the `MAX_ANNOT_GAP_LINES = 6` window leaks distant params. -/
theorem neg_ctrl_dropping_annot_window_leaks_distant_param :
    let distantScope : DocModuleScope :=
      { fxScopeA with decls := [{ declStartLine := 20, declEndLine := 25, name := "far",
                                  params := [fxParamX], fields := [], atoms := [] }] }
    let orphanLink : DocLinkOccurrence :=
      { target := "x", line := 0, startCol := 4, endCol := 7,
        kind := .itemDoc, docBlockEndLine := 0 }
    findOwnerDecl distantScope orphanLink = none ∧
    resolveDocLinkSymbol distantScope orphanLink fxWs = none ∧
    ¬ (buggyFindOwnerNoModuleGuard distantScope orphanLink = none) := by
  decide

def buggyInsertAllItems (m : HtmlDocModule) (modHref : String) :
    List HtmlDocItem → List (String × HtmlSymbolEntry) → List (String × HtmlSymbolEntry)
  | [], acc => acc
  | item :: rest, acc =>
    let anchor := itemAnchorId item
    let entry : HtmlSymbolEntry :=
      { pkg := m.pkg, modPath := m.modPath, kind := item.kind,
        qualifiedName := item.qualifiedName, hrefFromModule := modHref ++ "#" ++ anchor,
        anchor := anchor, signature := item.signature }
    let mq := m.modPath ++ "." ++ item.qualifiedName
    buggyInsertAllItems m modHref rest ((mq, entry) :: acc)

/-- Negative Control 8 (HTML Docgen): Dropping `isLocal` filter leaks private items cross-module. -/
theorem neg_ctrl_dropping_isLocal_guard_leaks_private_symbol_html :
    let modB : HtmlDocModule :=
      { pkg := "p", modPath := "b", imports := [],
        items := [{ name := "secret_helper", qualifiedName := "secret_helper",
                    kind := .fnItem, params := [], typeParams := [], fields := [],
                    signature := "local fn secret_helper()", isLocal := true }] }
    let modA : HtmlDocModule :=
      { pkg := "p", modPath := "a", imports := [fxImportB], items := [] }
    let soundIdx := htmlLinkIndexBuild [modA, modB]
    let buggyIdx : HtmlLinkIndex :=
      { exact := buggyInsertAllItems modB (moduleRelHref "p" "b") modB.items [], modules := [] }
    let ctxA : HtmlLinkContext := { mod := modA, item := none }
    htmlLinkIndexResolve soundIdx ctxA "secret_helper" = .linkUnresolved "secret_helper" ∧
    ¬ (htmlLinkIndexResolve buggyIdx ctxA "secret_helper" = .linkUnresolved "secret_helper") := by
  decide

/-- Negative Control 9 (HTML Docgen Path Safety): Dropping `safePathSegment` allows `..` traversal. -/
theorem neg_ctrl_dropping_path_sanitizer_allows_traversal :
    let evil := "../etc/passwd".toList
    hasNoDoubleDot (safePathSegmentChars evil) = true ∧
    ¬ (hasNoDoubleDot evil = true) := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Witnesses (`decide`)
    ============================================================================ -/

/-- Witness 1: End-to-end scanner witness exercising inline code, fenced block, markdown URL,
    reference link, escaped bracket, `////` non-doc comment, and valid `[param]`/`[a.b]`/`[#err]`. -/
theorem witness_scanner_exclusions_and_valid_links :
    let doc := [
      "//! Module doc with `[ignored]` and [site](https://zed.dev) and \\[esc]".toList,
      "/// ```zed".toList,
      "/// y = [fenced_param]".toList,
      "/// ```".toList,
      "//// Not a doc comment [ignored_four_slash]".toList,
      "/// Uses [x], [Point.dist], and [#err] not [lbl][ref].".toList
    ]
    (scanDocLines doc).map (·.target) = ["x", "Point.dist", "#err"] := by
  decide

/-- Witness 2: End-to-end LSP F12 + Hover + DocumentLink coherence witness. -/
theorem witness_lsp_f12_hover_doclink_agreement :
    let doc := [
      "/// Returns [x] plus one.".toList,
      "fn foo(x: int) -> int { x + 1 }".toList
    ]
    let scope : DocModuleScope :=
      { uri := "file:///a.zed",
        decls := [{ declStartLine := 1, declEndLine := 1, name := "foo",
                    params := [{ fxParamX with line := 1, col := 7 }],
                    fields := [], atoms := [] }],
        topSymbols := [("x", { fxPublicHelper with name := "x", uri := "file:///a.zed", line := 99 })],
        qualifiedSymbols := [], atoms := [], imports := [] }
    let resPos := resolveDocLinkAtPos doc scope [] 0 13
    let resLinks := collectDocLinksInSource doc scope []
    resPos.isSome = true ∧
    resLinks.length = 1 ∧
    (resLinks.head?.map (·.targetUri) = some "file:///a.zed#L2,8") := by
  decide

/-- Witness 3: Exported sibling symbol resolves cross-module while private sibling falls back. -/
theorem witness_cross_module_public_vs_private :
    let impPub : DocImportEntry :=
      { isSelective := true, modulePath := ["b"], itemName := "public_helper",
        line := 0, col := 0, startByte := 0, endByte := 24 }
    let rPub := resolveImportedSymbol "file:///a.zed" impPub "public_helper" fxWs
    let rPriv := resolveImportedSymbol "file:///a.zed" fxImportB "secret_helper" fxWs
    rPub.uri = "file:///b.zed" ∧
    rPub.isLocal = false ∧
    rPriv.uri = "file:///a.zed" ∧
    rPriv.kind = .imported ∧
    rPriv.isLocal = false := by
  decide

/-- Witness 4: HTML docgen `safePathSegment` neutralizes XSS, slashes, and `..` traversal. -/
theorem witness_html_safe_path_segment :
    hasNoDoubleDot (safePathSegmentChars "../../<script>alert('x')</script>".toList) = true ∧
    (safePathSegmentChars "../../<script>alert('x')</script>".toList).all (fun c => !isUnsafeHrefChar c) = true ∧
    safePathSegment "..." = "item" ∧
    safePathSegment "std.io" = "std.io" := by
  decide

end ZedVerify.LspDocLinkResolveSound
