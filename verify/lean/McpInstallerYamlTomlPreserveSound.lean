/-
  Wave w89 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/McpInstallerYamlTomlPreserveSound.lean

  CLAUDE_AUDIT D22 — MCP Installer YAML/TOML Config Validator & Idempotent Upsert Soundness:
  Formalizes and machine-proves in pure Lean 4.36 (Init only, zero Mathlib, fully machine-checked, zero trust assumptions):

    1. Byte/Char Lexical Primitives:
       Exact ASCII constants, whitespace trimming, NUL-byte detection, inline comment stripping,
       and triple-quote lookahead matching `zed/selfhost/zedc_full/mcp_install_validate.zed`
       and `zed/selfhost/zedc_full/mcp_install_yaml_toml.zed`.
    2. Fail-Closed TOML Structural Validator (`validateTomlLines`):
       Validates multiline strings (including 4-quote closings `"""...""""`), inline tables
       (`{ ... }`), arrays (`[ ... ]`), section headers with trailing comments (`[s] # c`,
       `[[s]] # c`), and key-value assignments, while failing closed on NUL bytes, unclosed
       headers/brackets/braces, empty headers, missing `=`, and unterminated strings.
    3. Fail-Closed YAML Structural Validator (`validateYamlLines`):
       Validates plain scalars with embedded apostrophes/quotes (quotes open ONLY at value/key
       start via `canQ`), lists indented at the same level as their parent bare key (`keyInd`),
       block scalars (`|`, `>`, `|-2 # comment`) whose indented bodies ignore inner quotes,
       document markers (`---`, `...`), and flow collections, while failing closed on NUL bytes,
       leading tabs, unterminated quoted scalars, orphan top-level lists, and malformed lines.
    4. Bit-for-Bit Unrelated Key Preservation & Idempotent Upsert/Removal:
       Proves for both TOML (Codex `[mcp_servers.zed]` and Vibe `[[mcp_servers]]`) and YAML
       (Goose `extensions.zed` and Hermes `mcp_servers.zed`) that:
         - Every unrelated top-level key/section and every unrelated sibling child entry is
           preserved bit-for-bit in exact order and verbatim line content.
         - Upsert is strictly idempotent (`upsert (upsert doc z) z = upsert doc z`).
         - Upsert establishes presence and uniqueness of the `"zed"` entry.
         - Removal after upsert recovers the exact unrelated document.
    5. Transactional Fail-Closed Installer Pipeline (`installConfigValidated`):
       Proves malformed existing YAML/TOML configs fail closed with ZERO disk writes and
       bit-for-bit unchanged filesystem state, idempotent re-installs perform ZERO writes,
       disjoint paths are untouched, and modifying installs write a verbatim backup first.
    6. Concrete Executable `rfl`/`decide` Witnesses & 6 Negative-Control Refutation Theorems
       (`¬ ...`) covering every D22 positive and negative test case.
    7. Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/McpInstallerYamlTomlPreserveSound.lean
-/

namespace ZedVerify.McpInstallerYamlTomlPreserveSound

/-! ## Section 1: Validation Result Type & Lexical Primitives -/

/-- Decidable validation result for fail-closed config validators. -/
inductive ValResult where
  | ok
  | err (msg : String)
  deriving DecidableEq, Repr

/-- Returns `true` iff `r` is `.ok`. -/
def ValResult.isOk : ValResult → Bool
  | .ok => true
  | .err _ => false

/-- Returns `true` iff character `c` is ASCII horizontal whitespace (space, tab, CR). -/
def isAsciiWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r'

/-- Returns `true` iff character `c` is an ASCII decimal digit `'0'..'9'`. -/
def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- Drops leading ASCII whitespace from a character list. -/
def dropLeadingWs : List Char → List Char
  | [] => []
  | c :: rest => if isAsciiWs c then dropLeadingWs rest else c :: rest

/-- Trims leading and trailing ASCII whitespace from a character list. -/
def trimChars (cs : List Char) : List Char :=
  (dropLeadingWs (dropLeadingWs cs).reverse).reverse

/-- Checks whether `cs` starts with prefix `pfx`. -/
def startsWithChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, p :: ps => c == p && startsWithChars cs ps

/-- Checks whether `cs` ends with suffix `sfx`. -/
def endsWithChars (cs sfx : List Char) : Bool :=
  startsWithChars cs.reverse sfx.reverse

/-- Returns `true` iff `cs` contains an embedded NUL character (`\x00`). -/
def hasNulChar (cs : List Char) : Bool :=
  cs.any (fun c => c.toNat == 0)

/-- Returns `true` iff any line in `lines` contains a NUL character. -/
def linesHaveNul (lines : List (List Char)) : Bool :=
  lines.any hasNulChar

/-- Returns `true` iff every line in `lines` trims to empty. -/
def linesAllBlank (lines : List (List Char)) : Bool :=
  lines.all (fun ln => (trimChars ln).isEmpty)

/-- Returns `(indentCount, hasLeadingTab)` for a YAML line, matching `yaml_leading_indent`. -/
def yamlLeadingIndentAux : List Char → Nat → Bool → Nat × Bool
  | [], cnt, tab => (cnt, tab)
  | c :: rest, cnt, tab =>
      if c == ' ' then yamlLeadingIndentAux rest (cnt + 1) tab
      else if c == '\t' then yamlLeadingIndentAux rest (cnt + 1) true
      else (cnt, tab)

def yamlLeadingIndent (ln : List Char) : Nat × Bool :=
  yamlLeadingIndentAux ln 0 false

/-- Strips trailing `#` comment outside quotes from `ln` and trims whitespace, matching
    `strip_inline_comment` in `mcp_install_yaml_toml.zed`. -/
def stripInlineCommentAux
    (reqWs : Bool) : List Char → Bool → Bool → Bool → Option Char → List Char → List Char
  | [], _, _, _, _, acc => trimChars acc.reverse
  | c :: rest, dq, sq, esc, prev, acc =>
      if dq then
        let esc' := !esc && c == '\\'
        let dq' := if !esc && c == '"' then false else true
        stripInlineCommentAux reqWs rest dq' sq esc' (some c) (c :: acc)
      else if sq then
        let sq' := if c == '\'' then false else true
        stripInlineCommentAux reqWs rest dq sq' false (some c) (c :: acc)
      else if c == '#' && (!reqWs || match prev with
          | none => true
          | some p => p == ' ' || p == '\t') then
        trimChars acc.reverse
      else if c == '"' then
        stripInlineCommentAux reqWs rest true false false (some c) (c :: acc)
      else if c == '\'' then
        stripInlineCommentAux reqWs rest false true false (some c) (c :: acc)
      else
        stripInlineCommentAux reqWs rest false false false (some c) (c :: acc)

def stripInlineComment (ln : List Char) (reqWs : Bool) : List Char :=
  stripInlineCommentAux reqWs ln false false false none []

/-! ## Section 2: Fail-Closed TOML Structural Validator (CLAUDE_AUDIT D22) -/

/-- Per-line TOML scanner state matching `TomlStep` in `mcp_install_validate.zed`. -/
structure TomlLineState where
  mlDq : Bool
  mlSq : Bool
  inDq : Bool
  inSq : Bool
  esc : Bool
  brk : Nat
  brc : Nat
  hasEq : Bool
  hasKeyBeforeEq : Bool
  codeChars : List Char  -- reversed non-comment code characters
  err : Option String
  deriving DecidableEq, Repr

/-- Structurally recursive fuel-bounded TOML line scanner handling 4-quote multiline string
    closings (`"""...""""`), inline tables, arrays, and trailing `#` comments. -/
def scanTomlCharsFuel : Nat → List Char → TomlLineState → TomlLineState
  | 0, _, st => st
  | _ + 1, [], st => st
  | fuel + 1, c :: rest, st =>
      if st.err.isSome then
        st
      else if st.mlDq then
        if st.esc then
          scanTomlCharsFuel fuel rest { st with esc := false }
        else if c == '\\' then
          scanTomlCharsFuel fuel rest { st with esc := true }
        else if c == '"' && startsWithChars rest ['"', '"'] then
          if startsWithChars rest ['"', '"', '"'] then
            -- 4-quote closing: consume 1 quote as content, then close on remaining 3
            scanTomlCharsFuel fuel rest st
          else
            scanTomlCharsFuel fuel (rest.drop 2) { st with mlDq := false, codeChars := '"' :: st.codeChars }
        else
          scanTomlCharsFuel fuel rest st
      else if st.mlSq then
        if c == '\'' && startsWithChars rest ['\'', '\''] then
          if startsWithChars rest ['\'', '\'', '\''] then
            scanTomlCharsFuel fuel rest st
          else
            scanTomlCharsFuel fuel (rest.drop 2) { st with mlSq := false, codeChars := '\'' :: st.codeChars }
        else
          scanTomlCharsFuel fuel rest st
      else if st.inDq then
        if st.esc then
          scanTomlCharsFuel fuel rest { st with esc := false }
        else if c == '\\' then
          scanTomlCharsFuel fuel rest { st with esc := true }
        else if c == '"' then
          scanTomlCharsFuel fuel rest { st with inDq := false, codeChars := '"' :: st.codeChars }
        else
          scanTomlCharsFuel fuel rest st
      else if st.inSq then
        if c == '\'' then
          scanTomlCharsFuel fuel rest { st with inSq := false, codeChars := '\'' :: st.codeChars }
        else
          scanTomlCharsFuel fuel rest st
      else
        -- Outside string literals
        if c == '#' then
          st
        else if c == '"' then
          if startsWithChars rest ['"', '"'] then
            scanTomlCharsFuel fuel (rest.drop 2) { st with mlDq := true, codeChars := '"' :: st.codeChars }
          else
            scanTomlCharsFuel fuel rest { st with inDq := true, codeChars := '"' :: st.codeChars }
        else if c == '\'' then
          if startsWithChars rest ['\'', '\''] then
            scanTomlCharsFuel fuel (rest.drop 2) { st with mlSq := true, codeChars := '\'' :: st.codeChars }
          else
            scanTomlCharsFuel fuel rest { st with inSq := true, codeChars := '\'' :: st.codeChars }
        else
          let nonWs := !isAsciiWs c
          let st1 := if nonWs then { st with codeChars := c :: st.codeChars } else st
          if c == '=' && !st.hasEq && st.brk == 0 && st.brc == 0 then
            let hasKey := !st.codeChars.isEmpty
            scanTomlCharsFuel fuel rest { st1 with hasEq := true, hasKeyBeforeEq := hasKey }
          else if c == '[' then
            scanTomlCharsFuel fuel rest { st1 with brk := st.brk + 1 }
          else if c == ']' then
            if st.brk == 0 then
              { st1 with err := some "unexpected `]` in TOML config" }
            else
              scanTomlCharsFuel fuel rest { st1 with brk := st.brk - 1 }
          else if c == '{' then
            scanTomlCharsFuel fuel rest { st1 with brc := st.brc + 1 }
          else if c == '}' then
            if st.brc == 0 then
              { st1 with err := some "unexpected `}` in TOML config" }
            else
              scanTomlCharsFuel fuel rest { st1 with brc := st.brc - 1 }
          else
            scanTomlCharsFuel fuel rest st1

def scanTomlChars (cs : List Char) (st : TomlLineState) : TomlLineState :=
  scanTomlCharsFuel cs.length cs st

/-- Cross-line TOML validator state. -/
structure TomlValState where
  mlDq : Bool
  mlSq : Bool
  brk : Nat
  brc : Nat
  err : Option String
  deriving DecidableEq, Repr

/-- Checks a top-level non-blank, non-comment TOML line after lexical scanning. -/
def checkTomlTopLine (tr : List Char) (st : TomlLineState) : Option String :=
  let code := st.codeChars.reverse
  if startsWithChars tr ['[', '['] then
    if st.brk != 0 || code.length < 5 || !endsWithChars code [']', ']'] then
      some "unterminated TOML array-of-tables header"
    else none
  else if startsWithChars tr ['['] then
    if st.brk != 0 || code.length < 3 || !endsWithChars code [']'] then
      some "unterminated TOML table header"
    else none
  else if !st.hasEq then
    some "malformed TOML line (missing `=`)"
  else if !st.hasKeyBeforeEq then
    some "malformed TOML line (empty key before `=`)"
  else
    none

/-- Steps the TOML validator across one line. -/
def stepTomlLine (vs : TomlValState) (ln : List Char) : TomlValState :=
  match vs.err with
  | some _ => vs
  | none =>
      let tr := trimChars ln
      let wasTop := !vs.mlDq && !vs.mlSq && vs.brk == 0 && vs.brc == 0
      if wasTop && (tr.isEmpty || startsWithChars tr ['#']) then
        vs
      else
        let init : TomlLineState := {
          mlDq := vs.mlDq, mlSq := vs.mlSq, inDq := false, inSq := false, esc := false,
          brk := vs.brk, brc := vs.brc, hasEq := false, hasKeyBeforeEq := false,
          codeChars := [], err := none
        }
        let sc := scanTomlChars ln init
        let lineErr :=
          match sc.err with
          | some e => some e
          | none =>
              if sc.inDq || sc.inSq then some "unterminated TOML string literal"
              else if wasTop then checkTomlTopLine tr sc
              else none
        match lineErr with
        | some e => { vs with err := some e }
        | none => { mlDq := sc.mlDq, mlSq := sc.mlSq, brk := sc.brk, brc := sc.brc, err := none }

/-- Fail-closed structural TOML validator matching `validate_toml_config`. -/
def validateTomlLines (lines : List (List Char)) : ValResult :=
  if linesAllBlank lines then
    .ok
  else if linesHaveNul lines then
    .err "TOML config contains NUL byte"
  else
    let init : TomlValState := { mlDq := false, mlSq := false, brk := 0, brc := 0, err := none }
    let fin := lines.foldl stepTomlLine init
    match fin.err with
    | some e => .err e
    | none =>
        if fin.mlDq || fin.mlSq then
          .err "unterminated TOML multiline string"
        else if fin.brk != 0 || fin.brc != 0 then
          .err "unclosed TOML array or inline table"
        else
          .ok

/-! ## Section 3: Fail-Closed YAML Structural Validator (CLAUDE_AUDIT D22) -/

/-- Per-line YAML scanner state matching `YamlStep` in `mcp_install_validate.zed`. -/
structure YamlLineState where
  inDq : Bool
  inSq : Bool
  esc : Bool
  canQ : Bool
  lastNb : Option Char
  brk : Nat
  brc : Nat
  hasColon : Bool
  err : Option String
  deriving DecidableEq, Repr

/-- Structurally recursive fuel-bounded YAML line scanner; opens quoted scalars ONLY when
    `canQ = true`, so plain scalars with embedded apostrophes/quotes parse cleanly. -/
def scanYamlCharsFuel : Nat → List Char → Option Char → YamlLineState → YamlLineState
  | 0, _, _, st => st
  | _ + 1, [], _, st => st
  | fuel + 1, c :: rest, prev, st =>
      if st.err.isSome then
        st
      else if st.inDq then
        if st.esc then
          scanYamlCharsFuel fuel rest (some c) { st with esc := false, lastNb := some c }
        else if c == '\\' then
          scanYamlCharsFuel fuel rest (some c) { st with esc := true, lastNb := some c }
        else if c == '"' then
          scanYamlCharsFuel fuel rest (some c) { st with inDq := false, lastNb := some c }
        else
          scanYamlCharsFuel fuel rest (some c) { st with lastNb := some c }
      else if st.inSq then
        if c == '\'' then
          if startsWithChars rest ['\''] then
            -- YAML doubled single-quote escape `''`
            scanYamlCharsFuel fuel (rest.drop 1) (some '\'') { st with lastNb := some '\'' }
          else
            scanYamlCharsFuel fuel rest (some c) { st with inSq := false, lastNb := some c }
        else
          scanYamlCharsFuel fuel rest (some c) { st with lastNb := some c }
      else
        -- Outside quoted scalars
        if c == '#' && (match prev with
            | none => true
            | some p => p == ' ' || p == '\t') then
          st
        else if isAsciiWs c then
          scanYamlCharsFuel fuel rest (some c) st
        else if st.canQ && c == '"' then
          scanYamlCharsFuel fuel rest (some c) { st with inDq := true, canQ := false, lastNb := some c }
        else if st.canQ && c == '\'' then
          scanYamlCharsFuel fuel rest (some c) { st with inSq := true, canQ := false, lastNb := some c }
        else
          let st1 := { st with lastNb := some c }
          if c == ':' then
            scanYamlCharsFuel fuel rest (some c) { st1 with hasColon := true, canQ := true }
          else if c == '-' && st.canQ && (rest.isEmpty || startsWithChars rest [' '] || startsWithChars rest ['\t']) then
            scanYamlCharsFuel fuel rest (some c) { st1 with canQ := true }
          else if c == '[' then
            scanYamlCharsFuel fuel rest (some c) { st1 with brk := st.brk + 1, canQ := true }
          else if c == ']' then
            if st.brk == 0 then
              { st1 with canQ := false, err := some "unexpected `]` in YAML config" }
            else
              scanYamlCharsFuel fuel rest (some c) { st1 with brk := st.brk - 1, canQ := false }
          else if c == '{' then
            scanYamlCharsFuel fuel rest (some c) { st1 with brc := st.brc + 1, canQ := true }
          else if c == '}' then
            if st.brc == 0 then
              { st1 with canQ := false, err := some "unexpected `}` in YAML config" }
            else
              scanYamlCharsFuel fuel rest (some c) { st1 with brc := st.brc - 1, canQ := false }
          else if c == ',' then
            scanYamlCharsFuel fuel rest (some c) { st1 with canQ := true }
          else
            scanYamlCharsFuel fuel rest (some c) { st1 with canQ := false }

def scanYamlChars (cs : List Char) (prev : Option Char) (st : YamlLineState) : YamlLineState :=
  scanYamlCharsFuel cs.length cs prev st

/-- Strips trailing YAML `#` comment (at start or after space/tab). -/
def stripYamlCommentAux : List Char → Option Char → List Char → List Char
  | [], _, acc => acc.reverse
  | c :: rest, prev, acc =>
      if c == '#' && (match prev with
          | none => true
          | some p => p == ' ' || p == '\t') then
        acc.reverse
      else
        stripYamlCommentAux rest (some c) (c :: acc)

/-- Returns `true` iff YAML line opens a block scalar (`|`, `>`, `|-`, `>+`, `|-2 # comment`). -/
def opensYamlBlockScalar (ln : List Char) : Bool :=
  let noComment := stripYamlCommentAux ln none []
  let afterColon := noComment.dropWhile (fun c => c != ':')
  match afterColon with
  | ':' :: rest =>
      let trimmed := dropLeadingWs rest
      match trimmed with
      | b0 :: tail =>
          (b0 == '|' || b0 == '>') &&
          tail.all (fun bk =>
            bk == '-' || bk == '+' || isAsciiWs bk || isAsciiDigit bk)
      | [] => false
  | _ => false

/-- Cross-line YAML validator state. -/
structure YamlValState where
  blkInd : Option Nat
  keyInd : Option Nat
  brk : Nat
  brc : Nat
  err : Option String
  deriving DecidableEq, Repr

/-- Steps the YAML validator across one line, matching `validate_yaml_config` and
    `check_yaml_active_line`. -/
def stepYamlLine (expectList : Bool) (vs : YamlValState) (ln : List Char) : YamlValState :=
  match vs.err with
  | some _ => vs
  | none =>
      let tr := trimChars ln
      let (ind, hasTab) := yamlLeadingIndent ln
      let inBlk := match vs.blkInd with
        | some bi => tr.isEmpty || ind > bi
        | none => false
      if inBlk then
        vs
      else if tr.isEmpty || startsWithChars tr ['#'] || tr == ['-', '-', '-'] || tr == ['.', '.', '.'] then
        { vs with blkInd := none }
      else if hasTab then
        { vs with blkInd := none, keyInd := none, err := some "YAML indentation cannot use tab characters" }
      else
        let wasTop := vs.brk == 0 && vs.brc == 0 && ind == 0
        let isList := tr == ['-'] || startsWithChars tr ['-', ' ']
        let init : YamlLineState := {
          inDq := false, inSq := false, esc := false, canQ := true,
          lastNb := none, brk := vs.brk, brc := vs.brc, hasColon := false, err := none
        }
        let sc := scanYamlChars ln none init
        let lineErr :=
          match sc.err with
          | some e => some e
          | none =>
              if sc.inDq || sc.inSq then some "unterminated YAML string literal"
              else none
        match lineErr with
        | some e => { vs with blkInd := none, keyInd := none, err := some e }
        | none =>
            if wasTop && expectList && tr != ['[', ']'] && !isList && !startsWithChars tr ['['] then
              { vs with blkInd := none, keyInd := none, err := some "expected top-level YAML list entry" }
            else if wasTop && !expectList && tr != ['{', '}'] && !sc.hasColon &&
                !startsWithChars tr ['{'] && !(isList && vs.keyInd == some 0) then
              { vs with blkInd := none, keyInd := none, err := some "malformed top-level YAML mapping line" }
            else
              let bareKey := sc.lastNb == some ':'
              let nblk := if opensYamlBlockScalar ln then some ind else none
              let nkey :=
                if bareKey then some ind
                else match vs.keyInd with
                  | some ki => if ind > ki || (ind == ki && isList) then some ki else none
                  | none => none
              { blkInd := nblk, keyInd := nkey, brk := sc.brk, brc := sc.brc, err := none }

/-- Fail-closed structural YAML validator matching `validate_yaml_config`. -/
def validateYamlLines (lines : List (List Char)) (expectList : Bool) : ValResult :=
  if linesAllBlank lines then
    .ok
  else if linesHaveNul lines then
    .err "YAML config contains NUL byte"
  else
    let init : YamlValState := { blkInd := none, keyInd := none, brk := 0, brc := 0, err := none }
    let fin := lines.foldl (stepYamlLine expectList) init
    match fin.err with
    | some e => .err e
    | none =>
        if fin.brk != 0 || fin.brc != 0 then
          .err "unclosed YAML flow collection"
        else
          .ok

/-! ## Section 4: Validator Soundness & Error-Absorption Theorems -/

/-- Helper: once `TomlValState` has an error, `stepTomlLine` absorbs all remaining lines. -/
theorem stepTomlLine_err_absorbing (vs : TomlValState) (e : String) (ln : List Char)
    (h : vs.err = some e) :
    stepTomlLine vs ln = vs := by
  unfold stepTomlLine
  rw [h]

/-- Helper: folding `stepTomlLine` from an error state preserves the error state. -/
theorem foldl_stepTomlLine_err_absorbing (lines : List (List Char)) (vs : TomlValState) (e : String)
    (h : vs.err = some e) :
    lines.foldl stepTomlLine vs = vs := by
  induction lines with
  | nil => rfl
  | cons ln rest ih =>
      simp only [List.foldl_cons]
      rw [stepTomlLine_err_absorbing vs e ln h]
      exact ih

/-- Helper: once `YamlValState` has an error, `stepYamlLine` absorbs all remaining lines. -/
theorem stepYamlLine_err_absorbing (expectList : Bool) (vs : YamlValState) (e : String)
    (ln : List Char) (h : vs.err = some e) :
    stepYamlLine expectList vs ln = vs := by
  unfold stepYamlLine
  rw [h]

/-- Helper: folding `stepYamlLine` from an error state preserves the error state. -/
theorem foldl_stepYamlLine_err_absorbing (expectList : Bool) (lines : List (List Char))
    (vs : YamlValState) (e : String) (h : vs.err = some e) :
    lines.foldl (stepYamlLine expectList) vs = vs := by
  induction lines with
  | nil => rfl
  | cons ln rest ih =>
      simp only [List.foldl_cons]
      rw [stepYamlLine_err_absorbing expectList vs e ln h]
      exact ih

/-- Theorem 1: Empty or all-blank TOML configs always validate cleanly. -/
theorem validateToml_empty_ok (lines : List (List Char)) (h : linesAllBlank lines = true) :
    validateTomlLines lines = .ok := by
  unfold validateTomlLines
  simp [h]

/-- Theorem 2: Any non-blank TOML config containing an embedded NUL byte fails closed. -/
theorem validateToml_nul_fails_closed (lines : List (List Char))
    (hnb : linesAllBlank lines = false) (hnul : linesHaveNul lines = true) :
    validateTomlLines lines = .err "TOML config contains NUL byte" := by
  unfold validateTomlLines
  simp [hnb, hnul]

/-- Theorem 3: Empty or all-blank YAML configs always validate cleanly. -/
theorem validateYaml_empty_ok (lines : List (List Char)) (expectList : Bool)
    (h : linesAllBlank lines = true) :
    validateYamlLines lines expectList = .ok := by
  unfold validateYamlLines
  simp [h]

/-- Theorem 4: Any non-blank YAML config containing an embedded NUL byte fails closed. -/
theorem validateYaml_nul_fails_closed (lines : List (List Char)) (expectList : Bool)
    (hnb : linesAllBlank lines = false) (hnul : linesHaveNul lines = true) :
    validateYamlLines lines expectList = .err "YAML config contains NUL byte" := by
  unfold validateYamlLines
  simp [hnb, hnul]

/-- Theorem 5: A top-level blank or `#` comment line in TOML preserves validator state unchanged. -/
theorem stepTomlLine_top_comment_noop (vs : TomlValState) (ln : List Char)
    (herr : vs.err = none)
    (hmlDq : vs.mlDq = false) (hmlSq : vs.mlSq = false)
    (hbrk : vs.brk = 0) (hbrc : vs.brc = 0)
    (hcom : (trimChars ln).isEmpty = true ∨ startsWithChars (trimChars ln) ['#'] = true) :
    stepTomlLine vs ln = vs := by
  unfold stepTomlLine
  rw [herr]
  cases hcom with
  | inl he => simp [hmlDq, hmlSq, hbrk, hbrc, he]
  | inr hc => simp [hmlDq, hmlSq, hbrk, hbrc, hc]

/-- Theorem 6: A YAML line with leading tab indentation outside a block scalar fails closed. -/
theorem stepYamlLine_leading_tab_fails (expectList : Bool) (vs : YamlValState) (ln : List Char)
    (herr : vs.err = none)
    (hblk : vs.blkInd = none)
    (htr : (trimChars ln).isEmpty = false)
    (hcom : startsWithChars (trimChars ln) ['#'] = false)
    (hdoc1 : trimChars ln ≠ ['-', '-', '-'])
    (hdoc2 : trimChars ln ≠ ['.', '.', '.'])
    (htab : (yamlLeadingIndent ln).2 = true) :
    (stepYamlLine expectList vs ln).err = some "YAML indentation cannot use tab characters" := by
  unfold stepYamlLine
  rw [herr]
  cases hli : yamlLeadingIndent ln with
  | mk ind tab =>
      simp only [hli] at htab
      subst htab
      simp [hblk, htr, hcom, hdoc1, hdoc2]

/-- Theorem 7: A YAML comment or document marker line outside a block scalar never produces an error
    and preserves flow bracket/brace depths and parent key indentation. -/
theorem stepYamlLine_comment_or_marker_ok (expectList : Bool) (vs : YamlValState) (ln : List Char)
    (herr : vs.err = none) (hblk : vs.blkInd = none)
    (hmk : (trimChars ln).isEmpty = true ∨ startsWithChars (trimChars ln) ['#'] = true ∨
           trimChars ln = ['-', '-', '-'] ∨ trimChars ln = ['.', '.', '.']) :
    stepYamlLine expectList vs ln = { vs with blkInd := none } := by
  unfold stepYamlLine
  rw [herr]
  rcases hmk with h | h | h | h
  · simp [hblk, h]
  · simp [hblk, h]
  · simp [hblk, h]
  · simp [hblk, h]

/-- Theorem 8: Inside an active YAML block scalar (`blkInd = some bi`), any blank or strictly
    more-indented line is accepted verbatim without lexical quote/syntax rejection. -/
theorem stepYamlLine_in_block_scalar_noop (expectList : Bool) (vs : YamlValState) (bi : Nat)
    (ln : List Char) (herr : vs.err = none) (hblk : vs.blkInd = some bi)
    (hind : (trimChars ln).isEmpty = true ∨ (yamlLeadingIndent ln).1 > bi) :
    stepYamlLine expectList vs ln = vs := by
  unfold stepYamlLine
  rw [herr, hblk]
  cases hli : yamlLeadingIndent ln with
  | mk ind tab =>
      simp only [hli] at hind
      cases hind with
      | inl he => simp [he]
      | inr hgt =>
          have hdec : decide (bi < ind) = true := decide_eq_true hgt
          simp [hdec]

/-- Theorem 9: Any error produced on the first line of a non-blank, NUL-free TOML document
    causes `validateTomlLines` to fail closed regardless of trailing lines. -/
theorem validateToml_first_line_err_fails_closed (ln : List Char) (rest : List (List Char))
    (e : String)
    (hnb : linesAllBlank (ln :: rest) = false)
    (hnul : linesHaveNul (ln :: rest) = false)
    (herr : (stepTomlLine { mlDq := false, mlSq := false, brk := 0, brc := 0, err := none } ln).err = some e) :
    validateTomlLines (ln :: rest) = .err e := by
  have hfold := foldl_stepTomlLine_err_absorbing rest
    (stepTomlLine { mlDq := false, mlSq := false, brk := 0, brc := 0, err := none } ln) e herr
  unfold validateTomlLines
  simp [hnb, hnul, hfold, herr]

/-- Theorem 10: Any error produced on the first line of a non-blank, NUL-free YAML document
    causes `validateYamlLines` to fail closed regardless of trailing lines. -/
theorem validateYaml_first_line_err_fails_closed (ln : List Char) (rest : List (List Char))
    (expectList : Bool) (e : String)
    (hnb : linesAllBlank (ln :: rest) = false)
    (hnul : linesHaveNul (ln :: rest) = false)
    (herr : (stepYamlLine expectList
      { blkInd := none, keyInd := none, brk := 0, brc := 0, err := none } ln).err = some e) :
    validateYamlLines (ln :: rest) expectList = .err e := by
  have hfold := foldl_stepYamlLine_err_absorbing expectList rest
    (stepYamlLine expectList { blkInd := none, keyInd := none, brk := 0, brc := 0, err := none } ln) e herr
  unfold validateYamlLines
  simp [hnb, hnul, hfold, herr]

/-! ## Section 5: Structured Block Preservation & Idempotent Upsert (TOML & YAML) -/

/-- A segmented TOML document block preserving exact verbatim lines (`List (List Char)`). -/
inductive TomlBlock where
  | preamble (lines : List (List Char))
  | table (headerLine : List Char) (bodyLines : List (List Char))
  deriving DecidableEq, Repr

/-- Exact Codex/Grok `[mcp_servers.zed]` header predicate matching `is_codex_zed_header`. -/
def isCodexZedHeaderLine (ln : List Char) : Bool :=
  let c := stripInlineComment ln false
  c == "[mcp_servers.zed]".toList ||
  (startsWithChars c "[mcp_servers.zed.".toList && endsWithChars c [']'])

/-- Exact Vibe `[[mcp_servers]]` header predicate. -/
def isVibeServersHeaderLine (ln : List Char) : Bool :=
  stripInlineComment ln false == "[[mcp_servers]]".toList

/-- Exact Vibe `name = "zed"` / `name = 'zed'` line predicate matching `is_vibe_zed_name_line`. -/
def isVibeZedNameLine (ln : List Char) : Bool :=
  let c := stripInlineComment ln false
  c == "name = \"zed\"".toList || c == "name=\"zed\"".toList ||
  c == "name = 'zed'".toList || c == "name='zed'".toList

/-- Predicate identifying whether a `TomlBlock` belongs to Zed under Codex or Vibe dialect. -/
def isCodexZedBlock : TomlBlock → Bool
  | .preamble _ => false
  | .table hdr _ => isCodexZedHeaderLine hdr

def isVibeZedBlock : TomlBlock → Bool
  | .preamble _ => false
  | .table hdr body => isVibeServersHeaderLine hdr && body.any isVibeZedNameLine

/-- Generic non-clobbering block upserter: replaces the first block satisfying `isTarget` with
    `replacement`, deduplicates any subsequent matching blocks, leaves every non-matching block
    bit-for-bit untouched in exact order, and appends `replacement` if none matched. -/
def upsertBlockAux {α : Type} (isTarget : α → Bool) (replacement : α) :
    List α → Bool → List α
  | [], replaced => if replaced then [] else [replacement]
  | b :: rest, replaced =>
      if isTarget b then
        if replaced then
          upsertBlockAux isTarget replacement rest true
        else
          replacement :: upsertBlockAux isTarget replacement rest true
      else
        b :: upsertBlockAux isTarget replacement rest replaced

def upsertBlock {α : Type} (isTarget : α → Bool) (blocks : List α) (replacement : α) : List α :=
  upsertBlockAux isTarget replacement blocks false

/-- Generic non-clobbering block remover: removes all blocks satisfying `isTarget` while
    preserving every unrelated block bit-for-bit in exact order. -/
def removeBlock {α : Type} (isTarget : α → Bool) (blocks : List α) : List α :=
  blocks.filter (fun b => !isTarget b)

/-- Theorem 11 (Core Preservation): Filtering out target blocks after `upsertBlockAux` yields the
    exact same sequence of unrelated blocks bit-for-bit. -/
theorem upsertBlockAux_filter_unrelated {α : Type} (isTarget : α → Bool) (rep : α)
    (hrep : isTarget rep = true) :
    ∀ (blocks : List α) (replaced : Bool),
      (upsertBlockAux isTarget rep blocks replaced).filter (fun b => !isTarget b) =
      blocks.filter (fun b => !isTarget b)
  | [], true => by simp [upsertBlockAux]
  | [], false => by simp [upsertBlockAux, hrep]
  | b :: rest, replaced => by
      simp only [upsertBlockAux]
      cases hb : isTarget b
      · simp [hb, upsertBlockAux_filter_unrelated isTarget rep hrep rest replaced]
      · cases replaced
        · simp [hb, hrep, upsertBlockAux_filter_unrelated isTarget rep hrep rest true]
        · simp [hb, upsertBlockAux_filter_unrelated isTarget rep hrep rest true]

/-- Theorem 12 (Bit-for-Bit Unrelated Preservation): `upsertBlock` preserves all unrelated blocks
    bit-for-bit in exact order and content. -/
theorem upsertBlock_preserves_unrelated_bit_for_bit {α : Type} (isTarget : α → Bool)
    (blocks : List α) (rep : α) (hrep : isTarget rep = true) :
    (upsertBlock isTarget blocks rep).filter (fun b => !isTarget b) =
    blocks.filter (fun b => !isTarget b) :=
  upsertBlockAux_filter_unrelated isTarget rep hrep blocks false

/-- Theorem 13: Every unrelated block in `blocks` remains a member of `upsertBlock isTarget blocks rep`
    with identical representation. -/
theorem upsertBlock_mem_unrelated {α : Type} (isTarget : α → Bool)
    (blocks : List α) (rep b : α) (hrep : isTarget rep = true)
    (hmem : b ∈ blocks) (hunrel : isTarget b = false) :
    b ∈ upsertBlock isTarget blocks rep := by
  have h1 : b ∈ blocks.filter (fun x => !isTarget x) := by
    simp [List.mem_filter, hmem, hunrel]
  rw [← upsertBlock_preserves_unrelated_bit_for_bit isTarget blocks rep hrep] at h1
  exact (List.mem_filter.mp h1).1

/-- Helper: `upsertBlockAux ... true` leaves no target blocks at all. -/
theorem upsertBlockAux_true_no_target {α : Type} (isTarget : α → Bool) (rep : α) :
    ∀ (blocks : List α),
      (upsertBlockAux isTarget rep blocks true).filter isTarget = []
  | [] => by simp [upsertBlockAux]
  | b :: rest => by
      simp only [upsertBlockAux]
      cases hb : isTarget b
      · simp [hb, upsertBlockAux_true_no_target isTarget rep rest]
      · simp [upsertBlockAux_true_no_target isTarget rep rest]

/-- Theorem 14 (Uniqueness & Presence): After `upsertBlock`, the target entries consist of
    strictly the single singleton `[rep]`. -/
theorem upsertBlock_target_singleton {α : Type} (isTarget : α → Bool) (rep : α)
    (hrep : isTarget rep = true) :
    ∀ (blocks : List α),
      (upsertBlock isTarget blocks rep).filter isTarget = [rep] := by
  intro blocks
  unfold upsertBlock
  induction blocks with
  | nil => simp [upsertBlockAux, hrep]
  | cons b rest ih =>
      simp only [upsertBlockAux]
      cases hb : isTarget b
      · simp [hb, ih]
      · simp [hrep, upsertBlockAux_true_no_target isTarget rep rest]

/-- Theorem 15 (Presence): `rep` is always present in `upsertBlock isTarget blocks rep`. -/
theorem upsertBlock_contains_rep {α : Type} (isTarget : α → Bool)
    (blocks : List α) (rep : α) (hrep : isTarget rep = true) :
    rep ∈ upsertBlock isTarget blocks rep := by
  have h := upsertBlock_target_singleton isTarget rep hrep blocks
  have hmem : rep ∈ (upsertBlock isTarget blocks rep).filter isTarget := by
    rw [h]; exact List.Mem.head []
  exact (List.mem_filter.mp hmem).1

/-- Helper: running `upsertBlockAux ... true` on a list containing no target blocks is the identity. -/
theorem upsertBlockAux_true_of_no_target {α : Type} (isTarget : α → Bool) (rep : α) :
    ∀ (blocks : List α), blocks.filter isTarget = [] →
      upsertBlockAux isTarget rep blocks true = blocks
  | [], _ => rfl
  | b :: rest, h => by
      simp only [List.filter_cons] at h
      cases hb : isTarget b
      · simp only [hb] at h
        simp [upsertBlockAux, hb, upsertBlockAux_true_of_no_target isTarget rep rest h]
      · simp [hb] at h

/-- Theorem 16 (Strict Idempotence): Upserting twice equals upserting once (`f (f x) = f x`). -/
theorem upsertBlock_idempotent {α : Type} (isTarget : α → Bool) (rep : α)
    (hrep : isTarget rep = true) :
    ∀ (blocks : List α),
      upsertBlock isTarget (upsertBlock isTarget blocks rep) rep =
      upsertBlock isTarget blocks rep := by
  intro blocks
  unfold upsertBlock
  induction blocks with
  | nil =>
      simp [upsertBlockAux, hrep]
  | cons b rest ih =>
      simp only [upsertBlockAux]
      cases hb : isTarget b
      · simp [upsertBlockAux, hb, ih]
      · simp only [Bool.false_eq_true, ↓reduceIte, upsertBlockAux, hrep]
        congr 1
        exact upsertBlockAux_true_of_no_target isTarget rep
          (upsertBlockAux isTarget rep rest true)
          (upsertBlockAux_true_no_target isTarget rep rest)

/-- Theorem 17 (Remove-After-Upsert Equivalence): Removing target blocks after upserting recovers
    the exact same unrelated blocks as removing from the original document. -/
theorem removeBlock_after_upsert {α : Type} (isTarget : α → Bool)
    (blocks : List α) (rep : α) (hrep : isTarget rep = true) :
    removeBlock isTarget (upsertBlock isTarget blocks rep) = removeBlock isTarget blocks := by
  unfold removeBlock
  exact upsertBlock_preserves_unrelated_bit_for_bit isTarget blocks rep hrep

/-- Theorem 18 (Remove Idempotence): Removing target blocks twice equals removing once. -/
theorem removeBlock_idempotent {α : Type} (isTarget : α → Bool) (blocks : List α) :
    removeBlock isTarget (removeBlock isTarget blocks) = removeBlock isTarget blocks := by
  unfold removeBlock
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.filter_cons]
      cases hb : isTarget b
      · simp [hb, ih]
      · simp [ih]

/-- Codex TOML block upserter & remover. -/
def upsertCodexBlocks (blocks : List TomlBlock) (zedBlock : TomlBlock) : List TomlBlock :=
  upsertBlock isCodexZedBlock blocks zedBlock

def removeCodexBlocks (blocks : List TomlBlock) : List TomlBlock :=
  removeBlock isCodexZedBlock blocks

/-- Vibe TOML block upserter & remover. -/
def upsertVibeBlocks (blocks : List TomlBlock) (zedBlock : TomlBlock) : List TomlBlock :=
  upsertBlock isVibeZedBlock blocks zedBlock

def removeVibeBlocks (blocks : List TomlBlock) : List TomlBlock :=
  removeBlock isVibeZedBlock blocks

/-- Theorem 19 (Codex TOML Soundness): Codex upsert preserves unrelated sections bit-for-bit
    and is strictly idempotent. -/
theorem upsertCodexBlocks_sound (blocks : List TomlBlock) (zedBlock : TomlBlock)
    (hz : isCodexZedBlock zedBlock = true) :
    (upsertCodexBlocks blocks zedBlock).filter (fun b => !isCodexZedBlock b) =
      blocks.filter (fun b => !isCodexZedBlock b) ∧
    upsertCodexBlocks (upsertCodexBlocks blocks zedBlock) zedBlock =
      upsertCodexBlocks blocks zedBlock ∧
    zedBlock ∈ upsertCodexBlocks blocks zedBlock := by
  refine ⟨?_, ?_, ?_⟩
  · exact upsertBlock_preserves_unrelated_bit_for_bit isCodexZedBlock blocks zedBlock hz
  · exact upsertBlock_idempotent isCodexZedBlock zedBlock hz blocks
  · exact upsertBlock_contains_rep isCodexZedBlock blocks zedBlock hz

/-- Theorem 20 (Vibe TOML Soundness): Vibe upsert preserves unrelated `[[mcp_servers]]` siblings
    and other sections bit-for-bit and is strictly idempotent. -/
theorem upsertVibeBlocks_sound (blocks : List TomlBlock) (zedBlock : TomlBlock)
    (hz : isVibeZedBlock zedBlock = true) :
    (upsertVibeBlocks blocks zedBlock).filter (fun b => !isVibeZedBlock b) =
      blocks.filter (fun b => !isVibeZedBlock b) ∧
    upsertVibeBlocks (upsertVibeBlocks blocks zedBlock) zedBlock =
      upsertVibeBlocks blocks zedBlock ∧
    zedBlock ∈ upsertVibeBlocks blocks zedBlock := by
  refine ⟨?_, ?_, ?_⟩
  · exact upsertBlock_preserves_unrelated_bit_for_bit isVibeZedBlock blocks zedBlock hz
  · exact upsertBlock_idempotent isVibeZedBlock zedBlock hz blocks
  · exact upsertBlock_contains_rep isVibeZedBlock blocks zedBlock hz

/-! ### YAML Section-Aware Model (Goose `extensions.zed` & Hermes `mcp_servers.zed`) -/

/-- A child key entry inside a YAML mapping section (e.g., `other:` or `zed:` under `extensions:`),
    preserving its exact verbatim lines. -/
structure YamlChildEntry where
  key : String
  rawLines : List (List Char)
  deriving DecidableEq, Repr

/-- A top-level YAML entry: either an unrelated raw block (comment, scalar, list, block scalar,
    or another mapping) or a named top-level mapping section with child entries. -/
inductive YamlTopEntry where
  | raw (key : String) (rawLines : List (List Char))
  | mapSec (secName : String) (headerLine : List Char) (children : List YamlChildEntry)
  deriving DecidableEq, Repr

/-- Predicate identifying the `"zed"` child entry inside a YAML section. -/
def isYamlZedChild (c : YamlChildEntry) : Bool :=
  c.key == "zed"

/-- Predicate identifying a top-level YAML section matching `secName`. -/
def isYamlTargetSection (secName : String) : YamlTopEntry → Bool
  | .raw _ _ => false
  | .mapSec name _ _ => name == secName

/-- Upserts `zedChild` inside top-level YAML mapping `secName` without clobbering any unrelated
    top-level entry or any unrelated sibling child inside `secName`. -/
def upsertYamlSectionAux (secName : String) (zedChild : YamlChildEntry) :
    List YamlTopEntry → Bool → List YamlTopEntry
  | [], seen =>
      if seen then []
      else [.mapSec secName (secName ++ ":").toList [zedChild]]
  | e :: rest, seen =>
      match e with
      | .mapSec name hdr children =>
          if name == secName then
            if seen then
              e :: upsertYamlSectionAux secName zedChild rest true
            else
              let newChildren := upsertBlock isYamlZedChild children zedChild
              .mapSec name hdr newChildren :: upsertYamlSectionAux secName zedChild rest true
          else
            e :: upsertYamlSectionAux secName zedChild rest seen
      | .raw k ls =>
          .raw k ls :: upsertYamlSectionAux secName zedChild rest seen

def upsertYamlSection (doc : List YamlTopEntry) (secName : String) (zedChild : YamlChildEntry) :
    List YamlTopEntry :=
  upsertYamlSectionAux secName zedChild doc false

/-- Theorem 21 (YAML Top-Level Bit-for-Bit Preservation): Every top-level entry outside `secName`
    is preserved bit-for-bit in exact order and verbatim line content. -/
theorem upsertYamlSectionAux_preserves_unrelated_top (secName : String) (zedChild : YamlChildEntry) :
    ∀ (doc : List YamlTopEntry) (seen : Bool),
      (upsertYamlSectionAux secName zedChild doc seen).filter (fun e => !isYamlTargetSection secName e) =
      doc.filter (fun e => !isYamlTargetSection secName e)
  | [], true => by simp [upsertYamlSectionAux]
  | [], false => by simp [upsertYamlSectionAux, isYamlTargetSection]
  | .raw k ls :: rest, seen => by
      simp only [upsertYamlSectionAux, List.filter_cons]
      have hraw : (!isYamlTargetSection secName (.raw k ls)) = true := rfl
      simp only [hraw, ↓reduceIte]
      congr 1
      exact upsertYamlSectionAux_preserves_unrelated_top secName zedChild rest seen
  | .mapSec name hdr children :: rest, seen => by
      simp only [upsertYamlSectionAux]
      cases hEq : (name == secName)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        have hne : (!isYamlTargetSection secName (.mapSec name hdr children)) = true := by
          simp [isYamlTargetSection, hEq]
        simp only [hne, ↓reduceIte]
        congr 1
        exact upsertYamlSectionAux_preserves_unrelated_top secName zedChild rest seen
      · cases seen
        · simp only [↓reduceIte, Bool.false_eq_true, List.filter_cons]
          have h1 : (!isYamlTargetSection secName (.mapSec name hdr (upsertBlock isYamlZedChild children zedChild))) = false := by
            simp [isYamlTargetSection, hEq]
          have h2 : (!isYamlTargetSection secName (.mapSec name hdr children)) = false := by
            simp [isYamlTargetSection, hEq]
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          exact upsertYamlSectionAux_preserves_unrelated_top secName zedChild rest true
        · simp only [↓reduceIte, List.filter_cons]
          have h2 : (!isYamlTargetSection secName (.mapSec name hdr children)) = false := by
            simp [isYamlTargetSection, hEq]
          simp only [h2, Bool.false_eq_true, ↓reduceIte]
          exact upsertYamlSectionAux_preserves_unrelated_top secName zedChild rest true

theorem upsertYamlSection_preserves_unrelated_top_bit_for_bit
    (doc : List YamlTopEntry) (secName : String) (zedChild : YamlChildEntry) :
    (upsertYamlSection doc secName zedChild).filter (fun e => !isYamlTargetSection secName e) =
    doc.filter (fun e => !isYamlTargetSection secName e) :=
  upsertYamlSectionAux_preserves_unrelated_top secName zedChild doc false

/-- Theorem 22 (YAML Sibling Child Bit-for-Bit Preservation): Inside the target section `secName`,
    every sibling child entry with `key ≠ "zed"` is preserved bit-for-bit in exact order. -/
theorem upsertYamlSection_preserves_siblings_bit_for_bit
    (children : List YamlChildEntry) (zedChild : YamlChildEntry)
    (hz : isYamlZedChild zedChild = true) :
    (upsertBlock isYamlZedChild children zedChild).filter (fun c => !isYamlZedChild c) =
    children.filter (fun c => !isYamlZedChild c) :=
  upsertBlock_preserves_unrelated_bit_for_bit isYamlZedChild children zedChild hz

/-- Helper: `upsertYamlSectionAux ... true` is the identity on any document. -/
theorem upsertYamlSectionAux_true_id (secName : String) (zedChild : YamlChildEntry) :
    ∀ (doc : List YamlTopEntry),
      upsertYamlSectionAux secName zedChild doc true = doc
  | [] => rfl
  | .raw k ls :: rest => by
      simp [upsertYamlSectionAux, upsertYamlSectionAux_true_id secName zedChild rest]
  | .mapSec name hdr children :: rest => by
      simp only [upsertYamlSectionAux]
      cases hEq : (name == secName)
      · simp [upsertYamlSectionAux_true_id secName zedChild rest]
      · simp [upsertYamlSectionAux_true_id secName zedChild rest]

/-- Theorem 23 (YAML Upsert Strict Idempotence): Applying `upsertYamlSection` twice equals
    applying it once. -/
theorem upsertYamlSection_idempotent (secName : String) (zedChild : YamlChildEntry)
    (hz : isYamlZedChild zedChild = true) :
    ∀ (doc : List YamlTopEntry),
      upsertYamlSection (upsertYamlSection doc secName zedChild) secName zedChild =
      upsertYamlSection doc secName zedChild := by
  intro doc
  unfold upsertYamlSection
  induction doc with
  | nil =>
      simp [upsertYamlSectionAux, upsertBlock, upsertBlockAux, hz]
  | cons e rest ih =>
      cases e with
      | raw k ls =>
          simp [upsertYamlSectionAux, ih]
      | mapSec name hdr children =>
          simp only [upsertYamlSectionAux]
          cases hEq : (name == secName)
          · simp [upsertYamlSectionAux, hEq, ih]
          · simp only [↓reduceIte, Bool.false_eq_true, upsertYamlSectionAux, hEq]
            rw [upsertBlock_idempotent isYamlZedChild zedChild hz children]
            rw [upsertYamlSectionAux_true_id secName zedChild rest]
            rw [upsertYamlSectionAux_true_id secName zedChild rest]

/-! ## Section 6: Transactional Fail-Closed Installer Pipeline -/

/-- Supported YAML/TOML harness config formats from `mcp_install_ops.zed`. -/
inductive McpYamlTomlFmt where
  | tomlCodex
  | tomlVibe
  | yamlGoose
  | yamlHermes
  | yamlDshCordis
  deriving DecidableEq, Repr

/-- Dispatches fail-closed validation by format, matching `validate_non_json_existing`. -/
def validateConfigForFmt (fmt : McpYamlTomlFmt) (lines : List (List Char)) : ValResult :=
  match fmt with
  | .tomlCodex | .tomlVibe => validateTomlLines lines
  | .yamlGoose | .yamlHermes => validateYamlLines lines false
  | .yamlDshCordis => validateYamlLines lines true

/-- Filesystem state mapping config paths to optional line lists. -/
abbrev FsState := String → Option (List (List Char))

/-- Update a single path in `FsState`. -/
def fsWrite (fs : FsState) (path : String) (content : List (List Char)) : FsState :=
  fun p => if p == path then some content else fs p

/-- Outcome of a fail-closed config install transaction. -/
inductive InstallOutcome where
  | installed (backupPath : Option String)
  | upToDate
  | failedCorrupt (reason : String)
  deriving DecidableEq, Repr

/-- Recorded disk write event `(path, writtenLines)`. -/
abbrev WriteLog := List (String × List (List Char))

/-- Fail-closed transactional installer modeling `prepare_config_upsert` + `process_install_spec`:
    1. If existing file is present, validates it fail-closed BEFORE any backup or write.
    2. If validation fails, returns `.failedCorrupt` with ZERO writes and unchanged `fs`.
    3. If upserted output equals existing content, returns `.upToDate` with ZERO writes.
    4. Otherwise writes a verbatim backup (if existing file is non-empty) and then writes output. -/
def installConfigValidated
    (fs : FsState)
    (path : String)
    (fmt : McpYamlTomlFmt)
    (upsertFn : Option (List (List Char)) → List (List Char)) :
    FsState × WriteLog × InstallOutcome :=
  match fs path with
  | none =>
      let out := upsertFn none
      (fsWrite fs path out, [(path, out)], .installed none)
  | some existing =>
      match validateConfigForFmt fmt existing with
      | .err msg =>
          (fs, [], .failedCorrupt msg)
      | .ok =>
          let out := upsertFn (some existing)
          if out == existing then
            (fs, [], .upToDate)
          else if existing.isEmpty then
            (fsWrite fs path out, [(path, out)], .installed none)
          else
            let bkp := path ++ ".zed-backup"
            let fs1 := fsWrite fs bkp existing
            let fs2 := fsWrite fs1 path out
            (fs2, [(bkp, existing), (path, out)], .installed (some bkp))

/-- Theorem 24 (Fail-Closed Zero-Write Guarantee): Any malformed existing YAML/TOML file fails
    closed with `.failedCorrupt`, empty write log, and bit-for-bit unchanged filesystem. -/
theorem installConfigValidated_malformed_fails_closed_no_write
    (fs : FsState) (path : String) (fmt : McpYamlTomlFmt)
    (upsertFn : Option (List (List Char)) → List (List Char))
    (existing : List (List Char)) (msg : String)
    (hex : fs path = some existing)
    (hbad : validateConfigForFmt fmt existing = .err msg) :
    installConfigValidated fs path fmt upsertFn = (fs, [], .failedCorrupt msg) := by
  unfold installConfigValidated
  rw [hex]
  dsimp only
  rw [hbad]

/-- Theorem 25 (Idempotent Re-Install Zero-Write Guarantee): When an existing valid config is
    already up-to-date (`upsertFn (some existing) = existing`), zero disk writes occur. -/
theorem installConfigValidated_idempotent_no_write
    (fs : FsState) (path : String) (fmt : McpYamlTomlFmt)
    (upsertFn : Option (List (List Char)) → List (List Char))
    (existing : List (List Char))
    (hex : fs path = some existing)
    (hok : validateConfigForFmt fmt existing = .ok)
    (hidem : upsertFn (some existing) = existing) :
    installConfigValidated fs path fmt upsertFn = (fs, [], .upToDate) := by
  unfold installConfigValidated
  rw [hex]
  dsimp only
  rw [hok, hidem]
  simp

/-- Theorem 26 (Disjoint Path Frame Preservation): Installing at `path` never modifies any
    other path `q` distinct from `path` and `path ++ ".zed-backup"`. -/
theorem installConfigValidated_frame_disjoint
    (fs : FsState) (path q : String) (fmt : McpYamlTomlFmt)
    (upsertFn : Option (List (List Char)) → List (List Char))
    (hne1 : q ≠ path) (hne2 : q ≠ path ++ ".zed-backup") :
    (installConfigValidated fs path fmt upsertFn).1 q = fs q := by
  unfold installConfigValidated
  have h1 : (q == path) = false := beq_false_of_ne hne1
  have h2 : (q == path ++ ".zed-backup") = false := beq_false_of_ne hne2
  cases hex : fs path with
  | none =>
      simp [fsWrite, h1]
  | some existing =>
      dsimp only
      cases hval : validateConfigForFmt fmt existing with
      | err msg => rfl
      | ok =>
          dsimp only
          by_cases hEq : (upsertFn (some existing) == existing) = true
          · simp [hEq]
          · simp only [hEq]
            by_cases hEmp : existing.isEmpty = true
            · simp [hEmp, fsWrite, h1]
            · simp [hEmp, fsWrite, h1, h2]

/-- Theorem 27 (Backup-Before-Write Integrity): On a valid modifying install of a non-empty
    existing config, the backup path holds the exact verbatim original content and appears first
    in the write log. -/
theorem installConfigValidated_backup_before_write
    (fs : FsState) (path : String) (fmt : McpYamlTomlFmt)
    (upsertFn : Option (List (List Char)) → List (List Char))
    (existing : List (List Char))
    (hex : fs path = some existing)
    (hok : validateConfigForFmt fmt existing = .ok)
    (hchg : upsertFn (some existing) ≠ existing)
    (hne : existing.isEmpty = false) :
    let res := installConfigValidated fs path fmt upsertFn
    res.2.1 = [(path ++ ".zed-backup", existing), (path, upsertFn (some existing))] ∧
    res.1 (path ++ ".zed-backup") = some existing ∧
    res.1 path = some (upsertFn (some existing)) := by
  have hbeq : (upsertFn (some existing) == existing) = false := beq_false_of_ne hchg
  have hnePath : (path ++ ".zed-backup" == path) = false := by
    apply beq_false_of_ne
    intro h
    have hlen := congrArg String.length h
    simp [String.length_append] at hlen
  unfold installConfigValidated
  rw [hex]
  dsimp only
  rw [hok]
  simp [hbeq, hne, fsWrite, hnePath]

/-! ## Section 7: Concrete Executable `rfl`/`decide` Witnesses (D22 Test Vectors) -/

set_option maxRecDepth 16384

/-- Helper to convert a list of `String` lines to `List (List Char)`. -/
def toLineChars (ls : List String) : List (List Char) :=
  ls.map String.toList

/-- D22 valid Goose YAML config from `audit_claude_d24_d22_d23_mcp_sync_yaml_rtg_tests.zed`. -/
def d22ValidGooseYaml : List (List Char) :=
  toLineChars [
    "# Goose config (don't reject apostrophes!)",
    "description: user's \"favorite\" config",
    "models:",
    "- gpt-4",
    "- claude-3 # user's pick",
    "tags: [\"a\", 'b', don't]",
    "prompt: |-2 # block scalar with indent and comment",
    "  don't parse 'unclosed quotes inside block scalar",
    "extensions: # active extensions",
    "  other:",
    "    note: it's enabled",
    "    args:",
    "    - serve"
  ]

/-- D22 valid Codex TOML config from `audit_claude_d24_d22_d23_mcp_sync_yaml_rtg_tests.zed`. -/
def d22ValidCodexToml : List (List Char) :=
  toLineChars [
    "# don't break on comment apostrophe",
    "defaults = { timeout = 30, label = \"user's\" } # inline table",
    "doc = \"\"\"hello \"world\"\"\"\"",
    "[mcp_servers.zed] # existing zed section",
    "command = \"old_zedc\"",
    "args = [\"mcp\"]",
    "[model] # keep this section!",
    "name = \"gpt-5\""
  ]

/-- D22 valid Vibe TOML config from `audit_claude_d24_d22_d23_mcp_sync_yaml_rtg_tests.zed`. -/
def d22ValidVibeToml : List (List Char) :=
  toLineChars [
    "[[mcp_servers]] # zed entry",
    "name = \"zed\" # comment",
    "transport = \"stdio\"",
    "command = \"old\"",
    "args = [\"mcp\"]",
    "[[mcp_servers]] # sibling",
    "name = \"other\"",
    "command = \"other_bin\""
  ]

/-- Witness 1: Full D22 valid Goose YAML config validates cleanly. -/
theorem witness_1_d22_valid_goose_yaml :
    validateYamlLines d22ValidGooseYaml false = .ok := by
  decide

/-- Witness 2: Full D22 valid Codex TOML config (inline table, 4-quote multiline, header comments)
    validates cleanly. -/
theorem witness_2_d22_valid_codex_toml :
    validateTomlLines d22ValidCodexToml = .ok := by
  decide

/-- Witness 3: Full D22 valid Vibe TOML config (`[[mcp_servers]]` with trailing comments)
    validates cleanly. -/
theorem witness_3_d22_valid_vibe_toml :
    validateTomlLines d22ValidVibeToml = .ok := by
  decide

/-- Witness 4: All 5 D22 malformed YAML negative inputs fail closed. -/
theorem witness_4_d22_malformed_yaml_all_reject :
    (validateYamlLines (toLineChars ["name: \"unterminated"]) false).isOk = false ∧
    (validateYamlLines (toLineChars ["name: 'unterminated"]) false).isOk = false ∧
    (validateYamlLines (toLineChars ["\tbad: 1"]) false).isOk = false ∧
    (validateYamlLines (toLineChars ["garbage_without_colon"]) false).isOk = false ∧
    (validateYamlLines (toLineChars ["- orphan_without_key"]) false).isOk = false := by
  decide

/-- Witness 5: All 4 D22 malformed TOML negative inputs fail closed. -/
theorem witness_5_d22_malformed_toml_all_reject :
    (validateTomlLines (toLineChars ["[broken"])).isOk = false ∧
    (validateTomlLines (toLineChars ["  []"])).isOk = false ∧
    (validateTomlLines (toLineChars ["x = \"unterminated"])).isOk = false ∧
    (validateTomlLines (toLineChars ["x = { a = 1"])).isOk = false := by
  decide

/-- Concrete Codex TOML blocks for upsert witnesses. -/
def sampleCodexBlocks : List TomlBlock := [
  .preamble (toLineChars [
    "# don't break on comment apostrophe",
    "defaults = { timeout = 30, label = \"user's\" } # inline table"
  ]),
  .table "[mcp_servers.zed] # existing zed section".toList
    (toLineChars ["command = \"old_zedc\"", "args = [\"mcp\"]"]),
  .table "[model] # keep this section!".toList
    (toLineChars ["name = \"gpt-5\""])
]

def newCodexZedBlock : TomlBlock :=
  .table "[mcp_servers.zed]".toList
    (toLineChars ["command = \"zedc\"", "args = [\"mcp\", \"--root\", \"/ws\"]"])

/-- Witness 6: Concrete Codex TOML upsert preserves `[model] # keep this section!` bit-for-bit
    and is idempotent by `rfl`. -/
theorem witness_6_codex_upsert_preserve_and_idempotent :
    upsertCodexBlocks sampleCodexBlocks newCodexZedBlock = [
      .preamble (toLineChars [
        "# don't break on comment apostrophe",
        "defaults = { timeout = 30, label = \"user's\" } # inline table"
      ]),
      newCodexZedBlock,
      .table "[model] # keep this section!".toList (toLineChars ["name = \"gpt-5\""])
    ] ∧
    upsertCodexBlocks (upsertCodexBlocks sampleCodexBlocks newCodexZedBlock) newCodexZedBlock =
      upsertCodexBlocks sampleCodexBlocks newCodexZedBlock :=
  ⟨rfl, rfl⟩

/-- Concrete Goose YAML entries for upsert witnesses. -/
def sampleGooseDoc : List YamlTopEntry := [
  .raw "description" (toLineChars ["description: user's \"favorite\" config"]),
  .raw "models" (toLineChars ["models:", "- gpt-4", "- claude-3 # user's pick"]),
  .mapSec "extensions" "extensions: # active extensions".toList [
    { key := "other", rawLines := toLineChars ["  other:", "    note: it's enabled"] }
  ]
]

def newGooseZedChild : YamlChildEntry :=
  { key := "zed", rawLines := toLineChars ["  zed:", "    type: stdio", "    cmd: \"zedc\""] }

/-- Witness 7: Concrete Goose YAML upsert preserves `description`, `models`, and `extensions.other`
    bit-for-bit and is idempotent by `rfl`. -/
theorem witness_7_goose_yaml_upsert_preserve_and_idempotent :
    upsertYamlSection sampleGooseDoc "extensions" newGooseZedChild = [
      .raw "description" (toLineChars ["description: user's \"favorite\" config"]),
      .raw "models" (toLineChars ["models:", "- gpt-4", "- claude-3 # user's pick"]),
      .mapSec "extensions" "extensions: # active extensions".toList [
        { key := "other", rawLines := toLineChars ["  other:", "    note: it's enabled"] },
        newGooseZedChild
      ]
    ] ∧
    upsertYamlSection (upsertYamlSection sampleGooseDoc "extensions" newGooseZedChild)
      "extensions" newGooseZedChild =
      upsertYamlSection sampleGooseDoc "extensions" newGooseZedChild :=
  ⟨rfl, rfl⟩

/-- Witness 8: Concrete fail-closed installer execution on malformed TOML `[broken` produces
    zero writes and leaves disk untouched. -/
theorem witness_8_malformed_toml_install_zero_writes :
    let fs0 : FsState := fsWrite (fun _ => none) "/cfg/codex.toml" (toLineChars ["[broken"])
    let res := installConfigValidated fs0 "/cfg/codex.toml" .tomlCodex (fun _ => toLineChars ["[mcp_servers.zed]"])
    res.2.1 = [] ∧ res.2.2 = .failedCorrupt "unterminated TOML table header" ∧
    res.1 "/cfg/codex.toml" = some (toLineChars ["[broken"]) :=
  ⟨rfl, rfl, rfl⟩

/-! ## Section 8: Concrete Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Buggy Variant 1: An unguarded installer that omits `validateConfigForFmt` and writes directly
    to disk even on malformed TOML. -/
def buggyUnguardedInstall
    (fs : FsState) (path : String)
    (upsertFn : Option (List (List Char)) → List (List Char)) :
    FsState × WriteLog :=
  let out := upsertFn (fs path)
  (fsWrite fs path out, [(path, out)])

/-- Negative Control 1: Refutes fail-closed zero-write property for the unguarded installer on
    malformed TOML `"[broken"`, while `installConfigValidated` writes nothing. -/
theorem neg_control_1_buggy_unguarded_install_writes_on_malformed :
    let fs0 : FsState := fsWrite (fun _ => none) "/cfg/codex.toml" (toLineChars ["[broken"])
    let up := fun (_ : Option (List (List Char))) => toLineChars ["[mcp_servers.zed]"]
    ¬ ((buggyUnguardedInstall fs0 "/cfg/codex.toml" up).2 = []) ∧
    (installConfigValidated fs0 "/cfg/codex.toml" .tomlCodex up).2.1 = [] := by
  constructor
  · decide
  · rfl

/-- Buggy Variant 2 (Pre-D22 YAML bug): Naive single-quote scanner that toggles `inSq` anywhere
    in a line without tracking `canQ` (rejecting apostrophes in plain scalars). -/
def buggyNaiveYamlQuoteBalanced (cs : List Char) : Bool :=
  (cs.foldl (fun inSq c => if c == '\'' then !inSq else inSq) false) == false

/-- Negative Control 2: Refutes acceptance of valid YAML plain scalar `"description: user's config"`
    under the buggy naive quote scanner, while `validateYamlLines` accepts it. -/
theorem neg_control_2_buggy_naive_yaml_quote_rejects_apostrophe :
    let ln := "description: user's config".toList
    ¬ (buggyNaiveYamlQuoteBalanced ln = true) ∧
    validateYamlLines [ln] false = .ok := by
  constructor
  · decide
  · decide

/-- Buggy Variant 3 (Pre-D22 TOML header bug): Naive header matcher that checks `endsWith "]"`
    without stripping trailing `# comment`. -/
def buggyNaiveTomlHeader (ln : List Char) : Bool :=
  let tr := trimChars ln
  startsWithChars tr ['['] && endsWithChars tr [']']

/-- Negative Control 3: Refutes recognition of valid TOML header `"[mcp_servers.zed] # existing"`
    under the buggy naive header matcher, while `isCodexZedHeaderLine` and `validateTomlLines`
    accept it. -/
theorem neg_control_3_buggy_naive_toml_header_rejects_comment :
    let ln := "[mcp_servers.zed] # existing".toList
    ¬ (buggyNaiveTomlHeader ln = true) ∧
    isCodexZedHeaderLine ln = true ∧
    validateTomlLines [ln] = .ok := by
  refine ⟨by decide, by decide, by decide⟩

/-- Buggy Variant 4: Clobbering upserter that overwrites the entire config with `[zedBlock]`,
    destroying unrelated user sections. -/
def buggyClobberUpsert (_blocks : List TomlBlock) (zedBlock : TomlBlock) : List TomlBlock :=
  [zedBlock]

/-- Negative Control 4: Refutes unrelated-key preservation for the clobbering upserter on
    `sampleCodexBlocks`, while `upsertCodexBlocks` preserves `[model] # keep this section!`. -/
theorem neg_control_4_buggy_clobber_upsert_loses_unrelated_keys :
    let modelBlk := TomlBlock.table "[model] # keep this section!".toList (toLineChars ["name = \"gpt-5\""])
    ¬ (modelBlk ∈ buggyClobberUpsert sampleCodexBlocks newCodexZedBlock) ∧
    modelBlk ∈ upsertCodexBlocks sampleCodexBlocks newCodexZedBlock := by
  constructor
  · decide
  · decide

/-- Buggy Variant 5: Append-only upserter that always appends `zedBlock` without replacing an
    existing `[mcp_servers.zed]` section. -/
def buggyAppendOnlyUpsert (blocks : List TomlBlock) (zedBlock : TomlBlock) : List TomlBlock :=
  blocks ++ [zedBlock]

/-- Negative Control 5: Refutes idempotence for the append-only upserter, while
    `upsertCodexBlocks` is strictly idempotent. -/
theorem neg_control_5_buggy_append_only_not_idempotent :
    ¬ (buggyAppendOnlyUpsert (buggyAppendOnlyUpsert sampleCodexBlocks newCodexZedBlock) newCodexZedBlock =
       buggyAppendOnlyUpsert sampleCodexBlocks newCodexZedBlock) ∧
    upsertCodexBlocks (upsertCodexBlocks sampleCodexBlocks newCodexZedBlock) newCodexZedBlock =
      upsertCodexBlocks sampleCodexBlocks newCodexZedBlock := by
  constructor
  · decide
  · rfl

/-- Buggy Variant 6 (Pre-D22 4-quote TOML bug): Multiline `"""` scanner that eagerly closes on
    the first 3 quotes of `""""`, leaving a stray opening `"` that causes an unterminated-string
    error. -/
def buggyEagerTripleQuoteScan : List Char → Bool → Bool → Bool
  | [], inMl, inDq => !inMl && !inDq
  | '"' :: '"' :: '"' :: rest, true, false => buggyEagerTripleQuoteScan rest false false
  | '"' :: '"' :: '"' :: rest, false, false => buggyEagerTripleQuoteScan rest true false
  | '"' :: rest, false, inDq => buggyEagerTripleQuoteScan rest false (!inDq)
  | _ :: rest, inMl, inDq => buggyEagerTripleQuoteScan rest inMl inDq

/-- Negative Control 6: Refutes acceptance of valid 4-quote multiline closing
    `doc = """hello "world""""` under the buggy eager triple-quote scanner, while
    `validateTomlLines` accepts it cleanly. -/
theorem neg_control_6_buggy_eager_triple_quote_fails_four_quote :
    let ln := "doc = \"\"\"hello \"world\"\"\"\"".toList
    ¬ (buggyEagerTripleQuoteScan ln false false = true) ∧
    validateTomlLines [ln] = .ok := by
  constructor
  · decide
  · decide

end ZedVerify.McpInstallerYamlTomlPreserveSound

/-! ## Section 9: Zero-Trust Kernel Axiom Audits -/

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.validateToml_empty_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.validateToml_empty_ok

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.validateToml_nul_fails_closed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.validateToml_nul_fails_closed

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.validateYaml_empty_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.validateYaml_empty_ok

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.validateYaml_nul_fails_closed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.validateYaml_nul_fails_closed

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.stepYamlLine_leading_tab_fails' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.stepYamlLine_leading_tab_fails

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.stepYamlLine_in_block_scalar_noop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.stepYamlLine_in_block_scalar_noop

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.upsertBlock_preserves_unrelated_bit_for_bit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.upsertBlock_preserves_unrelated_bit_for_bit

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.upsertBlock_idempotent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.upsertBlock_idempotent

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.upsertCodexBlocks_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.upsertCodexBlocks_sound

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.upsertVibeBlocks_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.upsertVibeBlocks_sound

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.upsertYamlSection_preserves_unrelated_top_bit_for_bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.upsertYamlSection_preserves_unrelated_top_bit_for_bit

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.upsertYamlSection_preserves_siblings_bit_for_bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.upsertYamlSection_preserves_siblings_bit_for_bit

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.upsertYamlSection_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.upsertYamlSection_idempotent

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.installConfigValidated_malformed_fails_closed_no_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.installConfigValidated_malformed_fails_closed_no_write

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.installConfigValidated_idempotent_no_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.installConfigValidated_idempotent_no_write

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.installConfigValidated_frame_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.installConfigValidated_frame_disjoint

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.installConfigValidated_backup_before_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.installConfigValidated_backup_before_write

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.neg_control_1_buggy_unguarded_install_writes_on_malformed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.neg_control_1_buggy_unguarded_install_writes_on_malformed

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.neg_control_2_buggy_naive_yaml_quote_rejects_apostrophe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.neg_control_2_buggy_naive_yaml_quote_rejects_apostrophe

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.neg_control_3_buggy_naive_toml_header_rejects_comment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.neg_control_3_buggy_naive_toml_header_rejects_comment

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.neg_control_4_buggy_clobber_upsert_loses_unrelated_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.neg_control_4_buggy_clobber_upsert_loses_unrelated_keys

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.neg_control_5_buggy_append_only_not_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.neg_control_5_buggy_append_only_not_idempotent

/-- info: 'ZedVerify.McpInstallerYamlTomlPreserveSound.neg_control_6_buggy_eager_triple_quote_fails_four_quote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McpInstallerYamlTomlPreserveSound.neg_control_6_buggy_eager_triple_quote_fails_four_quote
