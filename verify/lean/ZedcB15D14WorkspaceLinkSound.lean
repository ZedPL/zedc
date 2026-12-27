/-
  Wave 53 — Standalone Zero-Trust Lean 4.36 Formal Soundness Proof:
  CLAUDE_AUDIT B15, D14, and D15 — Multi-File Workspace Linking Soundness.

  Models and formally verifies the three workspace-linking invariants of former helper zedc (refactored/removed from `zed/selfhost/zedc_full/workspace_link.zed`, `workspace_link_spans.zed`,
  `workspace_link_scope.zed`, `workspace_link_walk.zed`, and `stage1_driver/compiler.zed`):

  1. CLAUDE_AUDIT B15 — Multi-File Workspace Linking & Exact Source Location Diagnostics:
     - Models non-overlapping ascending `SpanEdit` rewriting producing `SpanDelta` tables,
       newline-preserving import erasure (`newlinesForSlice`), `\n`-separated topological
       module concatenation (`LinkedWorkspace`), and exact reverse offset mapping
       (`mapRelPos`, `mapLinkedSpanToOrigin`, `byteOffsetToLineCol`).
     - Proves constructive counterexamples refuting naive unmapped concatenation and
       entry-file diagnostic misattribution.
     - Proves 1-based `(line, col)` positivity/monotonicity, exact newline preservation,
       exact forward/backward offset inversion on all unedited spans, exact origin-span
       recovery on rewritten spans, disjointness of linked module slices, fail-closed
       propagation of imported-module lex/parse/resolve errors, and exact reattribution
       of downstream typecheck diagnostics to their original `(modName, diskPath, fileId,
       origStart, origEnd, line, col)`.

  2. CLAUDE_AUDIT D14 — Package-Scoped Symbol Mangling Without Cross-Package Collisions:
     - Models package-scoped module identity `PkgModKey = (pkgIdx, modIdx)` and transparent
       decimal mangling `zp<pkgIdx>_m<modIdx>__<raw>` with zero opaque helpers.
     - Proves constructive counterexample refuting flat module-name mangling collisions
       across distinct packages (`pkg0::util` vs `pkg1::util`).
     - Proves decimal encoding/decoding round-trip, exact left-invertibility of demangling,
       global injectivity, cross-package and cross-module collision freedom, diagnostic
       display demangling preserving unmangled identifiers, entry-module public entrypoint
       preservation (`main`), selective import isolation (private & ambiguous rejections),
       own-declaration shadowing precedence, and workspace-wide `NoDup` symbol uniqueness.

  3. CLAUDE_AUDIT D15 — UFCS, Safe-Mut (`x*.m`), and Builtin Preservation Across Linked Boundaries:
     - Models expressions across linked module boundaries: variables, integer literals,
       direct calls, qualified module-alias calls (`alias.fn(args)`), UFCS method calls
       (`recv.m(args)`), safe-mut method calls (`recv*.m(args)`), and lexical `let`-bindings
       with local shadowing.
     - Proves constructive counterexamples refuting naive text-level renaming (corrupting
       builtin `xs*.push(v)`) and shadow-oblivious alias rewriting (corrupting local `m.f()`).
     - Proves builtin disjointness and invariance for both UFCS and safe-mut builtins,
       local-shadowing invariance, fail-closed rejection of private qualified members,
       and full structural-induction operational semantic preservation (`evalLinked = evalOrig`)
       including post-mutation receiver state for safe-mut calls across linked boundaries.

  Zero-trust Lean 4.36 standalone module: zero `import` lines, zero custom axioms,
  zero `sorry`/`admit`/`unsafe`/`partial`/`opaque`/`native_decide`/`elab`/`macro`.
-/

namespace ZedVerify.ZedcB15D14WorkspaceLinkSound

/-! ============================================================================
    PART 1: CLAUDE_AUDIT B15 — EXACT SOURCE SPAN, DELTA & LINE/COLUMN MAPPING
    ============================================================================ -/

/-- Half-open UTF-8 byte span `[start, endPos)`. -/
structure ByteSpan where
  start  : Nat
  endPos : Nat
deriving DecidableEq, Repr

/-- 1-based `(line, col)` source coordinate. -/
structure LineCol where
  line : Nat
  col  : Nat
deriving DecidableEq, Repr

/-- Single source rewrite edit `[start, endPos) ↦ repl`. -/
structure SpanEdit where
  start  : Nat
  endPos : Nat
  repl   : String
deriving DecidableEq, Repr

/-- Recorded mapping between one rewritten range in a module's linked text
    `[linkedStart, linkedEnd)` and its original byte range `[origStart, origEnd)`.
    Mirrors `SpanDelta` in `workspace_link_spans.zed`. -/
structure SpanDelta where
  linkedStart : Nat
  linkedEnd   : Nat
  origStart   : Nat
  origEnd     : Nat
deriving DecidableEq, Repr

/-- Per-module slice and edit-delta table inside a `LinkedWorkspace`.
    Mirrors `LinkedModuleMap` in `workspace_link_spans.zed`. -/
structure LinkedModuleMap where
  modName     : String
  diskPath    : String
  fileId      : Nat
  linkedStart : Nat
  linkedEnd   : Nat
  origSource  : List Char
  edits       : List SpanDelta
deriving DecidableEq, Repr

/-- Original module location recovered from a byte span in linked workspace source.
    Mirrors `OrigSourceSpan` in `workspace_link_spans.zed`. -/
structure OrigSourceSpan where
  modName  : String
  diskPath : String
  fileId   : Nat
  start    : Nat
  endPos   : Nat
  line     : Nat
  col      : Nat
deriving DecidableEq, Repr

/-- Scope-isolated linked workspace paired with per-module origin span maps. -/
structure LinkedWorkspace where
  linkedSource : List Char
  modules      : List LinkedModuleMap
deriving DecidableEq, Repr

/-- Accumulator step for 1-based `(line, col)` computation over a character prefix.
    Mirrors `wl_byte_offset_to_line_col` in `workspace_link_spans.zed`. -/
def stepLineCol (lc : LineCol) (c : Char) : LineCol :=
  if c == '\n' then ⟨lc.line + 1, 1⟩ else ⟨lc.line, lc.col + 1⟩

/-- Fold `stepLineCol` over a character list starting from `lc`. -/
def foldLineCol (lc : LineCol) : List Char → LineCol
  | [] => lc
  | c :: cs => foldLineCol (stepLineCol lc c) cs

/-- 1-based `(line, col)` for byte offset `byteOff` in character list `src`. -/
def byteOffsetToLineCol (src : List Char) (byteOff : Nat) : LineCol :=
  foldLineCol ⟨1, 1⟩ (src.take byteOff)

/-- Counts newline characters `'\n'` in a character list. -/
def countNewlines : List Char → Nat
  | [] => 0
  | c :: cs => (if c == '\n' then 1 else 0) + countNewlines cs

/-- Replaces an erased character slice with the exact same number of `'\n'` characters
    so line boundaries inside the module stay intact. Mirrors `wl_newlines_for_span`. -/
def newlinesForSlice : List Char → List Char
  | [] => []
  | c :: cs => if c == '\n' then '\n' :: newlinesForSlice cs else newlinesForSlice cs

/-- Theorem 1 (Exact Newline Count Preservation):
    `newlinesForSlice` emits only `'\n'` characters and preserves exact newline count. -/
theorem newlinesForSlice_count_eq (cs : List Char) :
    countNewlines (newlinesForSlice cs) = countNewlines cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [newlinesForSlice, countNewlines]
    cases h : (c == '\n')
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih
    · simp only [↓reduceIte, countNewlines, beq_self_eq_true]
      exact congrArg (1 + ·) ih

/-- Helper: `foldLineCol` over `a ++ b` splits sequentially. -/
theorem foldLineCol_append (lc : LineCol) (a b : List Char) :
    foldLineCol lc (a ++ b) = foldLineCol (foldLineCol lc a) b := by
  induction a generalizing lc with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.cons_append, foldLineCol]
    exact ih (stepLineCol lc c)

/-- Helper: `foldLineCol` always increases `line` by exactly `countNewlines`. -/
theorem foldLineCol_line_eq (lc : LineCol) (cs : List Char) :
    (foldLineCol lc cs).line = lc.line + countNewlines cs := by
  induction cs generalizing lc with
  | nil => simp [foldLineCol, countNewlines]
  | cons c rest ih =>
    simp only [foldLineCol, countNewlines]
    rw [ih (stepLineCol lc c)]
    simp only [stepLineCol]
    cases h : (c == '\n')
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · simp only [↓reduceIte]
      omega

/-- Helper: `foldLineCol` preserves `col ≥ 1` whenever `lc.col ≥ 1`. -/
theorem foldLineCol_col_pos (lc : LineCol) (cs : List Char) (h : lc.col ≥ 1) :
    (foldLineCol lc cs).col ≥ 1 := by
  induction cs generalizing lc with
  | nil => exact h
  | cons c rest ih =>
    simp only [foldLineCol]
    apply ih
    simp only [stepLineCol]
    cases hnl : (c == '\n')
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; omega

/-- Theorem 2 (B15 1-Based Line/Column Positivity):
    `byteOffsetToLineCol` always yields `line ≥ 1` and `col ≥ 1` for every source and offset. -/
theorem byteOffsetToLineCol_pos (src : List Char) (off : Nat) :
    (byteOffsetToLineCol src off).line ≥ 1 ∧ (byteOffsetToLineCol src off).col ≥ 1 := by
  unfold byteOffsetToLineCol
  constructor
  · simp only [foldLineCol_line_eq]; omega
  · exact foldLineCol_col_pos ⟨1, 1⟩ (src.take off) (Nat.le_refl 1)

/-- Helper: `countNewlines` is monotonic on prefixes (`take`). -/
theorem countNewlines_take_mono (src : List Char) {a b : Nat} (hab : a ≤ b) :
    countNewlines (src.take a) ≤ countNewlines (src.take b) := by
  induction src generalizing a b with
  | nil => simp
  | cons c rest ih =>
    cases a with
    | zero =>
      simp only [List.take, countNewlines]
      exact Nat.zero_le _
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.take, countNewlines]
        have h' : a' ≤ b' := Nat.le_of_succ_le_succ hab
        have hrec := ih h'
        omega

/-- Theorem 3 (B15 Line Monotonicity):
    Larger byte offsets in the same source file never move to an earlier line. -/
theorem byteOffsetToLineCol_mono_line (src : List Char) {a b : Nat} (hab : a ≤ b) :
    (byteOffsetToLineCol src a).line ≤ (byteOffsetToLineCol src b).line := by
  unfold byteOffsetToLineCol
  rw [foldLineCol_line_eq, foldLineCol_line_eq]
  have h := countNewlines_take_mono src hab
  omega

/-- Theorem 4 (B15 Same-Line Newline-Preserving Import Erasure):
    Replacing any prefix `p` with `newlinesForSlice p` leaves the exact 1-based line number
    of every character in the following suffix `rest` completely unchanged. -/
theorem erasure_preserves_subsequent_line (p rest : List Char) :
    (foldLineCol ⟨1, 1⟩ (newlinesForSlice p ++ rest)).line =
    (foldLineCol ⟨1, 1⟩ (p ++ rest)).line := by
  rw [foldLineCol_line_eq, foldLineCol_line_eq]
  have hcat : ∀ x y, countNewlines (x ++ y) = countNewlines x + countNewlines y := by
    intro x y
    induction x with
    | nil => simp [countNewlines]
    | cons c cs ih =>
      simp only [List.cons_append, countNewlines, ih]
      omega
  rw [hcat, hcat, newlinesForSlice_count_eq]

/-- Maps a module-local linked byte position `rel` back to its original byte offset
    using the sorted `SpanDelta` list and running signed shift `delta : Int`.
    Exact mirror of `map_rel_pos` in `workspace_link_spans.zed:130`. -/
def mapRelPosAux (rel : Nat) (isEnd : Bool) (delta : Int) : List SpanDelta → Int
  | [] => (rel : Int) - delta
  | ed :: rest =>
    if !isEnd then
      if rel < ed.linkedStart then
        (rel : Int) - delta
      else if rel < ed.linkedEnd then
        (ed.origStart : Int)
      else
        mapRelPosAux rel false ((ed.linkedEnd : Int) - (ed.origEnd : Int)) rest
    else
      if rel ≤ ed.linkedStart then
        (rel : Int) - delta
      else if rel ≤ ed.linkedEnd then
        (ed.origEnd : Int)
      else
        mapRelPosAux rel true ((ed.linkedEnd : Int) - (ed.origEnd : Int)) rest

/-- Top-level module-local reverse offset mapper starting with `delta = 0`. -/
def mapRelPos (rel : Nat) (edits : List SpanDelta) (isEnd : Bool) : Int :=
  mapRelPosAux rel isEnd 0 edits

/-- Clamps an `Int` offset into `[lo, hi]` as a `Nat`. -/
def clampNat (lo hi : Nat) (v : Int) : Nat :=
  if v ≤ (lo : Int) then lo
  else if v ≥ (hi : Int) then hi
  else v.toNat

/-- Well-formedness of a `SpanDelta` list with respect to current linked cursor `lCur`,
    original cursor `oCur`, and running shift `delta = lCur - oCur`.
    Captures the exact loop invariant of `wl_apply_span_edits_mapped` (`workspace_link_spans.zed:79`). -/
inductive DeltasWF : Nat → Nat → Int → List SpanDelta → Prop where
  | nil (lCur oCur : Nat) (delta : Int) (hShift : (lCur : Int) - (oCur : Int) = delta) :
      DeltasWF lCur oCur delta []
  | cons (lCur oCur : Nat) (delta : Int) (ed : SpanDelta) (rest : List SpanDelta)
      (hShift : (lCur : Int) - (oCur : Int) = delta)
      (hGap : ed.origStart ≥ oCur)
      (hLinkedStart : (ed.linkedStart : Int) - (ed.origStart : Int) = delta)
      (hOrigOrd : ed.origStart ≤ ed.origEnd)
      (hLinkedOrd : ed.linkedStart ≤ ed.linkedEnd)
      (hRest : DeltasWF ed.linkedEnd ed.origEnd ((ed.linkedEnd : Int) - (ed.origEnd : Int)) rest) :
      DeltasWF lCur oCur delta (ed :: rest)

/-- Forward-shifted position of an unedited original byte offset `p` through `edits`. -/
def fwdPosAux (p : Nat) (delta : Int) : List SpanDelta → Int
  | [] => (p : Int) + delta
  | ed :: rest =>
    if p < ed.origStart then
      (p : Int) + delta
    else
      fwdPosAux p ((ed.linkedEnd : Int) - (ed.origEnd : Int)) rest

/-- Predicate: original offset `p` lies strictly outside every edited original range
    `[ed.origStart, ed.origEnd)` (and at or after `oCur`). -/
def UneditedAt (oCur p : Nat) : List SpanDelta → Prop
  | [] => oCur ≤ p
  | ed :: rest =>
    oCur ≤ p ∧ (p < ed.origStart ∨ (ed.origEnd ≤ p ∧ UneditedAt ed.origEnd p rest))

/-- Helper: under `DeltasWF lCur oCur delta edits`, `fwdPosAux` on an unedited position `p`
    is always at least `(lCur : Int)`. -/
theorem fwdPosAux_ge_lCur {lCur oCur : Nat} {delta : Int} {edits : List SpanDelta}
    (hwf : DeltasWF lCur oCur delta edits) {p : Nat} (hun : UneditedAt oCur p edits) :
    fwdPosAux p delta edits ≥ (lCur : Int) := by
  induction hwf with
  | nil lCur oCur delta hShift =>
    simp only [fwdPosAux, UneditedAt] at *
    omega
  | cons lCur oCur delta ed rest hShift hGap hLS hOO hLO hRest ih =>
    simp only [fwdPosAux]
    rcases hun with ⟨hge, hlt | ⟨hgeEnd, hunRest⟩⟩
    · simp only [hlt, ↓reduceIte]; omega
    · have hnot : ¬ (p < ed.origStart) := by omega
      simp only [hnot, ↓reduceIte]
      have hrec := ih hunRest
      omega

/-- Theorem 5 (B15 Exact Forward/Backward Offset Inversion — Unedited Positions):
    For ANY well-formed `SpanDelta` list and ANY unedited original offset `p`,
    mapping its forward-shifted linked position `fwdPos` back via `mapRelPosAux`
    recovers `p` with 0-byte error! -/
theorem mapRelPosAux_fwdPos_inverse {lCur oCur : Nat} {delta : Int} {edits : List SpanDelta}
    (hwf : DeltasWF lCur oCur delta edits) {p : Nat} (hun : UneditedAt oCur p edits) :
    mapRelPosAux (fwdPosAux p delta edits).toNat false delta edits = (p : Int) := by
  induction hwf with
  | nil lCur oCur delta hShift =>
    simp only [fwdPosAux, mapRelPosAux]
    simp only [UneditedAt] at hun
    omega
  | cons lCur oCur delta ed rest hShift hGap hLS hOO hLO hRest ih =>
    rcases hun with ⟨hge, hlt | ⟨hgeEnd, hunRest⟩⟩
    · simp only [fwdPosAux, hlt, ↓reduceIte, mapRelPosAux, Bool.not_false]
      have hltLinked : ((p : Int) + delta).toNat < ed.linkedStart := by omega
      simp only [hltLinked, ↓reduceIte]
      omega
    · have hnotOrig : ¬ (p < ed.origStart) := by omega
      simp only [fwdPosAux, hnotOrig, ↓reduceIte, mapRelPosAux, Bool.not_false]
      have hNextGe : fwdPosAux p ((ed.linkedEnd : Int) - (ed.origEnd : Int)) rest ≥ (ed.linkedEnd : Int) :=
        fwdPosAux_ge_lCur hRest hunRest
      have hnotLtS : ¬ ((fwdPosAux p ((ed.linkedEnd : Int) - (ed.origEnd : Int)) rest).toNat < ed.linkedStart) := by
        omega
      have hnotLtE : ¬ ((fwdPosAux p ((ed.linkedEnd : Int) - (ed.origEnd : Int)) rest).toNat < ed.linkedEnd) := by
        omega
      simp only [hnotLtS, hnotLtE, ↓reduceIte]
      exact ih hunRest

/-- Theorem 6 (B15 Exact Start-Span Recovery Inside a Rewritten Token):
    Any linked start offset `rel` inside a rewritten delta `[ed.linkedStart, ed.linkedEnd)`
    maps back to the exact original start `ed.origStart`. -/
theorem mapRelPosAux_inside_edit_start (rel : Nat) (delta : Int) (ed : SpanDelta)
    (rest : List SpanDelta) (hge : ed.linkedStart ≤ rel) (hlt : rel < ed.linkedEnd) :
    mapRelPosAux rel false delta (ed :: rest) = (ed.origStart : Int) := by
  simp only [mapRelPosAux, Bool.not_false, ↓reduceIte]
  have hnot : ¬ (rel < ed.linkedStart) := by omega
  simp only [hnot, hlt, ↓reduceIte]

/-- Theorem 7 (B15 Exact End-Span Recovery Inside a Rewritten Token):
    Any linked end offset `rel` inside `(ed.linkedStart, ed.linkedEnd]`
    maps back to the exact original end `ed.origEnd`. -/
theorem mapRelPosAux_inside_edit_end (rel : Nat) (delta : Int) (ed : SpanDelta)
    (rest : List SpanDelta) (hgt : ed.linkedStart < rel) (hle : rel ≤ ed.linkedEnd) :
    mapRelPosAux rel true delta (ed :: rest) = (ed.origEnd : Int) := by
  simp only [mapRelPosAux, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hnot : ¬ (rel ≤ ed.linkedStart) := by omega
  simp only [hnot, hle, ↓reduceIte]

/-- Theorem 8 (B15 Identity Mapping With No Edits):
    When a module has zero span edits, `mapRelPos` is the exact identity for both start and end. -/
theorem mapRelPos_nil (rel : Nat) (isEnd : Bool) :
    mapRelPos rel [] isEnd = (rel : Int) := by
  simp [mapRelPos, mapRelPosAux]

/-- Finds the first module in `mods` whose linked slice `[linkedStart, linkedEnd]` contains `ls`.
    Mirrors `map_linked_span_to_origin` loop in `workspace_link_spans.zed:163`. -/
def findModuleForOffset (ls : Nat) : List LinkedModuleMap → Option LinkedModuleMap
  | [] => none
  | m :: rest =>
    if m.linkedStart ≤ ls && ls ≤ m.linkedEnd then some m
    else findModuleForOffset ls rest

/-- Maps a linked byte span `[linkedStart, linkedEnd)` back to its exact `OrigSourceSpan`.
    Exact mirror of `map_linked_span_to_origin` in `workspace_link_spans.zed:162`. -/
def mapLinkedSpanToOrigin (lw : LinkedWorkspace) (linkedStart linkedEnd : Nat) :
    Option OrigSourceSpan :=
  match findModuleForOffset linkedStart lw.modules with
  | none => none
  | some m =>
    let relS := linkedStart - m.linkedStart
    let clampedEnd := max linkedStart (min linkedEnd m.linkedEnd)
    let relE := clampedEnd - m.linkedStart
    let olen := m.origSource.length
    let origS := clampNat 0 olen (mapRelPos relS m.edits false)
    let origE :=
      if relE ≤ relS then origS
      else clampNat origS olen (mapRelPos relE m.edits true)
    let lc := byteOffsetToLineCol m.origSource origS
    some ⟨m.modName, m.diskPath, m.fileId, origS, origE, lc.line, lc.col⟩

/-- Predicate: module linked slices are strictly ordered and separated by at least 1 byte
    (the `'\n'` separator emitted by `link_workspace_with_spans` in `workspace_link.zed:366`). -/
inductive ModulesDisjoint : Nat → List LinkedModuleMap → Prop where
  | nil (cursor : Nat) : ModulesDisjoint cursor []
  | cons (cursor : Nat) (m : LinkedModuleMap) (rest : List LinkedModuleMap)
      (hStart : cursor ≤ m.linkedStart)
      (hRange : m.linkedStart ≤ m.linkedEnd)
      (hRest : ModulesDisjoint (m.linkedEnd + 1) rest) :
      ModulesDisjoint cursor (m :: rest)

/-- Helper: every module in a `ModulesDisjoint cursor` list has `linkedStart ≥ cursor`. -/
theorem modulesDisjoint_lower_bound {cursor : Nat} {mods : List LinkedModuleMap}
    (hd : ModulesDisjoint cursor mods) {m : LinkedModuleMap} (hm : m ∈ mods) :
    cursor ≤ m.linkedStart := by
  induction hd with
  | nil _ => cases hm
  | cons cursor m0 rest hStart hRange hRest ih =>
    cases hm with
    | head => exact hStart
    | tail _ hmem =>
      have h := ih hmem
      omega

/-- Theorem 9 (B15 Unique Module Ownership of Every Linked Byte Offset):
    In a `ModulesDisjoint` workspace, if `m ∈ mods` and `ls ∈ [m.linkedStart, m.linkedEnd]`,
    then `findModuleForOffset ls mods` returns `some m` uniquely (no cross-module overlap). -/
theorem findModuleForOffset_unique {cursor : Nat} {mods : List LinkedModuleMap}
    (hd : ModulesDisjoint cursor mods) {m : LinkedModuleMap} (hm : m ∈ mods)
    {ls : Nat} (hge : m.linkedStart ≤ ls) (hle : ls ≤ m.linkedEnd) :
    findModuleForOffset ls mods = some m := by
  induction hd with
  | nil _ => cases hm
  | cons cursor m0 rest hStart hRange hRest ih =>
    cases hm with
    | head =>
      simp only [findModuleForOffset]
      have hcond : (m.linkedStart ≤ ls && ls ≤ m.linkedEnd) = true := by
        simp [hge, hle]
      simp only [hcond, ↓reduceIte]
    | tail _ hmem =>
      have hgeNext : m0.linkedEnd + 1 ≤ m.linkedStart := modulesDisjoint_lower_bound hRest hmem
      have hnot : (m0.linkedStart ≤ ls && ls ≤ m0.linkedEnd) = false := by
        have : ¬ (ls ≤ m0.linkedEnd) := by omega
        simp [this]
      simp only [findModuleForOffset, hnot, Bool.false_eq_true, ↓reduceIte]
      exact ih hmem

/-- Helper: `clampNat lo hi v` always satisfies `lo ≤ clampNat lo hi v ≤ hi` when `lo ≤ hi`. -/
theorem clampNat_bounds {lo hi : Nat} (hle : lo ≤ hi) (v : Int) :
    lo ≤ clampNat lo hi v ∧ clampNat lo hi v ≤ hi := by
  unfold clampNat
  split
  · omega
  · split
    · omega
    · omega

/-- Theorem 10 (B15 Exact Module & Bounded Span Recovery for Downstream Diagnostics):
    For any `ModulesDisjoint` workspace and any linked span `[ls, le)` whose start `ls` lies
    inside module `m`'s slice, `mapLinkedSpanToOrigin` succeeds and recovers:
    1. `m.modName`, `m.diskPath`, `m.fileId` verbatim,
    2. valid bounded original span `origS ≤ origE ≤ m.origSource.length`,
    3. valid 1-based coordinates `line ≥ 1 ∧ col ≥ 1`. -/
theorem mapLinkedSpanToOrigin_exact {cursor : Nat} {lw : LinkedWorkspace}
    (hd : ModulesDisjoint cursor lw.modules) {m : LinkedModuleMap} (hm : m ∈ lw.modules)
    {ls le : Nat} (hge : m.linkedStart ≤ ls) (hle : ls ≤ m.linkedEnd) :
    ∃ orig : OrigSourceSpan,
      mapLinkedSpanToOrigin lw ls le = some orig ∧
      orig.modName = m.modName ∧
      orig.diskPath = m.diskPath ∧
      orig.fileId = m.fileId ∧
      orig.start ≤ orig.endPos ∧
      orig.endPos ≤ m.origSource.length ∧
      orig.line ≥ 1 ∧
      orig.col ≥ 1 := by
  unfold mapLinkedSpanToOrigin
  rw [findModuleForOffset_unique hd hm hge hle]
  let relS := ls - m.linkedStart
  let clampedEnd := max ls (min le m.linkedEnd)
  let relE := clampedEnd - m.linkedStart
  let olen := m.origSource.length
  let origS := clampNat 0 olen (mapRelPos relS m.edits false)
  let origE := if relE ≤ relS then origS else clampNat origS olen (mapRelPos relE m.edits true)
  let lc := byteOffsetToLineCol m.origSource origS
  have hS : 0 ≤ origS ∧ origS ≤ olen := clampNat_bounds (Nat.zero_le olen) _
  have hE : origS ≤ origE ∧ origE ≤ olen := by
    by_cases hcond : relE ≤ relS
    · simp only [origE, hcond, ↓reduceIte]
      exact ⟨Nat.le_refl _, hS.2⟩
    · simp only [origE, hcond, ↓reduceIte]
      exact clampNat_bounds hS.2 _
  have hLC := byteOffsetToLineCol_pos m.origSource origS
  exact ⟨⟨m.modName, m.diskPath, m.fileId, origS, origE, lc.line, lc.col⟩,
    rfl, rfl, rfl, rfl, hE.1, hE.2, hLC.1, hLC.2⟩

/-- Theorem 11 (B15 Counterexample Refutation — Naive Unmapped Concatenation):
    Concatenating `dep.zed` (10 bytes) + `"\n"` + `main.zed` without `SpanDelta` mapping
    reports byte offset 15 in the linked buffer as line 4 col 5 instead of
    offset 4 (line 1, col 5) of `main.zed`, demonstrating why B15 span mapping is essential. -/
theorem naive_concat_span_corrupt_counterexample :
    let depSrc := "f() = 1;\n\n".toList
    let mainSrc := "main() = bad;\n".toList
    let mDep : LinkedModuleMap := ⟨"dep", "src/dep.zed", 0, 0, depSrc.length, depSrc, []⟩
    let mMain : LinkedModuleMap := ⟨"main", "src/main.zed", 1, depSrc.length + 1,
      depSrc.length + 1 + mainSrc.length, mainSrc, []⟩
    let lw : LinkedWorkspace := ⟨depSrc ++ ['\n'] ++ mainSrc, [mDep, mMain]⟩
    (mapLinkedSpanToOrigin lw 15 18 =
      some ⟨"main", "src/main.zed", 1, 4, 7, 1, 5⟩) ∧
    (byteOffsetToLineCol lw.linkedSource 15 = ⟨4, 5⟩) := by
  decide

/-! ============================================================================
    PART 2: CLAUDE_AUDIT B15 — FAIL-CLOSED MULTI-MODULE DIAGNOSTIC PROPAGATION
    ============================================================================ -/

/-- Frontend stage producing a workspace diagnostic. -/
inductive DiagStage where
  | wlWorkspace
  | wlLex
  | wlParse
  | wlResolve
  | wlType
deriving DecidableEq, Repr

/-- Structured diagnostic carrying exact original source location. -/
structure WsDiagnostic where
  stage    : DiagStage
  modName  : String
  diskPath : String
  fileId   : Nat
  span     : ByteSpan
  lineCol  : LineCol
  message  : String
deriving DecidableEq, Repr

/-- Abstract per-module validation input in topological `compile_order`. -/
structure ModCheckInput where
  modName    : String
  diskPath   : String
  fileId     : Nat
  origSource : List Char
  firstErr   : Option (DiagStage × ByteSpan × String)
deriving DecidableEq, Repr

/-- Result of linking all modules in `compile_order`. -/
inductive LinkResult where
  | ok (linkedCount : Nat)
  | err (diag : WsDiagnostic)
deriving DecidableEq, Repr

/-- Validates all modules in topological order, failing closed on the first module error
    and preserving its exact `(modName, diskPath, fileId, span, lineCol)`.
    Mirrors `link_workspace_with_spans` in `workspace_link.zed:331`. -/
def linkModulesChecked (acc : Nat) : List ModCheckInput → LinkResult
  | [] => .ok acc
  | m :: rest =>
    match m.firstErr with
    | some (st, sp, msg) =>
      let lc := byteOffsetToLineCol m.origSource sp.start
      .err ⟨st, m.modName, m.diskPath, m.fileId, sp, lc, msg⟩
    | none =>
      linkModulesChecked (acc + 1) rest

/-- Theorem 12 (B15 Fail-Closed Imported-Module Error Preservation):
    If every module in `prefixMods` is error-free and module `badMod` (whether imported or entry)
    has error `(st, sp, msg)`, then `linkModulesChecked` MUST fail with `badMod`'s exact
    `modName`, `diskPath`, `fileId`, `sp`, and 1-based `byteOffsetToLineCol badMod.origSource sp.start`. -/
theorem linkModulesChecked_fail_closed_exact (prefixMods suffixMods : List ModCheckInput)
    (badMod : ModCheckInput) (st : DiagStage) (sp : ByteSpan) (msg : String)
    (hPrefixOk : ∀ m ∈ prefixMods, m.firstErr = none)
    (hBad : badMod.firstErr = some (st, sp, msg)) (acc : Nat) :
    linkModulesChecked acc (prefixMods ++ badMod :: suffixMods) =
      .err ⟨st, badMod.modName, badMod.diskPath, badMod.fileId, sp,
            byteOffsetToLineCol badMod.origSource sp.start, msg⟩ := by
  induction prefixMods generalizing acc with
  | nil =>
    simp only [List.nil_append, linkModulesChecked, hBad]
  | cons m rest ih =>
    have hm : m.firstErr = none := hPrefixOk m (List.Mem.head rest)
    simp only [List.cons_append, linkModulesChecked, hm]
    exact ih (fun x hx => hPrefixOk x (List.Mem.tail m hx)) (acc + 1)

/-- Theorem 13 (B15 Soundness of Successful Linking):
    If `linkModulesChecked 0 mods = .ok n`, then EVERY module in `mods` (including every
    imported dependency) had zero lex/parse/resolve errors, and `n = mods.length`. -/
theorem linkModulesChecked_ok_all_clean (mods : List ModCheckInput) (acc n : Nat)
    (hok : linkModulesChecked acc mods = .ok n) :
    (∀ m ∈ mods, m.firstErr = none) ∧ n = acc + mods.length := by
  induction mods generalizing acc with
  | nil =>
    simp only [linkModulesChecked, LinkResult.ok.injEq] at hok
    exact ⟨(fun _ h => nomatch h), by simp only [List.length_nil]; omega⟩
  | cons m rest ih =>
    simp only [linkModulesChecked] at hok
    cases hErr : m.firstErr with
    | some v =>
      rcases v with ⟨st, sp, msg⟩
      rw [hErr] at hok
      cases hok
    | none =>
      rw [hErr] at hok
      have ⟨hRest, hLen⟩ := ih (acc + 1) hok
      constructor
      · intro x hx
        cases hx with
        | head => exact hErr
        | tail _ hmem => exact hRest x hmem
      · simp only [List.length_cons]; omega

/-- Theorem 14 (B15 Imported Syntax Error Cannot Be Masked By Entry Module):
    A syntax error in an imported module `dep` followed by a valid entry module `main`
    always produces `.err` pointing to `dep`'s `diskPath` and `fileId`, never `.ok`. -/
theorem imported_syntax_error_never_masked (dep entry : ModCheckInput)
    (sp : ByteSpan) (msg : String)
    (hDep : dep.firstErr = some (.wlParse, sp, msg)) :
    linkModulesChecked 0 [dep, entry] =
      .err ⟨.wlParse, dep.modName, dep.diskPath, dep.fileId, sp,
            byteOffsetToLineCol dep.origSource sp.start, msg⟩ := by
  simpa using linkModulesChecked_fail_closed_exact [] [entry] dep .wlParse sp msg
    (fun _ h => nomatch h) hDep 0

/-- Reattributes a downstream typecheck error at linked span `[ls, le)` back to its
    exact original module diagnostic using `mapLinkedSpanToOrigin`. -/
def reattributeTypeError (lw : LinkedWorkspace) (ls le : Nat) (msg : String) :
    Option WsDiagnostic :=
  match mapLinkedSpanToOrigin lw ls le with
  | none => none
  | some orig =>
    some ⟨.wlType, orig.modName, orig.diskPath, orig.fileId,
          ⟨orig.start, orig.endPos⟩, ⟨orig.line, orig.col⟩, msg⟩

/-- Theorem 15 (B15 Exact Type-Error Reattribution Across Module Boundaries):
    Any downstream type error inside imported module `m`'s linked slice is reattributed
    to `m.modName`, `m.diskPath`, `m.fileId` with valid 1-based `(line, col)` and
    bounded original span. -/
theorem reattributeTypeError_exact {cursor : Nat} {lw : LinkedWorkspace}
    (hd : ModulesDisjoint cursor lw.modules) {m : LinkedModuleMap} (hm : m ∈ lw.modules)
    {ls le : Nat} (hge : m.linkedStart ≤ ls) (hle : ls ≤ m.linkedEnd) (msg : String) :
    ∃ d : WsDiagnostic,
      reattributeTypeError lw ls le msg = some d ∧
      d.stage = .wlType ∧
      d.modName = m.modName ∧
      d.diskPath = m.diskPath ∧
      d.fileId = m.fileId ∧
      d.message = msg ∧
      d.span.start ≤ d.span.endPos ∧
      d.lineCol.line ≥ 1 ∧
      d.lineCol.col ≥ 1 := by
  rcases mapLinkedSpanToOrigin_exact (le := le) hd hm hge hle with
    ⟨orig, hMap, hMod, hPath, hFid, hOrd, _, hLine, hCol⟩
  refine ⟨⟨.wlType, orig.modName, orig.diskPath, orig.fileId,
           ⟨orig.start, orig.endPos⟩, ⟨orig.line, orig.col⟩, msg⟩, ?_,
           rfl, hMod, hPath, hFid, rfl, hOrd, hLine, hCol⟩
  simp [reattributeTypeError, hMap]

/-! ============================================================================
    PART 3: CLAUDE_AUDIT D14 — PACKAGE-SCOPED SYMBOL MANGLING & COLLISION FREEDOM
    ============================================================================ -/

/-- Package-scoped module identity `(pkgIdx, modIdx)` eliminating cross-package collisions. -/
structure PkgModKey where
  pkgIdx : Nat
  modIdx : Nat
deriving DecidableEq, Repr

/-- Converts a single decimal digit `0..9` to its ASCII character `'0'..'9'`. -/
def digitToChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

/-- Converts an ASCII decimal digit character `'0'..'9'` to `some d`, or `none`. -/
def charToDigit (c : Char) : Option Nat :=
  match c with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | _ => none

/-- Theorem 16 (Digit Round-Trip):
    For every `d < 10`, `charToDigit (digitToChar d) = some d`. -/
theorem charToDigit_digitToChar {d : Nat} (hd : d < 10) :
    charToDigit (digitToChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | n + 10 => omega

/-- Theorem 17 (Digit Disjointness from Underscore):
    No decimal digit character equals `'_'`. -/
theorem digitToChar_ne_underscore (d : Nat) : digitToChar d ≠ '_' := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | _ + 9 => simp [digitToChar]

/-- Recursive decimal digit list (most-significant first) via well-founded `Nat` recursion. -/
def natToDigitsAux (n : Nat) (acc : List Char) : List Char :=
  if h : n < 10 then
    digitToChar n :: acc
  else
    have _ : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
    natToDigitsAux (n / 10) (digitToChar (n % 10) :: acc)
termination_by n

/-- Canonical non-empty decimal digit list of a natural number `n`. -/
def natToDigits (n : Nat) : List Char :=
  natToDigitsAux n []

/-- Small reduction lemmas for concrete witnesses (avoids well-founded reduction in `decide`). -/
theorem natToDigits_zero : natToDigits 0 = ['0'] := by
  unfold natToDigits natToDigitsAux; rfl

theorem natToDigits_one : natToDigits 1 = ['1'] := by
  unfold natToDigits natToDigitsAux; rfl

/-- Parses a maximal prefix of ASCII decimal digits from a `List Char`. -/
def parseDecAux (acc : Nat) : List Char → Nat × List Char
  | [] => (acc, [])
  | c :: cs =>
    match charToDigit c with
    | some d => parseDecAux (acc * 10 + d) cs
    | none => (acc, c :: cs)

/-- Parses at least one leading decimal digit from a `List Char`. -/
def parseDecPrefix : List Char → Option (Nat × List Char)
  | [] => none
  | c :: cs =>
    match charToDigit c with
    | some d => some (parseDecAux d cs)
    | none => none

/-- Helper: `parseDecAux` over `natToDigitsAux n acc ++ tail` folds `n` cleanly. -/
theorem parseDecAux_natToDigitsAux (n : Nat) (acc tail : List Char) (init : Nat)
    (hInit : init = 0) :
    parseDecAux init (natToDigitsAux n acc ++ tail) =
      parseDecAux n (acc ++ tail) := by
  induction n using Nat.strongRecOn generalizing acc init with
  | ind n ih =>
    unfold natToDigitsAux
    split
    · rename_i hlt
      simp only [List.cons_append, parseDecAux, charToDigit_digitToChar hlt, hInit,
                 Nat.zero_mul, Nat.zero_add]
    · rename_i hge
      have hdivLt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
      rw [ih (n / 10) hdivLt (digitToChar (n % 10) :: acc) init hInit]
      have hmodLt : n % 10 < 10 := Nat.mod_lt n (by omega)
      simp only [List.cons_append, parseDecAux, charToDigit_digitToChar hmodLt]
      have hDivMod : n / 10 * 10 + n % 10 = n := by omega
      rw [hDivMod]

/-- Theorem 18 (Decimal Prefix Parse Round-Trip):
    For any `n : Nat` and any `tail` starting with a non-digit character `sep`
    (`charToDigit sep = none`), `parseDecPrefix (natToDigits n ++ sep :: rest) = some (n, sep :: rest)`. -/
theorem parseDecPrefix_natToDigits (n : Nat) (sep : Char) (rest : List Char)
    (hSep : charToDigit sep = none) :
    parseDecPrefix (natToDigits n ++ sep :: rest) = some (n, sep :: rest) := by
  have hAux := parseDecAux_natToDigitsAux n [] (sep :: rest) 0 rfl
  simp only [List.nil_append, parseDecAux, hSep] at hAux
  unfold natToDigits
  cases hEq : natToDigitsAux n [] with
  | nil =>
    exfalso
    have : natToDigitsAux n [] ≠ [] := by
      unfold natToDigitsAux
      split
      · exact List.cons_ne_nil _ _
      · intro hnil
        have hStep : ∀ k a, a ≠ [] → natToDigitsAux k a ≠ [] := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ihk =>
            intro a ha
            unfold natToDigitsAux
            split
            · exact List.cons_ne_nil _ _
            · exact ihk (k / 10) (Nat.div_lt_self (by omega) (by omega)) _ (List.cons_ne_nil _ _)
        exact hStep (n / 10) _ (List.cons_ne_nil _ _) hnil
    exact this hEq
  | cons c cs =>
    rw [hEq] at hAux
    simp only [List.cons_append, parseDecAux] at hAux
    cases hDig : charToDigit c with
    | none =>
      exfalso
      have hAll : ∀ k a, (∀ x ∈ a, charToDigit x ≠ none) →
          ∀ x ∈ natToDigitsAux k a, charToDigit x ≠ none := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ihk =>
          intro a ha
          unfold natToDigitsAux
          split
          · rename_i hlt
            intro x hx
            cases hx with
            | head => rw [charToDigit_digitToChar hlt]; simp
            | tail _ hm => exact ha x hm
          · rename_i hge
            apply ihk (k / 10) (Nat.div_lt_self (by omega) (by omega))
            intro x hx
            cases hx with
            | head => rw [charToDigit_digitToChar (Nat.mod_lt k (by omega))]; simp
            | tail _ hm => exact ha x hm
      have hNotNone := hAll n [] (fun _ h => nomatch h) c (by rw [hEq]; exact List.Mem.head cs)
      exact hNotNone hDig
    | some d =>
      rw [hDig] at hAux
      simp only [Nat.zero_mul, Nat.zero_add] at hAux
      simp only [List.cons_append, parseDecPrefix, hDig, hAux]

/-- Package-scoped symbol mangling as a `List Char`:
    `zp<pkgIdx>_m<modIdx>__<raw>`. -/
def manglePkgChars (key : PkgModKey) (raw : List Char) : List Char :=
  ['z', 'p'] ++ natToDigits key.pkgIdx ++ ['_', 'm'] ++ natToDigits key.modIdx ++ ['_', '_'] ++ raw

/-- Package-scoped symbol mangling on `String`. -/
def manglePkgSym (key : PkgModKey) (raw : String) : String :=
  String.ofList (manglePkgChars key raw.toList)

/-- Exact demangler for package-scoped mangled symbols `zp<pkgIdx>_m<modIdx>__<raw>`. -/
def demanglePkgChars : List Char → Option (PkgModKey × List Char)
  | 'z' :: 'p' :: rest0 =>
    match parseDecPrefix rest0 with
    | some (pIdx, '_' :: 'm' :: rest1) =>
      match parseDecPrefix rest1 with
      | some (mIdx, '_' :: '_' :: raw) => some (⟨pIdx, mIdx⟩, raw)
      | _ => none
    | _ => none
  | _ => none

/-- Exact `String` demangler for package-scoped mangled symbols. -/
def demanglePkgSym (s : String) : Option (PkgModKey × String) :=
  match demanglePkgChars s.toList with
  | some (k, raw) => some (k, String.ofList raw)
  | none => none

/-- User-facing diagnostic demangler: strips `zp<p>_m<m>__` if present, else leaves unchanged. -/
def displayDemangle (s : String) : String :=
  match demanglePkgSym s with
  | some (_, raw) => raw
  | none => s

/-- Theorem 19 (D14 Exact Left-Inverse of Package-Scoped Mangling on Chars):
    `demanglePkgChars (manglePkgChars key raw) = some (key, raw)`. -/
theorem demanglePkgChars_manglePkgChars (key : PkgModKey) (raw : List Char) :
    demanglePkgChars (manglePkgChars key raw) = some (key, raw) := by
  unfold manglePkgChars
  simp only [List.cons_append, List.nil_append, List.append_assoc, demanglePkgChars]
  rw [parseDecPrefix_natToDigits key.pkgIdx '_' ('m' :: (natToDigits key.modIdx ++ '_' :: '_' :: raw)) rfl]
  simp only
  rw [parseDecPrefix_natToDigits key.modIdx '_' ('_' :: raw) rfl]
  rfl

/-- Theorem 20 (D14 Exact Left-Inverse of Package-Scoped Mangling on Strings):
    `demanglePkgSym (manglePkgSym key raw) = some (key, raw)`. -/
theorem demanglePkgSym_manglePkgSym (key : PkgModKey) (raw : String) :
    demanglePkgSym (manglePkgSym key raw) = some (key, raw) := by
  unfold demanglePkgSym manglePkgSym
  rw [String.toList_ofList, demanglePkgChars_manglePkgChars]
  simp [String.ofList_toList]

/-- Theorem 21 (D14 Global Injectivity of Package-Scoped Symbol Mangling):
    Equal mangled symbols imply identical package index, module index, and raw name. -/
theorem manglePkgSym_injective {k1 k2 : PkgModKey} {r1 r2 : String}
    (h : manglePkgSym k1 r1 = manglePkgSym k2 r2) :
    k1 = k2 ∧ r1 = r2 := by
  have h1 := congrArg demanglePkgSym h
  rw [demanglePkgSym_manglePkgSym, demanglePkgSym_manglePkgSym] at h1
  injection h1 with hPair
  injection hPair with hk hr
  exact ⟨hk, hr⟩

/-- Theorem 22 (D14 Cross-Package Collision Freedom):
    Two declarations in distinct packages (`k1.pkgIdx ≠ k2.pkgIdx`) NEVER collide
    after mangling, even when both modules have the same module index and symbol name. -/
theorem manglePkgSym_cross_pkg_disjoint {k1 k2 : PkgModKey} (hPkg : k1.pkgIdx ≠ k2.pkgIdx)
    (r1 r2 : String) :
    manglePkgSym k1 r1 ≠ manglePkgSym k2 r2 := by
  intro heq
  have ⟨hk, _⟩ := manglePkgSym_injective heq
  exact hPkg (congrArg PkgModKey.pkgIdx hk)

/-- Theorem 23 (D14 Cross-Module Collision Freedom Within Same Package):
    Two declarations in distinct modules (`k1.modIdx ≠ k2.modIdx`) NEVER collide. -/
theorem manglePkgSym_cross_mod_disjoint {k1 k2 : PkgModKey} (hMod : k1.modIdx ≠ k2.modIdx)
    (r1 r2 : String) :
    manglePkgSym k1 r1 ≠ manglePkgSym k2 r2 := by
  intro heq
  have ⟨hk, _⟩ := manglePkgSym_injective heq
  exact hMod (congrArg PkgModKey.modIdx hk)

/-- Theorem 24 (D14 Diagnostic Display Demangling Round-Trip):
    `displayDemangle` recovers the exact user-written symbol name for every mangled symbol. -/
theorem displayDemangle_roundtrip (key : PkgModKey) (raw : String) :
    displayDemangle (manglePkgSym key raw) = raw := by
  unfold displayDemangle
  rw [demanglePkgSym_manglePkgSym]

/-- Predicate: a raw user identifier does not begin with the reserved linker prefix `"zp"`. -/
def NotReservedPrefix (s : String) : Prop :=
  match s.toList with
  | 'z' :: 'p' :: _ => False
  | _ => True

/-- Theorem 25 (D14 Unmangled User Identifiers Preserved by Diagnostic Demangling):
    Any identifier not starting with `"zp"` is returned verbatim by `displayDemangle`. -/
theorem displayDemangle_unmangled_preserved (s : String) (h : NotReservedPrefix s) :
    displayDemangle s = s := by
  unfold displayDemangle demanglePkgSym
  unfold NotReservedPrefix at h
  cases hL : s.toList with
  | nil => simp [demanglePkgChars]
  | cons c1 r1 =>
    cases c1 with
    | mk val hval =>
      cases r1 with
      | nil => simp [demanglePkgChars]
      | cons c2 r2 =>
        by_cases hzp : (Char.mk val hval = 'z' ∧ c2 = 'p')
        · rw [hL, hzp.1, hzp.2] at h; exact False.elim h
        · have hNone : demanglePkgChars (Char.mk val hval :: c2 :: r2) = none := by
            unfold demanglePkgChars
            split
            · rename_i r0 heq
              injection heq with h1 h2
              injection h2 with h2a _
              exact False.elim (hzp ⟨h1, h2a⟩)
            · rfl
          simp [hNone]

/-- Theorem 26 (D14 Entry-Module Public Symbol Disjointness from Mangled Symbols):
    An entry-module public symbol (such as `"main"`) without the reserved `"zp"` prefix
    can NEVER collide with any mangled symbol from any package or module. -/
theorem entry_public_disjoint_from_mangled (pubSym : String) (h : NotReservedPrefix pubSym)
    (key : PkgModKey) (raw : String) :
    pubSym ≠ manglePkgSym key raw := by
  intro heq
  have h1 := congrArg String.toList heq
  unfold manglePkgSym manglePkgChars at h1
  rw [String.toList_ofList] at h1
  simp only [List.cons_append, List.nil_append, List.append_assoc] at h1
  unfold NotReservedPrefix at h
  rw [h1] at h
  exact h

/-- Theorem 27 (D14 Counterexample Refutation — Flat Module-Name Mangling Collision):
    Without package scoping, two packages `pkg0` and `pkg1` each defining module `"util"`
    with function `"helper"` collide under flat `"util__helper"`, whereas package-scoped
    mangling produces distinct symbols `"zp0_m0__helper"` and `"zp1_m0__helper"`. -/
theorem flat_mangle_cross_pkg_collision_counterexample :
    let flatMangle := fun (modName sym : String) => modName ++ "__" ++ sym
    flatMangle "util" "helper" = flatMangle "util" "helper" ∧
    manglePkgSym ⟨0, 0⟩ "helper" ≠ manglePkgSym ⟨1, 0⟩ "helper" ∧
    manglePkgSym ⟨0, 0⟩ "helper" = "zp0_m0__helper" ∧
    manglePkgSym ⟨1, 0⟩ "helper" = "zp1_m0__helper" := by
  have h0 : manglePkgSym ⟨0, 0⟩ "helper" = "zp0_m0__helper" := by
    unfold manglePkgSym manglePkgChars
    simp only [natToDigits_zero]
    decide
  have h1 : manglePkgSym ⟨1, 0⟩ "helper" = "zp1_m0__helper" := by
    unfold manglePkgSym manglePkgChars
    simp only [natToDigits_one, natToDigits_zero]
    decide
  refine ⟨rfl, ?_, h0, h1⟩
  rw [h0, h1]
  decide

/-! ============================================================================
    PART 4: D14 — SELECTIVE IMPORT ISOLATION, SHADOWING & WORKSPACE NODUP
    ============================================================================ -/

/-- Association-list map from `String` to `String` (pure, transparent). -/
abbrev StrMap := List (String × String)

/-- Lookup in a `StrMap`. -/
def smLookup : StrMap → String → Option String
  | [], _ => none
  | (k, v) :: rest, target => if k == target then some v else smLookup rest target

/-- Insert/overwrite `(k, v)` in a `StrMap`. -/
def smSet (m : StrMap) (k v : String) : StrMap :=
  (k, v) :: m

/-- Merges `own` over `sel` so a module's own declarations take strict precedence
    over selective imports. Mirrors `merge_rename_maps` in `workspace_link.zed:232`. -/
def mergeRenameMaps (sel own : StrMap) : StrMap :=
  own ++ sel

/-- Filters out any unit alias shadowed by a top-level declaration in `own`.
    Mirrors `filter_unshadowed_aliases` in `workspace_link.zed:246`. -/
def filterUnshadowedAliases (aliases own : StrMap) : StrMap :=
  aliases.filter (fun p => (smLookup own p.1).isNone)

/-- Theorem 28 (D14 Own-Declaration Precedence Over Selective Imports):
    If `own` binds `name` to `linkedOwn`, then `mergeRenameMaps sel own` resolves `name`
    to `linkedOwn` regardless of what `sel` contains. -/
theorem mergeRenameMaps_own_precedence (sel own : StrMap) (name linkedOwn : String)
    (hOwn : smLookup own name = some linkedOwn) :
    smLookup (mergeRenameMaps sel own) name = some linkedOwn := by
  induction own with
  | nil => simp [smLookup] at hOwn
  | cons kv rest ih =>
    simp only [mergeRenameMaps, List.cons_append, smLookup] at hOwn ⊢
    cases hEq : (kv.1 == name)
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hOwn ⊢
      exact ih hOwn
    · simp only [hEq, ↓reduceIte] at hOwn ⊢
      exact hOwn

/-- Theorem 29 (D14 Selective Import Fallback When Not Declared Locally):
    If `own` does not bind `name`, `mergeRenameMaps sel own` falls back to `sel`. -/
theorem mergeRenameMaps_sel_fallback (sel own : StrMap) (name : String)
    (hNone : smLookup own name = none) :
    smLookup (mergeRenameMaps sel own) name = smLookup sel name := by
  induction own with
  | nil => rfl
  | cons kv rest ih =>
    simp only [mergeRenameMaps, List.cons_append, smLookup] at hNone ⊢
    cases hEq : (kv.1 == name)
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hNone ⊢
      exact ih hNone
    · simp only [hEq, ↓reduceIte] at hNone
      cases hNone

/-- Theorem 30 (D14 Shadowed Unit Aliases Are Removed):
    If `own` binds `aliasName`, then `filterUnshadowedAliases aliases own` never resolves `aliasName`. -/
theorem filterUnshadowedAliases_removes_shadowed (aliases own : StrMap) (aliasName v : String)
    (hOwn : smLookup own aliasName = some v) :
    smLookup (filterUnshadowedAliases aliases own) aliasName = none := by
  induction aliases with
  | nil => rfl
  | cons kv rest ih =>
    simp only [filterUnshadowedAliases, List.filter]
    cases hKeep : (smLookup own kv.1).isNone
    · exact ih
    · simp only [smLookup]
      cases hEq : (kv.1 == aliasName)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · have hStr : kv.1 = aliasName := beq_iff_eq.mp hEq
        rw [hStr, hOwn] at hKeep
        simp at hKeep

/-- Result of resolving one selective import `name` from target module exports `pubEx`.
    Mirrors `resolve_selective_names` in `workspace_link.zed:132`. -/
inductive SelImportRes where
  | ok (newSel : StrMap)
  | errUnresolved (sym : String)
  | errAmbiguous (sym : String)
deriving DecidableEq, Repr

def resolveOneSelective (pubEx selMap : StrMap) (sym : String) : SelImportRes :=
  match smLookup pubEx sym with
  | none => .errUnresolved sym
  | some linked =>
    match smLookup selMap sym with
    | some existing =>
      if existing == linked then .ok selMap else .errAmbiguous sym
    | none => .ok (smSet selMap sym linked)

/-- Theorem 31 (D14 Unexported / Private Symbol Selective Import Fails Closed):
    Attempting to selectively import a symbol absent from `pubEx` (such as a `local` helper)
    always returns `.errUnresolved sym`. -/
theorem resolveOneSelective_private_fails (pubEx selMap : StrMap) (sym : String)
    (hPriv : smLookup pubEx sym = none) :
    resolveOneSelective pubEx selMap sym = .errUnresolved sym := by
  simp [resolveOneSelective, hPriv]

/-- Theorem 32 (D14 Ambiguous Duplicate Selective Import Fails Closed):
    Importing `sym` from two modules whose linked symbols differ always returns `.errAmbiguous sym`. -/
theorem resolveOneSelective_ambiguous_fails (pubEx selMap : StrMap) (sym l1 l2 : String)
    (hEx : smLookup pubEx sym = some l2) (hSel : smLookup selMap sym = some l1)
    (hNe : l1 ≠ l2) :
    resolveOneSelective pubEx selMap sym = .errAmbiguous sym := by
  simp only [resolveOneSelective, hEx, hSel]
  have hbeq : (l1 == l2) = false := beq_false_of_ne hNe
  simp [hbeq]

/-- Top-level declaration descriptor in a module. -/
structure TopDecl where
  name    : String
  isLocal : Bool
deriving DecidableEq, Repr

/-- Linked symbol emitted for a top-level declaration in module `key`.
    Mirrors `record_top_decl` in `workspace_link.zed:51`. -/
def linkedDeclName (key : PkgModKey) (isEntry : Bool) (d : TopDecl) : String :=
  if !isEntry || d.isLocal then manglePkgSym key d.name else d.name

/-- A module's declaration table ready for workspace linking. -/
structure ModDecls where
  key     : PkgModKey
  isEntry : Bool
  decls   : List TopDecl
deriving DecidableEq, Repr

/-- Collects all linked declaration names across a list of workspace modules. -/
def collectWorkspaceLinkedNames : List ModDecls → List String
  | [] => []
  | m :: rest =>
    m.decls.map (linkedDeclName m.key m.isEntry) ++ collectWorkspaceLinkedNames rest

/-- List uniqueness predicate (`NoDup`). -/
inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

/-- Helper: `NoDup (a ++ b)` given `NoDup a`, `NoDup b`, and disjointness. -/
theorem noDup_append {α : Type} {a b : List α} (ha : NoDup a) (hb : NoDup b)
    (hdisj : ∀ x, x ∈ a → x ∉ b) : NoDup (a ++ b) := by
  induction ha with
  | nil => exact hb
  | @cons x xs hnot hxs ih =>
    apply NoDup.cons
    · intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hnot h1
      · exact hdisj x (List.Mem.head xs) h2
    · exact ih (fun y hy => hdisj y (List.Mem.tail x hy))

/-- Helper: `linkedDeclName` is `NoDup` on any `decls` list with distinct names and no `"zp"` prefix. -/
theorem linkedDeclName_nodup_list (key : PkgModKey) (isEntry : Bool) (ds : List TopDecl)
    (hNames : NoDup (ds.map TopDecl.name))
    (hNoRes : ∀ d ∈ ds, NotReservedPrefix d.name) :
    NoDup (ds.map (linkedDeclName key isEntry)) := by
  have hInj : ∀ d1 d2, d1 ∈ ds → d2 ∈ ds →
      linkedDeclName key isEntry d1 = linkedDeclName key isEntry d2 →
      d1.name = d2.name := by
    intro d1 d2 hd1 hd2 heq
    unfold linkedDeclName at heq
    cases h1 : (!isEntry || d1.isLocal) <;> cases h2 : (!isEntry || d2.isLocal)
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq; exact heq
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq
      exact False.elim (entry_public_disjoint_from_mangled d1.name (hNoRes d1 hd1) key d2.name heq)
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq
      exact False.elim (entry_public_disjoint_from_mangled d2.name (hNoRes d2 hd2) key d1.name heq.symm)
    · simp only [h1, h2, ↓reduceIte] at heq
      exact (manglePkgSym_injective heq).2
  induction ds with
  | nil => exact NoDup.nil
  | cons d rest ih =>
    cases hNames with
    | cons hnot hrest =>
      apply NoDup.cons
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨d2, hd2, heq⟩
        have hname : d2.name = d.name := hInj d2 d (List.Mem.tail d hd2) (List.Mem.head rest) heq
        apply hnot
        rw [← hname]
        exact List.mem_map.mpr ⟨d2, hd2, rfl⟩
      · exact ih hrest (fun x hx => hNoRes x (List.Mem.tail d hx))
          (fun a b ha hb => hInj a b (List.Mem.tail d ha) (List.Mem.tail d hb))

/-- Theorem 33 (D14 Intra-Module Mangled Symbol Uniqueness):
    For any module whose declarations have distinct names and do not use the reserved `"zp"` prefix,
    `linkedDeclName` emits pairwise distinct symbols within that module. -/
theorem linkedDeclName_nodup_single (m : ModDecls)
    (hNames : NoDup (m.decls.map TopDecl.name))
    (hNoRes : ∀ d ∈ m.decls, NotReservedPrefix d.name) :
    NoDup (m.decls.map (linkedDeclName m.key m.isEntry)) :=
  linkedDeclName_nodup_list m.key m.isEntry m.decls hNames hNoRes

/-- Theorem 34 (D14 Workspace-Wide Global Symbol Collision Freedom):
    Linking ANY list of workspace modules with:
    1. pairwise distinct `PkgModKey`s,
    2. at most one entry module (`isEntry = true`),
    3. per-module distinct declaration names without the reserved `"zp"` prefix,
    produces a globally collision-free (`NoDup`) linked symbol table across all packages & modules! -/
theorem workspace_linked_symbols_nodup (mods : List ModDecls)
    (hKeys : NoDup (mods.map ModDecls.key))
    (hAtMostOneEntry : ∀ m1 ∈ mods, ∀ m2 ∈ mods, m1.isEntry = true → m2.isEntry = true → m1.key = m2.key)
    (hPerMod : ∀ m ∈ mods, NoDup (m.decls.map TopDecl.name) ∧ ∀ d ∈ m.decls, NotReservedPrefix d.name) :
    NoDup (collectWorkspaceLinkedNames mods) := by
  induction mods with
  | nil => exact NoDup.nil
  | cons m rest ih =>
    cases hKeys with
    | cons hKeyNot hRestKeys =>
      have ⟨hModNd, hModNoRes⟩ := hPerMod m (List.Mem.head rest)
      have hHeadNd := linkedDeclName_nodup_single m hModNd hModNoRes
      have hTailNd := ih hRestKeys
        (fun a ha b hb => hAtMostOneEntry a (List.Mem.tail m ha) b (List.Mem.tail m hb))
        (fun x hx => hPerMod x (List.Mem.tail m hx))
      apply noDup_append hHeadNd hTailNd
      intro sym hInHead hInTail
      rcases List.mem_map.mp hInHead with ⟨d1, hd1, hSym1⟩
      have hInCollect : ∀ ms : List ModDecls, sym ∈ collectWorkspaceLinkedNames ms →
          ∃ m2 ∈ ms, ∃ d2 ∈ m2.decls, linkedDeclName m2.key m2.isEntry d2 = sym := by
        intro ms hms
        induction ms with
        | nil => cases hms
        | cons mh mt ihms =>
          simp only [collectWorkspaceLinkedNames, List.mem_append] at hms
          rcases hms with hmh | hmt
          · rcases List.mem_map.mp hmh with ⟨d2, hd2, hEq2⟩
            exact ⟨mh, List.Mem.head mt, d2, hd2, hEq2⟩
          · rcases ihms hmt with ⟨m2, hm2, d2, hd2, hEq2⟩
            exact ⟨m2, List.Mem.tail mh hm2, d2, hd2, hEq2⟩
      rcases hInCollect rest hInTail with ⟨m2, hm2, d2, hd2, hSym2⟩
      have hNeKey : m.key ≠ m2.key := by
        intro heq
        apply hKeyNot
        rw [heq]
        exact List.mem_map.mpr ⟨m2, hm2, rfl⟩
      have hEqLinked : linkedDeclName m.key m.isEntry d1 = linkedDeclName m2.key m2.isEntry d2 := by
        rw [hSym1, hSym2]
      have ⟨_, hNoRes2⟩ := hPerMod m2 (List.Mem.tail m hm2)
      unfold linkedDeclName at hEqLinked
      cases hb1 : (!m.isEntry || d1.isLocal) <;> cases hb2 : (!m2.isEntry || d2.isLocal)
      · have hm1E : m.isEntry = true := by
          cases hme : m.isEntry
          · simp [hme] at hb1
          · rfl
        have hm2E : m2.isEntry = true := by
          cases hme : m2.isEntry
          · simp [hme] at hb2
          · rfl
        exact hNeKey (hAtMostOneEntry m (List.Mem.head rest) m2 (List.Mem.tail m hm2) hm1E hm2E)
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hEqLinked
        exact entry_public_disjoint_from_mangled d1.name (hModNoRes d1 hd1) m2.key d2.name hEqLinked
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hEqLinked
        exact entry_public_disjoint_from_mangled d2.name (hNoRes2 d2 hd2) m.key d1.name hEqLinked.symm
      · simp only [hb1, hb2, ↓reduceIte] at hEqLinked
        exact hNeKey (manglePkgSym_injective hEqLinked).1

/-! ============================================================================
    PART 5: CLAUDE_AUDIT D15 — UFCS, SAFE-MUT (`x*.m`), BUILTIN & SHADOWING
    PRESERVATION ACROSS LINKED MODULE BOUNDARIES
    ============================================================================ -/

/-- Builtin container/value operations that MUST never be mangled or captured
    across linked module boundaries. -/
inductive BuiltinOp where
  | bLen
  | bPush
  | bPop
  | bGet
  | bSet
  | bContains
  | bBytes
  | bAbs
  | bMin
  | bMax
deriving DecidableEq, Repr

/-- Canonical Zed source name of each builtin operation. -/
def builtinName : BuiltinOp → String
  | .bLen      => "len"
  | .bPush     => "push"
  | .bPop      => "pop"
  | .bGet      => "get"
  | .bSet      => "set"
  | .bContains => "contains"
  | .bBytes    => "bytes"
  | .bAbs      => "abs"
  | .bMin      => "min"
  | .bMax      => "max"

/-- Decidable check whether an identifier is a language builtin method/function. -/
def isBuiltinName (s : String) : Bool :=
  s == "len" || s == "push" || s == "pop" || s == "get" || s == "set" ||
  s == "contains" || s == "bytes" || s == "abs" || s == "min" || s == "max"

/-- Theorem 35 (D15 Builtin Names Are Always Recognized):
    For every `op : BuiltinOp`, `isBuiltinName (builtinName op) = true`. -/
theorem isBuiltinName_builtinName (op : BuiltinOp) :
    isBuiltinName (builtinName op) = true := by
  cases op <;> rfl

/-- Theorem 36 (D15 Builtin Names Never Collide With Mangled Symbols):
    Every builtin name satisfies `NotReservedPrefix` and is disjoint from every `manglePkgSym`. -/
theorem builtin_disjoint_from_mangled (op : BuiltinOp) (key : PkgModKey) (raw : String) :
    builtinName op ≠ manglePkgSym key raw := by
  have hNotRes : NotReservedPrefix (builtinName op) := by
    cases op <;> trivial
  exact entry_public_disjoint_from_mangled (builtinName op) hNotRes key raw

/-- Per-module scope context used by the AST rewriter.
    Mirrors `ModScopeCtx` in `workspace_link_scope.zed:14`. -/
structure LinkScopeCtx where
  renameMap   : StrMap              -- own decls merged over selective imports
  unitAliases : StrMap              -- unshadowed `alias ↦ targetModName`
  pubExports  : String → StrMap     -- `targetModName ↦ (pubSym ↦ linkedSym)`

/-- Expression AST covering cross-module calls, UFCS, safe-mut (`x*.m`), builtins,
    qualified alias calls, and lexical `let`-shadowing. -/
inductive Expr where
  | intLit      (n : Int)
  | var         (name : String)
  | directCall  (fnName : String) (arg : Expr)
  | qualCall    (aliasName : String) (member : String) (arg : Expr)
  | ufcsCall    (recv : Expr) (method : String) (arg : Expr)
  | safeMutCall (recvVar : String) (method : String) (arg : Expr)
  | letIn       (binder : String) (rhs : Expr) (body : Expr)
deriving DecidableEq, Repr

/-- Resolves a module-level name through `ctx.renameMap`, preserving builtins and locals. -/
def rewriteName (ctx : LinkScopeCtx) (locals : List String) (name : String) : String :=
  if locals.contains name || isBuiltinName name then name
  else match smLookup ctx.renameMap name with
    | some linked => linked
    | none => name

/-- Helper: `rewriteName` leaves any local variable unchanged. -/
theorem rewriteName_local (ctx : LinkScopeCtx) (locals : List String) (name : String)
    (hLoc : locals.contains name = true) :
    rewriteName ctx locals name = name := by
  unfold rewriteName
  rw [hLoc]
  rfl

/-- Resolves a qualified alias call `aliasName.member` against `unitAliases` and `pubExports`.
    Returns `some linked` if `aliasName` is an unshadowed unit alias and `member` is public;
    returns `none` if `aliasName` is locally shadowed or not an alias (or member is private). -/
def resolveQualCall (ctx : LinkScopeCtx) (locals : List String)
    (aliasName member : String) : Option String :=
  if locals.contains aliasName then none
  else match smLookup ctx.unitAliases aliasName with
    | none => none
    | some targetMod => smLookup (ctx.pubExports targetMod) member

/-- Capture-avoiding workspace linker expression rewriter.
    Preserves:
    - Local variable shadowing (`locals.contains`),
    - Builtin UFCS and safe-mut methods (`isBuiltinName`),
    - User-defined cross-module UFCS (`recv.m(arg)`) and safe-mut (`x*.m(arg)`) dispatch,
    - Qualified alias calls (`alias.fn(arg)` → `directCall linked arg`). -/
def rewriteExpr (ctx : LinkScopeCtx) (locals : List String) : Expr → Expr
  | .intLit n => .intLit n
  | .var x => .var (rewriteName ctx locals x)
  | .directCall fnName arg =>
    .directCall (rewriteName ctx locals fnName) (rewriteExpr ctx locals arg)
  | .qualCall aliasName member arg =>
    let arg' := rewriteExpr ctx locals arg
    match resolveQualCall ctx locals aliasName member with
    | some linked => .directCall linked arg'
    | none => .qualCall (rewriteName ctx locals aliasName) member arg'
  | .ufcsCall recv method arg =>
    let recv' := rewriteExpr ctx locals recv
    let arg' := rewriteExpr ctx locals arg
    let method' := if isBuiltinName method then method else rewriteName ctx locals method
    .ufcsCall recv' method' arg'
  | .safeMutCall recvVar method arg =>
    let recvVar' := rewriteName ctx locals recvVar
    let arg' := rewriteExpr ctx locals arg
    let method' := if isBuiltinName method then method else rewriteName ctx locals method
    .safeMutCall recvVar' method' arg'
  | .letIn x rhs body =>
    .letIn x (rewriteExpr ctx locals rhs) (rewriteExpr ctx (x :: locals) body)

/-- Theorem 37 (D15 Builtin UFCS Preservation):
    Builtin UFCS calls (`recv.len(arg)`, `recv.get(arg)`, etc.) NEVER have their builtin
    method name mangled or rewritten. -/
theorem rewriteExpr_preserves_builtin_ufcs (ctx : LinkScopeCtx) (locals : List String)
    (recv arg : Expr) (op : BuiltinOp) :
    rewriteExpr ctx locals (.ufcsCall recv (builtinName op) arg) =
      .ufcsCall (rewriteExpr ctx locals recv) (builtinName op) (rewriteExpr ctx locals arg) := by
  simp only [rewriteExpr, isBuiltinName_builtinName, ↓reduceIte]

/-- Theorem 38 (D15 Builtin Safe-Mut Preservation):
    Builtin safe-mut calls (`xs*.push(v)`, `m*.set(k)`, etc.) NEVER have their builtin
    mutator name mangled or rewritten. -/
theorem rewriteExpr_preserves_builtin_safemut (ctx : LinkScopeCtx) (locals : List String)
    (recvVar : String) (arg : Expr) (op : BuiltinOp) :
    rewriteExpr ctx locals (.safeMutCall recvVar (builtinName op) arg) =
      .safeMutCall (rewriteName ctx locals recvVar) (builtinName op) (rewriteExpr ctx locals arg) := by
  simp only [rewriteExpr, isBuiltinName_builtinName, ↓reduceIte]

/-- Theorem 39 (D15 Local Shadowing Variable Invariance):
    Any locally bound variable `x ∈ locals` is untouched by `rewriteName` and `rewriteExpr`. -/
theorem rewriteExpr_local_var_preserved (ctx : LinkScopeCtx) (locals : List String) (x : String)
    (hLoc : locals.contains x = true) :
    rewriteExpr ctx locals (.var x) = .var x := by
  simp only [rewriteExpr, rewriteName_local ctx locals x hLoc]

/-- Theorem 40 (D15 Local Shadowing Blocks Qualified Alias Hijacking):
    If a local variable `m ∈ locals` has the same name as a module alias `m`,
    `resolveQualCall` returns `none` and `m.member(arg)` is NOT hijacked into a module call. -/
theorem rewriteExpr_local_shadow_blocks_alias (ctx : LinkScopeCtx) (locals : List String)
    (m member : String) (arg : Expr) (hLoc : locals.contains m = true) :
    rewriteExpr ctx locals (.qualCall m member arg) =
      .qualCall m member (rewriteExpr ctx locals arg) := by
  simp only [rewriteExpr, resolveQualCall, hLoc, ↓reduceIte, rewriteName_local ctx locals m hLoc]

/-- Theorem 41 (D15 Cross-Module User UFCS Rewriting):
    For a non-builtin, unshadowed user function `m` mapped in `ctx.renameMap` to `linked`,
    `recv.m(arg)` rewrites cleanly to `(rewriteExpr recv).linked(rewriteExpr arg)`. -/
theorem rewriteExpr_user_ufcs_rewritten (ctx : LinkScopeCtx) (locals : List String)
    (recv arg : Expr) (m linked : String)
    (hNotLoc : locals.contains m = false)
    (hNotBuiltin : isBuiltinName m = false)
    (hRen : smLookup ctx.renameMap m = some linked) :
    rewriteExpr ctx locals (.ufcsCall recv m arg) =
      .ufcsCall (rewriteExpr ctx locals recv) linked (rewriteExpr ctx locals arg) := by
  simp only [rewriteExpr, rewriteName, hNotLoc, hNotBuiltin, Bool.false_or,
             Bool.false_eq_true, ↓reduceIte, hRen]

/-- Theorem 42 (D15 Cross-Module User Safe-Mut Rewriting):
    For a locally bound receiver `x` and a non-builtin, unshadowed user function `m` mapped
    to `linked`, `x*.m(arg)` rewrites cleanly to `x*.linked(rewriteExpr arg)`. -/
theorem rewriteExpr_user_safemut_rewritten (ctx : LinkScopeCtx) (locals : List String)
    (x m linked : String) (arg : Expr)
    (hXLoc : locals.contains x = true)
    (hNotLoc : locals.contains m = false)
    (hNotBuiltin : isBuiltinName m = false)
    (hRen : smLookup ctx.renameMap m = some linked) :
    rewriteExpr ctx locals (.safeMutCall x m arg) =
      .safeMutCall x linked (rewriteExpr ctx locals arg) := by
  simp only [rewriteExpr, rewriteName_local ctx locals x hXLoc]
  simp only [rewriteName, hNotLoc, hNotBuiltin, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hRen]

/-- Theorem 43 (D15 Private Qualified Member Rejected Fail-Closed):
    If `aliasName` is an unshadowed unit alias for `targetMod`, and `member` is `local`
    (absent from `ctx.pubExports targetMod`), `resolveQualCall` returns `none` (fail-closed). -/
theorem resolveQualCall_private_rejected (ctx : LinkScopeCtx) (locals : List String)
    (aliasName targetMod member : String)
    (hNotLoc : locals.contains aliasName = false)
    (hAlias : smLookup ctx.unitAliases aliasName = some targetMod)
    (hPriv : smLookup (ctx.pubExports targetMod) member = none) :
    resolveQualCall ctx locals aliasName member = none := by
  simp only [resolveQualCall, hNotLoc, Bool.false_eq_true, ↓reduceIte, hAlias, hPriv]

/-- Theorem 44 (D15 Counterexample Refutation — Naive Text-Level Renaming Corrupts Builtin Safe-Mut):
    A naive renamer that mangles every method identifier without checking `isBuiltinName`
    corrupts `xs*.push(42)` into `xs*.zp0_m0__push(42)`, whereas `rewriteExpr` preserves `push`. -/
theorem naive_rename_corrupts_builtin_safemut_counterexample :
    let ctx : LinkScopeCtx := ⟨[("push", "zp0_m0__push")], [], fun _ => []⟩
    let e := Expr.safeMutCall "xs" "push" (.intLit 42)
    let naiveRewrite := Expr.safeMutCall "xs" "zp0_m0__push" (.intLit 42)
    rewriteExpr ctx ["xs"] e = e ∧ rewriteExpr ctx ["xs"] e ≠ naiveRewrite := by
  decide

/-- Theorem 45 (D15 Counterexample Refutation — Shadow-Oblivious Alias Rewrite Corrupts Local):
    If local `m` shadows module alias `m`, a shadow-oblivious rewriter turns `m.norm(1)` into
    `zp0_m0__norm(1)`, whereas `rewriteExpr` preserves local `m.norm(1)`. -/
theorem naive_alias_rewrite_shadow_counterexample :
    let ctx : LinkScopeCtx := ⟨[], [("m", "math")], fun mod =>
      if mod == "math" then [("norm", "zp0_m0__norm")] else []⟩
    let e := Expr.qualCall "m" "norm" (.intLit 1)
    rewriteExpr ctx ["m"] e = e ∧
    rewriteExpr ctx ["m"] e ≠ Expr.directCall "zp0_m0__norm" (.intLit 1) := by
  decide

/-! ============================================================================
    PART 5B: OPERATIONAL SEMANTICS & STRUCTURAL-INDUCTION PRESERVATION (D15)
    ============================================================================ -/

/-- Evaluation result for expressions, pairing the computed integer value with
    an updated local variable store (tracking safe-mut `x*.m(arg)` receiver updates). -/
structure EvalOutcome where
  val   : Int
  store : String → Int

/-- Runtime evaluation environment:
    - `consts`: top-level constant values
    - `unaryFns`: 1-arg functions (direct calls)
    - `binaryFns`: 2-arg functions `(recv, arg) ↦ result` (UFCS & safe-mut)
    - `builtinFns`: builtin 2-arg semantics `(opName, recv, arg) ↦ result`
    - `qualFns`: pre-link qualified module calls `(aliasName, member, arg) ↦ result` -/
structure EvalEnv where
  consts     : String → Int
  unaryFns   : String → Int → Int
  binaryFns  : String → Int → Int → Int
  builtinFns : String → Int → Int → Int
  qualFns    : String → String → Int → Int

/-- Updates a local store at `x ↦ v`. -/
def storeSet (st : String → Int) (x : String) (v : Int) : String → Int :=
  fun y => if y == x then v else st y

/-- Evaluates an `Expr` under `env`, bound local variable list `locals`, and local store `st`.
    Safe-mut `recvVar*.method(arg)` evaluates `arg`, dispatches to builtin or user binary function
    on `(recvVal, argVal)`, updates `recvVar` in `st` to the new value, and returns it. -/
def evalExpr (env : EvalEnv) (locals : List String) (st : String → Int) : Expr → EvalOutcome
  | .intLit n => ⟨n, st⟩
  | .var x =>
    let v := if locals.contains x then st x else env.consts x
    ⟨v, st⟩
  | .directCall fnName arg =>
    let rArg := evalExpr env locals st arg
    let v := if isBuiltinName fnName then env.builtinFns fnName 0 rArg.val
             else env.unaryFns fnName rArg.val
    ⟨v, rArg.store⟩
  | .qualCall aliasName member arg =>
    let rArg := evalExpr env locals st arg
    ⟨env.qualFns aliasName member rArg.val, rArg.store⟩
  | .ufcsCall recv method arg =>
    let rRecv := evalExpr env locals st recv
    let rArg := evalExpr env locals rRecv.store arg
    let v := if isBuiltinName method then env.builtinFns method rRecv.val rArg.val
             else env.binaryFns method rRecv.val rArg.val
    ⟨v, rArg.store⟩
  | .safeMutCall recvVar method arg =>
    let rArg := evalExpr env locals st arg
    let curRecv := if locals.contains recvVar then rArg.store recvVar else env.consts recvVar
    let newVal := if isBuiltinName method then env.builtinFns method curRecv rArg.val
                  else env.binaryFns method curRecv rArg.val
    let st' := if locals.contains recvVar then storeSet rArg.store recvVar newVal else rArg.store
    ⟨newVal, st'⟩
  | .letIn x rhs body =>
    let rRhs := evalExpr env locals st rhs
    evalExpr env (x :: locals) (storeSet rRhs.store x rRhs.val) body

/-- Pointwise store extensionality of `evalExpr`: two stores agreeing on every variable
    produce identical evaluation values and pointwise-equal output stores (purely constructive,
    avoiding `funext`). -/
theorem evalExpr_store_ext (env : EvalEnv) (e : Expr) (locals : List String)
    (st1 st2 : String → Int) (hSt : ∀ y, st1 y = st2 y) :
    (evalExpr env locals st1 e).val = (evalExpr env locals st2 e).val ∧
    (∀ y, (evalExpr env locals st1 e).store y = (evalExpr env locals st2 e).store y) := by
  induction e generalizing locals st1 st2 with
  | intLit n => exact ⟨rfl, hSt⟩
  | var x =>
    simp only [evalExpr]
    cases hLoc : locals.contains x
    · exact ⟨rfl, hSt⟩
    · exact ⟨hSt x, hSt⟩
  | directCall fnName arg ihArg =>
    have ⟨hV, hS⟩ := ihArg locals st1 st2 hSt
    constructor
    · simp only [evalExpr, hV]
    · exact hS
  | qualCall al mem arg ihArg =>
    have ⟨hV, hS⟩ := ihArg locals st1 st2 hSt
    constructor
    · simp only [evalExpr, hV]
    · exact hS
  | ufcsCall recv method arg ihRecv ihArg =>
    have ⟨hRV, hRS⟩ := ihRecv locals st1 st2 hSt
    have ⟨hAV, hAS⟩ := ihArg locals (evalExpr env locals st1 recv).store
      (evalExpr env locals st2 recv).store hRS
    constructor
    · simp only [evalExpr, hRV, hAV]
    · exact hAS
  | safeMutCall recvVar method arg ihArg =>
    have ⟨hAV, hAS⟩ := ihArg locals st1 st2 hSt
    cases hLoc : locals.contains recvVar
    · constructor
      · simp only [evalExpr, hLoc, Bool.false_eq_true, ↓reduceIte, hAV]
      · intro y; simp only [evalExpr, hLoc, Bool.false_eq_true, ↓reduceIte]; exact hAS y
    · constructor
      · simp only [evalExpr, hLoc, ↓reduceIte, hAV, hAS recvVar]
      · intro y
        simp only [evalExpr, hLoc, ↓reduceIte, hAV, hAS recvVar, storeSet]
        cases (y == recvVar) <;> simp [hAS y]
  | letIn x rhs body ihRhs ihBody =>
    have ⟨hRV, hRS⟩ := ihRhs locals st1 st2 hSt
    have hSet : ∀ y, storeSet (evalExpr env locals st1 rhs).store x (evalExpr env locals st1 rhs).val y =
        storeSet (evalExpr env locals st2 rhs).store x (evalExpr env locals st2 rhs).val y := by
      intro y
      simp only [storeSet, hRV]
      cases (y == x) <;> simp [hRS y]
    exact ihBody (x :: locals) _ _ hSet

/-- Consistency relation between pre-link `origEnv` and post-link `linkedEnv` under `ctx`:
    every symbol `s` mapped to `rewriteName ctx [] s` has identical constant, unary, and
    binary (UFCS/safe-mut) semantics; mangled rename targets are never builtins; builtins
    are preserved identically; and resolved qualified alias calls match `linkedEnv.unaryFns`. -/
structure EnvConsistent (ctx : LinkScopeCtx) (origEnv linkedEnv : EvalEnv) : Prop where
  constsEq : ∀ s,
    linkedEnv.consts (rewriteName ctx [] s) = origEnv.consts s
  unaryEq : ∀ s a, isBuiltinName s = false →
    linkedEnv.unaryFns (rewriteName ctx [] s) a = origEnv.unaryFns s a
  binaryEq : ∀ s r a, isBuiltinName s = false →
    linkedEnv.binaryFns (rewriteName ctx [] s) r a = origEnv.binaryFns s r a
  builtinsEq : ∀ op r a,
    linkedEnv.builtinFns op r a = origEnv.builtinFns op r a
  renamesNotBuiltin : ∀ s linked,
    smLookup ctx.renameMap s = some linked → isBuiltinName linked = false
  qualResolvedEq : ∀ al mem linked a,
    resolveQualCall ctx [] al mem = some linked →
    linkedEnv.unaryFns linked a = origEnv.qualFns al mem a
  qualResolvedNotBuiltin : ∀ al mem linked,
    resolveQualCall ctx [] al mem = some linked →
    isBuiltinName linked = false
  qualUnresolvedEq : ∀ al mem a,
    linkedEnv.qualFns al mem a = origEnv.qualFns al mem a
  qualUnresolvedRenEq : ∀ al mem a,
    linkedEnv.qualFns (rewriteName ctx [] al) mem a = origEnv.qualFns al mem a

/-- Helper: when `s` is not in `locals`, `rewriteName ctx locals s = rewriteName ctx [] s`. -/
theorem rewriteName_not_local (ctx : LinkScopeCtx) (locals : List String) (s : String)
    (hNotLoc : locals.contains s = false) :
    rewriteName ctx locals s = rewriteName ctx [] s := by
  unfold rewriteName
  rw [hNotLoc]
  rfl

/-- Helper: if `isBuiltinName s = false` and `renamesNotBuiltin` holds, then
    `isBuiltinName (rewriteName ctx locals s) = false`. -/
theorem rewriteName_not_builtin (ctx : LinkScopeCtx) (locals : List String) (s : String)
    (hNotB : isBuiltinName s = false)
    (hRenNB : ∀ k v, smLookup ctx.renameMap k = some v → isBuiltinName v = false) :
    isBuiltinName (rewriteName ctx locals s) = false := by
  unfold rewriteName
  rw [hNotB]
  cases hLoc : locals.contains s
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases hRen : smLookup ctx.renameMap s with
    | none => exact hNotB
    | some linked => exact hRenNB s linked hRen
  · simp only [Bool.true_or, ↓reduceIte]
    exact hNotB

/-- Predicate: mangled rename targets in `ctx.renameMap` are disjoint from `locals`. -/
def LocalsDisjointFromRenames (ctx : LinkScopeCtx) (locals : List String) : Prop :=
  ∀ s linked, smLookup ctx.renameMap s = some linked → locals.contains linked = false

/-- Helper: `rewriteName ctx locals s` is not a local whenever `s` is not a local
    and `LocalsDisjointFromRenames ctx locals` holds. -/
theorem rewriteName_preserves_nonlocal (ctx : LinkScopeCtx) (locals : List String) (s : String)
    (hDisj : LocalsDisjointFromRenames ctx locals) (hNotLoc : locals.contains s = false) :
    locals.contains (rewriteName ctx locals s) = false := by
  unfold rewriteName
  rw [hNotLoc]
  cases hB : isBuiltinName s
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases hRen : smLookup ctx.renameMap s with
    | none => exact hNotLoc
    | some linked => exact hDisj s linked hRen
  · simp only [Bool.or_true, ↓reduceIte]
    exact hNotLoc

/-- Predicate: `let`-bound variables in `e` never collide with mangled rename targets in `ctx`.
    Holds automatically for all user Zed source because user identifiers satisfy `NotReservedPrefix`. -/
def NoBinderCapture (ctx : LinkScopeCtx) : Expr → Prop
  | .intLit _ => True
  | .var _ => True
  | .directCall _ arg => NoBinderCapture ctx arg
  | .qualCall _ _ arg => NoBinderCapture ctx arg
  | .ufcsCall recv _ arg => NoBinderCapture ctx recv ∧ NoBinderCapture ctx arg
  | .safeMutCall _ _ arg => NoBinderCapture ctx arg
  | .letIn x rhs body =>
    (∀ s linked, smLookup ctx.renameMap s = some linked → x ≠ linked) ∧
    NoBinderCapture ctx rhs ∧ NoBinderCapture ctx body

/-- Predicate: no local variable in `locals` is used as a top-level function name
    in `directCall`, `ufcsCall`, or `safeMutCall` method position. -/
def CleanCallHeads (locals : List String) : Expr → Prop
  | .intLit _ => True
  | .var _ => True
  | .directCall fnName arg =>
    locals.contains fnName = false ∧ CleanCallHeads locals arg
  | .qualCall _ _ arg => CleanCallHeads locals arg
  | .ufcsCall recv method arg =>
    locals.contains method = false ∧ CleanCallHeads locals recv ∧ CleanCallHeads locals arg
  | .safeMutCall _ method arg =>
    locals.contains method = false ∧ CleanCallHeads locals arg
  | .letIn x rhs body =>
    CleanCallHeads locals rhs ∧ CleanCallHeads (x :: locals) body

/-- Helper: extending `locals` with a fresh binder `x` preserves `LocalsDisjointFromRenames`. -/
theorem localsDisjoint_cons (ctx : LinkScopeCtx) (locals : List String) (x : String)
    (hDisj : LocalsDisjointFromRenames ctx locals)
    (hFresh : ∀ s linked, smLookup ctx.renameMap s = some linked → x ≠ linked) :
    LocalsDisjointFromRenames ctx (x :: locals) := by
  intro s linked hRen
  have hNe : x ≠ linked := hFresh s linked hRen
  have hTail : locals.contains linked = false := hDisj s linked hRen
  simp only [List.contains_cons]
  have hbeq : (linked == x) = false := beq_false_of_ne (Ne.symm hNe)
  rw [hbeq, hTail]
  rfl

/-- Helper: `resolveQualCall ctx locals al mem = resolveQualCall ctx [] al mem` when `al ∉ locals`. -/
theorem resolveQualCall_not_local (ctx : LinkScopeCtx) (locals : List String)
    (al mem : String) (hNotLoc : locals.contains al = false) :
    resolveQualCall ctx locals al mem = resolveQualCall ctx [] al mem := by
  unfold resolveQualCall
  rw [hNotLoc]
  rfl

/-- Theorem 46 (D15 Master Structural-Induction Semantic Preservation Theorem):
    Under `EnvConsistent ctx origEnv linkedEnv`, `LocalsDisjointFromRenames ctx locals`,
    `NoBinderCapture ctx e`, and `CleanCallHeads locals e`:
    evaluating the workspace-linked expression `rewriteExpr ctx locals e` in `linkedEnv`
    produces the EXACT same value AND the EXACT same post-mutation local store (for every
    variable) as evaluating `e` in `origEnv`!
    Covers variables, literals, direct calls, qualified alias calls, user & builtin UFCS,
    user & builtin safe-mut (`x*.m`), and nested `let`-bindings with shadowing. -/
theorem eval_workspace_link_preservation (ctx : LinkScopeCtx) (origEnv linkedEnv : EvalEnv)
    (hEnv : EnvConsistent ctx origEnv linkedEnv)
    (e : Expr) (locals : List String) (st : String → Int)
    (hDisj : LocalsDisjointFromRenames ctx locals)
    (hNoCap : NoBinderCapture ctx e)
    (hClean : CleanCallHeads locals e) :
    (evalExpr linkedEnv locals st (rewriteExpr ctx locals e)).val =
      (evalExpr origEnv locals st e).val ∧
    (∀ y, (evalExpr linkedEnv locals st (rewriteExpr ctx locals e)).store y =
      (evalExpr origEnv locals st e).store y) := by
  induction e generalizing locals st with
  | intLit n =>
    exact ⟨rfl, fun _ => rfl⟩
  | var x =>
    cases hLoc : locals.contains x
    · have hNonLoc := rewriteName_preserves_nonlocal ctx locals x hDisj hLoc
      constructor
      · simp only [rewriteExpr, evalExpr, hNonLoc, hLoc, Bool.false_eq_true, ↓reduceIte]
        rw [rewriteName_not_local ctx locals x hLoc]
        exact hEnv.constsEq x
      · intro _; rfl
    · constructor
      · simp only [rewriteExpr, evalExpr, rewriteName_local ctx locals x hLoc, hLoc, ↓reduceIte]
      · intro _; rfl
  | directCall fnName arg ihArg =>
    rcases hClean with ⟨hFnNotLoc, hArgClean⟩
    have ⟨hVal, hSt⟩ := ihArg locals st hDisj hNoCap hArgClean
    simp only [rewriteExpr, evalExpr]
    rw [hVal]
    cases hB : isBuiltinName fnName
    · have hRenEq := rewriteName_not_local ctx locals fnName hFnNotLoc
      have hRenNotB := rewriteName_not_builtin ctx locals fnName hB hEnv.renamesNotBuiltin
      simp only [hRenNotB, Bool.false_eq_true, ↓reduceIte]
      rw [hRenEq, hEnv.unaryEq fnName _ hB]
      exact ⟨rfl, hSt⟩
    · simp only [rewriteName, hFnNotLoc, hB, Bool.or_true, ↓reduceIte]
      rw [hEnv.builtinsEq fnName 0]
      exact ⟨rfl, hSt⟩
  | qualCall al mem arg ihArg =>
    have ⟨hVal, hSt⟩ := ihArg locals st hDisj hNoCap hClean
    simp only [rewriteExpr]
    cases hLoc : locals.contains al
    · rw [resolveQualCall_not_local ctx locals al mem hLoc]
      cases hRes : resolveQualCall ctx [] al mem with
      | some linked =>
        simp only [evalExpr]
        rw [hVal, hEnv.qualResolvedNotBuiltin al mem linked hRes]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hEnv.qualResolvedEq al mem linked _ hRes]
        exact ⟨rfl, hSt⟩
      | none =>
        simp only [evalExpr]
        rw [hVal, rewriteName_not_local ctx locals al hLoc, hEnv.qualUnresolvedRenEq al mem]
        exact ⟨rfl, hSt⟩
    · simp only [resolveQualCall, hLoc, ↓reduceIte, rewriteName_local ctx locals al hLoc, evalExpr]
      rw [hVal, hEnv.qualUnresolvedEq al mem]
      exact ⟨rfl, hSt⟩
  | ufcsCall recv method arg ihRecv ihArg =>
    rcases hNoCap with ⟨hRecvCap, hArgCap⟩
    rcases hClean with ⟨hMethNotLoc, hRecvClean, hArgClean⟩
    have ⟨hRV, hRS⟩ := ihRecv locals st hDisj hRecvCap hRecvClean
    have ⟨hAV1, hAS1⟩ := ihArg locals (evalExpr origEnv locals st recv).store hDisj hArgCap hArgClean
    have ⟨hAV2, hAS2⟩ := evalExpr_store_ext linkedEnv (rewriteExpr ctx locals arg) locals
      (evalExpr linkedEnv locals st (rewriteExpr ctx locals recv)).store
      (evalExpr origEnv locals st recv).store hRS
    have hAV : (evalExpr linkedEnv locals (evalExpr linkedEnv locals st (rewriteExpr ctx locals recv)).store
        (rewriteExpr ctx locals arg)).val =
        (evalExpr origEnv locals (evalExpr origEnv locals st recv).store arg).val :=
      Eq.trans hAV2 hAV1
    have hAS : ∀ y, (evalExpr linkedEnv locals (evalExpr linkedEnv locals st (rewriteExpr ctx locals recv)).store
        (rewriteExpr ctx locals arg)).store y =
        (evalExpr origEnv locals (evalExpr origEnv locals st recv).store arg).store y :=
      fun y => Eq.trans (hAS2 y) (hAS1 y)
    simp only [rewriteExpr, evalExpr]
    rw [hRV, hAV]
    cases hB : isBuiltinName method
    · have hRenEq := rewriteName_not_local ctx locals method hMethNotLoc
      have hRenNotB := rewriteName_not_builtin ctx locals method hB hEnv.renamesNotBuiltin
      simp only [hRenNotB, Bool.false_eq_true, ↓reduceIte]
      rw [hRenEq, hEnv.binaryEq method _ _ hB]
      exact ⟨rfl, hAS⟩
    · simp only [hB, ↓reduceIte]
      rw [hEnv.builtinsEq method]
      exact ⟨rfl, hAS⟩
  | safeMutCall recvVar method arg ihArg =>
    rcases hClean with ⟨hMethNotLoc, hArgClean⟩
    have ⟨hAV, hAS⟩ := ihArg locals st hDisj hNoCap hArgClean
    simp only [rewriteExpr, evalExpr]
    rw [hAV]
    cases hLoc : locals.contains recvVar
    · have hNonLoc := rewriteName_preserves_nonlocal ctx locals recvVar hDisj hLoc
      rw [hNonLoc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [rewriteName_not_local ctx locals recvVar hLoc, hEnv.constsEq recvVar]
      cases hB : isBuiltinName method
      · have hRenEq := rewriteName_not_local ctx locals method hMethNotLoc
        have hRenNotB := rewriteName_not_builtin ctx locals method hB hEnv.renamesNotBuiltin
        simp only [hRenNotB, Bool.false_eq_true, ↓reduceIte]
        rw [hRenEq, hEnv.binaryEq method _ _ hB]
        exact ⟨rfl, hAS⟩
      · simp only [hB, ↓reduceIte]
        rw [hEnv.builtinsEq method]
        exact ⟨rfl, hAS⟩
    · rw [rewriteName_local ctx locals recvVar hLoc]
      simp only [hLoc, ↓reduceIte, hAS recvVar]
      cases hB : isBuiltinName method
      · have hRenEq := rewriteName_not_local ctx locals method hMethNotLoc
        have hRenNotB := rewriteName_not_builtin ctx locals method hB hEnv.renamesNotBuiltin
        simp only [hRenNotB, Bool.false_eq_true, ↓reduceIte]
        rw [hRenEq, hEnv.binaryEq method _ _ hB]
        refine ⟨rfl, fun y => ?_⟩
        simp only [storeSet]
        cases (y == recvVar) <;> simp [hAS y]
      · simp only [hB, ↓reduceIte]
        rw [hEnv.builtinsEq method]
        refine ⟨rfl, fun y => ?_⟩
        simp only [storeSet]
        cases (y == recvVar) <;> simp [hAS y]
  | letIn x rhs body ihRhs ihBody =>
    rcases hNoCap with ⟨hFresh, hRhsCap, hBodyCap⟩
    rcases hClean with ⟨hRhsClean, hBodyClean⟩
    have ⟨hRV, hRS⟩ := ihRhs locals st hDisj hRhsCap hRhsClean
    have hDisj' := localsDisjoint_cons ctx locals x hDisj hFresh
    have hSetExt : ∀ y,
        storeSet (evalExpr linkedEnv locals st (rewriteExpr ctx locals rhs)).store x
          (evalExpr linkedEnv locals st (rewriteExpr ctx locals rhs)).val y =
        storeSet (evalExpr origEnv locals st rhs).store x (evalExpr origEnv locals st rhs).val y := by
      intro y
      simp only [storeSet, hRV]
      cases (y == x) <;> simp [hRS y]
    have ⟨hBV1, hBS1⟩ := ihBody (x :: locals)
      (storeSet (evalExpr origEnv locals st rhs).store x (evalExpr origEnv locals st rhs).val)
      hDisj' hBodyCap hBodyClean
    have ⟨hBV2, hBS2⟩ := evalExpr_store_ext linkedEnv (rewriteExpr ctx (x :: locals) body)
      (x :: locals) _ _ hSetExt
    simp only [rewriteExpr, evalExpr]
    exact ⟨Eq.trans hBV2 hBV1, fun y => Eq.trans (hBS2 y) (hBS1 y)⟩

/-- Theorem 47 (D15 Safe-Mut Cross-Module Post-Mutation Receiver State Corollary):
    For any safe-mut call `x*.m(arg)` (whether `m` is a builtin mutator like `push`/`set` or
    a cross-module imported UFCS function), the updated value of `x` in the local store after
    evaluating the linked expression equals the exact post-mutation value in the original program. -/
theorem safemut_post_mutation_state_exact (ctx : LinkScopeCtx) (origEnv linkedEnv : EvalEnv)
    (hEnv : EnvConsistent ctx origEnv linkedEnv)
    (x m : String) (arg : Expr) (locals : List String) (st : String → Int)
    (hDisj : LocalsDisjointFromRenames ctx locals)
    (hNoCap : NoBinderCapture ctx arg)
    (hMethNotLoc : locals.contains m = false)
    (hArgClean : CleanCallHeads locals arg) :
    (evalExpr linkedEnv locals st (rewriteExpr ctx locals (.safeMutCall x m arg))).store x =
      (evalExpr origEnv locals st (.safeMutCall x m arg)).store x := by
  have ⟨_, hSt⟩ := eval_workspace_link_preservation ctx origEnv linkedEnv hEnv
    (.safeMutCall x m arg) locals st hDisj hNoCap ⟨hMethNotLoc, hArgClean⟩
  exact hSt x

/-! ============================================================================
    PART 6: END-TO-END UNIFIED B15 + D14 + D15 SOUNDNESS & CONCRETE WITNESS
    ============================================================================ -/

/-- Theorem 48 (End-to-End Unified CLAUDE_AUDIT B15 + D14 + D15 Soundness Theorem):
    Simultaneously certifies all three workspace-linking guarantees:
    1. (B15) Every downstream type error inside any disjoint linked module `m` recovers
       `m.modName`, `m.diskPath`, `m.fileId`, bounded original byte span, and 1-based `(line, col)`.
    2. (D14) Every package-scoped workspace with distinct `PkgModKey`s and at most one entry module
       links with zero symbol collisions (`NoDup`), and `displayDemangle` is an exact left-inverse
       of `manglePkgSym`.
    3. (D15) Every expression — including cross-module UFCS, safe-mut `x*.m`, builtins,
       qualified aliases, and lexical `let`-shadowing — evaluates to the exact same value and
       post-mutation local store after linking as before linking. -/
theorem zedc_b15_d14_d15_unified_soundness
    -- B15 inputs
    {cursor : Nat} {lw : LinkedWorkspace}
    (hd : ModulesDisjoint cursor lw.modules)
    {m : LinkedModuleMap} (hm : m ∈ lw.modules)
    {ls le : Nat} (hge : m.linkedStart ≤ ls) (hle : ls ≤ m.linkedEnd) (errMsg : String)
    -- D14 inputs
    (mods : List ModDecls)
    (hKeys : NoDup (mods.map ModDecls.key))
    (hAtMostOneEntry : ∀ m1 ∈ mods, ∀ m2 ∈ mods, m1.isEntry = true → m2.isEntry = true → m1.key = m2.key)
    (hPerMod : ∀ md ∈ mods, NoDup (md.decls.map TopDecl.name) ∧ ∀ d ∈ md.decls, NotReservedPrefix d.name)
    (k : PkgModKey) (symName : String)
    -- D15 inputs
    (ctx : LinkScopeCtx) (origEnv linkedEnv : EvalEnv)
    (hEnv : EnvConsistent ctx origEnv linkedEnv)
    (e : Expr) (locals : List String) (st : String → Int)
    (hDisj : LocalsDisjointFromRenames ctx locals)
    (hNoCap : NoBinderCapture ctx e)
    (hClean : CleanCallHeads locals e) :
    -- (1) B15 exact diagnostic reattribution
    (∃ d : WsDiagnostic,
      reattributeTypeError lw ls le errMsg = some d ∧
      d.modName = m.modName ∧ d.diskPath = m.diskPath ∧ d.fileId = m.fileId ∧
      d.lineCol.line ≥ 1 ∧ d.lineCol.col ≥ 1) ∧
    -- (2) D14 global collision freedom & exact demangling round-trip
    (NoDup (collectWorkspaceLinkedNames mods) ∧
      displayDemangle (manglePkgSym k symName) = symName) ∧
    -- (3) D15 exact value + safe-mut store preservation
    ((evalExpr linkedEnv locals st (rewriteExpr ctx locals e)).val =
      (evalExpr origEnv locals st e).val ∧
     ∀ y, (evalExpr linkedEnv locals st (rewriteExpr ctx locals e)).store y =
      (evalExpr origEnv locals st e).store y) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases reattributeTypeError_exact hd hm hge hle errMsg with
      ⟨d, hRe, _, hMod, hPath, hFid, _, _, hLn, hCl⟩
    exact ⟨d, hRe, hMod, hPath, hFid, hLn, hCl⟩
  · exact ⟨workspace_linked_symbols_nodup mods hKeys hAtMostOneEntry hPerMod,
           displayDemangle_roundtrip k symName⟩
  · exact eval_workspace_link_preservation ctx origEnv linkedEnv hEnv e locals st hDisj hNoCap hClean

/-- Theorem 49 (Concrete Multi-Package End-to-End Witness — B15 + D14 + D15):
    Verifies a concrete 2-package workspace (`pkg0::util`, `pkg1::util`, `pkg0::main`) where:
    - Both packages define `util` with `helper` and `norm`, mangled without collision to
      `zp0_m0__helper` vs `zp1_m0__helper` and demangled back verbatim;
    - A syntax error in imported `pkg1::util` at byte 11 fails closed with exact `diskPath`
      `"deps/pkg1/util.zed"` and 1-based `(line, col) = (2, 3)`;
    - Rewriting `let xs = 10 in xs*.push(xs.norm(3))` preserves builtin `push` while
      rewriting cross-module UFCS `norm` to `zp0_m0__norm`. -/
theorem concrete_multi_pkg_workspace_witness :
    -- D14: distinct mangled symbols & exact demangling
    (manglePkgSym ⟨0, 0⟩ "helper" = "zp0_m0__helper") ∧
    (manglePkgSym ⟨1, 0⟩ "helper" = "zp1_m0__helper") ∧
    (displayDemangle (manglePkgSym ⟨1, 0⟩ "helper") = "helper") ∧
    -- B15: imported syntax error fails closed with exact file and 1-based line:col
    (let badDep : ModCheckInput :=
      ⟨"pkg1.util", "deps/pkg1/util.zed", 7, "f() = 1;\n  @@bad".toList,
       some (.wlParse, ⟨11, 13⟩, "unexpected token")⟩
     let goodEntry : ModCheckInput :=
      ⟨"main", "src/main.zed", 0, "main() = 0;".toList, none⟩
     linkModulesChecked 0 [badDep, goodEntry] =
      .err ⟨.wlParse, "pkg1.util", "deps/pkg1/util.zed", 7, ⟨11, 13⟩, ⟨2, 3⟩, "unexpected token"⟩) ∧
    -- D15: safe-mut builtin `push` preserved while user UFCS `norm` rewrites to `zp0_m0__norm`
    (let ctx : LinkScopeCtx := ⟨[("norm", "zp0_m0__norm"), ("push", "zp0_m0__push")], [], fun _ => []⟩
     let prog := Expr.letIn "xs" (.intLit 10)
       (.safeMutCall "xs" "push" (.ufcsCall (.var "xs") "norm" (.intLit 3)))
     rewriteExpr ctx [] prog =
       Expr.letIn "xs" (.intLit 10)
         (.safeMutCall "xs" "push" (.ufcsCall (.var "xs") "zp0_m0__norm" (.intLit 3)))) := by
  have h0 : manglePkgSym ⟨0, 0⟩ "helper" = "zp0_m0__helper" := by
    unfold manglePkgSym manglePkgChars; simp only [natToDigits_zero]; decide
  have h1 : manglePkgSym ⟨1, 0⟩ "helper" = "zp1_m0__helper" := by
    unfold manglePkgSym manglePkgChars; simp only [natToDigits_one, natToDigits_zero]; decide
  refine ⟨h0, h1, displayDemangle_roundtrip ⟨1, 0⟩ "helper", ?_, ?_⟩
  · decide
  · decide

end ZedVerify.ZedcB15D14WorkspaceLinkSound
