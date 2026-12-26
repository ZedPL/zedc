/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Multi-File `zedc fmt --check` Conjunction Soundness
  (Any Parse Error, IO Error, or Formatting Diff in File `k` Forces Non-Zero Exit, CLAUDE_AUDIT D19)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FmtCheckMultiFileFailClosedSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/cli_test_discover.zed
        (`FmtFileResult`, `FmtBatchOutcome`, `parse_fmt_multi_args`, `aggregate_fmt_results`)
    - zed/selfhost/stage1_driver/cli_driver_core.zed
        (`FmtOpts`, `fmt_input_paths`)
    - zed/selfhost/stage1_driver/cli_workspace_run.zed
        (`run_fmt_sources_batch`)
    - zed/selfhost/stage1_driver/main.zed
        (`run_fmt_opts`)
    - zed/selfhost/stage1_driver/tests/audit_claude_d19_cli_fmt_test_strip_rtg_tests.zed
        (`test_fix1_variadic_fmt_all_files`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Primitive Domains, File Environment, & `FmtFileResult` / `FmtBatchOutcome` Types
    Part 2 — Variadic CLI Argument Parsing (`parseFmtMultiArgs`) & Path Extraction (`fmtInputPaths`)
    Part 3 — Per-File Evaluation (`evalFmtFile`) & Non-Short-Circuiting Batch Aggregation
    Part 4 — Loop Invariants, Monotonicity, Diagnostic Completeness, & Per-File Classification
    Part 5 — Main Conjunction Soundness Theorems, Compositionality, Permutation Invariance,
             Idempotent Format-Then-Check Preservation, & Master Soundness Theorem
    Part 6 — Negative-Control Counterexample & Refutation Theorems (4 concrete refutations)
    Part 7 — `#print axioms` Kernel Trust Verification
-/

namespace ZedVerify.FmtCheckMultiFileFailClosedSound

-- ============================================================================
-- Part 1: Primitive Domains, File Environment, & Core IR/Outcome Types
-- ============================================================================

abbrev FilePath := String
abbrev SourceText := String
abbrev DiagMsg := String

/-- Result of reading a source file from disk or an in-memory workspace map. -/
inductive SourceOutcome where
  | ok (src : SourceText)
  | ioErr (msg : DiagMsg)
  deriving DecidableEq, Repr

/-- Result of running canonical formatting (`format_source_canon`) on a source string. -/
inductive FormatCanonResult where
  | formatted (canon : SourceText)
  | parseErr (diag : DiagMsg)
  deriving DecidableEq, Repr

/-- Abstract environment capturing file reads and canonical formatting. -/
structure FileEnv where
  read : FilePath → SourceOutcome
  formatCanon : SourceText → FormatCanonResult

/-- Per-file outcome of formatting or checking one file in a variadic `fmt` invocation
    (mirrors `FmtFileResult` in `cli_test_discover.zed`). -/
inductive FmtFileResult where
  | clean
  | formatted (text : SourceText)
  | drift
  | fileErr (msg : DiagMsg)
  deriving DecidableEq, Repr

/-- Outcome of variadic `fmt` / `fmt --check` batch aggregation before CLI exit dispatch
    (mirrors `FmtBatchOutcome` in `cli_test_discover.zed`). -/
inductive FmtBatchOutcome where
  | ok (stdout : String)
  | fail (code : Nat) (stderr : String)
  deriving DecidableEq, Repr

/-- Process exit code extracted from `FmtBatchOutcome`. -/
def exitCode : FmtBatchOutcome → Nat
  | .ok _ => 0
  | .fail code _ => code

/-- Boolean predicate identifying whether a per-file outcome is a failure (`drift` or `fileErr`). -/
def isFailureResult : FmtFileResult → Bool
  | .clean => false
  | .formatted _ => false
  | .drift => true
  | .fileErr _ => true

/-- Per-file semantic predicates under a `FileEnv`. -/
def FileClean (env : FileEnv) (p : FilePath) : Prop :=
  ∃ src : SourceText, env.read p = .ok src ∧ env.formatCanon src = .formatted src

def FileHasDiff (env : FileEnv) (p : FilePath) : Prop :=
  ∃ src canon : SourceText,
    env.read p = .ok src ∧ env.formatCanon src = .formatted canon ∧ canon ≠ src

def FileHasParseErr (env : FileEnv) (p : FilePath) : Prop :=
  ∃ src : SourceText, ∃ diag : DiagMsg,
    env.read p = .ok src ∧ env.formatCanon src = .parseErr diag

def FileHasIoErr (env : FileEnv) (p : FilePath) : Prop :=
  ∃ msg : DiagMsg, env.read p = .ioErr msg

/-- A file is faulty under `fmt --check` iff it has an IO error, parse error, or formatting diff. -/
def FileFaulty (env : FileEnv) (p : FilePath) : Prop :=
  FileHasIoErr env p ∨ FileHasParseErr env p ∨ FileHasDiff env p

theorem fileClean_not_faulty (env : FileEnv) (p : FilePath)
    (hClean : FileClean env p) : ¬ FileFaulty env p := by
  rcases hClean with ⟨src, hRead, hFmt⟩
  intro hFault
  rcases hFault with ⟨msg, hIo⟩ | ⟨s, d, hR, hP⟩ | ⟨s, c, hR, hF, hNe⟩
  · rw [hRead] at hIo; cases hIo
  · rw [hRead] at hR; cases hR; rw [hFmt] at hP; cases hP
  · rw [hRead] at hR; cases hR; rw [hFmt] at hF; cases hF; exact hNe rfl

theorem fileClean_or_faulty (env : FileEnv) (p : FilePath) :
    FileClean env p ∨ FileFaulty env p := by
  cases hRead : env.read p with
  | ioErr msg =>
    exact Or.inr (Or.inl ⟨msg, hRead⟩)
  | ok src =>
    cases hFmt : env.formatCanon src with
    | parseErr diag =>
      exact Or.inr (Or.inr (Or.inl ⟨src, diag, hRead, hFmt⟩))
    | formatted canon =>
      by_cases hEq : canon = src
      · subst hEq
        exact Or.inl ⟨canon, hRead, hFmt⟩
      · exact Or.inr (Or.inr (Or.inr ⟨src, canon, hRead, hFmt, hEq⟩))

-- ============================================================================
-- Part 2: Variadic CLI Argument Parsing & Path Extraction (ZED-018 / D19)
-- ============================================================================

/-- Classified CLI argument token after `stage1 fmt`. -/
inductive FmtArgToken where
  | flagCheck
  | flagDotAssign
  | unknownFlag (flag : String)
  | path (p : FilePath)
  deriving DecidableEq, Repr

/-- Parsed variadic `fmt` options (mirrors `FmtOpts` in `cli_driver_core.zed`). -/
structure FmtOpts where
  inPath : FilePath
  inPaths : List FilePath
  checkOnly : Bool
  deriving DecidableEq, Repr

/-- Result of parsing variadic `fmt` arguments. -/
inductive ParseFmtArgsResult where
  | ok (opts : FmtOpts)
  | usageErr (msg : DiagMsg)
  deriving DecidableEq, Repr

/-- Internal accumulator for `parseFmtMultiArgs` loop. -/
private structure ParseFmtState where
  pathsRev : List FilePath
  chk : Bool
  err : Option DiagMsg
  deriving DecidableEq, Repr

private def parseFmtLoop : List FmtArgToken → ParseFmtState → ParseFmtState
  | [], st => st
  | tok :: rest, st =>
    match st.err with
    | some _ => st
    | none =>
      match tok with
      | .flagCheck =>
        parseFmtLoop rest { st with chk := true }
      | .flagDotAssign =>
        parseFmtLoop rest st
      | .unknownFlag flag =>
        { st with err := some ("unknown fmt flag: " ++ flag) }
      | .path p =>
        parseFmtLoop rest { st with pathsRev := p :: st.pathsRev }

/-- Parses variadic `fmt [--check] [--dot-assign] <FILE>...` into `FmtOpts`
    (mirrors `parse_fmt_multi_args` in `cli_test_discover.zed`). -/
def parseFmtMultiArgs (toks : List FmtArgToken) : ParseFmtArgsResult :=
  let st := parseFmtLoop toks { pathsRev := [], chk := false, err := none }
  match st.err with
  | some msg => .usageErr msg
  | none =>
    let paths := st.pathsRev.reverse
    match paths with
    | [] => .usageErr "usage: stage1 fmt [--check] <in.zed> [more.zed...]"
    | first :: _ => .ok { inPath := first, inPaths := paths, checkOnly := st.chk }

/-- Extracts all input paths from `FmtOpts` (mirrors `fmt_input_paths` in `cli_driver_core.zed`). -/
def fmtInputPaths (opts : FmtOpts) : List FilePath :=
  if opts.inPaths.length > 0 then
    opts.inPaths
  else if opts.inPath != "" then
    [opts.inPath]
  else
    []

/-- Pure specification of path tokens extracted in order. -/
def extractPaths : List FmtArgToken → List FilePath
  | [] => []
  | .path p :: rest => p :: extractPaths rest
  | _ :: rest => extractPaths rest

/-- Pure predicate: token list contains no unknown flag. -/
def NoUnknownFlags (toks : List FmtArgToken) : Prop :=
  ∀ f : String, FmtArgToken.unknownFlag f ∉ toks

private theorem parseFmtLoop_noUnknown (toks : List FmtArgToken) (st : ParseFmtState)
    (hNone : st.err = none) (hNoUnk : NoUnknownFlags toks) :
    let res := parseFmtLoop toks st
    res.err = none ∧
    res.pathsRev.reverse = st.pathsRev.reverse ++ extractPaths toks ∧
    (res.chk = true ↔ st.chk = true ∨ FmtArgToken.flagCheck ∈ toks) := by
  induction toks generalizing st with
  | nil =>
    simp [parseFmtLoop, extractPaths, hNone]
  | cons tok rest ih =>
    have hNoUnkRest : NoUnknownFlags rest := by
      intro f hMem
      exact hNoUnk f (List.mem_cons_of_mem tok hMem)
    cases tok with
    | flagCheck =>
      simp only [parseFmtLoop, hNone, extractPaths]
      have hSub := ih { pathsRev := st.pathsRev, chk := true, err := none } rfl hNoUnkRest
      rcases hSub with ⟨hErr, hPaths, hChk⟩
      refine ⟨hErr, hPaths, ?_⟩
      constructor
      · intro _; exact Or.inr List.mem_cons_self
      · intro _; exact hChk.mpr (Or.inl rfl)
    | flagDotAssign =>
      simp only [parseFmtLoop, hNone, extractPaths]
      have hSub := ih st hNone hNoUnkRest
      rcases hSub with ⟨hErr, hPaths, hChk⟩
      refine ⟨hErr, hPaths, ?_⟩
      constructor
      · intro hRes
        rcases hChk.mp hRes with hSt | hInRest
        · exact Or.inl hSt
        · exact Or.inr (List.mem_cons_of_mem _ hInRest)
      · intro hOr
        rcases hOr with hSt | hInCons
        · exact hChk.mpr (Or.inl hSt)
        · cases hInCons with
          | tail _ hInRest => exact hChk.mpr (Or.inr hInRest)
    | unknownFlag flag =>
      exfalso
      exact hNoUnk flag List.mem_cons_self
    | path p =>
      simp only [parseFmtLoop, hNone, extractPaths]
      have hSub := ih { pathsRev := p :: st.pathsRev, chk := st.chk, err := none } rfl hNoUnkRest
      rcases hSub with ⟨hErr, hPaths, hChk⟩
      refine ⟨hErr, ?_, ?_⟩
      · simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hPaths
        exact hPaths
      · constructor
        · intro hRes
          rcases hChk.mp hRes with hSt | hInRest
          · exact Or.inl hSt
          · exact Or.inr (List.mem_cons_of_mem _ hInRest)
        · intro hOr
          rcases hOr with hSt | hInCons
          · exact hChk.mpr (Or.inl hSt)
          · cases hInCons with
            | tail _ hInRest => exact hChk.mpr (Or.inr hInRest)

/-- If an unknown flag appears anywhere in `toks`, `parseFmtLoop` terminates with `err ≠ none`. -/
private theorem parseFmtLoop_unknown_err (toks : List FmtArgToken) (st : ParseFmtState)
    (hHas : ∃ f : String, FmtArgToken.unknownFlag f ∈ toks) :
    (parseFmtLoop toks st).err ≠ none := by
  induction toks generalizing st with
  | nil =>
    rcases hHas with ⟨_, hMem⟩
    cases hMem
  | cons tok rest ih =>
    cases hErr : st.err with
    | some msg =>
      simp [parseFmtLoop, hErr]
    | none =>
      cases tok with
      | unknownFlag f =>
        simp [parseFmtLoop, hErr]
      | flagCheck =>
        simp only [parseFmtLoop, hErr]
        apply ih
        rcases hHas with ⟨f, hMem⟩
        cases hMem with
        | tail _ hRest => exact ⟨f, hRest⟩
      | flagDotAssign =>
        simp only [parseFmtLoop, hErr]
        apply ih
        rcases hHas with ⟨f, hMem⟩
        cases hMem with
        | tail _ hRest => exact ⟨f, hRest⟩
      | path p =>
        simp only [parseFmtLoop, hErr]
        apply ih
        rcases hHas with ⟨f, hMem⟩
        cases hMem with
        | tail _ hRest => exact ⟨f, hRest⟩

/-- Variadic CLI parser preserves all path arguments in exact order and sets `checkOnly`. -/
theorem parseFmtMultiArgs_valid_exact (toks : List FmtArgToken)
    (hNoUnk : NoUnknownFlags toks)
    (hNonEmpty : extractPaths toks ≠ []) :
    ∃ opts : FmtOpts,
      parseFmtMultiArgs toks = .ok opts ∧
      fmtInputPaths opts = extractPaths toks ∧
      (opts.checkOnly = true ↔ FmtArgToken.flagCheck ∈ toks) := by
  unfold parseFmtMultiArgs
  dsimp only
  have hLoop := parseFmtLoop_noUnknown toks { pathsRev := [], chk := false, err := none } rfl hNoUnk
  dsimp only at hLoop
  rcases hLoop with ⟨hErr, hPaths, hChk⟩
  rw [List.reverse_nil, List.nil_append] at hPaths
  rw [hErr]
  cases hRev : (parseFmtLoop toks { pathsRev := [], chk := false, err := none }).pathsRev.reverse with
  | nil =>
    rw [hRev] at hPaths
    exact absurd hPaths.symm hNonEmpty
  | cons first rest =>
    refine ⟨{ inPath := first, inPaths := first :: rest, checkOnly := _ }, rfl, ?_, ?_⟩
    · simp only [fmtInputPaths, List.length_cons]
      have hGt : rest.length + 1 > 0 := Nat.succ_pos _
      simp [hGt, ← hRev, hPaths]
    · simp only [hChk, Bool.false_eq_true, false_or]

/-- Fail-closed: any unknown flag forces `parseFmtMultiArgs` to return `.usageErr`. -/
theorem parseFmtMultiArgs_unknown_flag_fail_closed (toks : List FmtArgToken) (f : String)
    (hMem : FmtArgToken.unknownFlag f ∈ toks) :
    ∃ msg : DiagMsg, parseFmtMultiArgs toks = .usageErr msg := by
  unfold parseFmtMultiArgs
  dsimp only
  have hNe := parseFmtLoop_unknown_err toks { pathsRev := [], chk := false, err := none } ⟨f, hMem⟩
  cases hErr : (parseFmtLoop toks { pathsRev := [], chk := false, err := none }).err with
  | none => exact absurd hErr hNe
  | some msg => exact ⟨msg, rfl⟩

/-- Fail-closed: zero input paths forces `parseFmtMultiArgs` to return `.usageErr`. -/
theorem parseFmtMultiArgs_empty_paths_fail_closed (toks : List FmtArgToken)
    (hEmpty : extractPaths toks = []) :
    ∃ msg : DiagMsg, parseFmtMultiArgs toks = .usageErr msg := by
  unfold parseFmtMultiArgs
  dsimp only
  cases hErr : (parseFmtLoop toks { pathsRev := [], chk := false, err := none }).err with
  | some msg => exact ⟨msg, rfl⟩
  | none =>
    by_cases hNoUnk : NoUnknownFlags toks
    · have hLoop := parseFmtLoop_noUnknown toks { pathsRev := [], chk := false, err := none } rfl hNoUnk
      dsimp only at hLoop
      rcases hLoop with ⟨_, hPaths, _⟩
      rw [List.reverse_nil, List.nil_append, hEmpty] at hPaths
      rw [hPaths]
      exact ⟨"usage: stage1 fmt [--check] <in.zed> [more.zed...]", rfl⟩
    · exfalso
      have hHas : ∃ f : String, FmtArgToken.unknownFlag f ∈ toks := by
        unfold NoUnknownFlags at hNoUnk
        exact Classical.byContradiction fun hNot =>
          hNoUnk (fun f hf => hNot ⟨f, hf⟩)
      exact parseFmtLoop_unknown_err toks { pathsRev := [], chk := false, err := none } hHas hErr

-- ============================================================================
-- Part 3: Per-File Evaluation & Non-Short-Circuiting Batch Aggregation
-- ============================================================================

/-- Evaluates a single file path under `fmt` or `fmt --check`
    (mirrors `main.zed:190-198` and `cli_workspace_run.zed:138-146`). -/
def evalFmtFile (env : FileEnv) (checkOnly : Bool) (p : FilePath) : FmtFileResult :=
  match env.read p with
  | .ioErr msg => .fileErr msg
  | .ok src =>
    match env.formatCanon src with
    | .parseErr diag => .fileErr diag
    | .formatted canon =>
      if !checkOnly then
        .formatted canon
      else if canon == src then
        .clean
      else
        .drift

/-- Evaluates every path in `paths` in order without short-circuiting. -/
def evalFmtBatch (env : FileEnv) (checkOnly : Bool) (paths : List FilePath) :
    List (FilePath × FmtFileResult) :=
  paths.map fun p => (p, evalFmtFile env checkOnly p)

/-- Joins lines with `"\n"` and a trailing newline, matching `st.errs.concat("\n") ++ "\n"`. -/
def joinLines : List String → String
  | [] => ""
  | [x] => x ++ "\n"
  | x :: xs => x ++ "\n" ++ joinLines xs

/-- Concatenates formatted output chunks, matching `st.fmt_chunks.concat("")`. -/
def concatChunks : List String → String
  | [] => ""
  | x :: xs => x ++ concatChunks xs

/-- Aggregation loop state mirroring `aggregate_fmt_results` in `cli_test_discover.zed:181-201`,
    augmented with exact `failedPaths` and `cleanPaths` audit projections. -/
structure FmtAggState where
  okLines : List String
  fmtChunks : List String
  errs : List String
  failedPaths : List FilePath
  cleanPaths : List FilePath
  deriving DecidableEq, Repr

def emptyAggState : FmtAggState :=
  { okLines := [], fmtChunks := [], errs := [], failedPaths := [], cleanPaths := [] }

/-- One iteration of the `aggregate_fmt_results` loop. -/
def stepAgg (st : FmtAggState) (entry : FilePath × FmtFileResult) : FmtAggState :=
  let (path, res) := entry
  match res with
  | .clean =>
    { st with
      okLines := st.okLines ++ ["ok: formatted cleanly: " ++ path]
      cleanPaths := st.cleanPaths ++ [path] }
  | .formatted text =>
    { st with fmtChunks := st.fmtChunks ++ [text] }
  | .drift =>
    { st with
      errs := st.errs ++ ["error: format drift in " ++ path]
      failedPaths := st.failedPaths ++ [path] }
  | .fileErr msg =>
    { st with
      errs := st.errs ++ ["error: " ++ path ++ ": " ++ msg]
      failedPaths := st.failedPaths ++ [path] }

/-- Full non-short-circuiting loop over all `(path, FmtFileResult)` entries in order. -/
def runAggLoop : List (FilePath × FmtFileResult) → FmtAggState → FmtAggState
  | [], st => st
  | entry :: rest, st => runAggLoop rest (stepAgg st entry)

/-- Pure batch outcome aggregation (mirrors `aggregate_fmt_results` in `cli_test_discover.zed:180-205`). -/
def aggregateFmtResults (checkOnly : Bool) (results : List (FilePath × FmtFileResult)) :
    FmtBatchOutcome :=
  let st := runAggLoop results emptyAggState
  if st.errs.length > 0 then
    .fail 1 (joinLines st.errs)
  else if checkOnly then
    .ok (joinLines st.okLines)
  else
    .ok (concatChunks st.fmtChunks)

/-- Multi-file `zedc fmt --check` runner over a list of file paths. -/
def runFmtCheckMultiFile (env : FileEnv) (paths : List FilePath) : FmtBatchOutcome :=
  aggregateFmtResults true (evalFmtBatch env true paths)

/-- End-to-end CLI `zedc fmt ...` runner from raw classified tokens to `FmtBatchOutcome`. -/
def runFmtCliEndToEnd (env : FileEnv) (toks : List FmtArgToken) : FmtBatchOutcome :=
  match parseFmtMultiArgs toks with
  | .usageErr msg => .fail 2 msg
  | .ok opts =>
    let paths := fmtInputPaths opts
    aggregateFmtResults opts.checkOnly (evalFmtBatch env opts.checkOnly paths)

-- ============================================================================
-- Part 4: Loop Invariants, Monotonicity, & Per-File Classification Lemmas
-- ============================================================================

/-- Decomposition lemma: `runAggLoop` appends errors/failedPaths/cleanPaths monotonically. -/
theorem runAggLoop_state_append (rs : List (FilePath × FmtFileResult)) (st : FmtAggState) :
    (runAggLoop rs st).errs = st.errs ++ (runAggLoop rs emptyAggState).errs ∧
    (runAggLoop rs st).failedPaths = st.failedPaths ++ (runAggLoop rs emptyAggState).failedPaths ∧
    (runAggLoop rs st).cleanPaths = st.cleanPaths ++ (runAggLoop rs emptyAggState).cleanPaths := by
  induction rs generalizing st with
  | nil =>
    simp [runAggLoop, emptyAggState]
  | cons entry rest ih =>
    rcases entry with ⟨p, r⟩
    cases r with
    | clean =>
      simp only [runAggLoop, stepAgg, emptyAggState, List.nil_append]
      have h1 := ih { st with okLines := st.okLines ++ ["ok: formatted cleanly: " ++ p],
                              cleanPaths := st.cleanPaths ++ [p] }
      have h2 := ih { okLines := ["ok: formatted cleanly: " ++ p],
                      fmtChunks := [], errs := [], failedPaths := [], cleanPaths := [p] }
      rcases h1 with ⟨h1e, h1f, h1c⟩
      rcases h2 with ⟨h2e, h2f, h2c⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [h1e, h2e, List.nil_append]
      · rw [h1f, h2f, List.nil_append]
      · rw [h1c, h2c, List.append_assoc]
    | formatted text =>
      simp only [runAggLoop, stepAgg, emptyAggState, List.nil_append]
      have h1 := ih { st with fmtChunks := st.fmtChunks ++ [text] }
      have h2 := ih { okLines := [], fmtChunks := [text], errs := [], failedPaths := [], cleanPaths := [] }
      rcases h1 with ⟨h1e, h1f, h1c⟩
      rcases h2 with ⟨h2e, h2f, h2c⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [h1e, h2e, List.nil_append]
      · rw [h1f, h2f, List.nil_append]
      · rw [h1c, h2c, List.nil_append]
    | drift =>
      simp only [runAggLoop, stepAgg, emptyAggState, List.nil_append]
      have h1 := ih { st with errs := st.errs ++ ["error: format drift in " ++ p],
                              failedPaths := st.failedPaths ++ [p] }
      have h2 := ih { okLines := [], fmtChunks := [], errs := ["error: format drift in " ++ p],
                      failedPaths := [p], cleanPaths := [] }
      rcases h1 with ⟨h1e, h1f, h1c⟩
      rcases h2 with ⟨h2e, h2f, h2c⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [h1e, h2e, List.append_assoc]
      · rw [h1f, h2f, List.append_assoc]
      · rw [h1c, h2c, List.nil_append]
    | fileErr msg =>
      simp only [runAggLoop, stepAgg, emptyAggState, List.nil_append]
      have h1 := ih { st with errs := st.errs ++ ["error: " ++ p ++ ": " ++ msg],
                              failedPaths := st.failedPaths ++ [p] }
      have h2 := ih { okLines := [], fmtChunks := [], errs := ["error: " ++ p ++ ": " ++ msg],
                      failedPaths := [p], cleanPaths := [] }
      rcases h1 with ⟨h1e, h1f, h1c⟩
      rcases h2 with ⟨h2e, h2f, h2c⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [h1e, h2e, List.append_assoc]
      · rw [h1f, h2f, List.append_assoc]
      · rw [h1c, h2c, List.nil_append]

/-- Exact error-line count equals the number of failing entries in `rs`. -/
theorem runAggLoop_errs_length_eq_failed_count (rs : List (FilePath × FmtFileResult)) :
    (runAggLoop rs emptyAggState).errs.length =
      (rs.filter (fun x => isFailureResult x.2)).length := by
  induction rs with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨p, r⟩
    have hStep := (runAggLoop_state_append rest (stepAgg emptyAggState (p, r))).1
    cases r with
    | clean =>
      simp only [runAggLoop, List.filter_cons, isFailureResult, Bool.false_eq_true, ↓reduceIte]
      rw [hStep]
      simp only [stepAgg, emptyAggState, List.nil_append]
      exact ih
    | formatted text =>
      simp only [runAggLoop, List.filter_cons, isFailureResult, Bool.false_eq_true, ↓reduceIte]
      rw [hStep]
      simp only [stepAgg, emptyAggState, List.nil_append]
      exact ih
    | drift =>
      simp only [runAggLoop, List.filter_cons, isFailureResult, ↓reduceIte, List.length_cons]
      have hHead : (stepAgg emptyAggState (p, .drift)).errs = ["error: format drift in " ++ p] := rfl
      rw [hStep, hHead, List.length_append, List.length_singleton, ih, Nat.add_comm]; rfl
    | fileErr msg =>
      simp only [runAggLoop, List.filter_cons, isFailureResult, ↓reduceIte, List.length_cons]
      have hHead : (stepAgg emptyAggState (p, .fileErr msg)).errs = ["error: " ++ p ++ ": " ++ msg] := rfl
      rw [hStep, hHead, List.length_append, List.length_singleton, ih, Nat.add_comm]; rfl

/-- Exact failed-path list equals the filtered projection of `rs` in original order. -/
theorem runAggLoop_failedPaths_exact (rs : List (FilePath × FmtFileResult)) :
    (runAggLoop rs emptyAggState).failedPaths =
      (rs.filter (fun x => isFailureResult x.2)).map Prod.fst := by
  induction rs with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨p, r⟩
    have hStep := (runAggLoop_state_append rest (stepAgg emptyAggState (p, r))).2.1
    cases r with
    | clean =>
      simp only [runAggLoop, List.filter_cons, isFailureResult, Bool.false_eq_true, ↓reduceIte]
      rw [hStep]
      simp only [stepAgg, emptyAggState, List.nil_append]
      exact ih
    | formatted text =>
      simp only [runAggLoop, List.filter_cons, isFailureResult, Bool.false_eq_true, ↓reduceIte]
      rw [hStep]
      simp only [stepAgg, emptyAggState, List.nil_append]
      exact ih
    | drift =>
      simp only [runAggLoop, List.filter_cons, isFailureResult, ↓reduceIte, List.map_cons]
      have hHead : (stepAgg emptyAggState (p, .drift)).failedPaths = [p] := rfl
      rw [hStep, hHead, List.singleton_append, ih]; rfl
    | fileErr msg =>
      simp only [runAggLoop, List.filter_cons, isFailureResult, ↓reduceIte, List.map_cons]
      have hHead : (stepAgg emptyAggState (p, .fileErr msg)).failedPaths = [p] := rfl
      rw [hStep, hHead, List.singleton_append, ih]; rfl

/-- Non-short-circuiting diagnostic completeness: `p` is reported in `failedPaths` iff some entry
    `(p, r) ∈ rs` has `isFailureResult r = true`. -/
theorem runAggLoop_failedPaths_mem_iff (rs : List (FilePath × FmtFileResult)) (p : FilePath) :
    p ∈ (runAggLoop rs emptyAggState).failedPaths ↔
      ∃ r : FmtFileResult, (p, r) ∈ rs ∧ isFailureResult r = true := by
  rw [runAggLoop_failedPaths_exact, List.mem_map]
  constructor
  · rintro ⟨⟨q, r⟩, hFilt, hEq⟩
    simp only [List.mem_filter] at hFilt
    dsimp only at hEq
    subst hEq
    exact ⟨r, hFilt.1, hFilt.2⟩
  · rintro ⟨r, hMem, hFail⟩
    refine ⟨(p, r), ?_, rfl⟩
    simp only [List.mem_filter]
    exact ⟨hMem, hFail⟩

/-- `aggregateFmtResults` exits `0` iff no entry in `results` is a failure. -/
theorem aggregateFmtResults_exit_zero_iff (checkOnly : Bool)
    (results : List (FilePath × FmtFileResult)) :
    exitCode (aggregateFmtResults checkOnly results) = 0 ↔
      ∀ entry ∈ results, isFailureResult entry.2 = false := by
  unfold aggregateFmtResults
  have hLen := runAggLoop_errs_length_eq_failed_count results
  by_cases hGt : (runAggLoop results emptyAggState).errs.length > 0
  · simp only [hGt, ↓reduceIte, exitCode]
    constructor
    · intro hEq; cases hEq
    · intro hAll
      exfalso
      rw [hLen] at hGt
      have hFiltNil : results.filter (fun x => isFailureResult x.2) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp [hAll x hx]
      rw [hFiltNil] at hGt
      exact Nat.not_lt_zero 0 hGt
  · simp only [hGt, ↓reduceIte]
    have hExit : exitCode (if checkOnly = true then .ok (joinLines (runAggLoop results emptyAggState).okLines)
                           else .ok (concatChunks (runAggLoop results emptyAggState).fmtChunks)) = 0 := by
      cases checkOnly <;> rfl
    rw [hExit]
    constructor
    · intro _ entry hMem
      have hZero : (results.filter (fun x => isFailureResult x.2)).length = 0 := by
        rw [← hLen]
        exact Nat.eq_zero_of_not_pos hGt
      have hNil : results.filter (fun x => isFailureResult x.2) = [] :=
        List.eq_nil_of_length_eq_zero hZero
      have hNotTrue : isFailureResult entry.2 ≠ true := by
        intro hTrue
        have hIn : entry ∈ results.filter (fun x => isFailureResult x.2) :=
          List.mem_filter.mpr ⟨hMem, hTrue⟩
        rw [hNil] at hIn
        cases hIn
      cases hB : isFailureResult entry.2
      · rfl
      · exact absurd hB hNotTrue
    · intro _; rfl

/-- `aggregateFmtResults` returns `.fail 1 stderr` whenever any entry fails. -/
theorem aggregateFmtResults_any_fail_returns_code_one (checkOnly : Bool)
    (results : List (FilePath × FmtFileResult))
    (entry : FilePath × FmtFileResult) (hMem : entry ∈ results)
    (hFail : isFailureResult entry.2 = true) :
    ∃ stderr : String, aggregateFmtResults checkOnly results = .fail 1 stderr := by
  unfold aggregateFmtResults
  have hInFilt : entry ∈ results.filter (fun x => isFailureResult x.2) :=
    List.mem_filter.mpr ⟨hMem, hFail⟩
  have hPosFilt : (results.filter (fun x => isFailureResult x.2)).length > 0 :=
    List.length_pos_of_mem hInFilt
  have hPos : (runAggLoop results emptyAggState).errs.length > 0 := by
    rw [runAggLoop_errs_length_eq_failed_count]
    exact hPosFilt
  simp only [hPos, ↓reduceIte]
  exact ⟨joinLines (runAggLoop results emptyAggState).errs, rfl⟩

/-- Per-file classification under `checkOnly = true`. -/
theorem evalFmtFile_check_clean_iff (env : FileEnv) (p : FilePath) :
    evalFmtFile env true p = .clean ↔ FileClean env p := by
  unfold evalFmtFile FileClean
  cases hRead : env.read p with
  | ioErr msg =>
    simp only
    constructor
    · intro h; cases h
    · rintro ⟨_, h, _⟩; cases h
  | ok src =>
    simp only
    cases hFmt : env.formatCanon src with
    | parseErr diag =>
      simp only
      constructor
      · intro h; cases h
      · rintro ⟨s, hR, hF⟩; cases hR; rw [hFmt] at hF; cases hF
    | formatted canon =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hEq : canon = src
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, true_iff]
        exact ⟨canon, rfl, hFmt⟩
      · have hBeq : (canon == src) = false := beq_false_of_ne hEq
        simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h; cases h
        · rintro ⟨s, hR, hF⟩
          cases hR
          rw [hFmt] at hF
          cases hF
          exact False.elim (hEq rfl)

theorem evalFmtFile_check_drift_iff (env : FileEnv) (p : FilePath) :
    evalFmtFile env true p = .drift ↔ FileHasDiff env p := by
  unfold evalFmtFile FileHasDiff
  cases hRead : env.read p with
  | ioErr msg =>
    simp only
    constructor
    · intro h; cases h
    · rintro ⟨_, _, h, _, _⟩; cases h
  | ok src =>
    simp only
    cases hFmt : env.formatCanon src with
    | parseErr diag =>
      simp only
      constructor
      · intro h; cases h
      · rintro ⟨_, _, hR, hF, _⟩; cases hR; rw [hFmt] at hF; cases hF
    | formatted canon =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hEq : canon = src
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        constructor
        · intro h; cases h
        · rintro ⟨_, _, hR, hF, hNe⟩
          cases hR; rw [hFmt] at hF; cases hF; exact False.elim (hNe rfl)
      · have hBeq : (canon == src) = false := beq_false_of_ne hEq
        simp only [hBeq, Bool.false_eq_true, ↓reduceIte, true_iff]
        exact ⟨src, canon, rfl, hFmt, hEq⟩

theorem evalFmtFile_check_fileErr_iff (env : FileEnv) (p : FilePath) :
    (∃ msg : DiagMsg, evalFmtFile env true p = .fileErr msg) ↔
      FileHasIoErr env p ∨ FileHasParseErr env p := by
  unfold evalFmtFile FileHasIoErr FileHasParseErr
  cases hRead : env.read p with
  | ioErr msg =>
    simp only
    constructor
    · intro _; exact Or.inl ⟨msg, rfl⟩
    · intro _; exact ⟨msg, rfl⟩
  | ok src =>
    simp only
    cases hFmt : env.formatCanon src with
    | parseErr diag =>
      simp only
      constructor
      · intro _; exact Or.inr ⟨src, diag, rfl, hFmt⟩
      · intro _; exact ⟨diag, rfl⟩
    | formatted canon =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hEq : canon = src
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨_, h⟩; cases h
        · rintro (⟨_, h⟩ | ⟨_, _, hR, hF⟩)
          · cases h
          · cases hR; rw [hFmt] at hF; cases hF
      · have hBeq : (canon == src) = false := beq_false_of_ne hEq
        simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨_, h⟩; cases h
        · rintro (⟨_, h⟩ | ⟨_, _, hR, hF⟩)
          · cases h
          · cases hR; rw [hFmt] at hF; cases hF

theorem evalFmtFile_check_never_formatted (env : FileEnv) (p : FilePath) (text : SourceText) :
    evalFmtFile env true p ≠ .formatted text := by
  unfold evalFmtFile
  cases env.read p with
  | ioErr _ => intro h; cases h
  | ok src =>
    simp only
    cases env.formatCanon src with
    | parseErr _ => intro h; cases h
    | formatted canon =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases (canon == src) <;> (intro h; cases h)

theorem evalFmtFile_check_isFailure_false_iff_clean (env : FileEnv) (p : FilePath) :
    isFailureResult (evalFmtFile env true p) = false ↔ FileClean env p := by
  rw [← evalFmtFile_check_clean_iff]
  cases hRes : evalFmtFile env true p with
  | clean => simp [isFailureResult]
  | formatted text =>
    exfalso
    exact evalFmtFile_check_never_formatted env p text hRes
  | drift => simp [isFailureResult]
  | fileErr msg => simp [isFailureResult]

theorem evalFmtFile_check_isFailure_true_iff_faulty (env : FileEnv) (p : FilePath) :
    isFailureResult (evalFmtFile env true p) = true ↔ FileFaulty env p := by
  unfold FileFaulty
  cases hRes : evalFmtFile env true p with
  | clean =>
    simp only [isFailureResult, Bool.false_eq_true, false_iff]
    exact fileClean_not_faulty env p ((evalFmtFile_check_clean_iff env p).mp hRes)
  | formatted text =>
    exfalso
    exact evalFmtFile_check_never_formatted env p text hRes
  | drift =>
    simp only [isFailureResult, true_iff]
    exact Or.inr (Or.inr ((evalFmtFile_check_drift_iff env p).mp hRes))
  | fileErr msg =>
    simp only [isFailureResult, true_iff]
    have hErr := (evalFmtFile_check_fileErr_iff env p).mp ⟨msg, hRes⟩
    rcases hErr with hIo | hParse
    · exact Or.inl hIo
    · exact Or.inr (Or.inl hParse)

-- ============================================================================
-- Part 5: Main Conjunction Soundness Theorems & Master Theorem (D19)
-- ============================================================================

/-- Exact conjunction characterization (membership form):
    `runFmtCheckMultiFile env paths` exits `0` iff every path in `paths` is cleanly formatted. -/
theorem fmtCheck_exit_zero_iff_all_clean_mem (env : FileEnv) (paths : List FilePath) :
    exitCode (runFmtCheckMultiFile env paths) = 0 ↔
      ∀ p ∈ paths, FileClean env p := by
  unfold runFmtCheckMultiFile evalFmtBatch
  rw [aggregateFmtResults_exit_zero_iff]
  constructor
  · intro hAll p hMem
    have hEntry := hAll (p, evalFmtFile env true p) (List.mem_map_of_mem hMem)
    exact (evalFmtFile_check_isFailure_false_iff_clean env p).mp hEntry
  · intro hClean entry hMem
    rcases List.mem_map.mp hMem with ⟨p, hp, hEq⟩
    subst hEq
    exact (evalFmtFile_check_isFailure_false_iff_clean env p).mpr (hClean p hp)

/-- Exact conjunction characterization (indexed form):
    `runFmtCheckMultiFile env paths` exits `0` iff for every file index `k < paths.length`,
    file `paths[k]` is cleanly formatted. -/
theorem fmtCheck_exit_zero_iff_all_clean (env : FileEnv) (paths : List FilePath) :
    exitCode (runFmtCheckMultiFile env paths) = 0 ↔
      ∀ (k : Nat) (hk : k < paths.length), FileClean env (paths[k]'hk) := by
  rw [fmtCheck_exit_zero_iff_all_clean_mem]
  constructor
  · intro hAll k hk
    exact hAll (paths[k]'hk) (List.getElem_mem hk)
  · intro hIdx p hMem
    rcases List.getElem_of_mem hMem with ⟨k, hk, hEq⟩
    subst hEq
    exact hIdx k hk

/-- Any parse error in file `k` forces non-zero exit (`code = 1 ≠ 0`). -/
theorem fmtCheck_parse_err_at_k_forces_nonzero (env : FileEnv) (paths : List FilePath)
    (k : Nat) (hk : k < paths.length)
    (hParse : FileHasParseErr env (paths[k]'hk)) :
    (∃ stderr : String, runFmtCheckMultiFile env paths = .fail 1 stderr) ∧
    exitCode (runFmtCheckMultiFile env paths) ≠ 0 := by
  have hFault : FileFaulty env (paths[k]'hk) := Or.inr (Or.inl hParse)
  have hFail : isFailureResult (evalFmtFile env true (paths[k]'hk)) = true :=
    (evalFmtFile_check_isFailure_true_iff_faulty env (paths[k]'hk)).mpr hFault
  have hMem : (paths[k]'hk, evalFmtFile env true (paths[k]'hk)) ∈ evalFmtBatch env true paths :=
    List.mem_map_of_mem (List.getElem_mem hk)
  have hRes := aggregateFmtResults_any_fail_returns_code_one true (evalFmtBatch env true paths)
    (paths[k]'hk, evalFmtFile env true (paths[k]'hk)) hMem hFail
  rcases hRes with ⟨stderr, hEq⟩
  refine ⟨⟨stderr, hEq⟩, ?_⟩
  unfold runFmtCheckMultiFile
  rw [hEq]
  simp [exitCode]

/-- Any formatting diff in file `k` forces non-zero exit (`code = 1 ≠ 0`). -/
theorem fmtCheck_diff_at_k_forces_nonzero (env : FileEnv) (paths : List FilePath)
    (k : Nat) (hk : k < paths.length)
    (hDiff : FileHasDiff env (paths[k]'hk)) :
    (∃ stderr : String, runFmtCheckMultiFile env paths = .fail 1 stderr) ∧
    exitCode (runFmtCheckMultiFile env paths) ≠ 0 := by
  have hFault : FileFaulty env (paths[k]'hk) := Or.inr (Or.inr hDiff)
  have hFail : isFailureResult (evalFmtFile env true (paths[k]'hk)) = true :=
    (evalFmtFile_check_isFailure_true_iff_faulty env (paths[k]'hk)).mpr hFault
  have hMem : (paths[k]'hk, evalFmtFile env true (paths[k]'hk)) ∈ evalFmtBatch env true paths :=
    List.mem_map_of_mem (List.getElem_mem hk)
  have hRes := aggregateFmtResults_any_fail_returns_code_one true (evalFmtBatch env true paths)
    (paths[k]'hk, evalFmtFile env true (paths[k]'hk)) hMem hFail
  rcases hRes with ⟨stderr, hEq⟩
  refine ⟨⟨stderr, hEq⟩, ?_⟩
  unfold runFmtCheckMultiFile
  rw [hEq]
  simp [exitCode]

/-- Any IO / missing-file error in file `k` forces non-zero exit (`code = 1 ≠ 0`). -/
theorem fmtCheck_io_err_at_k_forces_nonzero (env : FileEnv) (paths : List FilePath)
    (k : Nat) (hk : k < paths.length)
    (hIo : FileHasIoErr env (paths[k]'hk)) :
    (∃ stderr : String, runFmtCheckMultiFile env paths = .fail 1 stderr) ∧
    exitCode (runFmtCheckMultiFile env paths) ≠ 0 := by
  have hFault : FileFaulty env (paths[k]'hk) := Or.inl hIo
  have hFail : isFailureResult (evalFmtFile env true (paths[k]'hk)) = true :=
    (evalFmtFile_check_isFailure_true_iff_faulty env (paths[k]'hk)).mpr hFault
  have hMem : (paths[k]'hk, evalFmtFile env true (paths[k]'hk)) ∈ evalFmtBatch env true paths :=
    List.mem_map_of_mem (List.getElem_mem hk)
  have hRes := aggregateFmtResults_any_fail_returns_code_one true (evalFmtBatch env true paths)
    (paths[k]'hk, evalFmtFile env true (paths[k]'hk)) hMem hFail
  rcases hRes with ⟨stderr, hEq⟩
  refine ⟨⟨stderr, hEq⟩, ?_⟩
  unfold runFmtCheckMultiFile
  rw [hEq]
  simp [exitCode]

/-- Conjunction compositionality across concatenated file batches `xs ++ ys`. -/
theorem fmtCheck_conjunction_composition (env : FileEnv) (xs ys : List FilePath) :
    exitCode (runFmtCheckMultiFile env (xs ++ ys)) = 0 ↔
      exitCode (runFmtCheckMultiFile env xs) = 0 ∧
      exitCode (runFmtCheckMultiFile env ys) = 0 := by
  rw [fmtCheck_exit_zero_iff_all_clean_mem,
      fmtCheck_exit_zero_iff_all_clean_mem,
      fmtCheck_exit_zero_iff_all_clean_mem]
  constructor
  · intro hAll
    exact ⟨fun p hp => hAll p (List.mem_append_left ys hp),
           fun p hp => hAll p (List.mem_append_right xs hp)⟩
  · rintro ⟨hX, hY⟩ p hp
    rcases List.mem_append.mp hp with hInX | hInY
    · exact hX p hInX
    · exact hY p hInY

/-- Order / permutation invariance of zero-exit soundness: reordering or deduplicating paths
    with identical membership preserves the pass/fail verdict. -/
theorem fmtCheck_membership_equiv_exit_zero (env : FileEnv) (xs ys : List FilePath)
    (hEquiv : ∀ p : FilePath, p ∈ xs ↔ p ∈ ys) :
    exitCode (runFmtCheckMultiFile env xs) = 0 ↔
      exitCode (runFmtCheckMultiFile env ys) = 0 := by
  rw [fmtCheck_exit_zero_iff_all_clean_mem, fmtCheck_exit_zero_iff_all_clean_mem]
  constructor
  · intro hX p hp; exact hX p ((hEquiv p).mpr hp)
  · intro hY p hp; exact hY p ((hEquiv p).mp hp)

/-- Non-short-circuiting diagnostic completeness: every faulty file at any index `k` is
    recorded in `failedPaths`, regardless of failures at earlier indices `j < k`. -/
theorem fmtCheck_all_faults_reported_no_short_circuit (env : FileEnv) (paths : List FilePath)
    (k : Nat) (hk : k < paths.length)
    (hFault : FileFaulty env (paths[k]'hk)) :
    (paths[k]'hk) ∈ (runAggLoop (evalFmtBatch env true paths) emptyAggState).failedPaths := by
  rw [runAggLoop_failedPaths_mem_iff]
  refine ⟨evalFmtFile env true (paths[k]'hk), ?_, ?_⟩
  · exact List.mem_map_of_mem (List.getElem_mem hk)
  · exact (evalFmtFile_check_isFailure_true_iff_faulty env (paths[k]'hk)).mpr hFault

/-- Formatter idempotence property: formatting an already formatted output returns itself. -/
def FormatterIdempotent (env : FileEnv) : Prop :=
  ∀ src canon : SourceText,
    env.formatCanon src = .formatted canon → env.formatCanon canon = .formatted canon

/-- Applies in-place formatting to all readable, parseable files in `env`. -/
def applyFormatInPlace (env : FileEnv) : FileEnv where
  read p :=
    match env.read p with
    | .ioErr msg => .ioErr msg
    | .ok src =>
      match env.formatCanon src with
      | .parseErr _ => .ok src
      | .formatted canon => .ok canon
  formatCanon := env.formatCanon

/-- Idempotent format-then-check preservation: if every file in `paths` is readable and
    parseable, and `env.formatCanon` is idempotent, then after in-place formatting,
    multi-file `fmt --check` exits `0`. -/
theorem fmtCheck_idempotent_after_format (env : FileEnv) (paths : List FilePath)
    (hIdem : FormatterIdempotent env)
    (hParseable : ∀ p ∈ paths, ∃ src canon : SourceText,
      env.read p = .ok src ∧ env.formatCanon src = .formatted canon) :
    exitCode (runFmtCheckMultiFile (applyFormatInPlace env) paths) = 0 := by
  rw [fmtCheck_exit_zero_iff_all_clean_mem]
  intro p hp
  rcases hParseable p hp with ⟨src, canon, hRead, hFmt⟩
  refine ⟨canon, ?_, hIdem src canon hFmt⟩
  simp [applyFormatInPlace, hRead, hFmt]

/-- End-to-end CLI `--check` soundness: for valid `--check` invocations with `>= 1` paths,
    `runFmtCliEndToEnd` exits `0` iff every passed path is clean; and any invalid CLI invocation
    (unknown flag or missing paths) exits non-zero (`code = 2`). -/
theorem fmtCli_end_to_end_check_sound (env : FileEnv) (toks : List FmtArgToken)
    (hNoUnk : NoUnknownFlags toks)
    (hNonEmpty : extractPaths toks ≠ [])
    (hCheck : FmtArgToken.flagCheck ∈ toks) :
    exitCode (runFmtCliEndToEnd env toks) = 0 ↔
      ∀ p ∈ extractPaths toks, FileClean env p := by
  rcases parseFmtMultiArgs_valid_exact toks hNoUnk hNonEmpty with ⟨opts, hParse, hPaths, hChkIff⟩
  have hChk : opts.checkOnly = true := hChkIff.mpr hCheck
  unfold runFmtCliEndToEnd
  rw [hParse]
  dsimp only
  rw [hPaths, hChk]
  exact fmtCheck_exit_zero_iff_all_clean_mem env (extractPaths toks)

theorem fmtCli_end_to_end_unknown_flag_nonzero (env : FileEnv) (toks : List FmtArgToken)
    (f : String) (hMem : FmtArgToken.unknownFlag f ∈ toks) :
    exitCode (runFmtCliEndToEnd env toks) ≠ 0 := by
  rcases parseFmtMultiArgs_unknown_flag_fail_closed toks f hMem with ⟨msg, hParse⟩
  unfold runFmtCliEndToEnd
  rw [hParse]
  simp [exitCode]

/-- Master Soundness Theorem for Multi-File `zedc fmt --check` Fail-Closed Conjunction (D19). -/
theorem fmt_check_multifile_fail_closed_master_soundness (env : FileEnv) (paths : List FilePath) :
    -- (1) Exact conjunction: exit 0 iff every file k is clean
    (exitCode (runFmtCheckMultiFile env paths) = 0 ↔
      ∀ (k : Nat) (hk : k < paths.length), FileClean env (paths[k]'hk)) ∧
    -- (2) Any parse error in file k forces non-zero exit (code 1)
    (∀ (k : Nat) (hk : k < paths.length),
      FileHasParseErr env (paths[k]'hk) →
      (∃ stderr : String, runFmtCheckMultiFile env paths = .fail 1 stderr) ∧
      exitCode (runFmtCheckMultiFile env paths) ≠ 0) ∧
    -- (3) Any formatting diff in file k forces non-zero exit (code 1)
    (∀ (k : Nat) (hk : k < paths.length),
      FileHasDiff env (paths[k]'hk) →
      (∃ stderr : String, runFmtCheckMultiFile env paths = .fail 1 stderr) ∧
      exitCode (runFmtCheckMultiFile env paths) ≠ 0) ∧
    -- (4) Any IO / missing-file error in file k forces non-zero exit (code 1)
    (∀ (k : Nat) (hk : k < paths.length),
      FileHasIoErr env (paths[k]'hk) →
      (∃ stderr : String, runFmtCheckMultiFile env paths = .fail 1 stderr) ∧
      exitCode (runFmtCheckMultiFile env paths) ≠ 0) ∧
    -- (5) Non-short-circuiting completeness: every faulty file k is reported in failedPaths
    (∀ (k : Nat) (hk : k < paths.length),
      FileFaulty env (paths[k]'hk) →
      (paths[k]'hk) ∈ (runAggLoop (evalFmtBatch env true paths) emptyAggState).failedPaths) := by
  refine ⟨fmtCheck_exit_zero_iff_all_clean env paths,
          fun k hk hP => fmtCheck_parse_err_at_k_forces_nonzero env paths k hk hP,
          fun k hk hD => fmtCheck_diff_at_k_forces_nonzero env paths k hk hD,
          fun k hk hI => fmtCheck_io_err_at_k_forces_nonzero env paths k hk hI,
          fun k hk hF => fmtCheck_all_faults_reported_no_short_circuit env paths k hk hF⟩

-- ============================================================================
-- Part 6: Negative-Control Counterexample & Refutation Theorems
-- ============================================================================

/-- Predicate expressing that a multi-file `fmt --check` runner is conjunction-sound. -/
def IsConjunctionSound (runner : FileEnv → List FilePath → FmtBatchOutcome) : Prop :=
  ∀ (env : FileEnv) (paths : List FilePath),
    exitCode (runner env paths) = 0 ↔
      ∀ (k : Nat) (hk : k < paths.length), FileClean env (paths[k]'hk)

/-- Verified runner satisfies `IsConjunctionSound`. -/
theorem runFmtCheckMultiFile_isConjunctionSound :
    IsConjunctionSound runFmtCheckMultiFile :=
  fmtCheck_exit_zero_iff_all_clean

-- ----------------------------------------------------------------------------
-- Negative Control 1: Pre-D19 First-File-Only Bug (`paths[0]` only)
-- ----------------------------------------------------------------------------

/-- Buggy pre-D19 runner that only inspects `paths[0]` and silently ignores `paths[1..]`. -/
def buggyFmtCheckFirstOnly (env : FileEnv) (paths : List FilePath) : FmtBatchOutcome :=
  match paths with
  | [] => .ok ""
  | first :: _ => aggregateFmtResults true [(first, evalFmtFile env true first)]

/-- Concrete 2-file environment: `u1.zed` is clean, `u2.zed` has formatting drift. -/
private def envNc1 : FileEnv where
  read p :=
    if p == "u1.zed" then .ok "f(x: int) -> int = x + 1;\n"
    else if p == "u2.zed" then .ok "g(x:int)->int=x+2;"
    else .ioErr "file not found"
  formatCanon src :=
    if src == "f(x: int) -> int = x + 1;\n" then .formatted "f(x: int) -> int = x + 1;\n"
    else .formatted "g(x: int) -> int = x + 2;\n"

/-- Refutation 1: First-file-only checking is UNSOUND — on `["u1.zed", "u2.zed"]`,
    `buggyFmtCheckFirstOnly` exits `0` despite drift in file `k = 1`, whereas
    `runFmtCheckMultiFile` exits `1 ≠ 0`. -/
theorem refute_first_file_only_bug :
    ¬ IsConjunctionSound buggyFmtCheckFirstOnly ∧
    exitCode (buggyFmtCheckFirstOnly envNc1 ["u1.zed", "u2.zed"]) = 0 ∧
    exitCode (runFmtCheckMultiFile envNc1 ["u1.zed", "u2.zed"]) = 1 := by
  have hBugZero : exitCode (buggyFmtCheckFirstOnly envNc1 ["u1.zed", "u2.zed"]) = 0 := by
    decide
  have hRealOne : exitCode (runFmtCheckMultiFile envNc1 ["u1.zed", "u2.zed"]) = 1 := by
    decide
  refine ⟨?_, hBugZero, hRealOne⟩
  intro hSound
  have hAllClean := (hSound envNc1 ["u1.zed", "u2.zed"]).mp hBugZero
  have hClean1 : FileClean envNc1 "u2.zed" := hAllClean 1 (by decide)
  rcases hClean1 with ⟨src, hRead, hFmt⟩
  have hReadVal : envNc1.read "u2.zed" = .ok "g(x:int)->int=x+2;" := rfl
  rw [hReadVal] at hRead
  cases hRead
  have hFmtVal : envNc1.formatCanon "g(x:int)->int=x+2;" = .formatted "g(x: int) -> int = x + 2;\n" := rfl
  rw [hFmtVal] at hFmt
  injection hFmt with hStr
  exact absurd hStr (by decide)

-- ----------------------------------------------------------------------------
-- Negative Control 2: Last-File Overwrite Bug (non-monotonic status variable)
-- ----------------------------------------------------------------------------

/-- Buggy runner that overwrites its exit status on each file instead of accumulating errors. -/
def buggyFmtCheckLastOverwrite (env : FileEnv) (paths : List FilePath) : FmtBatchOutcome :=
  paths.foldl
    (fun _ p =>
      if isFailureResult (evalFmtFile env true p) then .fail 1 ("error: " ++ p)
      else .ok ("ok: " ++ p))
    (.ok "")

/-- Concrete 2-file environment: `bad.zed` has a parse error, `good.zed` is clean. -/
private def envNc2 : FileEnv where
  read p :=
    if p == "bad.zed" then .ok "fn broken( {"
    else if p == "good.zed" then .ok "ok() -> int = 0;\n"
    else .ioErr "file not found"
  formatCanon src :=
    if src == "ok() -> int = 0;\n" then .formatted "ok() -> int = 0;\n"
    else .parseErr "unexpected token `{`"

/-- Refutation 2: Overwriting per-file exit status is UNSOUND — on `["bad.zed", "good.zed"]`,
    `buggyFmtCheckLastOverwrite` exits `0` despite parse error in file `k = 0`, whereas
    `runFmtCheckMultiFile` exits `1 ≠ 0`. -/
theorem refute_last_file_overwrite_bug :
    ¬ IsConjunctionSound buggyFmtCheckLastOverwrite ∧
    exitCode (buggyFmtCheckLastOverwrite envNc2 ["bad.zed", "good.zed"]) = 0 ∧
    exitCode (runFmtCheckMultiFile envNc2 ["bad.zed", "good.zed"]) = 1 := by
  have hBugZero : exitCode (buggyFmtCheckLastOverwrite envNc2 ["bad.zed", "good.zed"]) = 0 := by
    decide
  have hRealOne : exitCode (runFmtCheckMultiFile envNc2 ["bad.zed", "good.zed"]) = 1 := by
    decide
  refine ⟨?_, hBugZero, hRealOne⟩
  intro hSound
  have hAllClean := (hSound envNc2 ["bad.zed", "good.zed"]).mp hBugZero
  have hClean0 : FileClean envNc2 "bad.zed" := hAllClean 0 (by decide)
  rcases hClean0 with ⟨src, hRead, hFmt⟩
  have hReadVal : envNc2.read "bad.zed" = .ok "fn broken( {" := rfl
  rw [hReadVal] at hRead
  cases hRead
  have hFmtVal : envNc2.formatCanon "fn broken( {" = .parseErr "unexpected token `{`" := rfl
  rw [hFmtVal] at hFmt
  cases hFmt

-- ----------------------------------------------------------------------------
-- Negative Control 3: Parse-Error Skip Bug (only checking `#drift`, ignoring `#fileErr`)
-- ----------------------------------------------------------------------------

/-- Buggy runner that fails only on `#drift` and silently ignores `#fileErr` (parse/IO errors). -/
def buggyFmtCheckIgnoreParseErr (env : FileEnv) (paths : List FilePath) : FmtBatchOutcome :=
  let drifted := (evalFmtBatch env true paths).filter (fun x => x.2 == .drift)
  if drifted.length > 0 then .fail 1 "drift" else .ok "ok"

/-- Refutation 3: Skipping parse errors is UNSOUND — on `["good.zed", "bad.zed"]`,
    `buggyFmtCheckIgnoreParseErr` exits `0` despite a parse error in file `k = 1`, whereas
    `runFmtCheckMultiFile` exits `1 ≠ 0`. -/
theorem refute_parse_error_skip_bug :
    ¬ IsConjunctionSound buggyFmtCheckIgnoreParseErr ∧
    exitCode (buggyFmtCheckIgnoreParseErr envNc2 ["good.zed", "bad.zed"]) = 0 ∧
    exitCode (runFmtCheckMultiFile envNc2 ["good.zed", "bad.zed"]) = 1 := by
  have hBugZero : exitCode (buggyFmtCheckIgnoreParseErr envNc2 ["good.zed", "bad.zed"]) = 0 := by
    decide
  have hRealOne : exitCode (runFmtCheckMultiFile envNc2 ["good.zed", "bad.zed"]) = 1 := by
    decide
  refine ⟨?_, hBugZero, hRealOne⟩
  intro hSound
  have hAllClean := (hSound envNc2 ["good.zed", "bad.zed"]).mp hBugZero
  have hClean1 : FileClean envNc2 "bad.zed" := hAllClean 1 (by decide)
  rcases hClean1 with ⟨src, hRead, hFmt⟩
  have hReadVal : envNc2.read "bad.zed" = .ok "fn broken( {" := rfl
  rw [hReadVal] at hRead
  cases hRead
  have hFmtVal : envNc2.formatCanon "fn broken( {" = .parseErr "unexpected token `{`" := rfl
  rw [hFmtVal] at hFmt
  cases hFmt

-- ----------------------------------------------------------------------------
-- Negative Control 4: Short-Circuiting Diagnostic Loss (D19 non-short-circuit check)
-- ----------------------------------------------------------------------------

/-- Buggy short-circuiting aggregator that stops at the first failure, hiding later failures. -/
def buggyShortCircuitFailedPaths : List (FilePath × FmtFileResult) → List FilePath
  | [] => []
  | (p, r) :: rest =>
    if isFailureResult r then [p] else buggyShortCircuitFailedPaths rest

/-- Concrete 3-file environment matching `test_fix1_variadic_fmt_all_files` (`u1` drift, `u2` clean, `u3` drift). -/
private def envNc4 : FileEnv where
  read p :=
    if p == "u1.zed" then .ok "a()=1;"
    else if p == "u2.zed" then .ok "b() -> int = 2;\n"
    else if p == "u3.zed" then .ok "c()=3;"
    else .ioErr "file not found"
  formatCanon src :=
    if src == "b() -> int = 2;\n" then .formatted "b() -> int = 2;\n"
    else .formatted (src ++ "\n")

/-- Refutation 4: Short-circuiting drops later failures — on `["u1.zed", "u2.zed", "u3.zed"]`,
    `buggyShortCircuitFailedPaths` omits `"u3.zed"`, whereas `runAggLoop` reports both
    `"u1.zed"` and `"u3.zed"` in order. -/
theorem refute_short_circuit_diagnostic_loss :
    "u3.zed" ∉ buggyShortCircuitFailedPaths (evalFmtBatch envNc4 true ["u1.zed", "u2.zed", "u3.zed"]) ∧
    (runAggLoop (evalFmtBatch envNc4 true ["u1.zed", "u2.zed", "u3.zed"]) emptyAggState).failedPaths =
      ["u1.zed", "u3.zed"] := by
  decide

-- ============================================================================
-- Part 7: Kernel Trust Audit (`#print axioms`)
-- ============================================================================

#print axioms fmt_check_multifile_fail_closed_master_soundness
#print axioms fmtCheck_exit_zero_iff_all_clean
#print axioms fmtCli_end_to_end_check_sound
#print axioms refute_first_file_only_bug
#print axioms refute_last_file_overwrite_bug
#print axioms refute_parse_error_skip_bug
#print axioms refute_short_circuit_diagnostic_loss

end ZedVerify.FmtCheckMultiFileFailClosedSound
