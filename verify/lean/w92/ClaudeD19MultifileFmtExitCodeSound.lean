/-!
# Wave 92 (`w92_lean_01_d19_multifile_fmt`): Fail-Closed Soundness of Multi-File `fmt` and `fmt --check`

## Overview
This standalone, zero-import Lean 4 module mechanizes and proves the fail-closed soundness and
transactional atomicity of Zed's variadic multi-file formatter (`zedc fmt` and `zedc fmt --check`,
CLAUDE_AUDIT D19 / ZED-018):

1. **Exact Fail-Closed Exit-Code Characterization (`exitCode ≠ 0 ↔ ∃ failing file`):**
   - For `zedc fmt --check <f₁> ... <fₙ>`: the exit code is non-zero (`1`) **if and only if**
     at least one file in the variadic list is missing/unreadable, fails to parse, or has
     formatting drift (`formatCanon src ≠ src`).
   - For `zedc fmt <f₁> ... <fₙ>` (write mode): the exit code is non-zero (`1`) **if and only if**
     at least one file in the variadic list is missing/unreadable or fails to parse.
2. **Zero Partial Writes on Later Parse Error (Two-Phase Transactional Atomicity):**
   - Phase 1 validates and formats **every** input file in memory without mutating the filesystem.
   - Phase 2 commits staged writes **if and only if** Phase 1 recorded zero failures.
   - Therefore, if file `k` fails to parse (even when files `0 .. k-1` parsed cleanly and had
     formatting drift), **zero** files are written: `finalFs = initialFs` and `writtenPaths = []`.
   - In `fmt --check` mode, the filesystem is strictly read-only (`finalFs = initialFs` always).
   - Unreferenced files outside `paths` are never modified (frame property).
3. **Non-Short-Circuiting Diagnostic Completeness & Order Preservation:**
   - Every failing file in `paths` produces a diagnostic in exact input order; no failure is
     masked by earlier clean files or earlier errors.
   - Batch concatenation commutes with diagnostic collection and conjoins exit-zero status.
4. **Formatter Idempotence & `fmt` → `fmt --check` Round-Trip Preservation:**
   - For any idempotent canonical formatter, a successful `fmt` write pass guarantees that an
     immediate `fmt --check` pass over the resulting filesystem exits `0` with zero diagnostics,
     and a second `fmt` pass is a semantic no-op on every path.
5. **Variadic CLI Argument Parsing (`parseFmtMultiArgs`) & End-to-End `runCliFmt`:**
   - Models `zedc fmt [--check] [--dot-assign] <in.zed> [more.zed...]`, rejecting empty path
     lists and unknown `-*` flags with a non-zero usage exit code and zero filesystem writes.
6. **Negative Counterexamples (4 Mechanized Bug Models):**
   - Proves that (1) the pre-D19 first-file-only bug, (2) eager single-pass streaming writes
     that mutate disk before validating later files, (3) short-circuiting on the first error,
     and (4) overwriting the exit code with the last file's status all violate soundness.
7. **Executable Witnesses (`rfl` / `decide`):**
   - Concrete end-to-end witnesses verified by kernel reduction.

## Zero-Trust Guarantees
- ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `partial`, ZERO `native_decide`.
- ZERO external imports (pure core Lean 4; compiles standalone with `lean --trust=0 -DwarningAsError=true`).
-/

namespace Zed.W92.ClaudeD19MultifileFmtExitCodeSound

-- ============================================================================
-- Section 1: Core Domain Types & Filesystem Model
-- ============================================================================

/-- File path identifier. -/
abbrev FilePath := String

/-- Source text content of a `.zed` file. -/
abbrev Source := String

/-- Structured parse/format error code returned by the canonical formatter. -/
inductive ParseErr where
  | syntaxErr (line : Nat) (msg : String)
  | unclosedDelim (delim : String)
  | unexpectedEof
  deriving Repr, DecidableEq

/-- Execution mode for multi-file `zedc fmt`. -/
inductive FmtMode where
  /-- `zedc fmt --check <files...>`: read-only verification; drift is a failure. -/
  | check
  /-- `zedc fmt <files...>`: transactional write-back; drift is repaired when all files parse. -/
  | write
  deriving Repr, DecidableEq

/-- Association-list filesystem state: newer writes shadow older bindings at the head. -/
abbrev FileSystem := List (FilePath × Source)

/-- Read a file's current contents from the filesystem (`none` if missing/unreadable). -/
def fsRead : FileSystem → FilePath → Option Source
  | [], _ => none
  | (k, v) :: rest, p => if k == p then some v else fsRead rest p

/-- Write a file's contents to the filesystem by prepending a new binding. -/
def fsWrite (fs : FileSystem) (p : FilePath) (s : Source) : FileSystem :=
  (p, s) :: fs

/-- Reading the same path immediately after `fsWrite` returns the written source. -/
theorem fsRead_fsWrite_same (fs : FileSystem) (p : FilePath) (s : Source) :
    fsRead (fsWrite fs p s) p = some s := by
  simp [fsWrite, fsRead]

/-- Reading a different path after `fsWrite` is unaffected. -/
theorem fsRead_fsWrite_other (fs : FileSystem) (p q : FilePath) (s : Source) (h : p ≠ q) :
    fsRead (fsWrite fs p s) q = fsRead fs q := by
  have hbeq : (p == q) = false := beq_false_of_ne h
  simp [fsWrite, fsRead, hbeq]

/-- Per-file outcome produced during Phase 1 (pure validation & formatting). -/
inductive FileOutcome where
  | clean (path : FilePath)
  | formatted (path : FilePath) (original : Source) (canonical : Source)
  | drift (path : FilePath) (original : Source) (canonical : Source)
  | parseErr (path : FilePath) (err : ParseErr)
  | ioErr (path : FilePath)
  deriving Repr, DecidableEq

/-- Diagnostic emitted for any failing file in the batch. -/
inductive Diagnostic where
  | drift (path : FilePath)
  | parseErr (path : FilePath) (err : ParseErr)
  | ioErr (path : FilePath)
  deriving Repr, DecidableEq

/-- Extract the file path referenced by a diagnostic. -/
def Diagnostic.path : Diagnostic → FilePath
  | .drift p => p
  | .parseErr p _ => p
  | .ioErr p => p

/-- A staged write buffered in memory during Phase 1 before Phase 2 commit. -/
structure StagedWrite where
  path : FilePath
  canonical : Source
  deriving Repr, DecidableEq

/-- Complete result of executing multi-file `fmt` or `fmt --check`. -/
structure BatchOutcome where
  exitCode : Nat
  finalFs : FileSystem
  writtenPaths : List FilePath
  diagnostics : List Diagnostic
  fileOutcomes : List FileOutcome
  deriving Repr, DecidableEq

-- ============================================================================
-- Section 2: Two-Phase Transactional Multi-File Formatter Semantics
-- ============================================================================

/-- Pure Phase 1 evaluation of a single file path without any filesystem mutation. -/
def evalFile (mode : FmtMode) (fs : FileSystem) (fmt : Source → Except ParseErr Source)
    (p : FilePath) : FileOutcome :=
  match fsRead fs p with
  | none => .ioErr p
  | some src =>
    match fmt src with
    | .error e => .parseErr p e
    | .ok canon =>
      match mode with
      | .check => if canon == src then .clean p else .drift p src canon
      | .write => .formatted p src canon

/-- Phase 1: evaluate every file in `paths` in order without short-circuiting. -/
def phase1Scan (mode : FmtMode) (fs : FileSystem) (fmt : Source → Except ParseErr Source)
    (paths : List FilePath) : List FileOutcome :=
  paths.map (evalFile mode fs fmt)

/-- Project a per-file outcome to an optional failure diagnostic. -/
def outcomeToDiag : FileOutcome → Option Diagnostic
  | .clean _ => none
  | .formatted _ _ _ => none
  | .drift p _ _ => some (.drift p)
  | .parseErr p e => some (.parseErr p e)
  | .ioErr p => some (.ioErr p)

/-- Collect all failure diagnostics in exact input order. -/
def collectDiagnostics : List FileOutcome → List Diagnostic
  | [] => []
  | o :: rest =>
    match outcomeToDiag o with
    | none => collectDiagnostics rest
    | some d => d :: collectDiagnostics rest

/-- Extract staged writes from Phase 1 outcomes (only `.formatted` entries). -/
def collectStagedWrites : List FileOutcome → List StagedWrite
  | [] => []
  | .formatted p _ canon :: rest => { path := p, canonical := canon } :: collectStagedWrites rest
  | _ :: rest => collectStagedWrites rest

/-- Phase 2 commit helper: apply staged writes to `fs` in order. -/
def applyWrites : FileSystem → List StagedWrite → FileSystem
  | fs, [] => fs
  | fs, w :: rest => applyWrites (fsWrite fs w.path w.canonical) rest

/-- Two-phase transactional multi-file `fmt` / `fmt --check` execution.
    Phase 1 scans all files in memory. Phase 2 commits writes ONLY when `mode = .write`
    AND zero diagnostics occurred across the entire batch. -/
def execMultiFileFmt (mode : FmtMode) (fs : FileSystem) (fmt : Source → Except ParseErr Source)
    (paths : List FilePath) : BatchOutcome :=
  let outcomes := phase1Scan mode fs fmt paths
  let diags := collectDiagnostics outcomes
  if diags.isEmpty then
    match mode with
    | .check =>
      { exitCode := 0
        finalFs := fs
        writtenPaths := []
        diagnostics := []
        fileOutcomes := outcomes }
    | .write =>
      let writes := collectStagedWrites outcomes
      { exitCode := 0
        finalFs := applyWrites fs writes
        writtenPaths := writes.map (·.path)
        diagnostics := []
        fileOutcomes := outcomes }
  else
    { exitCode := 1
      finalFs := fs
      writtenPaths := []
      diagnostics := diags
      fileOutcomes := outcomes }

-- ============================================================================
-- Section 3: Fail-Closed Exit-Code Soundness Theorems (D19 Core)
-- ============================================================================

/-- File `p` is missing or unreadable in `fs`. -/
def fileMissing (fs : FileSystem) (p : FilePath) : Prop :=
  fsRead fs p = none

/-- File `p` exists in `fs` but fails to parse under `fmt`. -/
def fileParseFails (fs : FileSystem) (fmt : Source → Except ParseErr Source) (p : FilePath) : Prop :=
  ∃ src e, fsRead fs p = some src ∧ fmt src = .error e

/-- File `p` exists and parses cleanly, but differs from its canonical formatted output. -/
def fileDrifts (fs : FileSystem) (fmt : Source → Except ParseErr Source) (p : FilePath) : Prop :=
  ∃ src canon, fsRead fs p = some src ∧ fmt src = .ok canon ∧ canon ≠ src

/-- Mode-specific failure condition for a single file `p`. -/
def fileFailsInMode (mode : FmtMode) (fs : FileSystem) (fmt : Source → Except ParseErr Source)
    (p : FilePath) : Prop :=
  match mode with
  | .write => fileMissing fs p ∨ fileParseFails fs fmt p
  | .check => fileMissing fs p ∨ fileParseFails fs fmt p ∨ fileDrifts fs fmt p

/-- Helper: `outcomeToDiag (evalFile ... p)` is `some _` iff `fileFailsInMode ... p`. -/
theorem outcomeToDiag_evalFile_isSome_iff (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (p : FilePath) :
    (outcomeToDiag (evalFile mode fs fmt p)).isSome = true ↔ fileFailsInMode mode fs fmt p := by
  unfold evalFile fileFailsInMode fileMissing fileParseFails fileDrifts
  cases hread : fsRead fs p with
  | none =>
    cases mode <;> simp [outcomeToDiag]
  | some src =>
    cases hfmt : fmt src with
    | error e =>
      cases mode <;> simp [hfmt, outcomeToDiag]
    | ok canon =>
      cases mode with
      | write =>
        simp [hfmt, outcomeToDiag]
      | check =>
        by_cases hEq : canon = src
        · subst hEq
          simp [hfmt, outcomeToDiag]
        · have hbeq : (canon == src) = false := beq_false_of_ne hEq
          simp [hfmt, outcomeToDiag, hbeq, hEq]

/-- Helper: `outcomeToDiag (evalFile ... p) = none` iff `¬ fileFailsInMode ... p`. -/
theorem outcomeToDiag_evalFile_eq_none_iff (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (p : FilePath) :
    outcomeToDiag (evalFile mode fs fmt p) = none ↔ ¬ fileFailsInMode mode fs fmt p := by
  have h := outcomeToDiag_evalFile_isSome_iff mode fs fmt p
  cases hd : outcomeToDiag (evalFile mode fs fmt p) with
  | none =>
    simp [hd] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  | some d =>
    simp [hd] at h
    exact ⟨fun hne => absurd hne (by simp), fun hnf => absurd h hnf⟩

/-- Helper: diagnostic path always equals the evaluated file path. -/
theorem outcomeToDiag_evalFile_path (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (p : FilePath) (d : Diagnostic)
    (h : outcomeToDiag (evalFile mode fs fmt p) = some d) :
    d.path = p := by
  unfold evalFile at h
  cases hread : fsRead fs p with
  | none =>
    simp [hread, outcomeToDiag] at h
    cases h; rfl
  | some src =>
    simp [hread] at h
    cases hfmt : fmt src with
    | error e =>
      simp [hfmt, outcomeToDiag] at h
      cases h; rfl
    | ok canon =>
      simp [hfmt] at h
      cases mode with
      | write =>
        simp [outcomeToDiag] at h
      | check =>
        simp at h
        split at h
        · simp [outcomeToDiag] at h
        · simp [outcomeToDiag] at h
          cases h; rfl

/-- Helper: `collectDiagnostics outcomes = []` iff every outcome produces `none`. -/
theorem collectDiagnostics_eq_nil_iff (outcomes : List FileOutcome) :
    collectDiagnostics outcomes = [] ↔ ∀ o ∈ outcomes, outcomeToDiag o = none := by
  induction outcomes with
  | nil => simp [collectDiagnostics]
  | cons o rest ih =>
    unfold collectDiagnostics
    cases hd : outcomeToDiag o with
    | none =>
      simp [ih, hd]
    | some d =>
      simp [hd]

/-- Helper: `collectDiagnostics (phase1Scan ...)` is non-empty iff some file fails. -/
theorem collectDiagnostics_ne_nil_iff (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) :
    collectDiagnostics (phase1Scan mode fs fmt paths) ≠ [] ↔
      ∃ p ∈ paths, fileFailsInMode mode fs fmt p := by
  constructor
  · intro hne
    induction paths with
    | nil =>
      simp [phase1Scan, collectDiagnostics] at hne
    | cons p rest ih =>
      simp only [phase1Scan, List.map_cons, collectDiagnostics] at hne
      cases hd : outcomeToDiag (evalFile mode fs fmt p) with
      | some d =>
        have hfail : fileFailsInMode mode fs fmt p := by
          rw [← outcomeToDiag_evalFile_isSome_iff]
          simp [hd]
        exact ⟨p, List.Mem.head _, hfail⟩
      | none =>
        simp [hd] at hne
        obtain ⟨q, hq, hfail⟩ := ih hne
        exact ⟨q, List.Mem.tail _ hq, hfail⟩
  · intro ⟨p, hp, hfail⟩ hnil
    rw [collectDiagnostics_eq_nil_iff] at hnil
    have hmem : evalFile mode fs fmt p ∈ phase1Scan mode fs fmt paths :=
      List.mem_map_of_mem hp
    have hnone := hnil _ hmem
    rw [outcomeToDiag_evalFile_eq_none_iff] at hnone
    exact hnone hfail

/-- `execMultiFileFmt` always exits with code `0` or `1`. -/
theorem exitCode_binary (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) :
    (execMultiFileFmt mode fs fmt paths).exitCode = 0 ∨
    (execMultiFileFmt mode fs fmt paths).exitCode = 1 := by
  unfold execMultiFileFmt
  cases h : collectDiagnostics (phase1Scan mode fs fmt paths) with
  | nil =>
    cases mode <;> simp [h]
  | cons d rest =>
    simp [h]

/-- Exit code is `0` iff `collectDiagnostics` is empty. -/
theorem exitCode_eq_zero_iff_diags_nil (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) :
    (execMultiFileFmt mode fs fmt paths).exitCode = 0 ↔
      collectDiagnostics (phase1Scan mode fs fmt paths) = [] := by
  unfold execMultiFileFmt
  cases h : collectDiagnostics (phase1Scan mode fs fmt paths) with
  | nil =>
    cases mode <;> simp [h]
  | cons d rest =>
    simp [h]

/-- **Core D19 Theorem 1 (General Fail-Closed Exit-Code Soundness):**
    `execMultiFileFmt` returns a non-zero exit code **if and only if** at least one file in
    `paths` fails according to `mode`. -/
theorem exitCode_ne_zero_iff_exists_failure (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) :
    (execMultiFileFmt mode fs fmt paths).exitCode ≠ 0 ↔
      ∃ p ∈ paths, fileFailsInMode mode fs fmt p := by
  rw [ne_eq, exitCode_eq_zero_iff_diags_nil]
  exact collectDiagnostics_ne_nil_iff mode fs fmt paths

/-- **Core D19 Theorem 2 (All-OK Exit-Zero Soundness):**
    `execMultiFileFmt` exits `0` **if and only if** every file in `paths` passes `mode`. -/
theorem exitCode_eq_zero_iff_all_ok (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) :
    (execMultiFileFmt mode fs fmt paths).exitCode = 0 ↔
      ∀ p ∈ paths, ¬ fileFailsInMode mode fs fmt p := by
  rw [exitCode_eq_zero_iff_diags_nil, collectDiagnostics_eq_nil_iff]
  constructor
  · intro h p hp
    rw [← outcomeToDiag_evalFile_eq_none_iff]
    exact h _ (List.mem_map_of_mem hp)
  · intro h o ho
    rw [phase1Scan, List.mem_map] at ho
    obtain ⟨p, hp, rfl⟩ := ho
    rw [outcomeToDiag_evalFile_eq_none_iff]
    exact h p hp

/-- **Core D19 Theorem 3 (`fmt --check` Specialization):**
    `zedc fmt --check` exits non-zero iff any file is missing, fails to parse, or drifts. -/
theorem fmt_check_exitCode_ne_zero_iff (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) :
    (execMultiFileFmt .check fs fmt paths).exitCode ≠ 0 ↔
      ∃ p ∈ paths, fileMissing fs p ∨ fileParseFails fs fmt p ∨ fileDrifts fs fmt p := by
  exact exitCode_ne_zero_iff_exists_failure .check fs fmt paths

/-- **Core D19 Theorem 4 (`fmt` Write-Mode Specialization):**
    `zedc fmt` (write mode) exits non-zero iff any file is missing or fails to parse. -/
theorem fmt_write_exitCode_ne_zero_iff (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) :
    (execMultiFileFmt .write fs fmt paths).exitCode ≠ 0 ↔
      ∃ p ∈ paths, fileMissing fs p ∨ fileParseFails fs fmt p := by
  exact exitCode_ne_zero_iff_exists_failure .write fs fmt paths

/-- Non-zero exit code is strictly `1`. -/
theorem exitCode_ne_zero_iff_eq_one (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) :
    (execMultiFileFmt mode fs fmt paths).exitCode ≠ 0 ↔
      (execMultiFileFmt mode fs fmt paths).exitCode = 1 := by
  cases exitCode_binary mode fs fmt paths with
  | inl h0 => simp [h0]
  | inr h1 => simp [h1]

-- ============================================================================
-- Section 4: Zero Partial Writes on Later Parse Error & Transactional Atomicity
-- ============================================================================

/-- **Core D19 Theorem 5 (Zero Partial Writes on Any Failure):**
    Whenever `execMultiFileFmt` exits non-zero, the filesystem is strictly unchanged
    (`finalFs = fs`) and zero paths are written (`writtenPaths = []`). -/
theorem zero_partial_writes_on_any_failure (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath)
    (hfail : (execMultiFileFmt mode fs fmt paths).exitCode ≠ 0) :
    (execMultiFileFmt mode fs fmt paths).finalFs = fs ∧
    (execMultiFileFmt mode fs fmt paths).writtenPaths = [] := by
  unfold execMultiFileFmt at hfail ⊢
  cases h : collectDiagnostics (phase1Scan mode fs fmt paths) with
  | nil =>
    cases mode <;> simp [h] at hfail
  | cons d rest =>
    simp [h]

/-- **Core D19 Theorem 6 (Zero Partial Writes on Later Parse Error):**
    Even when a prefix `prefixPaths` of valid (possibly drifted) files precedes a failing file
    `badPath` (followed by arbitrary `suffixPaths`), `execMultiFileFmt .write` exits `1`,
    commits **zero** writes (`writtenPaths = []`), and leaves the filesystem completely
    unchanged (`finalFs = fs`, and pointwise `∀ q, fsRead finalFs q = fsRead fs q`). -/
theorem zero_partial_writes_on_later_parse_error (fs : FileSystem)
    (fmt : Source → Except ParseErr Source)
    (prefixPaths suffixPaths : List FilePath) (badPath : FilePath)
    (hbad : fileMissing fs badPath ∨ fileParseFails fs fmt badPath) :
    let paths := prefixPaths ++ [badPath] ++ suffixPaths
    let res := execMultiFileFmt .write fs fmt paths
    res.exitCode = 1 ∧
    res.finalFs = fs ∧
    res.writtenPaths = [] ∧
    (∀ q, fsRead res.finalFs q = fsRead fs q) := by
  intro paths res
  have hmem : badPath ∈ paths := by
    simp [paths]
  have hne : res.exitCode ≠ 0 := by
    rw [fmt_write_exitCode_ne_zero_iff]
    exact ⟨badPath, hmem, hbad⟩
  have h1 : res.exitCode = 1 := (exitCode_ne_zero_iff_eq_one .write fs fmt paths).mp hne
  have ⟨hfs, hwr⟩ := zero_partial_writes_on_any_failure .write fs fmt paths hne
  exact ⟨h1, hfs, hwr, fun q => by rw [hfs]⟩

/-- **Core D19 Theorem 7 (`fmt --check` Read-Only Invariant):**
    `fmt --check` NEVER modifies the filesystem and NEVER writes any path, regardless of outcome. -/
theorem check_mode_always_read_only (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) :
    (execMultiFileFmt .check fs fmt paths).finalFs = fs ∧
    (execMultiFileFmt .check fs fmt paths).writtenPaths = [] := by
  unfold execMultiFileFmt
  cases h : collectDiagnostics (phase1Scan .check fs fmt paths) <;> simp [h]

/-- Helper: when every file in `paths` passes `.write` mode, `collectStagedWrites` writes
    every path in `paths` in exact order. -/
theorem collectStagedWrites_paths_of_write_ok (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath)
    (hok : ∀ p ∈ paths, ¬ fileFailsInMode .write fs fmt p) :
    (collectStagedWrites (phase1Scan .write fs fmt paths)).map (·.path) = paths := by
  induction paths with
  | nil => rfl
  | cons p rest ih =>
    have hp : ¬ fileFailsInMode .write fs fmt p := hok p (List.Mem.head _)
    have hrest : ∀ q ∈ rest, ¬ fileFailsInMode .write fs fmt q :=
      fun q hq => hok q (List.Mem.tail _ hq)
    simp only [phase1Scan, List.map_cons]
    have hev : ∃ canon, evalFile .write fs fmt p = .formatted p (fsRead fs p |>.getD "") canon := by
      unfold evalFile
      cases hread : fsRead fs p with
      | none =>
        exact absurd (Or.inl hread) hp
      | some src =>
        cases hfmt : fmt src with
        | error e =>
          exact absurd (Or.inr ⟨src, e, hread, hfmt⟩) hp
        | ok canon =>
          exact ⟨canon, by simp [hfmt]⟩
    obtain ⟨canon, hcanon⟩ := hev
    rw [hcanon]
    simp only [collectStagedWrites, List.map_cons]
    have hih := ih hrest
    unfold phase1Scan at hih
    rw [hih]

/-- **Core D19 Theorem 8 (All-or-Nothing Write Atomicity):**
    In `.write` mode, EITHER every file in `paths` succeeds and is written (`exitCode = 0` and
    `writtenPaths = paths`), OR at least one file fails and ZERO files are written (`exitCode = 1`,
    `finalFs = fs`, `writtenPaths = []`). No partial-write state is reachable. -/
theorem write_mode_all_or_nothing (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) :
    let res := execMultiFileFmt .write fs fmt paths
    (res.exitCode = 0 ∧ res.writtenPaths = paths) ∨
    (res.exitCode = 1 ∧ res.finalFs = fs ∧ res.writtenPaths = []) := by
  intro res
  by_cases h0 : res.exitCode = 0
  · left
    refine ⟨h0, ?_⟩
    have hok : ∀ p ∈ paths, ¬ fileFailsInMode .write fs fmt p :=
      (exitCode_eq_zero_iff_all_ok .write fs fmt paths).mp h0
    have hnil : collectDiagnostics (phase1Scan .write fs fmt paths) = [] :=
      (exitCode_eq_zero_iff_diags_nil .write fs fmt paths).mp h0
    have hwr : res.writtenPaths = (collectStagedWrites (phase1Scan .write fs fmt paths)).map (·.path) := by
      simp [res, execMultiFileFmt, hnil]
    rw [hwr]
    exact collectStagedWrites_paths_of_write_ok fs fmt paths hok
  · right
    have h1 := (exitCode_ne_zero_iff_eq_one .write fs fmt paths).mp h0
    have ⟨hfs, hwr⟩ := zero_partial_writes_on_any_failure .write fs fmt paths h0
    exact ⟨h1, hfs, hwr⟩

/-- Helper: `applyWrites` never changes `fsRead` for any path not in the write list. -/
theorem fsRead_applyWrites_of_not_mem (fs : FileSystem) (writes : List StagedWrite) (q : FilePath)
    (hnot : ∀ w ∈ writes, w.path ≠ q) :
    fsRead (applyWrites fs writes) q = fsRead fs q := by
  induction writes generalizing fs with
  | nil => rfl
  | cons w rest ih =>
    have hw : w.path ≠ q := hnot w (List.Mem.head _)
    have hrest : ∀ u ∈ rest, u.path ≠ q := fun u hu => hnot u (List.Mem.tail _ hu)
    simp only [applyWrites]
    rw [ih (fsWrite fs w.path w.canonical) hrest]
    exact fsRead_fsWrite_other fs w.path q w.canonical hw

/-- Helper: every path in `collectStagedWrites (phase1Scan .write fs fmt paths)` belongs to `paths`. -/
theorem mem_paths_of_mem_collectStagedWrites (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) (w : StagedWrite)
    (hw : w ∈ collectStagedWrites (phase1Scan .write fs fmt paths)) :
    w.path ∈ paths := by
  induction paths with
  | nil =>
    simp [phase1Scan, collectStagedWrites] at hw
  | cons p rest ih =>
    simp only [phase1Scan, List.map_cons] at hw
    cases hread : fsRead fs p with
    | none =>
      have hev : evalFile .write fs fmt p = .ioErr p := by simp [evalFile, hread]
      rw [hev] at hw
      simp only [collectStagedWrites] at hw
      exact List.Mem.tail _ (ih hw)
    | some src =>
      cases hfmt : fmt src with
      | error e =>
        have hev : evalFile .write fs fmt p = .parseErr p e := by simp [evalFile, hread, hfmt]
        rw [hev] at hw
        simp only [collectStagedWrites] at hw
        exact List.Mem.tail _ (ih hw)
      | ok canon =>
        have hev : evalFile .write fs fmt p = .formatted p src canon := by
          simp [evalFile, hread, hfmt]
        rw [hev] at hw
        simp only [collectStagedWrites, List.mem_cons] at hw
        cases hw with
        | inl heq =>
          subst heq
          exact List.Mem.head _
        | inr htail =>
          exact List.Mem.tail _ (ih htail)

/-- **Core D19 Theorem 9 (Frame Property):**
    No file outside `paths` is ever modified by `execMultiFileFmt` in either mode. -/
theorem frame_property (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath)
    (q : FilePath) (hnot : q ∉ paths) :
    fsRead (execMultiFileFmt mode fs fmt paths).finalFs q = fsRead fs q := by
  unfold execMultiFileFmt
  cases h : collectDiagnostics (phase1Scan mode fs fmt paths) with
  | nil =>
    cases mode with
    | check => simp [h]
    | write =>
      simp only [h, List.isEmpty_nil, ↓reduceIte]
      apply fsRead_applyWrites_of_not_mem
      intro w hw heq
      have hmem := mem_paths_of_mem_collectStagedWrites fs fmt paths w hw
      rw [heq] at hmem
      exact hnot hmem
  | cons d rest =>
    simp [h]

/-- Helper: if all staged writes for path `p` write the same canonical string `canon`, and at least
    one write for `p` is in `writes`, then `fsRead (applyWrites fs writes) p = some canon`. -/
theorem fsRead_applyWrites_of_consistent (fs : FileSystem) (writes : List StagedWrite)
    (p : FilePath) (canon : Source)
    (hexists : ∃ w ∈ writes, w.path = p)
    (hcons : ∀ w ∈ writes, w.path = p → w.canonical = canon) :
    fsRead (applyWrites fs writes) p = some canon := by
  induction writes generalizing fs with
  | nil =>
    obtain ⟨w, hw, _⟩ := hexists
    cases hw
  | cons w rest ih =>
    simp only [applyWrites]
    by_cases hrest : ∃ u ∈ rest, u.path = p
    · exact ih (fsWrite fs w.path w.canonical) hrest (fun u hu => hcons u (List.Mem.tail _ hu))
    · have hwp : w.path = p := by
        obtain ⟨u, hu, hup⟩ := hexists
        cases hu with
        | head => exact hup
        | tail _ hmem => exact absurd ⟨u, hmem, hup⟩ hrest
      have hwc : w.canonical = canon := hcons w (List.Mem.head _) hwp
      have hnotrest : ∀ u ∈ rest, u.path ≠ p := fun u hu hup => hrest ⟨u, hu, hup⟩
      rw [fsRead_applyWrites_of_not_mem (fsWrite fs w.path w.canonical) rest p hnotrest]
      rw [hwp, hwc]
      exact fsRead_fsWrite_same fs p canon

/-- Helper: every staged write from `phase1Scan .write fs fmt paths` matches `fsRead` and `fmt`. -/
theorem stagedWrite_spec (fs : FileSystem) (fmt : Source → Except ParseErr Source)
    (paths : List FilePath) (w : StagedWrite)
    (hw : w ∈ collectStagedWrites (phase1Scan .write fs fmt paths)) :
    ∃ src, fsRead fs w.path = some src ∧ fmt src = .ok w.canonical := by
  induction paths with
  | nil =>
    simp [phase1Scan, collectStagedWrites] at hw
  | cons p rest ih =>
    simp only [phase1Scan, List.map_cons] at hw
    cases hread : fsRead fs p with
    | none =>
      have hev : evalFile .write fs fmt p = .ioErr p := by simp [evalFile, hread]
      rw [hev] at hw
      simp only [collectStagedWrites] at hw
      exact ih hw
    | some src =>
      cases hfmt : fmt src with
      | error e =>
        have hev : evalFile .write fs fmt p = .parseErr p e := by simp [evalFile, hread, hfmt]
        rw [hev] at hw
        simp only [collectStagedWrites] at hw
        exact ih hw
      | ok canon =>
        have hev : evalFile .write fs fmt p = .formatted p src canon := by
          simp [evalFile, hread, hfmt]
        rw [hev] at hw
        simp only [collectStagedWrites, List.mem_cons] at hw
        cases hw with
        | inl heq =>
          subst heq
          exact ⟨src, hread, hfmt⟩
        | inr htail =>
          exact ih htail

/-- Helper: if `p ∈ paths` and `fsRead fs p = some src` and `fmt src = .ok canon`, then
    `{ path := p, canonical := canon }` appears in `collectStagedWrites`. -/
theorem mem_collectStagedWrites_of_ok (fs : FileSystem) (fmt : Source → Except ParseErr Source)
    (paths : List FilePath) (p : FilePath) (src canon : Source)
    (hp : p ∈ paths) (hread : fsRead fs p = some src) (hfmt : fmt src = .ok canon) :
    { path := p, canonical := canon } ∈ collectStagedWrites (phase1Scan .write fs fmt paths) := by
  induction paths with
  | nil => cases hp
  | cons q rest ih =>
    simp only [phase1Scan, List.map_cons]
    cases hp with
    | head =>
      have hev : evalFile .write fs fmt p = .formatted p src canon := by
        simp [evalFile, hread, hfmt]
      rw [hev]
      simp [collectStagedWrites]
    | tail _ hmem =>
      cases hq : fsRead fs q with
      | none =>
        have hev : evalFile .write fs fmt q = .ioErr q := by simp [evalFile, hq]
        rw [hev]
        simp only [collectStagedWrites]
        exact ih hmem
      | some qsrc =>
        cases hqf : fmt qsrc with
        | error e =>
          have hev : evalFile .write fs fmt q = .parseErr q e := by simp [evalFile, hq, hqf]
          rw [hev]
          simp only [collectStagedWrites]
          exact ih hmem
        | ok qcanon =>
          have hev : evalFile .write fs fmt q = .formatted q qsrc qcanon := by
            simp [evalFile, hq, hqf]
          rw [hev]
          simp only [collectStagedWrites, List.mem_cons]
          exact Or.inr (ih hmem)

/-- **Core D19 Theorem 10 (Post-Commit Target Contents):**
    When `execMultiFileFmt .write fs fmt paths` exits `0`, every `p ∈ paths` holds its
    exact canonical formatted source in `res.finalFs`. -/
theorem write_mode_updates_target_on_success (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath)
    (h0 : (execMultiFileFmt .write fs fmt paths).exitCode = 0)
    (p : FilePath) (hp : p ∈ paths) :
    ∃ src canon, fsRead fs p = some src ∧ fmt src = .ok canon ∧
      fsRead (execMultiFileFmt .write fs fmt paths).finalFs p = some canon := by
  have hok := (exitCode_eq_zero_iff_all_ok .write fs fmt paths).mp h0 p hp
  have hnil := (exitCode_eq_zero_iff_diags_nil .write fs fmt paths).mp h0
  cases hread : fsRead fs p with
  | none =>
    exact absurd (Or.inl hread) hok
  | some src =>
    cases hfmt : fmt src with
    | error e =>
      exact absurd (Or.inr ⟨src, e, hread, hfmt⟩) hok
    | ok canon =>
      refine ⟨src, canon, rfl, hfmt, ?_⟩
      have hfinal : (execMultiFileFmt .write fs fmt paths).finalFs =
          applyWrites fs (collectStagedWrites (phase1Scan .write fs fmt paths)) := by
        simp [execMultiFileFmt, hnil]
      rw [hfinal]
      apply fsRead_applyWrites_of_consistent
      · exact ⟨{ path := p, canonical := canon },
          mem_collectStagedWrites_of_ok fs fmt paths p src canon hp hread hfmt, rfl⟩
      · intro w hw hwp
        obtain ⟨src', hread', hfmt'⟩ := stagedWrite_spec fs fmt paths w hw
        rw [hwp, hread] at hread'
        injection hread' with hsrc
        subst hsrc
        rw [hfmt] at hfmt'
        injection hfmt' with hc
        exact hc.symm

-- ============================================================================
-- Section 5: Non-Short-Circuiting Diagnostic Completeness & Batch Composition
-- ============================================================================

/-- `diagnostics` is empty iff `exitCode = 0`. -/
theorem diagnostics_empty_iff_exit_zero (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) :
    (execMultiFileFmt mode fs fmt paths).diagnostics = [] ↔
      (execMultiFileFmt mode fs fmt paths).exitCode = 0 := by
  unfold execMultiFileFmt
  cases h : collectDiagnostics (phase1Scan mode fs fmt paths) with
  | nil =>
    cases mode <;> simp [h]
  | cons d rest =>
    simp [h]

/-- `collectDiagnostics` distributes over list append, preserving exact order. -/
theorem collectDiagnostics_append (xs ys : List FileOutcome) :
    collectDiagnostics (xs ++ ys) = collectDiagnostics xs ++ collectDiagnostics ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, collectDiagnostics]
    cases outcomeToDiag x with
    | none => exact ih
    | some d => simp [ih]

/-- Phase 1 diagnostic collection distributes over batch concatenation `xs ++ ys`. -/
theorem phase1_diagnostics_append (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (xs ys : List FilePath) :
    collectDiagnostics (phase1Scan mode fs fmt (xs ++ ys)) =
      collectDiagnostics (phase1Scan mode fs fmt xs) ++
      collectDiagnostics (phase1Scan mode fs fmt ys) := by
  simp [phase1Scan, List.map_append, collectDiagnostics_append]

/-- **Theorem 11 (Batch Concatenation Exit-Zero Conjunction):**
    A concatenated batch `xs ++ ys` exits `0` iff BOTH `xs` and `ys` exit `0`. -/
theorem batch_append_exit_zero_iff (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (xs ys : List FilePath) :
    (execMultiFileFmt mode fs fmt (xs ++ ys)).exitCode = 0 ↔
      (execMultiFileFmt mode fs fmt xs).exitCode = 0 ∧
      (execMultiFileFmt mode fs fmt ys).exitCode = 0 := by
  rw [exitCode_eq_zero_iff_diags_nil, exitCode_eq_zero_iff_diags_nil,
      exitCode_eq_zero_iff_diags_nil, phase1_diagnostics_append]
  exact List.append_eq_nil_iff

/-- **Theorem 12 (Non-Short-Circuiting Diagnostic Completeness):**
    A path `p` appears in `res.diagnostics.map Diagnostic.path` **if and only if**
    `p ∈ paths` and `p` fails in `mode`. -/
theorem diagnostics_path_mem_iff (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) (p : FilePath) :
    p ∈ (execMultiFileFmt mode fs fmt paths).diagnostics.map Diagnostic.path ↔
      p ∈ paths ∧ fileFailsInMode mode fs fmt p := by
  have hdiags : (execMultiFileFmt mode fs fmt paths).diagnostics =
      collectDiagnostics (phase1Scan mode fs fmt paths) := by
    unfold execMultiFileFmt
    cases h : collectDiagnostics (phase1Scan mode fs fmt paths) with
    | nil => cases mode <;> simp [h]
    | cons d rest => simp [h]
  rw [hdiags]
  clear hdiags
  induction paths with
  | nil =>
    simp [phase1Scan, collectDiagnostics]
  | cons q rest ih =>
    have hcons : phase1Scan mode fs fmt (q :: rest) =
        evalFile mode fs fmt q :: phase1Scan mode fs fmt rest := rfl
    rw [hcons]
    simp only [collectDiagnostics]
    cases hd : outcomeToDiag (evalFile mode fs fmt q) with
    | none =>
      have hqok : ¬ fileFailsInMode mode fs fmt q :=
        (outcomeToDiag_evalFile_eq_none_iff mode fs fmt q).mp hd
      constructor
      · intro hmem
        obtain ⟨hm, hf⟩ := ih.mp hmem
        exact ⟨List.Mem.tail _ hm, hf⟩
      · intro ⟨hm, hf⟩
        cases hm with
        | head =>
          exact absurd hf hqok
        | tail _ htail =>
          exact ih.mpr ⟨htail, hf⟩
    | some d =>
      have hdp : d.path = q := outcomeToDiag_evalFile_path mode fs fmt q d hd
      have hqfail : fileFailsInMode mode fs fmt q := by
        rw [← outcomeToDiag_evalFile_isSome_iff]
        simp [hd]
      simp only [List.map_cons, List.mem_cons, hdp]
      constructor
      · intro h
        cases h with
        | inl heq =>
          subst heq
          exact ⟨Or.inl rfl, hqfail⟩
        | inr htail =>
          obtain ⟨hm, hf⟩ := ih.mp htail
          exact ⟨Or.inr hm, hf⟩
      · intro ⟨hm, hf⟩
        cases hm with
        | inl heq =>
          exact Or.inl heq
        | inr htail =>
          exact Or.inr (ih.mpr ⟨htail, hf⟩)

-- ============================================================================
-- Section 6: Formatter Idempotence & `fmt` → `fmt --check` Round-Trip Preservation
-- ============================================================================

/-- A canonical formatter is idempotent when formatting an already-formatted output
    succeeds and returns the exact same string. -/
def FmtIdempotent (fmt : Source → Except ParseErr Source) : Prop :=
  ∀ src canon, fmt src = .ok canon → fmt canon = .ok canon

/-- **Theorem 13 (`fmt` → `fmt --check` Round-Trip Preservation):**
    If `fmt` is idempotent and `execMultiFileFmt .write fs fmt paths` exits `0`, then
    immediately running `execMultiFileFmt .check` on the resulting filesystem exits `0`
    with zero diagnostics and leaves the filesystem untouched. -/
theorem write_then_check_exits_zero (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (hidem : FmtIdempotent fmt)
    (paths : List FilePath)
    (h0 : (execMultiFileFmt .write fs fmt paths).exitCode = 0) :
    let fs1 := (execMultiFileFmt .write fs fmt paths).finalFs
    let chk := execMultiFileFmt .check fs1 fmt paths
    chk.exitCode = 0 ∧ chk.diagnostics = [] ∧ chk.finalFs = fs1 := by
  intro fs1 chk
  have hchk0 : chk.exitCode = 0 := by
    rw [exitCode_eq_zero_iff_all_ok]
    intro p hp hfail
    obtain ⟨src, canon, _, hfmt, hread1⟩ :=
      write_mode_updates_target_on_success fs fmt paths h0 p hp
    have hfmt_idem : fmt canon = .ok canon := hidem src canon hfmt
    rcases hfail with hmiss | ⟨s, e, hr, he⟩ | ⟨s, c, hr, hc, hne⟩
    · unfold fileMissing at hmiss
      change fsRead (execMultiFileFmt .write fs fmt paths).finalFs p = none at hmiss
      rw [hread1] at hmiss; cases hmiss
    · change fsRead (execMultiFileFmt .write fs fmt paths).finalFs p = some s at hr
      rw [hread1] at hr; injection hr with hs; subst hs
      rw [hfmt_idem] at he; cases he
    · change fsRead (execMultiFileFmt .write fs fmt paths).finalFs p = some s at hr
      rw [hread1] at hr; injection hr with hs; subst hs
      rw [hfmt_idem] at hc; injection hc with hcc; exact hne hcc.symm
  have hdiags := (diagnostics_empty_iff_exit_zero .check fs1 fmt paths).mpr hchk0
  have hro := (check_mode_always_read_only fs1 fmt paths).1
  exact ⟨hchk0, hdiags, hro⟩

/-- **Theorem 14 (Double `fmt` Write Idempotence):**
    Running `execMultiFileFmt .write` a second time on a valid batch succeeds (`exitCode = 0`)
    and produces the exact same file contents at every path `q` as the first pass. -/
theorem write_twice_idempotent (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (hidem : FmtIdempotent fmt)
    (paths : List FilePath)
    (h0 : (execMultiFileFmt .write fs fmt paths).exitCode = 0) :
    let res1 := execMultiFileFmt .write fs fmt paths
    let res2 := execMultiFileFmt .write res1.finalFs fmt paths
    res2.exitCode = 0 ∧ ∀ q, fsRead res2.finalFs q = fsRead res1.finalFs q := by
  intro res1 res2
  have h2 : res2.exitCode = 0 := by
    rw [exitCode_eq_zero_iff_all_ok]
    intro p hp hfail
    obtain ⟨src, canon, _, hfmt, hread1⟩ :=
      write_mode_updates_target_on_success fs fmt paths h0 p hp
    have hfmt_idem := hidem src canon hfmt
    rcases hfail with hmiss | ⟨s, e, hr, he⟩
    · unfold fileMissing at hmiss
      change fsRead (execMultiFileFmt .write fs fmt paths).finalFs p = none at hmiss
      rw [hread1] at hmiss; cases hmiss
    · change fsRead (execMultiFileFmt .write fs fmt paths).finalFs p = some s at hr
      rw [hread1] at hr; injection hr with hs; subst hs
      rw [hfmt_idem] at he; cases he
  refine ⟨h2, fun q => ?_⟩
  by_cases hq : q ∈ paths
  · obtain ⟨src1, canon1, _, hfmt1, hread1⟩ :=
      write_mode_updates_target_on_success fs fmt paths h0 q hq
    obtain ⟨src2, canon2, hread2_pre, hfmt2, hread2⟩ :=
      write_mode_updates_target_on_success res1.finalFs fmt paths h2 q hq
    change fsRead (execMultiFileFmt .write fs fmt paths).finalFs q = some src2 at hread2_pre
    rw [hread1] at hread2_pre
    injection hread2_pre with hs
    subst hs
    have hfmt_idem := hidem src1 canon1 hfmt1
    rw [hfmt_idem] at hfmt2
    injection hfmt2 with hc
    rw [hread2, hread1, hc]
  · exact frame_property .write res1.finalFs fmt paths q hq

-- ============================================================================
-- Section 7: Variadic CLI Argument Parsing (`parseFmtMultiArgs`) & End-to-End `runCliFmt`
-- ============================================================================

/-- Parsed options for `zedc fmt [--check] [--dot-assign] <in.zed> [more.zed...]`. -/
structure FmtCliOpts where
  paths : List FilePath
  mode : FmtMode
  dotAssign : Bool
  deriving Repr, DecidableEq

/-- CLI argument parsing error for `zedc fmt`. -/
inductive CliUsageErr where
  | missingPaths
  | unknownFlag (flag : String)
  deriving Repr, DecidableEq

/-- Returns `true` iff `tok` starts with `'-'` (kernel-reducible for `decide`). -/
def isFlagTok (tok : String) : Bool :=
  match tok.toList with
  | '-' :: _ => true
  | _ => false

/-- Tail-recursive argument scanner mirroring `stage1_driver/cli_test_discover.zed:parse_fmt_multi_args`. -/
def parseFmtArgsLoop : List String → List FilePath → Bool → Bool → Except CliUsageErr FmtCliOpts
  | [], pathsRev, chk, dot =>
    if pathsRev.isEmpty then .error .missingPaths
    else .ok { paths := pathsRev.reverse, mode := if chk then .check else .write, dotAssign := dot }
  | tok :: rest, pathsRev, chk, dot =>
    if tok == "--check" then
      parseFmtArgsLoop rest pathsRev true dot
    else if tok == "--dot-assign" then
      parseFmtArgsLoop rest pathsRev chk true
    else if isFlagTok tok then
      .error (.unknownFlag tok)
    else
      parseFmtArgsLoop rest (tok :: pathsRev) chk dot

/-- Top-level variadic `fmt` CLI argument parser. -/
def parseFmtMultiArgs (args : List String) : Except CliUsageErr FmtCliOpts :=
  parseFmtArgsLoop args [] false false

/-- End-to-end CLI execution outcome combining argument parsing with two-phase formatting. -/
structure CliFmtResult where
  exitCode : Nat
  finalFs : FileSystem
  writtenPaths : List FilePath
  usageErr : Option CliUsageErr
  diagnostics : List Diagnostic
  deriving Repr, DecidableEq

/-- End-to-end `zedc fmt` CLI entrypoint. Usage errors exit `2` with zero filesystem writes. -/
def runCliFmt (args : List String) (fs : FileSystem) (fmt : Source → Except ParseErr Source) :
    CliFmtResult :=
  match parseFmtMultiArgs args with
  | .error ue =>
    { exitCode := 2
      finalFs := fs
      writtenPaths := []
      usageErr := some ue
      diagnostics := [] }
  | .ok opts =>
    let res := execMultiFileFmt opts.mode fs fmt opts.paths
    { exitCode := res.exitCode
      finalFs := res.finalFs
      writtenPaths := res.writtenPaths
      usageErr := none
      diagnostics := res.diagnostics }

/-- Helper: `parseFmtArgsLoop` never returns an empty `paths` list on `.ok`. -/
theorem parseFmtArgsLoop_paths_nonempty (args : List String) (pathsRev : List FilePath)
    (chk dot : Bool) (opts : FmtCliOpts)
    (h : parseFmtArgsLoop args pathsRev chk dot = .ok opts) :
    opts.paths ≠ [] := by
  induction args generalizing pathsRev chk dot with
  | nil =>
    unfold parseFmtArgsLoop at h
    split at h
    · cases h
    · rename_i hne
      injection h with heq
      rw [← heq]
      simp only [ne_eq, List.reverse_eq_nil_iff]
      intro hnil
      simp [hnil] at hne
  | cons tok rest ih =>
    unfold parseFmtArgsLoop at h
    split at h
    · exact ih pathsRev true dot h
    · split at h
      · exact ih pathsRev chk true h
      · split at h
        · cases h
        · exact ih (tok :: pathsRev) chk dot h

/-- `parseFmtMultiArgs` guarantees a non-empty variadic file list on `.ok`. -/
theorem parseFmtMultiArgs_paths_nonempty (args : List String) (opts : FmtCliOpts)
    (h : parseFmtMultiArgs args = .ok opts) :
    opts.paths ≠ [] :=
  parseFmtArgsLoop_paths_nonempty args [] false false opts h

/-- Helper: `parseFmtArgsLoop` sets `mode = .check` iff `chk = true` or `"--check" ∈ args`. -/
theorem parseFmtArgsLoop_mode_check_iff (args : List String) (pathsRev : List FilePath)
    (chk dot : Bool) (opts : FmtCliOpts)
    (h : parseFmtArgsLoop args pathsRev chk dot = .ok opts) :
    opts.mode = .check ↔ (chk = true ∨ "--check" ∈ args) := by
  induction args generalizing pathsRev chk dot with
  | nil =>
    unfold parseFmtArgsLoop at h
    split at h
    · cases h
    · injection h with heq
      rw [← heq]
      cases chk <;> simp
  | cons tok rest ih =>
    unfold parseFmtArgsLoop at h
    split at h
    · rename_i htok
      have htokEq : tok = "--check" := eq_of_beq htok
      have hih := ih pathsRev true dot h
      rw [hih]
      simp [htokEq]
    · split at h
      · rename_i hnotchk hdot
        have hdotEq : tok = "--dot-assign" := eq_of_beq hdot
        have hih := ih pathsRev chk true h
        rw [hih]
        simp [hdotEq]
      · split at h
        · cases h
        · rename_i hnotchk _ _
          have hne : tok ≠ "--check" := fun heq => hnotchk (by simp [heq])
          have hih := ih (tok :: pathsRev) chk dot h
          rw [hih]
          simp [hne.symm]

/-- `parseFmtMultiArgs` selects `.check` mode iff `"--check"` appears anywhere in `args`. -/
theorem parseFmtMultiArgs_check_mode_iff (args : List String) (opts : FmtCliOpts)
    (h : parseFmtMultiArgs args = .ok opts) :
    opts.mode = .check ↔ "--check" ∈ args := by
  have h1 := parseFmtArgsLoop_mode_check_iff args [] false false opts h
  simpa using h1

/-- **Master Theorem 15 (End-to-End `runCliFmt` Fail-Closed & Zero-Partial-Write Soundness):**
    For any CLI argument list `args`, filesystem `fs`, and canonical formatter `fmt`:
    1. If `runCliFmt` exits non-zero (for ANY reason: usage error, missing file, parse error,
       or formatting drift in `--check` mode), `finalFs = fs` and `writtenPaths = []`.
    2. If `parseFmtMultiArgs args = .ok opts`, then `exitCode ≠ 0 ↔ ∃ p ∈ opts.paths, fileFailsInMode opts.mode fs fmt p`.
    3. If `parseFmtMultiArgs args = .error ue`, then `exitCode = 2` (non-zero) and `finalFs = fs`. -/
theorem runCliFmt_master_soundness (args : List String) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) :
    let r := runCliFmt args fs fmt
    (r.exitCode ≠ 0 → r.finalFs = fs ∧ r.writtenPaths = []) ∧
    (∀ opts, parseFmtMultiArgs args = .ok opts →
      (r.exitCode ≠ 0 ↔ ∃ p ∈ opts.paths, fileFailsInMode opts.mode fs fmt p)) ∧
    (∀ ue, parseFmtMultiArgs args = .error ue →
      r.exitCode = 2 ∧ r.finalFs = fs ∧ r.writtenPaths = []) := by
  intro r
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    cases hp : parseFmtMultiArgs args with
    | error ue =>
      simp [r, runCliFmt, hp]
    | ok opts =>
      simp only [r, runCliFmt, hp] at hne ⊢
      exact zero_partial_writes_on_any_failure opts.mode fs fmt opts.paths hne
  · intro opts hp
    simp only [r, runCliFmt, hp]
    exact exitCode_ne_zero_iff_exists_failure opts.mode fs fmt opts.paths
  · intro ue hp
    simp [r, runCliFmt, hp]

-- ============================================================================
-- Section 8: Concrete Executable Canonical Formatter & Negative Counterexamples
-- ============================================================================

/-- Concrete executable toy canonical formatter for Zed source snippets:
    - Rejects `"SYNTAX_ERR"` with `ParseErr.syntaxErr 1 "unexpected token"`.
    - Rejects `"UNCLOSED"` with `ParseErr.unclosedDelim "{"`.
    - Canonicalizes `"x=1"` → `"x = 1;"`, `"y=2"` → `"y = 2;"`, `"z=3"` → `"z = 3;"`.
    - Leaves all other inputs unchanged (already canonical). -/
def toyFmt (src : Source) : Except ParseErr Source :=
  if src == "SYNTAX_ERR" then .error (.syntaxErr 1 "unexpected token")
  else if src == "UNCLOSED" then .error (.unclosedDelim "{")
  else if src == "x=1" then .ok "x = 1;"
  else if src == "y=2" then .ok "y = 2;"
  else if src == "z=3" then .ok "z = 3;"
  else .ok src

/-- Proof that `toyFmt` is idempotent. -/
theorem toyFmt_idempotent : FmtIdempotent toyFmt := by
  intro src canon h
  unfold toyFmt at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · injection h with hc; subst hc; rfl
      · split at h
        · injection h with hc; subst hc; rfl
        · split at h
          · injection h with hc; subst hc; rfl
          · injection h with hc; subst hc
            rename_i h1 h2 h3 h4 h5
            unfold toyFmt
            simp [h1, h2, h3, h4, h5]

/-- Shared test filesystem with clean, drifted, and unparseable files. -/
def sampleFs : FileSystem :=
  [ ("clean.zed", "x = 1;")
  , ("drift1.zed", "x=1")
  , ("drift2.zed", "y=2")
  , ("broken.zed", "SYNTAX_ERR")
  , ("unclosed.zed", "UNCLOSED")
  , ("untouched.zed", "z=3") ]

-- ----------------------------------------------------------------------------
-- Negative Counterexample 1: Pre-D19 First-File-Only Bug (`paths.head?`)
-- ----------------------------------------------------------------------------

/-- Buggy pre-D19 implementation that inspects only the first path in `paths` and
    silently ignores `paths[1..]`. -/
def buggyFirstFileOnly (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) (paths : List FilePath) : BatchOutcome :=
  match paths with
  | [] => execMultiFileFmt mode fs fmt []
  | p :: _ => execMultiFileFmt mode fs fmt [p]

/-- **Negative Counterexample 1a:** `buggyFirstFileOnly` falsely exits `0` on
    `["clean.zed", "drift1.zed"]` in `--check` mode, missing drift in file 2,
    whereas `execMultiFileFmt` exits `1`. -/
theorem counterexample_first_file_only_misses_drift :
    (buggyFirstFileOnly .check sampleFs toyFmt ["clean.zed", "drift1.zed"]).exitCode = 0 ∧
    (execMultiFileFmt .check sampleFs toyFmt ["clean.zed", "drift1.zed"]).exitCode = 1 := by
  decide

/-- **Negative Counterexample 1b:** `buggyFirstFileOnly` falsely exits `0` on
    `["clean.zed", "broken.zed"]` in `write` mode, silently ignoring the parse error
    in file 2, whereas `execMultiFileFmt` exits `1`. -/
theorem counterexample_first_file_only_misses_parse_error :
    (buggyFirstFileOnly .write sampleFs toyFmt ["clean.zed", "broken.zed"]).exitCode = 0 ∧
    (execMultiFileFmt .write sampleFs toyFmt ["clean.zed", "broken.zed"]).exitCode = 1 := by
  decide

-- ----------------------------------------------------------------------------
-- Negative Counterexample 2: Eager Single-Pass Streaming Write-Before-Validate Bug
-- ----------------------------------------------------------------------------

/-- Buggy single-pass write runner that writes each formatted file directly to `fs`
    before validating later files in `paths`. -/
def buggyEagerWriteLoop (fmt : Source → Except ParseErr Source) :
    FileSystem → List FilePath → List FilePath → List Diagnostic → BatchOutcome
  | fs, [], writtenRev, diagsRev =>
    { exitCode := if diagsRev.isEmpty then 0 else 1
      finalFs := fs
      writtenPaths := writtenRev.reverse
      diagnostics := diagsRev.reverse
      fileOutcomes := [] }
  | fs, p :: rest, writtenRev, diagsRev =>
    match fsRead fs p with
    | none =>
      buggyEagerWriteLoop fmt fs rest writtenRev (.ioErr p :: diagsRev)
    | some src =>
      match fmt src with
      | .error e =>
        buggyEagerWriteLoop fmt fs rest writtenRev (.parseErr p e :: diagsRev)
      | .ok canon =>
        -- BUG: mutates `fs` immediately before validating `rest`!
        buggyEagerWriteLoop fmt (fsWrite fs p canon) rest (p :: writtenRev) diagsRev

def buggyEagerWrite (fs : FileSystem) (fmt : Source → Except ParseErr Source)
    (paths : List FilePath) : BatchOutcome :=
  buggyEagerWriteLoop fmt fs paths [] []

/-- **Negative Counterexample 2 (Partial Write Corruption on Later Parse Error):**
    On `["drift1.zed", "broken.zed"]`, `buggyEagerWrite` exits `1` YET corrupts disk state
    with a partial write to `"drift1.zed"` (`"x = 1;" ≠ "x=1"`), violating transactional
    atomicity. In contrast, `execMultiFileFmt .write` exits `1` with ZERO writes and
    preserves `"drift1.zed"` verbatim (`"x=1"`). -/
theorem counterexample_eager_write_causes_partial_write :
    let buggy := buggyEagerWrite sampleFs toyFmt ["drift1.zed", "broken.zed"]
    let sound := execMultiFileFmt .write sampleFs toyFmt ["drift1.zed", "broken.zed"]
    buggy.exitCode = 1 ∧
    buggy.writtenPaths = ["drift1.zed"] ∧
    fsRead buggy.finalFs "drift1.zed" = some "x = 1;" ∧
    fsRead buggy.finalFs "drift1.zed" ≠ fsRead sampleFs "drift1.zed" ∧
    sound.exitCode = 1 ∧
    sound.writtenPaths = [] ∧
    sound.finalFs = sampleFs ∧
    fsRead sound.finalFs "drift1.zed" = some "x=1" := by
  decide

-- ----------------------------------------------------------------------------
-- Negative Counterexample 3: Short-Circuiting Diagnostic Loss Bug
-- ----------------------------------------------------------------------------

/-- Buggy short-circuiting `--check` runner that stops at the first failing file. -/
def buggyShortCircuitCheck (fs : FileSystem) (fmt : Source → Except ParseErr Source) :
    List FilePath → List Diagnostic
  | [] => []
  | p :: rest =>
    match outcomeToDiag (evalFile .check fs fmt p) with
    | none => buggyShortCircuitCheck fs fmt rest
    | some d => [d]

/-- **Negative Counterexample 3 (Short-Circuiting Drops Later Diagnostics):**
    On `["broken.zed", "drift1.zed", "missing.zed"]`, `buggyShortCircuitCheck` emits only 1
    diagnostic and hides `"drift1.zed"` and `"missing.zed"`, whereas `execMultiFileFmt .check`
    emits all 3 diagnostics in exact input order. -/
theorem counterexample_short_circuit_drops_diagnostics :
    let paths := ["broken.zed", "drift1.zed", "missing.zed"]
    (buggyShortCircuitCheck sampleFs toyFmt paths).length = 1 ∧
    (execMultiFileFmt .check sampleFs toyFmt paths).diagnostics.length = 3 ∧
    (execMultiFileFmt .check sampleFs toyFmt paths).diagnostics.map Diagnostic.path = paths := by
  decide

-- ----------------------------------------------------------------------------
-- Negative Counterexample 4: Overwriting Exit Code with Last File's Status Bug
-- ----------------------------------------------------------------------------

/-- Buggy loop that overwrites `exitCode` with each file's status instead of latching failure. -/
def buggyOverwriteExitLoop (mode : FmtMode) (fs : FileSystem)
    (fmt : Source → Except ParseErr Source) : List FilePath → Nat → Nat
  | [], code => code
  | p :: rest, _ =>
    let code' := if (outcomeToDiag (evalFile mode fs fmt p)).isSome then 1 else 0
    buggyOverwriteExitLoop mode fs fmt rest code'

/-- **Negative Counterexample 4 (Overwriting Exit Code Masks Earlier Failure):**
    On `["broken.zed", "clean.zed"]`, `buggyOverwriteExitLoop` exits `0` because the last file
    is clean, masking the parse error in file 1; `execMultiFileFmt` exits `1`. -/
theorem counterexample_overwrite_exit_masks_earlier_failure :
    buggyOverwriteExitLoop .write sampleFs toyFmt ["broken.zed", "clean.zed"] 0 = 0 ∧
    (execMultiFileFmt .write sampleFs toyFmt ["broken.zed", "clean.zed"]).exitCode = 1 ∧
    buggyOverwriteExitLoop .check sampleFs toyFmt ["drift1.zed", "clean.zed"] 0 = 0 ∧
    (execMultiFileFmt .check sampleFs toyFmt ["drift1.zed", "clean.zed"]).exitCode = 1 := by
  decide

-- ============================================================================
-- Section 9: Concrete Executable Witnesses (`rfl` / `decide`)
-- ============================================================================

/-- Witness 1: All clean files in `--check` mode → exit `0`, 0 diagnostics, fs unchanged. -/
theorem witness_check_all_clean :
    let res := execMultiFileFmt .check sampleFs toyFmt ["clean.zed", "clean.zed"]
    res.exitCode = 0 ∧ res.diagnostics = [] ∧ res.writtenPaths = [] ∧ res.finalFs = sampleFs := by
  decide

/-- Witness 2: Clean then drifted file in `--check` mode → exit `1`, 1 drift diagnostic, fs unchanged. -/
theorem witness_check_later_drift :
    let res := execMultiFileFmt .check sampleFs toyFmt ["clean.zed", "drift1.zed"]
    res.exitCode = 1 ∧
    res.diagnostics = [.drift "drift1.zed"] ∧
    res.writtenPaths = [] ∧
    res.finalFs = sampleFs := by
  decide

/-- Witness 3: Mixed parse error, drift, unclosed delim, and missing file in `--check` mode →
    exit `1`, all 4 diagnostics in exact order, zero writes. -/
theorem witness_check_all_failure_kinds_in_order :
    let res := execMultiFileFmt .check sampleFs toyFmt
      ["clean.zed", "broken.zed", "drift2.zed", "unclosed.zed", "no_such.zed"]
    res.exitCode = 1 ∧
    res.diagnostics =
      [ .parseErr "broken.zed" (.syntaxErr 1 "unexpected token")
      , .drift "drift2.zed"
      , .parseErr "unclosed.zed" (.unclosedDelim "{")
      , .ioErr "no_such.zed" ] ∧
    res.writtenPaths = [] ∧
    res.finalFs = sampleFs := by
  decide

/-- Witness 4: Two valid drifted files followed by a later parse error in `write` mode →
    exit `1`, ZERO partial writes, all files in `sampleFs` remain untouched. -/
theorem witness_write_zero_partial_writes_on_later_parse_error :
    let res := execMultiFileFmt .write sampleFs toyFmt ["drift1.zed", "drift2.zed", "unclosed.zed"]
    res.exitCode = 1 ∧
    res.writtenPaths = [] ∧
    res.finalFs = sampleFs ∧
    fsRead res.finalFs "drift1.zed" = some "x=1" ∧
    fsRead res.finalFs "drift2.zed" = some "y=2" ∧
    res.diagnostics = [.parseErr "unclosed.zed" (.unclosedDelim "{")] := by
  decide

/-- Witness 5: Valid multi-file `write` pass updates all target files, preserves unrelated
    `"untouched.zed"`, and an immediate follow-up `fmt --check` exits `0`. -/
theorem witness_write_success_and_roundtrip_check :
    let paths := ["drift1.zed", "clean.zed", "drift2.zed"]
    let w := execMultiFileFmt .write sampleFs toyFmt paths
    let c := execMultiFileFmt .check w.finalFs toyFmt paths
    w.exitCode = 0 ∧
    w.diagnostics = [] ∧
    w.writtenPaths = paths ∧
    fsRead w.finalFs "drift1.zed" = some "x = 1;" ∧
    fsRead w.finalFs "clean.zed" = some "x = 1;" ∧
    fsRead w.finalFs "drift2.zed" = some "y = 2;" ∧
    fsRead w.finalFs "untouched.zed" = some "z=3" ∧
    c.exitCode = 0 ∧
    c.diagnostics = [] := by
  decide

/-- Witness 6: End-to-end `runCliFmt` with `--check` placed after file paths and `--dot-assign`. -/
theorem witness_cli_variadic_flag_order :
    let r := runCliFmt ["clean.zed", "--dot-assign", "drift1.zed", "--check"] sampleFs toyFmt
    r.exitCode = 1 ∧
    r.usageErr = none ∧
    r.diagnostics = [.drift "drift1.zed"] ∧
    r.writtenPaths = [] ∧
    r.finalFs = sampleFs := by
  decide

/-- Witness 7: End-to-end `runCliFmt` rejects empty path list with exit code `2` and zero writes. -/
theorem witness_cli_empty_paths_rejected :
    let r := runCliFmt ["--check", "--dot-assign"] sampleFs toyFmt
    r.exitCode = 2 ∧
    r.usageErr = some .missingPaths ∧
    r.writtenPaths = [] ∧
    r.finalFs = sampleFs := by
  decide

/-- Witness 8: End-to-end `runCliFmt` rejects unknown flag with exit code `2` and zero writes. -/
theorem witness_cli_unknown_flag_rejected :
    let r := runCliFmt ["--bogus", "drift1.zed"] sampleFs toyFmt
    r.exitCode = 2 ∧
    r.usageErr = some (.unknownFlag "--bogus") ∧
    r.writtenPaths = [] ∧
    r.finalFs = sampleFs := by
  decide

end Zed.W92.ClaudeD19MultifileFmtExitCodeSound
