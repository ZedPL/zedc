/-
  Wave 88 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w88_lean_10_d19_fmt_exit_code`)
  Repository: ZedPL/zedc
  Module: verify/lean/CliMultiFileFmtCheckExitSound.lean

  Multi-file CLI `fmt --check` Exit-Status Aggregation & `zedc run` Dispatch
  Soundness (CLAUDE_AUDIT D19 / E32 / ZED-018):

  Formalizes and machine-proves the complete soundness of:
    1. Multi-file `fmt` / `fmt --check` batch aggregation (`aggregateFmtResults`):
         - Logical disjunction equivalence: non-zero exit status (`= 1`) iff
           ANY file in the batch has a formatting mismatch (`drift`) or file
           error (`fileErr`), and exit `0` iff EVERY file passes cleanly.
         - Complete non-short-circuiting error reporting: every failing file is
           reported in the error list, no clean file is falsely reported, and
           the error count equals the exact failure count.
    2. Canonical-format batch checking (`checkSourceBatch`) & Idempotence:
         - Exit status `1` iff `∃ f ∈ files, f.content ≠ canonFmt f.content`.
         - Exit status `0` iff `∀ f ∈ files, f.content = canonFmt f.content`.
         - Formatting a batch with an idempotent formatter followed by
           `fmt --check` always exits `0`.
    3. Order Independence, Permutation Invariance & Monoid Laws:
         - Exit status is invariant under arbitrary permutations (`BatchPerm`),
           list reversal, append commutation, and arbitrary same-membership
           reordering/duplication (`SameMem`).
         - Homomorphic append law: `exitCode (a ++ b) = max (exitCode a) (exitCode b)`.
         - Monotonicity: prepending a failing file forces exit `1`; prepending
           a clean file is neutral.
    4. CLI Variadic `fmt` Argument Parsing, Shorthand Normalization & `zedc run`
       Dispatch Soundness (D19 / E32):
         - Variadic `parseFmtMultiArgs` preserves all file paths in order,
           rejects unknown flags and empty path lists with exit code `2`.
         - Top-level `--format` / `--check --format` normalization preserves
           flags and trailing file arguments.
         - `zedc run` dispatch enforces target validation (exit `1`),
           compile-error propagation (exit `1`), `--deny-warnings` enforcement
           (exit `1`), `CliOutputMode.exitCode` 8-bit status propagation
           (`code % 256`), and POSIX exit-code bounds (`< 256`).
    5. Six Concrete Negative-Control Refutation Theorems (`¬ ...`):
         - First-file-only bug (exact D19 regression) misses drift in file 2.
         - Overwrite-per-file bug violates soundness AND permutation invariance.
         - XOR/parity aggregation bug cancels out 2 failing files to exit `0`.
         - Short-circuit error collector drops diagnostics for subsequent files.
         - Ignoring `--deny-warnings` in `zedc run` silently exits `0`.
         - Single-file `fmt` parser truncation drops subsequent files.
    6. Ten Executable `rfl` / `decide` Witnesses.

  Zero external imports beyond Lean 4 core `Init`, zero `sorry`, zero `axiom`,
  zero `admit`, zero `unsafe`, zero `implemented_by`, zero `partial`,
  zero `native_decide`.
-/

namespace ZedVerify.CliMultiFileFmtCheckExitSound

/-! ## Part 1: Core Data Models (`FmtFileResult`, `FmtBatchOutcome`, `SourceFile`) -/

/-- Per-file outcome of `fmt` / `fmt --check` matching `stage1_driver/cli_test_discover.zed`. -/
inductive FmtFileResult where
  | clean : FmtFileResult
  | formatted : String → FmtFileResult
  | drift : FmtFileResult
  | fileErr : String → FmtFileResult
  deriving DecidableEq, Repr

/-- Returns `true` iff a per-file formatting result represents a failure (`drift` or `fileErr`). -/
def FmtFileResult.isFailure : FmtFileResult → Bool
  | .clean => false
  | .formatted _ => false
  | .drift => true
  | .fileErr _ => true

/-- Aggregated outcome of a multi-file `fmt` / `fmt --check` batch. -/
inductive FmtBatchOutcome where
  | ok : List String → FmtBatchOutcome
  | fail : Nat → List String → FmtBatchOutcome
  deriving DecidableEq, Repr

/-- Process exit status extracted from a `FmtBatchOutcome`. -/
def FmtBatchOutcome.exitCode : FmtBatchOutcome → Nat
  | .ok _ => 0
  | .fail code _ => code

/-- Reported error entries extracted from a `FmtBatchOutcome`. -/
def FmtBatchOutcome.errors : FmtBatchOutcome → List String
  | .ok _ => []
  | .fail _ errs => errs

/-- A source file in a CLI batch, identified by path and raw UTF-8 text content. -/
structure SourceFile where
  path : String
  content : String
  deriving DecidableEq, Repr

/-- Formats a single failure diagnostic line matching `aggregate_fmt_results` in `cli_test_discover.zed`. -/
def fmtErrorEntry (path : String) : FmtFileResult → String
  | .drift => "error: format drift in " ++ path
  | .fileErr msg => "error: " ++ path ++ ": " ++ msg
  | _ => ""

/-- Checks a single source file against a canonical formatter oracle `canonFmt`. -/
def checkSourceFile (canonFmt : String → String) (f : SourceFile) : String × FmtFileResult :=
  if f.content == canonFmt f.content then
    (f.path, .clean)
  else
    (f.path, .drift)

/-- Checks every source file in a batch against `canonFmt` without short-circuiting. -/
def checkSourceBatch (canonFmt : String → String) (files : List SourceFile) :
    List (String × FmtFileResult) :=
  files.map (checkSourceFile canonFmt)

/-- Applies `canonFmt` to every source file in a batch (`zedc fmt`). -/
def applyFmtBatch (canonFmt : String → String) (files : List SourceFile) : List SourceFile :=
  files.map (fun f => { path := f.path, content := canonFmt f.content })

/-! ## Part 2: Multi-File Batch Aggregation & Logical Disjunction Theorems -/

/-- Accumulator state for `collectBatchState` mirroring the loop in `aggregate_fmt_results`. -/
structure FmtBatchState where
  okLines : List String
  fmtChunks : List String
  errs : List String
  deriving DecidableEq, Repr

/-- Collects `okLines`, `fmtChunks`, and `errs` across all files in order without short-circuiting. -/
def collectBatchState : List (String × FmtFileResult) → FmtBatchState
  | [] => { okLines := [], fmtChunks := [], errs := [] }
  | (path, res) :: rest =>
    let st := collectBatchState rest
    match res with
    | .clean =>
      { st with okLines := ("ok: formatted cleanly: " ++ path) :: st.okLines }
    | .formatted text =>
      { st with fmtChunks := text :: st.fmtChunks }
    | .drift =>
      { st with errs := fmtErrorEntry path .drift :: st.errs }
    | .fileErr msg =>
      { st with errs := fmtErrorEntry path (.fileErr msg) :: st.errs }

/-- Executable multi-file `fmt` / `fmt --check` aggregator matching `cli_test_discover.zed`. -/
def aggregateFmtResults (checkOnly : Bool) (results : List (String × FmtFileResult)) :
    FmtBatchOutcome :=
  let st := collectBatchState results
  if st.errs.length > 0 then
    .fail 1 st.errs
  else if checkOnly then
    .ok st.okLines
  else
    .ok st.fmtChunks

/-- Boolean logical disjunction over all file failures in a batch. -/
def hasFailure (results : List (String × FmtFileResult)) : Bool :=
  results.any (fun p => p.2.isFailure)

/-- Exact count of failing files in a batch. -/
def countFailures : List (String × FmtFileResult) → Nat
  | [] => 0
  | (_, res) :: rest => (if res.isFailure then 1 else 0) + countFailures rest

@[simp] theorem hasFailure_nil : hasFailure [] = false := rfl

@[simp] theorem hasFailure_cons (p : String × FmtFileResult) (rs : List (String × FmtFileResult)) :
    hasFailure (p :: rs) = (p.2.isFailure || hasFailure rs) := rfl

@[simp] theorem countFailures_nil : countFailures [] = 0 := rfl

@[simp] theorem countFailures_cons (path : String) (res : FmtFileResult)
    (rs : List (String × FmtFileResult)) :
    countFailures ((path, res) :: rs) = (if res.isFailure then 1 else 0) + countFailures rs := rfl

/-- Theorem 1: `collectBatchState` decomposes homomorphically over list append. -/
theorem collectBatchState_append (a b : List (String × FmtFileResult)) :
    collectBatchState (a ++ b) =
      { okLines := (collectBatchState a).okLines ++ (collectBatchState b).okLines
      , fmtChunks := (collectBatchState a).fmtChunks ++ (collectBatchState b).fmtChunks
      , errs := (collectBatchState a).errs ++ (collectBatchState b).errs } := by
  induction a with
  | nil => simp [collectBatchState]
  | cons hd tl ih =>
    rcases hd with ⟨path, res⟩
    cases res <;> simp [collectBatchState, ih]

/-- Theorem 2: The number of collected error lines equals `countFailures`. -/
theorem errs_length_eq_countFailures (rs : List (String × FmtFileResult)) :
    (collectBatchState rs).errs.length = countFailures rs := by
  induction rs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨path, res⟩
    cases res <;> simp [collectBatchState, countFailures, FmtFileResult.isFailure, ih, Nat.add_comm]

/-- Theorem 3: `countFailures rs > 0` iff `hasFailure rs = true`. -/
theorem countFailures_pos_iff_hasFailure (rs : List (String × FmtFileResult)) :
    countFailures rs > 0 ↔ hasFailure rs = true := by
  induction rs with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨path, res⟩
    cases res with
    | clean =>
      simp only [countFailures_cons, hasFailure_cons, FmtFileResult.isFailure, Bool.false_eq_true,
        ↓reduceIte, Nat.zero_add, Bool.false_or]
      exact ih
    | formatted _ =>
      simp only [countFailures_cons, hasFailure_cons, FmtFileResult.isFailure, Bool.false_eq_true,
        ↓reduceIte, Nat.zero_add, Bool.false_or]
      exact ih
    | drift =>
      simp only [countFailures_cons, hasFailure_cons, FmtFileResult.isFailure, ↓reduceIte,
        Bool.true_or]
      exact ⟨fun _ => trivial, fun _ => by omega⟩
    | fileErr _ =>
      simp only [countFailures_cons, hasFailure_cons, FmtFileResult.isFailure, ↓reduceIte,
        Bool.true_or]
      exact ⟨fun _ => trivial, fun _ => by omega⟩

/-- Theorem 4: Collected errors are non-empty iff `hasFailure` is `true`. -/
theorem errs_pos_iff_hasFailure (rs : List (String × FmtFileResult)) :
    (collectBatchState rs).errs.length > 0 ↔ hasFailure rs = true := by
  rw [errs_length_eq_countFailures]
  exact countFailures_pos_iff_hasFailure rs

/-- Theorem 5: `hasFailure` is equivalent to existential membership of a failing file. -/
theorem hasFailure_iff_exists_mem (rs : List (String × FmtFileResult)) :
    hasFailure rs = true ↔ ∃ r ∈ rs, r.2.isFailure = true := by
  induction rs with
  | nil => simp
  | cons hd tl ih =>
    simp [hasFailure_cons, Bool.or_eq_true, ih]

/-- Theorem 6: `hasFailure = false` iff every file in the batch is non-failing. -/
theorem hasFailure_false_iff_forall_mem (rs : List (String × FmtFileResult)) :
    hasFailure rs = false ↔ ∀ r ∈ rs, r.2.isFailure = false := by
  induction rs with
  | nil => simp
  | cons hd tl ih =>
    simp [hasFailure_cons, Bool.or_eq_false_iff, ih]

/-- Theorem 7: Exact closed-form exit code of `aggregateFmtResults`. -/
theorem aggregateFmtResults_exitCode_eq_ite (checkOnly : Bool)
    (rs : List (String × FmtFileResult)) :
    (aggregateFmtResults checkOnly rs).exitCode = if hasFailure rs then 1 else 0 := by
  unfold aggregateFmtResults
  by_cases h : (collectBatchState rs).errs.length > 0
  · have hf : hasFailure rs = true := (errs_pos_iff_hasFailure rs).mp h
    simp [h, hf, FmtBatchOutcome.exitCode]
  · have hf : hasFailure rs = false := by
      cases hval : hasFailure rs with
      | false => rfl
      | true => exact absurd ((errs_pos_iff_hasFailure rs).mpr hval) h
    cases checkOnly <;> simp [h, hf, FmtBatchOutcome.exitCode]

/-- Theorem 8 (Core D19 Disjunction Soundness):
    `aggregateFmtResults` exits non-zero iff at least one file in the batch failed. -/
theorem aggregateFmtResults_exitCode_nonzero_iff_exists_failure (checkOnly : Bool)
    (rs : List (String × FmtFileResult)) :
    (aggregateFmtResults checkOnly rs).exitCode ≠ 0 ↔ ∃ r ∈ rs, r.2.isFailure = true := by
  rw [aggregateFmtResults_exitCode_eq_ite, ← hasFailure_iff_exists_mem]
  cases hasFailure rs <;> simp

/-- Theorem 9: `aggregateFmtResults` exits `0` iff every file in the batch passed cleanly. -/
theorem aggregateFmtResults_exitCode_zero_iff_all_pass (checkOnly : Bool)
    (rs : List (String × FmtFileResult)) :
    (aggregateFmtResults checkOnly rs).exitCode = 0 ↔ ∀ r ∈ rs, r.2.isFailure = false := by
  rw [aggregateFmtResults_exitCode_eq_ite, ← hasFailure_false_iff_forall_mem]
  cases hasFailure rs <;> simp

/-- Theorem 10: Exit code of `aggregateFmtResults` is strictly binary (`0` or `1`). -/
theorem aggregateFmtResults_exitCode_binary (checkOnly : Bool)
    (rs : List (String × FmtFileResult)) :
    (aggregateFmtResults checkOnly rs).exitCode = 0 ∨
    (aggregateFmtResults checkOnly rs).exitCode = 1 := by
  rw [aggregateFmtResults_exitCode_eq_ite]
  cases hasFailure rs <;> simp

/-- Theorem 11: Exit code does not depend on `checkOnly` mode flag once results are produced. -/
theorem aggregateFmtResults_exitCode_independent_of_mode
    (rs : List (String × FmtFileResult)) :
    (aggregateFmtResults true rs).exitCode = (aggregateFmtResults false rs).exitCode := by
  rw [aggregateFmtResults_exitCode_eq_ite, aggregateFmtResults_exitCode_eq_ite]

/-- Theorem 12 (No Short-Circuiting): Reported error count equals exact failure count. -/
theorem aggregateFmtResults_err_count_complete (checkOnly : Bool)
    (rs : List (String × FmtFileResult)) :
    (aggregateFmtResults checkOnly rs).errors.length = countFailures rs := by
  unfold aggregateFmtResults
  by_cases h : (collectBatchState rs).errs.length > 0
  · simp only [h, ↓reduceIte, FmtBatchOutcome.errors]
    exact errs_length_eq_countFailures rs
  · have hzero : (collectBatchState rs).errs.length = 0 := Nat.eq_zero_of_not_pos h
    rw [errs_length_eq_countFailures] at hzero
    cases checkOnly <;> simp [h, FmtBatchOutcome.errors, hzero]

/-- Theorem 13: Every failing file in the batch appears in the reported error list. -/
theorem aggregateFmtResults_reports_every_failure (checkOnly : Bool)
    (rs : List (String × FmtFileResult)) (p : String) (r : FmtFileResult)
    (hmem : (p, r) ∈ rs) (hfail : r.isFailure = true) :
    fmtErrorEntry p r ∈ (aggregateFmtResults checkOnly rs).errors := by
  have hcollect : fmtErrorEntry p r ∈ (collectBatchState rs).errs := by
    induction rs with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases hd with ⟨p', r'⟩
      cases List.mem_cons.mp hmem with
      | inl heq =>
        cases heq
        cases r <;> simp [FmtFileResult.isFailure] at hfail
        · simp [collectBatchState]
        · simp [collectBatchState]
      | inr htl =>
        have hsub := ih htl
        cases r' <;> simp [collectBatchState, hsub]
  have hpos : (collectBatchState rs).errs.length > 0 := by
    cases herrs : (collectBatchState rs).errs with
    | nil => rw [herrs] at hcollect; cases hcollect
    | cons _ _ => simp
  unfold aggregateFmtResults
  simp [hpos, FmtBatchOutcome.errors, hcollect]

/-- Helper lemma: every entry in `(collectBatchState rs).errs` originates from a failing file. -/
theorem collectBatchState_errs_sound (rs : List (String × FmtFileResult)) (e : String)
    (hcollect : e ∈ (collectBatchState rs).errs) :
    ∃ p r, (p, r) ∈ rs ∧ r.isFailure = true ∧ e = fmtErrorEntry p r := by
  induction rs with
  | nil => simp [collectBatchState] at hcollect
  | cons hd tl ih =>
    rcases hd with ⟨p', r'⟩
    cases r' with
    | clean =>
      simp [collectBatchState] at hcollect
      obtain ⟨p, r, hmem, hf, heq⟩ := ih hcollect
      exact ⟨p, r, List.mem_cons_of_mem _ hmem, hf, heq⟩
    | formatted txt =>
      simp [collectBatchState] at hcollect
      obtain ⟨p, r, hmem, hf, heq⟩ := ih hcollect
      exact ⟨p, r, List.mem_cons_of_mem _ hmem, hf, heq⟩
    | drift =>
      simp [collectBatchState] at hcollect
      cases hcollect with
      | inl heq => exact ⟨p', .drift, List.mem_cons_self .., rfl, heq⟩
      | inr htl =>
        obtain ⟨p, r, hmem, hf, heq⟩ := ih htl
        exact ⟨p, r, List.mem_cons_of_mem _ hmem, hf, heq⟩
    | fileErr msg =>
      simp [collectBatchState] at hcollect
      cases hcollect with
      | inl heq => exact ⟨p', .fileErr msg, List.mem_cons_self .., rfl, heq⟩
      | inr htl =>
        obtain ⟨p, r, hmem, hf, heq⟩ := ih htl
        exact ⟨p, r, List.mem_cons_of_mem _ hmem, hf, heq⟩

/-- Theorem 14: No false positives in the error list — every reported error originates
    from an actual failing file in the batch. -/
theorem aggregateFmtResults_no_false_errors (checkOnly : Bool)
    (rs : List (String × FmtFileResult)) (e : String)
    (he : e ∈ (aggregateFmtResults checkOnly rs).errors) :
    ∃ p r, (p, r) ∈ rs ∧ r.isFailure = true ∧ e = fmtErrorEntry p r := by
  have hcollect : e ∈ (collectBatchState rs).errs := by
    unfold aggregateFmtResults at he
    by_cases h : (collectBatchState rs).errs.length > 0
    · simp [h, FmtBatchOutcome.errors] at he; exact he
    · cases checkOnly <;> simp [h, FmtBatchOutcome.errors] at he
  exact collectBatchState_errs_sound rs e hcollect

/-! ## Part 3: Canonical Format Batch Checking & Idempotence -/

theorem checkSourceFile_isFailure_iff (canonFmt : String → String) (f : SourceFile) :
    (checkSourceFile canonFmt f).2.isFailure = true ↔ f.content ≠ canonFmt f.content := by
  unfold checkSourceFile
  cases hb : (f.content == canonFmt f.content) with
  | true =>
    have heq : f.content = canonFmt f.content := eq_of_beq hb
    simp only [↓reduceIte, FmtFileResult.isFailure]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun hne => absurd heq hne⟩
  | false =>
    have hne : f.content ≠ canonFmt f.content := ne_of_beq_false hb
    simp only [Bool.false_eq_true, ↓reduceIte, FmtFileResult.isFailure]
    exact ⟨fun _ => hne, fun _ => trivial⟩

/-- Theorem 15: `hasFailure (checkSourceBatch canonFmt files) = true` iff some file
    differs from its canonical format. -/
theorem checkSourceBatch_hasFailure_iff (canonFmt : String → String) (files : List SourceFile) :
    hasFailure (checkSourceBatch canonFmt files) = true ↔
      ∃ f ∈ files, f.content ≠ canonFmt f.content := by
  rw [hasFailure_iff_exists_mem]
  unfold checkSourceBatch
  constructor
  · rintro ⟨r, hmem, hfail⟩
    rw [List.mem_map] at hmem
    obtain ⟨f, hf, rfl⟩ := hmem
    exact ⟨f, hf, (checkSourceFile_isFailure_iff canonFmt f).mp hfail⟩
  · rintro ⟨f, hf, hneq⟩
    exact ⟨checkSourceFile canonFmt f, List.mem_map.mpr ⟨f, hf, rfl⟩,
      (checkSourceFile_isFailure_iff canonFmt f).mpr hneq⟩

/-- Theorem 16 (Main Canonical `fmt --check` Soundness):
    `fmt --check` exits non-zero (`= 1`) iff ANY file in the batch differs from canonical format. -/
theorem fmtCheck_exit_one_iff_exists_drift (canonFmt : String → String)
    (files : List SourceFile) :
    (aggregateFmtResults true (checkSourceBatch canonFmt files)).exitCode = 1 ↔
      ∃ f ∈ files, f.content ≠ canonFmt f.content := by
  rw [aggregateFmtResults_exitCode_eq_ite, ← checkSourceBatch_hasFailure_iff]
  cases hasFailure (checkSourceBatch canonFmt files) <;> simp

/-- Theorem 17: `fmt --check` exits `0` iff EVERY file in the batch is already canonical. -/
theorem fmtCheck_zero_iff_all_canonical (canonFmt : String → String)
    (files : List SourceFile) :
    (aggregateFmtResults true (checkSourceBatch canonFmt files)).exitCode = 0 ↔
      ∀ f ∈ files, f.content = canonFmt f.content := by
  rw [aggregateFmtResults_exitCode_eq_ite]
  constructor
  · intro h f hf
    have hfalse : hasFailure (checkSourceBatch canonFmt files) = false := by
      cases hval : hasFailure (checkSourceBatch canonFmt files) with
      | false => rfl
      | true => simp [hval] at h
    by_cases heq : f.content = canonFmt f.content
    · exact heq
    · have htrue : hasFailure (checkSourceBatch canonFmt files) = true :=
        (checkSourceBatch_hasFailure_iff canonFmt files).mpr ⟨f, hf, heq⟩
      rw [hfalse] at htrue
      cases htrue
  · intro hall
    have hfalse : hasFailure (checkSourceBatch canonFmt files) = false := by
      cases hval : hasFailure (checkSourceBatch canonFmt files) with
      | false => rfl
      | true =>
        obtain ⟨f, hf, hneq⟩ := (checkSourceBatch_hasFailure_iff canonFmt files).mp hval
        exact absurd (hall f hf) hneq
    simp [hfalse]

/-- Theorem 18 (Formatter Idempotence): Applying an idempotent `canonFmt` to any batch
    guarantees a subsequent `fmt --check` exits `0`. -/
theorem fmtCheck_after_applyFmt_zero (canonFmt : String → String)
    (hidem : ∀ s, canonFmt (canonFmt s) = canonFmt s) (files : List SourceFile) :
    (aggregateFmtResults true (checkSourceBatch canonFmt (applyFmtBatch canonFmt files))).exitCode = 0 := by
  rw [fmtCheck_zero_iff_all_canonical]
  intro f hf
  unfold applyFmtBatch at hf
  rw [List.mem_map] at hf
  obtain ⟨g, _, rfl⟩ := hf
  exact (hidem g.content).symm

/-! ## Part 4: Order Independence, Permutation Invariance & Monoid Laws -/

/-- Self-contained inductive permutation relation (zero Mathlib dependency). -/
inductive BatchPerm {α : Type} : List α → List α → Prop where
  | nil : BatchPerm [] []
  | cons (x : α) {l₁ l₂ : List α} : BatchPerm l₁ l₂ → BatchPerm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : BatchPerm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : BatchPerm l₁ l₂ → BatchPerm l₂ l₃ → BatchPerm l₁ l₃

theorem BatchPerm.refl {α : Type} : ∀ (l : List α), BatchPerm l l
  | [] => .nil
  | x :: xs => .cons x (BatchPerm.refl xs)

theorem BatchPerm.symm {α : Type} {l₁ l₂ : List α} (h : BatchPerm l₁ l₂) : BatchPerm l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap x y l => exact .swap y x l
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

theorem BatchPerm.map {α β : Type} (f : α → β) {l₁ l₂ : List α} (h : BatchPerm l₁ l₂) :
    BatchPerm (l₁.map f) (l₂.map f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons (f x) ih
  | swap x y l => exact .swap (f x) (f y) (l.map f)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Theorem 19: `hasFailure` is a Boolean OR homomorphism over list append. -/
theorem hasFailure_append (a b : List (String × FmtFileResult)) :
    hasFailure (a ++ b) = (hasFailure a || hasFailure b) := by
  induction a with
  | nil => simp
  | cons hd tl ih => simp [hasFailure_cons, ih, Bool.or_assoc]

/-- Theorem 20: Exit code of concatenated batches equals `max` of their exit codes. -/
theorem aggregateFmtResults_exitCode_append (m : Bool)
    (a b : List (String × FmtFileResult)) :
    (aggregateFmtResults m (a ++ b)).exitCode =
      max (aggregateFmtResults m a).exitCode (aggregateFmtResults m b).exitCode := by
  rw [aggregateFmtResults_exitCode_eq_ite, aggregateFmtResults_exitCode_eq_ite,
      aggregateFmtResults_exitCode_eq_ite, hasFailure_append]
  cases hasFailure a <;> cases hasFailure b <;> decide

/-- Theorem 21: `hasFailure` is invariant under arbitrary permutations. -/
theorem hasFailure_perm_invariant {a b : List (String × FmtFileResult)} (h : BatchPerm a b) :
    hasFailure a = hasFailure b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [hasFailure_cons, ih]
  | swap x y l =>
    simp [hasFailure_cons, Bool.or_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Theorem 22 (Order Independence of `aggregateFmtResults`):
    Permuting a batch never changes its exit status. -/
theorem aggregateFmtResults_exitCode_perm_invariant (m : Bool)
    {a b : List (String × FmtFileResult)} (h : BatchPerm a b) :
    (aggregateFmtResults m a).exitCode = (aggregateFmtResults m b).exitCode := by
  rw [aggregateFmtResults_exitCode_eq_ite, aggregateFmtResults_exitCode_eq_ite,
      hasFailure_perm_invariant h]

/-- Theorem 23 (Order Independence of Canonical `fmt --check`):
    Any permutation of input source files yields the exact same `fmt --check` exit code. -/
theorem fmtCheck_exitCode_perm_invariant (canonFmt : String → String)
    {fs gs : List SourceFile} (h : BatchPerm fs gs) :
    (aggregateFmtResults true (checkSourceBatch canonFmt fs)).exitCode =
    (aggregateFmtResults true (checkSourceBatch canonFmt gs)).exitCode := by
  exact aggregateFmtResults_exitCode_perm_invariant true
    (BatchPerm.map (checkSourceFile canonFmt) h)

/-- Theorem 24: `hasFailure` is invariant under list reversal. -/
theorem hasFailure_reverse (rs : List (String × FmtFileResult)) :
    hasFailure rs.reverse = hasFailure rs := by
  induction rs with
  | nil => rfl
  | cons hd tl ih =>
    simp [List.reverse_cons, hasFailure_append, hasFailure_cons, ih, Bool.or_comm]

/-- Theorem 25: Reversing a file batch preserves its exit code. -/
theorem aggregateFmtResults_exitCode_reverse (m : Bool)
    (rs : List (String × FmtFileResult)) :
    (aggregateFmtResults m rs.reverse).exitCode = (aggregateFmtResults m rs).exitCode := by
  rw [aggregateFmtResults_exitCode_eq_ite, aggregateFmtResults_exitCode_eq_ite, hasFailure_reverse]

/-- Theorem 26: Swapping batch halves (`a ++ b` vs `b ++ a`) preserves exit code. -/
theorem aggregateFmtResults_exitCode_comm_append (m : Bool)
    (a b : List (String × FmtFileResult)) :
    (aggregateFmtResults m (a ++ b)).exitCode = (aggregateFmtResults m (b ++ a)).exitCode := by
  rw [aggregateFmtResults_exitCode_eq_ite, aggregateFmtResults_exitCode_eq_ite,
      hasFailure_append, hasFailure_append, Bool.or_comm]

/-- Theorem 27 (Strong Set-Membership Invariance):
    Any two batches with the same set of elements (regardless of order OR duplicates)
    produce the identical exit status. -/
theorem aggregateFmtResults_exitCode_same_mem (m : Bool)
    (a b : List (String × FmtFileResult)) (hsame : ∀ x, x ∈ a ↔ x ∈ b) :
    (aggregateFmtResults m a).exitCode = (aggregateFmtResults m b).exitCode := by
  have heq : hasFailure a = hasFailure b := by
    cases ha : hasFailure a with
    | true =>
      obtain ⟨r, hr, hf⟩ := (hasFailure_iff_exists_mem a).mp ha
      exact ((hasFailure_iff_exists_mem b).mpr ⟨r, (hsame r).mp hr, hf⟩).symm
    | false =>
      cases hb : hasFailure b with
      | false => rfl
      | true =>
        obtain ⟨r, hr, hf⟩ := (hasFailure_iff_exists_mem b).mp hb
        have ha' := (hasFailure_iff_exists_mem a).mpr ⟨r, (hsame r).mpr hr, hf⟩
        rw [ha] at ha'
        cases ha'
  rw [aggregateFmtResults_exitCode_eq_ite, aggregateFmtResults_exitCode_eq_ite, heq]

/-- Theorem 28 (Monotonicity): Prepending any failing file forces exit code `1`. -/
theorem aggregateFmtResults_monotone_failure (m : Bool)
    (r : String × FmtFileResult) (rs : List (String × FmtFileResult))
    (hfail : r.2.isFailure = true) :
    (aggregateFmtResults m (r :: rs)).exitCode = 1 := by
  rw [aggregateFmtResults_exitCode_eq_ite]
  simp [hasFailure_cons, hfail]

/-- Theorem 29 (Neutrality): Prepending any clean/formatted file preserves exit code. -/
theorem aggregateFmtResults_clean_neutral (m : Bool)
    (r : String × FmtFileResult) (rs : List (String × FmtFileResult))
    (hok : r.2.isFailure = false) :
    (aggregateFmtResults m (r :: rs)).exitCode = (aggregateFmtResults m rs).exitCode := by
  rw [aggregateFmtResults_exitCode_eq_ite, aggregateFmtResults_exitCode_eq_ite]
  simp [hasFailure_cons, hok]

/-- Theorem 30: Failure count is invariant under arbitrary permutations. -/
theorem countFailures_perm_invariant {a b : List (String × FmtFileResult)} (h : BatchPerm a b) :
    countFailures a = countFailures b := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    rcases x with ⟨p, r⟩
    simp [countFailures, ih]
  | swap x y l =>
    rcases x with ⟨px, rx⟩
    rcases y with ⟨py, ry⟩
    simp [countFailures]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## Part 5: CLI Variadic `fmt` Parsing & `zedc run` Dispatch Soundness (D19 / E32) -/

/-- Predicate recognizing CLI flag tokens (starting with `'-'`), kernel-reducible via `String.toList`. -/
def isFlagTok (tok : String) : Bool :=
  match tok.toList with
  | '-' :: _ => true
  | _ => false

/-- Normalizes top-level `--format` / `--check --format` shorthand into canonical `fmt` argv,
    mirroring `zed/selfhost/zedc/commands.zed:normalize_top_level_format_args`. -/
def normalizeTopLevelFmtArgs : List String → List String
  | prog :: "--format" :: rest => prog :: "fmt" :: rest
  | prog :: "--check" :: "--format" :: rest => prog :: "fmt" :: "--check" :: rest
  | raw => raw

/-- Parsed variadic `fmt` options (ZED-018 / D19). -/
structure FmtCliOpts where
  paths : List String
  checkOnly : Bool
  deriving DecidableEq, Repr

/-- Result of parsing variadic `fmt` arguments (`ok opts` or `usageErr msg` with exit code `2`). -/
inductive FmtParseResult where
  | ok : FmtCliOpts → FmtParseResult
  | usageErr : String → FmtParseResult
  deriving DecidableEq, Repr

/-- Recursive token scanner for `fmt [--check] [--dot-assign] <FILE>...`. -/
def scanFmtTokens (tokens : List String) (accPaths : List String) (chk : Bool) : FmtParseResult :=
  match tokens with
  | [] =>
    if accPaths.isEmpty then
      .usageErr "usage: stage1 fmt [--check] <in.zed> [more.zed...]"
    else
      .ok { paths := accPaths.reverse, checkOnly := chk }
  | tok :: rest =>
    if tok == "--check" then
      scanFmtTokens rest accPaths true
    else if tok == "--dot-assign" then
      scanFmtTokens rest accPaths chk
    else if isFlagTok tok then
      .usageErr ("unknown fmt flag: " ++ tok)
    else
      scanFmtTokens rest (tok :: accPaths) chk

/-- Parses `argv` for `zedc fmt` (after `prog` and `"fmt"`). -/
def parseFmtMultiArgs (argv : List String) : FmtParseResult :=
  match normalizeTopLevelFmtArgs argv with
  | _ :: "fmt" :: rest => scanFmtTokens rest [] false
  | _ => .usageErr "usage: stage1 fmt [--check] <in.zed> [more.zed...]"

/-- Output presentation mode for `zedc run`, mirroring `CliOutputMode` in `commands.zed`. -/
inductive CliOutputMode where
  | print : CliOutputMode
  | silent : CliOutputMode
  | exitCode : CliOutputMode
  deriving DecidableEq, Repr

/-- Supported release target triples for `zedc run` / `zedc build`. -/
inductive TargetTriple where
  | x86_64Linux
  | aarch64Linux
  | x86_64Macos
  | aarch64Macos
  | x86_64Windows
  | aarch64Windows
  | wasm32Wasi
  deriving DecidableEq, Repr

/-- Resolves a CLI `--target` string into a canonical `TargetTriple`. -/
def resolveTarget (t : String) : Option TargetTriple :=
  match t with
  | "cpu" | "x86_64-linux" | "x86_64-unknown-linux-gnu" => some .x86_64Linux
  | "aarch64-linux" | "aarch64-unknown-linux-gnu" => some .aarch64Linux
  | "x86_64-macos" | "x86_64-apple-darwin" => some .x86_64Macos
  | "aarch64-macos" | "aarch64-apple-darwin" => some .aarch64Macos
  | "x86_64-windows" | "x86_64-pc-windows-msvc" => some .x86_64Windows
  | "aarch64-windows" | "aarch64-pc-windows-msvc" => some .aarch64Windows
  | "wasm" | "wasm32-wasi" | "wasm32-wasip1" => some .wasm32Wasi
  | _ => none

/-- Options for `zedc run`. -/
structure RunCliOpts where
  entryFile : String
  target : String
  denyWarnings : Bool
  outputMode : CliOutputMode
  deriving DecidableEq, Repr

/-- Execution result of compiling and running the entry program. -/
inductive RunEvalResult where
  | compileErr : String → RunEvalResult
  | ran : Nat → List String → RunEvalResult
  deriving DecidableEq, Repr

/-- Unified CLI outcome mirroring `CliOutcome` in `cli_driver_core.zed` & `cli/dispatch.zed`. -/
inductive CliOutcome where
  | ok : String → CliOutcome
  | okWarn : String → List String → CliOutcome
  | fail : Nat → String → CliOutcome
  deriving DecidableEq, Repr

/-- Extracts POSIX process exit status from `CliOutcome`. -/
def CliOutcome.exitCode : CliOutcome → Nat
  | .ok _ => 0
  | .okWarn _ _ => 0
  | .fail code _ => code

/-- Enforces `--deny-warnings` policy matching `cli_driver_core.zed:finalize_with_warnings`. -/
def finalizeWithWarnings (okOut : String) (denyWarnings : Bool) (warnings : List String) :
    CliOutcome :=
  if warnings.isEmpty then
    .ok okOut
  else if denyWarnings then
    .fail 1 "error: warnings denied"
  else
    .okWarn okOut warnings

/-- Dispatches `zedc run` with target validation, compile-error checking, `--deny-warnings`,
    and `CliOutputMode` exit-code propagation (E32 / D19). -/
def dispatchZedcRun (opts : RunCliOpts) (evalRes : RunEvalResult) : CliOutcome :=
  if opts.entryFile == "" || isFlagTok opts.entryFile then
    .fail 2 "usage: zedc run [options] <file.zed>"
  else
    match resolveTarget opts.target with
    | none => .fail 1 ("error: unsupported target: " ++ opts.target)
    | some _ =>
      match evalRes with
      | .compileErr msg => .fail 1 msg
      | .ran rawCode warnings =>
        if !warnings.isEmpty && opts.denyWarnings then
          .fail 1 "error: warnings denied"
        else
          match opts.outputMode with
          | .print => finalizeWithWarnings ("run ok: " ++ opts.entryFile) false warnings
          | .silent => finalizeWithWarnings "" false warnings
          | .exitCode =>
            let u8Code := rawCode % 256
            if u8Code == 0 then
              finalizeWithWarnings "" false warnings
            else
              .fail u8Code ("program exited with status " ++ toString u8Code)

/-- Theorem 31: Top-level `--check --format` shorthand normalizes to `fmt --check`
    preserving all trailing file arguments verbatim. -/
theorem normalizeTopLevelFmtArgs_check_format (prog : String) (rest : List String) :
    normalizeTopLevelFmtArgs (prog :: "--check" :: "--format" :: rest) =
      prog :: "fmt" :: "--check" :: rest := rfl

/-- Theorem 32: `parseFmtMultiArgs` rejects empty file lists with a usage error. -/
theorem parseFmtMultiArgs_empty_paths_err (prog : String) :
    parseFmtMultiArgs [prog, "fmt", "--check"] =
      .usageErr "usage: stage1 fmt [--check] <in.zed> [more.zed...]" := rfl

/-- Theorem 33: `scanFmtTokens` rejects any unknown flag token immediately with `usageErr`. -/
theorem scanFmtTokens_unknown_flag_err (tok : String) (rest acc : List String) (chk : Bool)
    (h1 : tok ≠ "--check") (h2 : tok ≠ "--dot-assign") (hflag : isFlagTok tok = true) :
    scanFmtTokens (tok :: rest) acc chk = .usageErr ("unknown fmt flag: " ++ tok) := by
  have hb1 : (tok == "--check") = false := beq_false_of_ne h1
  have hb2 : (tok == "--dot-assign") = false := beq_false_of_ne h2
  simp [scanFmtTokens, hb1, hb2, hflag]

/-- Helper lemma: `scanFmtTokens` over purely non-flag file paths accumulates all paths in order. -/
theorem scanFmtTokens_nonflag_paths (files acc : List String) (chk : Bool)
    (hnonflag : ∀ f ∈ files, isFlagTok f = false)
    (hne : acc ≠ [] ∨ files ≠ []) :
    scanFmtTokens files acc chk = .ok { paths := acc.reverse ++ files, checkOnly := chk } := by
  induction files generalizing acc with
  | nil =>
    have hacc : acc ≠ [] := by
      cases hne with
      | inl h => exact h
      | inr h => exact absurd rfl h
    have his : acc.isEmpty = false := by
      cases acc with
      | nil => exact absurd rfl hacc
      | cons _ _ => rfl
    simp [scanFmtTokens, his]
  | cons f fs ih =>
    have hf : isFlagTok f = false := hnonflag f (List.mem_cons_self ..)
    have hb1 : (f == "--check") = false := by
      cases h : (f == "--check") with
      | false => rfl
      | true =>
        have heq : f = "--check" := eq_of_beq h
        rw [heq] at hf
        simp [isFlagTok] at hf
    have hb2 : (f == "--dot-assign") = false := by
      cases h : (f == "--dot-assign") with
      | false => rfl
      | true =>
        have heq : f = "--dot-assign" := eq_of_beq h
        rw [heq] at hf
        simp [isFlagTok] at hf
    have hrest : ∀ g ∈ fs, isFlagTok g = false := fun g hg => hnonflag g (List.mem_cons_of_mem _ hg)
    simp only [scanFmtTokens, hb1, hb2, hf, Bool.false_eq_true, ↓reduceIte]
    rw [ih (f :: acc) hrest (Or.inl (List.cons_ne_nil f acc))]
    simp [List.reverse_cons, List.append_assoc]

/-- Theorem 34 (Variadic `fmt --check` Path Preservation):
    `parseFmtMultiArgs` preserves every file path in exact order and sets `checkOnly = true`. -/
theorem parseFmtMultiArgs_preserves_all_files (prog : String) (files : List String)
    (hne : files ≠ []) (hnonflag : ∀ f ∈ files, isFlagTok f = false) :
    parseFmtMultiArgs (prog :: "fmt" :: "--check" :: files) =
      .ok { paths := files, checkOnly := true } := by
  have hnorm : normalizeTopLevelFmtArgs (prog :: "fmt" :: "--check" :: files) =
      prog :: "fmt" :: "--check" :: files := rfl
  unfold parseFmtMultiArgs
  rw [hnorm]
  simp only [scanFmtTokens, beq_self_eq_true, ↓reduceIte]
  rw [scanFmtTokens_nonflag_paths files [] true hnonflag (Or.inr hne)]
  simp

/-- Helper lemma: `finalizeWithWarnings` with `denyWarnings = false` always exits `0`. -/
theorem finalizeWithWarnings_no_deny_exitCode (okOut : String) (ws : List String) :
    (finalizeWithWarnings okOut false ws).exitCode = 0 := by
  unfold finalizeWithWarnings
  cases ws with
  | nil => rfl
  | cons _ _ => rfl

/-- Theorem 35: `finalizeWithWarnings` with `denyWarnings = true` and non-empty warnings
    always exits with status `1`. -/
theorem finalizeWithWarnings_deny_nonempty_fails (okOut : String) (ws : List String)
    (hne : ws ≠ []) :
    (finalizeWithWarnings okOut true ws).exitCode = 1 := by
  have his : ws.isEmpty = false := by
    cases ws with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  simp [finalizeWithWarnings, his, CliOutcome.exitCode]

/-- Theorem 36: `finalizeWithWarnings` with no warnings always exits `0`. -/
theorem finalizeWithWarnings_empty_ok (okOut : String) (deny : Bool) :
    (finalizeWithWarnings okOut deny []).exitCode = 0 := by
  simp [finalizeWithWarnings, CliOutcome.exitCode]

/-- Theorem 37: `dispatchZedcRun` fails with exit code `2` on empty or flag-like entry path. -/
theorem dispatchZedcRun_bad_entry_fails (opts : RunCliOpts) (evalRes : RunEvalResult)
    (hbad : (opts.entryFile == "") = true ∨ isFlagTok opts.entryFile = true) :
    (dispatchZedcRun opts evalRes).exitCode = 2 := by
  unfold dispatchZedcRun
  cases hbad with
  | inl h => simp [h, CliOutcome.exitCode]
  | inr h => simp [h, CliOutcome.exitCode]

/-- Theorem 38: `dispatchZedcRun` fails with exit code `1` on an unsupported target triple. -/
theorem dispatchZedcRun_invalid_target_fails (opts : RunCliOpts) (evalRes : RunEvalResult)
    (hokEntry : (opts.entryFile == "") = false ∧ isFlagTok opts.entryFile = false)
    (hbadTgt : resolveTarget opts.target = none) :
    (dispatchZedcRun opts evalRes).exitCode = 1 := by
  simp [dispatchZedcRun, hokEntry.1, hokEntry.2, hbadTgt, CliOutcome.exitCode]

/-- Theorem 39: `dispatchZedcRun` fails with exit code `1` on a compile error. -/
theorem dispatchZedcRun_compile_err_fails (opts : RunCliOpts) (msg : String)
    (hokEntry : (opts.entryFile == "") = false ∧ isFlagTok opts.entryFile = false)
    (tgt : TargetTriple) (htgt : resolveTarget opts.target = some tgt) :
    (dispatchZedcRun opts (.compileErr msg)).exitCode = 1 := by
  simp [dispatchZedcRun, hokEntry.1, hokEntry.2, htgt, CliOutcome.exitCode]

/-- Theorem 40: `dispatchZedcRun` fails with exit code `1` when `--deny-warnings` is active
    and warnings are non-empty. -/
theorem dispatchZedcRun_deny_warnings_fails (opts : RunCliOpts) (rawCode : Nat)
    (ws : List String)
    (hokEntry : (opts.entryFile == "") = false ∧ isFlagTok opts.entryFile = false)
    (tgt : TargetTriple) (htgt : resolveTarget opts.target = some tgt)
    (hdeny : opts.denyWarnings = true) (hne : ws ≠ []) :
    (dispatchZedcRun opts (.ran rawCode ws)).exitCode = 1 := by
  have his : ws.isEmpty = false := by
    cases ws with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  simp [dispatchZedcRun, hokEntry.1, hokEntry.2, htgt, hdeny, his, CliOutcome.exitCode]

/-- Theorem 41 (E32 `zedc run --output-mode exit-code` Soundness):
    When target resolves and warnings are not denied, `exitCode` mode propagates `rawCode % 256`
    faithfully as the process exit status. -/
theorem dispatchZedcRun_exitCode_mode_propagates (opts : RunCliOpts) (rawCode : Nat)
    (ws : List String)
    (hokEntry : (opts.entryFile == "") = false ∧ isFlagTok opts.entryFile = false)
    (tgt : TargetTriple) (htgt : resolveTarget opts.target = some tgt)
    (hmode : opts.outputMode = .exitCode)
    (hwarnOk : ws.isEmpty = true ∨ opts.denyWarnings = false) :
    (dispatchZedcRun opts (.ran rawCode ws)).exitCode = rawCode % 256 := by
  have hnotDeny : ((!ws.isEmpty && opts.denyWarnings) = false) := by
    cases hwarnOk with
    | inl h => simp [h]
    | inr h => simp [h]
  unfold dispatchZedcRun
  simp only [hokEntry.1, hokEntry.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, htgt, hnotDeny,
    hmode]
  by_cases hz : rawCode % 256 = 0
  · simp only [hz, beq_self_eq_true, ↓reduceIte]
    exact finalizeWithWarnings_no_deny_exitCode "" ws
  · have hbeq : (rawCode % 256 == 0) = false := beq_false_of_ne hz
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, CliOutcome.exitCode]

/-- Theorem 42: For `rawCode < 256`, `exitCode` mode exits `0` iff `rawCode = 0`. -/
theorem dispatchZedcRun_exitCode_mode_zero_iff (opts : RunCliOpts) (rawCode : Nat)
    (ws : List String) (hlt : rawCode < 256)
    (hokEntry : (opts.entryFile == "") = false ∧ isFlagTok opts.entryFile = false)
    (tgt : TargetTriple) (htgt : resolveTarget opts.target = some tgt)
    (hmode : opts.outputMode = .exitCode)
    (hwarnOk : ws.isEmpty = true ∨ opts.denyWarnings = false) :
    (dispatchZedcRun opts (.ran rawCode ws)).exitCode = 0 ↔ rawCode = 0 := by
  rw [dispatchZedcRun_exitCode_mode_propagates opts rawCode ws hokEntry tgt htgt hmode hwarnOk]
  rw [Nat.mod_eq_of_lt hlt]

/-- Theorem 43: `dispatchZedcRun` always returns a valid POSIX 8-bit exit status (`< 256`). -/
theorem dispatchZedcRun_exitCode_bounded (opts : RunCliOpts) (evalRes : RunEvalResult) :
    (dispatchZedcRun opts evalRes).exitCode < 256 := by
  unfold dispatchZedcRun
  cases h1 : (opts.entryFile == "" || isFlagTok opts.entryFile) with
  | true => simp [CliOutcome.exitCode]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases resolveTarget opts.target with
    | none => simp [CliOutcome.exitCode]
    | some _ =>
      cases evalRes with
      | compileErr _ => simp [CliOutcome.exitCode]
      | ran rawCode ws =>
        cases h2 : (!ws.isEmpty && opts.denyWarnings) with
        | true => simp [h2, CliOutcome.exitCode]
        | false =>
          simp only [h2, Bool.false_eq_true, ↓reduceIte]
          cases opts.outputMode with
          | print =>
            rw [finalizeWithWarnings_no_deny_exitCode]
            omega
          | silent =>
            rw [finalizeWithWarnings_no_deny_exitCode]
            omega
          | exitCode =>
            dsimp only
            cases h3 : (rawCode % 256 == 0) with
            | true =>
              simp only [↓reduceIte]
              rw [finalizeWithWarnings_no_deny_exitCode]
              omega
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, CliOutcome.exitCode]
              exact Nat.mod_lt rawCode (Nat.zero_lt_succ 255)

/-! ## Part 6: Six Concrete Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Buggy variant 1 (the exact D19 regression): checks only the first file in the batch. -/
def buggyFirstFileOnlyExit : List (String × FmtFileResult) → Nat
  | [] => 0
  | (_, res) :: _ => if res.isFailure then 1 else 0

/-- Negative Control 1: Checking only the first file FAILS multi-file disjunction soundness
    on `[("u1.zed", clean), ("u2.zed", drift)]`. -/
theorem neg_first_file_only_unsound :
    ¬ (∀ rs : List (String × FmtFileResult),
        buggyFirstFileOnlyExit rs ≠ 0 ↔ ∃ r ∈ rs, r.2.isFailure = true) := by
  intro h
  have hspec := h [("u1.zed", .clean), ("u2.zed", .drift)]
  have hex : ∃ r ∈ [("u1.zed", FmtFileResult.clean), ("u2.zed", FmtFileResult.drift)],
      r.2.isFailure = true :=
    ⟨("u2.zed", .drift), List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
  have hnz := hspec.mpr hex
  exact hnz rfl

/-- Buggy variant 2: overwrites the exit status per file instead of OR-ing across files. -/
def buggyOverwriteExit (rs : List (String × FmtFileResult)) : Nat :=
  rs.foldl (fun _ p => if p.2.isFailure then 1 else 0) 0

/-- Negative Control 2: Per-file overwrite FAILS soundness on `[("u1.zed", drift), ("u2.zed", clean)]`. -/
theorem neg_overwrite_exit_unsound :
    ¬ (∀ rs : List (String × FmtFileResult),
        buggyOverwriteExit rs ≠ 0 ↔ ∃ r ∈ rs, r.2.isFailure = true) := by
  intro h
  have hspec := h [("u1.zed", .drift), ("u2.zed", .clean)]
  have hex : ∃ r ∈ [("u1.zed", FmtFileResult.drift), ("u2.zed", FmtFileResult.clean)],
      r.2.isFailure = true :=
    ⟨("u1.zed", .drift), List.mem_cons_self .., rfl⟩
  have hnz := hspec.mpr hex
  exact hnz rfl

/-- Negative Control 3: Per-file overwrite VIOLATES permutation invariance. -/
theorem neg_overwrite_exit_not_perm_invariant :
    ¬ (∀ a b : List (String × FmtFileResult),
        BatchPerm a b → buggyOverwriteExit a = buggyOverwriteExit b) := by
  intro h
  have hperm : BatchPerm [("u1.zed", FmtFileResult.drift), ("u2.zed", FmtFileResult.clean)]
                         [("u2.zed", FmtFileResult.clean), ("u1.zed", FmtFileResult.drift)] :=
    BatchPerm.swap ("u2.zed", FmtFileResult.clean) ("u1.zed", FmtFileResult.drift) []
  have heq := h _ _ hperm
  cases heq

/-- Buggy variant 3: XORs failure flags across files instead of OR-ing them. -/
def buggyXorExit (rs : List (String × FmtFileResult)) : Nat :=
  if rs.foldl (fun acc p => xor acc p.2.isFailure) false then 1 else 0

/-- Negative Control 4: XOR aggregation FAILS soundness when two files both drift (cancels to `0`). -/
theorem neg_xor_exit_unsound :
    ¬ (∀ rs : List (String × FmtFileResult),
        buggyXorExit rs ≠ 0 ↔ ∃ r ∈ rs, r.2.isFailure = true) := by
  intro h
  have hspec := h [("u1.zed", .drift), ("u2.zed", .drift)]
  have hex : ∃ r ∈ [("u1.zed", FmtFileResult.drift), ("u2.zed", FmtFileResult.drift)],
      r.2.isFailure = true :=
    ⟨("u1.zed", .drift), List.mem_cons_self .., rfl⟩
  have hnz := hspec.mpr hex
  exact hnz rfl

/-- Buggy variant 4: short-circuits error collection on the first failing file. -/
def buggyShortCircuitErrors : List (String × FmtFileResult) → List String
  | [] => []
  | (p, res) :: rest =>
    if res.isFailure then [fmtErrorEntry p res] else buggyShortCircuitErrors rest

/-- Negative Control 5: Short-circuiting error collection loses diagnostics on multi-drift batches. -/
theorem neg_short_circuit_loses_diagnostics :
    ¬ (∀ rs : List (String × FmtFileResult),
        (buggyShortCircuitErrors rs).length = countFailures rs) := by
  intro h
  have heq := h [("u1.zed", .drift), ("u2.zed", .clean), ("u3.zed", .drift)]
  cases heq

/-- Buggy variant 5: ignores `denyWarnings` flag in `zedc run` finalization. -/
def buggyFinalizeIgnoreDeny (okOut : String) (_denyWarnings : Bool) (warnings : List String) :
    CliOutcome :=
  if warnings.isEmpty then .ok okOut else .okWarn okOut warnings

/-- Negative Control 6: Ignoring `--deny-warnings` FAILS warning-denial soundness. -/
theorem neg_run_ignore_deny_warnings_unsound :
    ¬ (∀ (okOut : String) (ws : List String),
        ws ≠ [] → (buggyFinalizeIgnoreDeny okOut true ws).exitCode ≠ 0) := by
  intro h
  have hnz := h "run ok: a.zed" ["unused variable x"] (List.cons_ne_nil _ _)
  exact hnz rfl

/-! ## Part 7: Ten Executable `rfl` / `decide` Witnesses -/

/-- Witness 1: D19 regression case — `[clean, drift]` exits `1` and reports only `u2.zed`. -/
theorem witness_d19_second_file_drift :
    let out := aggregateFmtResults true [("u1.zed", .clean), ("u2.zed", .drift)]
    out.exitCode = 1 ∧ out.errors = ["error: format drift in u2.zed"] := by
  decide

/-- Witness 2: Reversed order `[drift, clean]` yields the exact same exit code `1`. -/
theorem witness_d19_reversed_drift :
    (aggregateFmtResults true [("u2.zed", .drift), ("u1.zed", .clean)]).exitCode = 1 := rfl

/-- Witness 3: Multi-drift batch `[drift, clean, drift]` exits `1` and reports BOTH failures. -/
theorem witness_d19_multi_drift_all_reported :
    let out := aggregateFmtResults true
      [("u1.zed", .drift), ("u2.zed", .clean), ("u3.zed", .drift)]
    out.exitCode = 1 ∧
      out.errors = ["error: format drift in u1.zed", "error: format drift in u3.zed"] := by
  decide

/-- Witness 4: All-clean batch `[clean, clean]` exits `0` with zero errors. -/
theorem witness_d19_all_clean :
    let out := aggregateFmtResults true [("u1.zed", .clean), ("u2.zed", .clean)]
    out.exitCode = 0 ∧ out.errors = [] := by
  decide

/-- Witness 5: File read/parse error (`fileErr`) triggers non-zero exit `1` even among clean files. -/
theorem witness_d19_file_err_triggers_nonzero :
    (aggregateFmtResults true [("u1.zed", .clean), ("bad.zed", .fileErr "ENOENT")]).exitCode = 1 :=
  rfl

/-- Witness 6: End-to-end `fmt` then `fmt --check` with an idempotent formatter exits `0`. -/
theorem witness_fmt_then_check_idempotent :
    let canon : String → String := fun _ => "f(x: int) -> int = x + 1;\n"
    let files : List SourceFile :=
      [{ path := "a.zed", content := "f(x:int)->int=x+1;" },
       { path := "b.zed", content := "f(x: int) -> int = x + 1;\n" }]
    (aggregateFmtResults true (checkSourceBatch canon files)).exitCode = 1 ∧
    (aggregateFmtResults true (checkSourceBatch canon (applyFmtBatch canon files))).exitCode = 0 := by
  decide

/-- Witness 7: Variadic `parseFmtMultiArgs` preserves all three file paths and `checkOnly = true`. -/
theorem witness_parse_fmt_variadic :
    parseFmtMultiArgs ["zedc", "fmt", "--check", "a.zed", "b.zed", "c.zed"] =
      .ok { paths := ["a.zed", "b.zed", "c.zed"], checkOnly := true } := by
  decide

/-- Witness 8: Top-level `--check --format` shorthand parses identically to `fmt --check`. -/
theorem witness_parse_fmt_shorthand :
    parseFmtMultiArgs ["zedc", "--check", "--format", "a.zed", "b.zed"] =
      .ok { paths := ["a.zed", "b.zed"], checkOnly := true } := by
  decide

/-- Witness 9: `zedc run` with `--output-mode exit-code` propagates status `42` faithfully. -/
theorem witness_zedc_run_exit_code_propagate :
    let opts : RunCliOpts :=
      { entryFile := "app.zed", target := "x86_64-linux",
        denyWarnings := false, outputMode := .exitCode }
    (dispatchZedcRun opts (.ran 42 [])).exitCode = 42 := by
  decide

/-- Witness 10: `zedc run` rejects invalid target with exit `1` and `--deny-warnings` with exit `1`. -/
theorem witness_zedc_run_error_gates :
    let badTgt : RunCliOpts :=
      { entryFile := "app.zed", target := "mips64-unknown",
        denyWarnings := false, outputMode := .print }
    let denyOpts : RunCliOpts :=
      { entryFile := "app.zed", target := "cpu",
        denyWarnings := true, outputMode := .print }
    (dispatchZedcRun badTgt (.ran 0 [])).exitCode = 1 ∧
    (dispatchZedcRun denyOpts (.ran 0 ["unused local"])).exitCode = 1 := by
  decide

/-! ## Part 8: Master Soundness Theorem & Kernel Axiom Audit -/

/-- Master Soundness Theorem combining multi-file `fmt --check` disjunction soundness,
    order/permutation independence, complete non-short-circuiting diagnostics, idempotence,
    variadic argument preservation, `zedc run` exit-code dispatch soundness, and all six
    negative-control refutations. -/
theorem master_cli_multi_file_fmt_check_and_run_soundness :
    (∀ (checkOnly : Bool) (rs : List (String × FmtFileResult)),
      ((aggregateFmtResults checkOnly rs).exitCode ≠ 0 ↔ ∃ r ∈ rs, r.2.isFailure = true) ∧
      ((aggregateFmtResults checkOnly rs).exitCode = 0 ↔ ∀ r ∈ rs, r.2.isFailure = false) ∧
      (aggregateFmtResults checkOnly rs).errors.length = countFailures rs) ∧
    (∀ (canonFmt : String → String) (files : List SourceFile),
      ((aggregateFmtResults true (checkSourceBatch canonFmt files)).exitCode = 1 ↔
        ∃ f ∈ files, f.content ≠ canonFmt f.content) ∧
      ((aggregateFmtResults true (checkSourceBatch canonFmt files)).exitCode = 0 ↔
        ∀ f ∈ files, f.content = canonFmt f.content)) ∧
    (∀ (canonFmt : String → String) (fs gs : List SourceFile),
      BatchPerm fs gs →
      (aggregateFmtResults true (checkSourceBatch canonFmt fs)).exitCode =
      (aggregateFmtResults true (checkSourceBatch canonFmt gs)).exitCode) ∧
    (∀ (opts : RunCliOpts) (evalRes : RunEvalResult),
      (dispatchZedcRun opts evalRes).exitCode < 256) ∧
    ((¬ ∀ rs, buggyFirstFileOnlyExit rs ≠ 0 ↔ ∃ r ∈ rs, r.2.isFailure = true) ∧
     (¬ ∀ rs, buggyOverwriteExit rs ≠ 0 ↔ ∃ r ∈ rs, r.2.isFailure = true) ∧
     (¬ ∀ a b, BatchPerm a b → buggyOverwriteExit a = buggyOverwriteExit b) ∧
     (¬ ∀ rs, buggyXorExit rs ≠ 0 ↔ ∃ r ∈ rs, r.2.isFailure = true) ∧
     (¬ ∀ rs, (buggyShortCircuitErrors rs).length = countFailures rs) ∧
     (¬ ∀ okOut ws, ws ≠ [] → (buggyFinalizeIgnoreDeny okOut true ws).exitCode ≠ 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro checkOnly rs
    exact ⟨aggregateFmtResults_exitCode_nonzero_iff_exists_failure checkOnly rs,
           aggregateFmtResults_exitCode_zero_iff_all_pass checkOnly rs,
           aggregateFmtResults_err_count_complete checkOnly rs⟩
  · intro canonFmt files
    exact ⟨fmtCheck_exit_one_iff_exists_drift canonFmt files,
           fmtCheck_zero_iff_all_canonical canonFmt files⟩
  · intro canonFmt fs gs hperm
    exact fmtCheck_exitCode_perm_invariant canonFmt hperm
  · intro opts evalRes
    exact dispatchZedcRun_exitCode_bounded opts evalRes
  · exact ⟨neg_first_file_only_unsound,
           neg_overwrite_exit_unsound,
           neg_overwrite_exit_not_perm_invariant,
           neg_xor_exit_unsound,
           neg_short_circuit_loses_diagnostics,
           neg_run_ignore_deny_warnings_unsound⟩

end ZedVerify.CliMultiFileFmtCheckExitSound

#print axioms ZedVerify.CliMultiFileFmtCheckExitSound.master_cli_multi_file_fmt_check_and_run_soundness
#print axioms ZedVerify.CliMultiFileFmtCheckExitSound.fmtCheck_exit_one_iff_exists_drift
#print axioms ZedVerify.CliMultiFileFmtCheckExitSound.fmtCheck_exitCode_perm_invariant
#print axioms ZedVerify.CliMultiFileFmtCheckExitSound.parseFmtMultiArgs_preserves_all_files
#print axioms ZedVerify.CliMultiFileFmtCheckExitSound.dispatchZedcRun_exitCode_mode_propagates
