/-
  Zero-Trust Lean 4.36.0 Formal Proof (`w100_lean_12_v091_gate_monotone`)
  Repository: ZedPL/zedc
  Module: verify/lean/v091_gate_monotone_proof.lean

  Pre-Release Gate Conjunction Soundness & Monotonicity for ZedPL v0.9.1:
    - Models all 5 mandatory pre-release gates for ZedPL v0.9.1:
        1. `bootstrapFixpoint` — Stage 2 / Stage 3 bit-identical bootstrap fixpoint
        2. `selfFuzzing`       — Self-hosted fuzzing campaign (zero crashes, min iterations)
        3. `installer16`       — 16-installer matrix verification (all 16 targets pass)
        4. `leanZeroTrust`     — Lean 4 `--trust=0 -DwarningAsError=true` (0 forbidden constructs)
        5. `zeroLeakRtg`       — Zero-leak Runtime Garbage / Perceus RTG (`live_objects = 0`)
    - Proves:
        1. Exact conjunction soundness & completeness: a release tag is permitted
           iff all 5 mandatory gates pass (`releaseTagPermitted_iff_all_gates_pass`,
           `releaseTagPermitted_iff_five_conjunction`).
        2. Gate monotonicity & blocking antitonicity under the verdict lattice
           `fail < pending < pass` (`releaseTagPermitted_monotone`,
           `releaseTagBlocked_antitone`).
        3. Single-gate regression veto: regressing any single gate to `pending` or
           `fail` unconditionally blocks tagging (`single_gate_regression_blocks_release`).
        4. Exact diagnostic completeness (`failingGates_empty_iff_permitted`,
           `mem_failingGates_iff`, `blockTag_nonempty_diagnostics`).
        5. Lattice composition: pointwise meet (conjunction of two CI runs) permits
           tagging iff both runs pass; pointwise join preserves permission
           (`board_meet_permitted_iff`, `board_join_preserves_permitted`).
        6. Fail-closed repository tagging state machine & multi-step pipeline
           induction (`tryPublishTag_fail_closed`,
           `runPipeline_only_publishes_verified_tags`).
        7. End-to-end concrete operational evidence soundness
           (`evidence_release_soundness`).
        8. Negative-control counterexamples proving every gate and precondition is
           individually necessary, plus why a relaxed 4-of-5 quorum is unsound.

  Pure Lean 4 core / `Init` only (zero Mathlib, zero external imports, zero unproven
  assumptions, zero escape hatches, zero warnings).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/v091_gate_monotone_proof.lean
-/

namespace ZedVerify.V091GateMonotone

/-! ## Part 1: Mandatory Release Gates & Monotone Verdict Lattice -/

/-- The 5 mandatory pre-release verification gates for ZedPL `v0.9.1`. -/
inductive GateId where
  | bootstrapFixpoint -- Stage 2 / Stage 3 bit-identical bootstrap fixpoint
  | selfFuzzing       -- Self-hosted compiler & runtime fuzzing campaign
  | installer16       -- 16-target installer verification matrix
  | leanZeroTrust     -- Lean 4 `--trust=0 -DwarningAsError=true` proof suite
  | zeroLeakRtg       -- Zero-leak Runtime Garbage / Perceus RTG verification
  deriving DecidableEq, Repr

/-- Canonical ordered list of all 5 mandatory pre-release gates. -/
def mandatoryGates : List GateId :=
  [.bootstrapFixpoint, .selfFuzzing, .installer16, .leanZeroTrust, .zeroLeakRtg]

/-- Every `GateId` constructor is included in `mandatoryGates`. -/
theorem mem_mandatoryGates (g : GateId) : g ∈ mandatoryGates := by
  cases g <;> simp [mandatoryGates]

/-- Outcome of evaluating a single release gate. -/
inductive GateVerdict where
  | fail (code : Nat) -- Gate executed and failed with diagnostic code
  | pending           -- Gate has not completed or was skipped
  | pass              -- Gate completed and passed all invariants
  deriving DecidableEq, Repr

/-- Boolean predicate testing whether a gate verdict is `pass`. -/
def GateVerdict.isPass : GateVerdict → Bool
  | .pass => true
  | _     => false

theorem GateVerdict.isPass_eq_true_iff (v : GateVerdict) :
    v.isPass = true ↔ v = .pass := by
  cases v <;> simp [GateVerdict.isPass]

theorem GateVerdict.isPass_eq_false_iff (v : GateVerdict) :
    v.isPass = false ↔ v ≠ .pass := by
  cases v <;> simp [GateVerdict.isPass]

/-- Monotone approval rank: `fail _ < pending < pass`. -/
def verdictRank : GateVerdict → Nat
  | .fail _  => 0
  | .pending => 1
  | .pass    => 2

/-- Monotone preorder on gate verdicts (`a ≤ b` iff `b` is at least as passing as `a`). -/
def VerdictLe (a b : GateVerdict) : Prop :=
  verdictRank a ≤ verdictRank b

theorem VerdictLe.refl (v : GateVerdict) : VerdictLe v v :=
  Nat.le_refl (verdictRank v)

theorem VerdictLe.trans {a b c : GateVerdict}
    (hab : VerdictLe a b) (hbc : VerdictLe b c) : VerdictLe a c :=
  Nat.le_trans hab hbc

theorem VerdictLe.pass_top (v : GateVerdict) : VerdictLe v .pass := by
  cases v <;> simp [VerdictLe, verdictRank]

theorem VerdictLe.fail_bot (code : Nat) (v : GateVerdict) : VerdictLe (.fail code) v := by
  cases v <;> simp [VerdictLe, verdictRank]

theorem VerdictLe.pass_preserved {a b : GateVerdict}
    (hle : VerdictLe a b) (ha : a = .pass) : b = .pass := by
  subst ha
  cases b with
  | pass => rfl
  | pending => simp [VerdictLe, verdictRank] at hle
  | fail c => simp [VerdictLe, verdictRank] at hle

/-- Pointwise meet (conjunction) of two gate verdicts: `pass` iff both are `pass`. -/
def verdictMeet (a b : GateVerdict) : GateVerdict :=
  if verdictRank a ≤ verdictRank b then a else b

/-- Pointwise join (best outcome) of two gate verdicts: `pass` if either is `pass`. -/
def verdictJoin (a b : GateVerdict) : GateVerdict :=
  if verdictRank a ≤ verdictRank b then b else a

theorem verdictMeet_eq_pass_iff (a b : GateVerdict) :
    verdictMeet a b = .pass ↔ a = .pass ∧ b = .pass := by
  cases a <;> cases b <;> simp [verdictMeet, verdictRank]

theorem verdictJoin_eq_pass_iff (a b : GateVerdict) :
    verdictJoin a b = .pass ↔ a = .pass ∨ b = .pass := by
  cases a <;> cases b <;> simp [verdictJoin, verdictRank]

/-! ## Part 2: Gate Board & Concrete Operational Evidence Models -/

/-- A gate board assigns a `GateVerdict` to each mandatory gate. -/
structure GateBoard where
  verdict : GateId → GateVerdict

namespace GateBoard

/-- Updates the verdict of a single gate `g` on board `b`. -/
def update (b : GateBoard) (g : GateId) (v : GateVerdict) : GateBoard :=
  { verdict := fun x => if x == g then v else b.verdict x }

theorem update_same (b : GateBoard) (g : GateId) (v : GateVerdict) :
    (b.update g v).verdict g = v := by
  simp [update]

theorem update_other (b : GateBoard) {g x : GateId} (h : x ≠ g) (v : GateVerdict) :
    (b.update g v).verdict x = b.verdict x := by
  simp [update, h]

/-- Pointwise monotone ordering on gate boards. -/
def Le (b1 b2 : GateBoard) : Prop :=
  ∀ g : GateId, VerdictLe (b1.verdict g) (b2.verdict g)

/-- Pointwise meet of two gate boards (both CI runs must pass every gate). -/
def meet (b1 b2 : GateBoard) : GateBoard :=
  { verdict := fun g => verdictMeet (b1.verdict g) (b2.verdict g) }

/-- Pointwise join of two gate boards (retains the higher verdict per gate). -/
def join (b1 b2 : GateBoard) : GateBoard :=
  { verdict := fun g => verdictJoin (b1.verdict g) (b2.verdict g) }

theorem Le.refl (b : GateBoard) : Le b b :=
  fun g => VerdictLe.refl (b.verdict g)

theorem Le.trans {b1 b2 b3 : GateBoard} (h12 : Le b1 b2) (h23 : Le b2 b3) : Le b1 b3 :=
  fun g => VerdictLe.trans (h12 g) (h23 g)

theorem Le.join_left (b1 b2 : GateBoard) : Le b1 (join b1 b2) := by
  intro g
  dsimp [join, verdictJoin, VerdictLe]
  split
  · assumption
  · exact Nat.le_refl _

theorem Le.join_right (b1 b2 : GateBoard) : Le b2 (join b1 b2) := by
  intro g
  dsimp [join, verdictJoin, VerdictLe]
  split
  · exact Nat.le_refl _
  · rename_i h
    exact Nat.le_of_lt (Nat.lt_of_not_ge h)

end GateBoard

/-- Concrete operational evidence for the Stage 2 / Stage 3 bootstrap fixpoint gate. -/
structure BootstrapEvidence where
  ran        : Bool
  stage2Hash : Nat
  stage3Hash : Nat
  deriving DecidableEq, Repr

def evalBootstrap (e : BootstrapEvidence) : GateVerdict :=
  if !e.ran then .pending
  else if e.stage2Hash == e.stage3Hash then .pass
  else .fail 1

/-- Concrete operational evidence for the self-fuzzing gate. -/
structure FuzzEvidence where
  ran         : Bool
  iterations  : Nat
  minRequired : Nat
  crashes     : Nat
  deriving DecidableEq, Repr

def evalFuzz (e : FuzzEvidence) : GateVerdict :=
  if !e.ran then .pending
  else if e.crashes == 0 && decide (e.minRequired ≤ e.iterations) then .pass
  else .fail 2

/-- Concrete operational evidence for the 16-installer verification matrix. -/
structure Installer16Evidence where
  targetResults : List Bool
  deriving DecidableEq, Repr

def evalInstaller16 (e : Installer16Evidence) : GateVerdict :=
  if e.targetResults.length < 16 then .pending
  else if e.targetResults.length == 16 && e.targetResults.all id then .pass
  else .fail 3

/-- Concrete operational evidence for Lean 4 zero-trust verification. -/
structure LeanZeroTrustEvidence where
  ran                 : Bool
  trustLevel          : Nat
  warningsAsError     : Bool
  exitCode            : Nat
  forbiddenConstructs : Nat
  deriving DecidableEq, Repr

def evalLeanZeroTrust (e : LeanZeroTrustEvidence) : GateVerdict :=
  if !e.ran then .pending
  else if e.trustLevel == 0 && e.warningsAsError && e.exitCode == 0 && e.forbiddenConstructs == 0 then .pass
  else .fail 4

/-- Concrete operational evidence for zero-leak RTG verification. -/
structure ZeroLeakRtgEvidence where
  ran         : Bool
  strictMode  : Bool
  liveObjects : Nat
  leakedBytes : Nat
  deriving DecidableEq, Repr

def evalZeroLeakRtg (e : ZeroLeakRtgEvidence) : GateVerdict :=
  if !e.ran then .pending
  else if e.strictMode && e.liveObjects == 0 && e.leakedBytes == 0 then .pass
  else .fail 5

/-- Complete pre-release evidence bundle for ZedPL `v0.9.1`. -/
structure ReleaseEvidence where
  bootstrap : BootstrapEvidence
  fuzz      : FuzzEvidence
  installer : Installer16Evidence
  lean      : LeanZeroTrustEvidence
  rtg       : ZeroLeakRtgEvidence
  deriving DecidableEq, Repr

/-- Evaluates a concrete `ReleaseEvidence` bundle into a `GateBoard`. -/
def boardOfEvidence (ev : ReleaseEvidence) : GateBoard :=
  { verdict := fun
      | .bootstrapFixpoint => evalBootstrap ev.bootstrap
      | .selfFuzzing       => evalFuzz ev.fuzz
      | .installer16       => evalInstaller16 ev.installer
      | .leanZeroTrust     => evalLeanZeroTrust ev.lean
      | .zeroLeakRtg       => evalZeroLeakRtg ev.rtg }

/-! ## Part 3: Release Gate Decision & Tag Publishing State Machine -/

/-- Executable boolean conjunction over all 5 mandatory gates. -/
def allMandatoryPassBool (b : GateBoard) : Bool :=
  mandatoryGates.all (fun g => (b.verdict g).isPass)

/-- Logical specification: every mandatory gate has verdict `pass`. -/
def AllMandatoryPass (b : GateBoard) : Prop :=
  ∀ g : GateId, b.verdict g = .pass

/-- List of all mandatory gates that have not passed (`pending` or `fail`). -/
def failingGates (b : GateBoard) : List GateId :=
  mandatoryGates.filter (fun g => !(b.verdict g).isPass)

/-- Result of evaluating whether a release tag may be minted. -/
inductive ReleaseDecision where
  | allowTag (tag : String)
  | blockTag (failedGates : List GateId)
  deriving DecidableEq, Repr

/-- Fail-closed pre-release gate evaluator. -/
def evaluateRelease (tag : String) (b : GateBoard) : ReleaseDecision :=
  if allMandatoryPassBool b then
    .allowTag tag
  else
    .blockTag (failingGates b)

/-- Proposition asserting that tagging `tag` is permitted under gate board `b`. -/
def releaseTagPermitted (tag : String) (b : GateBoard) : Prop :=
  evaluateRelease tag b = .allowTag tag

/-- Repository release-tag state tracked across release attempts. -/
structure RepoTagState where
  publishedTags : List String
  lastBlocked   : List GateId
  deriving DecidableEq, Repr

/-- Attempts to publish `tag` gated by `evaluateRelease`. Fails closed on any non-passing gate. -/
def tryPublishTag (tag : String) (b : GateBoard) (st : RepoTagState) : RepoTagState :=
  match evaluateRelease tag b with
  | .allowTag t      => { publishedTags := t :: st.publishedTags, lastBlocked := [] }
  | .blockTag failed => { publishedTags := st.publishedTags, lastBlocked := failed }

/-- Executes a sequence of release-tag attempts against a repository state. -/
def runPipeline (steps : List (String × GateBoard)) (st : RepoTagState) : RepoTagState :=
  match steps with
  | []                 => st
  | (tag, b) :: rest   => runPipeline rest (tryPublishTag tag b st)

/-! ## Part 4: Core Soundness, Monotonicity & State-Machine Theorems -/

/-- Theorem 1: Executable `allMandatoryPassBool` is sound and complete for `AllMandatoryPass`. -/
theorem allMandatoryPassBool_iff (b : GateBoard) :
    allMandatoryPassBool b = true ↔ AllMandatoryPass b := by
  constructor
  · intro hAll g
    have hMem : g ∈ mandatoryGates := mem_mandatoryGates g
    have hPass : (b.verdict g).isPass = true := (List.all_eq_true.mp hAll) g hMem
    exact (GateVerdict.isPass_eq_true_iff (b.verdict g)).mp hPass
  · intro hAll
    apply List.all_eq_true.mpr
    intro g _
    exact (GateVerdict.isPass_eq_true_iff (b.verdict g)).mpr (hAll g)

/-- Theorem 2: A release tag is permitted iff every mandatory gate passes. -/
theorem releaseTagPermitted_iff_all_gates_pass (tag : String) (b : GateBoard) :
    releaseTagPermitted tag b ↔ AllMandatoryPass b := by
  unfold releaseTagPermitted evaluateRelease
  cases h : allMandatoryPassBool b with
  | true =>
      simp [(allMandatoryPassBool_iff b).mp h]
  | false =>
      constructor
      · intro hEq
        cases hEq
      · intro hAll
        have hTrue : allMandatoryPassBool b = true := (allMandatoryPassBool_iff b).mpr hAll
        rw [h] at hTrue
        cases hTrue

/-- Theorem 3: Explicit 5-way conjunction soundness & completeness for ZedPL `v0.9.1`. -/
theorem releaseTagPermitted_iff_five_conjunction (tag : String) (b : GateBoard) :
    releaseTagPermitted tag b ↔
      b.verdict .bootstrapFixpoint = .pass ∧
      b.verdict .selfFuzzing = .pass ∧
      b.verdict .installer16 = .pass ∧
      b.verdict .leanZeroTrust = .pass ∧
      b.verdict .zeroLeakRtg = .pass := by
  rw [releaseTagPermitted_iff_all_gates_pass]
  constructor
  · intro h
    exact ⟨h .bootstrapFixpoint, h .selfFuzzing, h .installer16, h .leanZeroTrust, h .zeroLeakRtg⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ g
    cases g with
    | bootstrapFixpoint => exact h1
    | selfFuzzing       => exact h2
    | installer16       => exact h3
    | leanZeroTrust     => exact h4
    | zeroLeakRtg       => exact h5

/-- Theorem 4: Release permission is monotone under pointwise gate-verdict improvement. -/
theorem releaseTagPermitted_monotone (tag : String) (b1 b2 : GateBoard)
    (hle : GateBoard.Le b1 b2) :
    releaseTagPermitted tag b1 → releaseTagPermitted tag b2 := by
  rw [releaseTagPermitted_iff_all_gates_pass, releaseTagPermitted_iff_all_gates_pass]
  intro h1 g
  exact VerdictLe.pass_preserved (hle g) (h1 g)

/-- Theorem 5: Release blocking is antitone: if a stronger board is blocked, any weaker board is blocked. -/
theorem releaseTagBlocked_antitone (tag : String) (b1 b2 : GateBoard)
    (hle : GateBoard.Le b1 b2) :
    ¬ releaseTagPermitted tag b2 → ¬ releaseTagPermitted tag b1 := by
  intro hNot2 h1
  exact hNot2 (releaseTagPermitted_monotone tag b1 b2 hle h1)

/-- Theorem 6: Single-gate veto — regressing any single gate to non-`pass` blocks the release. -/
theorem single_gate_regression_blocks_release (tag : String) (b : GateBoard)
    (g : GateId) (v : GateVerdict) (hNotPass : v ≠ .pass) :
    ¬ releaseTagPermitted tag (b.update g v) := by
  rw [releaseTagPermitted_iff_all_gates_pass]
  intro hAll
  have hg := hAll g
  rw [GateBoard.update_same] at hg
  exact hNotPass hg

/-- Theorem 7: Exact membership characterization of `failingGates`. -/
theorem mem_failingGates_iff (b : GateBoard) (g : GateId) :
    g ∈ failingGates b ↔ b.verdict g ≠ .pass := by
  unfold failingGates
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, hNotPass⟩
    have hFalse : (b.verdict g).isPass = false := by
      cases hp : (b.verdict g).isPass <;> simp [hp] at hNotPass ⊢
    exact (GateVerdict.isPass_eq_false_iff (b.verdict g)).mp hFalse
  · intro hNe
    refine ⟨mem_mandatoryGates g, ?_⟩
    have hFalse : (b.verdict g).isPass = false :=
      (GateVerdict.isPass_eq_false_iff (b.verdict g)).mpr hNe
    simp [hFalse]

/-- Theorem 8: Diagnostic completeness — `failingGates` is empty iff tagging is permitted. -/
theorem failingGates_empty_iff_permitted (tag : String) (b : GateBoard) :
    failingGates b = [] ↔ releaseTagPermitted tag b := by
  rw [releaseTagPermitted_iff_all_gates_pass]
  constructor
  · intro hEmpty g
    by_cases hPass : b.verdict g = .pass
    · exact hPass
    · have hMem : g ∈ failingGates b := (mem_failingGates_iff b g).mpr hPass
      rw [hEmpty] at hMem
      cases hMem
  · intro hAll
    cases hList : failingGates b with
    | nil => rfl
    | cons g rest =>
        have hMem : g ∈ failingGates b := by rw [hList]; exact List.mem_cons_self
        have hNe : b.verdict g ≠ .pass := (mem_failingGates_iff b g).mp hMem
        exact False.elim (hNe (hAll g))

/-- Theorem 9: Every `blockTag` decision reports a non-empty list of failing mandatory gates. -/
theorem blockTag_nonempty_diagnostics (tag : String) (b : GateBoard) (failed : List GateId)
    (hBlock : evaluateRelease tag b = .blockTag failed) :
    failed ≠ [] := by
  unfold evaluateRelease at hBlock
  cases hAll : allMandatoryPassBool b with
  | true =>
      simp [hAll] at hBlock
  | false =>
      simp [hAll] at hBlock
      subst hBlock
      intro hEmpty
      have hPerm : releaseTagPermitted tag b := (failingGates_empty_iff_permitted tag b).mp hEmpty
      have hAllProp : AllMandatoryPass b := (releaseTagPermitted_iff_all_gates_pass tag b).mp hPerm
      have hTrue : allMandatoryPassBool b = true := (allMandatoryPassBool_iff b).mpr hAllProp
      rw [hAll] at hTrue
      cases hTrue

/-- Theorem 10: Lattice meet (conjunction of two CI runs) permits tagging iff both runs permit it. -/
theorem board_meet_permitted_iff (tag : String) (b1 b2 : GateBoard) :
    releaseTagPermitted tag (GateBoard.meet b1 b2) ↔
      releaseTagPermitted tag b1 ∧ releaseTagPermitted tag b2 := by
  rw [releaseTagPermitted_iff_all_gates_pass,
      releaseTagPermitted_iff_all_gates_pass,
      releaseTagPermitted_iff_all_gates_pass]
  constructor
  · intro hMeet
    refine ⟨fun g => ?_, fun g => ?_⟩
    · exact ((verdictMeet_eq_pass_iff _ _).mp (hMeet g)).1
    · exact ((verdictMeet_eq_pass_iff _ _).mp (hMeet g)).2
  · rintro ⟨h1, h2⟩ g
    exact (verdictMeet_eq_pass_iff _ _).mpr ⟨h1 g, h2 g⟩

/-- Theorem 11: Lattice join preserves release permission from either board. -/
theorem board_join_preserves_permitted (tag : String) (b1 b2 : GateBoard) :
    (releaseTagPermitted tag b1 ∨ releaseTagPermitted tag b2) →
      releaseTagPermitted tag (GateBoard.join b1 b2) := by
  intro hOr
  cases hOr with
  | inl h1 => exact releaseTagPermitted_monotone tag b1 _ (GateBoard.Le.join_left b1 b2) h1
  | inr h2 => exact releaseTagPermitted_monotone tag b2 _ (GateBoard.Le.join_right b1 b2) h2

/-- Theorem 12: Fail-closed tag publication — if any mandatory gate fails, `publishedTags` is untouched. -/
theorem tryPublishTag_fail_closed (tag : String) (b : GateBoard) (st : RepoTagState)
    (hNotAll : ¬ AllMandatoryPass b) :
    (tryPublishTag tag b st).publishedTags = st.publishedTags := by
  unfold tryPublishTag
  cases hEval : evaluateRelease tag b with
  | blockTag failed => rfl
  | allowTag t =>
      have hAll : AllMandatoryPass b := by
        unfold evaluateRelease at hEval
        cases hBool : allMandatoryPassBool b with
        | true => exact (allMandatoryPassBool_iff b).mp hBool
        | false => simp [hBool] at hEval
      exact False.elim (hNotAll hAll)

/-- Theorem 13: Multi-step pipeline induction — every newly published tag passed all 5 mandatory gates. -/
theorem runPipeline_only_publishes_verified_tags
    (steps : List (String × GateBoard)) (st : RepoTagState) (t : String)
    (hMem : t ∈ (runPipeline steps st).publishedTags) :
    t ∈ st.publishedTags ∨ ∃ b : GateBoard, (t, b) ∈ steps ∧ AllMandatoryPass b := by
  induction steps generalizing st with
  | nil =>
      exact Or.inl hMem
  | cons hd tl ih =>
      rcases hd with ⟨tag, b⟩
      dsimp [runPipeline] at hMem
      rcases ih (tryPublishTag tag b st) hMem with hInNext | ⟨b', hInTl, hAll'⟩
      · by_cases hAll : AllMandatoryPass b
        · have hBool : allMandatoryPassBool b = true := (allMandatoryPassBool_iff b).mpr hAll
          have hEval : evaluateRelease tag b = .allowTag tag := by
            simp [evaluateRelease, hBool]
          have hPub : (tryPublishTag tag b st).publishedTags = tag :: st.publishedTags := by
            simp [tryPublishTag, hEval]
          rw [hPub] at hInNext
          cases List.mem_cons.mp hInNext with
          | inl hEq =>
              subst hEq
              exact Or.inr ⟨b, List.mem_cons_self, hAll⟩
          | inr hOld =>
              exact Or.inl hOld
        · rw [tryPublishTag_fail_closed tag b st hAll] at hInNext
          exact Or.inl hInNext
      · exact Or.inr ⟨b', List.mem_cons_of_mem _ hInTl, hAll'⟩

/-! ## Part 5: End-to-End Concrete Operational Evidence Soundness -/

theorem evalBootstrap_eq_pass_iff (e : BootstrapEvidence) :
    evalBootstrap e = .pass ↔ e.ran = true ∧ e.stage2Hash = e.stage3Hash := by
  unfold evalBootstrap
  cases hRan : e.ran with
  | false => simp
  | true =>
      by_cases hEq : e.stage2Hash = e.stage3Hash
      · simp [hEq]
      · simp [hEq]

theorem evalFuzz_eq_pass_iff (e : FuzzEvidence) :
    evalFuzz e = .pass ↔ e.ran = true ∧ e.crashes = 0 ∧ e.minRequired ≤ e.iterations := by
  unfold evalFuzz
  cases hRan : e.ran with
  | false => simp
  | true =>
      by_cases hC : e.crashes = 0
      · by_cases hI : e.minRequired ≤ e.iterations
        · simp [hC, hI]
        · simp [hC, hI]
      · simp [hC]

theorem evalInstaller16_eq_pass_iff (e : Installer16Evidence) :
    evalInstaller16 e = .pass ↔
      e.targetResults.length = 16 ∧ ∀ r ∈ e.targetResults, r = true := by
  unfold evalInstaller16
  by_cases hLt : e.targetResults.length < 16
  · have hNe : e.targetResults.length ≠ 16 := Nat.ne_of_lt hLt
    simp [hLt, hNe]
  · simp only [hLt, ↓reduceIte]
    by_cases hEq : e.targetResults.length = 16
    · simp only [hEq, beq_self_eq_true, Bool.true_and, true_and]
      cases hAll : e.targetResults.all id with
      | true =>
          simp only [↓reduceIte, true_iff]
          intro r hr
          exact List.all_eq_true.mp hAll r hr
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
          intro hForall
          have hTrue : e.targetResults.all id = true :=
            List.all_eq_true.mpr (fun r hr => hForall r hr)
          rw [hAll] at hTrue
          cases hTrue
    · simp [hEq]

theorem evalLeanZeroTrust_eq_pass_iff (e : LeanZeroTrustEvidence) :
    evalLeanZeroTrust e = .pass ↔
      e.ran = true ∧ e.trustLevel = 0 ∧ e.warningsAsError = true ∧
      e.exitCode = 0 ∧ e.forbiddenConstructs = 0 := by
  unfold evalLeanZeroTrust
  cases hRan : e.ran with
  | false => simp
  | true =>
      cases hW : e.warningsAsError with
      | false => simp
      | true =>
          by_cases hT : e.trustLevel = 0
          · by_cases hE : e.exitCode = 0
            · by_cases hF : e.forbiddenConstructs = 0
              · simp [hT, hE, hF]
              · simp [hT, hE, hF]
            · simp [hT, hE]
          · simp [hT]

theorem evalZeroLeakRtg_eq_pass_iff (e : ZeroLeakRtgEvidence) :
    evalZeroLeakRtg e = .pass ↔
      e.ran = true ∧ e.strictMode = true ∧ e.liveObjects = 0 ∧ e.leakedBytes = 0 := by
  unfold evalZeroLeakRtg
  cases hRan : e.ran with
  | false => simp
  | true =>
      cases hS : e.strictMode with
      | false => simp
      | true =>
          by_cases hL : e.liveObjects = 0
          · by_cases hB : e.leakedBytes = 0
            · simp [hL, hB]
            · simp [hL, hB]
          · simp [hL]

/-- Theorem 14: End-to-end concrete evidence soundness — `v0.9.1` tagging is permitted iff every
    concrete operational invariant across all 5 mandatory gates holds simultaneously. -/
theorem evidence_release_soundness (tag : String) (ev : ReleaseEvidence) :
    releaseTagPermitted tag (boardOfEvidence ev) ↔
      (ev.bootstrap.ran = true ∧ ev.bootstrap.stage2Hash = ev.bootstrap.stage3Hash) ∧
      (ev.fuzz.ran = true ∧ ev.fuzz.crashes = 0 ∧ ev.fuzz.minRequired ≤ ev.fuzz.iterations) ∧
      (ev.installer.targetResults.length = 16 ∧ ∀ r ∈ ev.installer.targetResults, r = true) ∧
      (ev.lean.ran = true ∧ ev.lean.trustLevel = 0 ∧ ev.lean.warningsAsError = true ∧
        ev.lean.exitCode = 0 ∧ ev.lean.forbiddenConstructs = 0) ∧
      (ev.rtg.ran = true ∧ ev.rtg.strictMode = true ∧
        ev.rtg.liveObjects = 0 ∧ ev.rtg.leakedBytes = 0) := by
  rw [releaseTagPermitted_iff_five_conjunction]
  dsimp [boardOfEvidence]
  rw [evalBootstrap_eq_pass_iff,
      evalFuzz_eq_pass_iff,
      evalInstaller16_eq_pass_iff,
      evalLeanZeroTrust_eq_pass_iff,
      evalZeroLeakRtg_eq_pass_iff]

/-! ## Part 6: Concrete Witnesses & Negative-Control Counterexamples -/

/-- Canonical passing evidence bundle for ZedPL `v0.9.1`. -/
def validV091Evidence : ReleaseEvidence :=
  { bootstrap := { ran := true, stage2Hash := 0x0910A1B2, stage3Hash := 0x0910A1B2 }
    fuzz      := { ran := true, iterations := 100000, minRequired := 50000, crashes := 0 }
    installer := { targetResults := List.replicate 16 true }
    lean      := { ran := true, trustLevel := 0, warningsAsError := true,
                   exitCode := 0, forbiddenConstructs := 0 }
    rtg       := { ran := true, strictMode := true, liveObjects := 0, leakedBytes := 0 } }

/-- Positive witness: when all 5 mandatory gates pass, `"v0.9.1"` is permitted. -/
theorem pos_v091_all_five_gates_pass_allows_tag :
    evaluateRelease "v0.9.1" (boardOfEvidence validV091Evidence) = .allowTag "v0.9.1" := rfl

/-- Negative control 1: Bootstrap Stage 2 / Stage 3 hash mismatch blocks `"v0.9.1"`. -/
theorem neg_bootstrap_mismatch_blocks :
    let ev := { validV091Evidence with
      bootstrap := { ran := true, stage2Hash := 0x0910A1B2, stage3Hash := 0xDEAD0001 } }
    evaluateRelease "v0.9.1" (boardOfEvidence ev) = .blockTag [.bootstrapFixpoint] := rfl

/-- Negative control 2: A single self-fuzzing crash blocks `"v0.9.1"`. -/
theorem neg_fuzz_crash_blocks :
    let ev := { validV091Evidence with
      fuzz := { ran := true, iterations := 100000, minRequired := 50000, crashes := 1 } }
    evaluateRelease "v0.9.1" (boardOfEvidence ev) = .blockTag [.selfFuzzing] := rfl

/-- Negative control 3: Only 15 of 16 installers verified (even if all 15 passed) blocks `"v0.9.1"`. -/
theorem neg_installer_15_of_16_blocks :
    let ev := { validV091Evidence with
      installer := { targetResults := List.replicate 15 true } }
    evaluateRelease "v0.9.1" (boardOfEvidence ev) = .blockTag [.installer16] := rfl

/-- Negative control 4: 16 installers ran with 1 failure blocks `"v0.9.1"`. -/
theorem neg_installer_1_of_16_failed_blocks :
    let ev := { validV091Evidence with
      installer := { targetResults := false :: List.replicate 15 true } }
    evaluateRelease "v0.9.1" (boardOfEvidence ev) = .blockTag [.installer16] := rfl

/-- Negative control 5: Non-zero Lean trust level (`--trust=1`) blocks `"v0.9.1"`. -/
theorem neg_lean_nonzero_trust_blocks :
    let ev := { validV091Evidence with
      lean := { ran := true, trustLevel := 1, warningsAsError := true,
                exitCode := 0, forbiddenConstructs := 0 } }
    evaluateRelease "v0.9.1" (boardOfEvidence ev) = .blockTag [.leanZeroTrust] := rfl

/-- Negative control 6: Any forbidden unproven construct in Lean blocks `"v0.9.1"`. -/
theorem neg_lean_forbidden_construct_blocks :
    let ev := { validV091Evidence with
      lean := { ran := true, trustLevel := 0, warningsAsError := true,
                exitCode := 0, forbiddenConstructs := 1 } }
    evaluateRelease "v0.9.1" (boardOfEvidence ev) = .blockTag [.leanZeroTrust] := rfl

/-- Negative control 7: Non-zero RTG live objects (memory leak) blocks `"v0.9.1"`. -/
theorem neg_rtg_nonzero_leak_blocks :
    let ev := { validV091Evidence with
      rtg := { ran := true, strictMode := true, liveObjects := 1, leakedBytes := 64 } }
    evaluateRelease "v0.9.1" (boardOfEvidence ev) = .blockTag [.zeroLeakRtg] := rfl

/-- Weakened 4-of-5 quorum policy used as a negative control against strict conjunction. -/
def relaxedQuorumPermits (b : GateBoard) : Bool :=
  decide (4 ≤ (mandatoryGates.filter (fun g => (b.verdict g).isPass)).length)

/-- Negative control 8: Proves a weakened 4-of-5 quorum policy is unsound because it permits
    tagging when Lean `--trust=0` fails, whereas strict conjunction blocks it. -/
theorem neg_relaxed_4of5_quorum_unsound :
    let b := (boardOfEvidence validV091Evidence).update .leanZeroTrust (.fail 4)
    relaxedQuorumPermits b = true ∧ ¬ releaseTagPermitted "v0.9.1" b := by
  refine ⟨rfl, ?_⟩
  exact single_gate_regression_blocks_release "v0.9.1"
    (boardOfEvidence validV091Evidence) .leanZeroTrust (.fail 4) (by intro h; cases h)

end ZedVerify.V091GateMonotone
