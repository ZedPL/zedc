/-
  CodexT7PmuPauseResetAccumulatorSound.lean

  Zero-trust Lean 4.36 formalization (`w71_lean_CodexT7PmuPauseResetAccumulatorSound`):
  Machine-checked soundness of the PMU start/stop/reset accumulator state machine:
  1. Concrete operational model of a capability-gated PMU counter with `stopped`,
     `running`, and `closed` modes, integer accumulator, hardware counter baseline
     anchoring (`segmentStart`), multiplexing telemetry (`timeEnabled`, `timeRunning`),
     generational handle epoch, and reset epoch.
  2. Positive soundness theorems:
     - Preservation of the well-formedness invariant (`PmuWf`) across all single steps
       and arbitrary finite traces, guaranteeing global non-negativity (`0 ≤ accum`,
       `0 ≤ effectiveCount`).
     - Monotonicity of both `accum` and `effectiveCount` across arbitrary reset-free
       traces containing `start`, `stop`, `tick`, and `close`.
     - Exact additive accumulation across single and arbitrary multi-cycle pause/resume
       sequences with zero leakage of paused background ticks.
     - Idempotence of repeated `start` (while running) and repeated `stop` (while stopped).
     - Exact zeroing on `reset` (both `accum = 0`, `effectiveCount = 0`, and timing
       telemetry zeroed) and full post-reset history independence across arbitrary
       subsequent traces.
     - Fail-closed multiplexing and closed-handle validation (`readValidated`) plus
       absorbing closure semantics.
  3. Fail-closed negative-control theorems proving each operational guard is necessary:
     - Missing `segmentStart` re-anchoring on resume leaks paused idle ticks.
     - Unguarded repeated `stop` double-counts prior work.
     - Missing `segmentStart` re-anchoring on `reset` while running breaks exact zeroing.
     - Accepting negative hardware ticks breaks both non-negativity and monotonicity.
     - Omitting the `timeRunning = timeEnabled` check accepts multiplexed readings.
  4. Zero-trust kernel audits (`#guard_msgs in #print axioms ...`).

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexT7PmuPauseResetAccumulatorSound.lean
-/

namespace CodexT7PmuPauseResetAccumulatorSound

/-! ## Part 1: Concrete Operational Model of the PMU Accumulator State Machine -/

/-- Operational lifecycle mode of a PMU counter handle. -/
inductive PmuMode where
  | stopped : PmuMode
  | running : PmuMode
  | closed  : PmuMode
  deriving Repr, DecidableEq

/-- Concrete PMU counter state tracking committed accumulation, active hardware baseline,
    monotone hardware counter, kernel multiplexing timers, and handle/reset epochs. -/
structure PmuState where
  mode         : PmuMode
  accum        : Int
  segmentStart : Int
  hwCounter    : Int
  timeEnabled  : Int
  timeRunning  : Int
  generation   : Nat
  resetEpoch   : Nat
  deriving Repr, DecidableEq

/-- State-machine operations on a PMU handle. -/
inductive PmuOp where
  | start : PmuOp
  | stop  : PmuOp
  | tick  : (delta : Int) → (dtEnabled : Int) → (dtRunning : Int) → PmuOp
  | reset : PmuOp
  | close : PmuOp
  deriving Repr, DecidableEq

/-- Canonical freshly opened PMU handle state at an initial non-negative hardware baseline. -/
def PmuState.init (hw0 : Nat := 0) (gen : Nat := 1) : PmuState :=
  { mode         := .stopped
    accum        := 0
    segmentStart := Int.ofNat hw0
    hwCounter    := Int.ofNat hw0
    timeEnabled  := 0
    timeRunning  := 0
    generation   := gen
    resetEpoch   := 0 }

/-- Physical monotonicity guard on a raw hardware tick `(delta, dtEnabled, dtRunning)`. -/
def validTick (delta dtEnabled dtRunning : Int) : Bool :=
  decide (0 ≤ delta ∧ 0 ≤ dtRunning ∧ dtRunning ≤ dtEnabled)

/-- Live effective count visible from a PMU state: committed `accum` plus the active
    in-flight hardware delta when `running`, or committed `accum` when `stopped`/`closed`. -/
def effectiveCount (s : PmuState) : Int :=
  match s.mode with
  | .running => s.accum + (s.hwCounter - s.segmentStart)
  | .stopped => s.accum
  | .closed  => s.accum

/-- Single-step deterministic transition function for the PMU start/stop/reset state machine. -/
def step (s : PmuState) (op : PmuOp) : PmuState :=
  match s.mode with
  | .closed => s
  | .stopped =>
      match op with
      | .start =>
          { s with mode := .running, segmentStart := s.hwCounter }
      | .stop =>
          s
      | .tick delta dtEnabled dtRunning =>
          if validTick delta dtEnabled dtRunning then
            { s with hwCounter := s.hwCounter + delta }
          else
            s
      | .reset =>
          { s with
            accum        := 0
            segmentStart := s.hwCounter
            timeEnabled  := 0
            timeRunning  := 0
            resetEpoch   := s.resetEpoch + 1 }
      | .close =>
          { s with
            mode       := .closed
            generation := s.generation + 1 }
  | .running =>
      match op with
      | .start =>
          s
      | .stop =>
          { s with
            mode         := .stopped
            accum        := s.accum + (s.hwCounter - s.segmentStart)
            segmentStart := s.hwCounter }
      | .tick delta dtEnabled dtRunning =>
          if validTick delta dtEnabled dtRunning then
            { s with
              hwCounter   := s.hwCounter + delta
              timeEnabled := s.timeEnabled + dtEnabled
              timeRunning := s.timeRunning + dtRunning }
          else
            s
      | .reset =>
          { s with
            accum        := 0
            segmentStart := s.hwCounter
            timeEnabled  := 0
            timeRunning  := 0
            resetEpoch   := s.resetEpoch + 1 }
      | .close =>
          { s with
            mode         := .closed
            accum        := s.accum + (s.hwCounter - s.segmentStart)
            segmentStart := s.hwCounter
            generation   := s.generation + 1 }

/-- Multi-step trace execution over a finite list of PMU operations. -/
def execTrace (s : PmuState) (ops : List PmuOp) : PmuState :=
  ops.foldl step s

/-- Fail-closed validated counter read matching `zed/selfhost/rt/pmu_port.zed` (`pmu_validate_sample`):
    rejects closed handles and any multiplexed or zero-running-time reading. -/
def readValidated (s : PmuState) : Option Int :=
  match s.mode with
  | .closed => none
  | .stopped | .running =>
      if s.timeRunning > 0 && s.timeRunning == s.timeEnabled then
        some (effectiveCount s)
      else
        none

/-- Core well-formedness invariant preserved by all transitions of the PMU state machine. -/
structure PmuWf (s : PmuState) : Prop where
  accum_nonneg    : 0 ≤ s.accum
  hw_nonneg       : 0 ≤ s.hwCounter
  seg_nonneg      : 0 ≤ s.segmentStart
  running_ordered : s.mode = .running → s.segmentStart ≤ s.hwCounter
  time_nonneg     : 0 ≤ s.timeRunning
  time_ordered    : s.timeRunning ≤ s.timeEnabled

/-- A single pause/resume cycle specification: active work tick followed by paused idle tick. -/
structure PauseResumeCycle where
  workDelta    : Int
  workEnabled  : Int
  workRunning  : Int
  idleDelta    : Int
  idleEnabled  : Int
  idleRunning  : Int
  deriving Repr, DecidableEq

/-- Well-formedness predicate for a pause/resume cycle's tick parameters. -/
def PauseResumeCycle.valid (c : PauseResumeCycle) : Prop :=
  0 ≤ c.workDelta ∧ 0 ≤ c.workRunning ∧ c.workRunning ≤ c.workEnabled ∧
  0 ≤ c.idleDelta ∧ 0 ≤ c.idleRunning ∧ c.idleRunning ≤ c.idleEnabled

/-- Operations corresponding to one full `start -> work tick -> stop -> idle tick` cycle. -/
def cycleOps (c : PauseResumeCycle) : List PmuOp :=
  [ .start
  , .tick c.workDelta c.workEnabled c.workRunning
  , .stop
  , .tick c.idleDelta c.idleEnabled c.idleRunning ]

/-- Operations corresponding to a sequence of pause/resume cycles. -/
def multiCycleOps (cs : List PauseResumeCycle) : List PmuOp :=
  cs.flatMap cycleOps

/-- Exact sum of active work deltas across a list of pause/resume cycles. -/
def totalWorkDelta : List PauseResumeCycle → Int
  | []      => 0
  | c :: cs => c.workDelta + totalWorkDelta cs

/-! ## Part 2: Positive Soundness Theorems -/

/-- Helper lemma unfolding `execTrace` on `[]`. -/
theorem execTrace_nil (s : PmuState) : execTrace s [] = s := rfl

/-- Helper lemma unfolding `execTrace` on `op :: ops`. -/
theorem execTrace_cons (s : PmuState) (op : PmuOp) (ops : List PmuOp) :
    execTrace s (op :: ops) = execTrace (step s op) ops := rfl

/-- Helper lemma showing `execTrace` distributes over list append. -/
theorem execTrace_append (s : PmuState) (ops1 ops2 : List PmuOp) :
    execTrace s (ops1 ++ ops2) = execTrace (execTrace s ops1) ops2 := by
  induction ops1 generalizing s with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, execTrace_cons]
      exact ih (step s op)

/-- Theorem 1 (Initial State Well-Formedness & Zeroed Baseline):
    `PmuState.init` satisfies `PmuWf`, starts in `.stopped` mode, and has exact zero
    accumulator and effective count. -/
theorem init_wf (hw0 gen : Nat) :
    PmuWf (PmuState.init hw0 gen) ∧
    (PmuState.init hw0 gen).mode = .stopped ∧
    (PmuState.init hw0 gen).accum = 0 ∧
    effectiveCount (PmuState.init hw0 gen) = 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · simp [PmuState.init]
  · simp [PmuState.init]
  · simp [PmuState.init]
  · intro h; simp [PmuState.init] at h
  · simp [PmuState.init]
  · simp [PmuState.init]

/-- Theorem 2 (Single-Step Invariant Preservation):
    Every PMU state-machine operation preserves `PmuWf`. -/
theorem step_preserves_wf (s : PmuState) (op : PmuOp) (hwf : PmuWf s) :
    PmuWf (step s op) := by
  cases hmode : s.mode with
  | closed =>
      simp only [step, hmode]
      exact hwf
  | stopped =>
      cases op with
      | start =>
          simp only [step, hmode]
          refine ⟨hwf.accum_nonneg, hwf.hw_nonneg, hwf.hw_nonneg, ?_, hwf.time_nonneg, hwf.time_ordered⟩
          intro _; dsimp only; omega
      | stop =>
          simp only [step, hmode]
          exact hwf
      | tick d te tr =>
          simp only [step, hmode]
          split
          · rename_i hval
            simp only [validTick, decide_eq_true_eq] at hval
            refine ⟨hwf.accum_nonneg, ?_, hwf.seg_nonneg, ?_, hwf.time_nonneg, hwf.time_ordered⟩
            · dsimp only; have := hwf.hw_nonneg; omega
            · intro h; cases h
          · exact hwf
      | reset =>
          simp only [step, hmode]
          refine ⟨?_, hwf.hw_nonneg, hwf.hw_nonneg, ?_, ?_, ?_⟩
          · dsimp only; omega
          · intro h; cases h
          · dsimp only; omega
          · dsimp only; omega
      | close =>
          simp only [step, hmode]
          refine ⟨hwf.accum_nonneg, hwf.hw_nonneg, hwf.seg_nonneg, ?_, hwf.time_nonneg, hwf.time_ordered⟩
          intro h; cases h
  | running =>
      have hord : s.segmentStart ≤ s.hwCounter := hwf.running_ordered hmode
      cases op with
      | start =>
          simp only [step, hmode]
          exact hwf
      | stop =>
          simp only [step, hmode]
          refine ⟨?_, hwf.hw_nonneg, hwf.hw_nonneg, ?_, hwf.time_nonneg, hwf.time_ordered⟩
          · dsimp only; have := hwf.accum_nonneg; omega
          · intro h; cases h
      | tick d te tr =>
          simp only [step, hmode]
          split
          · rename_i hval
            simp only [validTick, decide_eq_true_eq] at hval
            refine ⟨hwf.accum_nonneg, ?_, hwf.seg_nonneg, ?_, ?_, ?_⟩
            · dsimp only; have := hwf.hw_nonneg; omega
            · intro _; dsimp only; omega
            · dsimp only; have := hwf.time_nonneg; omega
            · dsimp only; have := hwf.time_ordered; omega
          · exact hwf
      | reset =>
          simp only [step, hmode]
          refine ⟨?_, hwf.hw_nonneg, hwf.hw_nonneg, ?_, ?_, ?_⟩
          · dsimp only; omega
          · intro _; dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
      | close =>
          simp only [step, hmode]
          refine ⟨?_, hwf.hw_nonneg, hwf.hw_nonneg, ?_, hwf.time_nonneg, hwf.time_ordered⟩
          · dsimp only; have := hwf.accum_nonneg; omega
          · intro h; cases h

/-- Theorem 3 (Global Non-Negativity over Arbitrary Traces):
    Any finite trace preserves `PmuWf`, guaranteeing non-negative `accum` and
    non-negative `effectiveCount`. -/
theorem execTrace_preserves_wf (s : PmuState) (ops : List PmuOp) (hwf : PmuWf s) :
    PmuWf (execTrace s ops) := by
  induction ops generalizing s with
  | nil => exact hwf
  | cons op rest ih =>
      exact ih (step s op) (step_preserves_wf s op hwf)

/-- Corollary: `effectiveCount` is always non-negative on any well-formed state. -/
theorem effectiveCount_nonneg (s : PmuState) (hwf : PmuWf s) :
    0 ≤ effectiveCount s := by
  cases hmode : s.mode with
  | stopped =>
      simp only [effectiveCount, hmode]
      exact hwf.accum_nonneg
  | closed =>
      simp only [effectiveCount, hmode]
      exact hwf.accum_nonneg
  | running =>
      simp only [effectiveCount, hmode]
      have hord := hwf.running_ordered hmode
      have hacc := hwf.accum_nonneg
      omega

/-- Corollary: Every reachable state from `PmuState.init` has non-negative `accum` and
    non-negative `effectiveCount`. -/
theorem reachable_nonneg (hw0 gen : Nat) (ops : List PmuOp) :
    0 ≤ (execTrace (PmuState.init hw0 gen) ops).accum ∧
    0 ≤ effectiveCount (execTrace (PmuState.init hw0 gen) ops) := by
  have hwf := execTrace_preserves_wf (PmuState.init hw0 gen) ops (init_wf hw0 gen).1
  exact ⟨hwf.accum_nonneg, effectiveCount_nonneg _ hwf⟩

/-- Theorem 4 (Single-Step Monotonicity Without Reset):
    Every non-reset operation preserves monotonicity of both committed `accum` and
    live `effectiveCount`. -/
theorem step_nonreset_monotone (s : PmuState) (op : PmuOp) (hwf : PmuWf s) (hnr : op ≠ .reset) :
    s.accum ≤ (step s op).accum ∧ effectiveCount s ≤ effectiveCount (step s op) := by
  cases hmode : s.mode with
  | closed =>
      simp only [step, hmode]
      exact ⟨Int.le_refl _, Int.le_refl _⟩
  | stopped =>
      cases op with
      | start =>
          simp only [step, effectiveCount, hmode]
          omega
      | stop =>
          simp only [step, hmode]
          exact ⟨Int.le_refl _, Int.le_refl _⟩
      | tick d te tr =>
          simp only [step, hmode]
          split
          · simp only [effectiveCount, hmode]; exact ⟨Int.le_refl _, Int.le_refl _⟩
          · exact ⟨Int.le_refl _, Int.le_refl _⟩
      | reset =>
          exact absurd rfl hnr
      | close =>
          simp only [step, effectiveCount, hmode]
          exact ⟨Int.le_refl _, Int.le_refl _⟩
  | running =>
      have hord : s.segmentStart ≤ s.hwCounter := hwf.running_ordered hmode
      cases op with
      | start =>
          simp only [step, hmode]
          exact ⟨Int.le_refl _, Int.le_refl _⟩
      | stop =>
          simp only [step, effectiveCount, hmode]
          omega
      | tick d te tr =>
          simp only [step, hmode]
          split
          · rename_i hval
            simp only [validTick, decide_eq_true_eq] at hval
            simp only [effectiveCount, hmode]
            omega
          · exact ⟨Int.le_refl _, Int.le_refl _⟩
      | reset =>
          exact absurd rfl hnr
      | close =>
          simp only [step, effectiveCount, hmode]
          omega

/-- Theorem 5 (Trace-Level Monotonicity Across Pause/Resume Cycles):
    Across any finite sequence of operations containing no `.reset`, both `accum` and
    `effectiveCount` are monotonically non-decreasing. -/
theorem execTrace_noReset_monotone (s : PmuState) (ops : List PmuOp)
    (hwf : PmuWf s) (hnr : ∀ op ∈ ops, op ≠ .reset) :
    s.accum ≤ (execTrace s ops).accum ∧ effectiveCount s ≤ effectiveCount (execTrace s ops) := by
  induction ops generalizing s with
  | nil =>
      exact ⟨Int.le_refl _, Int.le_refl _⟩
  | cons op rest ih =>
      have hop : op ≠ .reset := hnr op (List.mem_cons_self ..)
      have hrest : ∀ o ∈ rest, o ≠ .reset := fun o ho => hnr o (List.mem_cons_of_mem op ho)
      have hstep := step_nonreset_monotone s op hwf hop
      have hwf' := step_preserves_wf s op hwf
      have htail := ih (step s op) hwf' hrest
      exact ⟨Int.le_trans hstep.1 htail.1, Int.le_trans hstep.2 htail.2⟩

/-- Theorem 6 (Single Pause/Resume Cycle Exact Isolation & Accumulation):
    Starting from a `.stopped` state, executing one valid `PauseResumeCycle` adds
    exactly `c.workDelta` to `accum`, leaks zero `c.idleDelta` paused ticks, and
    returns cleanly to `.stopped`. -/
theorem pause_resume_cycle_exact (s : PmuState) (c : PauseResumeCycle)
    (hstopped : s.mode = .stopped) (hc : c.valid) :
    let s' := execTrace s (cycleOps c)
    s'.mode = .stopped ∧
    s'.accum = s.accum + c.workDelta ∧
    effectiveCount s' = s.accum + c.workDelta ∧
    s'.timeEnabled = s.timeEnabled + c.workEnabled ∧
    s'.timeRunning = s.timeRunning + c.workRunning := by
  rcases hc with ⟨hwd, hwr, hwle, hid, hir, hile⟩
  have hvw : validTick c.workDelta c.workEnabled c.workRunning = true := by
    simp [validTick, hwd, hwr, hwle]
  have hvi : validTick c.idleDelta c.idleEnabled c.idleRunning = true := by
    simp [validTick, hid, hir, hile]
  dsimp only
  simp only [cycleOps, execTrace, List.foldl, step, hstopped, hvw, hvi, ↓reduceIte, effectiveCount]
  refine ⟨trivial, ?_, ?_, trivial, trivial⟩ <;> omega

/-- Theorem 7 (Multi-Cycle Pause/Resume Exact Additive Soundness):
    Across an arbitrary list `cs` of valid pause/resume cycles starting from `.stopped`,
    the final `accum` and `effectiveCount` equal `s.accum + totalWorkDelta cs`,
    completely invariant to all paused idle ticks. -/
theorem multi_cycle_exact_sum (s : PmuState) (cs : List PauseResumeCycle)
    (hstopped : s.mode = .stopped) (hcs : ∀ c ∈ cs, c.valid) :
    let s' := execTrace s (multiCycleOps cs)
    s'.mode = .stopped ∧
    s'.accum = s.accum + totalWorkDelta cs ∧
    effectiveCount s' = s.accum + totalWorkDelta cs := by
  induction cs generalizing s with
  | nil =>
      dsimp only
      simp only [multiCycleOps, List.flatMap_nil, execTrace_nil, totalWorkDelta, effectiveCount,
        hstopped]
      exact ⟨trivial, by omega, by omega⟩
  | cons c rest ih =>
      have hc : c.valid := hcs c (List.mem_cons_self ..)
      have hrest : ∀ c' ∈ rest, c'.valid := fun c' hmem => hcs c' (List.mem_cons_of_mem c hmem)
      dsimp only
      simp only [multiCycleOps, List.flatMap_cons, execTrace_append, totalWorkDelta]
      have h1 := pause_resume_cycle_exact s c hstopped hc
      have h2 := ih (execTrace s (cycleOps c)) h1.1 hrest
      dsimp only [multiCycleOps] at h2
      refine ⟨h2.1, ?_, ?_⟩
      · rw [h2.2.1, h1.2.1]; omega
      · rw [h2.2.2, h1.2.1]; omega

/-- Theorem 8 (Idempotence of Repeated `start` and Repeated `stop`):
    Calling `start` when already `.running` is an exact no-op (preserving in-flight work);
    calling `stop` when already `.stopped` is an exact no-op (preventing double-counting). -/
theorem start_stop_idempotent (s : PmuState) :
    (s.mode = .running → step s .start = s) ∧
    (s.mode = .stopped → step s .stop = s) := by
  constructor
  · intro hr; simp [step, hr]
  · intro hs; simp [step, hs]

/-- Theorem 9 (Exact Zeroing on Reset):
    On any non-closed state (whether `.stopped` or `.running`), `step s .reset` zeroes
    `accum`, `effectiveCount`, `timeEnabled`, and `timeRunning` exactly, preserves `mode`,
    and increments `resetEpoch`. -/
theorem reset_exact_zeroing (s : PmuState) (hopen : s.mode ≠ .closed) :
    let s' := step s .reset
    s'.mode = s.mode ∧
    s'.accum = 0 ∧
    effectiveCount s' = 0 ∧
    s'.timeEnabled = 0 ∧
    s'.timeRunning = 0 ∧
    s'.resetEpoch = s.resetEpoch + 1 := by
  cases hmode : s.mode with
  | closed => exact absurd hmode hopen
  | stopped =>
      simp [step, effectiveCount, hmode]
  | running =>
      simp [step, effectiveCount, hmode]

/-- Equivalence relation capturing observable counter measurements independent of
    absolute `hwCounter`, `generation`, and `resetEpoch`. -/
structure ObsEquiv (s1 s2 : PmuState) : Prop where
  mode_eq    : s1.mode = s2.mode
  accum_eq   : s1.accum = s2.accum
  delta_eq   : s1.mode = .running → s1.hwCounter - s1.segmentStart = s2.hwCounter - s2.segmentStart
  enabled_eq : s1.timeEnabled = s2.timeEnabled
  running_eq : s1.timeRunning = s2.timeRunning

/-- `step` preserves `ObsEquiv` for every operation. -/
theorem step_preserves_obsEquiv (s1 s2 : PmuState) (op : PmuOp) (heq : ObsEquiv s1 s2) :
    ObsEquiv (step s1 op) (step s2 op) := by
  cases hm1 : s1.mode with
  | closed =>
      have hm2 : s2.mode = .closed := heq.mode_eq.symm.trans hm1
      simp only [step, hm1, hm2]
      exact heq
  | stopped =>
      have hm2 : s2.mode = .stopped := heq.mode_eq.symm.trans hm1
      cases op with
      | start =>
          simp only [step, hm1, hm2]
          refine ⟨rfl, heq.accum_eq, ?_, heq.enabled_eq, heq.running_eq⟩
          intro _; dsimp only; omega
      | stop =>
          simp only [step, hm1, hm2]
          exact heq
      | tick d te tr =>
          simp only [step, hm1, hm2]
          split
          · refine ⟨rfl, heq.accum_eq, ?_, heq.enabled_eq, heq.running_eq⟩
            intro h; cases h
          · exact heq
      | reset =>
          simp only [step, hm1, hm2]
          refine ⟨rfl, rfl, ?_, rfl, rfl⟩
          intro h; cases h
      | close =>
          simp only [step, hm1, hm2]
          refine ⟨rfl, heq.accum_eq, ?_, heq.enabled_eq, heq.running_eq⟩
          intro h; cases h
  | running =>
      have hm2 : s2.mode = .running := heq.mode_eq.symm.trans hm1
      have hd : s1.hwCounter - s1.segmentStart = s2.hwCounter - s2.segmentStart := heq.delta_eq hm1
      cases op with
      | start =>
          simp only [step, hm1, hm2]
          exact heq
      | stop =>
          simp only [step, hm1, hm2]
          refine ⟨rfl, ?_, ?_, heq.enabled_eq, heq.running_eq⟩
          · dsimp only; have := heq.accum_eq; omega
          · intro h; cases h
      | tick d te tr =>
          simp only [step, hm1, hm2]
          split
          · refine ⟨rfl, heq.accum_eq, ?_, ?_, ?_⟩
            · intro _; dsimp only; omega
            · dsimp only; have := heq.enabled_eq; omega
            · dsimp only; have := heq.running_eq; omega
          · exact heq
      | reset =>
          simp only [step, hm1, hm2]
          refine ⟨rfl, rfl, ?_, rfl, rfl⟩
          intro _; dsimp only; omega
      | close =>
          simp only [step, hm1, hm2]
          refine ⟨rfl, ?_, ?_, heq.enabled_eq, heq.running_eq⟩
          · dsimp only; have := heq.accum_eq; omega
          · intro h; cases h

/-- `execTrace` preserves `ObsEquiv` for any finite trace. -/
theorem execTrace_preserves_obsEquiv (s1 s2 : PmuState) (ops : List PmuOp) (heq : ObsEquiv s1 s2) :
    ObsEquiv (execTrace s1 ops) (execTrace s2 ops) := by
  induction ops generalizing s1 s2 with
  | nil => exact heq
  | cons op rest ih =>
      exact ih (step s1 op) (step s2 op) (step_preserves_obsEquiv s1 s2 op heq)

/-- Theorem 10 (Post-Reset History Independence):
    Resetting any two non-closed states with the same mode erases all prior counter
    history: executing any identical subsequent trace `ops` yields the exact same
    `accum`, `effectiveCount`, `timeEnabled`, `timeRunning`, and `readValidated`. -/
theorem reset_history_independence (s1 s2 : PmuState) (ops : List PmuOp)
    (hopen1 : s1.mode ≠ .closed) (hmode : s1.mode = s2.mode) :
    let r1 := execTrace (step s1 .reset) ops
    let r2 := execTrace (step s2 .reset) ops
    r1.accum = r2.accum ∧
    effectiveCount r1 = effectiveCount r2 ∧
    r1.timeEnabled = r2.timeEnabled ∧
    r1.timeRunning = r2.timeRunning ∧
    readValidated r1 = readValidated r2 := by
  have hopen2 : s2.mode ≠ .closed := fun h => hopen1 (hmode.trans h)
  have hbase : ObsEquiv (step s1 .reset) (step s2 .reset) := by
    have hz1 := reset_exact_zeroing s1 hopen1
    have hz2 := reset_exact_zeroing s2 hopen2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hz1.1, hz2.1, hmode]
    · rw [hz1.2.1, hz2.2.1]
    · intro hrun
      cases hm1 : s1.mode with
      | closed => exact absurd hm1 hopen1
      | stopped =>
          have : (step s1 .reset).mode = .stopped := by rw [hz1.1, hm1]
          rw [this] at hrun; cases hrun
      | running =>
          have hm2 : s2.mode = .running := hmode.symm.trans hm1
          simp [step, hm1, hm2]
    · rw [hz1.2.2.2.1, hz2.2.2.2.1]
    · rw [hz1.2.2.2.2.1, hz2.2.2.2.2.1]
  have hfin := execTrace_preserves_obsEquiv (step s1 .reset) (step s2 .reset) ops hbase
  have hm := hfin.mode_eq
  have hacc := hfin.accum_eq
  have hdel := hfin.delta_eq
  have hte := hfin.enabled_eq
  have htr := hfin.running_eq
  have heff : effectiveCount (execTrace (step s1 .reset) ops) =
      effectiveCount (execTrace (step s2 .reset) ops) := by
    cases hmr : (execTrace (step s1 .reset) ops).mode with
    | stopped =>
        have hmr2 : (execTrace (step s2 .reset) ops).mode = .stopped := hm.symm.trans hmr
        simp [effectiveCount, hmr, hmr2, hacc]
    | closed =>
        have hmr2 : (execTrace (step s2 .reset) ops).mode = .closed := hm.symm.trans hmr
        simp [effectiveCount, hmr, hmr2, hacc]
    | running =>
        have hmr2 : (execTrace (step s2 .reset) ops).mode = .running := hm.symm.trans hmr
        have hd := hdel hmr
        simp [effectiveCount, hmr, hmr2, hacc, hd]
  have hread : readValidated (execTrace (step s1 .reset) ops) =
      readValidated (execTrace (step s2 .reset) ops) := by
    cases hmr : (execTrace (step s1 .reset) ops).mode with
    | closed =>
        have hmr2 : (execTrace (step s2 .reset) ops).mode = .closed := hm.symm.trans hmr
        simp [readValidated, hmr, hmr2]
    | stopped =>
        have hmr2 : (execTrace (step s2 .reset) ops).mode = .stopped := hm.symm.trans hmr
        simp [readValidated, hmr, hmr2, hte, htr, heff]
    | running =>
        have hmr2 : (execTrace (step s2 .reset) ops).mode = .running := hm.symm.trans hmr
        simp [readValidated, hmr, hmr2, hte, htr, heff]
  exact ⟨hacc, heff, hte, htr, hread⟩

/-- Theorem 11 (Fail-Closed Validated Read Soundness):
    `readValidated s` returns `none` whenever `s` is closed, has zero running time, or
    is multiplexed (`timeRunning ≠ timeEnabled`); and whenever it returns `some v` on a
    well-formed state, `v = effectiveCount s` and `0 ≤ v`. -/
theorem readValidated_sound (s : PmuState) (hwf : PmuWf s) :
    (s.mode = .closed → readValidated s = none) ∧
    (s.timeRunning ≠ s.timeEnabled → readValidated s = none) ∧
    (s.timeRunning ≤ 0 → readValidated s = none) ∧
    (∀ v, readValidated s = some v → v = effectiveCount s ∧ 0 ≤ v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc; simp [readValidated, hc]
  · intro hne
    cases hm : s.mode with
    | closed => simp [readValidated, hm]
    | stopped =>
        simp only [readValidated, hm]
        have hbeq : (s.timeRunning == s.timeEnabled) = false := beq_false_of_ne hne
        simp [hbeq]
    | running =>
        simp only [readValidated, hm]
        have hbeq : (s.timeRunning == s.timeEnabled) = false := beq_false_of_ne hne
        simp [hbeq]
  · intro hle
    cases hm : s.mode with
    | closed => simp [readValidated, hm]
    | stopped =>
        simp only [readValidated, hm]
        have hnotgt : ¬ (s.timeRunning > 0) := by omega
        simp [hnotgt]
    | running =>
        simp only [readValidated, hm]
        have hnotgt : ¬ (s.timeRunning > 0) := by omega
        simp [hnotgt]
  · intro v hv
    cases hm : s.mode with
    | closed =>
        simp [readValidated, hm] at hv
    | stopped =>
        simp only [readValidated, hm] at hv
        split at hv
        · injection hv with hveq
          exact ⟨hveq.symm, hveq ▸ effectiveCount_nonneg s hwf⟩
        · cases hv
    | running =>
        simp only [readValidated, hm] at hv
        split at hv
        · injection hv with hveq
          exact ⟨hveq.symm, hveq ▸ effectiveCount_nonneg s hwf⟩
        · cases hv

/-- Theorem 12 (Closed Handle Is Absorbing):
    Once a PMU handle transitions to `.closed`, no subsequent trace can reopen it,
    change its state, or obtain a `some` reading from `readValidated`. -/
theorem closed_is_absorbing (s : PmuState) (ops : List PmuOp) (hc : s.mode = .closed) :
    execTrace s ops = s ∧ readValidated (execTrace s ops) = none := by
  have heq : execTrace s ops = s := by
    induction ops with
    | nil => rfl
    | cons op rest ih =>
        rw [execTrace_cons]
        have hstep : step s op = s := by simp [step, hc]
        rw [hstep]
        exact ih
  refine ⟨heq, ?_⟩
  rw [heq]
  simp [readValidated, hc]

/-! ## Part 3: Fail-Closed Negative-Control Counterexamples -/

/-- Buggy transition #1: `start` forgets to re-anchor `segmentStart := s.hwCounter`. -/
def buggyStepNoReanchorStart (s : PmuState) (op : PmuOp) : PmuState :=
  match s.mode, op with
  | .stopped, .start => { s with mode := .running }
  | _, _ => step s op

/-- Negative Control 1: Without re-anchoring `segmentStart` on resume, paused idle ticks
    (`dIdle = 500`) leak directly into `accum` (`800` instead of the true work `300`). -/
theorem neg_control_no_reanchor_start_leaks_idle :
    let s0 := PmuState.init 100 1
    let ops := [PmuOp.tick 500 500 500, .start, .tick 300 300 300, .stop]
    (execTrace s0 ops).accum = 300 ∧
    (ops.foldl buggyStepNoReanchorStart s0).accum = 800 ∧
    (ops.foldl buggyStepNoReanchorStart s0).accum ≠ (execTrace s0 ops).accum := by
  decide

/-- Buggy transition #2: `stop` blindly adds `hwCounter - segmentStart` even when already
    `.stopped` without re-anchoring `segmentStart`. -/
def buggyStepUnguardedStop (s : PmuState) (op : PmuOp) : PmuState :=
  match op with
  | .stop => { s with mode := .stopped, accum := s.accum + (s.hwCounter - s.segmentStart) }
  | _ => step s op

/-- Negative Control 2: Repeated `stop` without checking `mode = .running` and re-anchoring
    double-counts the active segment (`400` instead of `200`). -/
theorem neg_control_unguarded_stop_double_counts :
    let s0 := PmuState.init 0 1
    let ops := [PmuOp.start, .tick 200 200 200, .stop, .stop]
    (execTrace s0 ops).accum = 200 ∧
    (ops.foldl buggyStepUnguardedStop s0).accum = 400 ∧
    (ops.foldl buggyStepUnguardedStop s0).accum ≠ (execTrace s0 ops).accum := by
  decide

/-- Buggy transition #3: `reset` zeroes `accum := 0` while `.running` but forgets to
    re-anchor `segmentStart := s.hwCounter`. -/
def buggyStepResetNoReanchor (s : PmuState) (op : PmuOp) : PmuState :=
  match s.mode, op with
  | .running, .reset =>
      { s with accum := 0, timeEnabled := 0, timeRunning := 0, resetEpoch := s.resetEpoch + 1 }
  | _, _ => step s op

/-- Negative Control 3: Resetting while `.running` without re-anchoring `segmentStart`
    leaves a phantom non-zero `effectiveCount = 250` instead of exact `0`. -/
theorem neg_control_reset_no_reanchor_nonzero :
    let sRun := execTrace (PmuState.init 0 1) [.start, .tick 250 250 250]
    effectiveCount (step sRun .reset) = 0 ∧
    effectiveCount (buggyStepResetNoReanchor sRun .reset) = 250 ∧
    effectiveCount (buggyStepResetNoReanchor sRun .reset) ≠ 0 := by
  decide

/-- Buggy transition #4: `tick` omits the `validTick` non-negativity guard. -/
def buggyStepUnguardedTick (s : PmuState) (op : PmuOp) : PmuState :=
  match s.mode, op with
  | .running, .tick d te tr =>
      { s with
        hwCounter   := s.hwCounter + d
        timeEnabled := s.timeEnabled + te
        timeRunning := s.timeRunning + tr }
  | _, _ => step s op

/-- Negative Control 4: Accepting a negative hardware tick (`delta = -50`) breaks both
    non-negativity (`effectiveCount = -30 < 0`) and monotonicity (`-30 < 20`), whereas
    `step` fails closed and preserves `effectiveCount = 20`. -/
theorem neg_control_negative_tick_breaks_nonneg_and_monotone :
    let sRun := execTrace (PmuState.init 0 1) [.start, .tick 20 20 20]
    let badTick := PmuOp.tick (-50) 10 10
    effectiveCount (step sRun badTick) = 20 ∧
    effectiveCount (buggyStepUnguardedTick sRun badTick) = -30 ∧
    effectiveCount (buggyStepUnguardedTick sRun badTick) < 0 ∧
    effectiveCount (buggyStepUnguardedTick sRun badTick) < effectiveCount sRun := by
  decide

/-- Buggy reader #5: omits the `timeRunning == timeEnabled` multiplexing guard. -/
def buggyReadIgnoreMultiplex (s : PmuState) : Option Int :=
  match s.mode with
  | .closed => none
  | .stopped | .running => some (effectiveCount s)

/-- Negative Control 5: A multiplexed counter (`timeEnabled = 1000`, `timeRunning = 500`)
    is rejected (`none`) by `readValidated`, whereas `buggyReadIgnoreMultiplex` silently
    accepts `some 750`. -/
theorem neg_control_multiplexed_read_fail_closed :
    let sMux := execTrace (PmuState.init 0 1) [.start, .tick 750 1000 500, .stop]
    readValidated sMux = none ∧
    buggyReadIgnoreMultiplex sMux = some 750 := by
  decide

end CodexT7PmuPauseResetAccumulatorSound

/-! ## Part 4: Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.init_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.init_wf

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.step_preserves_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.step_preserves_wf

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.execTrace_preserves_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.execTrace_preserves_wf

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.reachable_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.reachable_nonneg

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.step_nonreset_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.step_nonreset_monotone

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.execTrace_noReset_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.execTrace_noReset_monotone

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.pause_resume_cycle_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.pause_resume_cycle_exact

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.multi_cycle_exact_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.multi_cycle_exact_sum

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.start_stop_idempotent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.start_stop_idempotent

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.reset_exact_zeroing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.reset_exact_zeroing

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.reset_history_independence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.reset_history_independence

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.readValidated_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.readValidated_sound

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.closed_is_absorbing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.closed_is_absorbing

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.neg_control_no_reanchor_start_leaks_idle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.neg_control_no_reanchor_start_leaks_idle

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.neg_control_unguarded_stop_double_counts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.neg_control_unguarded_stop_double_counts

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.neg_control_reset_no_reanchor_nonzero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.neg_control_reset_no_reanchor_nonzero

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.neg_control_negative_tick_breaks_nonneg_and_monotone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.neg_control_negative_tick_breaks_nonneg_and_monotone

/-- info: 'CodexT7PmuPauseResetAccumulatorSound.neg_control_multiplexed_read_fail_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CodexT7PmuPauseResetAccumulatorSound.neg_control_multiplexed_read_fail_closed
