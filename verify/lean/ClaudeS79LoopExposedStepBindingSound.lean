/-
  Wave 70 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/ClaudeS79LoopExposedStepBindingSound.lean
  Loop-Body Exposed Step Bindings (`.k = e`) with Hidden Initialization Flag (`init_k`):
  Formalizes `zed/selfhost/stage1_driver/lower_loop_exposed.zed`, proving:
    1. Concrete value, null-pointer fault, and 3-state hidden execution-status flag
       model (`0` = `#outOfBounds`, `1` = bound/valid, `2` = `#skippedByBreak`)
    2. Operational loop-trace semantics for `.k = e` with `while` exit,
       preceding `break` (break trampoline setting `init_k = 2`), completed
       binding + continue, and completed binding + trailing `break`
    3. State-invariant preservation (`init_k = 1 → slot ≠ uninitNull ∧ slot = lastBound`)
       across arbitrary finite traces by structural induction
    4. Soundness of guarded readout `wrapExposed`:
       - 0 iterations -> `#outOfBounds` with zero null-pointer dereferences
       - preceding `break` -> `#skippedByBreak` with zero null-pointer dereferences
       - >= 1 completed binding (no trailing preceding-`break`) -> exact last value
       - universal null-pointer dereference freedom & union-type inhabitation
       - unguarded fast-path equivalence when `mayZero = false ∧ mayBrk = false`
    5. Concrete positive witnesses and 5 negative-control counterexample theorems
       proving every precondition (`mayZero`, `mayBrk`, `init_k = 0`, break trampoline)
       is strictly necessary.
    6. L11 multi-binding loop-step model with explicit per-guard variable read-sets
       (`StepItem`, `BreakGuard.reads`, `ReadsOnly`, `StepWellFormed`), proving the
       exact design-spec break rule:
       - bindings required by a firing `break`'s condition ARE evaluated and exposed;
       - bindings strictly after / independent of a firing `break` are skipped;
       - read-set independence & multi-iteration `StateInv` / zero-fault soundness.
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/ClaudeS79LoopExposedStepBindingSound.lean
-/

namespace ZedVerify.ClaudeS79LoopExposedStepBindingSound

/-! ## Section 1: Runtime Values, Null-Pointer Faults, and Hidden Flag `init_k` -/
/-- Runtime slot value for `.k = e`; starts as `uninitNull` (`0`/NULL placeholder). -/
inductive Val where | uninitNull | int (n : Int) | ptr (addr : Nat) deriving DecidableEq, Repr
/-- A runtime value is non-null iff it is not the uninitialized `0`/NULL placeholder. -/
def NonNull (v : Val) : Prop := v ≠ .uninitNull
/-- Three-state hidden execution-status flag `init_k` matching `lower_loop_exposed.zed`:
    `0` (`uninit`), `1` (`bound`), `2` (`skippedByBreak`). -/
inductive InitFlag where | uninit | bound | skippedByBreak deriving DecidableEq, Repr
/-- IR integer encoding (`0` / `1` / `2`) used by `irb_const_i64` in `lower_loop_exposed.zed`. -/
def InitFlag.toCode : InitFlag → Nat
  | .uninit => 0 | .bound => 1 | .skippedByBreak => 2
/-- Inverse decoding from IR flag code to `InitFlag`. -/
def InitFlag.ofCode : Nat → Option InitFlag
  | 0 => some .uninit | 1 => some .bound | 2 => some .skippedByBreak | _ => none
theorem initFlag_code_roundtrip (f : InitFlag) : InitFlag.ofCode f.toCode = some f := by
  cases f <;> rfl
theorem initFlag_code_injective {f1 f2 : InitFlag} (h : f1.toCode = f2.toCode) : f1 = f2 := by
  cases f1 <;> cases f2 <;> simp_all [InitFlag.toCode]
/-- Result of reading `r.k` after the loop terminates. -/
inductive Readout where | ok (v : Val) | outOfBounds | skippedByBreak | nullDerefFault deriving DecidableEq, Repr
/-- Models `promote_to_tagged_box_for` / dereferencing slot `lv`; `uninitNull` faults. -/
def derefAndBox : Val → Readout
  | .uninitNull => .nullDerefFault
  | v           => .ok v
theorem derefAndBox_nonNull {v : Val} (h : NonNull v) : derefAndBox v = .ok v := by
  cases v with
  | uninitNull => exact absurd rfl h
  | int _      => rfl
  | ptr _      => rfl
theorem derefAndBox_no_fault {v : Val} (h : NonNull v) : derefAndBox v ≠ .nullDerefFault := by
  rw [derefAndBox_nonNull h]; intro hc; cases hc

/-! ## Section 2: Static Analysis Flags, Union Type, and `wrapExposed` Lowering -/
/-- Static union type computed by `wrap_exposed_step_val` for `r.k`:
    `T | (if mayZero then #outOfBounds) | (if mayBrk then #skippedByBreak)`. -/
structure ExposedType where
  mayZero : Bool
  mayBrk  : Bool
  deriving DecidableEq, Repr
/-- Semantic inhabitation of `ExposedType` by a `Readout` (never admits `nullDerefFault`). -/
def Inhabits (ty : ExposedType) : Readout → Prop
  | .ok v           => NonNull v
  | .outOfBounds    => ty.mayZero = true
  | .skippedByBreak => ty.mayBrk = true
  | .nullDerefFault => False
/-- Loop-carried register state for exposed binding `.k = e` and its hidden flag `init_k`. -/
structure LoopState where
  slot      : Val
  initFlag  : InitFlag
  completed : Nat
  lastBound : Option Val
  deriving DecidableEq, Repr
/-- Initial loop-header state before iteration 0: placeholder `uninitNull`, `init_k = 0`. -/
def initLoopState : LoopState :=
  { slot := .uninitNull, initFlag := .uninit, completed := 0, lastBound := none }
/-- Operational model of `wrap_exposed_step_val` in `lower_loop_exposed.zed`:
    - `mayZero = false ∧ mayBrk = false`: unguarded fast path (`derefAndBox st.slot`).
    - Otherwise checks `initFlag == .bound` (`flag_v == 1`) before touching `slot`;
      when `flag_v != 1`, never reads `slot` and returns `#skippedByBreak` or `#outOfBounds`. -/
def wrapExposed (ty : ExposedType) (st : LoopState) : Readout :=
  if !ty.mayZero && !ty.mayBrk then
    derefAndBox st.slot
  else if st.initFlag == .bound then
    derefAndBox st.slot
  else if ty.mayZero && ty.mayBrk then
    if st.initFlag == .skippedByBreak then .skippedByBreak else .outOfBounds
  else if ty.mayZero then
    .outOfBounds
  else
    .skippedByBreak

/-! ## Section 3: Loop Body Step Actions & Operational Trace Semantics -/
/-- Observable action of a single loop iteration with respect to `.k = e`. -/
inductive IterStep where | breakBeforeBind | bindContinue (v : Val) | bindThenBreak (v : Val) deriving DecidableEq, Repr
/-- How a loop execution terminated. -/
inductive ExitKind where | whileFalse | precededBreak | trailingBreak deriving DecidableEq, Repr
/-- Single-step transition of `LoopState` when `while` condition is true. -/
def execStep (st : LoopState) : IterStep → LoopState × Option ExitKind
  | .breakBeforeBind =>
      ({ st with initFlag := .skippedByBreak }, some .precededBreak)
  | .bindContinue v =>
      ({ slot := v, initFlag := .bound, completed := st.completed + 1, lastBound := some v }, none)
  | .bindThenBreak v =>
      ({ slot := v, initFlag := .bound, completed := st.completed + 1, lastBound := some v },
       some .trailingBreak)
/-- Execute a finite trace of iterations while the `while` condition holds. -/
def runTrace (st : LoopState) : List IterStep → LoopState × ExitKind
  | [] => (st, .whileFalse)
  | step :: rest =>
      match execStep st step with
      | (st', none)    => runTrace st' rest
      | (st', some ex) => (st', ex)
/-- Every value produced by `.k = e` along a trace is a valid non-null runtime value. -/
def TraceValuesNonNull : List IterStep → Prop
  | []                        => True
  | .breakBeforeBind :: rest  => TraceValuesNonNull rest
  | .bindContinue v :: rest   => NonNull v ∧ TraceValuesNonNull rest
  | .bindThenBreak v :: rest  => NonNull v ∧ TraceValuesNonNull rest
/-- Reference semantics for the exact last value bound by `.k = e` along a trace. -/
def refOutcome (last : Option Val) : List IterStep → Option Val × ExitKind
  | []                      => (last, .whileFalse)
  | .breakBeforeBind :: _   => (none, .precededBreak)
  | .bindContinue v :: rest => refOutcome (some v) rest
  | .bindThenBreak v :: _   => (some v, .trailingBreak)
/-- Whether a trace contains a reachable `breakBeforeBind`. -/
def traceHasPrecedingBreak : List IterStep → Bool
  | []                      => false
  | .breakBeforeBind :: _   => true
  | .bindContinue _ :: rest => traceHasPrecedingBreak rest
  | .bindThenBreak _ :: _   => false
/-- Soundness of static analysis flags `mayZero` and `mayBrk` for a concrete trace. -/
structure StaticAnalysisSound (ty : ExposedType) (trace : List IterStep) : Prop where
  zero_guard : ty.mayZero = false → trace ≠ []
  brk_guard  : ty.mayBrk = false → traceHasPrecedingBreak trace = false

/-! ## Section 4: Core State Invariant & Induction Lemmas -/
/-- Core loop-carried invariant maintained at every loop header and exit. -/
structure StateInv (st : LoopState) : Prop where
  bound_nonNull : st.initFlag = .bound → NonNull st.slot
  bound_pos     : st.initFlag = .bound → 0 < st.completed
  bound_eq_last : st.initFlag = .bound → st.lastBound = some st.slot
  uninit_zero   : st.initFlag = .uninit → st.completed = 0 ∧ st.lastBound = none
  last_nonNull  : ∀ v, st.lastBound = some v → NonNull v
theorem initLoopState_inv : StateInv initLoopState where
  bound_nonNull := by intro h; cases h
  bound_pos     := by intro h; cases h
  bound_eq_last := by intro h; cases h
  uninit_zero   := fun _ => ⟨rfl, rfl⟩
  last_nonNull  := by intro _ h; cases h
/-- Single-step preservation of `StateInv`. -/
theorem execStep_preserves_inv {st : LoopState} (step : IterStep)
    (hinv : StateInv st)
    (hval : match step with
            | .breakBeforeBind => True
            | .bindContinue v  => NonNull v
            | .bindThenBreak v => NonNull v) :
    StateInv (execStep st step).1 := by
  cases step with
  | breakBeforeBind =>
      refine ⟨?_, ?_, ?_, ?_, hinv.last_nonNull⟩ <;> (intro h; cases h)
  | bindContinue v =>
      refine ⟨fun _ => hval, fun _ => Nat.succ_pos st.completed, fun _ => rfl, ?_, ?_⟩
      · intro h; cases h
      · intro w hw; cases hw; exact hval
  | bindThenBreak v =>
      refine ⟨fun _ => hval, fun _ => Nat.succ_pos st.completed, fun _ => rfl, ?_, ?_⟩
      · intro h; cases h
      · intro w hw; cases hw; exact hval
/-- Multi-step preservation of `StateInv` across any finite trace. -/
theorem runTrace_preserves_inv :
    ∀ (trace : List IterStep) (st : LoopState),
      StateInv st → TraceValuesNonNull trace → StateInv (runTrace st trace).1
  | [], _, hinv, _ => hinv
  | .breakBeforeBind :: _, _, hinv, _ =>
      execStep_preserves_inv .breakBeforeBind hinv trivial
  | .bindContinue v :: rest, st, hinv, ⟨hv, hrest⟩ =>
      runTrace_preserves_inv rest (execStep st (.bindContinue v)).1
        (execStep_preserves_inv (.bindContinue v) hinv hv) hrest
  | .bindThenBreak v :: _, _, hinv, ⟨hv, _⟩ =>
      execStep_preserves_inv (.bindThenBreak v) hinv hv
/-- Exact correspondence between `runTrace` and `refOutcome`. -/
theorem runTrace_refOutcome_correspondence :
    ∀ (trace : List IterStep) (st : LoopState),
      (st.initFlag = .bound ↔ st.lastBound.isSome) →
      (st.initFlag = .bound → st.lastBound = some st.slot) →
      (st.initFlag = .skippedByBreak → False) →
      (runTrace st trace).2 = (refOutcome st.lastBound trace).2 ∧
      (match (runTrace st trace).2 with
       | .precededBreak =>
           (runTrace st trace).1.initFlag = .skippedByBreak
       | .whileFalse =>
           match (refOutcome st.lastBound trace).1 with
           | none   => (runTrace st trace).1.initFlag = .uninit
           | some v => (runTrace st trace).1.initFlag = .bound ∧ (runTrace st trace).1.slot = v
       | .trailingBreak =>
           ∃ v, (refOutcome st.lastBound trace).1 = some v ∧
                (runTrace st trace).1.initFlag = .bound ∧ (runTrace st trace).1.slot = v)
  | [], st, hiff, heq, hnoskip => by
      simp only [runTrace, refOutcome, true_and]
      cases hlb : st.lastBound with
      | none =>
          cases hf : st.initFlag with
          | uninit => rfl
          | bound =>
              have hsome : st.lastBound.isSome = true := hiff.mp hf
              rw [hlb] at hsome; cases hsome
          | skippedByBreak => exact absurd hf hnoskip
      | some v =>
          have hb : st.initFlag = .bound := hiff.mpr (by rw [hlb]; rfl)
          have hslot := heq hb
          rw [hlb] at hslot; cases hslot
          exact ⟨hb, rfl⟩
  | .breakBeforeBind :: _, _, _, _, _ => by
      simp [runTrace, execStep, refOutcome]
  | .bindContinue v :: rest, _, _, _, _ => by
      simp only [runTrace, execStep, refOutcome]
      exact runTrace_refOutcome_correspondence rest _
        (by simp) (fun _ => rfl) (by intro h; cases h)
  | .bindThenBreak v :: _, _, _, _, _ => by
      simp [runTrace, execStep, refOutcome]
/-- Helper connecting `traceHasPrecedingBreak` with `ExitKind.precededBreak`. -/
theorem exit_precededBreak_iff_trace :
    ∀ (trace : List IterStep) (st : LoopState),
      (runTrace st trace).2 = .precededBreak ↔ traceHasPrecedingBreak trace = true
  | [], _ => by simp [runTrace, traceHasPrecedingBreak]
  | .breakBeforeBind :: _, _ => by simp [runTrace, execStep, traceHasPrecedingBreak]
  | .bindContinue _ :: rest, _ => by
      simp only [runTrace, execStep, traceHasPrecedingBreak]
      exact exit_precededBreak_iff_trace rest _
  | .bindThenBreak v :: _, _ => by simp [runTrace, execStep, traceHasPrecedingBreak]

/-! ## Section 5: Main Soundness Theorems -/
/-- Theorem 1 (0 Iterations -> `#outOfBounds`):
    After 0 iterations (`trace = []`), reading `r.k` with `mayZero = true`
    produces `#outOfBounds` and NEVER dereferences `uninitNull`. -/
theorem zero_iter_produces_oob (ty : ExposedType) (hz : ty.mayZero = true) :
    wrapExposed ty (runTrace initLoopState []).1 = .outOfBounds ∧
    wrapExposed ty (runTrace initLoopState []).1 ≠ .nullDerefFault := by
  cases hmb : ty.mayBrk <;>
    simp [runTrace, initLoopState, wrapExposed, hz, hmb]

/-- Theorem 2 (Preceding `break` -> `#skippedByBreak`):
    Whenever a loop exits via a `break` preceding `.k = e` (at iteration 0 or any later
    iteration), reading `r.k` with `mayBrk = true` produces `#skippedByBreak` and NEVER
    dereferences `uninitNull`. -/
theorem preceding_break_produces_skipped (ty : ExposedType) (trace : List IterStep)
    (hb : ty.mayBrk = true) (hbrk : traceHasPrecedingBreak trace = true) :
    (runTrace initLoopState trace).2 = .precededBreak ∧
    wrapExposed ty (runTrace initLoopState trace).1 = .skippedByBreak ∧
    wrapExposed ty (runTrace initLoopState trace).1 ≠ .nullDerefFault := by
  have hcorr := runTrace_refOutcome_correspondence trace initLoopState
    (by simp [initLoopState]) (by intro h; cases h) (by intro h; cases h)
  have hex : (runTrace initLoopState trace).2 = .precededBreak :=
    (exit_precededBreak_iff_trace trace initLoopState).mpr hbrk
  rcases hcorr with ⟨_, hst⟩
  rw [hex] at hst
  refine ⟨hex, ?_, ?_⟩
  · cases hmz : ty.mayZero <;> simp [wrapExposed, hb, hmz, hst]
  · cases hmz : ty.mayZero <;> simp [wrapExposed, hb, hmz, hst]

/-- Theorem 3 (>= 1 Completed Binding -> Exact Last Value):
    Whenever the loop completes at least one `.k = e` binding and does not exit via a
    subsequent preceding `break`, reading `r.k` produces `.ok lastVal` — the exact last
    value bound by `.k = e` — with zero null-pointer dereferences. -/
theorem completed_binding_exact_last_val (ty : ExposedType) (trace : List IterStep)
    (hnn : TraceValuesNonNull trace)
    (v : Val) (href : (refOutcome none trace).1 = some v) :
    wrapExposed ty (runTrace initLoopState trace).1 = .ok v ∧ NonNull v := by
  have hinv := runTrace_preserves_inv trace initLoopState initLoopState_inv hnn
  have hcorr := runTrace_refOutcome_correspondence trace initLoopState
    (by simp [initLoopState]) (by intro h; cases h) (by intro h; cases h)
  rcases hcorr with ⟨hexEq, hst⟩
  have hlb : initLoopState.lastBound = none := rfl
  rw [hlb] at hexEq hst
  cases hex : (runTrace initLoopState trace).2 with
  | precededBreak =>
      have hrefEx : (refOutcome none trace).2 = .precededBreak := hexEq.symm.trans hex
      have hnone : (refOutcome none trace).1 = none := by
        clear hinv hst hexEq hex
        suffices ∀ t l, (refOutcome l t).2 = .precededBreak → (refOutcome l t).1 = none from
          this trace none hrefEx
        intro t
        induction t with
        | nil => intro l h; simp [refOutcome] at h
        | cons s rs ih =>
            intro l h
            cases s with
            | breakBeforeBind => rfl
            | bindContinue w  => exact ih (some w) h
            | bindThenBreak w => simp [refOutcome] at h
      rw [hnone] at href; cases href
  | whileFalse =>
      rw [hex, href] at hst
      rcases hst with ⟨hflag, hslot⟩
      have hvnn : NonNull v := by rw [← hslot]; exact hinv.bound_nonNull hflag
      refine ⟨?_, hvnn⟩
      cases hmz : ty.mayZero <;> cases hmb : ty.mayBrk <;>
        simp [wrapExposed, hmz, hmb, hflag, hslot, derefAndBox_nonNull hvnn]
  | trailingBreak =>
      rw [hex] at hst
      rcases hst with ⟨w, hw, hflag, hslot⟩
      rw [href] at hw; cases hw
      have hvnn : NonNull v := by rw [← hslot]; exact hinv.bound_nonNull hflag
      refine ⟨?_, hvnn⟩
      cases hmz : ty.mayZero <;> cases hmb : ty.mayBrk <;>
        simp [wrapExposed, hmz, hmb, hflag, hslot, derefAndBox_nonNull hvnn]
/-- Helper: if `trace ≠ []` and `traceHasPrecedingBreak trace = false`, then `refOutcome` is `some v`. -/
theorem refOutcome_some_of_nonempty_no_brk :
    ∀ (trace : List IterStep) (last : Option Val),
      trace ≠ [] → traceHasPrecedingBreak trace = false → ∃ v, (refOutcome last trace).1 = some v
  | [], _, hne, _ => absurd rfl hne
  | .breakBeforeBind :: _, _, _, hnb => by simp [traceHasPrecedingBreak] at hnb
  | .bindThenBreak v :: _, _, _, _ => ⟨v, rfl⟩
  | .bindContinue v :: rest, _, _, hnb => by
      cases rest with
      | nil => exact ⟨v, rfl⟩
      | cons s rs =>
          simp only [refOutcome]
          exact refOutcome_some_of_nonempty_no_brk (s :: rs) (some v) (by simp) hnb

/-- Theorem 4 (Universal Zero Null-Pointer Dereference & Type Soundness):
    For EVERY trace satisfying `StaticAnalysisSound ty trace` and `TraceValuesNonNull trace`,
    `wrapExposed ty (runTrace initLoopState trace).1` inhabits `ty` and NEVER faults with
    `nullDerefFault`. -/
theorem wrapExposed_type_and_memory_sound (ty : ExposedType) (trace : List IterStep)
    (hsa : StaticAnalysisSound ty trace) (hnn : TraceValuesNonNull trace) :
    Inhabits ty (wrapExposed ty (runTrace initLoopState trace).1) ∧
    wrapExposed ty (runTrace initLoopState trace).1 ≠ .nullDerefFault := by
  by_cases hbrk : traceHasPrecedingBreak trace = true
  · have hmb : ty.mayBrk = true := by
      cases h : ty.mayBrk with
      | true => rfl
      | false =>
          have hcontra := hsa.brk_guard h
          rw [hbrk] at hcontra; cases hcontra
    have ⟨_, hout, hnf⟩ := preceding_break_produces_skipped ty trace hmb hbrk
    refine ⟨?_, hnf⟩
    rw [hout]; exact hmb
  · have hnb : traceHasPrecedingBreak trace = false := by
      cases h : traceHasPrecedingBreak trace <;> simp_all
    cases trace with
    | nil =>
        have hmz : ty.mayZero = true := by
          cases h : ty.mayZero with
          | true => rfl
          | false => exact absurd rfl (hsa.zero_guard h)
        have ⟨hout, hnf⟩ := zero_iter_produces_oob ty hmz
        refine ⟨?_, hnf⟩
        rw [hout]; exact hmz
    | cons s rs =>
        obtain ⟨v, hv⟩ := refOutcome_some_of_nonempty_no_brk (s :: rs) none (by simp) hnb
        have ⟨hout, hvnn⟩ := completed_binding_exact_last_val ty (s :: rs) hnn v hv
        refine ⟨?_, ?_⟩
        · rw [hout]; exact hvnn
        · rw [hout]; intro hc; cases hc

/-- Theorem 5 (Unguarded Fast-Path Equivalence):
    When static analysis proves `mayZero = false` and `mayBrk = false`, the unguarded direct
    read `derefAndBox stF.slot` equals the fully guarded readout and produces the exact last
    bound value without emitting any hidden flag. -/
theorem unguarded_fast_path_sound (trace : List IterStep)
    (hsa : StaticAnalysisSound ⟨false, false⟩ trace) (hnn : TraceValuesNonNull trace) :
    let stF := (runTrace initLoopState trace).1
    derefAndBox stF.slot = wrapExposed ⟨true, true⟩ stF ∧
    ∃ v, derefAndBox stF.slot = .ok v ∧ (refOutcome none trace).1 = some v := by
  have hne : trace ≠ [] := hsa.zero_guard rfl
  have hnb : traceHasPrecedingBreak trace = false := hsa.brk_guard rfl
  obtain ⟨v, hv⟩ := refOutcome_some_of_nonempty_no_brk trace none hne hnb
  have ⟨hfast, _⟩ := completed_binding_exact_last_val ⟨false, false⟩ trace hnn v hv
  have ⟨hfull, _⟩ := completed_binding_exact_last_val ⟨true, true⟩ trace hnn v hv
  simp only [wrapExposed, Bool.not_false, Bool.and_self, ↓reduceIte] at hfast
  exact ⟨hfast.trans hfull.symm, v, hfast, hv⟩

/-! ## Section 6: Concrete Positive Witnesses & Negative-Control Counterexamples -/
/-- Positive Witness 1: 3 completed bindings `[10, 20, 30]` followed by `whileFalse` yield `.ok (.int 30)`. -/
theorem witness_three_bindings_last_val :
    wrapExposed ⟨true, true⟩
      (runTrace initLoopState
        [.bindContinue (.int 10), .bindContinue (.int 20), .bindContinue (.int 30)]).1
    = .ok (.int 30) := by
  decide

/-- Positive Witness 2: Binding on iteration 0 followed by trailing `break` (`bindThenBreak`)
    preserves the bound pointer `.ptr 42` rather than returning `#skippedByBreak`. -/
theorem witness_bind_then_break_preserves_val :
    wrapExposed ⟨true, true⟩
      (runTrace initLoopState [.bindThenBreak (.ptr 42)]).1
    = .ok (.ptr 42) := by
  decide

/-- Negative Control 1 (Missing `mayZero` Guard -> Null-Pointer Dereference):
    Omitting both guards on a 0-iteration loop dereferences `uninitNull` -> `nullDerefFault`. -/
theorem neg_unguarded_zero_iter_null_deref :
    wrapExposed ⟨false, false⟩ (runTrace initLoopState []).1 = .nullDerefFault := by
  decide

/-- Negative Control 2 (Missing `mayBrk` Guard on Iteration-0 Break -> Null-Pointer Dereference):
    Omitting both guards when `breakBeforeBind` executes on iter 0 -> `nullDerefFault`. -/
theorem neg_unguarded_iter0_break_null_deref :
    wrapExposed ⟨false, false⟩ (runTrace initLoopState [.breakBeforeBind]).1 = .nullDerefFault := by
  decide

/-- Negative Control 3 (Missing `mayBrk` When `mayZero = true` -> Wrong Failure Atom):
    With `mayZero = true, mayBrk = false`, a preceding `break` misreports `#outOfBounds`. -/
theorem neg_missing_mayBrk_reports_wrong_atom :
    wrapExposed ⟨true, false⟩ (runTrace initLoopState [.breakBeforeBind]).1 = .outOfBounds ∧
    wrapExposed ⟨true, false⟩ (runTrace initLoopState [.breakBeforeBind]).1 ≠ .skippedByBreak := by
  decide

/-- Negative Control 4 (Missing `mayZero` When `mayBrk = true` -> Wrong Failure Atom):
    With `mayZero = false, mayBrk = true`, a 0-iteration loop misreports `#skippedByBreak`. -/
theorem neg_missing_mayZero_reports_wrong_atom :
    wrapExposed ⟨false, true⟩ (runTrace initLoopState []).1 = .skippedByBreak ∧
    wrapExposed ⟨false, true⟩ (runTrace initLoopState []).1 ≠ .outOfBounds := by
  decide

/-- Negative Control 5 (Necessity of `init_k = 0` Initialization & Break Trampoline `two_v = 2`):
    (a) Initializing `init_k := .bound` causes `nullDerefFault` on 0 iterations even with full guards.
    (b) A `breakBeforeBind` on iteration 1 after iteration 0 bound `.ptr 7` transitions `init_k`
        to `.skippedByBreak`, returning `#skippedByBreak` rather than stale `.ptr 7`. -/
theorem neg_forged_init_and_break_trampoline :
    let badInit : LoopState := { initLoopState with initFlag := .bound }
    wrapExposed ⟨true, true⟩ (runTrace badInit []).1 = .nullDerefFault ∧
    wrapExposed ⟨true, true⟩
      (runTrace initLoopState [.bindContinue (.ptr 7), .breakBeforeBind]).1 = .skippedByBreak := by
  decide


/-! ## Section 7: Multi-Binding Loop-Step Model with Break-Guard Read-Sets (L11) -/

/-- Variable identifier for exposed step bindings and break-guard read-sets. -/
abbrev VarName := String

/-- Per-iteration evaluation environment mapping variable names to bound values. -/
abbrev VarEnv := VarName → Option Val

/-- Empty per-iteration environment before any step binding has executed. -/
def emptyEnv : VarEnv := fun _ => none

/-- Functional update of `VarEnv` at variable `x` with value `v`. -/
def updateEnv (env : VarEnv) (x : VarName) (v : Val) : VarEnv :=
  fun y => if y = x then some v else env y

/-- A single exposed step binding `.name = eval(env)`. -/
structure StepBinding where
  name : VarName
  eval : VarEnv → Val

/-- A `break` guard carrying the exact list of variable names its condition reads. -/
structure BreakGuard where
  reads : List VarName
  cond  : VarEnv → Bool

/-- An item in a loop step body: either an exposed binding or a conditional `break` guard. -/
inductive StepItem where
  | bind  (b : StepBinding)
  | guard (g : BreakGuard)

/-- Read-set soundness: `cond` depends exclusively on the variables listed in `reads`. -/
def ReadsOnly (reads : List VarName) (cond : VarEnv → Bool) : Prop :=
  ∀ env1 env2 : VarEnv, (∀ x, x ∈ reads → env1 x = env2 x) → cond env1 = cond env2

/-- List of all variable names bound by a sequence of `StepItem`s. -/
def boundNames : List StepItem → List VarName
  | []              => []
  | .bind b :: rest => b.name :: boundNames rest
  | .guard _ :: rest => boundNames rest

/-- Well-formedness of a loop step suffix given already-defined variables `defined`:
    - unique binding names (`b.name ∉ defined`),
    - every binding evaluates to a non-null runtime value,
    - every break guard's read-set `g.reads` is defined strictly before `g` and satisfies `ReadsOnly`. -/
def StepWellFormedFrom (defined : List VarName) : List StepItem → Prop
  | [] => True
  | .bind b :: rest =>
      b.name ∉ defined ∧
      (∀ env, NonNull (b.eval env)) ∧
      StepWellFormedFrom (b.name :: defined) rest
  | .guard g :: rest =>
      (∀ x, x ∈ g.reads → x ∈ defined) ∧
      ReadsOnly g.reads g.cond ∧
      StepWellFormedFrom defined rest

/-- Top-level well-formedness of a complete loop step body. -/
def StepWellFormed (step : List StepItem) : Prop :=
  StepWellFormedFrom [] step

/-- Loop-carried `LoopState` map across all exposed variable names in a loop. -/
abbrev MultiState := VarName → LoopState

/-- Initial multi-variable loop state before iteration 0. -/
def initMultiState : MultiState := fun _ => initLoopState

/-- Pointwise update of `MultiState` at variable `x`. -/
def setMulti (ms : MultiState) (x : VarName) (st : LoopState) : MultiState :=
  fun y => if y = x then st else ms y

/-- Break trampoline: marks every exposed binding strictly after a firing `break` as `skippedByBreak`. -/
def skipRemaining (ms : MultiState) : List StepItem → MultiState
  | []               => ms
  | .bind b :: rest  =>
      skipRemaining (setMulti ms b.name { ms b.name with initFlag := .skippedByBreak }) rest
  | .guard _ :: rest =>
      skipRemaining ms rest

/-- Record of a firing `break` guard together with the remaining skipped step items. -/
structure FiredBreak where
  guard : BreakGuard
  after : List StepItem

/-- Operational semantics of one loop iteration over a list of bindings and `break` guards. -/
def execStepBody (ms : MultiState) (env : VarEnv) :
    List StepItem → MultiState × VarEnv × Option FiredBreak
  | [] => (ms, env, none)
  | .bind b :: rest =>
      let v := b.eval env
      let st := ms b.name
      let st' : LoopState :=
        { slot := v, initFlag := .bound, completed := st.completed + 1, lastBound := some v }
      execStepBody (setMulti ms b.name st') (updateEnv env b.name v) rest
  | .guard g :: rest =>
      if g.cond env then
        (skipRemaining ms rest, env, some ⟨g, rest⟩)
      else
        execStepBody ms env rest

/-- Execute a finite multi-iteration trace of loop steps until `while` exits or a `break` fires. -/
def runMultiTrace (ms : MultiState) : List (List StepItem) → MultiState × Option FiredBreak
  | [] => (ms, none)
  | step :: rest =>
      match execStepBody ms emptyEnv step with
      | (ms', _, none)    => runMultiTrace ms' rest
      | (ms', _, some fb) => (ms', some fb)

theorem initMultiState_inv (x : VarName) : StateInv (initMultiState x) :=
  initLoopState_inv

theorem skipRemaining_not_mem (ms : MultiState) :
    ∀ (items : List StepItem) (x : VarName),
      x ∉ boundNames items → skipRemaining ms items x = ms x
  | [], _, _ => rfl
  | .bind b :: rest, x, hnot => by
      have hne : x ≠ b.name := fun h => hnot (by simp [boundNames, h])
      have hrest : x ∉ boundNames rest := fun h => hnot (by simp [boundNames, h])
      simp only [skipRemaining]
      rw [skipRemaining_not_mem _ rest x hrest]
      simp [setMulti, hne]
  | .guard _ :: rest, x, hnot => by
      simp only [skipRemaining]
      exact skipRemaining_not_mem ms rest x hnot

theorem skipRemaining_mem (ms : MultiState) :
    ∀ (items : List StepItem) (x : VarName),
      x ∈ boundNames items → (skipRemaining ms items x).initFlag = .skippedByBreak
  | [], _, hmem => by cases hmem
  | .bind b :: rest, x, hmem => by
      simp only [skipRemaining]
      by_cases hrest : x ∈ boundNames rest
      · exact skipRemaining_mem _ rest x hrest
      · have hxeq : x = b.name := by
          simp only [boundNames, List.mem_cons] at hmem
          cases hmem with
          | inl h => exact h
          | inr h => exact absurd h hrest
        rw [skipRemaining_not_mem _ rest x hrest]
        simp [setMulti, hxeq]
  | .guard _ :: rest, x, hmem => by
      simp only [skipRemaining]
      exact skipRemaining_mem ms rest x hmem

theorem skipRemaining_preserves_inv :
    ∀ (items : List StepItem) (ms : MultiState),
      (∀ y, StateInv (ms y)) → ∀ y, StateInv (skipRemaining ms items y)
  | [], _, hinv, y => hinv y
  | .bind b :: rest, ms, hinv, y => by
      simp only [skipRemaining]
      apply skipRemaining_preserves_inv rest
      intro z
      by_cases hzb : z = b.name
      · subst hzb
        simp only [setMulti, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, (hinv b.name).last_nonNull⟩ <;> (intro h; cases h)
      · simp only [setMulti, hzb, ↓reduceIte]
        exact hinv z
  | .guard _ :: rest, ms, hinv, y => by
      simp only [skipRemaining]
      exact skipRemaining_preserves_inv rest ms hinv y

theorem stepWellFormedFrom_disjoint :
    ∀ (items : List StepItem) (defined : List VarName),
      StepWellFormedFrom defined items →
      ∀ x, x ∈ defined → x ∉ boundNames items
  | [], _, _, _, _ => by simp [boundNames]
  | .bind b :: rest, defined, ⟨hnd, _, hwf⟩, x, hdef => by
      intro hmem
      simp only [boundNames, List.mem_cons] at hmem
      cases hmem with
      | inl h =>
          subst h
          exact hnd hdef
      | inr h =>
          exact stepWellFormedFrom_disjoint rest (b.name :: defined) hwf x
            (List.mem_cons_of_mem b.name hdef) h
  | .guard _ :: rest, defined, ⟨_, _, hwf⟩, x, hdef =>
      stepWellFormedFrom_disjoint rest defined hwf x hdef

/-- Predicate asserting that every variable in `defined` is currently bound in `(ms, env)`
    with a non-null value matching its slot and `lastBound`. -/
def DefinedBound (defined : List VarName) (ms : MultiState) (env : VarEnv) : Prop :=
  ∀ x, x ∈ defined →
    ∃ v, env x = some v ∧ NonNull v ∧
         (ms x).initFlag = .bound ∧ (ms x).slot = v ∧ (ms x).lastBound = some v

/-- Structural induction invariant for `execStepBody`: preserves `StateInv`, preserves all
    already-defined bindings, evaluates & exposes all variables in a firing break's read-set,
    and skips all bindings strictly after a firing break. -/
theorem execStepBody_spec :
    ∀ (items : List StepItem) (defined : List VarName) (ms : MultiState) (env : VarEnv),
      StepWellFormedFrom defined items →
      (∀ y, StateInv (ms y)) →
      DefinedBound defined ms env →
      let r := execStepBody ms env items
      (∀ y, StateInv (r.1 y)) ∧
      (∀ x, x ∈ defined → r.1 x = ms x ∧ r.2.1 x = env x) ∧
      (match r.2.2 with
       | some fb =>
           (∀ x, x ∈ fb.guard.reads →
              ∃ v, r.2.1 x = some v ∧ NonNull v ∧
                   (r.1 x).initFlag = .bound ∧ (r.1 x).slot = v ∧ (r.1 x).lastBound = some v) ∧
           (∀ x, x ∈ boundNames fb.after →
              x ∉ fb.guard.reads ∧ (r.1 x).initFlag = .skippedByBreak)
       | none =>
           ∀ x, x ∈ boundNames items →
              ∃ v, r.2.1 x = some v ∧ NonNull v ∧
                   (r.1 x).initFlag = .bound ∧ (r.1 x).slot = v ∧ (r.1 x).lastBound = some v)
  | [], defined, ms, env, _, hinv, _ => by
      refine ⟨hinv, fun _ _ => ⟨rfl, rfl⟩, fun x hx => by cases hx⟩
  | .bind b :: rest, defined, ms, env, ⟨hnd, hnn, hwf⟩, hinv, hdb => by
      let v := b.eval env
      let st' : LoopState :=
        { slot := v, initFlag := .bound, completed := (ms b.name).completed + 1, lastBound := some v }
      let ms1 := setMulti ms b.name st'
      let env1 := updateEnv env b.name v
      have hinv1 : ∀ y, StateInv (ms1 y) := by
        intro y
        by_cases hy : y = b.name
        · subst hy
          simp only [ms1, setMulti, ↓reduceIte]
          refine ⟨fun _ => hnn env, fun _ => Nat.succ_pos _, fun _ => rfl, ?_, ?_⟩
          · intro h; cases h
          · intro w hw; cases hw; exact hnn env
        · simp only [ms1, setMulti, hy, ↓reduceIte]
          exact hinv y
      have hdb1 : DefinedBound (b.name :: defined) ms1 env1 := by
        intro x hx
        simp only [List.mem_cons] at hx
        cases hx with
        | inl h =>
            subst h
            exact ⟨v, by simp [env1, updateEnv], hnn env,
                   by simp [ms1, setMulti, st'], by simp [ms1, setMulti, st'],
                   by simp [ms1, setMulti, st']⟩
        | inr h =>
            have hne : x ≠ b.name := fun heq => hnd (heq ▸ h)
            obtain ⟨w, hew, hwnn, hwf1, hws, hwl⟩ := hdb x h
            exact ⟨w, by simp [env1, updateEnv, hne, hew], hwnn,
                   by simp [ms1, setMulti, hne, hwf1], by simp [ms1, setMulti, hne, hws],
                   by simp [ms1, setMulti, hne, hwl]⟩
      have ih := execStepBody_spec rest (b.name :: defined) ms1 env1 hwf hinv1 hdb1
      rcases ih with ⟨hinvR, hpresR, hmatchR⟩
      refine ⟨hinvR, ?_, ?_⟩
      · intro x hx
        have hne : x ≠ b.name := fun heq => hnd (heq ▸ hx)
        have ⟨hm, he⟩ := hpresR x (List.mem_cons_of_mem b.name hx)
        exact ⟨hm.trans (by simp [ms1, setMulti, hne]), he.trans (by simp [env1, updateEnv, hne])⟩
      · simp only [execStepBody]
        cases hfb : (execStepBody ms1 env1 rest).2.2 with
        | some fb =>
            rw [hfb] at hmatchR
            exact hmatchR
        | none =>
            rw [hfb] at hmatchR
            intro x hx
            simp only [boundNames, List.mem_cons] at hx
            cases hx with
            | inl h =>
                subst h
                have ⟨hm, he⟩ := hpresR b.name (List.mem_cons_self ..)
                exact ⟨v, he.trans (by simp [env1, updateEnv]), hnn env,
                       by rw [hm]; simp [ms1, setMulti, st'],
                       by rw [hm]; simp [ms1, setMulti, st'],
                       by rw [hm]; simp [ms1, setMulti, st']⟩
            | inr h =>
                exact hmatchR x h
  | .guard g :: rest, defined, ms, env, ⟨hreads, _, hwf⟩, hinv, hdb => by
      simp only [execStepBody]
      cases hcond : g.cond env with
      | false =>
          exact execStepBody_spec rest defined ms env hwf hinv hdb
      | true =>
          simp only [↓reduceIte]
          refine ⟨skipRemaining_preserves_inv rest ms hinv, ?_, ?_, ?_⟩
          · intro x hx
            have hnot : x ∉ boundNames rest := stepWellFormedFrom_disjoint rest defined hwf x hx
            exact ⟨skipRemaining_not_mem ms rest x hnot, trivial⟩
          · intro x hxr
            have hxdef : x ∈ defined := hreads x hxr
            have hnot : x ∉ boundNames rest := stepWellFormedFrom_disjoint rest defined hwf x hxdef
            obtain ⟨v, hev, hvnn, hfl, hsl, hlb⟩ := hdb x hxdef
            rw [skipRemaining_not_mem ms rest x hnot]
            exact ⟨v, hev, hvnn, hfl, hsl, hlb⟩
          · intro x hxafter
            refine ⟨?_, skipRemaining_mem ms rest x hxafter⟩
            intro hxr
            have hxdef : x ∈ defined := hreads x hxr
            exact stepWellFormedFrom_disjoint rest defined hwf x hxdef hxafter

/-- Theorem 6 (Design-Spec Break Rule — Part 1: Required Bindings Are Evaluated & Exposed):
    In any well-formed loop step where a `break` guard `fb.guard` fires, EVERY variable
    `x ∈ fb.guard.reads` required by the firing break's condition WAS evaluated in that
    iteration, has `initFlag = .bound` with its exact non-null value `v`, and `wrapExposed`
    exposes `.ok v` with zero null-pointer dereferences for ANY `ExposedType`. -/
theorem design_spec_firing_break_required_exposed
    (step : List StepItem) (ms : MultiState) (hwf : StepWellFormed step)
    (hinv : ∀ y, StateInv (ms y)) (fb : FiredBreak)
    (hfire : (execStepBody ms emptyEnv step).2.2 = some fb) :
    let r := execStepBody ms emptyEnv step
    ∀ (x : VarName), x ∈ fb.guard.reads → ∀ (ty : ExposedType),
      ∃ v, r.2.1 x = some v ∧ NonNull v ∧
           (r.1 x).initFlag = .bound ∧
           wrapExposed ty (r.1 x) = .ok v ∧
           wrapExposed ty (r.1 x) ≠ .nullDerefFault := by
  have hspec := execStepBody_spec step [] ms emptyEnv hwf hinv (fun _ h => by cases h)
  rcases hspec with ⟨_, _, hmatch⟩
  rw [hfire] at hmatch
  rcases hmatch with ⟨hreq, _⟩
  dsimp only
  intro x hxr ty
  obtain ⟨v, hev, hvnn, hfl, hsl, _⟩ := hreq x hxr
  refine ⟨v, hev, hvnn, hfl, ?_, ?_⟩
  · cases hmz : ty.mayZero <;> cases hmb : ty.mayBrk <;>
      simp [wrapExposed, hmz, hmb, hfl, hsl, derefAndBox_nonNull hvnn]
  · cases hmz : ty.mayZero <;> cases hmb : ty.mayBrk <;>
      simp [wrapExposed, hmz, hmb, hfl, hsl, derefAndBox_nonNull hvnn]

/-- Theorem 7 (Design-Spec Break Rule — Part 2: Bindings Strictly After Firing Break Are Skipped):
    In any well-formed loop step where a `break` guard `fb.guard` fires, EVERY binding
    `x ∈ boundNames fb.after` strictly after (and disjoint from) the firing break is NOT in
    `fb.guard.reads`, has `initFlag = .skippedByBreak`, and `wrapExposed` produces
    `.skippedByBreak` with zero null-pointer dereferences whenever `ty.mayBrk = true`. -/
theorem design_spec_firing_break_after_skipped
    (step : List StepItem) (ms : MultiState) (hwf : StepWellFormed step)
    (hinv : ∀ y, StateInv (ms y)) (fb : FiredBreak)
    (hfire : (execStepBody ms emptyEnv step).2.2 = some fb) :
    let r := execStepBody ms emptyEnv step
    ∀ (x : VarName), x ∈ boundNames fb.after → ∀ (ty : ExposedType),
      ty.mayBrk = true →
      x ∉ fb.guard.reads ∧
      (r.1 x).initFlag = .skippedByBreak ∧
      wrapExposed ty (r.1 x) = .skippedByBreak ∧
      wrapExposed ty (r.1 x) ≠ .nullDerefFault := by
  have hspec := execStepBody_spec step [] ms emptyEnv hwf hinv (fun _ h => by cases h)
  rcases hspec with ⟨_, _, hmatch⟩
  rw [hfire] at hmatch
  rcases hmatch with ⟨_, hafter⟩
  dsimp only
  intro x hxa ty hmb
  obtain ⟨hnr, hfl⟩ := hafter x hxa
  refine ⟨hnr, hfl, ?_, ?_⟩
  · cases hmz : ty.mayZero <;> simp [wrapExposed, hmz, hmb, hfl]
  · cases hmz : ty.mayZero <;> simp [wrapExposed, hmz, hmb, hfl]

/-- Theorem 8 (Read-Set Independence / Frame Property):
    Updating any variable `y ∉ g.reads` cannot change whether break guard `g` fires. -/
theorem break_guard_readset_independence (g : BreakGuard) (hro : ReadsOnly g.reads g.cond)
    (env : VarEnv) (y : VarName) (v : Val) (hy : y ∉ g.reads) :
    g.cond (updateEnv env y v) = g.cond env := by
  apply hro
  intro x hx
  have hne : x ≠ y := fun h => hy (h ▸ hx)
  simp [updateEnv, hne]

/-- Theorem 9 (Multi-Iteration Multi-Binding Design-Spec Soundness):
    Across any finite trace of well-formed loop steps, `runMultiTrace` preserves `StateInv`
    for every variable; and whenever the loop exits via a firing `break` guard `fb`, every
    variable in `fb.guard.reads` is evaluated & exposed as `.ok v` while every binding in
    `fb.after` is skipped as `.skippedByBreak`, with zero null-pointer dereferences. -/
theorem runMultiTrace_design_spec_sound :
    ∀ (steps : List (List StepItem)) (ms : MultiState),
      (∀ s, s ∈ steps → StepWellFormed s) →
      (∀ y, StateInv (ms y)) →
      let r := runMultiTrace ms steps
      (∀ y, StateInv (r.1 y)) ∧
      (∀ fb, r.2 = some fb →
        (∀ x, x ∈ fb.guard.reads → ∀ ty,
          ∃ v, NonNull v ∧ wrapExposed ty (r.1 x) = .ok v ∧
               wrapExposed ty (r.1 x) ≠ .nullDerefFault) ∧
        (∀ x, x ∈ boundNames fb.after → ∀ ty, ty.mayBrk = true →
          x ∉ fb.guard.reads ∧ wrapExposed ty (r.1 x) = .skippedByBreak ∧
          wrapExposed ty (r.1 x) ≠ .nullDerefFault))
  | [], ms, _, hinv => ⟨hinv, fun _ h => by cases h⟩
  | step :: rest, ms, hwfAll, hinv => by
      have hwf : StepWellFormed step := hwfAll step (List.mem_cons_self ..)
      have hwfRest : ∀ s, s ∈ rest → StepWellFormed s :=
        fun s hs => hwfAll s (List.mem_cons_of_mem step hs)
      have hspec := execStepBody_spec step [] ms emptyEnv hwf hinv (fun _ h => by cases h)
      simp only [runMultiTrace]
      cases hstep : execStepBody ms emptyEnv step with
      | mk ms' p =>
          cases p with
          | mk env' fbOpt =>
              cases fbOpt with
              | none =>
                  have hinv' : ∀ y, StateInv (ms' y) := by
                    have h1 := hspec.1
                    rw [hstep] at h1
                    exact h1
                  exact runMultiTrace_design_spec_sound rest ms' hwfRest hinv'
              | some fb =>
                  have hfire : (execStepBody ms emptyEnv step).2.2 = some fb := by rw [hstep]
                  have hinv' : ∀ y, StateInv (ms' y) := by
                    have h1 := hspec.1
                    rw [hstep] at h1
                    exact h1
                  refine ⟨hinv', ?_⟩
                  intro fb' hfbEq
                  cases hfbEq
                  refine ⟨?_, ?_⟩
                  · intro x hxr ty
                    have hreq := design_spec_firing_break_required_exposed step ms hwf hinv fb hfire x hxr ty
                    rw [hstep] at hreq
                    obtain ⟨v, _, hvnn, _, hok, hnf⟩ := hreq
                    exact ⟨v, hvnn, hok, hnf⟩
                  · intro x hxa ty hmb
                    have hsk := design_spec_firing_break_after_skipped step ms hwf hinv fb hfire x hxa ty hmb
                    rw [hstep] at hsk
                    obtain ⟨hnr, _, hskEq, hnf⟩ := hsk
                    exact ⟨hnr, hskEq, hnf⟩

/-! ## Section 8: Multi-Binding Concrete Witnesses & Negative Controls (L11) -/

/-- Concrete step body:
      `.a = aVal`
      `.b = a + 5`
      `break if b == 15` (reads `["b"]`)
      `.c = 99` -/
def demoStep (aVal : Int) : List StepItem :=
  [ .bind ⟨"a", fun _ => .int aVal⟩,
    .bind ⟨"b", fun env => match env "a" with | some (.int n) => .int (n + 5) | _ => .int 0⟩,
    .guard ⟨["b"], fun env => env "b" == some (.int 15)⟩,
    .bind ⟨"c", fun _ => .int 99⟩ ]

/-- Positive Witness 3 (Single-Iteration Firing Break):
    On `demoStep 10`, `b = 15` fires `break`; `"a"` (`10`) and `"b"` (`15`, in `reads`) are
    evaluated & exposed, while `"c"` (strictly after `break`) is skipped (`#skippedByBreak`). -/
theorem witness_multi_firing_break_exposes_required_and_skips_after :
    let msF := (runMultiTrace initMultiState [demoStep 10]).1
    wrapExposed ⟨true, true⟩ (msF "a") = .ok (.int 10) ∧
    wrapExposed ⟨true, true⟩ (msF "b") = .ok (.int 15) ∧
    wrapExposed ⟨true, true⟩ (msF "c") = .skippedByBreak := by
  decide

/-- Positive Witness 4 (Multi-Iteration Trace Ending in Firing Break):
    Iter 0 (`demoStep 1`) binds `a=1, b=6, c=99` without breaking; Iter 1 (`demoStep 10`)
    fires `break` after `b=15`: `"a"` and `"b"` expose `10` and `15`, while `"c"` transitions
    to `#skippedByBreak` (never leaking stale `99` from Iter 0). -/
theorem witness_multi_iter_then_break_overrides_stale_after :
    let msF := (runMultiTrace initMultiState [demoStep 1, demoStep 10]).1
    wrapExposed ⟨true, true⟩ (msF "a") = .ok (.int 10) ∧
    wrapExposed ⟨true, true⟩ (msF "b") = .ok (.int 15) ∧
    wrapExposed ⟨true, true⟩ (msF "c") = .skippedByBreak := by
  decide

/-- Negative Control 6 (Naive Skip-All Trampoline Violates Design-Spec Rule):
    A buggy break trampoline that marks ALL step bindings (including `"b" ∈ g.reads`) as
    `skippedByBreak` wrongly hides `"b"` instead of exposing `.ok (.int 15)`. -/
theorem neg_multi_naive_skip_all_breaks_required_var :
    let msF := (runMultiTrace initMultiState [demoStep 10]).1
    let buggyMs := skipRemaining msF (demoStep 10)
    wrapExposed ⟨true, true⟩ (buggyMs "b") = .skippedByBreak ∧
    wrapExposed ⟨true, true⟩ (buggyMs "b") ≠ .ok (.int 15) := by
  decide

/-- Negative Control 7 (Omitting Skip-After Trampoline Faults / Misreports on Iter-0 Break):
    If `"c"` (strictly after the firing break on iter 0) is not marked `skippedByBreak`,
    it remains `.uninit` -> `nullDerefFault` unguarded and wrong `.outOfBounds` guarded. -/
theorem neg_multi_missing_skip_after_faults_on_iter0_break :
    let stUninit := initMultiState "c"
    wrapExposed ⟨false, false⟩ stUninit = .nullDerefFault ∧
    wrapExposed ⟨true, true⟩ stUninit = .outOfBounds ∧
    wrapExposed ⟨true, true⟩ stUninit ≠ .skippedByBreak := by
  decide

end ZedVerify.ClaudeS79LoopExposedStepBindingSound
