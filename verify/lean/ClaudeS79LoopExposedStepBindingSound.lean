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

end ZedVerify.ClaudeS79LoopExposedStepBindingSound
