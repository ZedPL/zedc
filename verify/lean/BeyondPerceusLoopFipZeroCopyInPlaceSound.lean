/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/BeyondPerceusLoopFipZeroCopyInPlaceSound.lean

  Beyond-Perceus Retention-Window Loop FIP Zero-Copy In-Place Soundness:
  Formalizes retention-window generation loops (`x -> x'`) where all reads of
  the previous generation `x` strictly precede the write of the next generation
  `x'`, `x` is uniquely owned (`rc = 1`, disjoint from external roots), and
  neither double-writes nor escapes occur within an iteration.

  Proves:
    1. Exact observational equivalence (outcome, read trace, final `x` cell,
       and external-root cells) between functional copy-update (`runCopy`),
       dynamic Perceus `rc == 1` branching (`runPerceus`), and branch-eliminated
       zero-copy in-place execution (`runFip`) over arbitrary `n : Nat` iterations.
    2. Zero memory leaks (`LeakFree`), constant live heap footprint (`liveCount`),
       and zero heap high-water-mark growth (`nextAddr` unchanged).
    3. Complete elimination of runtime `rc == 1` checks, RC traffic, fresh
       allocations, and deallocations (`rcChecks = 0`, `rcOps = 0`,
       `freshAllocs = 0`, `deallocs = 0`).
    4. Soundness of the computable static retention-window checker.
    5. Positive executable witness + 4 negative-control counterexamples proving
       each precondition (uniqueness/no-alias, read-before-write ordering,
       single write per window, no in-loop escape) is strictly necessary.

  Pure Lean 4 `Init` (zero imports, constructive).
  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusLoopFipZeroCopyInPlaceSound.lean
-/

namespace ZedVerify.BeyondPerceusLoopFipZeroCopyInPlaceSound

/-! ## Section 1: Core Data Model, Pure Kernels, Heap, and Loop IR -/

abbrev Addr := Nat
abbrev Val := Nat

inductive GenKernel where
  | addConst (c : Nat) | setElem (idx : Nat) (v : Nat) | scaleAdd (m c : Nat)
  deriving DecidableEq, Repr

def applyKernel : GenKernel → List Val → List Val
  | .addConst c, xs => xs.map (· + c)
  | .setElem idx v, xs => xs.set idx v
  | .scaleAdd m c, xs => xs.map (fun x => x * m + c)

structure Cell where
  payload : List Val
  rc      : Nat
  alive   : Bool
  deriving DecidableEq, Repr

structure Stats where
  freshAllocs   : Nat
  deallocs      : Nat
  rcChecks      : Nat
  rcOps         : Nat
  inPlaceWrites : Nat
  deriving DecidableEq, Repr

def Stats.zero : Stats :=
  { freshAllocs := 0, deallocs := 0, rcChecks := 0, rcOps := 0, inPlaceWrites := 0 }

inductive Op where
  | readOld (idx : Nat) | readNew (idx : Nat) | readExt (a : Addr) (idx : Nat)
  | genWrite (k : GenKernel) | escapeX
  deriving DecidableEq, Repr

inductive ErrCode where
  | deadBuffer | oobRead | noNextGen | invalidExt
  deriving DecidableEq, Repr

inductive Outcome where | ok | err (e : ErrCode) deriving DecidableEq, Repr

structure State where
  heap      : Addr → Option Cell
  nextAddr  : Addr
  xAddr     : Addr
  xNextAddr : Option Addr
  extRoots  : List Addr
  revTrace  : List Val
  stats     : Stats

inductive StepRes where | cont (st : State) | fail (e : ErrCode) (st : State)

structure ExecResult where
  outcome : Outcome
  trace   : List Val
  finalSt : State

def updHeap (h : Addr → Option Cell) (a : Addr) (v : Option Cell) : Addr → Option Cell :=
  fun k => if k = a then v else h k

theorem updHeap_eq (h : Addr → Option Cell) (a : Addr) (v : Option Cell) :
    updHeap h a v a = v := by simp [updHeap]

theorem updHeap_ne (h : Addr → Option Cell) (a k : Addr) (v : Option Cell) (hne : k ≠ a) :
    updHeap h a v k = h k := by simp [updHeap, hne]

def isLiveAt (h : Addr → Option Cell) (a : Addr) : Bool :=
  match h a with | some c => c.alive | none => false

def liveCount (st : State) : Nat :=
  ((List.range st.nextAddr).filter (isLiveAt st.heap)).length

def Reachable (st : State) (a : Addr) : Prop :=
  a = st.xAddr ∨ st.xNextAddr = some a ∨ a ∈ st.extRoots

def LeakFree (st : State) : Prop :=
  ∀ a, a < st.nextAddr → isLiveAt st.heap a = true → Reachable st a

theorem liveCount_eq_of_pointwise (st1 st2 : State) (hNext : st1.nextAddr = st2.nextAddr)
    (hLive : ∀ a, a < st1.nextAddr → isLiveAt st1.heap a = isLiveAt st2.heap a) :
    liveCount st1 = liveCount st2 := by
  unfold liveCount; rw [← hNext]; congr 1
  apply List.filter_congr; intro a ha; exact hLive a (List.mem_range.mp ha)

/-! ## Section 2: Three Operational Semantics (Copy, Perceus-Branch, Zero-Copy FIP) -/

def readCellAt (st : State) (a : Addr) (idx : Nat) : StepRes :=
  match st.heap a with
  | some c =>
      if c.alive then
        match c.payload[idx]? with
        | some v => .cont { st with revTrace := v :: st.revTrace }
        | none   => .fail .oobRead st
      else .fail .deadBuffer st
  | none => .fail .deadBuffer st

def stepReadCommon (st : State) : Op → Option StepRes
  | .readOld idx => some (readCellAt st st.xAddr idx)
  | .readNew idx =>
      match st.xNextAddr with
      | some a => some (readCellAt st a idx)
      | none   => some (.fail .noNextGen st)
  | .readExt a idx =>
      if a ∈ st.extRoots then some (readCellAt st a idx) else some (.fail .invalidExt st)
  | .escapeX =>
      match st.heap st.xAddr with
      | some c =>
          if c.alive then
            some (.cont { st with
              heap := updHeap st.heap st.xAddr (some { c with rc := c.rc + 1 })
              extRoots := st.xAddr :: st.extRoots
              stats := { st.stats with rcOps := st.stats.rcOps + 1 } })
          else some (.fail .deadBuffer st)
      | none => some (.fail .deadBuffer st)
  | .genWrite _ => none

/-- 1. Functional copy-update semantics: always allocates a fresh buffer for `x'`. -/
def stepCopy (st : State) (op : Op) : StepRes :=
  match stepReadCommon st op with
  | some r => r
  | none => match op with
    | .genWrite k => match st.heap st.xAddr with
      | some c =>
          if c.alive then
            let a' := st.nextAddr
            .cont { st with
              heap := updHeap st.heap a' (some { payload := applyKernel k c.payload, rc := 1, alive := true })
              nextAddr := a' + 1, xNextAddr := some a'
              stats := { st.stats with freshAllocs := st.stats.freshAllocs + 1 } }
          else .fail .deadBuffer st
      | none => .fail .deadBuffer st
    | _ => .cont st

def commitCopy (st : State) : StepRes :=
  match st.xNextAddr with
  | none => .fail .noNextGen st
  | some a' => match st.heap st.xAddr with
    | some c =>
        if c.alive then
          let chk := { st.stats with rcChecks := st.stats.rcChecks + 1, rcOps := st.stats.rcOps + 1 }
          if c.rc == 1 then
            .cont { st with
              heap := updHeap st.heap st.xAddr (some { c with rc := 0, alive := false })
              xAddr := a', xNextAddr := none, stats := { chk with deallocs := chk.deallocs + 1 } }
          else
            .cont { st with
              heap := updHeap st.heap st.xAddr (some { c with rc := c.rc - 1 })
              xAddr := a', xNextAddr := none, stats := chk }
        else .fail .deadBuffer st
    | none => .fail .deadBuffer st

/-- 2. Branch-eliminated zero-copy FIP semantics: overwrites `x` in place, zero RC checks. -/
def stepFip (st : State) (op : Op) : StepRes :=
  match stepReadCommon st op with
  | some r => r
  | none => match op with
    | .genWrite k => match st.heap st.xAddr with
      | some c =>
          if c.alive then
            .cont { st with
              heap := updHeap st.heap st.xAddr (some { c with payload := applyKernel k c.payload })
              xNextAddr := some st.xAddr
              stats := { st.stats with inPlaceWrites := st.stats.inPlaceWrites + 1 } }
          else .fail .deadBuffer st
      | none => .fail .deadBuffer st
    | _ => .cont st

def commitFip (st : State) : StepRes :=
  match st.xNextAddr with
  | none    => .fail .noNextGen st
  | some a' => .cont { st with xAddr := a', xNextAddr := none }

/-- 3. Dynamic Perceus semantics: checks `rc == 1` at `genWrite` to choose in-place vs copy. -/
def stepPerceus (st : State) (op : Op) : StepRes :=
  match stepReadCommon st op with
  | some r => r
  | none => match op with
    | .genWrite k => match st.heap st.xAddr with
      | some c =>
          if c.alive then
            let stChk := { st with stats := { st.stats with rcChecks := st.stats.rcChecks + 1 } }
            if c.rc == 1 then
              .cont { stChk with
                heap := updHeap stChk.heap stChk.xAddr (some { c with payload := applyKernel k c.payload })
                xNextAddr := some stChk.xAddr
                stats := { stChk.stats with inPlaceWrites := stChk.stats.inPlaceWrites + 1 } }
            else
              let a' := stChk.nextAddr
              .cont { stChk with
                heap := updHeap stChk.heap a' (some { payload := applyKernel k c.payload, rc := 1, alive := true })
                nextAddr := a' + 1, xNextAddr := some a'
                stats := { stChk.stats with freshAllocs := stChk.stats.freshAllocs + 1 } }
          else .fail .deadBuffer st
      | none => .fail .deadBuffer st
    | _ => .cont st

def commitPerceus (st : State) : StepRes :=
  match st.xNextAddr with
  | none => .fail .noNextGen st
  | some a' => if a' == st.xAddr then .cont { st with xNextAddr := none } else commitCopy st

def runOps (step : State → Op → StepRes) : List Op → State → StepRes
  | [], st => .cont st
  | op :: rest, st => match step st op with | .cont st' => runOps step rest st' | .fail e st' => .fail e st'

def runIter (step : State → Op → StepRes) (commit : State → StepRes) (body : List Op) (st : State) : StepRes :=
  match runOps step body st with | .cont st' => commit st' | .fail e st' => .fail e st'

def runLoopAux (step : State → Op → StepRes) (commit : State → StepRes) (body : List Op) : Nat → State → StepRes
  | 0, st => .cont st
  | n + 1, st => match runIter step commit body st with
      | .cont st' => runLoopAux step commit body n st' | .fail e st' => .fail e st'

def toExecResult : StepRes → ExecResult
  | .cont st => { outcome := .ok, trace := st.revTrace.reverse, finalSt := st }
  | .fail e st => { outcome := .err e, trace := st.revTrace.reverse, finalSt := st }

def runCopy (body : List Op) (n : Nat) (st : State) : ExecResult := toExecResult (runLoopAux stepCopy commitCopy body n st)
def runFip (body : List Op) (n : Nat) (st : State) : ExecResult := toExecResult (runLoopAux stepFip commitFip body n st)
def runPerceus (body : List Op) (n : Nat) (st : State) : ExecResult := toExecResult (runLoopAux stepPerceus commitPerceus body n st)

theorem runOps_append (step : State → Op → StepRes) (xs ys : List Op) (st : State) :
    runOps step (xs ++ ys) st = match runOps step xs st with
      | .cont st' => runOps step ys st' | .fail e st' => .fail e st' := by
  induction xs generalizing st with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, runOps]; cases step st op with | cont st' => exact ih st' | fail _ _ => rfl

/-- Generic lockstep helper for `readCellAt` when two states have identical cells at `a1`/`a2`. -/
theorem readCellAt_lockstep (s1 s2 : State) (a1 a2 : Addr) (idx : Nat) (hCell : s1.heap a1 = s2.heap a2) :
    (∃ v, readCellAt s1 a1 idx = .cont { s1 with revTrace := v :: s1.revTrace } ∧
          readCellAt s2 a2 idx = .cont { s2 with revTrace := v :: s2.revTrace }) ∨
    (∃ e, readCellAt s1 a1 idx = .fail e s1 ∧ readCellAt s2 a2 idx = .fail e s2) := by
  unfold readCellAt; rw [hCell]
  cases s2.heap a2 with
  | none => right; exact ⟨.deadBuffer, rfl, rfl⟩
  | some c =>
      by_cases hal : c.alive
      · simp only [hal, ↓reduceIte]
        cases c.payload[idx]? with
        | none => right; exact ⟨.oobRead, rfl, rfl⟩
        | some v => left; exact ⟨v, rfl, rfl⟩
      · simp only [hal, Bool.false_eq_true, ↓reduceIte]; right; exact ⟨.deadBuffer, rfl, rfl⟩

/-! ## Section 3: Static Retention-Window Verifier & Structural Specification -/

def isPreOp : Op → Bool
  | .readOld _ | .readNew _ | .readExt _ _ => true
  | .genWrite _ | .escapeX => false

def isPostOp : Op → Bool
  | .readNew _ | .readExt _ _ => true
  | .readOld _ | .genWrite _ | .escapeX => false

def checkPostOps : List Op → Bool
  | [] => true
  | op :: rest => isPostOp op && checkPostOps rest

def checkRetentionOps : List Op → Bool
  | [] => false
  | op :: rest => match op with | .genWrite _ => checkPostOps rest | _ => isPreOp op && checkRetentionOps rest

def checkRetentionLoop (body : List Op) (st : State) : Bool :=
  match st.heap st.xAddr, st.xNextAddr with
  | some c, none =>
      c.alive && (c.rc == 1) && (st.xAddr < st.nextAddr) && !(st.xAddr ∈ st.extRoots) && checkRetentionOps body
  | _, _ => false

def ValidRetentionBody (body : List Op) : Prop :=
  ∃ pre k post, body = pre ++ [.genWrite k] ++ post ∧
    (∀ op ∈ pre, isPreOp op = true) ∧ (∀ op ∈ post, isPostOp op = true)

theorem checkPostOps_sound (ops : List Op) (h : checkPostOps ops = true) :
    ∀ op ∈ ops, isPostOp op = true := by
  induction ops with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
      simp only [checkPostOps, Bool.and_eq_true] at h
      intro op hm; cases hm with | head => exact h.1 | tail _ htl => exact ih h.2 op htl

theorem checkRetentionOps_sound (ops : List Op) (h : checkRetentionOps ops = true) :
    ValidRetentionBody ops := by
  induction ops with
  | nil => simp [checkRetentionOps] at h
  | cons hd tl ih =>
      cases hd with
      | genWrite k =>
          simp only [checkRetentionOps] at h
          exact ⟨[], k, tl, rfl, (fun _ hm => by cases hm), checkPostOps_sound tl h⟩
      | readOld idx =>
          simp only [checkRetentionOps, isPreOp, Bool.true_and] at h
          rcases ih h with ⟨pre, k, post, hsp, hpre, hpost⟩
          exact ⟨.readOld idx :: pre, k, post, by simp [hsp],
            (fun op hm => by cases hm with | head => rfl | tail _ htl => exact hpre op htl), hpost⟩
      | readNew idx =>
          simp only [checkRetentionOps, isPreOp, Bool.true_and] at h
          rcases ih h with ⟨pre, k, post, hsp, hpre, hpost⟩
          exact ⟨.readNew idx :: pre, k, post, by simp [hsp],
            (fun op hm => by cases hm with | head => rfl | tail _ htl => exact hpre op htl), hpost⟩
      | readExt a idx =>
          simp only [checkRetentionOps, isPreOp, Bool.true_and] at h
          rcases ih h with ⟨pre, k, post, hsp, hpre, hpost⟩
          exact ⟨.readExt a idx :: pre, k, post, by simp [hsp],
            (fun op hm => by cases hm with | head => rfl | tail _ htl => exact hpre op htl), hpost⟩
      | escapeX => simp [checkRetentionOps, isPreOp] at h

/-! ## Section 4: Copy-vs-FIP Simulation & Zero-Overhead Invariants -/

structure FipZeroOverhead (st0 st1 : State) : Prop where
  noAllocs   : st1.stats.freshAllocs = st0.stats.freshAllocs
  noDeallocs : st1.stats.deallocs = st0.stats.deallocs
  noRcChecks : st1.stats.rcChecks = st0.stats.rcChecks
  noRcOps    : st1.stats.rcOps = st0.stats.rcOps
  noGrowth   : st1.nextAddr = st0.nextAddr
  constLive  : liveCount st1 = liveCount st0
  extStable  : st1.extRoots = st0.extRoots

theorem FipZeroOverhead.refl (st : State) : FipZeroOverhead st st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem FipZeroOverhead.trans {s1 s2 s3 : State} (h12 : FipZeroOverhead s1 s2) (h23 : FipZeroOverhead s2 s3) :
    FipZeroOverhead s1 s3 :=
  ⟨h23.noAllocs.trans h12.noAllocs, h23.noDeallocs.trans h12.noDeallocs, h23.noRcChecks.trans h12.noRcChecks,
   h23.noRcOps.trans h12.noRcOps, h23.noGrowth.trans h12.noGrowth, h23.constLive.trans h12.constLive,
   h23.extStable.trans h12.extStable⟩

structure SimRel (stC stF : State) : Prop where
  noNextC      : stC.xNextAddr = none
  noNextF      : stF.xNextAddr = none
  xBoundC      : stC.xAddr < stC.nextAddr
  xBoundF      : stF.xAddr < stF.nextAddr
  boundMono    : stF.nextAddr ≤ stC.nextAddr
  xUniqueC     : ∃ p, stC.heap stC.xAddr = some { payload := p, rc := 1, alive := true }
  xCellEq      : stC.heap stC.xAddr = stF.heap stF.xAddr
  extRootsEq   : stC.extRoots = stF.extRoots
  extDisjointC : ∀ a ∈ stC.extRoots, a ≠ stC.xAddr
  extDisjointF : ∀ a ∈ stF.extRoots, a ≠ stF.xAddr
  extBoundF    : ∀ a ∈ stF.extRoots, a < stF.nextAddr
  extHeapEq    : ∀ a ∈ stC.extRoots, stC.heap a = stF.heap a
  traceEq      : stC.revTrace = stF.revTrace
  leakFreeC    : LeakFree stC
  leakFreeF    : LeakFree stF

structure PostWriteRel (stC stF : State) : Prop where
  nextC        : ∃ aC, stC.xNextAddr = some aC ∧ aC < stC.nextAddr ∧ aC ≠ stC.xAddr ∧
                       (∀ a ∈ stC.extRoots, a ≠ aC) ∧
                       (∃ p', stC.heap aC = some { payload := p', rc := 1, alive := true }) ∧
                       stC.heap aC = stF.heap stF.xAddr
  nextF        : stF.xNextAddr = some stF.xAddr
  xBoundC      : stC.xAddr < stC.nextAddr
  xBoundF      : stF.xAddr < stF.nextAddr
  boundMono    : stF.nextAddr ≤ stC.nextAddr
  oldUniqueC   : ∃ p, stC.heap stC.xAddr = some { payload := p, rc := 1, alive := true }
  extRootsEq   : stC.extRoots = stF.extRoots
  extDisjointC : ∀ a ∈ stC.extRoots, a ≠ stC.xAddr
  extDisjointF : ∀ a ∈ stF.extRoots, a ≠ stF.xAddr
  extBoundF    : ∀ a ∈ stF.extRoots, a < stF.nextAddr
  extHeapEq    : ∀ a ∈ stC.extRoots, stC.heap a = stF.heap a
  traceEq      : stC.revTrace = stF.revTrace
  leakFreeC    : LeakFree stC
  leakFreeF    : LeakFree stF

theorem step_preOp_sim (op : Op) (hop : isPreOp op = true) (stC stF : State) (hRel : SimRel stC stF) :
    (∃ stC' stF', stepCopy stC op = .cont stC' ∧ stepFip stF op = .cont stF' ∧
      SimRel stC' stF' ∧ FipZeroOverhead stF stF') ∨
    (∃ e stC' stF', stepCopy stC op = .fail e stC' ∧ stepFip stF op = .fail e stF' ∧
      stC'.revTrace = stF'.revTrace ∧ LeakFree stF' ∧ FipZeroOverhead stF stF') := by
  cases op with
  | readOld idx =>
      simp only [stepCopy, stepFip, stepReadCommon]
      rcases readCellAt_lockstep stC stF stC.xAddr stF.xAddr idx hRel.xCellEq with ⟨v, h1, h2⟩ | ⟨e, h1, h2⟩
      · left; exact ⟨_, _, h1, h2, { hRel with traceEq := by simp [hRel.traceEq] }, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · right; exact ⟨e, stC, stF, h1, h2, hRel.traceEq, hRel.leakFreeF, .refl stF⟩
  | readNew idx =>
      simp only [stepCopy, stepFip, stepReadCommon, hRel.noNextC, hRel.noNextF]
      right; exact ⟨.noNextGen, stC, stF, rfl, rfl, hRel.traceEq, hRel.leakFreeF, .refl stF⟩
  | readExt a idx =>
      simp only [stepCopy, stepFip, stepReadCommon, ← hRel.extRootsEq]
      by_cases hmem : a ∈ stC.extRoots
      · simp only [hmem, ↓reduceIte]
        rcases readCellAt_lockstep stC stF a a idx (hRel.extHeapEq a hmem) with ⟨v, h1, h2⟩ | ⟨e, h1, h2⟩
        · left; exact ⟨_, _, h1, h2, { hRel with traceEq := by simp [hRel.traceEq] }, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        · right; exact ⟨e, stC, stF, h1, h2, hRel.traceEq, hRel.leakFreeF, .refl stF⟩
      · simp only [hmem, ↓reduceIte]; right; exact ⟨.invalidExt, stC, stF, rfl, rfl, hRel.traceEq, hRel.leakFreeF, .refl stF⟩
  | genWrite _ => simp [isPreOp] at hop
  | escapeX    => simp [isPreOp] at hop

theorem runOps_pre_sim (pre : List Op) (hpre : ∀ op ∈ pre, isPreOp op = true) (stC stF : State) (hRel : SimRel stC stF) :
    (∃ stC' stF', runOps stepCopy pre stC = .cont stC' ∧ runOps stepFip pre stF = .cont stF' ∧
      SimRel stC' stF' ∧ FipZeroOverhead stF stF') ∨
    (∃ e stC' stF', runOps stepCopy pre stC = .fail e stC' ∧ runOps stepFip pre stF = .fail e stF' ∧
      stC'.revTrace = stF'.revTrace ∧ LeakFree stF' ∧ FipZeroOverhead stF stF') := by
  induction pre generalizing stC stF with
  | nil => left; exact ⟨stC, stF, rfl, rfl, hRel, .refl stF⟩
  | cons op rest ih =>
      rcases step_preOp_sim op (hpre op (List.Mem.head rest)) stC stF hRel with
        ⟨sC1, sF1, hC1, hF1, hR1, hO1⟩ | ⟨e, sC1, sF1, hC1, hF1, hT1, hL1, hO1⟩
      · simp only [runOps, hC1, hF1]
        rcases ih (fun o hm => hpre o (List.Mem.tail op hm)) sC1 sF1 hR1 with
          ⟨sC2, sF2, hC2, hF2, hR2, hO2⟩ | ⟨e, sC2, sF2, hC2, hF2, hT2, hL2, hO2⟩
        · left; exact ⟨sC2, sF2, hC2, hF2, hR2, hO1.trans hO2⟩
        · right; exact ⟨e, sC2, sF2, hC2, hF2, hT2, hL2, hO1.trans hO2⟩
      · simp only [runOps, hC1, hF1]; right; exact ⟨e, sC1, sF1, rfl, rfl, hT1, hL1, hO1⟩

theorem step_genWrite_sim (k : GenKernel) (stC stF : State) (hRel : SimRel stC stF) :
    ∃ stC' stF', stepCopy stC (.genWrite k) = .cont stC' ∧ stepFip stF (.genWrite k) = .cont stF' ∧
      PostWriteRel stC' stF' ∧ FipZeroOverhead stF stF' := by
  rcases hRel.xUniqueC with ⟨p, hpC⟩
  have hpF : stF.heap stF.xAddr = some { payload := p, rc := 1, alive := true } := hRel.xCellEq.symm.trans hpC
  simp only [stepCopy, stepFip, stepReadCommon, hpC, hpF, ↓reduceIte]
  refine ⟨_, _, rfl, rfl, ?_, ?_⟩
  · refine {
      nextC := ⟨stC.nextAddr, rfl, Nat.lt_succ_self _, Nat.ne_of_gt hRel.xBoundC, ?_,
                ⟨applyKernel k p, by simp [updHeap]⟩, by simp [updHeap]⟩
      nextF := rfl, xBoundC := Nat.lt_succ_of_lt hRel.xBoundC, xBoundF := hRel.xBoundF,
      boundMono := Nat.le_succ_of_le hRel.boundMono
      oldUniqueC := ⟨p, by dsimp only; rw [updHeap_ne _ _ _ _ (Nat.ne_of_lt hRel.xBoundC)]; exact hpC⟩
      extRootsEq := hRel.extRootsEq, extDisjointC := hRel.extDisjointC, extDisjointF := hRel.extDisjointF,
      extBoundF := hRel.extBoundF, extHeapEq := ?_, traceEq := hRel.traceEq, leakFreeC := ?_, leakFreeF := ?_ }
    · intro a ha
      have haF : a ∈ stF.extRoots := by dsimp only at ha; rwa [← hRel.extRootsEq]
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (hRel.extBoundF a haF) hRel.boundMono)
    · intro a ha
      dsimp only at ha ⊢
      have haF : a ∈ stF.extRoots := by rwa [← hRel.extRootsEq]
      have hneC : a ≠ stC.nextAddr := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hRel.extBoundF a haF) hRel.boundMono)
      rw [updHeap_ne _ _ _ _ hneC, updHeap_ne _ _ _ _ (hRel.extDisjointF a haF)]
      exact hRel.extHeapEq a ha
    · intro a ha hlive
      change a < stC.nextAddr + 1 at ha; unfold isLiveAt at hlive; dsimp only at hlive
      by_cases heq : a = stC.nextAddr
      · exact Or.inr (Or.inl (by simp [heq]))
      · have hlt : a < stC.nextAddr := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) heq
        have hlive0 : isLiveAt stC.heap a = true := by unfold isLiveAt; rwa [updHeap_ne _ _ _ _ heq] at hlive
        rcases hRel.leakFreeC a hlt hlive0 with h1 | h2 | h3
        · exact Or.inl h1
        · rw [hRel.noNextC] at h2; cases h2
        · exact Or.inr (Or.inr h3)
    · intro a ha hlive
      dsimp only at ha; unfold isLiveAt at hlive; dsimp only at hlive
      by_cases heq : a = stF.xAddr
      · exact Or.inl heq
      · have hlive0 : isLiveAt stF.heap a = true := by unfold isLiveAt; rwa [updHeap_ne _ _ _ _ heq] at hlive
        rcases hRel.leakFreeF a ha hlive0 with h1 | h2 | h3
        · exact Or.inl h1
        · rw [hRel.noNextF] at h2; cases h2
        · exact Or.inr (Or.inr h3)
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    apply liveCount_eq_of_pointwise
    · rfl
    · intro a _
      by_cases heq : a = stF.xAddr
      · subst heq; simp [isLiveAt, updHeap, hpF]
      · simp [isLiveAt, updHeap, heq]

theorem step_postOp_sim (op : Op) (hop : isPostOp op = true) (stC stF : State) (hPost : PostWriteRel stC stF) :
    (∃ stC' stF', stepCopy stC op = .cont stC' ∧ stepFip stF op = .cont stF' ∧
      PostWriteRel stC' stF' ∧ FipZeroOverhead stF stF') ∨
    (∃ e stC' stF', stepCopy stC op = .fail e stC' ∧ stepFip stF op = .fail e stF' ∧
      stC'.revTrace = stF'.revTrace ∧ LeakFree stF' ∧ FipZeroOverhead stF stF') := by
  cases op with
  | readNew idx =>
      rcases hPost.nextC with ⟨aC, haC, _, _, _, _, hEq⟩
      simp only [stepCopy, stepFip, stepReadCommon, haC, hPost.nextF]
      rcases readCellAt_lockstep stC stF aC stF.xAddr idx hEq with ⟨v, h1, h2⟩ | ⟨e, h1, h2⟩
      · left; exact ⟨_, _, h1, h2, { hPost with traceEq := by simp [hPost.traceEq] }, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · right; exact ⟨e, stC, stF, h1, h2, hPost.traceEq, hPost.leakFreeF, .refl stF⟩
  | readExt a idx =>
      simp only [stepCopy, stepFip, stepReadCommon, ← hPost.extRootsEq]
      by_cases hmem : a ∈ stC.extRoots
      · simp only [hmem, ↓reduceIte]
        rcases readCellAt_lockstep stC stF a a idx (hPost.extHeapEq a hmem) with ⟨v, h1, h2⟩ | ⟨e, h1, h2⟩
        · left; exact ⟨_, _, h1, h2, { hPost with traceEq := by simp [hPost.traceEq] }, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        · right; exact ⟨e, stC, stF, h1, h2, hPost.traceEq, hPost.leakFreeF, .refl stF⟩
      · simp only [hmem, ↓reduceIte]; right; exact ⟨.invalidExt, stC, stF, rfl, rfl, hPost.traceEq, hPost.leakFreeF, .refl stF⟩
  | readOld _ | genWrite _ | escapeX => simp [isPostOp] at hop

theorem runOps_post_sim (post : List Op) (hpost : ∀ op ∈ post, isPostOp op = true) (stC stF : State)
    (hPost : PostWriteRel stC stF) :
    (∃ stC' stF', runOps stepCopy post stC = .cont stC' ∧ runOps stepFip post stF = .cont stF' ∧
      PostWriteRel stC' stF' ∧ FipZeroOverhead stF stF') ∨
    (∃ e stC' stF', runOps stepCopy post stC = .fail e stC' ∧ runOps stepFip post stF = .fail e stF' ∧
      stC'.revTrace = stF'.revTrace ∧ LeakFree stF' ∧ FipZeroOverhead stF stF') := by
  induction post generalizing stC stF with
  | nil => left; exact ⟨stC, stF, rfl, rfl, hPost, .refl stF⟩
  | cons op rest ih =>
      rcases step_postOp_sim op (hpost op (List.Mem.head rest)) stC stF hPost with
        ⟨sC1, sF1, hC1, hF1, hP1, hO1⟩ | ⟨e, sC1, sF1, hC1, hF1, hT1, hL1, hO1⟩
      · simp only [runOps, hC1, hF1]
        rcases ih (fun o hm => hpost o (List.Mem.tail op hm)) sC1 sF1 hP1 with
          ⟨sC2, sF2, hC2, hF2, hP2, hO2⟩ | ⟨e, sC2, sF2, hC2, hF2, hT2, hL2, hO2⟩
        · left; exact ⟨sC2, sF2, hC2, hF2, hP2, hO1.trans hO2⟩
        · right; exact ⟨e, sC2, sF2, hC2, hF2, hT2, hL2, hO1.trans hO2⟩
      · simp only [runOps, hC1, hF1]; right; exact ⟨e, sC1, sF1, rfl, rfl, hT1, hL1, hO1⟩

theorem commit_sim (stC stF : State) (hPost : PostWriteRel stC stF) :
    ∃ stC' stF', commitCopy stC = .cont stC' ∧ commitFip stF = .cont stF' ∧
      SimRel stC' stF' ∧ FipZeroOverhead stF stF' := by
  rcases hPost.nextC with ⟨aC, haC, haCBound, haCNe, haCExt, ⟨p', hp'⟩, hEq⟩
  rcases hPost.oldUniqueC with ⟨pOld, hpOld⟩
  simp only [commitCopy, commitFip, haC, hpOld, hPost.nextF, ↓reduceIte, beq_self_eq_true]
  refine ⟨_, _, rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  refine {
    noNextC := rfl, noNextF := rfl, xBoundC := haCBound, xBoundF := hPost.xBoundF,
    boundMono := hPost.boundMono
    xUniqueC := ⟨p', by dsimp only; rw [updHeap_ne _ _ _ _ haCNe]; exact hp'⟩
    xCellEq := by dsimp only; rw [updHeap_ne _ _ _ _ haCNe]; exact hEq
    extRootsEq := hPost.extRootsEq, extDisjointC := haCExt, extDisjointF := hPost.extDisjointF,
    extBoundF := hPost.extBoundF
    extHeapEq := by intro a ha; dsimp only at ha ⊢; rw [updHeap_ne _ _ _ _ (hPost.extDisjointC a ha)]; exact hPost.extHeapEq a ha
    traceEq := hPost.traceEq, leakFreeC := ?_, leakFreeF := ?_ }
  · intro a ha hlive
    dsimp only at ha; unfold isLiveAt at hlive; dsimp only at hlive
    by_cases heq : a = stC.xAddr
    · subst heq; simp [updHeap] at hlive
    · have hlive0 : isLiveAt stC.heap a = true := by unfold isLiveAt; rwa [updHeap_ne _ _ _ _ heq] at hlive
      rcases hPost.leakFreeC a ha hlive0 with h1 | h2 | h3
      · exact absurd h1 heq
      · rw [haC] at h2; cases h2; exact Or.inl rfl
      · exact Or.inr (Or.inr h3)
  · intro a ha hlive
    rcases hPost.leakFreeF a ha hlive with h1 | h2 | h3
    · exact Or.inl h1
    · rw [hPost.nextF] at h2; cases h2; exact Or.inl rfl
    · exact Or.inr (Or.inr h3)

theorem runIter_sim (body : List Op) (hv : ValidRetentionBody body) (stC stF : State) (hRel : SimRel stC stF) :
    (∃ stC' stF', runIter stepCopy commitCopy body stC = .cont stC' ∧
      runIter stepFip commitFip body stF = .cont stF' ∧ SimRel stC' stF' ∧ FipZeroOverhead stF stF') ∨
    (∃ e stC' stF', runIter stepCopy commitCopy body stC = .fail e stC' ∧
      runIter stepFip commitFip body stF = .fail e stF' ∧
      stC'.revTrace = stF'.revTrace ∧ LeakFree stF' ∧ FipZeroOverhead stF stF') := by
  rcases hv with ⟨pre, k, post, hsp, hpre, hpost⟩
  unfold runIter; rw [hsp, runOps_append, runOps_append, runOps_append, runOps_append]
  rcases runOps_pre_sim pre hpre stC stF hRel with
    ⟨sC1, sF1, hC1, hF1, hR1, hO1⟩ | ⟨e, sC1, sF1, hC1, hF1, hT1, hL1, hO1⟩
  · rw [hC1, hF1]
    rcases step_genWrite_sim k sC1 sF1 hR1 with ⟨sC2, sF2, hC2, hF2, hP2, hO2⟩
    simp only [runOps, hC2, hF2]
    rcases runOps_post_sim post hpost sC2 sF2 hP2 with
      ⟨sC3, sF3, hC3, hF3, hP3, hO3⟩ | ⟨e, sC3, sF3, hC3, hF3, hT3, hL3, hO3⟩
    · rw [hC3, hF3]; dsimp only
      rcases commit_sim sC3 sF3 hP3 with ⟨sC4, sF4, hC4, hF4, hR4, hO4⟩
      rw [hC4, hF4]; left; exact ⟨sC4, sF4, rfl, rfl, hR4, (hO1.trans hO2).trans (hO3.trans hO4)⟩
    · rw [hC3, hF3]; right; exact ⟨e, sC3, sF3, rfl, rfl, hT3, hL3, (hO1.trans hO2).trans hO3⟩
  · rw [hC1, hF1]; right; exact ⟨e, sC1, sF1, rfl, rfl, hT1, hL1, hO1⟩

theorem runLoopAux_sim (body : List Op) (hv : ValidRetentionBody body) (n : Nat) (stC stF : State) (hRel : SimRel stC stF) :
    (∃ stC' stF', runLoopAux stepCopy commitCopy body n stC = .cont stC' ∧
      runLoopAux stepFip commitFip body n stF = .cont stF' ∧ SimRel stC' stF' ∧ FipZeroOverhead stF stF') ∨
    (∃ e stC' stF', runLoopAux stepCopy commitCopy body n stC = .fail e stC' ∧
      runLoopAux stepFip commitFip body n stF = .fail e stF' ∧
      stC'.revTrace = stF'.revTrace ∧ LeakFree stF' ∧ FipZeroOverhead stF stF') := by
  induction n generalizing stC stF with
  | zero => left; exact ⟨stC, stF, rfl, rfl, hRel, .refl stF⟩
  | succ m ih =>
      simp only [runLoopAux]
      rcases runIter_sim body hv stC stF hRel with
        ⟨sC1, sF1, hC1, hF1, hR1, hO1⟩ | ⟨e, sC1, sF1, hC1, hF1, hT1, hL1, hO1⟩
      · rw [hC1, hF1]
        rcases ih sC1 sF1 hR1 with ⟨sC2, sF2, hC2, hF2, hR2, hO2⟩ | ⟨e, sC2, sF2, hC2, hF2, hT2, hL2, hO2⟩
        · left; exact ⟨sC2, sF2, hC2, hF2, hR2, hO1.trans hO2⟩
        · right; exact ⟨e, sC2, sF2, hC2, hF2, hT2, hL2, hO1.trans hO2⟩
      · rw [hC1, hF1]; right; exact ⟨e, sC1, sF1, rfl, rfl, hT1, hL1, hO1⟩

/-! ## Section 5: Dynamic Perceus `rc == 1` Branch-Elimination Equivalence -/

structure PerceusLockstep (stP stF : State) (postPhase : Bool) : Prop where
  heapEq     : stP.heap = stF.heap
  nextAddrEq : stP.nextAddr = stF.nextAddr
  xAddrEq    : stP.xAddr = stF.xAddr
  xNextEq    : stP.xNextAddr = stF.xNextAddr
  xNextVal   : if postPhase then stF.xNextAddr = some stF.xAddr else stF.xNextAddr = none
  extRootsEq : stP.extRoots = stF.extRoots
  traceEq    : stP.revTrace = stF.revTrace
  xUnique    : ∃ p, stP.heap stP.xAddr = some { payload := p, rc := 1, alive := true }

theorem step_read_lockstep (op : Op) (hnotEsc : op ≠ .escapeX) (hnotWr : ∀ k, op ≠ .genWrite k)
    (ph : Bool) (stP stF : State) (hL : PerceusLockstep stP stF ph) :
    (∃ stP' stF', stepPerceus stP op = .cont stP' ∧ stepFip stF op = .cont stF' ∧ PerceusLockstep stP' stF' ph) ∨
    (∃ e stP' stF', stepPerceus stP op = .fail e stP' ∧ stepFip stF op = .fail e stF' ∧ stP'.revTrace = stF'.revTrace) := by
  cases op with
  | readOld idx =>
      simp only [stepPerceus, stepFip, stepReadCommon]
      rcases readCellAt_lockstep stP stF stP.xAddr stF.xAddr idx (by rw [hL.heapEq, hL.xAddrEq]) with ⟨v, h1, h2⟩ | ⟨e, h1, h2⟩
      · left; exact ⟨_, _, h1, h2, { hL with traceEq := by simp [hL.traceEq] }⟩
      · right; exact ⟨e, stP, stF, h1, h2, hL.traceEq⟩
  | readNew idx =>
      simp only [stepPerceus, stepFip, stepReadCommon, hL.xNextEq]
      cases hnx : stF.xNextAddr with
      | none => right; exact ⟨.noNextGen, stP, stF, rfl, rfl, hL.traceEq⟩
      | some a =>
          rcases readCellAt_lockstep stP stF a a idx (congrFun hL.heapEq a) with ⟨v, h1, h2⟩ | ⟨e, h1, h2⟩
          · left; exact ⟨_, _, h1, h2, { hL with traceEq := by simp [hL.traceEq] }⟩
          · right; exact ⟨e, stP, stF, h1, h2, hL.traceEq⟩
  | readExt a idx =>
      simp only [stepPerceus, stepFip, stepReadCommon, hL.extRootsEq]
      by_cases hmem : a ∈ stF.extRoots
      · simp only [hmem, ↓reduceIte]
        rcases readCellAt_lockstep stP stF a a idx (congrFun hL.heapEq a) with ⟨v, h1, h2⟩ | ⟨e, h1, h2⟩
        · left; exact ⟨_, _, h1, h2, { hL with traceEq := by simp [hL.traceEq] }⟩
        · right; exact ⟨e, stP, stF, h1, h2, hL.traceEq⟩
      · simp only [hmem, ↓reduceIte]; right; exact ⟨.invalidExt, stP, stF, rfl, rfl, hL.traceEq⟩
  | genWrite k => exact absurd rfl (hnotWr k)
  | escapeX    => exact absurd rfl hnotEsc

theorem runOps_read_lockstep (ops : List Op) (hops : ∀ op ∈ ops, op ≠ .escapeX ∧ ∀ k, op ≠ .genWrite k)
    (ph : Bool) (stP stF : State) (hL : PerceusLockstep stP stF ph) :
    (∃ stP' stF', runOps stepPerceus ops stP = .cont stP' ∧ runOps stepFip ops stF = .cont stF' ∧
      PerceusLockstep stP' stF' ph) ∨
    (∃ e stP' stF', runOps stepPerceus ops stP = .fail e stP' ∧ runOps stepFip ops stF = .fail e stF' ∧
      stP'.revTrace = stF'.revTrace) := by
  induction ops generalizing stP stF with
  | nil => left; exact ⟨stP, stF, rfl, rfl, hL⟩
  | cons op rest ih =>
      have h1 := hops op (List.Mem.head rest)
      rcases step_read_lockstep op h1.1 h1.2 ph stP stF hL with ⟨sP1, sF1, hP1, hF1, hL1⟩ | ⟨e, sP1, sF1, hP1, hF1, hT1⟩
      · simp only [runOps, hP1, hF1]; exact ih (fun o hm => hops o (List.Mem.tail op hm)) sP1 sF1 hL1
      · simp only [runOps, hP1, hF1]; right; exact ⟨e, sP1, sF1, rfl, rfl, hT1⟩

theorem runIter_perceus_lockstep (body : List Op) (hv : ValidRetentionBody body) (stP stF : State)
    (hL : PerceusLockstep stP stF false) :
    (∃ stP' stF', runIter stepPerceus commitPerceus body stP = .cont stP' ∧
      runIter stepFip commitFip body stF = .cont stF' ∧ PerceusLockstep stP' stF' false) ∨
    (∃ e stP' stF', runIter stepPerceus commitPerceus body stP = .fail e stP' ∧
      runIter stepFip commitFip body stF = .fail e stF' ∧ stP'.revTrace = stF'.revTrace) := by
  rcases hv with ⟨pre, k, post, hsp, hpre, hpost⟩
  have hpre' : ∀ op ∈ pre, op ≠ .escapeX ∧ ∀ k, op ≠ .genWrite k := by
    intro op hm; have hp := hpre op hm; cases op <;> simp [isPreOp] at hp ⊢
  have hpost' : ∀ op ∈ post, op ≠ .escapeX ∧ ∀ k, op ≠ .genWrite k := by
    intro op hm; have hp := hpost op hm; cases op <;> simp [isPostOp] at hp ⊢
  unfold runIter; rw [hsp, runOps_append, runOps_append, runOps_append, runOps_append]
  rcases runOps_read_lockstep pre hpre' false stP stF hL with ⟨sP1, sF1, hP1, hF1, hL1⟩ | ⟨e, sP1, sF1, hP1, hF1, hT1⟩
  · rw [hP1, hF1]
    rcases hL1.xUnique with ⟨p, hpP⟩
    have hpF : sF1.heap sF1.xAddr = some { payload := p, rc := 1, alive := true } := by rw [← hL1.heapEq, ← hL1.xAddrEq]; exact hpP
    simp only [runOps, stepPerceus, stepFip, stepReadCommon, hpP, hpF, ↓reduceIte, beq_self_eq_true]
    have hL2 : PerceusLockstep
        { sP1 with heap := updHeap sP1.heap sP1.xAddr (some { payload := applyKernel k p, rc := 1, alive := true })
                   xNextAddr := some sP1.xAddr
                   stats := { sP1.stats with rcChecks := sP1.stats.rcChecks + 1, inPlaceWrites := sP1.stats.inPlaceWrites + 1 } }
        { sF1 with heap := updHeap sF1.heap sF1.xAddr (some { payload := applyKernel k p, rc := 1, alive := true })
                   xNextAddr := some sF1.xAddr
                   stats := { sF1.stats with inPlaceWrites := sF1.stats.inPlaceWrites + 1 } } true :=
      { heapEq := by rw [hL1.heapEq, hL1.xAddrEq], nextAddrEq := hL1.nextAddrEq, xAddrEq := hL1.xAddrEq,
        xNextEq := by rw [hL1.xAddrEq], xNextVal := rfl, extRootsEq := hL1.extRootsEq,
        traceEq := hL1.traceEq, xUnique := ⟨applyKernel k p, by simp [updHeap]⟩ }
    rcases runOps_read_lockstep post hpost' true _ _ hL2 with ⟨sP3, sF3, hP3, hF3, hL3⟩ | ⟨e, sP3, sF3, hP3, hF3, hT3⟩
    · rw [hP3, hF3]
      have hnxF : sF3.xNextAddr = some sF3.xAddr := hL3.xNextVal
      have hnxP : sP3.xNextAddr = some sF3.xAddr := hL3.xNextEq.trans hnxF
      have hbeq : (sF3.xAddr == sP3.xAddr) = true := by rw [hL3.xAddrEq]; exact beq_self_eq_true _
      simp only [commitPerceus, commitFip, hnxP, hnxF, hbeq, ↓reduceIte]
      left; exact ⟨_, _, rfl, rfl, { hL3 with xNextEq := rfl, xNextVal := rfl }⟩
    · rw [hP3, hF3]; right; exact ⟨e, sP3, sF3, rfl, rfl, hT3⟩
  · rw [hP1, hF1]; right; exact ⟨e, sP1, sF1, rfl, rfl, hT1⟩

theorem runLoopAux_perceus_lockstep (body : List Op) (hv : ValidRetentionBody body) (n : Nat) (stP stF : State)
    (hL : PerceusLockstep stP stF false) :
    (∃ stP' stF', runLoopAux stepPerceus commitPerceus body n stP = .cont stP' ∧
      runLoopAux stepFip commitFip body n stF = .cont stF' ∧ PerceusLockstep stP' stF' false) ∨
    (∃ e stP' stF', runLoopAux stepPerceus commitPerceus body n stP = .fail e stP' ∧
      runLoopAux stepFip commitFip body n stF = .fail e stF' ∧ stP'.revTrace = stF'.revTrace) := by
  induction n generalizing stP stF with
  | zero => left; exact ⟨stP, stF, rfl, rfl, hL⟩
  | succ m ih =>
      simp only [runLoopAux]
      rcases runIter_perceus_lockstep body hv stP stF hL with ⟨sP1, sF1, hP1, hF1, hL1⟩ | ⟨e, sP1, sF1, hP1, hF1, hT1⟩
      · rw [hP1, hF1]; exact ih sP1 sF1 hL1
      · rw [hP1, hF1]; right; exact ⟨e, sP1, sF1, rfl, rfl, hT1⟩

/-! ## Section 6: Master Soundness Theorems -/

structure InitWf (st : State) : Prop where
  extBound : ∀ a ∈ st.extRoots, a < st.nextAddr
  leakFree : LeakFree st

theorem init_simRel_of_check (body : List Op) (st : State) (hwf : InitWf st)
    (hchk : checkRetentionLoop body st = true) :
    ValidRetentionBody body ∧ SimRel st st ∧ PerceusLockstep st st false := by
  unfold checkRetentionLoop at hchk
  cases hx : st.heap st.xAddr with
  | none => simp [hx] at hchk
  | some c =>
      cases hnx : st.xNextAddr with
      | some _ => simp [hx, hnx] at hchk
      | none =>
          simp only [hx, hnx, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
            decide_eq_false_iff_not, beq_iff_eq] at hchk
          rcases hchk with ⟨⟨⟨⟨hal, hrc⟩, hlt⟩, hdisj⟩, hops⟩
          have hcEq : c = { payload := c.payload, rc := 1, alive := true } := by
            cases c; simp only [Cell.mk.injEq]; exact ⟨trivial, hrc, hal⟩
          have hUniq : ∃ p, st.heap st.xAddr = some { payload := p, rc := 1, alive := true } :=
            ⟨c.payload, by rw [hx, ← hcEq]⟩
          refine ⟨checkRetentionOps_sound body hops, ?_, ?_⟩
          · exact {
              noNextC := hnx, noNextF := hnx, xBoundC := hlt, xBoundF := hlt,
              boundMono := Nat.le_refl _, xUniqueC := hUniq, xCellEq := rfl,
              extRootsEq := rfl, extDisjointC := fun a ha heq => hdisj (heq ▸ ha),
              extDisjointF := fun a ha heq => hdisj (heq ▸ ha), extBoundF := hwf.extBound,
              extHeapEq := fun _ _ => rfl, traceEq := rfl,
              leakFreeC := hwf.leakFree, leakFreeF := hwf.leakFree }
          · exact ⟨rfl, rfl, rfl, rfl, hnx, rfl, rfl, hUniq⟩

/-- **Master Theorem 1 (Copy-Update vs Zero-Copy In-Place Soundness)**:
    For any retention-window loop passing `checkRetentionLoop` and any `n : Nat`:
    1. Exact observational equivalence (`outcome` and `trace`).
    2. Zero memory leaks (`LeakFree`), constant live heap (`liveCount`), zero heap growth (`nextAddr`).
    3. Complete elimination of `rc == 1` checks, RC traffic, fresh allocations, and deallocations.
    4. On `.ok`, identical final `x` cell, identical external-root cells, and zero copy leaks. -/
theorem retention_loop_fip_sound (body : List Op) (n : Nat) (st0 : State)
    (hwf : InitWf st0) (hchk : checkRetentionLoop body st0 = true) :
    let rC := runCopy body n st0
    let rF := runFip body n st0
    rC.outcome = rF.outcome ∧ rC.trace = rF.trace ∧
    LeakFree rF.finalSt ∧ FipZeroOverhead st0 rF.finalSt ∧
    (rC.outcome = .ok →
      rC.finalSt.heap rC.finalSt.xAddr = rF.finalSt.heap rF.finalSt.xAddr ∧
      (∀ a ∈ st0.extRoots, rC.finalSt.heap a = rF.finalSt.heap a) ∧
      LeakFree rC.finalSt) := by
  rcases init_simRel_of_check body st0 hwf hchk with ⟨hv, hRel0, _⟩
  rcases runLoopAux_sim body hv n st0 st0 hRel0 with
    ⟨stC, stF, hC, hF, hRel, hOv⟩ | ⟨e, stC, stF, hC, hF, hTr, hLf, hOv⟩
  · dsimp only [runCopy, runFip, toExecResult]; rw [hC, hF]; dsimp only
    refine ⟨rfl, congrArg List.reverse hRel.traceEq, hRel.leakFreeF, hOv, fun _ => ⟨hRel.xCellEq, ?_, hRel.leakFreeC⟩⟩
    intro a ha; exact hRel.extHeapEq a (by rw [hRel.extRootsEq, hOv.extStable]; exact ha)
  · dsimp only [runCopy, runFip, toExecResult]; rw [hC, hF]; dsimp only
    exact ⟨rfl, congrArg List.reverse hTr, hLf, hOv, fun h => by cases h⟩

/-- **Master Theorem 2 (Dynamic Perceus `rc == 1` Branch-Elimination Exactness)**:
    Eliminating the runtime `rc == 1` branch produces the exact same outcome, trace,
    and (on `.ok`) identical heap, `xAddr`, and `nextAddr` as dynamic Perceus. -/
theorem retention_loop_perceus_branch_elim_exact (body : List Op) (n : Nat) (st0 : State)
    (hwf : InitWf st0) (hchk : checkRetentionLoop body st0 = true) :
    let rP := runPerceus body n st0
    let rF := runFip body n st0
    rP.outcome = rF.outcome ∧ rP.trace = rF.trace ∧
    (rP.outcome = .ok →
      rP.finalSt.heap = rF.finalSt.heap ∧
      rP.finalSt.xAddr = rF.finalSt.xAddr ∧
      rP.finalSt.nextAddr = rF.finalSt.nextAddr) := by
  rcases init_simRel_of_check body st0 hwf hchk with ⟨hv, _, hL0⟩
  rcases runLoopAux_perceus_lockstep body hv n st0 st0 hL0 with
    ⟨stP, stF, hP, hF, hL⟩ | ⟨e, stP, stF, hP, hF, hTr⟩
  · dsimp only [runPerceus, runFip, toExecResult]; rw [hP, hF]; dsimp only
    exact ⟨rfl, congrArg List.reverse hL.traceEq, fun _ => ⟨hL.heapEq, hL.xAddrEq, hL.nextAddrEq⟩⟩
  · dsimp only [runPerceus, runFip, toExecResult]; rw [hP, hF]; dsimp only
    exact ⟨rfl, congrArg List.reverse hTr, fun h => by cases h⟩

/-! ## Section 7: Positive Witness & 4 Fail-Closed Negative-Control Counterexamples -/

def mkInitState (xPayload : List Val) (xRc : Nat) (extPayload : Option (List Val)) (aliasX : Bool) : State :=
  match extPayload with
  | none =>
      { heap := fun a => if a = 0 then some { payload := xPayload, rc := xRc, alive := true } else none
        nextAddr := 1, xAddr := 0, xNextAddr := none
        extRoots := if aliasX then [0] else [], revTrace := [], stats := Stats.zero }
  | some ep =>
      { heap := fun a =>
          if a = 0 then some { payload := ep, rc := 1, alive := true }
          else if a = 1 then some { payload := xPayload, rc := xRc, alive := true }
          else none
        nextAddr := 2, xAddr := 1, xNextAddr := none
        extRoots := if aliasX then [0, 1] else [0], revTrace := [], stats := Stats.zero }

/-- Positive Witness: 3-iteration retention-window loop verified with zero allocs & zero RC checks. -/
theorem positive_witness_multi_iter_equiv :
    let st0 := mkInitState [10, 20] 1 (some [99]) false
    let body : List Op := [.readOld 0, .readExt 0 0, .genWrite (.addConst 5), .readNew 0]
    checkRetentionLoop body st0 = true ∧
    (runCopy body 3 st0).outcome = .ok ∧ (runFip body 3 st0).outcome = .ok ∧ (runPerceus body 3 st0).outcome = .ok ∧
    (runCopy body 3 st0).trace = [10, 99, 15, 15, 99, 20, 20, 99, 25] ∧
    (runFip body 3 st0).trace = (runCopy body 3 st0).trace ∧
    (runPerceus body 3 st0).trace = (runCopy body 3 st0).trace ∧
    (runFip body 3 st0).finalSt.stats = { freshAllocs := 0, deallocs := 0, rcChecks := 0, rcOps := 0, inPlaceWrites := 3 } ∧
    (runCopy body 3 st0).finalSt.stats = { freshAllocs := 3, deallocs := 3, rcChecks := 3, rcOps := 3, inPlaceWrites := 0 } ∧
    (runPerceus body 3 st0).finalSt.stats = { freshAllocs := 0, deallocs := 0, rcChecks := 3, rcOps := 0, inPlaceWrites := 3 } := by
  decide

/-- Negative Control 1 (Aliased Entry / `rc > 1`): External root aliases `xAddr`; in-place write corrupts external view. -/
theorem neg_control_1_aliased_rc_gt_1_diverges :
    let st0 := mkInitState [10] 2 none true
    let body : List Op := [.readOld 0, .genWrite (.addConst 10), .readExt 0 0]
    checkRetentionLoop body st0 = false ∧
    (runCopy body 1 st0).trace = [10, 10] ∧ (runFip body 1 st0).trace = [10, 20] ∧
    (runCopy body 1 st0).trace ≠ (runFip body 1 st0).trace := by
  decide

/-- Negative Control 2 (Post-Write Read of Old `x`): Violating retention-window ordering causes divergence. -/
theorem neg_control_2_post_write_read_old_diverges :
    let st0 := mkInitState [10] 1 none false
    let body : List Op := [.genWrite (.addConst 10), .readOld 0]
    checkRetentionLoop body st0 = false ∧
    (runCopy body 1 st0).trace = [10] ∧ (runFip body 1 st0).trace = [20] ∧
    (runCopy body 1 st0).trace ≠ (runFip body 1 st0).trace := by
  decide

/-- Negative Control 3 (Double Write in Same Window): Diverges semantically AND leaks intermediate allocation in `runCopy`. -/
theorem neg_control_3_double_write_diverges_and_leaks :
    let st0 := mkInitState [10] 1 none false
    let body : List Op := [.genWrite (.addConst 1), .genWrite (.scaleAdd 2 0), .readNew 0]
    checkRetentionLoop body st0 = false ∧
    (runCopy body 1 st0).trace = [20] ∧ (runFip body 1 st0).trace = [22] ∧
    (runCopy body 1 st0).trace ≠ (runFip body 1 st0).trace ∧
    ¬ LeakFree (runCopy body 1 st0).finalSt := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro hlf
  rcases hlf 1 (by decide) (by decide) with h1 | h2 | h3
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h3 (by decide)

/-- Negative Control 4 (In-Loop Escape of `x`): Escaping `x` in iteration 0 causes iteration 1 in-place write to corrupt escaped alias. -/
theorem neg_control_4_in_loop_escape_diverges :
    let st0 := mkInitState [10] 1 none false
    let body : List Op := [.escapeX, .genWrite (.addConst 5), .readExt 0 0]
    checkRetentionLoop body st0 = false ∧
    (runCopy body 2 st0).trace = [10, 10] ∧ (runFip body 2 st0).trace = [15, 20] ∧
    (runCopy body 2 st0).trace ≠ (runFip body 2 st0).trace := by
  decide

end ZedVerify.BeyondPerceusLoopFipZeroCopyInPlaceSound
