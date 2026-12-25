/-
  Stage1S9NamedDefaultUfcsRangeSound.lean — Zero-trust Lean 4.36.0 soundness proof
  for CLAUDE_AUDIT S9 remaining call forms in `zed/selfhost/stage1_driver/`:
  named-argument slot mapping via `plan_static_call_arg_slots` / `plan_call_arg_slots`,
  default-expression interval joining for omitted parameters, UFCS method calls
  (`recv.f(args)`), and recursive/const calls in static range inference.

  Models and proves:
  1. Interval lattice (`Interval`, `OptInterval`), join algebra, and fail-closed
     `int[lo..=hi]` containment (`OptInterval.inRange`): unproven/opaque intervals
     (`none`) can never bypass a bounded `int[lo..=hi]` parameter.
  2. Exact formalization of `call_arg_reorder.zed` (`plan_call_arg_slots`,
     `plan_method_call_arg_slots`, `reorder_arg_words`, `arg_to_param_index`)
     and `static_ext.zed` (`plan_static_call_arg_slots`, `resolve_call_arg_param_slot`):
     proves slot/argument length invariants, bounds, exact `slotFromArg` ↔ `argToSlot`
     bijection, injectivity (no duplicate slot overwrite), label-to-parameter fidelity,
     omitted-slot default requirement, fail-closed rejection of positional-after-named
     and duplicate arguments, and exact agreement between `plan_static_call_arg_slots`
     and `plan_call_arg_slots`.
  3. Default-expression interval joining and call-site range checking:
     proves that checking every explicitly supplied argument against its mapped
     formal parameter slot AND checking/joining default-expression intervals for
     omitted parameters guarantees every concrete runtime parameter value satisfies
     its `int[lo..=hi]` bound. Includes concrete bypass counterexamples for naive
     positional-only and explicit-args-only checkers.
  4. UFCS method calls (`recv.f(args)`):
     proves that `planMethodCallArgSlots` binds the receiver strictly to formal
     parameter slot `0`, rejects explicit named attempts to duplicate slot `0`,
     and makes `checkUfcsCallRanges` semantically equivalent to desugared
     `f(recv, args)` so no out-of-range receiver or method argument can bypass
     `int[lo..=hi]` bounds.
  5. Recursive and const calls in static range inference:
     models a call-graph expression language supporting direct calls, UFCS calls,
     self/mutual recursion, and compile-time const calls, proving abstract interval
     soundness, induction over arbitrary recursion depth, const-call interval
     soundness, and the master S9 no-range-bypass theorem across all call forms.

  Standalone zero-trust Lean 4.36.0 proof (zero imports, zero sorry/admit/axiom/unsafe/
  opaque/partial/noncomputable/native_decide/implemented_by/extern/run_elab/run_meta/elab/
  initialize/#eval).
-/

namespace ZedVerify.Stage1S9NamedDefaultUfcsRangeSound

/-! ============================================================================
    PART 1: INTERVAL LATTICE AND `int[lo..=hi]` RANGE BOUNDS
    ============================================================================ -/

/-- Closed integer interval `[lo, hi]`. -/
structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq

/-- Well-formedness predicate for a non-empty closed interval: `lo ≤ hi`. -/
def Interval.wf (iv : Interval) : Prop :=
  iv.lo ≤ iv.hi

/-- Concrete integer membership in `[iv.lo, iv.hi]`. -/
def Interval.contains (iv : Interval) (x : Int) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Interval inclusion: `[a.lo, a.hi] ⊆ [b.lo, b.hi]`. -/
def Interval.subset (a b : Interval) : Prop :=
  b.lo ≤ a.lo ∧ a.hi ≤ b.hi

/-- Least upper bound (join) of two intervals: `[min a.lo b.lo, max a.hi b.hi]`. -/
def Interval.join (a b : Interval) : Interval :=
  { lo := min a.lo b.lo, hi := max a.hi b.hi }

/-- Interval addition `[a.lo + b.lo, a.hi + b.hi]`. -/
def Interval.add (a b : Interval) : Interval :=
  { lo := a.lo + b.lo, hi := a.hi + b.hi }

/-- Interval subtraction `[a.lo - b.hi, a.hi - b.lo]`. -/
def Interval.sub (a b : Interval) : Interval :=
  { lo := a.lo - b.hi, hi := a.hi - b.lo }

/-- Decidable check whether `[iv.lo, iv.hi] ⊆ [bound.lo, bound.hi]`. -/
def Interval.inRange (iv bound : Interval) : Bool :=
  decide (bound.lo ≤ iv.lo) && decide (iv.hi ≤ bound.hi)

/-- Optional static interval: `some iv` is a proven bound, `none` is unknown (`⊤`). -/
abbrev OptInterval := Option Interval

/-- Concrete membership for an optional interval (`none` admits all integers). -/
def OptInterval.contains : OptInterval → Int → Prop
  | none, _ => True
  | some iv, x => iv.contains x

/-- Join on `OptInterval`: if either operand is unknown (`none`), the join is `none`. -/
def OptInterval.join : OptInterval → OptInterval → OptInterval
  | some a, some b => some (a.join b)
  | _, _ => none

/-- Fail-closed range check: `none` (unproven/opaque) ALWAYS returns `false` for a bounded target. -/
def OptInterval.inRange : OptInterval → Interval → Bool
  | none, _ => false
  | some iv, bound => iv.inRange bound

/-- Checks whether an optional interval satisfies an optional parameter range bound.
    Unbounded parameters (`bound = none`) accept any interval; bounded parameters
    (`bound = some b`) require `oi.inRange b = true` (fail-closed). -/
def OptInterval.satisfiesBound (oi : OptInterval) : Option Interval → Bool
  | none => true
  | some b => oi.inRange b

/-- Concrete value satisfaction of an optional `int[lo..=hi]` bound. -/
def valSatisfiesBound (x : Int) : Option Interval → Prop
  | none => True
  | some b => b.contains x

/-- Singleton interval `[n, n]`. -/
def Interval.singleton (n : Int) : Interval :=
  { lo := n, hi := n }

theorem interval_singleton_wf (n : Int) : (Interval.singleton n).wf := by
  simp only [Interval.wf, Interval.singleton]
  omega

theorem interval_singleton_contains (n : Int) : (Interval.singleton n).contains n := by
  simp only [Interval.contains, Interval.singleton]
  omega

theorem interval_join_wf {a b : Interval} (ha : a.wf) (hb : b.wf) :
    (a.join b).wf := by
  simp only [Interval.wf, Interval.join] at *
  omega

theorem interval_join_contains_left {a b : Interval} {x : Int} (h : a.contains x) :
    (a.join b).contains x := by
  simp only [Interval.contains, Interval.join] at *
  omega

theorem interval_join_contains_right {a b : Interval} {x : Int} (h : b.contains x) :
    (a.join b).contains x := by
  simp only [Interval.contains, Interval.join] at *
  omega

theorem interval_join_subset_iff (a b t : Interval) :
    (a.join b).subset t ↔ a.subset t ∧ b.subset t := by
  simp only [Interval.subset, Interval.join]
  constructor
  · intro h
    omega
  · intro ⟨ha, hb⟩
    omega

theorem interval_inRange_iff_subset (iv bound : Interval) :
    iv.inRange bound = true ↔ iv.subset bound := by
  unfold Interval.inRange Interval.subset
  simp [Bool.and_eq_true, decide_eq_true_eq]

theorem interval_inRange_sound {iv bound : Interval} {x : Int}
    (hRange : iv.inRange bound = true) (hMem : iv.contains x) :
    bound.contains x := by
  have hSub := (interval_inRange_iff_subset iv bound).mp hRange
  unfold Interval.subset Interval.contains at *
  omega

theorem optInterval_inRange_fail_closed (bound : Interval) :
    OptInterval.inRange none bound = false := rfl

theorem optInterval_inRange_sound {oi : OptInterval} {bound : Interval} {x : Int}
    (hRange : oi.inRange bound = true) (hMem : oi.contains x) :
    bound.contains x := by
  cases oi with
  | none =>
    simp [OptInterval.inRange] at hRange
  | some iv =>
    exact interval_inRange_sound hRange hMem

theorem optInterval_satisfiesBound_sound {oi : OptInterval} {bound : Option Interval} {x : Int}
    (hSat : oi.satisfiesBound bound = true) (hMem : oi.contains x) :
    valSatisfiesBound x bound := by
  cases bound with
  | none => trivial
  | some b => exact optInterval_inRange_sound hSat hMem

theorem optInterval_join_contains_left {a b : OptInterval} {x : Int}
    (h : a.contains x) : (a.join b).contains x := by
  cases a with
  | none => simp [OptInterval.join, OptInterval.contains]
  | some ivA =>
    cases b with
    | none => simp [OptInterval.join, OptInterval.contains]
    | some ivB => exact interval_join_contains_left h

theorem optInterval_join_contains_right {a b : OptInterval} {x : Int}
    (h : b.contains x) : (a.join b).contains x := by
  cases a with
  | none => simp [OptInterval.join, OptInterval.contains]
  | some ivA =>
    cases b with
    | none => simp [OptInterval.join, OptInterval.contains]
    | some ivB => exact interval_join_contains_right h

theorem interval_add_sound {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    (a.add b).contains (x + y) := by
  simp only [Interval.contains, Interval.add] at *
  omega

theorem interval_sub_sound {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    (a.sub b).contains (x - y) := by
  simp only [Interval.contains, Interval.sub] at *
  omega

/-! ============================================================================
    PART 2: `plan_call_arg_slots` AND `plan_static_call_arg_slots`
    ============================================================================ -/

/-- Written call-site argument label: positional (`""`) or named/punned (`lbl`). -/
inductive ArgLabel where
  | pos
  | named (lbl : String)
  deriving DecidableEq

/-- Fail-closed slot-planning errors matching `call_arg_reorder.zed`. -/
inductive PlanError where
  | posAfterNamed
  | arity
  | unknownArg (lbl : String)
  | dupArg (lbl : String)
  | missingArg (name : String)
  deriving DecidableEq

/-- Validated call-argument permutation and default-fill plan (`ArgMapPlan`). -/
structure ArgMapPlan where
  /-- Length `nparams`: `some i` = bound by written arg `i`; `none` = omitted/defaulted. -/
  slotFromArg : List (Option Nat)
  /-- Length `argc`: formal parameter index `p` bound by written arg `i`. -/
  argToSlot : List Nat
  /-- `true` iff any written arg `i` targets formal slot `p ≠ i`. -/
  needsReorder : Bool
  /-- Number of omitted formal slots (`slotFromArg[p] = none`). -/
  defaultCount : Nat
  deriving DecidableEq

/-- Finds the first formal parameter index matching `lbl`, rejecting `""` and `"_"`. -/
def findParamIndexAux : List String → String → Nat → Option Nat
  | [], _, _ => none
  | nm :: rest, lbl, idx =>
    if nm == lbl then some idx else findParamIndexAux rest lbl (idx + 1)

def findParamIndex (paramNames : List String) (lbl : String) : Option Nat :=
  if lbl == "" || lbl == "_" then none else findParamIndexAux paramNames lbl 0

/-- Validates that every unbound formal parameter slot has `hasDefault[p] = true`,
    returning the count of defaulted slots or `.error (.missingArg name)`. -/
def validateMissingSlotsAux :
    List String → List Bool → List (Option Nat) → Nat → Except PlanError Nat
  | [], _, _, acc => .ok acc
  | nm :: nms, defs, slots, acc =>
    let hasDef := defs.headD false
    let slot := slots.headD none
    match slot with
    | some _ => validateMissingSlotsAux nms defs.tail slots.tail acc
    | none =>
      if hasDef then
        validateMissingSlotsAux nms defs.tail slots.tail (acc + 1)
      else
        .error (.missingArg nm)

def validateMissingSlots (paramNames : List String) (hasDefault : List Bool)
    (slots : List (Option Nat)) : Except PlanError Nat :=
  validateMissingSlotsAux paramNames hasDefault slots 0

/-- Intermediate state of `planCallArgSlotsAux` (written-order scan of `argLabels`). -/
structure PlanScanState where
  slots : List (Option Nat)
  argMap : List Nat
  nextPos : Nat
  seenNamed : Bool
  needsReorder : Bool
  deriving DecidableEq

/-- Scans written call-site argument labels `idx, idx+1, ...`, updating `PlanScanState`
    or failing closed on `posAfterNamed`, `arity`, `unknownArg`, or `dupArg`. -/
def planCallArgSlotsAux (paramNames : List String) :
    List ArgLabel → Nat → PlanScanState → Except PlanError PlanScanState
  | [], _, st => .ok st
  | lbl :: rest, idx, st =>
    match lbl with
    | .pos =>
      if st.seenNamed then
        .error .posAfterNamed
      else if st.nextPos ≥ paramNames.length then
        .error .arity
      else
        let p := st.nextPos
        let slots' := st.slots.set p (some idx)
        let argMap' := st.argMap ++ [p]
        let reorder' := st.needsReorder || (p != idx)
        planCallArgSlotsAux paramNames rest (idx + 1)
          { slots := slots'
            argMap := argMap'
            nextPos := p + 1
            seenNamed := st.seenNamed
            needsReorder := reorder' }
    | .named name =>
      match findParamIndex paramNames name with
      | none => .error (.unknownArg name)
      | some p =>
        match st.slots[p]? with
        | some (some _) => .error (.dupArg name)
        | _ =>
          let slots' := st.slots.set p (some idx)
          let argMap' := st.argMap ++ [p]
          let reorder' := st.needsReorder || (p != idx)
          planCallArgSlotsAux paramNames rest (idx + 1)
            { slots := slots'
              argMap := argMap'
              nextPos := st.nextPos
              seenNamed := true
              needsReorder := reorder' }

/-- Full `plan_call_arg_slots` (`call_arg_reorder.zed` lines 91–144). -/
def planCallArgSlots (paramNames : List String) (hasDefault : List Bool)
    (argLabels : List ArgLabel) : Except PlanError ArgMapPlan :=
  let initSt : PlanScanState :=
    { slots := List.replicate paramNames.length none
      argMap := []
      nextPos := 0
      seenNamed := false
      needsReorder := false }
  match planCallArgSlotsAux paramNames argLabels 0 initSt with
  | .error e => .error e
  | .ok st =>
    match validateMissingSlots paramNames hasDefault st.slots with
    | .error e => .error e
    | .ok defCnt =>
      .ok { slotFromArg := st.slots
            argToSlot := st.argMap
            needsReorder := st.needsReorder
            defaultCount := defCnt }

/-- `plan_static_call_arg_slots` (`static_ext.zed` lines 51–58):
    plans formal parameter slot bindings for static facet/range checks by passing
    `defs = List.replicate paramNames.length true` to `plan_call_arg_slots`. -/
def planStaticCallArgSlots (paramNames : List String)
    (argLabels : List ArgLabel) : Except PlanError ArgMapPlan :=
  planCallArgSlots paramNames (List.replicate paramNames.length true) argLabels

/-- `resolve_call_arg_param_slot` (`static_ext.zed` lines 62–70):
    maps written argument index `argIdx` to its true formal parameter slot. -/
def resolveCallArgParamSlot (paramNames : List String)
    (argLabels : List ArgLabel) (argIdx : Nat) : Option Nat :=
  match planStaticCallArgSlots paramNames argLabels with
  | .error _ => none
  | .ok plan => plan.argToSlot[argIdx]?

/-- `plan_method_call_arg_slots` (`call_arg_reorder.zed` lines 156–167):
    prepends implicit positional receiver (`ArgLabel.pos`) at index `0`. -/
def planMethodCallArgSlots (paramNames : List String) (hasDefault : List Bool)
    (explicitLabels : List ArgLabel) : Except PlanError ArgMapPlan :=
  planCallArgSlots paramNames hasDefault (.pos :: explicitLabels)

/-! ### Helper Lemmas for `findParamIndex` and `PlanScanState` Invariants -/

private theorem list_lt_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {v : α}
    (h : xs[i]? = some v) : i < xs.length :=
  match Nat.lt_or_ge i xs.length with
  | .inl hLt => hLt
  | .inr hGe => by rw [List.getElem?_eq_none hGe] at h; cases h

private theorem list_getElem?_set_eq {α : Type} (xs : List α) (p : Nat) (v : α)
    (hp : p < xs.length) : (xs.set p v)[p]? = some v := by
  simp [hp]

private theorem list_getElem?_set_ne {α : Type} (xs : List α) (p q : Nat) (v : α)
    (hne : q ≠ p) : (xs.set p v)[q]? = xs[q]? := by
  simp [Ne.symm hne]

private theorem list_getElem?_append_last {α : Type} (xs : List α) (v : α) :
    (xs ++ [v])[xs.length]? = some v := by
  simp

private theorem list_getElem?_append_lt {α : Type} (xs : List α) (v : α) {i : Nat}
    (hi : i < xs.length) : (xs ++ [v])[i]? = xs[i]? := by
  rw [List.getElem?_append_left hi]

theorem findParamIndexAux_bounds {names : List String} {lbl : String} {off p : Nat}
    (h : findParamIndexAux names lbl off = some p) :
    off ≤ p ∧ p < off + names.length ∧ names[p - off]? = some lbl := by
  induction names generalizing off with
  | nil => simp [findParamIndexAux] at h
  | cons nm rest ih =>
    simp only [findParamIndexAux] at h
    split at h
    · rename_i hEq
      have hp : p = off := by injection h with h1; exact h1.symm
      subst hp
      have hNm : nm = lbl := eq_of_beq hEq
      refine ⟨Nat.le_refl _, by simp, ?_⟩
      simp [hNm]
    · have ⟨hGe, hLt, hGet⟩ := ih h
      refine ⟨by omega, by simp; omega, ?_⟩
      have hPos : p - off = (p - (off + 1)) + 1 := by omega
      rw [hPos]
      simpa using hGet

theorem findParamIndex_lt_length {names : List String} {lbl : String} {p : Nat}
    (h : findParamIndex names lbl = some p) : p < names.length := by
  unfold findParamIndex at h
  split at h
  · cases h
  · have ⟨_, hLt, _⟩ := findParamIndexAux_bounds h
    omega

theorem findParamIndex_getElem? {names : List String} {lbl : String} {p : Nat}
    (h : findParamIndex names lbl = some p) : names[p]? = some lbl := by
  unfold findParamIndex at h
  split at h
  · cases h
  · have ⟨_, _, hGet⟩ := findParamIndexAux_bounds h
    simpa using hGet

/-- Loop invariant for `planCallArgSlotsAux` after processing the prefix of length `idx`
    of `allLabels`. -/
structure ScanInv (paramNames : List String) (allLabels : List ArgLabel)
    (idx : Nat) (st : PlanScanState) : Prop where
  slotsLen : st.slots.length = paramNames.length
  argMapLen : st.argMap.length = idx
  nextPosLe : st.nextPos ≤ idx
  nextPosBound : st.nextPos ≤ paramNames.length
  posPrefix : st.seenNamed = false →
    (∀ (p : Nat), p < st.nextPos → st.slots[p]? = some (some p)) ∧
    (∀ (p : Nat), st.nextPos ≤ p → p < paramNames.length → st.slots[p]? = some none) ∧
    st.nextPos = idx
  argMapInBounds : ∀ (i p : Nat), st.argMap[i]? = some p → p < paramNames.length
  slotToArg : ∀ (p i : Nat), st.slots[p]? = some (some i) → i < idx ∧ st.argMap[i]? = some p
  argToSlot : ∀ (i p : Nat), st.argMap[i]? = some p → st.slots[p]? = some (some i)
  namedMatch : ∀ (i : Nat) (lbl : String) (p : Nat), i < idx →
    allLabels[i]? = some (.named lbl) →
    st.argMap[i]? = some p → paramNames[p]? = some lbl

theorem scanInv_init (paramNames : List String) (allLabels : List ArgLabel) :
    ScanInv paramNames allLabels 0
      { slots := List.replicate paramNames.length none
        argMap := []
        nextPos := 0
        seenNamed := false
        needsReorder := false } where
  slotsLen := by simp
  argMapLen := by simp
  nextPosLe := by dsimp only; omega
  nextPosBound := by dsimp only; omega
  posPrefix := by
    intro _
    refine ⟨?_, ?_, rfl⟩
    · intro p hp; dsimp only at hp; omega
    · intro p _ hLt
      simp [hLt]
  argMapInBounds := by intro i p h; simp at h
  slotToArg := by
    intro p i h
    rw [List.getElem?_replicate] at h
    split at h <;> cases h
  argToSlot := by intro i p h; simp at h
  namedMatch := by intro i _ _ hi; omega

theorem planCallArgSlotsAux_preserves_inv
    (paramNames : List String) (allLabels : List ArgLabel) :
    ∀ (rem : List ArgLabel) (idx : Nat) (st st' : PlanScanState),
      (∀ k, k < rem.length → allLabels[idx + k]? = rem[k]?) →
      ScanInv paramNames allLabels idx st →
      planCallArgSlotsAux paramNames rem idx st = .ok st' →
      ScanInv paramNames allLabels (idx + rem.length) st' := by
  intro rem
  induction rem with
  | nil =>
    intro idx st st' _ hInv hOk
    simp only [planCallArgSlotsAux] at hOk
    injection hOk with hEq
    subst hEq
    simpa using hInv
  | cons lbl rest ih =>
    intro idx st st' hAlign hInv hOk
    have hHead : allLabels[idx]? = some lbl := by
      have h0 := hAlign 0 (by simp)
      simpa using h0
    have hRestAlign : ∀ k, k < rest.length → allLabels[(idx + 1) + k]? = rest[k]? := by
      intro k hk
      have h1 := hAlign (k + 1) (by simp; omega)
      have hIdx : idx + (k + 1) = (idx + 1) + k := by omega
      rw [← hIdx]
      simpa using h1
    simp only [planCallArgSlotsAux] at hOk
    cases lbl with
    | pos =>
      cases hSeen : st.seenNamed with
      | true => simp [hSeen] at hOk
      | false =>
        simp only [hSeen, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hGe : st.nextPos ≥ paramNames.length
        · simp [hGe] at hOk
        · simp only [hGe, ↓reduceIte] at hOk
          have hNextLt : st.nextPos < paramNames.length := by omega
          have ⟨hPrefBound, hPrefNone, hNextEqIdx⟩ := hInv.posPrefix hSeen
          have hSlotLen : st.nextPos < st.slots.length := by rw [hInv.slotsLen]; exact hNextLt
          have hStepInv : ScanInv paramNames allLabels (idx + 1)
              { slots := st.slots.set st.nextPos (some idx)
                argMap := st.argMap ++ [st.nextPos]
                nextPos := st.nextPos + 1
                seenNamed := false
                needsReorder := st.needsReorder || (st.nextPos != idx) } := by
            refine
              { slotsLen := by simp [hInv.slotsLen]
                argMapLen := by simp [hInv.argMapLen]
                nextPosLe := by dsimp only; omega
                nextPosBound := by dsimp only; omega
                posPrefix := ?_
                argMapInBounds := ?_
                slotToArg := ?_
                argToSlot := ?_
                namedMatch := ?_ }
            · intro _
              refine ⟨?_, ?_, by dsimp only; omega⟩
              · intro q hq
                dsimp only at hq
                by_cases hqEq : q = st.nextPos
                · subst hqEq
                  rw [list_getElem?_set_eq _ _ _ hSlotLen, hNextEqIdx]
                · rw [list_getElem?_set_ne _ _ _ _ hqEq]
                  exact hPrefBound q (by omega)
              · intro q hqGe hqLt
                dsimp only at hqGe
                have hqNe : q ≠ st.nextPos := by omega
                rw [list_getElem?_set_ne _ _ _ _ hqNe]
                exact hPrefNone q (by omega) hqLt
            · intro i q hGet
              by_cases hi : i < st.argMap.length
              · rw [list_getElem?_append_lt _ _ hi] at hGet
                exact hInv.argMapInBounds i q hGet
              · have hLt := list_lt_of_getElem?_some hGet
                simp at hLt
                have hiEq : i = st.argMap.length := by omega
                subst hiEq
                rw [list_getElem?_append_last] at hGet
                injection hGet with hEq
                subst hEq
                exact hNextLt
            · intro q i hGet
              by_cases hqEq : q = st.nextPos
              · subst hqEq
                rw [list_getElem?_set_eq _ _ _ hSlotLen] at hGet
                injection hGet with h1
                injection h1 with hiEq
                subst hiEq
                refine ⟨by omega, ?_⟩
                rw [← hInv.argMapLen, list_getElem?_append_last]
              · rw [list_getElem?_set_ne _ _ _ _ hqEq] at hGet
                have ⟨hiLt, hMap⟩ := hInv.slotToArg q i hGet
                refine ⟨by omega, ?_⟩
                rw [list_getElem?_append_lt _ _ (by rw [hInv.argMapLen]; exact hiLt)]
                exact hMap
            · intro i q hGet
              by_cases hi : i < st.argMap.length
              · rw [list_getElem?_append_lt _ _ hi] at hGet
                have hSlotOld := hInv.argToSlot i q hGet
                have hqNe : q ≠ st.nextPos := by
                  intro hEq
                  subst hEq
                  have hNone := hPrefNone st.nextPos (Nat.le_refl _) hNextLt
                  rw [hNone] at hSlotOld
                  cases hSlotOld
                rw [list_getElem?_set_ne _ _ _ _ hqNe]
                exact hSlotOld
              · have hLt := list_lt_of_getElem?_some hGet
                simp at hLt
                have hiEq : i = st.argMap.length := by omega
                subst hiEq
                rw [list_getElem?_append_last] at hGet
                injection hGet with hqEq
                subst hqEq
                rw [list_getElem?_set_eq _ _ _ hSlotLen, hInv.argMapLen]
            · intro i nm q hi hLbl hMap
              by_cases hiLt : i < idx
              · rw [list_getElem?_append_lt _ _ (by rw [hInv.argMapLen]; exact hiLt)] at hMap
                exact hInv.namedMatch i nm q hiLt hLbl hMap
              · have hiEq : i = idx := by omega
                subst hiEq
                rw [hHead] at hLbl
                cases hLbl
          have hRes := ih (idx + 1) _ st' hRestAlign hStepInv hOk
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRes
    | named name =>
      cases hFind : findParamIndex paramNames name with
      | none =>
        simp [hFind] at hOk
      | some p =>
        simp only [hFind] at hOk
        have hpLt : p < paramNames.length := findParamIndex_lt_length hFind
        have hpName : paramNames[p]? = some name := findParamIndex_getElem? hFind
        have hpSlotLen : p < st.slots.length := by rw [hInv.slotsLen]; exact hpLt
        cases hCur : st.slots[p]? with
        | none =>
          have hContr := List.getElem?_eq_none_iff.mp hCur
          omega
        | some optI =>
          cases optI with
          | some _ =>
            simp [hCur] at hOk
          | none =>
            simp only [hCur] at hOk
            have hStepInv : ScanInv paramNames allLabels (idx + 1)
                { slots := st.slots.set p (some idx)
                  argMap := st.argMap ++ [p]
                  nextPos := st.nextPos
                  seenNamed := true
                  needsReorder := st.needsReorder || (p != idx) } := by
              refine
                { slotsLen := by simp [hInv.slotsLen]
                  argMapLen := by simp [hInv.argMapLen]
                  nextPosLe := by dsimp only; have := hInv.nextPosLe; omega
                  nextPosBound := hInv.nextPosBound
                  posPrefix := by intro h; cases h
                  argMapInBounds := ?_
                  slotToArg := ?_
                  argToSlot := ?_
                  namedMatch := ?_ }
              · intro i q hGet
                by_cases hi : i < st.argMap.length
                · rw [list_getElem?_append_lt _ _ hi] at hGet
                  exact hInv.argMapInBounds i q hGet
                · have hLt := list_lt_of_getElem?_some hGet
                  simp at hLt
                  have hiEq : i = st.argMap.length := by omega
                  subst hiEq
                  rw [list_getElem?_append_last] at hGet
                  injection hGet with hEq
                  subst hEq
                  exact hpLt
              · intro q i hGet
                by_cases hqEq : q = p
                · subst hqEq
                  rw [list_getElem?_set_eq _ _ _ hpSlotLen] at hGet
                  injection hGet with h1
                  injection h1 with hiEq
                  subst hiEq
                  refine ⟨by omega, ?_⟩
                  rw [← hInv.argMapLen, list_getElem?_append_last]
                · rw [list_getElem?_set_ne _ _ _ _ hqEq] at hGet
                  have ⟨hiLt, hMap⟩ := hInv.slotToArg q i hGet
                  refine ⟨by omega, ?_⟩
                  rw [list_getElem?_append_lt _ _ (by rw [hInv.argMapLen]; exact hiLt)]
                  exact hMap
              · intro i q hGet
                by_cases hi : i < st.argMap.length
                · rw [list_getElem?_append_lt _ _ hi] at hGet
                  have hSlotOld := hInv.argToSlot i q hGet
                  have hqNe : q ≠ p := by
                    intro hEq
                    subst hEq
                    rw [hCur] at hSlotOld
                    cases hSlotOld
                  rw [list_getElem?_set_ne _ _ _ _ hqNe]
                  exact hSlotOld
                · have hLt := list_lt_of_getElem?_some hGet
                  simp at hLt
                  have hiEq : i = st.argMap.length := by omega
                  subst hiEq
                  rw [list_getElem?_append_last] at hGet
                  injection hGet with hqEq
                  subst hqEq
                  rw [list_getElem?_set_eq _ _ _ hpSlotLen, hInv.argMapLen]
              · intro i nm q hi hLbl hMap
                by_cases hiLt : i < idx
                · rw [list_getElem?_append_lt _ _ (by rw [hInv.argMapLen]; exact hiLt)] at hMap
                  exact hInv.namedMatch i nm q hiLt hLbl hMap
                · have hiEq : i = idx := by omega
                  subst hiEq
                  rw [hHead] at hLbl
                  injection hLbl with hL1
                  injection hL1 with hNmEq
                  subst hNmEq
                  rw [← hInv.argMapLen, list_getElem?_append_last] at hMap
                  injection hMap with hqEq
                  subst hqEq
                  exact hpName
            have hRes := ih (idx + 1) _ st' hRestAlign hStepInv hOk
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRes

theorem planCallArgSlots_scanInv {paramNames : List String} {hasDefault : List Bool}
    {argLabels : List ArgLabel} {plan : ArgMapPlan}
    (hOk : planCallArgSlots paramNames hasDefault argLabels = .ok plan) :
    ∃ st, planCallArgSlotsAux paramNames argLabels 0
            { slots := List.replicate paramNames.length none
              argMap := []
              nextPos := 0
              seenNamed := false
              needsReorder := false } = .ok st ∧
          plan.slotFromArg = st.slots ∧
          plan.argToSlot = st.argMap ∧
          ScanInv paramNames argLabels argLabels.length st := by
  unfold planCallArgSlots at hOk
  dsimp only at hOk
  cases hAux : planCallArgSlotsAux paramNames argLabels 0
      { slots := List.replicate paramNames.length none
        argMap := []
        nextPos := 0
        seenNamed := false
        needsReorder := false } with
  | error e => simp [hAux] at hOk
  | ok st =>
    simp only [hAux] at hOk
    cases hVal : validateMissingSlots paramNames hasDefault st.slots with
    | error e => simp [hVal] at hOk
    | ok defCnt =>
      simp only [hVal] at hOk
      injection hOk with hPlan
      have hInv := planCallArgSlotsAux_preserves_inv paramNames argLabels argLabels 0 _ st
        (by intro k _; simp) (scanInv_init paramNames argLabels) hAux
      refine ⟨st, rfl, ?_, ?_, by simpa using hInv⟩
      · rw [← hPlan]
      · rw [← hPlan]

theorem planCallArgSlots_slotFromArg_length {paramNames : List String} {hasDefault : List Bool}
    {argLabels : List ArgLabel} {plan : ArgMapPlan}
    (hOk : planCallArgSlots paramNames hasDefault argLabels = .ok plan) :
    plan.slotFromArg.length = paramNames.length := by
  obtain ⟨st, _, hS, _, hInv⟩ := planCallArgSlots_scanInv hOk
  rw [hS, hInv.slotsLen]

theorem planCallArgSlots_argToSlot_length {paramNames : List String} {hasDefault : List Bool}
    {argLabels : List ArgLabel} {plan : ArgMapPlan}
    (hOk : planCallArgSlots paramNames hasDefault argLabels = .ok plan) :
    plan.argToSlot.length = argLabels.length := by
  obtain ⟨st, _, _, hA, hInv⟩ := planCallArgSlots_scanInv hOk
  rw [hA, hInv.argMapLen]

theorem planCallArgSlots_argToSlot_in_bounds {paramNames : List String} {hasDefault : List Bool}
    {argLabels : List ArgLabel} {plan : ArgMapPlan}
    (hOk : planCallArgSlots paramNames hasDefault argLabels = .ok plan)
    {i p : Nat} (hMap : plan.argToSlot[i]? = some p) :
    p < paramNames.length := by
  obtain ⟨st, _, _, hA, hInv⟩ := planCallArgSlots_scanInv hOk
  rw [hA] at hMap
  exact hInv.argMapInBounds i p hMap

/-- Exact inverse bijection between `slotFromArg` and `argToSlot`. -/
theorem planCallArgSlots_slot_arg_bijection {paramNames : List String} {hasDefault : List Bool}
    {argLabels : List ArgLabel} {plan : ArgMapPlan}
    (hOk : planCallArgSlots paramNames hasDefault argLabels = .ok plan)
    (p i : Nat) :
    plan.slotFromArg[p]? = some (some i) ↔
      (i < argLabels.length ∧ plan.argToSlot[i]? = some p) := by
  obtain ⟨st, _, hS, hA, hInv⟩ := planCallArgSlots_scanInv hOk
  rw [hS, hA]
  constructor
  · exact hInv.slotToArg p i
  · intro ⟨_, hMap⟩
    exact hInv.argToSlot i p hMap

/-- No two distinct written arguments can ever map to the same formal parameter slot. -/
theorem planCallArgSlots_argToSlot_injective {paramNames : List String} {hasDefault : List Bool}
    {argLabels : List ArgLabel} {plan : ArgMapPlan}
    (hOk : planCallArgSlots paramNames hasDefault argLabels = .ok plan)
    {i j p : Nat} (hi : plan.argToSlot[i]? = some p) (hj : plan.argToSlot[j]? = some p) :
    i = j := by
  have hLen := planCallArgSlots_argToSlot_length hOk
  have hiLt : i < argLabels.length := by rw [← hLen]; exact list_lt_of_getElem?_some hi
  have hjLt : j < argLabels.length := by rw [← hLen]; exact list_lt_of_getElem?_some hj
  have hSi := (planCallArgSlots_slot_arg_bijection hOk p i).mpr ⟨hiLt, hi⟩
  have hSj := (planCallArgSlots_slot_arg_bijection hOk p j).mpr ⟨hjLt, hj⟩
  rw [hSi] at hSj
  injection hSj with h1
  injection h1

/-- Every named argument maps to the exact formal parameter carrying that label. -/
theorem planCallArgSlots_named_matches_label {paramNames : List String} {hasDefault : List Bool}
    {argLabels : List ArgLabel} {plan : ArgMapPlan}
    (hOk : planCallArgSlots paramNames hasDefault argLabels = .ok plan)
    {i p : Nat} {lbl : String}
    (hLbl : argLabels[i]? = some (.named lbl))
    (hMap : plan.argToSlot[i]? = some p) :
    paramNames[p]? = some lbl := by
  obtain ⟨st, _, _, hA, hInv⟩ := planCallArgSlots_scanInv hOk
  rw [hA] at hMap
  have hiLt : i < argLabels.length := list_lt_of_getElem?_some hLbl
  exact hInv.namedMatch i lbl p hiLt hLbl hMap

/-- Helper: `validateMissingSlotsAux` succeeding implies every omitted slot has `hasDefault = true`. -/
theorem validateMissingSlotsAux_sound :
    ∀ (nms : List String) (defs : List Bool) (slots : List (Option Nat)) (acc cnt : Nat),
      validateMissingSlotsAux nms defs slots acc = .ok cnt →
      ∀ p, p < nms.length → slots[p]? = some none → defs[p]? = some true := by
  intro nms
  induction nms with
  | nil => intro _ _ _ _ _ p hp; simp at hp
  | cons nm rest ih =>
    intro defs slots acc cnt hOk p hp hSlot
    simp only [validateMissingSlotsAux] at hOk
    cases slots with
    | nil => simp at hSlot
    | cons s0 srest =>
      cases p with
      | zero =>
        simp at hSlot
        subst hSlot
        cases defs with
        | nil => simp [List.headD] at hOk
        | cons d0 drest =>
          cases d0 with
          | false => simp [List.headD] at hOk
          | true => rfl
      | succ p' =>
        simp only [List.getElem?_cons_succ] at hSlot
        cases s0 with
        | some _ =>
          simp only [List.headD] at hOk
          have hRec := ih defs.tail srest acc cnt hOk p' (by simp at hp; omega) hSlot
          cases defs with
          | nil => simp at hRec
          | cons d0 drest => simpa using hRec
        | none =>
          cases defs with
          | nil => simp [List.headD] at hOk
          | cons d0 drest =>
            cases d0 with
            | false => simp [List.headD] at hOk
            | true =>
              simp only [List.headD, ↓reduceIte, List.tail_cons] at hOk
              exact ih drest srest (acc + 1) cnt hOk p' (by simp at hp; omega) hSlot

/-- Every omitted parameter slot in a validated `ArgMapPlan` has `hasDefault[p] = true`. -/
theorem planCallArgSlots_missing_has_default {paramNames : List String} {hasDefault : List Bool}
    {argLabels : List ArgLabel} {plan : ArgMapPlan}
    (hOk : planCallArgSlots paramNames hasDefault argLabels = .ok plan)
    {p : Nat} (hp : p < paramNames.length) (hOmit : plan.slotFromArg[p]? = some none) :
    hasDefault[p]? = some true := by
  unfold planCallArgSlots at hOk
  dsimp only at hOk
  cases hAux : planCallArgSlotsAux paramNames argLabels 0
      { slots := List.replicate paramNames.length none
        argMap := []
        nextPos := 0
        seenNamed := false
        needsReorder := false } with
  | error e => simp [hAux] at hOk
  | ok st =>
    simp only [hAux] at hOk
    cases hVal : validateMissingSlots paramNames hasDefault st.slots with
    | error e => simp [hVal] at hOk
    | ok defCnt =>
      simp only [hVal] at hOk
      injection hOk with hPlan
      have hSlotsEq : plan.slotFromArg = st.slots := by rw [← hPlan]
      rw [hSlotsEq] at hOmit
      exact validateMissingSlotsAux_sound paramNames hasDefault st.slots 0 defCnt hVal p hp hOmit

/-- Helper: `validateMissingSlotsAux` always succeeds when every parameter is marked `true`. -/
theorem validateMissingSlotsAux_all_true :
    ∀ (nms : List String) (slots : List (Option Nat)) (acc : Nat),
      ∃ cnt, validateMissingSlotsAux nms (List.replicate nms.length true) slots acc = .ok cnt := by
  intro nms
  induction nms with
  | nil => intro slots acc; exact ⟨acc, rfl⟩
  | cons nm rest ih =>
    intro slots acc
    simp only [List.length_cons, List.replicate_succ, validateMissingSlotsAux, List.headD, List.tail]
    cases slots with
    | nil => exact ih [] (acc + 1)
    | cons s0 srest =>
      cases s0 with
      | some _ => exact ih srest acc
      | none => exact ih srest (acc + 1)

/-- Bridge theorem: whenever `planCallArgSlots` succeeds with real `hasDefault` flags,
    `planStaticCallArgSlots` (`static_ext.zed`) ALSO succeeds with identical
    `slotFromArg` and `argToSlot` mappings! -/
theorem planStaticCallArgSlots_agrees_with_planCallArgSlots
    {paramNames : List String} {hasDefault : List Bool}
    {argLabels : List ArgLabel} {plan : ArgMapPlan}
    (hOk : planCallArgSlots paramNames hasDefault argLabels = .ok plan) :
    ∃ plan', planStaticCallArgSlots paramNames argLabels = .ok plan' ∧
             plan'.slotFromArg = plan.slotFromArg ∧
             plan'.argToSlot = plan.argToSlot := by
  obtain ⟨st, hAux, hS, hA, _⟩ := planCallArgSlots_scanInv hOk
  unfold planStaticCallArgSlots planCallArgSlots
  dsimp only
  rw [hAux]
  obtain ⟨cnt, hVal⟩ := validateMissingSlotsAux_all_true paramNames st.slots 0
  dsimp only [validateMissingSlots]
  rw [hVal]
  exact ⟨_, rfl, hS.symm, hA.symm⟩

/-- `resolveCallArgParamSlot` agrees with `plan.argToSlot[i]?` for every valid call. -/
theorem resolveCallArgParamSlot_eq {paramNames : List String} {hasDefault : List Bool}
    {argLabels : List ArgLabel} {plan : ArgMapPlan}
    (hOk : planCallArgSlots paramNames hasDefault argLabels = .ok plan) (i : Nat) :
    resolveCallArgParamSlot paramNames argLabels i = plan.argToSlot[i]? := by
  obtain ⟨plan', hStatic, _, hA⟩ := planStaticCallArgSlots_agrees_with_planCallArgSlots hOk
  unfold resolveCallArgParamSlot
  rw [hStatic]
  simp only [hA]

/-- Fail-closed rejection: once `seenNamed = true`, any subsequent `.pos` returns `.error .posAfterNamed`. -/
theorem planCallArgSlotsAux_rejects_pos_after_named
    (paramNames : List String) (rest : List ArgLabel) (idx : Nat) (st : PlanScanState)
    (hSeen : st.seenNamed = true) :
    planCallArgSlotsAux paramNames (.pos :: rest) idx st = .error .posAfterNamed := by
  simp [planCallArgSlotsAux, hSeen]

/-! ============================================================================
    PART 3: DEFAULT-EXPRESSION INTERVAL JOINING & CALL-SITE RANGE SOUNDNESS
    ============================================================================ -/

/-- Formal parameter specification for static range inference. -/
structure ParamSpec where
  /-- Formal parameter identifier. -/
  name : String
  /-- Optional `int[lo..=hi]` range bound (`none` = unbounded `int`). -/
  bound : Option Interval
  /-- `none` = required parameter; `some dIv` = defaulted parameter with static interval `dIv`. -/
  defaultIv : Option OptInterval
  deriving DecidableEq

/-- Extracts parameter names from a `ParamSpec` list. -/
def paramNamesOf (params : List ParamSpec) : List String :=
  params.map (·.name)

/-- Extracts per-parameter default-presence flags from a `ParamSpec` list. -/
def paramHasDefaultOf (params : List ParamSpec) : List Bool :=
  params.map (·.defaultIv.isSome)

/-- Extracts the static default interval of formal parameter `p` (`none` = `⊤` if absent). -/
def paramDefaultIv (params : List ParamSpec) (p : Nat) : OptInterval :=
  match params[p]? with
  | some ps =>
    match ps.defaultIv with
    | some dIv => dIv
    | none => none
  | none => none

/-- Runtime argument reordering (`reorder_arg_words` in `call_arg_reorder.zed`):
    produces the concrete integer delivered to formal parameter `p`. -/
def evalParamVal (plan : ArgMapPlan) (evalVals defaultVals : List Int) (p : Nat) : Int :=
  match plan.slotFromArg[p]? with
  | some (some i) => evalVals.getD i 0
  | _ => defaultVals.getD p 0

/-- Static interval inferred for formal parameter `p` at a call site:
    uses `argIvs[i]` when bound by written argument `i`, or `paramDefaultIv params p`
    when omitted. -/
def staticCallParamIv (params : List ParamSpec) (plan : ArgMapPlan)
    (argIvs : List OptInterval) (p : Nat) : OptInterval :=
  match plan.slotFromArg[p]? with
  | some (some i) => argIvs.getD i none
  | _ => paramDefaultIv params p

/-- Checks every formal parameter `p` in `0 .. params.length - 1`:
    its resolved static interval (explicit mapped argument OR default expression)
    must satisfy `params[p].bound`. -/
def checkMappedParamsAux (params : List ParamSpec) (plan : ArgMapPlan)
    (argIvs : List OptInterval) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let p := k
    let okP :=
      match params[p]? with
      | none => true
      | some ps => (staticCallParamIv params plan argIvs p).satisfiesBound ps.bound
    okP && checkMappedParamsAux params plan argIvs k

/-- Complete S9 static call-site range check:
    1. Plans argument slots via `planCallArgSlots` (rejects arity/unknown/dup/pos-after-named/missing).
    2. Checks every formal parameter `p` — both explicitly supplied (via mapped slot)
       and omitted (via default-expression interval) — against `params[p].bound`. -/
def checkCallSiteRanges (params : List ParamSpec) (argLabels : List ArgLabel)
    (argIvs : List OptInterval) : Bool :=
  match planCallArgSlots (paramNamesOf params) (paramHasDefaultOf params) argLabels with
  | .error _ => false
  | .ok plan => checkMappedParamsAux params plan argIvs params.length

/-- Concrete value soundness of written arguments against `argIvs`. -/
def ArgsSound (argIvs : List OptInterval) (evalVals : List Int) : Prop :=
  argIvs.length = evalVals.length ∧
  ∀ i, i < argIvs.length → (argIvs.getD i none).contains (evalVals.getD i 0)

/-- Concrete value soundness of default expressions against `ParamSpec.defaultIv`. -/
def DefaultsSound (params : List ParamSpec) (defaultVals : List Int) : Prop :=
  params.length = defaultVals.length ∧
  ∀ (p : Nat) (ps : ParamSpec) (dIv : OptInterval),
    params[p]? = some ps → ps.defaultIv = some dIv →
    dIv.contains (defaultVals.getD p 0)

theorem checkMappedParamsAux_sound {params : List ParamSpec} {plan : ArgMapPlan}
    {argIvs : List OptInterval} :
    ∀ n, checkMappedParamsAux params plan argIvs n = true →
      ∀ (p : Nat) (ps : ParamSpec), p < n → params[p]? = some ps →
        (staticCallParamIv params plan argIvs p).satisfiesBound ps.bound = true := by
  intro n
  induction n with
  | zero => intro _ p _ hp; omega
  | succ k ih =>
    intro hOk p ps hp hGet
    simp only [checkMappedParamsAux, Bool.and_eq_true] at hOk
    by_cases hEq : p = k
    · subst hEq
      rw [hGet] at hOk
      exact hOk.1
    · exact ih hOk.2 p ps (by omega) hGet

/-- Runtime parameter delivery soundness: for every formal parameter `p`,
    `staticCallParamIv` soundly contains `evalParamVal`. -/
theorem evalParamVal_sound {params : List ParamSpec} {argLabels : List ArgLabel}
    {plan : ArgMapPlan} {argIvs : List OptInterval} {evalVals defaultVals : List Int}
    (hPlan : planCallArgSlots (paramNamesOf params) (paramHasDefaultOf params) argLabels = .ok plan)
    (hLenArgs : argIvs.length = argLabels.length)
    (hArgs : ArgsSound argIvs evalVals)
    (hDefs : DefaultsSound params defaultVals)
    {p : Nat} (hp : p < params.length) :
    (staticCallParamIv params plan argIvs p).contains (evalParamVal plan evalVals defaultVals p) := by
  unfold staticCallParamIv evalParamVal
  have hSlotLen : plan.slotFromArg.length = params.length := by
    have h := planCallArgSlots_slotFromArg_length hPlan
    simpa [paramNamesOf] using h
  cases hSlot : plan.slotFromArg[p]? with
  | none =>
    have hGe := List.getElem?_eq_none_iff.mp hSlot
    omega
  | some optI =>
    cases optI with
    | some i =>
      have ⟨hiLt, _⟩ := (planCallArgSlots_slot_arg_bijection hPlan p i).mp hSlot
      exact hArgs.2 i (by omega)
    | none =>
      have hHasDef := planCallArgSlots_missing_has_default hPlan (by simpa [paramNamesOf] using hp) hSlot
      cases hPs : params[p]? with
      | none =>
        have hGe := List.getElem?_eq_none_iff.mp hPs
        omega
      | some ps =>
        simp only [paramHasDefaultOf, List.getElem?_map, hPs, Option.map_some] at hHasDef
        injection hHasDef with hIsSome
        cases hDefIv : ps.defaultIv with
        | none => simp [hDefIv] at hIsSome
        | some dIv =>
          simp only [paramDefaultIv, hPs, hDefIv]
          exact hDefs.2 p ps dIv hPs hDefIv

/-- Main Call-Site Range Soundness Theorem (Part 3):
    If `checkCallSiteRanges params argLabels argIvs = true` and both explicit arguments
    and default expressions are soundly abstracted, then EVERY formal parameter `p`
    receives a concrete runtime value strictly within its `int[lo..=hi]` bound. -/
theorem checkCallSiteRanges_sound {params : List ParamSpec} {argLabels : List ArgLabel}
    {argIvs : List OptInterval} {evalVals defaultVals : List Int}
    (hCheck : checkCallSiteRanges params argLabels argIvs = true)
    (hLenArgs : argIvs.length = argLabels.length)
    (hArgs : ArgsSound argIvs evalVals)
    (hDefs : DefaultsSound params defaultVals) :
    ∃ plan, planCallArgSlots (paramNamesOf params) (paramHasDefaultOf params) argLabels = .ok plan ∧
      ∀ (p : Nat) (ps : ParamSpec), params[p]? = some ps →
        valSatisfiesBound (evalParamVal plan evalVals defaultVals p) ps.bound := by
  unfold checkCallSiteRanges at hCheck
  cases hPlan : planCallArgSlots (paramNamesOf params) (paramHasDefaultOf params) argLabels with
  | error e => simp [hPlan] at hCheck
  | ok plan =>
    simp only [hPlan] at hCheck
    refine ⟨plan, rfl, ?_⟩
    intro p ps hPs
    have hp : p < params.length := list_lt_of_getElem?_some hPs
    have hSat := checkMappedParamsAux_sound params.length hCheck p ps hp hPs
    have hMem := evalParamVal_sound hPlan hLenArgs hArgs hDefs hp
    exact optInterval_satisfiesBound_sound hSat hMem

/-- Interprocedural parameter summary join: joins all explicit call-site intervals
    for a parameter, and joins `defaultIv` whenever any call site omits that parameter. -/
def joinCallSiteIvs : List OptInterval → OptInterval
  | [] => none
  | [iv] => iv
  | iv :: rest => iv.join (joinCallSiteIvs rest)

def joinParamSummary (explicitIvs : List OptInterval) (anyOmitted : Bool)
    (defaultIv : OptInterval) : OptInterval :=
  match explicitIvs with
  | [] => if anyOmitted then defaultIv else none
  | _ :: _ =>
    let base := joinCallSiteIvs explicitIvs
    if anyOmitted then base.join defaultIv else base

theorem joinCallSiteIvs_contains {ivs : List OptInterval} {iv : OptInterval} {x : Int}
    (hIn : iv ∈ ivs) (hMem : iv.contains x) :
    (joinCallSiteIvs ivs).contains x := by
  induction ivs with
  | nil => cases hIn
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hIn
      subst hIn
      exact hMem
    | cons hd2 tl2 =>
      simp only [joinCallSiteIvs]
      cases hIn with
      | head _ => exact optInterval_join_contains_left hMem
      | tail _ hTail => exact optInterval_join_contains_right (ih hTail)

theorem joinParamSummary_contains_explicit {ivs : List OptInterval} {iv : OptInterval}
    {anyOmitted : Bool} {defaultIv : OptInterval} {x : Int}
    (hIn : iv ∈ ivs) (hMem : iv.contains x) :
    (joinParamSummary ivs anyOmitted defaultIv).contains x := by
  cases ivs with
  | nil => cases hIn
  | cons hd tl =>
    simp only [joinParamSummary]
    have hBase := joinCallSiteIvs_contains hIn hMem
    cases anyOmitted with
    | false => exact hBase
    | true => exact optInterval_join_contains_left hBase

theorem joinParamSummary_contains_default {ivs : List OptInterval}
    {defaultIv : OptInterval} {x : Int}
    (hMem : defaultIv.contains x) :
    (joinParamSummary ivs true defaultIv).contains x := by
  cases ivs with
  | nil => simpa [joinParamSummary] using hMem
  | cons hd tl =>
    simp only [joinParamSummary]
    exact optInterval_join_contains_right hMem

theorem joinParamSummary_inRange_sound {ivs : List OptInterval} {defaultIv : OptInterval}
    {bound : Interval} (hRange : (joinParamSummary ivs true defaultIv).inRange bound = true) :
    (∀ iv ∈ ivs, ∀ x, iv.contains x → bound.contains x) ∧
    (∀ d, defaultIv.contains d → bound.contains d) := by
  constructor
  · intro iv hIn x hMem
    exact optInterval_inRange_sound hRange (joinParamSummary_contains_explicit hIn hMem)
  · intro d hMem
    exact optInterval_inRange_sound hRange (joinParamSummary_contains_default hMem)

/-! ### Concrete Counterexample Witnesses (Why Naive Checkers Fail) -/

/-- Naive positional checker that checks written arg `i` against `params[i]` ignoring labels. -/
def naivePositionalCheck (params : List ParamSpec) (argIvs : List OptInterval) : Bool :=
  match params, argIvs with
  | [], _ => true
  | _, [] => true
  | ps :: pRest, iv :: ivRest =>
    iv.satisfiesBound ps.bound && naivePositionalCheck pRest ivRest

/-- Counterexample 1: `f(a: int[0..=10], b: int[0..=200])` called as `f(b: 5, a: 100)`.
    Naive positional check passes (`5 ∈ [0..=10]`, `100 ∈ [0..=200]`), allowing `a = 100`
    to bypass `int[0..=10]`; S9 `checkCallSiteRanges` REJECTS it! -/
theorem naive_named_reorder_bypass_witness :
    let params : List ParamSpec :=
      [ { name := "a", bound := some ⟨0, 10⟩, defaultIv := none }
      , { name := "b", bound := some ⟨0, 200⟩, defaultIv := none } ]
    let labels : List ArgLabel := [.named "b", .named "a"]
    let argIvs : List OptInterval := [some ⟨5, 5⟩, some ⟨100, 100⟩]
    naivePositionalCheck params argIvs = true ∧
    checkCallSiteRanges params labels argIvs = false := by
  decide

/-- Counterexample 2: `g(a: int[0..=10], d: int[0..=100] = 999)` called as `g(5)`.
    Naive explicit-args-only check passes (`5 ∈ [0..=10]`), allowing default `d = 999`
    to bypass `int[0..=100]`; S9 `checkCallSiteRanges` REJECTS it! -/
theorem naive_omitted_default_bypass_witness :
    let params : List ParamSpec :=
      [ { name := "a", bound := some ⟨0, 10⟩, defaultIv := none }
      , { name := "d", bound := some ⟨0, 100⟩, defaultIv := some (some ⟨999, 999⟩) } ]
    let labels : List ArgLabel := [.pos]
    let argIvs : List OptInterval := [some ⟨5, 5⟩]
    naivePositionalCheck params argIvs = true ∧
    checkCallSiteRanges params labels argIvs = false := by
  decide

/-! ============================================================================
    PART 4: UFCS METHOD CALLS (`recv.f(args)`) SOUNDNESS
    ============================================================================ -/

/-- S9 static range check for a UFCS method call `recv.f(args)`:
    desugars the receiver into implicit positional argument `0` ahead of `explicitLabels`
    and `explicitArgIvs`. -/
def checkUfcsCallRanges (params : List ParamSpec) (recvIv : OptInterval)
    (explicitLabels : List ArgLabel) (explicitArgIvs : List OptInterval) : Bool :=
  checkCallSiteRanges params (.pos :: explicitLabels) (recvIv :: explicitArgIvs)

/-- Exact equivalence between UFCS call checking and desugared `f(recv, args)`. -/
theorem ufcs_desugaring_equivalence (params : List ParamSpec) (recvIv : OptInterval)
    (explicitLabels : List ArgLabel) (explicitArgIvs : List OptInterval) :
    checkUfcsCallRanges params recvIv explicitLabels explicitArgIvs =
      checkCallSiteRanges params (.pos :: explicitLabels) (recvIv :: explicitArgIvs) := rfl

/-- In any valid UFCS method call plan, the receiver (written arg `0`) ALWAYS binds
    formal parameter slot `0`. -/
theorem planMethodCallArgSlots_receiver_binds_slot0
    {paramNames : List String} {hasDefault : List Bool}
    {explicitLabels : List ArgLabel} {plan : ArgMapPlan}
    (hOk : planMethodCallArgSlots paramNames hasDefault explicitLabels = .ok plan) :
    plan.argToSlot[0]? = some 0 ∧ plan.slotFromArg[0]? = some (some 0) := by
  unfold planMethodCallArgSlots at hOk
  obtain ⟨st, hAux, hS, hA, hInv⟩ := planCallArgSlots_scanInv hOk
  cases hNames : paramNames with
  | nil =>
    simp [hNames, planCallArgSlotsAux] at hAux
  | cons p0 rest =>
    rw [hNames] at hAux hInv
    simp only [planCallArgSlotsAux, List.length_cons, List.replicate_succ,
      List.set_cons_zero, List.nil_append, Bool.false_or, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, ge_iff_le, Nat.not_le.mpr (Nat.zero_lt_succ _)] at hAux
    have hStep0 : ∀ (rem : List ArgLabel) (idx : Nat) (s0 s1 : PlanScanState),
        s0.argMap[0]? = some 0 →
        planCallArgSlotsAux (p0 :: rest) rem idx s0 = .ok s1 →
        s1.argMap[0]? = some 0 := by
      intro rem
      induction rem with
      | nil =>
        intro idx s0 s1 h0 hR
        simp [planCallArgSlotsAux] at hR
        rw [← hR]; exact h0
      | cons l ls ih =>
        intro idx s0 s1 h0 hR
        have hLenPos : 0 < s0.argMap.length := list_lt_of_getElem?_some h0
        simp only [planCallArgSlotsAux] at hR
        cases l with
        | pos =>
          cases hSeen : s0.seenNamed with
          | true => simp [hSeen] at hR
          | false =>
            simp only [hSeen, Bool.false_eq_true, ↓reduceIte, ge_iff_le, List.length_cons] at hR
            by_cases hGe : rest.length + 1 ≤ s0.nextPos
            · simp [hGe] at hR
            · simp only [hGe, ↓reduceIte] at hR
              apply ih (idx + 1) _ s1 _ hR
              rw [list_getElem?_append_lt _ _ hLenPos]; exact h0
        | named nm =>
          cases hF : findParamIndex (p0 :: rest) nm with
          | none => simp [hF] at hR
          | some q =>
            simp only [hF] at hR
            cases hC : s0.slots[q]? with
            | none =>
              simp only [hC] at hR
              apply ih (idx + 1) _ s1 _ hR
              rw [list_getElem?_append_lt _ _ hLenPos]; exact h0
            | some optV =>
              cases optV with
              | some _ => simp [hC] at hR
              | none =>
                simp only [hC] at hR
                apply ih (idx + 1) _ s1 _ hR
                rw [list_getElem?_append_lt _ _ hLenPos]; exact h0
    have hArg0 := hStep0 explicitLabels 1 _ st rfl hAux
    have hSlot0 := hInv.argToSlot 0 0 hArg0
    rw [hA, hS]
    exact ⟨hArg0, hSlot0⟩

/-- In a UFCS call, passing slot `0`'s parameter name explicitly as a named argument
    is ALWAYS rejected (cannot overwrite or duplicate the receiver). -/
theorem planMethodCallArgSlots_rejects_named_slot0
    {p0 : String} {rest : List String} {hasDefault : List Bool}
    {explicitLabels : List ArgLabel}
    (hMem : ArgLabel.named p0 ∈ explicitLabels)
    (hNonEmpty : p0 ≠ "") (hNotUnder : p0 ≠ "_") :
    ∀ plan, planMethodCallArgSlots (p0 :: rest) hasDefault explicitLabels ≠ .ok plan := by
  intro plan hOk
  have hFind0 : findParamIndex (p0 :: rest) p0 = some 0 := by
    unfold findParamIndex findParamIndexAux
    have hB1 : (p0 == "") = false := beq_false_of_ne hNonEmpty
    have hB2 : (p0 == "_") = false := beq_false_of_ne hNotUnder
    simp [hB1, hB2]
  obtain ⟨st, hAux, _, _, _⟩ := planCallArgSlots_scanInv hOk
  simp only [planCallArgSlotsAux, List.length_cons, List.replicate_succ,
    List.set_cons_zero, List.nil_append, Bool.false_or, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, ge_iff_le, Nat.not_le.mpr (Nat.zero_lt_succ _)] at hAux
  have hNeverOk : ∀ (rem : List ArgLabel) (idx : Nat) (s0 : PlanScanState),
      ArgLabel.named p0 ∈ rem →
      (∃ v, s0.slots[0]? = some (some v)) →
      ∀ s1, planCallArgSlotsAux (p0 :: rest) rem idx s0 ≠ .ok s1 := by
    intro rem
    induction rem with
    | nil => intro _ _ hM; cases hM
    | cons l ls ih =>
      intro idx s0 hM ⟨v0, hS0⟩ s1 hR
      simp only [planCallArgSlotsAux] at hR
      cases l with
      | pos =>
        have hInTail : ArgLabel.named p0 ∈ ls := by
          cases hM with | tail _ ht => exact ht
        cases hSeen : s0.seenNamed with
        | true => simp [hSeen] at hR
        | false =>
          simp only [hSeen, Bool.false_eq_true, ↓reduceIte, ge_iff_le, List.length_cons] at hR
          by_cases hGe : rest.length + 1 ≤ s0.nextPos
          · simp [hGe] at hR
          · simp only [hGe, ↓reduceIte] at hR
            by_cases hNp0 : s0.nextPos = 0
            · have hLenPos : 0 < s0.slots.length := list_lt_of_getElem?_some hS0
              have hNew0 : (s0.slots.set s0.nextPos (some idx))[0]? = some (some idx) := by
                rw [hNp0, list_getElem?_set_eq _ _ _ hLenPos]
              exact ih (idx + 1) _ hInTail ⟨idx, hNew0⟩ s1 hR
            · have hKeep0 : (s0.slots.set s0.nextPos (some idx))[0]? = some (some v0) := by
                rw [list_getElem?_set_ne _ _ _ _ (Ne.symm hNp0)]; exact hS0
              exact ih (idx + 1) _ hInTail ⟨v0, hKeep0⟩ s1 hR
      | named nm =>
        dsimp only at hR
        by_cases hNmEq : nm = p0
        · subst hNmEq
          rw [hFind0] at hR
          simp [hS0] at hR
        · have hInTail : ArgLabel.named p0 ∈ ls := by
            cases hM with
            | head _ => exact absurd rfl hNmEq
            | tail _ ht => exact ht
          cases hF : findParamIndex (p0 :: rest) nm with
          | none => simp [hF] at hR
          | some r =>
            simp only [hF] at hR
            cases hC : s0.slots[r]? with
            | none =>
              have hrNe0 : r ≠ 0 := by
                intro hr0; subst hr0; rw [hS0] at hC; cases hC
              simp only [hC] at hR
              have hKeep0 : (s0.slots.set r (some idx))[0]? = some (some v0) := by
                rw [list_getElem?_set_ne _ _ _ _ (Ne.symm hrNe0)]; exact hS0
              exact ih (idx + 1) _ hInTail ⟨v0, hKeep0⟩ s1 hR
            | some optV =>
              cases optV with
              | some _ => simp [hC] at hR
              | none =>
                have hrNe0 : r ≠ 0 := by
                  intro hr0; subst hr0; rw [hS0] at hC; cases hC
                simp only [hC] at hR
                have hKeep0 : (s0.slots.set r (some idx))[0]? = some (some v0) := by
                  rw [list_getElem?_set_ne _ _ _ _ (Ne.symm hrNe0)]; exact hS0
                exact ih (idx + 1) _ hInTail ⟨v0, hKeep0⟩ s1 hR
  exact hNeverOk explicitLabels 1 _ hMem ⟨0, rfl⟩ st hAux

/-- UFCS Method Call Range Soundness Theorem (Part 4):
    If `checkUfcsCallRanges` succeeds and the receiver, explicit arguments, and defaults
    are soundly abstracted, then:
    1. The concrete receiver value strictly satisfies `params[0].bound` (if bounded), AND
    2. Every formal parameter `p` receives a concrete value strictly within `params[p].bound`. -/
theorem checkUfcsCallRanges_sound {params : List ParamSpec}
    {recvIv : OptInterval} {recvVal : Int}
    {explicitLabels : List ArgLabel} {explicitArgIvs : List OptInterval}
    {explicitVals defaultVals : List Int}
    (hCheck : checkUfcsCallRanges params recvIv explicitLabels explicitArgIvs = true)
    (hLenArgs : explicitArgIvs.length = explicitLabels.length)
    (hRecv : recvIv.contains recvVal)
    (hArgs : ArgsSound explicitArgIvs explicitVals)
    (hDefs : DefaultsSound params defaultVals) :
    ∃ plan, planMethodCallArgSlots (paramNamesOf params) (paramHasDefaultOf params) explicitLabels = .ok plan ∧
      (∀ ps0, params[0]? = some ps0 → valSatisfiesBound recvVal ps0.bound) ∧
      (∀ p ps, params[p]? = some ps →
        valSatisfiesBound (evalParamVal plan (recvVal :: explicitVals) defaultVals p) ps.bound) := by
  have hFullArgs : ArgsSound (recvIv :: explicitArgIvs) (recvVal :: explicitVals) := by
    refine ⟨by simp [hArgs.1], ?_⟩
    intro i hi
    cases i with
    | zero => simpa using hRecv
    | succ i' =>
      simp only [List.length_cons] at hi
      simpa using hArgs.2 i' (by omega)
  have hFullLen : (recvIv :: explicitArgIvs).length = (ArgLabel.pos :: explicitLabels).length := by
    simp [hLenArgs]
  obtain ⟨plan, hPlan, hAll⟩ := checkCallSiteRanges_sound hCheck hFullLen hFullArgs hDefs
  have hMethodPlan : planMethodCallArgSlots (paramNamesOf params) (paramHasDefaultOf params) explicitLabels = .ok plan :=
    hPlan
  have ⟨_, hSlot0⟩ := planMethodCallArgSlots_receiver_binds_slot0 hMethodPlan
  refine ⟨plan, hMethodPlan, ?_, hAll⟩
  intro ps0 hPs0
  have h0 := hAll 0 ps0 hPs0
  unfold evalParamVal at h0
  rw [hSlot0] at h0
  simpa using h0

/-! ============================================================================
    PART 5: RECURSIVE & CONST CALLS IN STATIC RANGE INFERENCE
    ============================================================================ -/

/-- Expression language covering constants, parameters, affine arithmetic,
    direct calls (positional/named/default/recursive/const), and UFCS method calls.
    Each call argument bundles its written `ArgLabel` and `Expr` (matching AST `CallArg`). -/
inductive Expr where
  | constInt (n : Int)
  | param (p : Nat)
  | add (e1 e2 : Expr)
  | sub (e1 e2 : Expr)
  | directCall (callee : Nat) (args : List (ArgLabel × Expr))
  | ufcsCall (callee : Nat) (recv : Expr) (args : List (ArgLabel × Expr))

/-- Function signature & range summary in a module's `FnTable`. -/
structure FnSpec where
  params : List ParamSpec
  /-- Declared return range `int[lo..=hi]` (if any). -/
  retBound : Option Interval
  /-- Whether this function is eligible for compile-time const-call interval evaluation. -/
  isConst : Bool
  /-- Verified static interval returned on const calls (when `isConst = true`). -/
  constRetIv : OptInterval
  /-- Concrete default values for omitted parameters (used by operational semantics). -/
  defaultVals : List Int
  /-- Function body expression (may contain self- or mutual-recursive calls). -/
  body : Expr

abbrev FnTable := List FnSpec

/-- Initial static parameter environment for checking a function body:
    each formal parameter `p` has its declared `int[lo..=hi]` bound (or `none` if unbounded). -/
def paramEnvOf (params : List ParamSpec) (p : Nat) : OptInterval :=
  match params[p]? with
  | some ps => ps.bound
  | none => none

/-! ### Abstract Interval Evaluation & Call-Site Checking (Mutual Structural Recursion) -/
mutual
def evalExprIv (fns : FnTable) (env : Nat → OptInterval) : Expr → OptInterval
  | .constInt n => some (Interval.singleton n)
  | .param p => env p
  | .add e1 e2 =>
    match evalExprIv fns env e1, evalExprIv fns env e2 with
    | some a, some b => some (a.add b)
    | _, _ => none
  | .sub e1 e2 =>
    match evalExprIv fns env e1, evalExprIv fns env e2 with
    | some a, some b => some (a.sub b)
    | _, _ => none
  | .directCall callee args =>
    match fns[callee]? with
    | none => none
    | some fn =>
      let labels := args.map Prod.fst
      let argIvs := evalArgIvs fns env args
      if fn.isConst && checkCallSiteRanges fn.params labels argIvs then
        match fn.constRetIv with
        | some civ => some civ
        | none => fn.retBound
      else
        fn.retBound
  | .ufcsCall callee recv args =>
    match fns[callee]? with
    | none => none
    | some fn =>
      let recvIv := evalExprIv fns env recv
      let labels := args.map Prod.fst
      let argIvs := evalArgIvs fns env args
      if fn.isConst && checkUfcsCallRanges fn.params recvIv labels argIvs then
        match fn.constRetIv with
        | some civ => some civ
        | none => fn.retBound
      else
        fn.retBound

def evalArgIvs (fns : FnTable) (env : Nat → OptInterval) :
    List (ArgLabel × Expr) → List OptInterval
  | [] => []
  | (_, e) :: rest => evalExprIv fns env e :: evalArgIvs fns env rest
end

mutual
def checkExprCalls (fns : FnTable) (env : Nat → OptInterval) : Expr → Bool
  | .constInt _ => true
  | .param _ => true
  | .add e1 e2 => checkExprCalls fns env e1 && checkExprCalls fns env e2
  | .sub e1 e2 => checkExprCalls fns env e1 && checkExprCalls fns env e2
  | .directCall callee args =>
    let subOk := checkArgListCalls fns env args
    match fns[callee]? with
    | none => false
    | some fn =>
      let labels := args.map Prod.fst
      let argIvs := evalArgIvs fns env args
      subOk && checkCallSiteRanges fn.params labels argIvs
  | .ufcsCall callee recv args =>
    let recvOk := checkExprCalls fns env recv
    let subOk := checkArgListCalls fns env args
    match fns[callee]? with
    | none => false
    | some fn =>
      let recvIv := evalExprIv fns env recv
      let labels := args.map Prod.fst
      let argIvs := evalArgIvs fns env args
      recvOk && subOk && checkUfcsCallRanges fn.params recvIv labels argIvs

def checkArgListCalls (fns : FnTable) (env : Nat → OptInterval) :
    List (ArgLabel × Expr) → Bool
  | [] => true
  | (_, e) :: rest => checkExprCalls fns env e && checkArgListCalls fns env rest
end

/-- Whole-module S9 static check: every function `fn` in `fns` satisfies:
    1. Its body passes `checkExprCalls` under `paramEnvOf fn.params` (covering direct,
       named, omitted-default, UFCS, recursive, and const calls).
    2. Its body's inferred interval satisfies `fn.retBound` (so return values are bounded).
    3. If `fn.isConst = true` and `fn.constRetIv = some civ`, its body's inferred interval
       is contained in `civ`. -/
def checkModuleS9 (fns : FnTable) : Bool :=
  fns.all fun fn =>
    let env := paramEnvOf fn.params
    let bodyOk := checkExprCalls fns env fn.body
    let bodyIv := evalExprIv fns env fn.body
    let retOk := bodyIv.satisfiesBound fn.retBound
    let constOk :=
      if fn.isConst then
        match fn.constRetIv with
        | none => true
        | some civ => bodyIv.inRange civ
      else true
    bodyOk && retOk && constOk

/-- Concrete environment soundness: every formal parameter `p` satisfies `env p`. -/
def EnvSound (env : Nat → OptInterval) (cEnv : Nat → Int) : Prop :=
  ∀ p, (env p).contains (cEnv p)

/-- Concrete runtime evaluation with explicit call-depth `d` (handles arbitrary
    self-recursion and mutual recursion without `partial`). -/
def evalArgListConcrete (evalOne : Expr → Option Int) : List (ArgLabel × Expr) → Option (List Int)
  | [] => some []
  | (_, e) :: rest =>
    match evalOne e, evalArgListConcrete evalOne rest with
    | some v, some vs => some (v :: vs)
    | _, _ => none

def evalExprConcrete (fns : FnTable) : Nat → (Nat → Int) → Expr → Option Int
  | 0, _, _ => none
  | _ + 1, _, .constInt n => some n
  | _ + 1, cEnv, .param p => some (cEnv p)
  | d + 1, cEnv, .add e1 e2 =>
    match evalExprConcrete fns d cEnv e1, evalExprConcrete fns d cEnv e2 with
    | some v1, some v2 => some (v1 + v2)
    | _, _ => none
  | d + 1, cEnv, .sub e1 e2 =>
    match evalExprConcrete fns d cEnv e1, evalExprConcrete fns d cEnv e2 with
    | some v1, some v2 => some (v1 - v2)
    | _, _ => none
  | d + 1, cEnv, .directCall callee args =>
    match fns[callee]? with
    | none => none
    | some fn =>
      match evalArgListConcrete (evalExprConcrete fns d cEnv) args with
      | none => none
      | some evalVals =>
        let labels := args.map Prod.fst
        match planCallArgSlots (paramNamesOf fn.params) (paramHasDefaultOf fn.params) labels with
        | .error _ => none
        | .ok plan =>
          let calleeEnv := fun p => evalParamVal plan evalVals fn.defaultVals p
          evalExprConcrete fns d calleeEnv fn.body
  | d + 1, cEnv, .ufcsCall callee recv args =>
    match fns[callee]? with
    | none => none
    | some fn =>
      match evalExprConcrete fns d cEnv recv, evalArgListConcrete (evalExprConcrete fns d cEnv) args with
      | some rv, some evalVals =>
        let labels := args.map Prod.fst
        match planMethodCallArgSlots (paramNamesOf fn.params) (paramHasDefaultOf fn.params) labels with
        | .error _ => none
        | .ok plan =>
          let calleeEnv := fun p => evalParamVal plan (rv :: evalVals) fn.defaultVals p
          evalExprConcrete fns d calleeEnv fn.body
      | _, _ => none

/-- Dynamic safety predicate: during evaluation of `e` up to depth `d`, NO call
    (direct, UFCS, recursive, or const) ever delivers an out-of-range argument to
    any `int[lo..=hi]` formal parameter. -/
def AllCallsInRange (fns : FnTable) : Nat → (Nat → Int) → Expr → Prop
  | 0, _, _ => True
  | _ + 1, _, .constInt _ => True
  | _ + 1, _, .param _ => True
  | d + 1, cEnv, .add e1 e2 =>
    AllCallsInRange fns d cEnv e1 ∧ AllCallsInRange fns d cEnv e2
  | d + 1, cEnv, .sub e1 e2 =>
    AllCallsInRange fns d cEnv e1 ∧ AllCallsInRange fns d cEnv e2
  | d + 1, cEnv, .directCall callee args =>
    (∀ ae ∈ args, AllCallsInRange fns d cEnv ae.2) ∧
    (∀ fn evalVals plan,
      fns[callee]? = some fn →
      evalArgListConcrete (evalExprConcrete fns d cEnv) args = some evalVals →
      planCallArgSlots (paramNamesOf fn.params) (paramHasDefaultOf fn.params) (args.map Prod.fst) = .ok plan →
      (∀ p ps, fn.params[p]? = some ps →
        valSatisfiesBound (evalParamVal plan evalVals fn.defaultVals p) ps.bound) ∧
      AllCallsInRange fns d (fun p => evalParamVal plan evalVals fn.defaultVals p) fn.body)
  | d + 1, cEnv, .ufcsCall callee recv args =>
    AllCallsInRange fns d cEnv recv ∧
    (∀ ae ∈ args, AllCallsInRange fns d cEnv ae.2) ∧
    (∀ fn rv evalVals plan,
      fns[callee]? = some fn →
      evalExprConcrete fns d cEnv recv = some rv →
      evalArgListConcrete (evalExprConcrete fns d cEnv) args = some evalVals →
      planMethodCallArgSlots (paramNamesOf fn.params) (paramHasDefaultOf fn.params) (args.map Prod.fst) = .ok plan →
      (∀ p ps, fn.params[p]? = some ps →
        valSatisfiesBound (evalParamVal plan (rv :: evalVals) fn.defaultVals p) ps.bound) ∧
      AllCallsInRange fns d (fun p => evalParamVal plan (rv :: evalVals) fn.defaultVals p) fn.body)

/-- Module-wide default soundness: every function's concrete `defaultVals` satisfy
    its `ParamSpec.defaultIv`. -/
def ModuleDefaultsSound (fns : FnTable) : Prop :=
  ∀ fn ∈ fns, DefaultsSound fn.params fn.defaultVals

/-- Helper: `evalArgIvs` equals `args.map (fun ae => evalExprIv fns env ae.2)`. -/
theorem evalArgIvs_eq_map (fns : FnTable) (env : Nat → OptInterval) (args : List (ArgLabel × Expr)) :
    evalArgIvs fns env args = args.map (fun ae => evalExprIv fns env ae.2) := by
  induction args with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk lbl e =>
      simp only [evalArgIvs, List.map_cons, ih]

/-- Helper: extracting single-function check from `checkModuleS9`. -/
theorem checkModuleS9_fn {fns : FnTable} {fn : FnSpec}
    (hMod : checkModuleS9 fns = true) (hIn : fn ∈ fns) :
    let env := paramEnvOf fn.params
    checkExprCalls fns env fn.body = true ∧
    (evalExprIv fns env fn.body).satisfiesBound fn.retBound = true ∧
    (fn.isConst = true → ∀ civ, fn.constRetIv = some civ →
      (evalExprIv fns env fn.body).inRange civ = true) := by
  unfold checkModuleS9 at hMod
  rw [List.all_eq_true] at hMod
  have hFn := hMod fn hIn
  simp only [Bool.and_eq_true] at hFn
  refine ⟨hFn.1.1, hFn.1.2, ?_⟩
  intro hConst civ hCiv
  have hC := hFn.2
  simp [hConst, hCiv] at hC
  exact hC

/-- Helper: `checkArgListCalls` implies every argument expression passes `checkExprCalls`. -/
theorem checkArgListCalls_mem {fns : FnTable} {env : Nat → OptInterval}
    {args : List (ArgLabel × Expr)}
    (hOk : checkArgListCalls fns env args = true) :
    ∀ ae ∈ args, checkExprCalls fns env ae.2 = true := by
  induction args with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    cases hd with
    | mk lbl e =>
      simp only [checkArgListCalls, Bool.and_eq_true] at hOk
      intro ae hIn
      cases hIn with
      | head _ => exact hOk.1
      | tail _ hT => exact ih hOk.2 ae hT

/-- Helper: `evalArgListConcrete` preserves list length and per-element evaluation. -/
theorem evalArgListConcrete_spec {evalOne : Expr → Option Int} :
    ∀ {args : List (ArgLabel × Expr)} {vs : List Int},
      evalArgListConcrete evalOne args = some vs →
      args.length = vs.length ∧
      ∀ i, i < args.length →
        ∃ ae v, args[i]? = some ae ∧ vs[i]? = some v ∧ evalOne ae.2 = some v := by
  intro args
  induction args with
  | nil =>
    intro vs h
    simp [evalArgListConcrete] at h
    subst h
    exact ⟨rfl, by intro i hi; simp at hi⟩
  | cons hd tl ih =>
    intro vs h
    cases hd with
    | mk lbl e =>
      simp only [evalArgListConcrete] at h
      cases hHd : evalOne e with
      | none => simp [hHd] at h
      | some v0 =>
        cases hTl : evalArgListConcrete evalOne tl with
        | none => simp [hHd, hTl] at h
        | some vrest =>
          simp only [hHd, hTl] at h
          injection h with hEq
          subst hEq
          have ⟨hLen, hRest⟩ := ih hTl
          refine ⟨by simp [hLen], ?_⟩
          intro i hi
          cases i with
          | zero => exact ⟨(lbl, e), v0, rfl, rfl, hHd⟩
          | succ i' =>
            simp only [List.length_cons] at hi
            exact hRest i' (by omega)

/-- Helper: `ArgsSound` derived from per-expression interval soundness on `args`. -/
theorem argsSound_of_evalArgList {fns : FnTable} {env : Nat → OptInterval}
    {evalOne : Expr → Option Int} {args : List (ArgLabel × Expr)} {vs : List Int}
    (hList : evalArgListConcrete evalOne args = some vs)
    (hSound : ∀ ae ∈ args, ∀ v, evalOne ae.2 = some v → (evalExprIv fns env ae.2).contains v) :
    ArgsSound (evalArgIvs fns env args) vs := by
  rw [evalArgIvs_eq_map]
  have ⟨hLen, hElem⟩ := evalArgListConcrete_spec hList
  refine ⟨by simp [hLen], ?_⟩
  intro i hi
  simp only [List.length_map] at hi
  obtain ⟨ae, v, hAE, hV, hEval⟩ := hElem i hi
  have hIn : ae ∈ args := List.mem_of_getElem? hAE
  have hIv : (args.map (fun x => evalExprIv fns env x.2)).getD i none = evalExprIv fns env ae.2 := by
    simp [List.getD, List.getElem?_map, hAE]
  have hVal : vs.getD i 0 = v := by
    simp [List.getD, hV]
  rw [hIv, hVal]
  exact hSound ae hIn v hEval

/-- Helper: `EnvSound (paramEnvOf params)` from `valSatisfiesBound` on each parameter. -/
theorem envSound_of_paramBounds {params : List ParamSpec} {cEnv : Nat → Int}
    (hBounds : ∀ p ps, params[p]? = some ps → valSatisfiesBound (cEnv p) ps.bound) :
    EnvSound (paramEnvOf params) cEnv := by
  intro p
  unfold paramEnvOf
  cases hPs : params[p]? with
  | none => trivial
  | some ps =>
    have hB := hBounds p ps hPs
    cases hBd : ps.bound with
    | none => simp [hBd, OptInterval.contains]
    | some b =>
      rw [hBd] at hB
      simpa [hBd, OptInterval.contains, valSatisfiesBound] using hB

/-- Helper: return value containment from `valSatisfiesBound` for `OptInterval`. -/
theorem optInterval_contains_of_valSatisfiesBound {v : Int} {b : OptInterval}
    (h : valSatisfiesBound v b) : OptInterval.contains b v := by
  cases b with
  | none => trivial
  | some iv => exact h

/-- Simultaneous Induction over Recursion Depth `d`:
    For any module accepted by `checkModuleS9` with sound defaults, and any expression `e`
    passing `checkExprCalls fns env e` under a sound environment `env`:
    1. Its concrete evaluation value `v` is strictly contained in `evalExprIv fns env e`, AND
    2. `AllCallsInRange fns d cEnv e` holds — NO direct, named, omitted-default, UFCS,
       recursive, or const call at any depth `≤ d` can ever pass an out-of-range argument! -/
theorem s9_depth_induction {fns : FnTable}
    (hMod : checkModuleS9 fns = true)
    (hDefs : ModuleDefaultsSound fns) :
    ∀ (d : Nat) (env : Nat → OptInterval) (cEnv : Nat → Int) (e : Expr),
      EnvSound env cEnv →
      checkExprCalls fns env e = true →
      (∀ v, evalExprConcrete fns d cEnv e = some v → (evalExprIv fns env e).contains v) ∧
      AllCallsInRange fns d cEnv e := by
  intro d
  induction d with
  | zero =>
    intro env cEnv e _ _
    refine ⟨?_, trivial⟩
    intro v hEval
    simp [evalExprConcrete] at hEval
  | succ d' ih =>
    intro env cEnv e hEnv hChk
    cases e with
    | constInt n =>
      refine ⟨?_, trivial⟩
      intro v hEval
      simp [evalExprConcrete] at hEval
      subst hEval
      exact interval_singleton_contains n
    | param p =>
      refine ⟨?_, trivial⟩
      intro v hEval
      simp [evalExprConcrete] at hEval
      subst hEval
      exact hEnv p
    | add e1 e2 =>
      simp only [checkExprCalls, Bool.and_eq_true] at hChk
      have ⟨hIv1, hSafe1⟩ := ih env cEnv e1 hEnv hChk.1
      have ⟨hIv2, hSafe2⟩ := ih env cEnv e2 hEnv hChk.2
      refine ⟨?_, ⟨hSafe1, hSafe2⟩⟩
      intro v hEval
      simp only [evalExprConcrete] at hEval
      cases h1 : evalExprConcrete fns d' cEnv e1 with
      | none => simp [h1] at hEval
      | some v1 =>
        cases h2 : evalExprConcrete fns d' cEnv e2 with
        | none => simp [h1, h2] at hEval
        | some v2 =>
          simp only [h1, h2] at hEval
          injection hEval with hvEq
          subst hvEq
          have hm1 := hIv1 v1 h1
          have hm2 := hIv2 v2 h2
          simp only [evalExprIv]
          cases hE1 : evalExprIv fns env e1 with
          | none => simp [OptInterval.contains]
          | some iv1 =>
            cases hE2 : evalExprIv fns env e2 with
            | none => simp [OptInterval.contains]
            | some iv2 =>
              rw [hE1] at hm1; rw [hE2] at hm2
              exact interval_add_sound hm1 hm2
    | sub e1 e2 =>
      simp only [checkExprCalls, Bool.and_eq_true] at hChk
      have ⟨hIv1, hSafe1⟩ := ih env cEnv e1 hEnv hChk.1
      have ⟨hIv2, hSafe2⟩ := ih env cEnv e2 hEnv hChk.2
      refine ⟨?_, ⟨hSafe1, hSafe2⟩⟩
      intro v hEval
      simp only [evalExprConcrete] at hEval
      cases h1 : evalExprConcrete fns d' cEnv e1 with
      | none => simp [h1] at hEval
      | some v1 =>
        cases h2 : evalExprConcrete fns d' cEnv e2 with
        | none => simp [h1, h2] at hEval
        | some v2 =>
          simp only [h1, h2] at hEval
          injection hEval with hvEq
          subst hvEq
          have hm1 := hIv1 v1 h1
          have hm2 := hIv2 v2 h2
          simp only [evalExprIv]
          cases hE1 : evalExprIv fns env e1 with
          | none => simp [OptInterval.contains]
          | some iv1 =>
            cases hE2 : evalExprIv fns env e2 with
            | none => simp [OptInterval.contains]
            | some iv2 =>
              rw [hE1] at hm1; rw [hE2] at hm2
              exact interval_sub_sound hm1 hm2
    | directCall callee args =>
      simp only [checkExprCalls] at hChk
      cases hFn : fns[callee]? with
      | none => simp [hFn] at hChk
      | some fn =>
        simp only [hFn, Bool.and_eq_true] at hChk
        have hSubAll := checkArgListCalls_mem hChk.1
        have hCallChk := hChk.2
        have hFnMem : fn ∈ fns := List.mem_of_getElem? hFn
        have ⟨hBodyChk, hRetSat, hConstSat⟩ := checkModuleS9_fn hMod hFnMem
        have hFnDef := hDefs fn hFnMem
        have hArgInd : ∀ ae ∈ args,
            (∀ v, evalExprConcrete fns d' cEnv ae.2 = some v → (evalExprIv fns env ae.2).contains v) ∧
            AllCallsInRange fns d' cEnv ae.2 :=
          fun ae hIn => ih env cEnv ae.2 hEnv (hSubAll ae hIn)
        constructor
        · intro v hEval
          simp only [evalExprConcrete, hFn] at hEval
          cases hList : evalArgListConcrete (evalExprConcrete fns d' cEnv) args with
          | none => simp [hList] at hEval
          | some evalVals =>
            simp only [hList] at hEval
            have hAS := argsSound_of_evalArgList hList (fun ae hIn => (hArgInd ae hIn).1)
            have hLenEq : (evalArgIvs fns env args).length = (args.map Prod.fst).length := by
              rw [evalArgIvs_eq_map]; simp
            obtain ⟨plan, hPlan, hBounds⟩ := checkCallSiteRanges_sound hCallChk hLenEq hAS hFnDef
            rw [hPlan] at hEval
            have hCalleeEnv := envSound_of_paramBounds hBounds
            have ⟨hBodyIv, _⟩ := ih (paramEnvOf fn.params)
              (fun p => evalParamVal plan evalVals fn.defaultVals p) fn.body hCalleeEnv hBodyChk
            have hBodyMem := hBodyIv v hEval
            simp only [evalExprIv, hFn, hCallChk, Bool.and_true]
            cases hIsC : fn.isConst with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact optInterval_contains_of_valSatisfiesBound
                (optInterval_satisfiesBound_sound hRetSat hBodyMem)
            | true =>
              simp only [↓reduceIte]
              cases hCiv : fn.constRetIv with
              | none =>
                exact optInterval_contains_of_valSatisfiesBound
                  (optInterval_satisfiesBound_sound hRetSat hBodyMem)
              | some civ =>
                exact optInterval_inRange_sound (hConstSat hIsC civ hCiv) hBodyMem
        · refine ⟨fun ae hIn => (hArgInd ae hIn).2, ?_⟩
          intro fn' evalVals plan hFn' hList hPlan'
          rw [hFn] at hFn'
          injection hFn' with hEqFn
          subst hEqFn
          have hAS := argsSound_of_evalArgList hList (fun ae hIn => (hArgInd ae hIn).1)
          have hLenEq : (evalArgIvs fns env args).length = (args.map Prod.fst).length := by
            rw [evalArgIvs_eq_map]; simp
          obtain ⟨plan0, hPlan0, hBounds⟩ := checkCallSiteRanges_sound hCallChk hLenEq hAS hFnDef
          rw [hPlan0] at hPlan'
          injection hPlan' with hEqPlan
          subst hEqPlan
          have hCalleeEnv := envSound_of_paramBounds hBounds
          have ⟨_, hBodySafe⟩ := ih (paramEnvOf fn.params)
            (fun p => evalParamVal plan0 evalVals fn.defaultVals p) fn.body hCalleeEnv hBodyChk
          exact ⟨hBounds, hBodySafe⟩
    | ufcsCall callee recv args =>
      simp only [checkExprCalls] at hChk
      cases hFn : fns[callee]? with
      | none => simp [hFn] at hChk
      | some fn =>
        simp only [hFn, Bool.and_eq_true] at hChk
        have hRecvChk := hChk.1.1
        have hSubAll := checkArgListCalls_mem hChk.1.2
        have hCallChk := hChk.2
        have hFnMem : fn ∈ fns := List.mem_of_getElem? hFn
        have ⟨hBodyChk, hRetSat, hConstSat⟩ := checkModuleS9_fn hMod hFnMem
        have hFnDef := hDefs fn hFnMem
        have ⟨hRecvIv, hRecvSafe⟩ := ih env cEnv recv hEnv hRecvChk
        have hArgInd : ∀ ae ∈ args,
            (∀ v, evalExprConcrete fns d' cEnv ae.2 = some v → (evalExprIv fns env ae.2).contains v) ∧
            AllCallsInRange fns d' cEnv ae.2 :=
          fun ae hIn => ih env cEnv ae.2 hEnv (hSubAll ae hIn)
        constructor
        · intro v hEval
          simp only [evalExprConcrete, hFn] at hEval
          cases hR : evalExprConcrete fns d' cEnv recv with
          | none => simp [hR] at hEval
          | some rv =>
            cases hList : evalArgListConcrete (evalExprConcrete fns d' cEnv) args with
            | none => simp [hR, hList] at hEval
            | some evalVals =>
              simp only [hR, hList] at hEval
              have hAS := argsSound_of_evalArgList hList (fun ae hIn => (hArgInd ae hIn).1)
              have hLenEq : (evalArgIvs fns env args).length = (args.map Prod.fst).length := by
                rw [evalArgIvs_eq_map]; simp
              obtain ⟨plan, hPlan, _, hBounds⟩ :=
                checkUfcsCallRanges_sound hCallChk hLenEq (hRecvIv rv hR) hAS hFnDef
              rw [hPlan] at hEval
              have hCalleeEnv := envSound_of_paramBounds hBounds
              have ⟨hBodyIv, _⟩ := ih (paramEnvOf fn.params)
                (fun p => evalParamVal plan (rv :: evalVals) fn.defaultVals p) fn.body hCalleeEnv hBodyChk
              have hBodyMem := hBodyIv v hEval
              simp only [evalExprIv, hFn, hCallChk, Bool.and_true]
              cases hIsC : fn.isConst with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact optInterval_contains_of_valSatisfiesBound
                  (optInterval_satisfiesBound_sound hRetSat hBodyMem)
              | true =>
                simp only [↓reduceIte]
                cases hCiv : fn.constRetIv with
                | none =>
                  exact optInterval_contains_of_valSatisfiesBound
                    (optInterval_satisfiesBound_sound hRetSat hBodyMem)
                | some civ =>
                  exact optInterval_inRange_sound (hConstSat hIsC civ hCiv) hBodyMem
        · refine ⟨hRecvSafe, fun ae hIn => (hArgInd ae hIn).2, ?_⟩
          intro fn' rv evalVals plan hFn' hR hList hPlan'
          rw [hFn] at hFn'
          injection hFn' with hEqFn
          subst hEqFn
          have hAS := argsSound_of_evalArgList hList (fun ae hIn => (hArgInd ae hIn).1)
          have hLenEq : (evalArgIvs fns env args).length = (args.map Prod.fst).length := by
            rw [evalArgIvs_eq_map]; simp
          obtain ⟨plan0, hPlan0, _, hBounds⟩ :=
            checkUfcsCallRanges_sound hCallChk hLenEq (hRecvIv rv hR) hAS hFnDef
          rw [hPlan0] at hPlan'
          injection hPlan' with hEqPlan
          subst hEqPlan
          have hCalleeEnv := envSound_of_paramBounds hBounds
          have ⟨_, hBodySafe⟩ := ih (paramEnvOf fn.params)
            (fun p => evalParamVal plan0 (rv :: evalVals) fn.defaultVals p) fn.body hCalleeEnv hBodyChk
          exact ⟨hBounds, hBodySafe⟩

/-- Abstract Interval Evaluation Soundness for All Call Forms (Direct, UFCS, Recursive, Const). -/
theorem evalExprIv_sound {fns : FnTable} {env : Nat → OptInterval} {cEnv : Nat → Int}
    {e : Expr} {d : Nat} {v : Int}
    (hMod : checkModuleS9 fns = true)
    (hDefs : ModuleDefaultsSound fns)
    (hEnv : EnvSound env cEnv)
    (hChk : checkExprCalls fns env e = true)
    (hEval : evalExprConcrete fns d cEnv e = some v) :
    (evalExprIv fns env e).contains v :=
  (s9_depth_induction hMod hDefs d env cEnv e hEnv hChk).1 v hEval

/-- Recursive Call Soundness Theorem:
    For any function `fn` in a verified module (including self-recursive and mutually
    recursive functions), calling `fn` with any initial arguments satisfying `fn.params`'
    `int[lo..=hi]` bounds guarantees that EVERY recursive call at ANY depth `d` receives
    only in-range arguments, and every return value respects `fn.retBound`. -/
theorem recursive_call_sound {fns : FnTable} {fn : FnSpec} {cEnv : Nat → Int}
    (hMod : checkModuleS9 fns = true)
    (hDefs : ModuleDefaultsSound fns)
    (hIn : fn ∈ fns)
    (hEntryBounds : ∀ p ps, fn.params[p]? = some ps → valSatisfiesBound (cEnv p) ps.bound)
    (d : Nat) :
    AllCallsInRange fns d cEnv fn.body ∧
    ∀ v, evalExprConcrete fns d cEnv fn.body = some v → valSatisfiesBound v fn.retBound := by
  have ⟨hBodyChk, hRetSat, _⟩ := checkModuleS9_fn hMod hIn
  have hEnv := envSound_of_paramBounds hEntryBounds
  have ⟨hIv, hSafe⟩ := s9_depth_induction hMod hDefs d (paramEnvOf fn.params) cEnv fn.body hEnv hBodyChk
  refine ⟨hSafe, ?_⟩
  intro v hEval
  exact optInterval_satisfiesBound_sound hRetSat (hIv v hEval)

/-- Const-Call Soundness Theorem:
    A compile-time constant direct call `f(args)` (with arbitrary positional, named,
    punned, or omitted-default arguments) accepted by `checkExprCalls` produces a concrete
    value strictly inside `fn.constRetIv` when `fn.isConst = true`. -/
theorem const_call_sound {fns : FnTable} {callee : Nat} {fn : FnSpec}
    {args : List (ArgLabel × Expr)} {env : Nat → OptInterval} {cEnv : Nat → Int}
    {d : Nat} {v : Int} {civ : Interval}
    (hMod : checkModuleS9 fns = true)
    (hDefs : ModuleDefaultsSound fns)
    (hFn : fns[callee]? = some fn)
    (hIsConst : fn.isConst = true)
    (hCiv : fn.constRetIv = some civ)
    (hEnv : EnvSound env cEnv)
    (hChk : checkExprCalls fns env (.directCall callee args) = true)
    (hEval : evalExprConcrete fns d cEnv (.directCall callee args) = some v) :
    civ.contains v := by
  have hMem := evalExprIv_sound hMod hDefs hEnv hChk hEval
  simp only [checkExprCalls, hFn, Bool.and_eq_true] at hChk
  simp only [evalExprIv, hFn, hIsConst, hChk.2, Bool.and_self, ↓reduceIte, hCiv] at hMem
  exact hMem

/-- Master S9 No-Range-Bypass Theorem:
    Across ALL S9 remaining call forms — named/punned arguments mapped by label via
    `plan_static_call_arg_slots`/`plan_call_arg_slots`, omitted parameters filled by
    verified default-expression intervals, UFCS method calls (`recv.f(args)`),
    recursive calls (to arbitrary depth `d`), and compile-time const calls —
    whenever a module passes `checkModuleS9` with sound default expressions:
    1. `planStaticCallArgSlots` agrees identically with `planCallArgSlots` on every valid call.
    2. For every function `fn` invoked with in-range arguments, NO nested call at ANY depth `d`
       can ever deliver an out-of-range concrete value to ANY `int[lo..=hi]` formal parameter.
    3. Every concrete return value strictly satisfies `fn.retBound` (and `fn.constRetIv` for
       verified const functions). -/
theorem master_s9_no_range_bypass {fns : FnTable}
    (hMod : checkModuleS9 fns = true)
    (hDefs : ModuleDefaultsSound fns) :
    (∀ (names : List String) (defs : List Bool) (labels : List ArgLabel) (plan : ArgMapPlan),
      planCallArgSlots names defs labels = .ok plan →
      ∃ plan', planStaticCallArgSlots names labels = .ok plan' ∧
               plan'.slotFromArg = plan.slotFromArg ∧
               plan'.argToSlot = plan.argToSlot) ∧
    (∀ fn ∈ fns, ∀ cEnv,
      (∀ p ps, fn.params[p]? = some ps → valSatisfiesBound (cEnv p) ps.bound) →
      ∀ d,
        AllCallsInRange fns d cEnv fn.body ∧
        (∀ v, evalExprConcrete fns d cEnv fn.body = some v →
          valSatisfiesBound v fn.retBound ∧
          (fn.isConst = true → ∀ civ, fn.constRetIv = some civ → civ.contains v))) := by
  refine ⟨fun _ _ _ _ hOk => planStaticCallArgSlots_agrees_with_planCallArgSlots hOk, ?_⟩
  intro fn hIn cEnv hEntry d
  have ⟨hBodyChk, hRetSat, hConstSat⟩ := checkModuleS9_fn hMod hIn
  have hEnv := envSound_of_paramBounds hEntry
  have ⟨hIv, hSafe⟩ := s9_depth_induction hMod hDefs d (paramEnvOf fn.params) cEnv fn.body hEnv hBodyChk
  refine ⟨hSafe, ?_⟩
  intro v hEval
  have hMem := hIv v hEval
  refine ⟨optInterval_satisfiesBound_sound hRetSat hMem, ?_⟩
  intro hIsConst civ hCiv
  exact optInterval_inRange_sound (hConstSat hIsConst civ hCiv) hMem

end ZedVerify.Stage1S9NamedDefaultUfcsRangeSound
