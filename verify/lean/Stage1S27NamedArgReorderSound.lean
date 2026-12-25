/-
  Wave 39 — Stage 1 S27 Named-Argument Evaluation-Order-Preserving Permutation,
  Default-Fill & Facet-Pairing Soundness Proof (`w39_lean_s27_named_arg_reorder_sound`).

  Formally models `zed/selfhost/stage1_driver/call_arg_reorder.zed` (`plan_call_arg_slots`,
  `plan_method_call_arg_slots`, `reorder_arg_words`, `arg_to_param_index`, `slot_to_arg_index`,
  `missing_default_slots`, `find_param_index`, `validate_missing_slots`):

  1. **Bijection, Uniqueness & Cardinality Conservation**:
     - `plan_call_arg_slots` returns `ArgMapPlan` whose `slotFromArg` and `argToSlot` form an
       exact bijection between written argument indices `{0 .. argc - 1}` and provided formal
       parameter slots `{p < nparams | slotFromArg[p] ≠ none}`.
     - `argToSlot` is strictly injective (no two written arguments target the same parameter).
     - `slotFromArg` is strictly injective on provided slots (no two parameters read the same
       written argument).
     - Cardinality conservation: `argc + plan.defaultCount = paramNames.length`, hence
       `argc ≤ paramNames.length`; when `defaultCount = 0`, the mapping is a full permutation.
     - `needsReorder = false` iff every written argument `k` targets slot `k` (identity prefix).
  2. **Evaluation-Order Preservation & Default-Fill Soundness**:
     - Modeling stateful call-site argument evaluation `evalWrittenOrder` with observable side-effect
       traces, `evalAndReorderCall` ALWAYS produces the exact written-order side-effect trace
       (`0 .. argc - 1`), invariant under arbitrary named-argument permutations.
     - Every provided parameter slot `p` receives the exact evaluated value `evalWords[k]` of its
       unique written argument `k` (`argToSlot[k] = p`).
     - Every omitted parameter slot `p` has `slotHasDefault hasDefault p = true` and receives
       `defaultWords[p]`; `missingDefaultSlots` enumerates them in ascending declaration order.
  3. **Static Facet-Check Pairing Soundness (`unit` / `taint` / `range`)**:
     - Checking each written argument `i` against `paramFacets[argToSlot[i]]` (via
       `arg_to_param_index`) plus each defaulted parameter against `paramFacets[p]` guarantees
       every formal parameter `p < nparams` in the reordered call frame satisfies `paramFacets[p]`.
  4. **Fail-Closed Rejection Completeness**:
     - Proves `planCallArgSlots` rejects positional-after-named (`E_CALL_POS_AFTER_NAMED`),
       arity overflow (`E_CALL_ARITY`), unknown/wildcard labels (`E_CALL_UNKNOWN_ARG`),
       duplicate bindings (named+named and positional+named, `E_CALL_DUP_ARG`), and missing
       required parameters (`E_CALL_MISSING_ARG`), plus UFCS/method receiver slot-0 protection.
  5. **Executable Constructive Negative-Control Counterexamples**:
     - Demonstrates concretely what breaks when each guard is omitted (parameter-order evaluation
       corrupting side-effect traces, raw-position facet checking, omitting `seenNamed`,
       omitting duplicate-slot checks, wildcard `_` labels, omitting default validation, arity
       overflow, and receiver collision).

  Standalone zero-trust Lean 4.36 proof (zero imports, zero unfinished proofs, zero custom axioms).
-/

namespace ZedVerify.Stage1S27NamedArgReorderSound

/-! ============================================================================
    PART 1: CORE DATA TYPES & PLANNER MODEL (`call_arg_reorder.zed`)
    ============================================================================ -/

/-- Fail-closed diagnostic error codes emitted by `plan_call_arg_slots`. -/
inductive PlanError where
  | posAfterNamed
  | arity
  | unknownArg (label : String)
  | dupArg (label : String)
  | missingArg (paramName : String)
  deriving DecidableEq, Repr

/-- Validated call-argument permutation and default-fill plan (`ArgMapPlan`).
    - `slotFromArg[p] = some i` means formal parameter `p` is supplied by written argument `i`;
      `slotFromArg[p] = none` corresponds to sentinel `-1` (omitted defaulted slot).
    - `argToSlot[i] = p` means written argument `i` binds formal parameter `p`.
    - `needsReorder = true` iff some written argument `i` binds `p ≠ i`.
    - `defaultCount` is the number of `none` entries in `slotFromArg`. -/
structure ArgMapPlan where
  slotFromArg : List (Option Nat)
  argToSlot : List Nat
  needsReorder : Bool
  defaultCount : Nat
  deriving DecidableEq, Repr

/-- Returns `true` iff parameter index `p` is marked as having a default value (`slot_has_default`). -/
def slotHasDefault (hasDefault : List Bool) (p : Nat) : Bool :=
  match hasDefault[p]? with
  | some b => b
  | none => false

/-- Linear scan for the first parameter index matching `label`, starting at `idx`. -/
def findParamIndexAux : List String → String → Nat → Option Nat
  | [], _, _ => none
  | nm :: rest, lbl, idx =>
      if nm == lbl then some idx else findParamIndexAux rest lbl (idx + 1)

/-- Finds the formal parameter index matching named argument `label`, or `none` if unknown.
    Empty string `""` (positional sentinel) and `"_"` (wildcard) are never valid named labels
    (`find_param_index`). -/
def findParamIndex (paramNames : List String) (label : String) : Option Nat :=
  if label == "" || label == "_" then none
  else findParamIndexAux paramNames label 0

/-- Verifies every unbound parameter slot in `slots` has a default in `hasDefault`,
    returning the count of defaulted slots or `PlanError.missingArg` (`validate_missing_slots`). -/
def validateMissingSlotsAux
    (paramNames : List String) (hasDefault : List Bool) (slots : List (Option Nat))
    (p : Nat) (defCnt : Nat) : Except PlanError Nat :=
  if h : p < paramNames.length then
    match slots[p]? with
    | some (some _) => validateMissingSlotsAux paramNames hasDefault slots (p + 1) defCnt
    | _ =>
        if slotHasDefault hasDefault p then
          validateMissingSlotsAux paramNames hasDefault slots (p + 1) (defCnt + 1)
        else
          Except.error (.missingArg (paramNames[p]'h))
  else
    Except.ok defCnt
termination_by paramNames.length - p

def validateMissingSlots
    (paramNames : List String) (hasDefault : List Bool) (slots : List (Option Nat)) :
    Except PlanError Nat :=
  validateMissingSlotsAux paramNames hasDefault slots 0 0

/-- Mutable loop accumulator inside `plan_call_arg_slots`. -/
structure PlanState where
  slots : List (Option Nat)
  argMap : List Nat
  nextPos : Nat
  seenNamed : Bool
  needsReorder : Bool
  deriving DecidableEq, Repr

/-- Initial loop state before processing written argument `0`. -/
def initPlanState (nparams : Nat) : PlanState :=
  { slots := List.replicate nparams none
    argMap := []
    nextPos := 0
    seenNamed := false
    needsReorder := false }

/-- Single iteration of `plan_call_arg_slots` for written argument index `i` with label `lbl`. -/
def planStep
    (paramNames : List String) (i : Nat) (lbl : String) (st : PlanState) :
    Except PlanError PlanState :=
  if lbl == "" then
    if st.seenNamed then
      Except.error .posAfterNamed
    else if st.nextPos ≥ paramNames.length then
      Except.error .arity
    else
      Except.ok
        { slots := st.slots.set st.nextPos (some i)
          argMap := st.argMap ++ [st.nextPos]
          nextPos := st.nextPos + 1
          seenNamed := false
          needsReorder := st.needsReorder || (st.nextPos != i) }
  else
    match findParamIndex paramNames lbl with
    | none => Except.error (.unknownArg lbl)
    | some p =>
        match st.slots[p]? with
        | some (some _) => Except.error (.dupArg lbl)
        | _ =>
            Except.ok
              { slots := st.slots.set p (some i)
                argMap := st.argMap ++ [p]
                nextPos := st.nextPos
                seenNamed := true
                needsReorder := st.needsReorder || (p != i) }

/-- Loop over `argLabels` starting at written index `i`. -/
def planLoop
    (paramNames : List String) (argLabels : List String) (i : Nat) (st : PlanState) :
    Except PlanError PlanState :=
  if h : i < argLabels.length then
    match planStep paramNames i (argLabels[i]'h) st with
    | Except.error e => Except.error e
    | Except.ok st' => planLoop paramNames argLabels (i + 1) st'
  else
    Except.ok st
termination_by argLabels.length - i

/-- Plans formal parameter slot bindings for a call with declared `paramNames`,
    per-parameter default flags `hasDefault`, and written call-site `argLabels`
    (`plan_call_arg_slots`). -/
def planCallArgSlots
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String) :
    Except PlanError ArgMapPlan :=
  match planLoop paramNames argLabels 0 (initPlanState paramNames.length) with
  | Except.error e => Except.error e
  | Except.ok st =>
      match validateMissingSlots paramNames hasDefault st.slots with
      | Except.error e => Except.error e
      | Except.ok defCnt =>
          Except.ok
            { slotFromArg := st.slots
              argToSlot := st.argMap
              needsReorder := st.needsReorder
              defaultCount := defCnt }

/-- Plans formal parameter slot bindings for a method or UFCS call where the receiver
    occupies implicit positional argument `0` (`""`) ahead of explicit `argLabels`
    (`plan_method_call_arg_slots`). -/
def planMethodCallArgSlots
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String) :
    Except PlanError ArgMapPlan :=
  planCallArgSlots paramNames hasDefault ("" :: argLabels)

/-- Permutes written-order evaluated argument words `evalWords` into formal parameter order
    according to `plan`, filling each omitted slot (`none`) from `defaultWords[p]`
    (`reorder_arg_words`). -/
def reorderArgWordsAux
    (slots : List (Option Nat)) (evalWords : List Int) (defaultWords : List Int)
    (p : Nat) : List Int :=
  match slots with
  | [] => []
  | src :: rest =>
      let w :=
        match src with
        | some i => (evalWords[i]?).getD 0
        | none => (defaultWords[p]?).getD 0
      w :: reorderArgWordsAux rest evalWords defaultWords (p + 1)

def reorderArgWords (plan : ArgMapPlan) (evalWords : List Int) (defaultWords : List Int) :
    List Int :=
  reorderArgWordsAux plan.slotFromArg evalWords defaultWords 0

/-- Returns the true formal parameter index `p` bound by written argument `argIdx`
    (`arg_to_param_index`). -/
def argToParamIndex (plan : ArgMapPlan) (argIdx : Nat) : Option Nat :=
  plan.argToSlot[argIdx]?

/-- Returns the written argument index supplying formal parameter `slotIdx`, or `none`
    if defaulted or out of bounds (`slot_to_arg_index`). -/
def slotToArgIndex (plan : ArgMapPlan) (slotIdx : Nat) : Option Nat :=
  match plan.slotFromArg[slotIdx]? with
  | some (some k) => some k
  | _ => none

/-- Returns formal parameter slot indices in declaration order whose values must be filled
    from defaults (`missing_default_slots`). -/
def missingDefaultSlotsAux (slots : List (Option Nat)) (p : Nat) : List Nat :=
  match slots with
  | [] => []
  | none :: rest => p :: missingDefaultSlotsAux rest (p + 1)
  | some _ :: rest => missingDefaultSlotsAux rest (p + 1)

def missingDefaultSlots (plan : ArgMapPlan) : List Nat :=
  missingDefaultSlotsAux plan.slotFromArg 0

/-! ============================================================================
    PART 2: HELPER LEMMAS ON `findParamIndex` & `List.set`
    ============================================================================ -/

theorem findParamIndexAux_ge (params : List String) (lbl : String) (idx p : Nat)
    (h : findParamIndexAux params lbl idx = some p) : idx ≤ p := by
  induction params generalizing idx with
  | nil => simp [findParamIndexAux] at h
  | cons nm rest ih =>
      simp only [findParamIndexAux] at h
      split at h
      · cases h; exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ idx) (ih (idx + 1) h)

theorem findParamIndexAux_lt (params : List String) (lbl : String) (idx p : Nat)
    (h : findParamIndexAux params lbl idx = some p) : p < idx + params.length := by
  induction params generalizing idx with
  | nil => simp [findParamIndexAux] at h
  | cons nm rest ih =>
      simp only [findParamIndexAux] at h
      split at h
      · cases h; simp
      · have hlt := ih (idx + 1) h
        simp only [List.length_cons]
        omega

theorem findParamIndexAux_get (params : List String) (lbl : String) (idx p : Nat)
    (h : findParamIndexAux params lbl idx = some p) :
    params[p - idx]? = some lbl := by
  induction params generalizing idx with
  | nil => simp [findParamIndexAux] at h
  | cons nm rest ih =>
      simp only [findParamIndexAux] at h
      split at h
      · rename_i heq
        cases h
        have hstr : nm = lbl := beq_iff_eq.mp heq
        simp [hstr]
      · have hge := findParamIndexAux_ge rest lbl (idx + 1) p h
        have hpos : p - idx = (p - (idx + 1)) + 1 := by omega
        rw [hpos, List.getElem?_cons_succ]
        exact ih (idx + 1) h

theorem findParamIndexAux_none_forall (params : List String) (lbl : String) (idx : Nat)
    (h : findParamIndexAux params lbl idx = none) :
    ∀ (k : Nat), params[k]? ≠ some lbl := by
  induction params generalizing idx with
  | nil => intro k; simp
  | cons nm rest ih =>
      simp only [findParamIndexAux] at h
      split at h
      · cases h
      · rename_i hne
        intro k
        cases k with
        | zero =>
            simp only [List.getElem?_cons_zero, ne_eq, Option.some.injEq]
            intro heq
            exact hne (beq_iff_eq.mpr heq)
        | succ k' =>
            simp only [List.getElem?_cons_succ]
            exact ih (idx + 1) h k'

theorem findParamIndex_lt (paramNames : List String) (lbl : String) (p : Nat)
    (h : findParamIndex paramNames lbl = some p) : p < paramNames.length := by
  unfold findParamIndex at h
  split at h
  · cases h
  · have hlt := findParamIndexAux_lt paramNames lbl 0 p h
    omega

theorem findParamIndex_get (paramNames : List String) (lbl : String) (p : Nat)
    (h : findParamIndex paramNames lbl = some p) : paramNames[p]? = some lbl := by
  unfold findParamIndex at h
  split at h
  · cases h
  · have hg := findParamIndexAux_get paramNames lbl 0 p h
    simpa using hg

theorem findParamIndex_ne_empty_wildcard (paramNames : List String) (lbl : String) (p : Nat)
    (h : findParamIndex paramNames lbl = some p) : lbl ≠ "" ∧ lbl ≠ "_" := by
  unfold findParamIndex at h
  split at h
  · cases h
  · rename_i hcond
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hcond
    exact hcond

theorem findParamIndex_none_of_empty (paramNames : List String) :
    findParamIndex paramNames "" = none := by
  simp [findParamIndex]

theorem findParamIndex_none_of_wildcard (paramNames : List String) :
    findParamIndex paramNames "_" = none := by
  simp [findParamIndex]

theorem findParamIndex_none_forall (paramNames : List String) (lbl : String)
    (h1 : lbl ≠ "") (h2 : lbl ≠ "_") (h : findParamIndex paramNames lbl = none) :
    ∀ (p : Nat), paramNames[p]? ≠ some lbl := by
  unfold findParamIndex at h
  have hcond : (lbl == "" || lbl == "_") = false := by
    simp [h1, h2]
  rw [hcond] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact findParamIndexAux_none_forall paramNames lbl 0 h

/-! ============================================================================
    PART 3: LOOP INVARIANT & BIJECTION / UNIQUENESS / CARDINALITY PROOFS
    ============================================================================ -/

/-- Structural and relational invariant maintained across every step `i` of `planLoop`. -/
structure PlanInv (paramNames : List String) (argLabels : List String) (i : Nat)
    (st : PlanState) : Prop where
  slotsLen : st.slots.length = paramNames.length
  argMapLen : st.argMap.length = i
  nextPosLeI : st.nextPos ≤ i
  nextPosLeParams : st.nextPos ≤ paramNames.length
  noNamedPrefix :
    st.seenNamed = false →
      st.nextPos = i ∧
      (∀ p, p < i → st.slots[p]? = some (some p)) ∧
      (∀ p, i ≤ p → p < paramNames.length → st.slots[p]? = some none)
  argMapRange :
    ∀ k p, k < i → st.argMap[k]? = some p → p < paramNames.length
  slotsRange :
    ∀ p k, p < paramNames.length → st.slots[p]? = some (some k) → k < i
  forwardRT :
    ∀ k p, k < i → st.argMap[k]? = some p → st.slots[p]? = some (some k)
  backwardRT :
    ∀ p k, p < paramNames.length → st.slots[p]? = some (some k) → st.argMap[k]? = some p
  needsReorderIff :
    st.needsReorder = true ↔ ∃ k p, k < i ∧ st.argMap[k]? = some p ∧ p ≠ k
  labelBind :
    ∀ k p, k < i → st.argMap[k]? = some p →
      (argLabels[k]? = some "" ∧ p = k) ∨
      (∃ lbl, argLabels[k]? = some lbl ∧ findParamIndex paramNames lbl = some p)
  seenNamedIff :
    st.seenNamed = true ↔ ∃ k, k < i ∧ argLabels[k]? ≠ some ""

theorem initPlanState_inv (paramNames argLabels : List String) :
    PlanInv paramNames argLabels 0 (initPlanState paramNames.length) := by
  refine
    { slotsLen := by simp [initPlanState]
      argMapLen := by simp [initPlanState]
      nextPosLeI := Nat.le_refl 0
      nextPosLeParams := Nat.zero_le _
      noNamedPrefix := ?_
      argMapRange := ?_
      slotsRange := ?_
      forwardRT := ?_
      backwardRT := ?_
      needsReorderIff := ?_
      labelBind := ?_
      seenNamedIff := ?_ }
  · intro _
    refine ⟨rfl, ?_, ?_⟩
    · intro p hp; omega
    · intro p _ hlt
      simp [initPlanState, hlt]
  · intro k _ hk; omega
  · intro p k hlt hs
    simp [initPlanState, hlt] at hs
  · intro k _ hk; omega
  · intro p k hlt hs
    simp [initPlanState, hlt] at hs
  · simp [initPlanState]
  · intro k _ hk; omega
  · simp [initPlanState]

/-- Helper: `List.getElem?` on `xs ++ [v]` at index `k < xs.length` vs `k = xs.length`. -/
theorem getElem?_append_singleton_lt {α : Type} (xs : List α) (v : α) (k : Nat)
    (hk : k < xs.length) : (xs ++ [v])[k]? = xs[k]? := by
  rw [List.getElem?_append_left hk]

theorem getElem?_append_singleton_eq {α : Type} (xs : List α) (v : α) :
    (xs ++ [v])[xs.length]? = some v := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- Helper: `List.getElem?` on `xs.set p v` when `p < xs.length`. -/
theorem getElem?_set_eq {α : Type} (xs : List α) (p : Nat) (v : α) (hp : p < xs.length) :
    (xs.set p v)[p]? = some v := by
  simp [hp]

theorem getElem?_set_ne {α : Type} (xs : List α) (p q : Nat) (v : α) (hne : p ≠ q) :
    (xs.set p v)[q]? = xs[q]? := by
  rw [List.getElem?_set_ne hne]

/-- Preservation of `PlanInv` across a single successful `planStep`. -/
theorem planStep_preserves_inv
    (paramNames argLabels : List String) (i : Nat) (hi : i < argLabels.length)
    (st st' : PlanState)
    (hinv : PlanInv paramNames argLabels i st)
    (hstep : planStep paramNames i (argLabels[i]'hi) st = Except.ok st') :
    PlanInv paramNames argLabels (i + 1) st' := by
  unfold planStep at hstep
  by_cases hlbl : (argLabels[i]'hi == "") = true
  · -- Positional argument branch
    have hlblEq : argLabels[i]'hi = "" := beq_iff_eq.mp hlbl
    have hlblSome : argLabels[i]? = some "" := by
      rw [List.getElem?_eq_getElem hi, hlblEq]
    simp only [hlbl, ↓reduceIte] at hstep
    by_cases hsn : st.seenNamed = true
    · simp only [hsn, ↓reduceIte] at hstep; cases hstep
    · have hsnFalse : st.seenNamed = false := Bool.eq_false_iff.mpr hsn
      simp only [hsnFalse, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hge : st.nextPos ≥ paramNames.length
      · simp only [hge, ↓reduceIte] at hstep; cases hstep
      · simp only [hge, ↓reduceIte] at hstep
        cases hstep
        have hltParams : st.nextPos < paramNames.length := Nat.lt_of_not_le hge
        have hltSlots : st.nextPos < st.slots.length := by rw [hinv.slotsLen]; exact hltParams
        have ⟨hnpEq, hprefFilled, hprefNone⟩ := hinv.noNamedPrefix hsnFalse
        refine
          { slotsLen := by simp [hinv.slotsLen]
            argMapLen := by simp [hinv.argMapLen]
            nextPosLeI := by dsimp only; omega
            nextPosLeParams := by dsimp only; omega
            noNamedPrefix := ?_
            argMapRange := ?_
            slotsRange := ?_
            forwardRT := ?_
            backwardRT := ?_
            needsReorderIff := ?_
            labelBind := ?_
            seenNamedIff := ?_ }
        · intro _
          dsimp only
          refine ⟨by omega, ?_, ?_⟩
          · intro p hp
            by_cases hpeq : p = i
            · subst hpeq
              rw [hnpEq]
              exact getElem?_set_eq st.slots p (some p) (by rw [← hnpEq]; exact hltSlots)
            · have hplt : p < i := by omega
              rw [getElem?_set_ne st.slots st.nextPos p (some i) (by omega)]
              exact hprefFilled p hplt
          · intro p hge' hlt'
            rw [getElem?_set_ne st.slots st.nextPos p (some i) (by omega)]
            exact hprefNone p (by omega) hlt'
        · intro k p hk hget
          dsimp only at hget
          by_cases hkeq : k = i
          · subst hkeq
            rw [← hinv.argMapLen, getElem?_append_singleton_eq] at hget
            cases hget
            exact hltParams
          · have hklt : k < i := by omega
            rw [getElem?_append_singleton_lt st.argMap st.nextPos k (by rw [hinv.argMapLen]; exact hklt)] at hget
            exact hinv.argMapRange k p hklt hget
        · intro p k hltp hs
          dsimp only at hs
          by_cases hpeq : st.nextPos = p
          · subst hpeq
            rw [getElem?_set_eq st.slots st.nextPos (some i) hltSlots] at hs
            cases hs; omega
          · rw [getElem?_set_ne st.slots st.nextPos p (some i) hpeq] at hs
            have := hinv.slotsRange p k hltp hs
            omega
        · intro k p hk hget
          dsimp only at hget ⊢
          by_cases hkeq : k = i
          · subst hkeq
            rw [← hinv.argMapLen, getElem?_append_singleton_eq] at hget
            cases hget
            exact getElem?_set_eq st.slots st.nextPos (some k) hltSlots
          · have hklt : k < i := by omega
            rw [getElem?_append_singleton_lt st.argMap st.nextPos k (by rw [hinv.argMapLen]; exact hklt)] at hget
            have hne : st.nextPos ≠ p := by
              intro heq
              subst heq
              have hf := hinv.forwardRT k st.nextPos hklt hget
              have hn := hprefNone st.nextPos (by omega) hltParams
              rw [hn] at hf
              cases hf
            rw [getElem?_set_ne st.slots st.nextPos p (some i) hne]
            exact hinv.forwardRT k p hklt hget
        · intro p k hltp hs
          dsimp only at hs ⊢
          by_cases hpeq : st.nextPos = p
          · subst hpeq
            rw [getElem?_set_eq st.slots st.nextPos (some i) hltSlots] at hs
            cases hs
            rw [← hinv.argMapLen, getElem?_append_singleton_eq]
          · rw [getElem?_set_ne st.slots st.nextPos p (some i) hpeq] at hs
            have hklt := hinv.slotsRange p k hltp hs
            rw [getElem?_append_singleton_lt st.argMap st.nextPos k (by rw [hinv.argMapLen]; exact hklt)]
            exact hinv.backwardRT p k hltp hs
        · dsimp only
          simp only [Bool.or_eq_true, bne_iff_ne]
          constructor
          · intro hor
            rcases hor with hnr | hne
            · obtain ⟨k, p, hk, hget, hpne⟩ := hinv.needsReorderIff.mp hnr
              refine ⟨k, p, by omega, ?_, hpne⟩
              rw [getElem?_append_singleton_lt st.argMap st.nextPos k (by rw [hinv.argMapLen]; exact hk)]
              exact hget
            · exact absurd hnpEq hne
          · rintro ⟨k, p, hk, hget, hpne⟩
            by_cases hkeq : k = i
            · subst hkeq
              rw [← hinv.argMapLen, getElem?_append_singleton_eq] at hget
              cases hget
              exact absurd hnpEq hpne
            · have hklt : k < i := by omega
              rw [getElem?_append_singleton_lt st.argMap st.nextPos k (by rw [hinv.argMapLen]; exact hklt)] at hget
              exact Or.inl (hinv.needsReorderIff.mpr ⟨k, p, hklt, hget, hpne⟩)
        · intro k p hk hget
          dsimp only at hget
          by_cases hkeq : k = i
          · subst hkeq
            rw [← hinv.argMapLen, getElem?_append_singleton_eq] at hget
            cases hget
            exact Or.inl ⟨hlblSome, hnpEq⟩
          · have hklt : k < i := by omega
            rw [getElem?_append_singleton_lt st.argMap st.nextPos k (by rw [hinv.argMapLen]; exact hklt)] at hget
            exact hinv.labelBind k p hklt hget
        · dsimp only
          simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro k hk hne
          by_cases hkeq : k = i
          · subst hkeq; exact hne hlblSome
          · have hklt : k < i := by omega
            have hcontra := hinv.seenNamedIff.mpr ⟨k, hklt, hne⟩
            rw [hsnFalse] at hcontra
            cases hcontra
  · -- Named argument branch
    have hlblNe : argLabels[i]'hi ≠ "" := fun heq => hlbl (beq_iff_eq.mpr heq)
    have hlblSome : argLabels[i]? = some (argLabels[i]'hi) := List.getElem?_eq_getElem hi
    simp only [hlbl] at hstep
    cases hfp : findParamIndex paramNames (argLabels[i]'hi) with
    | none =>
        rw [hfp] at hstep; cases hstep
    | some p =>
        rw [hfp] at hstep
        dsimp only at hstep
        have hltp : p < paramNames.length := findParamIndex_lt paramNames (argLabels[i]'hi) p hfp
        have hltSlots : p < st.slots.length := by rw [hinv.slotsLen]; exact hltp
        cases hslot : st.slots[p]? with
        | none =>
            have : st.slots[p]? = some (st.slots[p]'hltSlots) := List.getElem?_eq_getElem hltSlots
            rw [this] at hslot; cases hslot
        | some opt =>
            cases opt with
            | some prev =>
                rw [hslot] at hstep; cases hstep
            | none =>
                rw [hslot] at hstep
                dsimp only at hstep
                cases hstep
                refine
                  { slotsLen := by simp [hinv.slotsLen]
                    argMapLen := by simp [hinv.argMapLen]
                    nextPosLeI := by dsimp only; have := hinv.nextPosLeI; omega
                    nextPosLeParams := hinv.nextPosLeParams
                    noNamedPrefix := by intro h; cases h
                    argMapRange := ?_
                    slotsRange := ?_
                    forwardRT := ?_
                    backwardRT := ?_
                    needsReorderIff := ?_
                    labelBind := ?_
                    seenNamedIff := ?_ }
                · intro k q hk hget
                  dsimp only at hget
                  by_cases hkeq : k = i
                  · subst hkeq
                    rw [← hinv.argMapLen, getElem?_append_singleton_eq] at hget
                    cases hget; exact hltp
                  · have hklt : k < i := by omega
                    rw [getElem?_append_singleton_lt st.argMap p k (by rw [hinv.argMapLen]; exact hklt)] at hget
                    exact hinv.argMapRange k q hklt hget
                · intro q k hltq hs
                  dsimp only at hs
                  by_cases hpeq : p = q
                  · subst hpeq
                    rw [getElem?_set_eq st.slots p (some i) hltSlots] at hs
                    cases hs; omega
                  · rw [getElem?_set_ne st.slots p q (some i) hpeq] at hs
                    have := hinv.slotsRange q k hltq hs
                    omega
                · intro k q hk hget
                  dsimp only at hget ⊢
                  by_cases hkeq : k = i
                  · subst hkeq
                    rw [← hinv.argMapLen, getElem?_append_singleton_eq] at hget
                    cases hget
                    exact getElem?_set_eq st.slots p (some k) hltSlots
                  · have hklt : k < i := by omega
                    rw [getElem?_append_singleton_lt st.argMap p k (by rw [hinv.argMapLen]; exact hklt)] at hget
                    have hne : p ≠ q := by
                      intro heq
                      subst heq
                      have hf := hinv.forwardRT k p hklt hget
                      rw [hslot] at hf
                      cases hf
                    rw [getElem?_set_ne st.slots p q (some i) hne]
                    exact hinv.forwardRT k q hklt hget
                · intro q k hltq hs
                  dsimp only at hs ⊢
                  by_cases hpeq : p = q
                  · subst hpeq
                    rw [getElem?_set_eq st.slots p (some i) hltSlots] at hs
                    cases hs
                    rw [← hinv.argMapLen, getElem?_append_singleton_eq]
                  · rw [getElem?_set_ne st.slots p q (some i) hpeq] at hs
                    have hklt := hinv.slotsRange q k hltq hs
                    rw [getElem?_append_singleton_lt st.argMap p k (by rw [hinv.argMapLen]; exact hklt)]
                    exact hinv.backwardRT q k hltq hs
                · dsimp only
                  simp only [Bool.or_eq_true, bne_iff_ne]
                  constructor
                  · intro hor
                    rcases hor with hnr | hne
                    · obtain ⟨k, q, hk, hget, hqne⟩ := hinv.needsReorderIff.mp hnr
                      refine ⟨k, q, by omega, ?_, hqne⟩
                      rw [getElem?_append_singleton_lt st.argMap p k (by rw [hinv.argMapLen]; exact hk)]
                      exact hget
                    · refine ⟨i, p, Nat.lt_succ_self i, ?_, hne⟩
                      rw [← hinv.argMapLen, getElem?_append_singleton_eq]
                  · rintro ⟨k, q, hk, hget, hqne⟩
                    by_cases hkeq : k = i
                    · subst hkeq
                      rw [← hinv.argMapLen, getElem?_append_singleton_eq] at hget
                      cases hget
                      exact Or.inr hqne
                    · have hklt : k < i := by omega
                      rw [getElem?_append_singleton_lt st.argMap p k (by rw [hinv.argMapLen]; exact hklt)] at hget
                      exact Or.inl (hinv.needsReorderIff.mpr ⟨k, q, hklt, hget, hqne⟩)
                · intro k q hk hget
                  dsimp only at hget
                  by_cases hkeq : k = i
                  · subst hkeq
                    rw [← hinv.argMapLen, getElem?_append_singleton_eq] at hget
                    cases hget
                    exact Or.inr ⟨argLabels[k]'hi, hlblSome, hfp⟩
                  · have hklt : k < i := by omega
                    rw [getElem?_append_singleton_lt st.argMap p k (by rw [hinv.argMapLen]; exact hklt)] at hget
                    exact hinv.labelBind k q hklt hget
                · dsimp only
                  simp only [true_iff]
                  refine ⟨i, Nat.lt_succ_self i, ?_⟩
                  rw [hlblSome]
                  intro heq
                  exact hlblNe (Option.some.inj heq)

/-- Induction over `planLoop`: if `planLoop` succeeds from `i ≤ argLabels.length`,
    `PlanInv` holds at `argLabels.length`. -/
theorem planLoop_inv_of_le
    (paramNames argLabels : List String) (i : Nat) (hle : i ≤ argLabels.length)
    (st stFinal : PlanState)
    (hinv : PlanInv paramNames argLabels i st)
    (hloop : planLoop paramNames argLabels i st = Except.ok stFinal) :
    PlanInv paramNames argLabels argLabels.length stFinal := by
  unfold planLoop at hloop
  split at hloop
  · rename_i hi
    cases hstep : planStep paramNames i (argLabels[i]'hi) st with
    | error e => rw [hstep] at hloop; cases hloop
    | ok st' =>
        rw [hstep] at hloop
        dsimp only at hloop
        have hinv' := planStep_preserves_inv paramNames argLabels i hi st st' hinv hstep
        exact planLoop_inv_of_le paramNames argLabels (i + 1) (by omega) st' stFinal hinv' hloop
  · rename_i hnot
    cases hloop
    have heq : i = argLabels.length := by omega
    subst heq
    exact hinv
termination_by argLabels.length - i

/-- Count of `none` entries in `slots` from index `p` onward. -/
def countNoneFrom (slots : List (Option Nat)) (p : Nat) : Nat :=
  ((slots.drop p).filter Option.isNone).length

theorem countNoneFrom_step (slots : List (Option Nat)) (p : Nat) (hp : p < slots.length) :
    countNoneFrom slots p =
      (if (slots[p]'hp).isNone then 1 else 0) + countNoneFrom slots (p + 1) := by
  unfold countNoneFrom
  have hdrop : slots.drop p = (slots[p]'hp) :: slots.drop (p + 1) := List.drop_eq_getElem_cons hp
  rw [hdrop, List.filter_cons]
  cases h : (slots[p]'hp).isNone <;> simp [Nat.add_comm]

theorem countNoneFrom_ge (slots : List (Option Nat)) (p : Nat) (hge : slots.length ≤ p) :
    countNoneFrom slots p = 0 := by
  unfold countNoneFrom
  rw [List.drop_eq_nil_of_le hge]
  rfl

/-- `validateMissingSlotsAux` soundness: every omitted slot from `p` onward has a default,
    and the returned `defCnt` equals `acc + countNoneFrom slots p`. -/
theorem validateMissingSlotsAux_sound
    (paramNames : List String) (hasDefault : List Bool) (slots : List (Option Nat))
    (hlen : slots.length = paramNames.length)
    (p acc defCnt : Nat)
    (hval : validateMissingSlotsAux paramNames hasDefault slots p acc = Except.ok defCnt) :
    (∀ q, p ≤ q → q < paramNames.length → slots[q]? = some none → slotHasDefault hasDefault q = true) ∧
    defCnt = acc + countNoneFrom slots p := by
  unfold validateMissingSlotsAux at hval
  split at hval
  · rename_i hp
    have hps : p < slots.length := by rw [hlen]; exact hp
    have hgetp : slots[p]? = some (slots[p]'hps) := List.getElem?_eq_getElem hps
    rw [hgetp] at hval
    cases hvalp : slots[p]'hps with
    | some k =>
        rw [hvalp] at hval
        dsimp only at hval
        have ⟨hrest, hcnt⟩ := validateMissingSlotsAux_sound paramNames hasDefault slots hlen (p + 1) acc defCnt hval
        refine ⟨?_, ?_⟩
        · intro q hge hlt hnone
          by_cases hqe : q = p
          · subst hqe
            rw [hgetp, hvalp] at hnone; cases hnone
          · exact hrest q (by omega) hlt hnone
        · rw [countNoneFrom_step slots p hps, hvalp]
          simp [hcnt]
    | none =>
        rw [hvalp] at hval
        dsimp only at hval
        by_cases hdef : slotHasDefault hasDefault p = true
        · simp only [hdef, ↓reduceIte] at hval
          have ⟨hrest, hcnt⟩ := validateMissingSlotsAux_sound paramNames hasDefault slots hlen (p + 1) (acc + 1) defCnt hval
          refine ⟨?_, ?_⟩
          · intro q hge hlt hnone
            by_cases hqe : q = p
            · subst hqe; exact hdef
            · exact hrest q (by omega) hlt hnone
          · rw [countNoneFrom_step slots p hps, hvalp]
            simp only [Option.isNone_none, ↓reduceIte]
            omega
        · simp only [hdef] at hval; cases hval
  · rename_i hnot
    cases hval
    refine ⟨?_, ?_⟩
    · intro q hge hlt; omega
    · rw [countNoneFrom_ge slots p (by omega)]
      omega
termination_by paramNames.length - p

/-- Helper: counting `none` entries decreases by 1 when setting a `none` slot to `some _`. -/
theorem countNone_set_from_none (slots : List (Option Nat)) (p k : Nat)
    (hp : p < slots.length) (hnone : slots[p]? = some none) :
    ((slots.set p (some k)).filter Option.isNone).length + 1 =
      (slots.filter Option.isNone).length := by
  induction slots generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
      cases p with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hnone
          subst hnone
          simp [List.set]
      | succ p' =>
          simp only [List.getElem?_cons_succ] at hnone
          simp only [List.length_cons] at hp
          have hlt' : p' < xs.length := by omega
          have ih' := ih p' hlt' hnone
          simp only [List.set, List.filter_cons]
          cases hx : x.isNone <;> simp <;> omega

/-- Loop invariant for cardinality: `i + countNone(st.slots) = paramNames.length`. -/
theorem planStep_countNone
    (paramNames argLabels : List String) (i : Nat) (hi : i < argLabels.length)
    (st st' : PlanState)
    (hinv : PlanInv paramNames argLabels i st)
    (hcard : i + (st.slots.filter Option.isNone).length = paramNames.length)
    (hstep : planStep paramNames i (argLabels[i]'hi) st = Except.ok st') :
    (i + 1) + (st'.slots.filter Option.isNone).length = paramNames.length := by
  unfold planStep at hstep
  by_cases hlbl : (argLabels[i]'hi == "") = true
  · simp only [hlbl, ↓reduceIte] at hstep
    by_cases hsn : st.seenNamed = true
    · simp only [hsn, ↓reduceIte] at hstep; cases hstep
    · have hsnFalse : st.seenNamed = false := Bool.eq_false_iff.mpr hsn
      simp only [hsnFalse, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hge : st.nextPos ≥ paramNames.length
      · simp only [hge, ↓reduceIte] at hstep; cases hstep
      · simp only [hge, ↓reduceIte] at hstep
        cases hstep
        dsimp only
        have hltParams : st.nextPos < paramNames.length := Nat.lt_of_not_le hge
        have hltSlots : st.nextPos < st.slots.length := by rw [hinv.slotsLen]; exact hltParams
        have ⟨hnpEq, _, hprefNone⟩ := hinv.noNamedPrefix hsnFalse
        have hnone := hprefNone st.nextPos (by omega) hltParams
        have hdec := countNone_set_from_none st.slots st.nextPos i hltSlots hnone
        omega
  · simp only [hlbl] at hstep
    cases hfp : findParamIndex paramNames (argLabels[i]'hi) with
    | none => rw [hfp] at hstep; cases hstep
    | some p =>
        rw [hfp] at hstep
        dsimp only at hstep
        have hltp : p < paramNames.length := findParamIndex_lt paramNames (argLabels[i]'hi) p hfp
        have hltSlots : p < st.slots.length := by rw [hinv.slotsLen]; exact hltp
        cases hslot : st.slots[p]? with
        | none =>
            have : st.slots[p]? = some (st.slots[p]'hltSlots) := List.getElem?_eq_getElem hltSlots
            rw [this] at hslot; cases hslot
        | some opt =>
            cases opt with
            | some _ => rw [hslot] at hstep; cases hstep
            | none =>
                rw [hslot] at hstep
                dsimp only at hstep
                cases hstep
                dsimp only
                have hdec := countNone_set_from_none st.slots p i hltSlots hslot
                omega

theorem planLoop_countNone
    (paramNames argLabels : List String) (i : Nat) (hle : i ≤ argLabels.length)
    (st stFinal : PlanState)
    (hinv : PlanInv paramNames argLabels i st)
    (hcard : i + (st.slots.filter Option.isNone).length = paramNames.length)
    (hloop : planLoop paramNames argLabels i st = Except.ok stFinal) :
    argLabels.length + (stFinal.slots.filter Option.isNone).length = paramNames.length := by
  unfold planLoop at hloop
  split at hloop
  · rename_i hi
    cases hstep : planStep paramNames i (argLabels[i]'hi) st with
    | error e => rw [hstep] at hloop; cases hloop
    | ok st' =>
        rw [hstep] at hloop
        dsimp only at hloop
        have hinv' := planStep_preserves_inv paramNames argLabels i hi st st' hinv hstep
        have hcard' := planStep_countNone paramNames argLabels i hi st st' hinv hcard hstep
        exact planLoop_countNone paramNames argLabels (i + 1) (by omega) st' stFinal hinv' hcard' hloop
  · rename_i hnot
    cases hloop
    have heq : i = argLabels.length := by omega
    subst heq
    exact hcard
termination_by argLabels.length - i

theorem replicate_none_filter_length (n : Nat) :
    ((List.replicate n (none : Option Nat)).filter Option.isNone).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ]

/-! ============================================================================
    PART 4: MASTER THEOREMS — BIJECTION, UNIQUENESS, CARDINALITY & NO-REORDER
    ============================================================================ -/

/-- **Master Theorem 1 (`plan_bijection_and_uniqueness_sound`)**:
    Whenever `planCallArgSlots paramNames hasDefault argLabels = Except.ok plan`, ALL of the
    following hold:
    1. `plan.slotFromArg.length = paramNames.length` and `plan.argToSlot.length = argLabels.length`.
    2. **Forward bijection**: every written argument `k < argLabels.length` maps to a unique
       in-bounds parameter `p < paramNames.length` such that `plan.slotFromArg[p]? = some (some k)`.
    3. **Backward bijection**: every provided parameter slot `p < paramNames.length` with
       `plan.slotFromArg[p]? = some (some k)` satisfies `k < argLabels.length` and
       `plan.argToSlot[k]? = some p`.
    4. **Uniqueness (injectivity of `argToSlot`)**: no two distinct written arguments bind the
       same formal parameter.
    5. **Uniqueness (injectivity of `slotFromArg` on provided slots)**: no two distinct formal
       parameters read the same written argument.
    6. **Default validity**: every omitted parameter slot `p` (`plan.slotFromArg[p]? = some none`)
       satisfies `slotHasDefault hasDefault p = true`.
    7. **Cardinality conservation**: `argLabels.length + plan.defaultCount = paramNames.length`. -/
theorem plan_bijection_and_uniqueness_sound
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (hok : planCallArgSlots paramNames hasDefault argLabels = Except.ok plan) :
    plan.slotFromArg.length = paramNames.length ∧
    plan.argToSlot.length = argLabels.length ∧
    (∀ k p, k < argLabels.length → plan.argToSlot[k]? = some p →
      p < paramNames.length ∧ plan.slotFromArg[p]? = some (some k)) ∧
    (∀ p k, p < paramNames.length → plan.slotFromArg[p]? = some (some k) →
      k < argLabels.length ∧ plan.argToSlot[k]? = some p) ∧
    (∀ k1 k2 p, k1 < argLabels.length → k2 < argLabels.length →
      plan.argToSlot[k1]? = some p → plan.argToSlot[k2]? = some p → k1 = k2) ∧
    (∀ p1 p2 k, p1 < paramNames.length → p2 < paramNames.length →
      plan.slotFromArg[p1]? = some (some k) → plan.slotFromArg[p2]? = some (some k) → p1 = p2) ∧
    (∀ p, p < paramNames.length → plan.slotFromArg[p]? = some none →
      slotHasDefault hasDefault p = true) ∧
    argLabels.length + plan.defaultCount = paramNames.length := by
  unfold planCallArgSlots at hok
  cases hloop : planLoop paramNames argLabels 0 (initPlanState paramNames.length) with
  | error e => rw [hloop] at hok; cases hok
  | ok st =>
      rw [hloop] at hok
      dsimp only at hok
      cases hval : validateMissingSlots paramNames hasDefault st.slots with
      | error e => rw [hval] at hok; cases hok
      | ok defCnt =>
          rw [hval] at hok
          dsimp only at hok
          cases hok
          have hinv := planLoop_inv_of_le paramNames argLabels 0 (Nat.zero_le _)
            (initPlanState paramNames.length) st (initPlanState_inv paramNames argLabels) hloop
          have hcard0 : 0 + ((initPlanState paramNames.length).slots.filter Option.isNone).length =
              paramNames.length := by
            simp [initPlanState]
          have hcard := planLoop_countNone paramNames argLabels 0 (Nat.zero_le _)
            (initPlanState paramNames.length) st (initPlanState_inv paramNames argLabels) hcard0 hloop
          have ⟨hdefOk, hdefCnt⟩ :=
            validateMissingSlotsAux_sound paramNames hasDefault st.slots hinv.slotsLen 0 0 defCnt hval
          have hcntEq : countNoneFrom st.slots 0 = (st.slots.filter Option.isNone).length := by
            simp [countNoneFrom]
          refine ⟨hinv.slotsLen, hinv.argMapLen, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro k p hk hget
            exact ⟨hinv.argMapRange k p hk hget, hinv.forwardRT k p hk hget⟩
          · intro p k hp hs
            exact ⟨hinv.slotsRange p k hp hs, hinv.backwardRT p k hp hs⟩
          · intro k1 k2 p hk1 hk2 h1 h2
            have hs1 := hinv.forwardRT k1 p hk1 h1
            have hs2 := hinv.forwardRT k2 p hk2 h2
            rw [hs1] at hs2
            cases hs2; rfl
          · intro p1 p2 k hp1 hp2 hs1 hs2
            have ha1 := hinv.backwardRT p1 k hp1 hs1
            have ha2 := hinv.backwardRT p2 k hp2 hs2
            rw [ha1] at ha2
            cases ha2; rfl
          · intro p hp hnone
            exact hdefOk p (Nat.zero_le p) hp hnone
          · dsimp only; omega

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.plan_bijection_and_uniqueness_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.plan_bijection_and_uniqueness_sound

/-- **Master Theorem 2 (`plan_full_arity_permutation`)**:
    When `plan.defaultCount = 0`, `argLabels.length = paramNames.length` and every parameter slot
    `p < paramNames.length` is provided by a unique written argument `k < argLabels.length`
    (a total permutation of `{0 .. nparams - 1}`). -/
theorem plan_full_arity_permutation
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (hok : planCallArgSlots paramNames hasDefault argLabels = Except.ok plan)
    (hnodef : plan.defaultCount = 0) :
    argLabels.length = paramNames.length ∧
    (∀ p, p < paramNames.length → ∃ k, k < argLabels.length ∧
      plan.slotFromArg[p]? = some (some k) ∧ plan.argToSlot[k]? = some p) := by
  unfold planCallArgSlots at hok
  cases hloop : planLoop paramNames argLabels 0 (initPlanState paramNames.length) with
  | error e => rw [hloop] at hok; cases hok
  | ok st =>
      rw [hloop] at hok
      dsimp only at hok
      cases hval : validateMissingSlots paramNames hasDefault st.slots with
      | error e => rw [hval] at hok; cases hok
      | ok defCnt =>
          rw [hval] at hok
          dsimp only at hok
          cases hok
          simp only at hnodef
          subst hnodef
          have hinv := planLoop_inv_of_le paramNames argLabels 0 (Nat.zero_le _)
            (initPlanState paramNames.length) st (initPlanState_inv paramNames argLabels) hloop
          have hcard0 : 0 + ((initPlanState paramNames.length).slots.filter Option.isNone).length =
              paramNames.length := by
            simp [initPlanState]
          have hcard := planLoop_countNone paramNames argLabels 0 (Nat.zero_le _)
            (initPlanState paramNames.length) st (initPlanState_inv paramNames argLabels) hcard0 hloop
          have ⟨_, hdefCnt⟩ :=
            validateMissingSlotsAux_sound paramNames hasDefault st.slots hinv.slotsLen 0 0 0 hval
          have hnoneZero : (st.slots.filter Option.isNone).length = 0 := by
            simp [countNoneFrom] at hdefCnt
            omega
          refine ⟨by omega, ?_⟩
          intro p hp
          have hps : p < st.slots.length := by rw [hinv.slotsLen]; exact hp
          have hgetp : st.slots[p]? = some (st.slots[p]'hps) := List.getElem?_eq_getElem hps
          cases hvalp : st.slots[p]'hps with
          | some k =>
              rw [hvalp] at hgetp
              exact ⟨k, hinv.slotsRange p k hp hgetp, hgetp, hinv.backwardRT p k hp hgetp⟩
          | none =>
              have hmem : (none : Option Nat) ∈ st.slots := by
                rw [← hvalp]
                exact List.getElem_mem hps
              have hmemf : (none : Option Nat) ∈ st.slots.filter Option.isNone :=
                List.mem_filter.mpr ⟨hmem, rfl⟩
              have hnil : st.slots.filter Option.isNone = [] := List.eq_nil_of_length_eq_zero hnoneZero
              rw [hnil] at hmemf
              cases hmemf

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.plan_full_arity_permutation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.plan_full_arity_permutation

/-- **Master Theorem 3 (`plan_needs_reorder_exact`)**:
    `plan.needsReorder = false` iff every written argument `k < argLabels.length` binds slot `k`
    (so the first `argc` parameter slots are the identity map and only trailing slots are defaulted). -/
theorem plan_needs_reorder_exact
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (hok : planCallArgSlots paramNames hasDefault argLabels = Except.ok plan) :
    plan.needsReorder = false ↔
      (∀ k, k < argLabels.length → plan.argToSlot[k]? = some k) := by
  unfold planCallArgSlots at hok
  cases hloop : planLoop paramNames argLabels 0 (initPlanState paramNames.length) with
  | error e => rw [hloop] at hok; cases hok
  | ok st =>
      rw [hloop] at hok
      dsimp only at hok
      cases hval : validateMissingSlots paramNames hasDefault st.slots with
      | error e => rw [hval] at hok; cases hok
      | ok defCnt =>
          rw [hval] at hok
          dsimp only at hok
          cases hok
          have hinv := planLoop_inv_of_le paramNames argLabels 0 (Nat.zero_le _)
            (initPlanState paramNames.length) st (initPlanState_inv paramNames argLabels) hloop
          constructor
          · intro hnr k hk
            dsimp only at hnr ⊢
            have hklen : k < st.argMap.length := by rw [hinv.argMapLen]; exact hk
            have hget : st.argMap[k]? = some (st.argMap[k]'hklen) := List.getElem?_eq_getElem hklen
            by_cases heq : st.argMap[k]'hklen = k
            · rw [heq] at hget; exact hget
            · have htrue := hinv.needsReorderIff.mpr ⟨k, st.argMap[k]'hklen, hk, hget, heq⟩
              rw [hnr] at htrue; cases htrue
          · intro hall
            cases hnr : st.needsReorder with
            | false => rfl
            | true =>
                obtain ⟨k, p, hk, hget, hpne⟩ := hinv.needsReorderIff.mp hnr
                have hk' := hall k hk
                rw [hk'] at hget
                cases hget
                exact absurd rfl hpne

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.plan_needs_reorder_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.plan_needs_reorder_exact

/-- **Master Theorem 4 (`plan_method_call_preserves_receiver`)**:
    For any successful `planMethodCallArgSlots`, the implicit receiver at written index `0`
    ALWAYS binds formal parameter slot `0`, and no explicit argument `j` ever collides with slot `0`. -/
theorem plan_method_call_preserves_receiver
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (hok : planMethodCallArgSlots paramNames hasDefault argLabels = Except.ok plan) :
    0 < paramNames.length ∧
    plan.argToSlot[0]? = some 0 ∧
    plan.slotFromArg[0]? = some (some 0) ∧
    (∀ j, j < argLabels.length → plan.argToSlot[j + 1]? ≠ some 0) := by
  unfold planMethodCallArgSlots at hok
  have hbij := plan_bijection_and_uniqueness_sound paramNames hasDefault ("" :: argLabels) plan hok
  rcases hbij with ⟨_, _, hfwd, _, hinj, _, _, hcard⟩
  have hpos : 0 < paramNames.length := by simp at hcard; omega
  unfold planCallArgSlots at hok
  cases hloop : planLoop paramNames ("" :: argLabels) 0 (initPlanState paramNames.length) with
  | error e => rw [hloop] at hok; cases hok
  | ok st =>
      rw [hloop] at hok
      dsimp only at hok
      cases hval : validateMissingSlots paramNames hasDefault st.slots with
      | error e => rw [hval] at hok; cases hok
      | ok defCnt =>
          rw [hval] at hok
          dsimp only at hok
          cases hok
          have hinv := planLoop_inv_of_le paramNames ("" :: argLabels) 0 (Nat.zero_le _)
            (initPlanState paramNames.length) st (initPlanState_inv paramNames ("" :: argLabels)) hloop
          have h0len : 0 < st.argMap.length := by rw [hinv.argMapLen]; simp
          have h0get : st.argMap[0]? = some (st.argMap[0]'h0len) := List.getElem?_eq_getElem h0len
          have hlb := hinv.labelBind 0 (st.argMap[0]'h0len) (by simp) h0get
          have h0eq : st.argMap[0]'h0len = 0 := by
            rcases hlb with ⟨_, heq⟩ | ⟨lbl, hgetlbl, hfp⟩
            · exact heq
            · simp at hgetlbl
              subst hgetlbl
              rw [findParamIndex_none_of_empty] at hfp
              cases hfp
          rw [h0eq] at h0get
          have hs0 := (hfwd 0 0 (by simp) h0get).2
          refine ⟨hpos, h0get, hs0, ?_⟩
          intro j hj hcoll
          have hneq := hinj 0 (j + 1) 0 (by simp) (by simp; omega) h0get hcoll
          omega

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.plan_method_call_preserves_receiver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.plan_method_call_preserves_receiver

/-! ============================================================================
    PART 5: EVALUATION-ORDER PRESERVATION & DEFAULT-FILL SOUNDNESS
    ============================================================================ -/

/-- Observable side-effect trace (e.g., sequence of effect/mutation/IO event IDs). -/
abbrev EffectTrace := List Nat

/-- Stateful call-site argument expression: transforms an `EffectTrace` and yields an `Int` word. -/
abbrev ArgExpr := EffectTrace → Int × EffectTrace

/-- Evaluates call-site argument expressions strictly left-to-right in written order (`0..argc-1`). -/
def evalWrittenOrder : List ArgExpr → EffectTrace → List Int × EffectTrace
  | [], tr => ([], tr)
  | e :: rest, tr =>
      let (v, tr1) := e tr
      let (vs, tr2) := evalWrittenOrder rest tr1
      (v :: vs, tr2)

theorem evalWrittenOrder_length (exprs : List ArgExpr) (tr : EffectTrace) :
    (evalWrittenOrder exprs tr).1.length = exprs.length := by
  induction exprs generalizing tr with
  | nil => rfl
  | cons e rest ih =>
      simp [evalWrittenOrder, ih]

/-- Full S27 call-site evaluation and permutation semantics:
    1. Evaluate all written arguments in strict written order `0 .. argc - 1`.
    2. Permute evaluated values into formal parameter order and fill omitted slots from defaults. -/
def evalAndReorderCall
    (plan : ArgMapPlan) (exprs : List ArgExpr) (defaultWords : List Int) (tr0 : EffectTrace) :
    List Int × EffectTrace :=
  let (evalWords, trFinal) := evalWrittenOrder exprs tr0
  (reorderArgWords plan evalWords defaultWords, trFinal)

theorem reorderArgWordsAux_length
    (slots : List (Option Nat)) (evalWords defaultWords : List Int) (p : Nat) :
    (reorderArgWordsAux slots evalWords defaultWords p).length = slots.length := by
  induction slots generalizing p with
  | nil => rfl
  | cons s rest ih => simp [reorderArgWordsAux, ih]

theorem reorderArgWordsAux_getElem?
    (slots : List (Option Nat)) (evalWords defaultWords : List Int) (base q : Nat)
    (hq : q < slots.length) :
    (reorderArgWordsAux slots evalWords defaultWords base)[q]? =
      some (match slots[q]'hq with
            | some i => (evalWords[i]?).getD 0
            | none => (defaultWords[base + q]?).getD 0) := by
  induction slots generalizing base q with
  | nil => simp at hq
  | cons s rest ih =>
      cases q with
      | zero =>
          simp [reorderArgWordsAux]
      | succ q' =>
          simp only [List.length_cons] at hq
          have hq' : q' < rest.length := by omega
          simp only [reorderArgWordsAux, List.getElem?_cons_succ, List.getElem_cons_succ]
          rw [ih (base + 1) q' hq']
          have hadd : base + 1 + q' = base + (q' + 1) := by omega
          rw [hadd]

/-- **Master Theorem 5 (`eval_order_and_default_fill_sound`)**:
    For any validated `plan` from `planCallArgSlots`, any written argument expressions `exprs`
    with `exprs.length = argLabels.length`, any parameter-indexed defaults `defaultWords` with
    `defaultWords.length = paramNames.length`, and any initial trace `tr0`:
    1. **Exact written-order side-effect preservation**: the output effect trace of
       `evalAndReorderCall` is IDENTICAL to `evalWrittenOrder exprs tr0` regardless of permutation.
    2. **Output arity**: the reordered parameter array has length `paramNames.length`.
    3. **Provided-slot value fidelity**: every written argument `k` lands at its bound formal
       parameter slot `p = plan.argToSlot[k]` with its exact evaluated value `evalWords[k]`.
    4. **Default-fill fidelity**: every omitted parameter slot `p` (`plan.slotFromArg[p] = none`)
       is declared defaulted (`slotHasDefault hasDefault p = true`) and receives `defaultWords[p]`. -/
theorem eval_order_and_default_fill_sound
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (exprs : List ArgExpr) (defaultWords : List Int) (tr0 : EffectTrace)
    (hok : planCallArgSlots paramNames hasDefault argLabels = Except.ok plan)
    (hexprLen : exprs.length = argLabels.length)
    (hdefLen : defaultWords.length = paramNames.length) :
    let (evalWords, trWritten) := evalWrittenOrder exprs tr0
    let (paramWords, trCall) := evalAndReorderCall plan exprs defaultWords tr0
    trCall = trWritten ∧
    paramWords.length = paramNames.length ∧
    (∀ k p, k < argLabels.length → plan.argToSlot[k]? = some p →
      paramWords[p]? = evalWords[k]?) ∧
    (∀ p, p < paramNames.length → plan.slotFromArg[p]? = some none →
      slotHasDefault hasDefault p = true ∧ paramWords[p]? = defaultWords[p]?) := by
  have hbij := plan_bijection_and_uniqueness_sound paramNames hasDefault argLabels plan hok
  rcases hbij with ⟨hslen, _, hfwd, _, _, _, hdefOk, _⟩
  simp only [evalAndReorderCall]
  have hewLen : (evalWrittenOrder exprs tr0).1.length = argLabels.length := by
    rw [evalWrittenOrder_length, hexprLen]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · unfold reorderArgWords
    rw [reorderArgWordsAux_length, hslen]
  · intro k p hk hget
    have ⟨hp, hsp⟩ := hfwd k p hk hget
    have hps : p < plan.slotFromArg.length := by rw [hslen]; exact hp
    unfold reorderArgWords
    rw [reorderArgWordsAux_getElem? plan.slotFromArg _ defaultWords 0 p hps]
    have hsp' : plan.slotFromArg[p]'hps = some k :=
      Option.some.inj ((List.getElem?_eq_getElem hps).symm.trans hsp)
    rw [hsp']
    dsimp only
    have hkew : k < (evalWrittenOrder exprs tr0).1.length := by rw [hewLen]; exact hk
    rw [List.getElem?_eq_getElem hkew]
    rfl
  · intro p hp hnone
    refine ⟨hdefOk p hp hnone, ?_⟩
    have hps : p < plan.slotFromArg.length := by rw [hslen]; exact hp
    unfold reorderArgWords
    rw [reorderArgWordsAux_getElem? plan.slotFromArg _ defaultWords 0 p hps]
    have hsp' : plan.slotFromArg[p]'hps = none :=
      Option.some.inj ((List.getElem?_eq_getElem hps).symm.trans hnone)
    rw [hsp', Nat.zero_add]
    dsimp only
    have hpd : p < defaultWords.length := by rw [hdefLen]; exact hp
    rw [List.getElem?_eq_getElem hpd]
    rfl

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.eval_order_and_default_fill_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.eval_order_and_default_fill_sound

/-- Helper lemmas for `missingDefaultSlots`: exact membership and length. -/
theorem missingDefaultSlotsAux_length (slots : List (Option Nat)) (p : Nat) :
    (missingDefaultSlotsAux slots p).length = (slots.filter Option.isNone).length := by
  induction slots generalizing p with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | none => simp [missingDefaultSlotsAux, ih]
      | some _ => simp [missingDefaultSlotsAux, ih]

theorem missingDefaultSlotsAux_mem_iff (slots : List (Option Nat)) (base q : Nat) :
    q ∈ missingDefaultSlotsAux slots base ↔
      base ≤ q ∧ q - base < slots.length ∧ slots[q - base]? = some none := by
  induction slots generalizing base with
  | nil =>
      simp [missingDefaultSlotsAux]
  | cons s rest ih =>
      cases s with
      | none =>
          simp only [missingDefaultSlotsAux, List.mem_cons, ih (base + 1), List.length_cons]
          constructor
          · intro h
            rcases h with rfl | ⟨hge, hlt, hget⟩
            · simp
            · refine ⟨by omega, by omega, ?_⟩
              have hsub : q - base = (q - (base + 1)) + 1 := by omega
              rw [hsub, List.getElem?_cons_succ]
              exact hget
          · rintro ⟨hge, hlt, hget⟩
            by_cases hqe : q = base
            · exact Or.inl hqe
            · right
              have hsub : q - base = (q - (base + 1)) + 1 := by omega
              rw [hsub, List.getElem?_cons_succ] at hget
              exact ⟨by omega, by omega, hget⟩
      | some k =>
          simp only [missingDefaultSlotsAux, ih (base + 1), List.length_cons]
          constructor
          · rintro ⟨hge, hlt, hget⟩
            refine ⟨by omega, by omega, ?_⟩
            have hsub : q - base = (q - (base + 1)) + 1 := by omega
            rw [hsub, List.getElem?_cons_succ]
            exact hget
          · rintro ⟨hge, hlt, hget⟩
            by_cases hqe : q = base
            · subst hqe
              simp at hget
            · have hsub : q - base = (q - (base + 1)) + 1 := by omega
              rw [hsub, List.getElem?_cons_succ] at hget
              exact ⟨by omega, by omega, hget⟩

/-- **Master Theorem 6 (`missing_default_slots_sound`)**:
    `missingDefaultSlots plan` has exact length `plan.defaultCount` and contains index `p`
    iff `p < paramNames.length` and `plan.slotFromArg[p]? = some none`. -/
theorem missing_default_slots_sound
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (hok : planCallArgSlots paramNames hasDefault argLabels = Except.ok plan) :
    (missingDefaultSlots plan).length = plan.defaultCount ∧
    (∀ p, p ∈ missingDefaultSlots plan ↔
      p < paramNames.length ∧ plan.slotFromArg[p]? = some none) := by
  unfold planCallArgSlots at hok
  cases hloop : planLoop paramNames argLabels 0 (initPlanState paramNames.length) with
  | error e => rw [hloop] at hok; cases hok
  | ok st =>
      rw [hloop] at hok
      dsimp only at hok
      cases hval : validateMissingSlots paramNames hasDefault st.slots with
      | error e => rw [hval] at hok; cases hok
      | ok defCnt =>
          rw [hval] at hok
          dsimp only at hok
          cases hok
          have hinv := planLoop_inv_of_le paramNames argLabels 0 (Nat.zero_le _)
            (initPlanState paramNames.length) st (initPlanState_inv paramNames argLabels) hloop
          have ⟨_, hdefCnt⟩ :=
            validateMissingSlotsAux_sound paramNames hasDefault st.slots hinv.slotsLen 0 0 defCnt hval
          have hlen : (missingDefaultSlotsAux st.slots 0).length = defCnt := by
            rw [missingDefaultSlotsAux_length]
            simp [countNoneFrom] at hdefCnt
            omega
          refine ⟨hlen, ?_⟩
          intro p
          unfold missingDefaultSlots
          rw [missingDefaultSlotsAux_mem_iff]
          simp [hinv.slotsLen]

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.missing_default_slots_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.missing_default_slots_sound

/-! ============================================================================
    PART 6: STATIC FACET-CHECK PAIRING SOUNDNESS (`unit` / `taint` / `range`)
    ============================================================================ -/

/-- Static parameter facet requirement (unit tag, taint policy, inclusive integer range). -/
structure ParamFacet where
  unitId : Nat
  allowTainted : Bool
  rangeLo : Int
  rangeHi : Int
  deriving DecidableEq, Repr

/-- Runtime/static annotated argument value carrying its value, unit tag, and taint bit. -/
structure FacetVal where
  word : Int
  unitId : Nat
  tainted : Bool
  deriving DecidableEq, Repr

/-- Decidable facet compatibility check between a value and a parameter's facet contract. -/
def facetSatisfies (f : ParamFacet) (v : FacetVal) : Bool :=
  (v.unitId == f.unitId) &&
  (!v.tainted || f.allowTainted) &&
  decide (f.rangeLo ≤ v.word ∧ v.word ≤ f.rangeHi)

/-- Reorders annotated `FacetVal`s into parameter order using `plan`, filling omitted slots
    from `defaultVals`. -/
def reorderFacetValsAux
    (slots : List (Option Nat)) (evalVals defaultVals : List FacetVal) (p : Nat) : List FacetVal :=
  match slots with
  | [] => []
  | src :: rest =>
      let v :=
        match src with
        | some i => (evalVals[i]?).getD { word := 0, unitId := 0, tainted := false }
        | none => (defaultVals[p]?).getD { word := 0, unitId := 0, tainted := false }
      v :: reorderFacetValsAux rest evalVals defaultVals (p + 1)

def reorderFacetVals (plan : ArgMapPlan) (evalVals defaultVals : List FacetVal) : List FacetVal :=
  reorderFacetValsAux plan.slotFromArg evalVals defaultVals 0

theorem reorderFacetValsAux_getElem?
    (slots : List (Option Nat)) (evalVals defaultVals : List FacetVal) (base q : Nat)
    (hq : q < slots.length) :
    (reorderFacetValsAux slots evalVals defaultVals base)[q]? =
      some (match slots[q]'hq with
            | some i => (evalVals[i]?).getD { word := 0, unitId := 0, tainted := false }
            | none => (defaultVals[base + q]?).getD { word := 0, unitId := 0, tainted := false }) := by
  induction slots generalizing base q with
  | nil => simp at hq
  | cons s rest ih =>
      cases q with
      | zero => simp [reorderFacetValsAux]
      | succ q' =>
          simp only [List.length_cons] at hq
          have hq' : q' < rest.length := by omega
          simp only [reorderFacetValsAux, List.getElem?_cons_succ, List.getElem_cons_succ]
          rw [ih (base + 1) q' hq']
          have hadd : base + 1 + q' = base + (q' + 1) := by omega
          rw [hadd]

/-- **Master Theorem 7 (`facet_check_pairing_sound`)**:
    Suppose `planCallArgSlots` succeeds with `plan`, and static facet checking validates:
    - Every written argument `k < argLabels.length` against its true target parameter
      `p = argToParamIndex plan k` (`paramFacets[p]`), AND
    - Every defaulted parameter `p` (`slotHasDefault hasDefault p = true`) against `paramFacets[p]`.
    Then EVERY formal parameter `p < paramNames.length` in the reordered call frame
    `reorderFacetVals plan evalVals defaultVals` satisfies its own true facet contract
    `paramFacets[p]`! -/
theorem facet_check_pairing_sound
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (paramFacets : List ParamFacet)
    (evalVals defaultVals : List FacetVal)
    (hok : planCallArgSlots paramNames hasDefault argLabels = Except.ok plan)
    (hevalLen : evalVals.length = argLabels.length)
    (hdefLen : defaultVals.length = paramNames.length)
    (hcheckArgs : ∀ k p v f,
      k < argLabels.length →
      argToParamIndex plan k = some p →
      evalVals[k]? = some v →
      paramFacets[p]? = some f →
      facetSatisfies f v = true)
    (hcheckDefaults : ∀ p v f,
      p < paramNames.length →
      slotHasDefault hasDefault p = true →
      defaultVals[p]? = some v →
      paramFacets[p]? = some f →
      facetSatisfies f v = true) :
    ∀ p v f,
      p < paramNames.length →
      (reorderFacetVals plan evalVals defaultVals)[p]? = some v →
      paramFacets[p]? = some f →
      facetSatisfies f v = true := by
  have hbij := plan_bijection_and_uniqueness_sound paramNames hasDefault argLabels plan hok
  rcases hbij with ⟨hslen, _, _, hbwd, _, _, hdefOk, _⟩
  intro p v f hp hreord hf
  have hps : p < plan.slotFromArg.length := by rw [hslen]; exact hp
  unfold reorderFacetVals at hreord
  rw [reorderFacetValsAux_getElem? plan.slotFromArg evalVals defaultVals 0 p hps] at hreord
  cases hslot : plan.slotFromArg[p]'hps with
  | some k =>
      rw [hslot] at hreord
      dsimp only at hreord
      have hsp : plan.slotFromArg[p]? = some (some k) := by
        rw [List.getElem?_eq_getElem hps, hslot]
      have ⟨hk, ha⟩ := hbwd p k hp hsp
      have hke : k < evalVals.length := by rw [hevalLen]; exact hk
      have hve : evalVals[k]? = some (evalVals[k]'hke) := List.getElem?_eq_getElem hke
      rw [hve] at hreord
      simp only [Option.getD_some, Option.some.injEq] at hreord
      subst hreord
      exact hcheckArgs k p (evalVals[k]'hke) f hk ha hve hf
  | none =>
      rw [hslot, Nat.zero_add] at hreord
      dsimp only at hreord
      have hsp : plan.slotFromArg[p]? = some none := by
        rw [List.getElem?_eq_getElem hps, hslot]
      have hdef := hdefOk p hp hsp
      have hpd : p < defaultVals.length := by rw [hdefLen]; exact hp
      have hvd : defaultVals[p]? = some (defaultVals[p]'hpd) := List.getElem?_eq_getElem hpd
      rw [hvd] at hreord
      simp only [Option.getD_some, Option.some.injEq] at hreord
      subst hreord
      exact hcheckDefaults p (defaultVals[p]'hpd) f hp hdef hvd hf

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.facet_check_pairing_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.facet_check_pairing_sound

/-! ============================================================================
    PART 7: FAIL-CLOSED REJECTION COMPLETENESS THEOREMS
    ============================================================================ -/

/-- Helper: if `planLoop` succeeds from `i`, then every prefix `j` with `i ≤ j ≤ argLabels.length`
    reaches an intermediate state `stj` satisfying `PlanInv paramNames argLabels j stj`. -/
theorem planLoop_prefix_exists
    (paramNames argLabels : List String) (i j : Nat)
    (hij : i ≤ j) (hj : j ≤ argLabels.length)
    (st stFinal : PlanState)
    (hinv : PlanInv paramNames argLabels i st)
    (hloop : planLoop paramNames argLabels i st = Except.ok stFinal) :
    ∃ stj, PlanInv paramNames argLabels j stj ∧
      planLoop paramNames argLabels j stj = Except.ok stFinal := by
  by_cases heq : i = j
  · subst heq; exact ⟨st, hinv, hloop⟩
  · have hi : i < argLabels.length := by omega
    unfold planLoop at hloop
    simp only [hi, ↓reduceDIte] at hloop
    cases hstep : planStep paramNames i (argLabels[i]'hi) st with
    | error e => rw [hstep] at hloop; cases hloop
    | ok st' =>
        rw [hstep] at hloop
        dsimp only at hloop
        have hinv' := planStep_preserves_inv paramNames argLabels i hi st st' hinv hstep
        exact planLoop_prefix_exists paramNames argLabels (i + 1) j (by omega) hj st' stFinal hinv' hloop
termination_by j - i

/-- **Master Theorem 8 (`reject_pos_after_named`)**:
    If any positional argument (`""`) appears at index `j` after any named argument (`≠ ""`)
    at index `i < j`, then `planCallArgSlots` NEVER succeeds (fail-closed rejection). -/
theorem reject_pos_after_named
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (i j : Nat) (hij : i < j) (hj : j < argLabels.length)
    (hiNamed : argLabels[i]? ≠ some "")
    (hjPos : argLabels[j]? = some "") :
    ∀ plan, planCallArgSlots paramNames hasDefault argLabels ≠ Except.ok plan := by
  intro plan hok
  unfold planCallArgSlots at hok
  cases hloop : planLoop paramNames argLabels 0 (initPlanState paramNames.length) with
  | error e => rw [hloop] at hok; cases hok
  | ok stFinal =>
      obtain ⟨stj, hinvj, hloopj⟩ :=
        planLoop_prefix_exists paramNames argLabels 0 j (Nat.zero_le j) (Nat.le_of_lt hj)
          (initPlanState paramNames.length) stFinal (initPlanState_inv paramNames argLabels) hloop
      have hsnTrue : stj.seenNamed = true := hinvj.seenNamedIff.mpr ⟨i, hij, hiNamed⟩
      unfold planLoop at hloopj
      simp only [hj, ↓reduceDIte] at hloopj
      have hjEq : argLabels[j]'hj = "" :=
        Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hjPos)
      have hstepErr : planStep paramNames j (argLabels[j]'hj) stj = Except.error .posAfterNamed := by
        unfold planStep
        simp [hjEq, hsnTrue]
      rw [hstepErr] at hloopj
      cases hloopj

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.reject_pos_after_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.reject_pos_after_named

/-- **Master Theorem 9 (`reject_unknown_arg`)**:
    If any written argument `i` has a non-empty label `lbl` that resolves to `none` under
    `findParamIndex paramNames lbl` (including `"_"` or any undeclared name), then
    `planCallArgSlots` NEVER succeeds. -/
theorem reject_unknown_arg
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (i : Nat) (lbl : String) (hi : i < argLabels.length)
    (hlbl : argLabels[i]? = some lbl)
    (hne : lbl ≠ "")
    (hunk : findParamIndex paramNames lbl = none) :
    ∀ plan, planCallArgSlots paramNames hasDefault argLabels ≠ Except.ok plan := by
  intro plan hok
  unfold planCallArgSlots at hok
  cases hloop : planLoop paramNames argLabels 0 (initPlanState paramNames.length) with
  | error e => rw [hloop] at hok; cases hok
  | ok stFinal =>
      obtain ⟨sti, _, hloopi⟩ :=
        planLoop_prefix_exists paramNames argLabels 0 i (Nat.zero_le i) (Nat.le_of_lt hi)
          (initPlanState paramNames.length) stFinal (initPlanState_inv paramNames argLabels) hloop
      unfold planLoop at hloopi
      simp only [hi, ↓reduceDIte] at hloopi
      have hiEq : argLabels[i]'hi = lbl :=
        Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hlbl)
      have hstepErr : planStep paramNames i (argLabels[i]'hi) sti = Except.error (.unknownArg lbl) := by
        unfold planStep
        rw [hiEq]
        simp [hne, hunk]
      rw [hstepErr] at hloopi
      cases hloopi

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.reject_unknown_arg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.reject_unknown_arg

/-- **Master Theorem 10 (`reject_duplicate_arg`)**:
    If two distinct written arguments `i < j` target the same formal parameter `p` — whether
    both are named (`lbl1`, `lbl2` resolving to `p`) OR `i` is positional (`""` at slot `i = p`)
    and `j` is named (`lbl2` resolving to `p`) — then `planCallArgSlots` NEVER succeeds. -/
theorem reject_duplicate_arg
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (i j p : Nat) (hij : i < j) (hj : j < argLabels.length)
    (hiTarget : (argLabels[i]? = some "" ∧ p = i) ∨
      (∃ lbl1, argLabels[i]? = some lbl1 ∧ findParamIndex paramNames lbl1 = some p))
    (hjTarget : ∃ lbl2, argLabels[j]? = some lbl2 ∧ findParamIndex paramNames lbl2 = some p) :
    ∀ plan, planCallArgSlots paramNames hasDefault argLabels ≠ Except.ok plan := by
  intro plan hok
  have hbij := plan_bijection_and_uniqueness_sound paramNames hasDefault argLabels plan hok
  rcases hbij with ⟨_, _, _, _, hinj, _, _, _⟩
  unfold planCallArgSlots at hok
  cases hloop : planLoop paramNames argLabels 0 (initPlanState paramNames.length) with
  | error e => rw [hloop] at hok; cases hok
  | ok stFinal =>
      rw [hloop] at hok
      dsimp only at hok
      cases hval : validateMissingSlots paramNames hasDefault stFinal.slots with
      | error e => rw [hval] at hok; cases hok
      | ok defCnt =>
          rw [hval] at hok
          dsimp only at hok
          cases hok
          have hinv := planLoop_inv_of_le paramNames argLabels 0 (Nat.zero_le _)
            (initPlanState paramNames.length) stFinal (initPlanState_inv paramNames argLabels) hloop
          have hi : i < argLabels.length := Nat.lt_trans hij hj
          have hil : i < stFinal.argMap.length := by rw [hinv.argMapLen]; exact hi
          have hjl : j < stFinal.argMap.length := by rw [hinv.argMapLen]; exact hj
          have hgi : stFinal.argMap[i]? = some (stFinal.argMap[i]'hil) := List.getElem?_eq_getElem hil
          have hgj : stFinal.argMap[j]? = some (stFinal.argMap[j]'hjl) := List.getElem?_eq_getElem hjl
          have hpi : stFinal.argMap[i]'hil = p := by
            have hbi := hinv.labelBind i (stFinal.argMap[i]'hil) hi hgi
            rcases hiTarget with ⟨hiPos, hpeq⟩ | ⟨lbl1, hiLbl, hfp1⟩
            · rcases hbi with ⟨_, heq⟩ | ⟨lbl, hget, hfp⟩
              · omega
              · rw [hiPos] at hget; cases hget
                rw [findParamIndex_none_of_empty] at hfp; cases hfp
            · rcases hbi with ⟨hpos, _⟩ | ⟨lbl, hget, hfp⟩
              · rw [hiLbl] at hpos; cases hpos
                rw [findParamIndex_none_of_empty] at hfp1; cases hfp1
              · rw [hiLbl] at hget; cases hget
                rw [hfp1] at hfp; cases hfp; rfl
          have hpj : stFinal.argMap[j]'hjl = p := by
            obtain ⟨lbl2, hjLbl, hfp2⟩ := hjTarget
            have hbj := hinv.labelBind j (stFinal.argMap[j]'hjl) hj hgj
            rcases hbj with ⟨hpos, _⟩ | ⟨lbl, hget, hfp⟩
            · rw [hjLbl] at hpos; cases hpos
              rw [findParamIndex_none_of_empty] at hfp2; cases hfp2
            · rw [hjLbl] at hget; cases hget
              rw [hfp2] at hfp; cases hfp; rfl
          rw [hpi] at hgi
          rw [hpj] at hgj
          have heqij := hinj i j p hi hj hgi hgj
          omega

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.reject_duplicate_arg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.reject_duplicate_arg

/-- **Master Theorem 11 (`reject_arity_overflow`)**:
    Whenever `argLabels.length > paramNames.length`, `planCallArgSlots` NEVER succeeds. -/
theorem reject_arity_overflow
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (hover : argLabels.length > paramNames.length) :
    ∀ plan, planCallArgSlots paramNames hasDefault argLabels ≠ Except.ok plan := by
  intro plan hok
  have hbij := plan_bijection_and_uniqueness_sound paramNames hasDefault argLabels plan hok
  have hcard := hbij.2.2.2.2.2.2.2
  omega

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.reject_arity_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.reject_arity_overflow

/-- **Master Theorem 12 (`reject_missing_required`)**:
    If formal parameter `p < paramNames.length` has NO default (`slotHasDefault hasDefault p = false`)
    and is neither bound positionally at index `p` nor matched by any named argument in `argLabels`,
    then `planCallArgSlots` NEVER succeeds. -/
theorem reject_missing_required
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (p : Nat) (hp : p < paramNames.length)
    (hnodef : slotHasDefault hasDefault p = false)
    (hnoPos : argLabels[p]? ≠ some "")
    (hnoNamed : ∀ k lbl, k < argLabels.length → argLabels[k]? = some lbl →
      findParamIndex paramNames lbl ≠ some p) :
    ∀ plan, planCallArgSlots paramNames hasDefault argLabels ≠ Except.ok plan := by
  intro plan hok
  have hbij := plan_bijection_and_uniqueness_sound paramNames hasDefault argLabels plan hok
  rcases hbij with ⟨_, _, _, _, _, _, hdefOk, _⟩
  unfold planCallArgSlots at hok
  cases hloop : planLoop paramNames argLabels 0 (initPlanState paramNames.length) with
  | error e => rw [hloop] at hok; cases hok
  | ok stFinal =>
      rw [hloop] at hok
      dsimp only at hok
      cases hval : validateMissingSlots paramNames hasDefault stFinal.slots with
      | error e => rw [hval] at hok; cases hok
      | ok defCnt =>
          rw [hval] at hok
          dsimp only at hok
          cases hok
          have hinv := planLoop_inv_of_le paramNames argLabels 0 (Nat.zero_le _)
            (initPlanState paramNames.length) stFinal (initPlanState_inv paramNames argLabels) hloop
          have hps : p < stFinal.slots.length := by rw [hinv.slotsLen]; exact hp
          have hgetp : stFinal.slots[p]? = some (stFinal.slots[p]'hps) := List.getElem?_eq_getElem hps
          cases hslot : stFinal.slots[p]'hps with
          | none =>
              rw [hslot] at hgetp
              have ht := hdefOk p hp hgetp
              rw [hnodef] at ht; cases ht
          | some k =>
              rw [hslot] at hgetp
              have hk := hinv.slotsRange p k hp hgetp
              have ha := hinv.backwardRT p k hp hgetp
              have hlb := hinv.labelBind k p hk ha
              rcases hlb with ⟨hpos, hpk⟩ | ⟨lbl, hgetlbl, hfp⟩
              · subst hpk; exact hnoPos hpos
              · exact hnoNamed k lbl hk hgetlbl hfp

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.reject_missing_required' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.reject_missing_required

/-! ============================================================================
    PART 8: EXECUTABLE CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES
    ============================================================================ -/

/-- Decidable equality on `Except` for executable kernel-checked counterexamples. -/
instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .error e1, .error e2 =>
      match decEq e1 e2 with
      | isTrue h => isTrue (congrArg Except.error h)
      | isFalse h => isFalse (fun heq => h (Except.error.inj heq))
  | .ok a1, .ok a2 =>
      match decEq a1 a2 with
      | isTrue h => isTrue (congrArg Except.ok h)
      | isFalse h => isFalse (fun heq => h (Except.ok.inj heq))
  | .error _, .ok _ => isFalse (fun h => by cases h)
  | .ok _, .error _ => isFalse (fun h => by cases h)

/-- Buggy parameter-order evaluator (evaluates in formal parameter order instead of written order). -/
def buggyEvalInParamOrder (plan : ArgMapPlan) (exprs : List ArgExpr) (tr0 : EffectTrace) :
    List Int × EffectTrace :=
  let rec go (slots : List (Option Nat)) (tr : EffectTrace) : List Int × EffectTrace :=
    match slots with
    | [] => ([], tr)
    | some idx :: rest =>
        match exprs[idx]? with
        | some e =>
            let (v, tr1) := e tr
            let (vs, tr2) := go rest tr1
            (v :: vs, tr2)
        | none =>
            let (vs, tr2) := go rest tr
            (0 :: vs, tr2)
    | none :: rest =>
        let (vs, tr2) := go rest tr
        (0 :: vs, tr2)
  go plan.slotFromArg tr0

/-- **Negative Control 1 (`neg_param_order_eval_corrupts_trace`)**:
    For `f(a, b)` called as `f(b := eff1(10), a := eff2(20))`, `evalAndReorderCall` evaluates
    in strict written order (trace `[1, 2]`) while delivering parameter values `[20, 10]`.
    The buggy parameter-order evaluator corrupts the observable side-effect trace to `[2, 1]`. -/
theorem neg_param_order_eval_corrupts_trace :
    let e0 : ArgExpr := fun tr => (10, tr ++ [1])
    let e1 : ArgExpr := fun tr => (20, tr ++ [2])
    let expectedPlan : ArgMapPlan :=
      { slotFromArg := [some 1, some 0], argToSlot := [1, 0], needsReorder := true, defaultCount := 0 }
    planCallArgSlots ["a", "b"] [false, false] ["b", "a"] = Except.ok expectedPlan ∧
    evalAndReorderCall expectedPlan [e0, e1] [0, 0] [] = ([20, 10], [1, 2]) ∧
    buggyEvalInParamOrder expectedPlan [e0, e1] [] = ([20, 10], [2, 1]) ∧
    (buggyEvalInParamOrder expectedPlan [e0, e1] []).2 ≠
      (evalAndReorderCall expectedPlan [e0, e1] [0, 0] []).2 := by
  simp [planCallArgSlots, planLoop, planStep, initPlanState, findParamIndex, findParamIndexAux,
    validateMissingSlots, validateMissingSlotsAux, evalAndReorderCall,
    evalWrittenOrder, reorderArgWords, reorderArgWordsAux, buggyEvalInParamOrder,
    buggyEvalInParamOrder.go]

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.neg_param_order_eval_corrupts_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.neg_param_order_eval_corrupts_trace

/-- **Negative Control 2 (`neg_raw_position_facet_check_unsound`)**:
    For `speed(dist: Meters[1..1000], time: Seconds[1..60])` called as
    `speed(time := 5s, dist := 100m)`:
    - Checking written arguments against their TRUE target parameter (`argToParamIndex`) PASSES
      and yields valid reordered parameters `[100m, 5s]`.
    - Checking written arguments naively by raw call-site position `i` FAILS (`5s` checked
      against `Meters` at slot 0), proving `arg_to_param_index` is essential for facet soundness. -/
theorem neg_raw_position_facet_check_unsound :
    let fDist : ParamFacet := { unitId := 1, allowTainted := false, rangeLo := 1, rangeHi := 1000 }
    let fTime : ParamFacet := { unitId := 2, allowTainted := false, rangeLo := 1, rangeHi := 60 }
    let vArg0 : FacetVal := { word := 5, unitId := 2, tainted := false }
    let vArg1 : FacetVal := { word := 100, unitId := 1, tainted := false }
    let expectedPlan : ArgMapPlan :=
      { slotFromArg := [some 1, some 0], argToSlot := [1, 0], needsReorder := true, defaultCount := 0 }
    planCallArgSlots ["dist", "time"] [false, false] ["time", "dist"] = Except.ok expectedPlan ∧
    argToParamIndex expectedPlan 0 = some 1 ∧
    argToParamIndex expectedPlan 1 = some 0 ∧
    facetSatisfies fTime vArg0 = true ∧
    facetSatisfies fDist vArg1 = true ∧
    facetSatisfies fDist vArg0 = false := by
  simp [planCallArgSlots, planLoop, planStep, initPlanState, findParamIndex, findParamIndexAux,
    validateMissingSlots, validateMissingSlotsAux, argToParamIndex, facetSatisfies]

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.neg_raw_position_facet_check_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.neg_raw_position_facet_check_unsound

/-- Buggy unguarded `planStep` that omits the duplicate-slot occupancy check. -/
def buggyPlanStepNoDupGuard
    (paramNames : List String) (i : Nat) (lbl : String) (st : PlanState) :
    Except PlanError PlanState :=
  if lbl == "" then
    if st.seenNamed then Except.error .posAfterNamed
    else if st.nextPos ≥ paramNames.length then Except.error .arity
    else Except.ok
      { slots := st.slots.set st.nextPos (some i)
        argMap := st.argMap ++ [st.nextPos]
        nextPos := st.nextPos + 1
        seenNamed := false
        needsReorder := st.needsReorder || (st.nextPos != i) }
  else
    match findParamIndex paramNames lbl with
    | none => Except.error (.unknownArg lbl)
    | some p =>
        -- BUG: omits check `st.slots[p]? == some (some _)`!
        Except.ok
          { slots := st.slots.set p (some i)
            argMap := st.argMap ++ [p]
            nextPos := st.nextPos
            seenNamed := true
            needsReorder := st.needsReorder || (p != i) }

/-- **Negative Control 3 (`neg_omit_dup_guard_breaks_bijection`)**:
    Calling `f(10, a := 20)` (positional + named collision on `"a"`) is rejected by
    `planCallArgSlots` with `PlanError.dupArg "a"`. Omitting the duplicate guard silently
    overwrites slot `0` with argument `1`, breaking bijection (`argMap[0] = 0` but
    `slots[0] = some 1 ≠ some 0`). -/
theorem neg_omit_dup_guard_breaks_bijection :
    let st1 : PlanState :=
      { slots := [some 0, none], argMap := [0], nextPos := 1, seenNamed := false, needsReorder := false }
    let st2 : PlanState :=
      { slots := [some 1, none], argMap := [0, 0], nextPos := 1, seenNamed := true, needsReorder := true }
    planCallArgSlots ["a", "b"] [false, false] ["", "a"] = Except.error (.dupArg "a") ∧
    planCallArgSlots ["a", "b"] [false, false] ["a", "a"] = Except.error (.dupArg "a") ∧
    buggyPlanStepNoDupGuard ["a", "b"] 0 "" (initPlanState 2) = Except.ok st1 ∧
    buggyPlanStepNoDupGuard ["a", "b"] 1 "a" st1 = Except.ok st2 ∧
    st2.argMap[0]? = some 0 ∧ st2.slots[0]? = some (some 1) := by
  simp [planCallArgSlots, planLoop, planStep, initPlanState, findParamIndex, findParamIndexAux,
    buggyPlanStepNoDupGuard]

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.neg_omit_dup_guard_breaks_bijection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.neg_omit_dup_guard_breaks_bijection

/-- **Negative Control 4 (`neg_pos_after_named_unknown_wildcard_arity_missing_rejected`)**:
    Executable witness confirming exact fail-closed error codes for:
    - positional after named (`E_CALL_POS_AFTER_NAMED`),
    - unknown label & wildcard `"_"` label (`E_CALL_UNKNOWN_ARG`),
    - arity overflow (`E_CALL_ARITY`),
    - missing required parameter (`E_CALL_MISSING_ARG`),
    - method/UFCS receiver collision (`E_CALL_DUP_ARG` on `"this"`). -/
theorem neg_pos_after_named_unknown_wildcard_arity_missing_rejected :
    planCallArgSlots ["a", "b"] [false, false] ["b", ""] = Except.error .posAfterNamed ∧
    planCallArgSlots ["a", "b"] [false, false] ["zz", "b"] = Except.error (.unknownArg "zz") ∧
    planCallArgSlots ["_", "b"] [false, false] ["_", "b"] = Except.error (.unknownArg "_") ∧
    planCallArgSlots ["a", "b"] [false, false] ["", "", ""] = Except.error .arity ∧
    planCallArgSlots ["a", "b"] [false, false] ["b"] = Except.error (.missingArg "a") ∧
    planMethodCallArgSlots ["this", "x"] [false, false] ["this"] = Except.error (.dupArg "this") := by
  simp [planMethodCallArgSlots, planCallArgSlots, planLoop, planStep, initPlanState,
    findParamIndex, findParamIndexAux, validateMissingSlots, validateMissingSlotsAux, slotHasDefault]

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.neg_pos_after_named_unknown_wildcard_arity_missing_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.neg_pos_after_named_unknown_wildcard_arity_missing_rejected

/-- **Negative Control 5 (`neg_default_fill_mixed_pos_named_witness`)**:
    Executable positive/boundary witness matching `call_arg_reorder.zed` RTG tests:
    `f(a, b := 200, c := 300)` called as `f(10, c := 30)` yields `slotFromArg = [some 0, none, some 1]`,
    `argToSlot = [0, 2]`, `needsReorder = true`, `defaultCount = 1`, `missingDefaultSlots = [1]`,
    and `reorderArgWords = [10, 200, 30]`. -/
theorem neg_default_fill_mixed_pos_named_witness :
    let expectedPlan : ArgMapPlan :=
      { slotFromArg := [some 0, none, some 1]
        argToSlot := [0, 2]
        needsReorder := true
        defaultCount := 1 }
    planCallArgSlots ["a", "b", "c"] [false, true, true] ["", "c"] = Except.ok expectedPlan ∧
    missingDefaultSlots expectedPlan = [1] ∧
    reorderArgWords expectedPlan [10, 30] [100, 200, 300] = [10, 200, 30] := by
  simp [planCallArgSlots, planLoop, planStep, initPlanState, findParamIndex, findParamIndexAux,
    validateMissingSlots, validateMissingSlotsAux, slotHasDefault, missingDefaultSlots,
    missingDefaultSlotsAux, reorderArgWords, reorderArgWordsAux]

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.neg_default_fill_mixed_pos_named_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.neg_default_fill_mixed_pos_named_witness

/-- Buggy unguarded `planStep` that omits the `seenNamed` positional-after-named guard. -/
def buggyPlanStepNoPosAfterNamedGuard
    (paramNames : List String) (i : Nat) (lbl : String) (st : PlanState) :
    Except PlanError PlanState :=
  if lbl == "" then
    -- BUG: omits `if st.seenNamed then Except.error .posAfterNamed`!
    if st.nextPos ≥ paramNames.length then Except.error .arity
    else Except.ok
      { slots := st.slots.set st.nextPos (some i)
        argMap := st.argMap ++ [st.nextPos]
        nextPos := st.nextPos + 1
        seenNamed := st.seenNamed
        needsReorder := st.needsReorder || (st.nextPos != i) }
  else
    planStep paramNames i lbl st

/-- **Negative Control 6 (`neg_omit_seen_named_and_default_guards_unsound`)**:
    1. Calling `f(a := 10, 20)` is rejected by `planCallArgSlots` with `PlanError.posAfterNamed`;
       omitting the `seenNamed` guard silently overwrites slot `0` with argument `1`, breaking
       bijection (`argMap = [0, 0]`, `slots[0] = some 1`).
    2. Calling `f(b := 20)` when `a` has no default (`hasDefault = [false, false]`) is rejected
       by `planCallArgSlots` with `PlanError.missingArg "a"`; skipping `validateMissingSlots`
       and reordering with `defaultWords = [0, 0]` silently fabricates `0` for required slot `0`. -/
theorem neg_omit_seen_named_and_default_guards_unsound :
    let st1 : PlanState :=
      { slots := [some 0, none], argMap := [0], nextPos := 0, seenNamed := true, needsReorder := false }
    let st2 : PlanState :=
      { slots := [some 1, none], argMap := [0, 0], nextPos := 1, seenNamed := true, needsReorder := true }
    let unvalidatedPlan : ArgMapPlan :=
      { slotFromArg := [none, some 0], argToSlot := [1], needsReorder := true, defaultCount := 1 }
    planCallArgSlots ["a", "b"] [false, false] ["a", ""] = Except.error .posAfterNamed ∧
    buggyPlanStepNoPosAfterNamedGuard ["a", "b"] 0 "a" (initPlanState 2) = Except.ok st1 ∧
    buggyPlanStepNoPosAfterNamedGuard ["a", "b"] 1 "" st1 = Except.ok st2 ∧
    st2.argMap = [0, 0] ∧ st2.slots[0]? = some (some 1) ∧
    planCallArgSlots ["a", "b"] [false, false] ["b"] = Except.error (.missingArg "a") ∧
    reorderArgWords unvalidatedPlan [20] [0, 0] = [0, 20] := by
  simp [planCallArgSlots, planLoop, planStep, initPlanState, findParamIndex, findParamIndexAux,
    validateMissingSlots, validateMissingSlotsAux, slotHasDefault,
    buggyPlanStepNoPosAfterNamedGuard, reorderArgWords, reorderArgWordsAux]

/--
info: 'ZedVerify.Stage1S27NamedArgReorderSound.neg_omit_seen_named_and_default_guards_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1S27NamedArgReorderSound.neg_omit_seen_named_and_default_guards_unsound

end ZedVerify.Stage1S27NamedArgReorderSound
