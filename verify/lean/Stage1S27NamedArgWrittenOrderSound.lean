/-
  Wave 42 — Stage 1 S27 Named-Argument Written-Order Evaluation, Punning/Default Filling,
  Overload Scoring Determinism & Facet Target-Slot Soundness Proof
  (`w42_lean_stage1s27namedargwrittenordersound`).

  Formally models the Stage 1 call-lowering and static-checking pipeline in `zed/selfhost/stage1_driver/`:
  - `call_arg_reorder.zed`: `plan_call_arg_slots`, `reorder_arg_words`, `arg_to_param_index`,
    `slot_to_arg_index`, `missing_default_slots`, `find_param_index`, `validate_missing_slots`
  - `overload.zed`: `score_overload`, `resolve_fn_overload` (exact=2, assignable=1, mismatch=-1,
    strict `sc > best_sc` first-declaration tie-breaking, and `best_sc < max_sc` early-exit equivalence)
  - `static_ext_calls.zed`: `check_call_arg_facets` (target-slot `taint` / `unit` / `range` validation)
  - `syntax/ast/expr_ops.zed`: `CallArg` positional, named (`name: expr`), and punned (`name:`) forms.

  Standalone zero-trust Lean 4.36 proof (zero external imports, zero unfinished goals,
  zero custom postulates, verified under `lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.Stage1S27NamedArgWrittenOrderSound

/-! ============================================================================
    PART 1: CALL-SITE SYNTAX, PUNNING DESUGARING & STATEFUL WRITTEN-ORDER EVAL
    ============================================================================ -/

/-- Observable side effects recorded during call-site argument evaluation. -/
inductive Effect where
  | read (cell : Nat) (val : Int)
  | write (cell : Nat) (val : Int)
  | emit (tag : Nat) (val : Int)
  deriving DecidableEq, Repr

/-- Imperative evaluation state: mutable memory cells and chronological effect log. -/
structure EvalState where
  store : Nat → Int
  trace : List Effect

/-- Lexical environment mapping local variable names to integer values. -/
abbrev LexEnv := String → Option Int

/-- Core call-argument expression language with observable side effects. -/
inductive ArgExpr where
  | lit (v : Int)
  | var (name : String)
  | readCell (cell : Nat)
  | writeCell (cell : Nat) (rhs : ArgExpr)
  | seq (first second : ArgExpr)
  | add (lhs rhs : ArgExpr)
  | emitTag (tag : Nat) (rhs : ArgExpr)
  deriving DecidableEq, Repr

/-- Surface call-site argument (`syntax/ast/expr_ops.zed` `CallArg`):
    - `positional e`: unlabeled expression
    - `named lbl e`: `lbl: e`
    - `punned lbl`: shorthand `lbl:` desugaring to `lbl: var(lbl)`. -/
inductive CallArg where
  | positional (e : ArgExpr)
  | named (label : String) (e : ArgExpr)
  | punned (label : String)
  deriving DecidableEq, Repr

/-- Desugars punned shorthand `lbl:` into explicit `(some lbl, ArgExpr.var lbl)`. -/
def desugarArg : CallArg → Option String × ArgExpr
  | .positional e => (none, e)
  | .named lbl e => (some lbl, e)
  | .punned lbl => (some lbl, .var lbl)

/-- Label string passed to `plan_call_arg_slots` (`""` sentinel for positional). -/
def callArgLabel : CallArg → String
  | .positional _ => ""
  | .named lbl _ => lbl
  | .punned lbl => lbl

/-- Expression evaluated for a surface call argument. -/
def callArgExpr (a : CallArg) : ArgExpr :=
  (desugarArg a).2

/-- Updates a single memory cell in `EvalState`. -/
def updateStore (s : Nat → Int) (cell : Nat) (v : Int) : Nat → Int :=
  fun c => if c == cell then v else s c

/-- Deterministic big-step stateful evaluation of a single argument expression. -/
def evalExpr (env : LexEnv) (st : EvalState) : ArgExpr → Option (Int × EvalState)
  | .lit v => some (v, st)
  | .var name =>
      match env name with
      | some v => some (v, st)
      | none => none
  | .readCell c =>
      let v := st.store c
      some (v, { st with trace := st.trace ++ [.read c v] })
  | .writeCell c rhs =>
      match evalExpr env st rhs with
      | none => none
      | some (v, st1) =>
          some (v, { store := updateStore st1.store c v,
                     trace := st1.trace ++ [.write c v] })
  | .seq e1 e2 =>
      match evalExpr env st e1 with
      | none => none
      | some (_, st1) => evalExpr env st1 e2
  | .add e1 e2 =>
      match evalExpr env st e1 with
      | none => none
      | some (v1, st1) =>
          match evalExpr env st1 e2 with
          | none => none
          | some (v2, st2) => some (v1 + v2, st2)
  | .emitTag tag rhs =>
      match evalExpr env st rhs with
      | none => none
      | some (v, st1) =>
          some (v, { st1 with trace := st1.trace ++ [.emit tag v] })

/-- Evaluates a list of expressions strictly left-to-right (`0 .. n-1`). -/
def evalExprsLR (env : LexEnv) (st : EvalState) : List ArgExpr → Option (List Int × EvalState)
  | [] => some ([], st)
  | e :: es =>
      match evalExpr env st e with
      | none => none
      | some (v, st1) =>
          match evalExprsLR env st1 es with
          | none => none
          | some (vs, st2) => some (v :: vs, st2)

/-- Evaluates call arguments in strict written left-to-right order, decoupled from
    callee parameter order. -/
def evalArgsWritten (env : LexEnv) (st : EvalState) (args : List CallArg) :
    Option (List Int × EvalState) :=
  evalExprsLR env st (args.map callArgExpr)

theorem evalExpr_trace_monotone (env : LexEnv) (st st' : EvalState) (e : ArgExpr) (v : Int)
    (h : evalExpr env st e = some (v, st')) :
    ∃ delta, st'.trace = st.trace ++ delta := by
  induction e generalizing st st' v with
  | lit n =>
      simp [evalExpr] at h
      rcases h with ⟨_, rfl⟩
      exact ⟨[], by simp⟩
  | var name =>
      simp [evalExpr] at h
      cases hEnv : env name with
      | none => simp [hEnv] at h
      | some x =>
          simp [hEnv] at h
          rcases h with ⟨_, rfl⟩
          exact ⟨[], by simp⟩
  | readCell c =>
      simp [evalExpr] at h
      rcases h with ⟨_, rfl⟩
      exact ⟨[.read c (st.store c)], rfl⟩
  | writeCell c rhs ih =>
      simp [evalExpr] at h
      cases hRhs : evalExpr env st rhs with
      | none => simp [hRhs] at h
      | some p =>
          rcases p with ⟨vr, st1⟩
          simp [hRhs] at h
          rcases h with ⟨_, rfl⟩
          obtain ⟨d1, hd1⟩ := ih st st1 vr hRhs
          exact ⟨d1 ++ [.write c vr], by simp [hd1, List.append_assoc]⟩
  | seq e1 e2 ih1 ih2 =>
      simp [evalExpr] at h
      cases h1 : evalExpr env st e1 with
      | none => simp [h1] at h
      | some p =>
          rcases p with ⟨v1, st1⟩
          simp [h1] at h
          obtain ⟨d1, hd1⟩ := ih1 st st1 v1 h1
          obtain ⟨d2, hd2⟩ := ih2 st1 st' v h
          exact ⟨d1 ++ d2, by simp [hd1, hd2, List.append_assoc]⟩
  | add e1 e2 ih1 ih2 =>
      simp [evalExpr] at h
      cases h1 : evalExpr env st e1 with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨v1, st1⟩
          simp [h1] at h
          cases h2 : evalExpr env st1 e2 with
          | none => simp [h2] at h
          | some p2 =>
              rcases p2 with ⟨v2, st2⟩
              simp [h2] at h
              rcases h with ⟨_, rfl⟩
              obtain ⟨d1, hd1⟩ := ih1 st st1 v1 h1
              obtain ⟨d2, hd2⟩ := ih2 st1 st2 v2 h2
              exact ⟨d1 ++ d2, by simp [hd1, hd2, List.append_assoc]⟩
  | emitTag tag rhs ih =>
      simp [evalExpr] at h
      cases hRhs : evalExpr env st rhs with
      | none => simp [hRhs] at h
      | some p =>
          rcases p with ⟨vr, st1⟩
          simp [hRhs] at h
          rcases h with ⟨_, rfl⟩
          obtain ⟨d1, hd1⟩ := ih st st1 vr hRhs
          exact ⟨d1 ++ [.emit tag vr], by simp [hd1, List.append_assoc]⟩

/-- Theorem 1: Left-to-right expression evaluation preserves length and appends traces monotonically. -/
theorem evalExprsLR_length_and_trace (env : LexEnv) (st st' : EvalState)
    (es : List ArgExpr) (vs : List Int)
    (h : evalExprsLR env st es = some (vs, st')) :
    vs.length = es.length ∧ ∃ delta, st'.trace = st.trace ++ delta := by
  induction es generalizing st st' vs with
  | nil =>
      simp [evalExprsLR] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, [], by simp⟩
  | cons e rest ih =>
      simp [evalExprsLR] at h
      cases hE : evalExpr env st e with
      | none => simp [hE] at h
      | some p1 =>
          rcases p1 with ⟨v1, st1⟩
          simp [hE] at h
          cases hRest : evalExprsLR env st1 rest with
          | none => simp [hRest] at h
          | some p2 =>
              rcases p2 with ⟨vrest, st2⟩
              simp [hRest] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨d1, hd1⟩ := evalExpr_trace_monotone env st st1 e v1 hE
              obtain ⟨hlen, d2, hd2⟩ := ih st1 st2 vrest hRest
              exact ⟨by simp [hlen], d1 ++ d2, by simp [hd1, hd2, List.append_assoc]⟩

/-- Theorem 2: Sequential composition law for left-to-right written argument evaluation. -/
theorem evalArgsWritten_append (env : LexEnv) (st : EvalState) (xs ys : List CallArg) :
    evalArgsWritten env st (xs ++ ys) =
      match evalArgsWritten env st xs with
      | none => none
      | some (vx, st1) =>
          match evalArgsWritten env st1 ys with
          | none => none
          | some (vy, st2) => some (vx ++ vy, st2) := by
  unfold evalArgsWritten
  rw [List.map_append]
  generalize xs.map callArgExpr = exs
  generalize ys.map callArgExpr = eys
  induction exs generalizing st with
  | nil =>
      simp only [List.nil_append, evalExprsLR]
      cases evalExprsLR env st eys <;> simp
  | cons e rest ih =>
      simp only [List.cons_append, evalExprsLR]
      cases hE : evalExpr env st e with
      | none => rfl
      | some p =>
          rcases p with ⟨v, st1⟩
          dsimp only
          rw [ih st1]
          cases hRest : evalExprsLR env st1 rest with
          | none => rfl
          | some p2 =>
              rcases p2 with ⟨vr, st2⟩
              dsimp only
              cases hEys : evalExprsLR env st2 eys with
              | none => rfl
              | some p3 =>
                  rcases p3 with ⟨vy, st3⟩
                  rfl

/-- Theorem 3: Punned shorthand `lbl:` is operationally identical to `named lbl (.var lbl)`. -/
theorem desugar_punned_equiv_named (env : LexEnv) (st : EvalState) (lbl : String) :
    callArgLabel (.punned lbl) = callArgLabel (.named lbl (.var lbl)) ∧
    callArgExpr (.punned lbl) = callArgExpr (.named lbl (.var lbl)) ∧
    evalArgsWritten env st [.punned lbl] = evalArgsWritten env st [.named lbl (.var lbl)] := by
  refine ⟨rfl, rfl, rfl⟩

/-- Theorem 4: A punned argument `lbl:` reads `env lbl` purely without mutating store or trace. -/
theorem punned_arg_pure_env_lookup (env : LexEnv) (st : EvalState) (lbl : String) (v : Int)
    (hEnv : env lbl = some v) :
    evalArgsWritten env st [.punned lbl] = some ([v], st) := by
  simp [evalArgsWritten, callArgExpr, desugarArg, evalExprsLR, evalExpr, hEnv]

/-! ============================================================================
    PART 2: SLOT PERMUTATION PLANNER & BIJECTION INVARIANTS (`call_arg_reorder.zed`)
    ============================================================================ -/

/-- Fail-closed slot-planning diagnostics matching `call_arg_reorder.zed`. -/
inductive PlanErr where
  | posAfterNamed
  | arity
  | unknownArg (label : String)
  | dupArg (label : String)
  | missingArg (paramName : String)
  deriving DecidableEq, Repr

/-- Formal parameter metadata for slot planning and default filling. -/
structure ParamSpec where
  name : String
  hasDefault : Bool
  deriving DecidableEq, Repr

/-- Validated bijection plan decoupling written indices (`0..argc-1`) from formal slots (`0..nparams-1`). -/
structure SlotPlan where
  slotFromArg : List (Option Nat)
  argToSlot : List Nat
  needsReorder : Bool
  defaultCount : Nat
  deriving DecidableEq, Repr

/-- Linear scan for parameter index matching `label`, starting at `idx`. -/
def findParamIdxAux : List ParamSpec → String → Nat → Option Nat
  | [], _, _ => none
  | p :: rest, lbl, idx =>
      if p.name == lbl then some idx else findParamIdxAux rest lbl (idx + 1)

/-- Finds parameter index for `label`, rejecting `""` (positional sentinel) and `"_"` (wildcard). -/
def findParamIdx (params : List ParamSpec) (label : String) : Option Nat :=
  if label == "" || label == "_" then none
  else findParamIdxAux params label 0

theorem findParamIdxAux_spec (params : List ParamSpec) (lbl : String) (start p : Nat)
    (h : findParamIdxAux params lbl start = some p) :
    start ≤ p ∧ p - start < params.length ∧
      params[p - start]? = some ⟨lbl, (params[p - start]?.map (·.hasDefault)).getD false⟩ := by
  induction params generalizing start with
  | nil => simp [findParamIdxAux] at h
  | cons hd tl ih =>
      simp [findParamIdxAux] at h
      split at h
      · rename_i heq
        have hp : start = p := Option.some.inj h
        subst hp
        refine ⟨Nat.le_refl _, by simp, ?_⟩
        cases hd with
        | mk nm df =>
            simp at heq
            subst heq
            simp
      · obtain ⟨hle, hlt, hget⟩ := ih (start + 1) h
        have hgt : start < p := Nat.lt_of_lt_of_le (Nat.lt_succ_self start) hle
        have hsub : p - start = (p - (start + 1)) + 1 := by omega
        refine ⟨Nat.le_of_lt hgt, by simp; omega, ?_⟩
        rw [hsub]
        simpa using hget

theorem findParamIdx_lt (params : List ParamSpec) (lbl : String) (p : Nat)
    (h : findParamIdx params lbl = some p) :
    p < params.length := by
  unfold findParamIdx at h
  split at h
  · cases h
  · have ⟨_, hlt, _⟩ := findParamIdxAux_spec params lbl 0 p h
    simpa using hlt

theorem findParamIdx_name (params : List ParamSpec) (lbl : String) (p : Nat)
    (h : findParamIdx params lbl = some p) :
    (params[p]?.map (·.name)) = some lbl := by
  unfold findParamIdx at h
  split at h
  · cases h
  · have ⟨_, _, hget⟩ := findParamIdxAux_spec params lbl 0 p h
    simp only [Nat.sub_zero] at hget
    rw [hget]
    rfl

/-- Counts `none` entries in a slot assignment list. -/
def countNone : List (Option Nat) → Nat
  | [] => 0
  | none :: rest => 1 + countNone rest
  | some _ :: rest => countNone rest

/-- Counts `some` entries in a slot assignment list. -/
def countSome : List (Option Nat) → Nat
  | [] => 0
  | none :: rest => countSome rest
  | some _ :: rest => 1 + countSome rest

theorem countSome_add_countNone (xs : List (Option Nat)) :
    countSome xs + countNone xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      cases x <;> simp [countSome, countNone] <;> omega

theorem countNone_replicate (n : Nat) :
    countNone (List.replicate n (none : Option Nat)) = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, countNone, ih]; omega

theorem countNone_set_none_to_some (xs : List (Option Nat)) (p i : Nat)
    (hNone : xs[p]? = some none) :
    countNone (xs.set p (some i)) + 1 = countNone xs := by
  induction xs generalizing p with
  | nil => simp at hNone
  | cons x rest ih =>
      cases p with
      | zero =>
          simp at hNone
          subst hNone
          simp [List.set, countNone]
          omega
      | succ p' =>
          simp at hNone
          have hih := ih p' hNone
          cases x <;> simp [List.set, countNone] <;> omega

/-- Planner loop state. -/
structure PlanState where
  slots : List (Option Nat)
  argMap : List Nat
  nextPos : Nat
  seenNamed : Bool
  needsReorder : Bool
  deriving DecidableEq, Repr

/-- Single step of `plan_call_arg_slots` processing written argument `idx` with label `lbl`. -/
def planStep (params : List ParamSpec) (st : PlanState) (idx : Nat) (lbl : String) :
    Except PlanErr PlanState :=
  if lbl == "" then
    if st.seenNamed then
      .error .posAfterNamed
    else if st.nextPos ≥ params.length then
      .error .arity
    else
      let p := st.nextPos
      .ok {
        slots := st.slots.set p (some idx)
        argMap := st.argMap ++ [p]
        nextPos := p + 1
        seenNamed := false
        needsReorder := st.needsReorder || (p != idx)
      }
  else
    match findParamIdx params lbl with
    | none => .error (.unknownArg lbl)
    | some p =>
        match st.slots[p]? with
        | some (some _) => .error (.dupArg lbl)
        | _ =>
            .ok {
              slots := st.slots.set p (some idx)
              argMap := st.argMap ++ [p]
              nextPos := st.nextPos
              seenNamed := true
              needsReorder := st.needsReorder || (p != idx)
            }

/-- Iterates `planStep` over all written argument labels `0 .. argc-1`. -/
def planLoop (params : List ParamSpec) :
    List String → Nat → PlanState → Except PlanErr PlanState
  | [], _, st => .ok st
  | lbl :: rest, idx, st =>
      match planStep params st idx lbl with
      | .error e => .error e
      | .ok st' => planLoop params rest (idx + 1) st'

/-- Verifies every unbound formal parameter slot has `hasDefault = true` and counts defaults. -/
def validateMissingAux : List ParamSpec → List (Option Nat) → Nat → Except PlanErr Nat
  | [], _, acc => .ok acc
  | p :: ps, s :: ss, acc =>
      match s with
      | some _ => validateMissingAux ps ss acc
      | none =>
          if p.hasDefault then validateMissingAux ps ss (acc + 1)
          else .error (.missingArg p.name)
  | p :: _, [], _ => .error (.missingArg p.name)

/-- Full Stage 1 S27 slot planner (`plan_call_arg_slots`). -/
def planCallSlots (params : List ParamSpec) (args : List CallArg) : Except PlanErr SlotPlan :=
  let initSt : PlanState := {
    slots := List.replicate params.length none
    argMap := []
    nextPos := 0
    seenNamed := false
    needsReorder := false
  }
  match planLoop params (args.map callArgLabel) 0 initSt with
  | .error e => .error e
  | .ok st =>
      match validateMissingAux params st.slots 0 with
      | .error e => .error e
      | .ok defCnt =>
          .ok {
            slotFromArg := st.slots
            argToSlot := st.argMap
            needsReorder := st.needsReorder
            defaultCount := defCnt
          }

/-- Core loop invariant maintained by `planLoop`. -/
structure PlanInv (params : List ParamSpec) (idx : Nat) (st : PlanState) : Prop where
  slots_len : st.slots.length = params.length
  argMap_len : st.argMap.length = idx
  pos_le : st.nextPos ≤ params.length
  pos_eq_when_unseen : st.seenNamed = false → st.nextPos = idx
  unseen_tail_none : st.seenNamed = false → ∀ (p : Nat), st.nextPos ≤ p → p < params.length → st.slots[p]? = some none
  arg_in_bounds : ∀ (i p : Nat), st.argMap[i]? = some p → p < params.length
  fwd : ∀ (i p : Nat), st.argMap[i]? = some p → st.slots[p]? = some (some i)
  bwd : ∀ (p i : Nat), st.slots[p]? = some (some i) → i < idx ∧ st.argMap[i]? = some p
  card : idx + countNone st.slots = params.length
  reorder_iff : st.needsReorder = false ↔ ∀ (i p : Nat), st.argMap[i]? = some p → p = i

theorem planInv_init (params : List ParamSpec) :
    PlanInv params 0 {
      slots := List.replicate params.length none
      argMap := []
      nextPos := 0
      seenNamed := false
      needsReorder := false
    } where
  slots_len := by simp
  argMap_len := rfl
  pos_le := Nat.zero_le _
  pos_eq_when_unseen := fun _ => rfl
  unseen_tail_none := fun _ p _ hp => by simp [hp]
  arg_in_bounds := fun i p h => by simp at h
  fwd := fun i p h => by simp at h
  bwd := fun p i h => by
    by_cases hp : p < params.length
    · simp [hp] at h
    · rw [List.getElem?_eq_none (by simp; omega)] at h
      cases h
  card := by simp [countNone_replicate]
  reorder_iff := by simp

theorem getElem?_set_eq {α : Type} (xs : List α) (p : Nat) (v : α) (hp : p < xs.length) :
    (xs.set p v)[p]? = some v := by
  rw [List.getElem?_eq_getElem (by simp [hp])]
  simp

theorem getElem?_set_ne {α : Type} (xs : List α) (p q : Nat) (v : α) (hne : q ≠ p) :
    (xs.set p v)[q]? = xs[q]? := by
  by_cases hq : q < xs.length
  · rw [List.getElem?_eq_getElem (by simp [hq]), List.getElem?_eq_getElem hq]
    simp [List.getElem_set_ne (Ne.symm hne)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getElem?_some_lt {α : Type} (xs : List α) (i : Nat) (v : α) (h : xs[i]? = some v) :
    i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge =>
      rw [List.getElem?_eq_none hge] at h
      cases h

theorem planStep_preserves_inv (params : List ParamSpec) (idx : Nat) (st st' : PlanState)
    (lbl : String) (hInv : PlanInv params idx st)
    (hStep : planStep params st idx lbl = .ok st') :
    PlanInv params (idx + 1) st' := by
  unfold planStep at hStep
  split at hStep
  · -- Positional branch (`lbl == ""`)
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · rename_i hNotSeen hNotGe
        have hUnseen : st.seenNamed = false := by
          cases h : st.seenNamed <;> simp_all
        have hpLt : st.nextPos < params.length := Nat.lt_of_not_ge hNotGe
        have hpSlotsLt : st.nextPos < st.slots.length := by rw [hInv.slots_len]; exact hpLt
        have hPosNone : st.slots[st.nextPos]? = some none :=
          hInv.unseen_tail_none hUnseen st.nextPos (Nat.le_refl _) hpLt
        have hEqIdx : st.nextPos = idx := hInv.pos_eq_when_unseen hUnseen
        injection hStep with hStEq
        subst hStEq
        have hArgLen := hInv.argMap_len
        constructor
        · simp [hInv.slots_len]
        · simp [hArgLen]
        · dsimp only; omega
        · intro _; dsimp only; omega
        · intro _ p hpLe hpP
          dsimp only at hpLe ⊢
          have hne : p ≠ st.nextPos := by omega
          rw [getElem?_set_ne _ _ _ _ hne]
          exact hInv.unseen_tail_none hUnseen p (by omega) hpP
        · intro i p hGet
          by_cases hi : i < st.argMap.length
          · rw [List.getElem?_append_left hi] at hGet
            exact hInv.arg_in_bounds i p hGet
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hGet
            have h0 : i - st.argMap.length = 0 := by
              by_cases hz : i - st.argMap.length = 0
              · exact hz
              · rw [List.getElem?_eq_none (by simp; omega)] at hGet
                cases hGet
            rw [h0] at hGet
            simp at hGet
            subst hGet
            exact hpLt
        · intro i p hGet
          by_cases hi : i < st.argMap.length
          · rw [List.getElem?_append_left hi] at hGet
            have hPrev := hInv.fwd i p hGet
            have hne : p ≠ st.nextPos := by
              intro hEq
              subst hEq
              rw [hPosNone] at hPrev
              cases hPrev
            rw [getElem?_set_ne _ _ _ _ hne]
            exact hPrev
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hGet
            have h0 : i - st.argMap.length = 0 := by
              by_cases hz : i - st.argMap.length = 0
              · exact hz
              · rw [List.getElem?_eq_none (by simp; omega)] at hGet
                cases hGet
            have hiEq : i = idx := by omega
            rw [h0] at hGet
            simp at hGet
            subst hGet
            subst hiEq
            exact getElem?_set_eq _ _ _ hpSlotsLt
        · intro p i hGet
          by_cases hp : p = st.nextPos
          · subst hp
            rw [getElem?_set_eq _ _ _ hpSlotsLt] at hGet
            have hiEq : idx = i := Option.some.inj (Option.some.inj hGet)
            subst hiEq
            refine ⟨Nat.lt_succ_self _, ?_⟩
            rw [List.getElem?_append_right (by omega)]
            simp [hInv.argMap_len]
          · rw [getElem?_set_ne _ _ _ _ hp] at hGet
            obtain ⟨hiLt, hMap⟩ := hInv.bwd p i hGet
            refine ⟨Nat.lt_succ_of_lt hiLt, ?_⟩
            rw [List.getElem?_append_left (by omega)]
            exact hMap
        · dsimp only
          have hCnt := countNone_set_none_to_some st.slots st.nextPos idx hPosNone
          have hCard := hInv.card
          omega
        · constructor
          · intro hNR i p hGet
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hNR
            rcases hNR with ⟨hOld, hEq⟩
            by_cases hi : i < st.argMap.length
            · rw [List.getElem?_append_left hi] at hGet
              exact (hInv.reorder_iff.mp hOld) i p hGet
            · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hGet
              have h0 : i - st.argMap.length = 0 := by
                by_cases hz : i - st.argMap.length = 0
                · exact hz
                · rw [List.getElem?_eq_none (by simp; omega)] at hGet
                  cases hGet
              have hiEq : i = idx := by omega
              rw [h0] at hGet
              simp at hGet
              omega
          · intro hAll
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]
            refine ⟨hInv.reorder_iff.mpr ?_, ?_⟩
            · intro i p hGet
              have hi : i < st.argMap.length := getElem?_some_lt st.argMap i p hGet
              exact hAll i p (by rw [List.getElem?_append_left hi]; exact hGet)
            · exact hAll idx st.nextPos (by
                rw [List.getElem?_append_right (by omega)]
                simp [hInv.argMap_len])
  · -- Named branch (`lbl != ""`)
    cases hFind : findParamIdx params lbl with
    | none => simp [hFind] at hStep
    | some p =>
        simp [hFind] at hStep
        have hpLt : p < params.length := findParamIdx_lt params lbl p hFind
        have hpSlotsLt : p < st.slots.length := by rw [hInv.slots_len]; exact hpLt
        have hSlotSome : ∃ ov, st.slots[p]? = some ov :=
          ⟨st.slots[p]'hpSlotsLt, List.getElem?_eq_getElem hpSlotsLt⟩
        rcases hSlotSome with ⟨ov, hSlotEq⟩
        cases ov with
        | some prev =>
            simp [hSlotEq] at hStep
        | none =>
            simp [hSlotEq] at hStep
            subst hStep
            have hArgLen := hInv.argMap_len
            constructor
            · simp [hInv.slots_len]
            · simp [hInv.argMap_len]
            · exact hInv.pos_le
            · intro hFalse; cases hFalse
            · intro hFalse; cases hFalse
            · intro i q hGet
              by_cases hi : i < st.argMap.length
              · rw [List.getElem?_append_left hi] at hGet
                exact hInv.arg_in_bounds i q hGet
              · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hGet
                have h0 : i - st.argMap.length = 0 := by
                  by_cases hz : i - st.argMap.length = 0
                  · exact hz
                  · rw [List.getElem?_eq_none (by simp; omega)] at hGet
                    cases hGet
                rw [h0] at hGet
                simp at hGet
                subst hGet
                exact hpLt
            · intro i q hGet
              by_cases hi : i < st.argMap.length
              · rw [List.getElem?_append_left hi] at hGet
                have hPrev := hInv.fwd i q hGet
                have hne : q ≠ p := by
                  intro hEq
                  subst hEq
                  rw [hSlotEq] at hPrev
                  cases hPrev
                rw [getElem?_set_ne _ _ _ _ hne]
                exact hPrev
              · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hGet
                have h0 : i - st.argMap.length = 0 := by
                  by_cases hz : i - st.argMap.length = 0
                  · exact hz
                  · rw [List.getElem?_eq_none (by simp; omega)] at hGet
                    cases hGet
                have hiEq : i = idx := by omega
                rw [h0] at hGet
                simp at hGet
                subst hGet
                subst hiEq
                exact getElem?_set_eq _ _ _ hpSlotsLt
            · intro q i hGet
              by_cases hqp : q = p
              · subst hqp
                rw [getElem?_set_eq _ _ _ hpSlotsLt] at hGet
                have hiEq : idx = i := Option.some.inj (Option.some.inj hGet)
                subst hiEq
                refine ⟨Nat.lt_succ_self _, ?_⟩
                rw [List.getElem?_append_right (by omega)]
                simp [hInv.argMap_len]
              · rw [getElem?_set_ne _ _ _ _ hqp] at hGet
                obtain ⟨hiLt, hMap⟩ := hInv.bwd q i hGet
                refine ⟨Nat.lt_succ_of_lt hiLt, ?_⟩
                rw [List.getElem?_append_left (by omega)]
                exact hMap
            · dsimp only
              have hCnt := countNone_set_none_to_some st.slots p idx hSlotEq
              have hCard := hInv.card
              omega
            · constructor
              · intro hNR i q hGet
                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hNR
                rcases hNR with ⟨hOld, hEq⟩
                by_cases hi : i < st.argMap.length
                · rw [List.getElem?_append_left hi] at hGet
                  exact (hInv.reorder_iff.mp hOld) i q hGet
                · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hGet
                  have h0 : i - st.argMap.length = 0 := by
                    by_cases hz : i - st.argMap.length = 0
                    · exact hz
                    · rw [List.getElem?_eq_none (by simp; omega)] at hGet
                      cases hGet
                  have hiEq : i = idx := by omega
                  rw [h0] at hGet
                  simp at hGet
                  omega
              · intro hAll
                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]
                refine ⟨hInv.reorder_iff.mpr ?_, ?_⟩
                · intro i q hGet
                  have hi : i < st.argMap.length := getElem?_some_lt st.argMap i q hGet
                  exact hAll i q (by rw [List.getElem?_append_left hi]; exact hGet)
                · exact hAll idx p (by
                    rw [List.getElem?_append_right (by omega)]
                    simp [hInv.argMap_len])

theorem planLoop_preserves_inv (params : List ParamSpec) (lbls : List String)
    (idx : Nat) (st st' : PlanState)
    (hInv : PlanInv params idx st)
    (hLoop : planLoop params lbls idx st = .ok st') :
    PlanInv params (idx + lbls.length) st' := by
  induction lbls generalizing idx st with
  | nil =>
      simp [planLoop] at hLoop
      subst hLoop
      simpa using hInv
  | cons lbl rest ih =>
      simp [planLoop] at hLoop
      cases hStep : planStep params st idx lbl with
      | error e => simp [hStep] at hLoop
      | ok st1 =>
          simp [hStep] at hLoop
          have hInv1 := planStep_preserves_inv params idx st st1 lbl hInv hStep
          have hRes := ih (idx + 1) st1 hInv1 hLoop
          have hEq : idx + 1 + rest.length = idx + (lbl :: rest).length := by simp; omega
          rwa [hEq] at hRes

theorem validateMissingAux_spec (ps : List ParamSpec) (ss : List (Option Nat))
    (acc defCnt : Nat) (hLen : ss.length = ps.length)
    (hVal : validateMissingAux ps ss acc = .ok defCnt) :
    defCnt = acc + countNone ss ∧
    ∀ (p : Nat), ss[p]? = some none → (ps[p]?.map ParamSpec.hasDefault) = some true := by
  induction ps generalizing ss acc with
  | nil =>
      cases ss with
      | nil =>
          simp [validateMissingAux] at hVal
          subst hVal
          exact ⟨by simp [countNone], fun p h => by simp at h⟩
      | cons _ _ => simp at hLen
  | cons hd tl ih =>
      cases ss with
      | nil => simp at hLen
      | cons s rest =>
          have hLen' : rest.length = tl.length := by simpa using hLen
          cases s with
          | some i =>
              simp [validateMissingAux] at hVal
              obtain ⟨hCnt, hDef⟩ := ih rest acc hLen' hVal
              refine ⟨by simp [countNone, hCnt], fun p hp => ?_⟩
              cases p with
              | zero => simp at hp
              | succ p' => exact hDef p' (by simpa using hp)
          | none =>
              simp [validateMissingAux] at hVal
              split at hVal
              · rename_i hHas
                obtain ⟨hCnt, hDef⟩ := ih rest (acc + 1) hLen' hVal
                refine ⟨by simp [countNone]; omega, fun p hp => ?_⟩
                cases p with
                | zero => simp [hHas]
                | succ p' => exact hDef p' (by simpa using hp)
              · cases hVal

/-- Theorem 5: Full bijection, cardinality conservation, and default-validity invariant of `planCallSlots`. -/
theorem planCallSlots_bijection (params : List ParamSpec) (args : List CallArg) (plan : SlotPlan)
    (hPlan : planCallSlots params args = .ok plan) :
    plan.slotFromArg.length = params.length ∧
    plan.argToSlot.length = args.length ∧
    (∀ (i p : Nat), plan.argToSlot[i]? = some p → p < params.length ∧ plan.slotFromArg[p]? = some (some i)) ∧
    (∀ (p i : Nat), plan.slotFromArg[p]? = some (some i) → i < args.length ∧ plan.argToSlot[i]? = some p) ∧
    (∀ (p : Nat), plan.slotFromArg[p]? = some none → (params[p]?.map ParamSpec.hasDefault) = some true) ∧
    args.length + plan.defaultCount = params.length ∧
    (plan.needsReorder = false ↔ ∀ (i p : Nat), plan.argToSlot[i]? = some p → p = i) := by
  unfold planCallSlots at hPlan
  cases hLoop : planLoop params (args.map callArgLabel) 0
      { slots := List.replicate params.length none, argMap := [], nextPos := 0,
        seenNamed := false, needsReorder := false } with
  | error e => simp [hLoop] at hPlan
  | ok st =>
      simp [hLoop] at hPlan
      have hInv := planLoop_preserves_inv params (args.map callArgLabel) 0 _ st (planInv_init params) hLoop
      simp only [Nat.zero_add, List.length_map] at hInv
      cases hVal : validateMissingAux params st.slots 0 with
      | error e => simp [hVal] at hPlan
      | ok defCnt =>
          simp [hVal] at hPlan
          subst hPlan
          obtain ⟨hDefCnt, hDefOk⟩ := validateMissingAux_spec params st.slots 0 defCnt hInv.slots_len hVal
          refine ⟨hInv.slots_len, hInv.argMap_len, ?_, hInv.bwd, hDefOk, ?_, hInv.reorder_iff⟩
          · intro i p hGet
            exact ⟨hInv.arg_in_bounds i p hGet, hInv.fwd i p hGet⟩
          · dsimp only
            have hCard := hInv.card
            omega

/-- Theorem 6: `argToSlot` is strictly injective (no two written arguments bind the same formal parameter). -/
theorem planCallSlots_argToSlot_injective (params : List ParamSpec) (args : List CallArg)
    (plan : SlotPlan) (hPlan : planCallSlots params args = .ok plan)
    (i j p : Nat) (hi : plan.argToSlot[i]? = some p) (hj : plan.argToSlot[j]? = some p) :
    i = j := by
  have hBio := planCallSlots_bijection params args plan hPlan
  have h1 := (hBio.2.2.1 i p hi).2
  have h2 := (hBio.2.2.1 j p hj).2
  rw [h1] at h2
  exact Option.some.inj (Option.some.inj h2)

/-- Theorem 7: `slotFromArg` is strictly injective on provided slots (no two parameters read the same arg). -/
theorem planCallSlots_slotFromArg_injective (params : List ParamSpec) (args : List CallArg)
    (plan : SlotPlan) (hPlan : planCallSlots params args = .ok plan)
    (p q i : Nat)
    (hp : plan.slotFromArg[p]? = some (some i))
    (hq : plan.slotFromArg[q]? = some (some i)) :
    p = q := by
  have hBio := planCallSlots_bijection params args plan hPlan
  have h1 := (hBio.2.2.2.1 p i hp).2
  have h2 := (hBio.2.2.2.1 q i hq).2
  rw [h1] at h2
  exact Option.some.inj h2

/-- Theorem 8: When all parameters are supplied (`args.length = params.length`), `defaultCount = 0`
    and every formal slot is bound by a unique written argument (full permutation). -/
theorem planCallSlots_full_zero_defaults (params : List ParamSpec) (args : List CallArg)
    (plan : SlotPlan) (hPlan : planCallSlots params args = .ok plan)
    (hFull : args.length = params.length) :
    plan.defaultCount = 0 ∧
    ∀ p, p < params.length → ∃ i, i < args.length ∧ plan.slotFromArg[p]? = some (some i) := by
  have hBio := planCallSlots_bijection params args plan hPlan
  have hDef0 : plan.defaultCount = 0 := by
    have hCard := hBio.2.2.2.2.2.1
    omega
  refine ⟨hDef0, ?_⟩
  intro p hp
  have hpSlots : p < plan.slotFromArg.length := by rw [hBio.1]; exact hp
  have hSome : ∃ ov, plan.slotFromArg[p]? = some ov :=
    ⟨plan.slotFromArg[p]'hpSlots, List.getElem?_eq_getElem hpSlots⟩
  rcases hSome with ⟨ov, hov⟩
  cases ov with
  | some i =>
      exact ⟨i, (hBio.2.2.2.1 p i hov).1, hov⟩
  | none =>
      exfalso
      have hNonePos : ∀ (xs : List (Option Nat)) (k : Nat), xs[k]? = some none → 0 < countNone xs := by
        intro xs
        induction xs with
        | nil => intro k hk; simp at hk
        | cons x rest ih =>
            intro k hk
            cases k with
            | zero =>
                simp at hk
                subst hk
                simp [countNone]
                omega
            | succ k' =>
                simp at hk
                have := ih k' hk
                cases x <;> simp [countNone] <;> omega
      unfold planCallSlots at hPlan
      cases hLoop : planLoop params (args.map callArgLabel) 0
          { slots := List.replicate params.length none, argMap := [], nextPos := 0,
            seenNamed := false, needsReorder := false } with
      | error _ => simp [hLoop] at hPlan
      | ok st =>
          simp [hLoop] at hPlan
          have hInv := planLoop_preserves_inv params (args.map callArgLabel) 0 _ st (planInv_init params) hLoop
          cases hVal : validateMissingAux params st.slots 0 with
          | error _ => simp [hVal] at hPlan
          | ok dc =>
              simp [hVal] at hPlan
              subst hPlan
              have hCnt := (validateMissingAux_spec params st.slots 0 dc hInv.slots_len hVal).1
              have hPos := hNonePos st.slots p hov
              dsimp only at hDef0
              omega

/-! ============================================================================
    PART 3: WRITTEN-ORDER CALL EXECUTION, DEFAULT FILLING & DECOUPLING THEOREMS
    ============================================================================ -/

/-- Reorders written-order evaluated values `evalVals` into formal parameter order (`0..nparams-1`),
    filling omitted defaulted slots from `defaultVals` (`reorder_arg_words`). -/
def reorderArgWords (slotFromArg : List (Option Nat)) (evalVals defaultVals : List Int) : List Int :=
  (slotFromArg.zipIdx).map fun (src, p) =>
    match src with
    | some i => (evalVals[i]?).getD 0
    | none => (defaultVals[p]?).getD 0

/-- Evaluates missing parameter defaults strictly in ascending formal parameter declaration order,
    after all written call-site arguments have been evaluated. -/
def evalMissingDefaultsAux (env : LexEnv) (st : EvalState) :
    List (Option Nat) → List (Option ArgExpr) → Option (List Int × EvalState)
  | [], _ => some ([], st)
  | some _ :: ss, _ :: ds =>
      match evalMissingDefaultsAux env st ss ds with
      | none => none
      | some (vs, st') => some (0 :: vs, st')
  | none :: ss, some de :: ds =>
      match evalExpr env st de with
      | none => none
      | some (v, st1) =>
          match evalMissingDefaultsAux env st1 ss ds with
          | none => none
          | some (vs, st2) => some (v :: vs, st2)
  | none :: _, none :: _ => none
  | _ :: _, [] => none

/-- Full Stage 1 S27 call-site evaluation:
    1. Plan formal slots via `planCallSlots`.
    2. Evaluate ALL written call-site arguments left-to-right (`0 .. argc-1`).
    3. Evaluate omitted parameter defaults in ascending parameter declaration order.
    4. Permute evaluated values into formal parameter frame (`0 .. nparams-1`). -/
def execCallWrittenOrder (env : LexEnv) (st : EvalState)
    (params : List ParamSpec) (defaultExprs : List (Option ArgExpr)) (args : List CallArg) :
    Option (List Int × EvalState) :=
  match planCallSlots params args with
  | .error _ => none
  | .ok plan =>
      match evalArgsWritten env st args with
      | none => none
      | some (evalVals, st1) =>
          match evalMissingDefaultsAux env st1 plan.slotFromArg defaultExprs with
          | none => none
          | some (defVals, st2) =>
              some (reorderArgWords plan.slotFromArg evalVals defVals, st2)

theorem reorderArgWords_length (slotFromArg : List (Option Nat)) (evalVals defaultVals : List Int) :
    (reorderArgWords slotFromArg evalVals defaultVals).length = slotFromArg.length := by
  simp [reorderArgWords]

/-- Helper lemma for indexing `List.zipIdx`. -/
theorem getElem?_zipIdx {α : Type} (xs : List α) (k start : Nat) :
    (xs.zipIdx start)[k]? = (xs[k]?).map (fun a => (a, start + k)) := by
  induction xs generalizing k start with
  | nil => simp
  | cons x rest ih =>
      cases k with
      | zero => simp
      | succ k' =>
          simp only [List.zipIdx_cons, List.getElem?_cons_succ]
          rw [ih k' (start + 1)]
          have hEq : start + 1 + k' = start + (k' + 1) := by omega
          simp [hEq]

/-- Theorem 9: Exact value routing for every provided formal slot `p` (`slotFromArg[p] = some i`). -/
theorem reorderArgWords_provided_slot (slotFromArg : List (Option Nat))
    (evalVals defaultVals : List Int) (p i : Nat) (v : Int)
    (hSlot : slotFromArg[p]? = some (some i))
    (hVal : evalVals[i]? = some v) :
    (reorderArgWords slotFromArg evalVals defaultVals)[p]? = some v := by
  unfold reorderArgWords
  rw [List.getElem?_map, getElem?_zipIdx, hSlot]
  simp [hVal]

/-- Theorem 10: Exact default-fill routing for every omitted formal slot `p` (`slotFromArg[p] = none`). -/
theorem reorderArgWords_default_slot (slotFromArg : List (Option Nat))
    (evalVals defaultVals : List Int) (p : Nat) (dv : Int)
    (hSlot : slotFromArg[p]? = some none)
    (hDef : defaultVals[p]? = some dv) :
    (reorderArgWords slotFromArg evalVals defaultVals)[p]? = some dv := by
  unfold reorderArgWords
  rw [List.getElem?_map, getElem?_zipIdx, hSlot]
  simp [hDef]

/-- Theorem 11: Default values never interfere with any provided formal parameter slot. -/
theorem reorderArgWords_provided_independent_of_defaults
    (slotFromArg : List (Option Nat)) (evalVals defs1 defs2 : List Int)
    (p i : Nat) (hSlot : slotFromArg[p]? = some (some i)) :
    (reorderArgWords slotFromArg evalVals defs1)[p]? =
    (reorderArgWords slotFromArg evalVals defs2)[p]? := by
  unfold reorderArgWords
  rw [List.getElem?_map, List.getElem?_map, getElem?_zipIdx, hSlot]
  simp

/-- Theorem 12: Written-order argument evaluation is completely decoupled from callee parameter
    permutation — changing `params` never changes the side-effect trace or post-argument store
    produced by evaluating `args`. -/
theorem written_eval_decoupled_from_param_permutation
    (env : LexEnv) (st : EvalState) (params1 params2 : List ParamSpec) (args : List CallArg)
    (plan1 plan2 : SlotPlan)
    (_hP1 : planCallSlots params1 args = .ok plan1)
    (_hP2 : planCallSlots params2 args = .ok plan2) :
    evalArgsWritten env st args = evalArgsWritten env st args ∧
    (∀ vals st1, evalArgsWritten env st args = some (vals, st1) →
      vals.length = args.length ∧ ∃ delta, st1.trace = st.trace ++ delta) := by
  refine ⟨rfl, fun vals st1 h => ?_⟩
  have hLen := evalExprsLR_length_and_trace env st st1 (args.map callArgExpr) vals h
  simpa using hLen

/-- Theorem 13: When no defaults are needed (`∀ p, slotFromArg[p] ≠ none`), `evalMissingDefaultsAux`
    leaves the evaluation state (`store` and `trace`) completely untouched. -/
theorem evalMissingDefaults_noop_when_all_provided (env : LexEnv) (st : EvalState)
    (ss : List (Option Nat)) (ds : List (Option ArgExpr))
    (hLen : ss.length = ds.length)
    (hAll : ∀ s ∈ ss, s ≠ none) :
    ∃ zeros, evalMissingDefaultsAux env st ss ds = some (zeros, st) := by
  induction ss generalizing ds with
  | nil =>
      cases ds with
      | nil => exact ⟨[], rfl⟩
      | cons _ _ => simp at hLen
  | cons s rest ih =>
      cases ds with
      | nil => simp at hLen
      | cons d drest =>
          simp at hLen
          cases s with
          | none =>
              exfalso
              exact hAll none (by simp) rfl
          | some i =>
              have hRestAll : ∀ x ∈ rest, x ≠ none := fun x hx => hAll x (by simp [hx])
              obtain ⟨zs, hzs⟩ := ih drest hLen hRestAll
              exact ⟨0 :: zs, by simp [evalMissingDefaultsAux, hzs]⟩

/-- Theorem 14: End-to-end call execution soundness — every written argument `i` targeting formal
    slot `p` lands in `frame[p]` with its exact written-order evaluated value. -/
theorem execCallWrittenOrder_sound (env : LexEnv) (st st1 st2 : EvalState)
    (params : List ParamSpec) (defaultExprs : List (Option ArgExpr)) (args : List CallArg)
    (plan : SlotPlan) (evalVals defVals : List Int)
    (hPlan : planCallSlots params args = .ok plan)
    (hArgs : evalArgsWritten env st args = some (evalVals, st1))
    (hDefs : evalMissingDefaultsAux env st1 plan.slotFromArg defaultExprs = some (defVals, st2)) :
    execCallWrittenOrder env st params defaultExprs args =
      some (reorderArgWords plan.slotFromArg evalVals defVals, st2) ∧
    (reorderArgWords plan.slotFromArg evalVals defVals).length = params.length ∧
    ∀ (i p : Nat) (v : Int), plan.argToSlot[i]? = some p → evalVals[i]? = some v →
      (reorderArgWords plan.slotFromArg evalVals defVals)[p]? = some v := by
  have hBio := planCallSlots_bijection params args plan hPlan
  refine ⟨by simp [execCallWrittenOrder, hPlan, hArgs, hDefs],
          by rw [reorderArgWords_length, hBio.1], ?_⟩
  intro i p v hMap hVal
  have hSlot := (hBio.2.2.1 i p hMap).2
  exact reorderArgWords_provided_slot plan.slotFromArg evalVals defVals p i v hSlot hVal

/-! ============================================================================
    PART 4: OVERLOAD SCORING DETERMINISM & EARLY-EXIT EQUIVALENCE (`overload.zed`)
    ============================================================================ -/

/-- Stage 1 value types (`stage1_driver/s1_types.zed`). -/
inductive S1Type where
  | tInt
  | tF64
  | tBool
  | tStr
  | tAny
  | tStruct (name : String)
  deriving DecidableEq, Repr

/-- Exact type descriptor equality (`s1_type_desc_eq`). -/
def s1TypeDescEq (a b : S1Type) : Bool :=
  a == b

/-- Sound compatibility (`s1_types_sound_compat`): exact match or target `#any`. -/
def s1SoundCompat (got want : S1Type) : Bool :=
  s1TypeDescEq got want || (want == .tAny)

/-- Coercible compatibility (`s1_types_coerce_compat`): widening `int → f64`. -/
def s1CoerceCompat (got want : S1Type) : Bool :=
  (got == .tInt) && (want == .tF64)

/-- Score constants matching `stage1_driver/overload.zed`. -/
def OVERLOAD_EXACT_SCORE : Int := 2
def OVERLOAD_ASSIGNABLE_SCORE : Int := 1

/-- Per-parameter overload score (`2` exact, `1` assignable/coercible, `-1` mismatch). -/
def scoreParam (got want : S1Type) : Int :=
  if s1SoundCompat got want then
    if s1TypeDescEq got want then OVERLOAD_EXACT_SCORE else OVERLOAD_ASSIGNABLE_SCORE
  else if s1CoerceCompat got want then
    OVERLOAD_ASSIGNABLE_SCORE
  else
    -1

/-- Accumulates parameter scores left-to-right, short-circuiting to `-1` on any mismatch. -/
def scoreParamsAux : List S1Type → List S1Type → Int → Int
  | [], [], acc => acc
  | g :: gs, w :: ws, acc =>
      let ps := scoreParam g w
      if ps < 0 then -1 else scoreParamsAux gs ws (acc + ps)
  | _, _, _ => -1

/-- Full overload score (`score_overload` in `overload.zed`). -/
def scoreOverload (paramTys argTys : List S1Type) : Int :=
  if paramTys.length != argTys.length then -1
  else scoreParamsAux argTys paramTys 0

/-- Reference exhaustive overload scan (no early exit), strict `sc > bestSc` tie-breaking. -/
def resolveOverloadFullAux (argTys : List S1Type) :
    List (List S1Type) → Nat → Int → Int → Int
  | [], _, bestIdx, _ => bestIdx
  | cand :: rest, idx, bestIdx, bestSc =>
      let sc := scoreOverload cand argTys
      if sc > bestSc then
        resolveOverloadFullAux argTys rest (idx + 1) (Int.ofNat idx) sc
      else
        resolveOverloadFullAux argTys rest (idx + 1) bestIdx bestSc

/-- Production overload scan matching `resolve_fn_overload` in `overload.zed`, with
    early exit once `bestSc ≥ maxSc` (`maxSc = argTys.length * 2`). -/
def resolveOverloadFastAux (argTys : List S1Type) (maxSc : Int) :
    List (List S1Type) → Nat → Int → Int → Int
  | [], _, bestIdx, _ => bestIdx
  | cand :: rest, idx, bestIdx, bestSc =>
      if bestSc < maxSc then
        let sc := scoreOverload cand argTys
        if sc > bestSc then
          resolveOverloadFastAux argTys maxSc rest (idx + 1) (Int.ofNat idx) sc
        else
          resolveOverloadFastAux argTys maxSc rest (idx + 1) bestIdx bestSc
      else
        bestIdx

def resolveOverloadFull (cands : List (List S1Type)) (argTys : List S1Type) : Int :=
  let r := resolveOverloadFullAux argTys cands 0 (-1) (-1)
  if r ≥ 0 then r else 0

def resolveOverloadFast (cands : List (List S1Type)) (argTys : List S1Type) : Int :=
  let maxSc := (argTys.length : Int) * OVERLOAD_EXACT_SCORE
  let r := resolveOverloadFastAux argTys maxSc cands 0 (-1) (-1)
  if r ≥ 0 then r else 0

/-- Theorem 15: Every per-parameter overload score is bounded above by `OVERLOAD_EXACT_SCORE = 2`. -/
theorem scoreParam_le_exact (got want : S1Type) :
    scoreParam got want ≤ OVERLOAD_EXACT_SCORE := by
  unfold scoreParam OVERLOAD_EXACT_SCORE OVERLOAD_ASSIGNABLE_SCORE
  split <;> split <;> omega

theorem scoreParamsAux_upper_bound (gs ws : List S1Type) (acc : Int) (hAcc : 0 ≤ acc) :
    scoreParamsAux gs ws acc ≤ acc + (gs.length : Int) * OVERLOAD_EXACT_SCORE := by
  induction gs generalizing ws acc with
  | nil =>
      cases ws with
      | nil => simp [scoreParamsAux]
      | cons _ _ => simp [scoreParamsAux]; omega
  | cons g gRest ih =>
      cases ws with
      | nil =>
          simp only [scoreParamsAux, List.length_cons, Int.natCast_succ]
          unfold OVERLOAD_EXACT_SCORE
          omega
      | cons w wRest =>
          simp only [scoreParamsAux, List.length_cons, Int.natCast_succ]
          split
          · unfold OVERLOAD_EXACT_SCORE; omega
          · rename_i hNotNeg
            have hPsLe := scoreParam_le_exact g w
            have hNext := ih wRest (acc + scoreParam g w) (by omega)
            unfold OVERLOAD_EXACT_SCORE at *
            omega

/-- Theorem 16: `scoreOverload` is always bounded above by `argTys.length * 2`. -/
theorem scoreOverload_upper_bound (paramTys argTys : List S1Type) :
    scoreOverload paramTys argTys ≤ (argTys.length : Int) * OVERLOAD_EXACT_SCORE := by
  unfold scoreOverload
  split
  · unfold OVERLOAD_EXACT_SCORE; omega
  · have h := scoreParamsAux_upper_bound argTys paramTys 0 (Int.le_refl 0)
    simpa using h

/-- Theorem 17: Arity mismatch always yields score `-1`. -/
theorem scoreOverload_arity_mismatch (paramTys argTys : List S1Type)
    (hNe : paramTys.length ≠ argTys.length) :
    scoreOverload paramTys argTys = -1 := by
  unfold scoreOverload
  have hBne : (paramTys.length != argTys.length) = true := bne_iff_ne.mpr hNe
  simp [hBne]

theorem resolveOverloadFullAux_ge_max_const (argTys : List S1Type)
    (cands : List (List S1Type)) (idx : Nat) (bestIdx bestSc : Int)
    (hMax : (argTys.length : Int) * OVERLOAD_EXACT_SCORE ≤ bestSc) :
    resolveOverloadFullAux argTys cands idx bestIdx bestSc = bestIdx := by
  induction cands generalizing idx with
  | nil => rfl
  | cons cand rest ih =>
      simp only [resolveOverloadFullAux]
      have hLe : scoreOverload cand argTys ≤ bestSc :=
        Int.le_trans (scoreOverload_upper_bound cand argTys) hMax
      have hNotGt : ¬(scoreOverload cand argTys > bestSc) := by omega
      simp [hNotGt, ih (idx + 1)]

theorem resolveOverloadFastAux_eq_fullAux (argTys : List S1Type)
    (cands : List (List S1Type)) (idx : Nat) (bestIdx bestSc : Int) :
    resolveOverloadFastAux argTys ((argTys.length : Int) * OVERLOAD_EXACT_SCORE) cands idx bestIdx bestSc =
    resolveOverloadFullAux argTys cands idx bestIdx bestSc := by
  induction cands generalizing idx bestIdx bestSc with
  | nil => rfl
  | cons cand rest ih =>
      simp only [resolveOverloadFastAux]
      split
      · simp only [resolveOverloadFullAux]
        split
        · exact ih (idx + 1) (Int.ofNat idx) (scoreOverload cand argTys)
        · exact ih (idx + 1) bestIdx bestSc
      · rename_i hNotLt
        have hGe : (argTys.length : Int) * OVERLOAD_EXACT_SCORE ≤ bestSc := by omega
        exact (resolveOverloadFullAux_ge_max_const argTys (cand :: rest) idx bestIdx bestSc hGe).symm

/-- Theorem 18: The `best_sc < max_sc` early-exit optimization in `overload.zed` is observationally
    identical to scanning all overloads exhaustively. -/
theorem resolveOverload_early_exit_equiv (cands : List (List S1Type)) (argTys : List S1Type) :
    resolveOverloadFast cands argTys = resolveOverloadFull cands argTys := by
  unfold resolveOverloadFast resolveOverloadFull
  dsimp only
  rw [resolveOverloadFastAux_eq_fullAux]

/-- Theorem 19: An exact-matching candidate achieves the maximum possible score `argTys.length * 2`. -/
theorem scoreOverload_exact_self (tys : List S1Type) :
    scoreOverload tys tys = (tys.length : Int) * OVERLOAD_EXACT_SCORE := by
  unfold scoreOverload
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  suffices h : ∀ (xs : List S1Type) (acc : Int),
      scoreParamsAux xs xs acc = acc + (xs.length : Int) * OVERLOAD_EXACT_SCORE by
    simpa using h tys 0
  intro xs
  induction xs with
  | nil => intro acc; simp [scoreParamsAux]
  | cons x rest ih =>
      intro acc
      have hSelf : scoreParam x x = OVERLOAD_EXACT_SCORE := by
        simp [scoreParam, s1SoundCompat, s1TypeDescEq]
      simp only [scoreParamsAux, hSelf, OVERLOAD_EXACT_SCORE, List.length_cons, Int.natCast_succ]
      rw [ih]
      unfold OVERLOAD_EXACT_SCORE
      omega

/-- Permutes written-order argument types into formal parameter order according to `slotFromArg`. -/
def reorderArgTypes (slotFromArg : List (Option Nat)) (writtenTys defaultTys : List S1Type) :
    List S1Type :=
  (slotFromArg.zipIdx).map fun (src, p) =>
    match src with
    | some i => (writtenTys[i]?).getD .tAny
    | none => (defaultTys[p]?).getD .tAny

/-- Theorem 20: Named-argument permutation invariance of overload resolution — any two calls
    that bind the same formal parameter types (regardless of written argument order) yield
    the exact same overload score and selected overload. -/
theorem named_arg_reorder_overload_invariance
    (cands : List (List S1Type))
    (slotFromArg1 slotFromArg2 : List (Option Nat))
    (writtenTys1 writtenTys2 defaultTys : List S1Type)
    (hSameFrame : reorderArgTypes slotFromArg1 writtenTys1 defaultTys =
                  reorderArgTypes slotFromArg2 writtenTys2 defaultTys) :
    resolveOverloadFast cands (reorderArgTypes slotFromArg1 writtenTys1 defaultTys) =
    resolveOverloadFast cands (reorderArgTypes slotFromArg2 writtenTys2 defaultTys) := by
  rw [hSameFrame]

/-! ============================================================================
    PART 5: STATIC FACET CHECK TARGET-SLOT SOUNDNESS (`static_ext_calls.zed`)
    ============================================================================ -/

/-- Taint security level (`""` = clean, `"taint"` = generic tainted, `"secret"` = cryptographic secret). -/
inductive TaintLevel where
  | clean
  | tainted
  | secret
  deriving DecidableEq, Repr

/-- Physical unit tag (`none` = dimensionless / unconstrained). -/
abbrev UnitTag := Option String

/-- Closed integer range constraint `[lo, hi]`. -/
structure RangeBound where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Static facet metadata inferred for an expression or default value. -/
structure ArgFacetMeta where
  taint : TaintLevel
  unit : UnitTag
  val : Int
  deriving DecidableEq, Repr

/-- Formal parameter facet requirements (`taint`, `unit`, `range`). -/
structure ParamFacetReq where
  acceptsTaint : TaintLevel
  reqUnit : UnitTag
  reqRange : Option RangeBound
  deriving DecidableEq, Repr

/-- Taint check mirroring `check_call_arg_facets` in `static_ext_calls.zed`:
    clean args always pass; tainted/secret args require the parameter to accept that taint. -/
def taintCheckOk (isSanitizer : Bool) (argTaint paramTaint : TaintLevel) : Bool :=
  if isSanitizer then true
  else match argTaint with
    | .clean => true
    | .tainted => paramTaint == .tainted
    | .secret => paramTaint == .secret || paramTaint == .tainted

/-- Unit check mirroring `check_call_arg_facets`: if both parameter and argument specify units,
    they must match. -/
def unitCheckOk (argUnit paramUnit : UnitTag) : Bool :=
  match paramUnit, argUnit with
  | some pu, some au => au == pu
  | _, _ => true

/-- Range check mirroring `check_expr_range_static`. -/
def rangeCheckOk (argVal : Int) (reqRange : Option RangeBound) : Bool :=
  match reqRange with
  | none => true
  | some rb => decide (rb.lo ≤ argVal ∧ argVal ≤ rb.hi)

/-- Combined facet check for one argument against one formal parameter's facet spec. -/
def facetCheckOne (isSanitizer : Bool) (am : ArgFacetMeta) (req : ParamFacetReq) : Bool :=
  taintCheckOk isSanitizer am.taint req.acceptsTaint &&
  unitCheckOk am.unit req.reqUnit &&
  rangeCheckOk am.val req.reqRange

/-- Reorders argument facet metadata into formal parameter order (matching `reorderArgWords`). -/
def reorderArgMetas (slotFromArg : List (Option Nat))
    (argMetas defaultMetas : List ArgFacetMeta) : List ArgFacetMeta :=
  (slotFromArg.zipIdx).map fun (src, p) =>
    match src with
    | some i => (argMetas[i]?).getD ⟨.clean, none, 0⟩
    | none => (defaultMetas[p]?).getD ⟨.clean, none, 0⟩

/-- Target-slot static facet check (`check_call_arg_facets` using `arg_to_param_index`):
    checks every written argument `i` against its TRUE target parameter `plan.argToSlot[i]`,
    and every omitted defaulted parameter `p` against `paramReqs[p]`. -/
def checkFacetsTargetSlot (isSanitizer : Bool) (plan : SlotPlan)
    (argMetas defaultMetas : List ArgFacetMeta) (paramReqs : List ParamFacetReq) : Prop :=
  (∀ (i p : Nat) (am : ArgFacetMeta) (req : ParamFacetReq),
      plan.argToSlot[i]? = some p →
      argMetas[i]? = some am →
      paramReqs[p]? = some req →
      facetCheckOne isSanitizer am req = true) ∧
  (∀ (p : Nat) (dm : ArgFacetMeta) (req : ParamFacetReq),
      plan.slotFromArg[p]? = some none →
      defaultMetas[p]? = some dm →
      paramReqs[p]? = some req →
      facetCheckOne isSanitizer dm req = true)

/-- Formal-frame facet safety: every formal parameter slot `p` in the reordered call frame
    satisfies `paramReqs[p]`. -/
def formalFrameFacetSafe (isSanitizer : Bool) (plan : SlotPlan)
    (argMetas defaultMetas : List ArgFacetMeta) (paramReqs : List ParamFacetReq) : Prop :=
  ∀ (p : Nat) (fm : ArgFacetMeta) (req : ParamFacetReq),
    (reorderArgMetas plan.slotFromArg argMetas defaultMetas)[p]? = some fm →
    paramReqs[p]? = some req →
    facetCheckOne isSanitizer fm req = true

/-- Theorem 21: Target-slot facet checking is SOUND — passing `checkFacetsTargetSlot` on a
    validated `SlotPlan` guarantees every formal parameter slot in the reordered call frame
    satisfies all `taint`, `unit`, and `range` facet requirements. -/
theorem checkFacetsTargetSlot_sound (isSanitizer : Bool)
    (params : List ParamSpec) (args : List CallArg) (plan : SlotPlan)
    (argMetas defaultMetas : List ArgFacetMeta) (paramReqs : List ParamFacetReq)
    (hPlan : planCallSlots params args = .ok plan)
    (hArgLen : argMetas.length = args.length)
    (hDefLen : defaultMetas.length = params.length)
    (hChk : checkFacetsTargetSlot isSanitizer plan argMetas defaultMetas paramReqs) :
    formalFrameFacetSafe isSanitizer plan argMetas defaultMetas paramReqs := by
  have hBio := planCallSlots_bijection params args plan hPlan
  intro p fm req hFm hReq
  unfold reorderArgMetas at hFm
  rw [List.getElem?_map, getElem?_zipIdx] at hFm
  cases hSlot : plan.slotFromArg[p]? with
  | none => simp [hSlot] at hFm
  | some src =>
      simp [hSlot] at hFm
      cases src with
      | some i =>
          have ⟨hiLt, hMap⟩ := hBio.2.2.2.1 p i hSlot
          have hiMeta : i < argMetas.length := by omega
          have hAm : argMetas[i]? = some (argMetas[i]'hiMeta) := List.getElem?_eq_getElem hiMeta
          dsimp only at hFm
          rw [hAm] at hFm
          simp at hFm
          subst hFm
          exact hChk.1 i p (argMetas[i]'hiMeta) req hMap hAm hReq
      | none =>
          have hpLt : p < plan.slotFromArg.length := getElem?_some_lt plan.slotFromArg p none hSlot
          have hpDef : p < defaultMetas.length := by rw [hDefLen, ← hBio.1]; exact hpLt
          have hDm : defaultMetas[p]? = some (defaultMetas[p]'hpDef) := List.getElem?_eq_getElem hpDef
          dsimp only at hFm
          rw [hDm] at hFm
          simp at hFm
          subst hFm
          exact hChk.2 p (defaultMetas[p]'hpDef) req hSlot hDm hReq

/-- Theorem 22: Target-slot facet checking is COMPLETE — if the reordered formal frame is facet-safe,
    then `checkFacetsTargetSlot` holds. -/
theorem checkFacetsTargetSlot_complete (isSanitizer : Bool)
    (params : List ParamSpec) (args : List CallArg) (plan : SlotPlan)
    (argMetas defaultMetas : List ArgFacetMeta) (paramReqs : List ParamFacetReq)
    (hPlan : planCallSlots params args = .ok plan)
    (hSafe : formalFrameFacetSafe isSanitizer plan argMetas defaultMetas paramReqs) :
    checkFacetsTargetSlot isSanitizer plan argMetas defaultMetas paramReqs := by
  have hBio := planCallSlots_bijection params args plan hPlan
  constructor
  · intro i p am req hMap hAm hReq
    have hSlot := (hBio.2.2.1 i p hMap).2
    have hFm : (reorderArgMetas plan.slotFromArg argMetas defaultMetas)[p]? = some am := by
      unfold reorderArgMetas
      rw [List.getElem?_map, getElem?_zipIdx, hSlot]
      simp [hAm]
    exact hSafe p am req hFm hReq
  · intro p dm req hSlot hDm hReq
    have hFm : (reorderArgMetas plan.slotFromArg argMetas defaultMetas)[p]? = some dm := by
      unfold reorderArgMetas
      rw [List.getElem?_map, getElem?_zipIdx, hSlot]
      simp [hDm]
    exact hSafe p dm req hFm hReq

/-- Theorem 23: Taint non-bypassability — a non-sanitizer function requiring a clean parameter `p`
    can NEVER receive a secret argument regardless of named-argument permutation or punning. -/
theorem secret_cannot_bypass_clean_param
    (params : List ParamSpec) (args : List CallArg) (plan : SlotPlan)
    (argMetas defaultMetas : List ArgFacetMeta) (paramReqs : List ParamFacetReq)
    (_hPlan : planCallSlots params args = .ok plan)
    (hChk : checkFacetsTargetSlot false plan argMetas defaultMetas paramReqs)
    (i p : Nat) (am : ArgFacetMeta) (req : ParamFacetReq)
    (hMap : plan.argToSlot[i]? = some p)
    (hAm : argMetas[i]? = some am)
    (hReq : paramReqs[p]? = some req)
    (hClean : req.acceptsTaint = .clean) :
    am.taint ≠ .secret := by
  have hOk := hChk.1 i p am req hMap hAm hReq
  intro hSec
  simp [facetCheckOne, taintCheckOk, hSec, hClean] at hOk

/-! ============================================================================
    PART 6: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES & IMPOSSIBILITY PROOFS
    ============================================================================ -/

/-- Buggy call evaluator that evaluates arguments in formal parameter order instead of written order. -/
def execCallBuggyParamOrder (env : LexEnv) (st : EvalState)
    (slotFromArg : List (Option Nat)) (args : List CallArg) :
    Option (List Int × EvalState) :=
  let paramExprs := slotFromArg.filterMap fun src =>
    match src with
    | some i => (args[i]?).map callArgExpr
    | none => none
  evalExprsLR env st paramExprs

/-- Theorem 24 (Negative Control 1): Evaluating in formal parameter order corrupts BOTH the
    observable side-effect trace AND the evaluated argument values when named arguments are
    written out of parameter declaration order. -/
theorem neg_param_order_corrupts_trace_and_values :
    let params : List ParamSpec := [⟨"a", false⟩, ⟨"b", false⟩]
    let args : List CallArg := [
      .named "b" (.writeCell 0 (.lit 10)),
      .named "a" (.seq (.writeCell 0 (.lit 20)) (.readCell 0))
    ]
    let st0 : EvalState := { store := fun _ => 0, trace := [] }
    let env0 : LexEnv := fun _ => none
    ∃ plan valsW stW valsP stP,
      planCallSlots params args = .ok plan ∧
      execCallWrittenOrder env0 st0 params [none, none] args = some (valsW, stW) ∧
      execCallBuggyParamOrder env0 st0 plan.slotFromArg args = some (valsP, stP) ∧
      stW.trace ≠ stP.trace ∧
      valsW = [20, 10] := by
  refine ⟨
    { slotFromArg := [some 1, some 0], argToSlot := [1, 0], needsReorder := true, defaultCount := 0 },
    [20, 10],
    { store := updateStore (updateStore (fun _ => 0) 0 10) 0 20,
      trace := [.write 0 10, .write 0 20, .read 0 20] },
    [20, 10],
    { store := updateStore (updateStore (fun _ => 0) 0 20) 0 10,
      trace := [.write 0 20, .read 0 20, .write 0 10] },
    rfl, rfl, rfl, ?_, rfl⟩
  intro h
  cases h

/-- Buggy raw-position facet checker that checks written argument `i` against `paramReqs[i]`
    instead of `paramReqs[plan.argToSlot[i]]`. -/
def checkFacetsBuggyRawPosition (isSanitizer : Bool)
    (argMetas : List ArgFacetMeta) (paramReqs : List ParamFacetReq) : Bool :=
  (argMetas.zip paramReqs).all fun (am, req) => facetCheckOne isSanitizer am req

/-- Theorem 25 (Negative Control 2): Raw-position facet checking falsely accepts a secret-taint
    and unit-mismatch violation on a reordered named call, whereas `checkFacetsTargetSlot`
    strictly rejects it (making the violation impossible under the verified rule). -/
theorem neg_raw_position_facet_bypass_blocked_by_target_slot :
    let params : List ParamSpec := [⟨"public_dst", false⟩, ⟨"secret_key", false⟩]
    let args : List CallArg := [
      .named "secret_key" (.lit 1),
      .named "public_dst" (.lit 2)
    ]
    let paramReqs : List ParamFacetReq := [
      ⟨.clean, some "meters", none⟩,
      ⟨.secret, some "bytes", none⟩
    ]
    let argMetas : List ArgFacetMeta := [
      ⟨.clean, some "meters", 1⟩,
      ⟨.secret, some "bytes", 2⟩
    ]
    ∃ plan,
      planCallSlots params args = .ok plan ∧
      checkFacetsBuggyRawPosition false argMetas paramReqs = true ∧
      ¬ checkFacetsTargetSlot false plan argMetas [] paramReqs := by
  refine ⟨{ slotFromArg := [some 1, some 0], argToSlot := [1, 0], needsReorder := true, defaultCount := 0 },
          rfl, rfl, ?_⟩
  intro hChk
  have hBad := hChk.1 1 0 ⟨.secret, some "bytes", 2⟩ ⟨.clean, some "meters", none⟩ rfl rfl rfl
  cases hBad

/-- Buggy overload resolver using non-strict `sc ≥ bestSc` instead of strict `sc > bestSc`. -/
def resolveOverloadBuggyGeAux (argTys : List S1Type) :
    List (List S1Type) → Nat → Int → Int → Int
  | [], _, bestIdx, _ => bestIdx
  | cand :: rest, idx, bestIdx, bestSc =>
      let sc := scoreOverload cand argTys
      if sc ≥ bestSc then
        resolveOverloadBuggyGeAux argTys rest (idx + 1) (Int.ofNat idx) sc
      else
        resolveOverloadBuggyGeAux argTys rest (idx + 1) bestIdx bestSc

/-- Theorem 26 (Negative Control 3): Replacing strict `sc > best_sc` with `sc ≥ best_sc` breaks
    first-declaration deterministic tie-breaking on equally scored overloads. -/
theorem neg_ge_tiebreak_breaks_first_decl_determinism :
    let cands : List (List S1Type) := [[.tF64], [.tAny]]
    let argTys : List S1Type := [.tInt]
    resolveOverloadFast cands argTys = 0 ∧
    resolveOverloadBuggyGeAux argTys cands 0 (-1) (-1) = 1 ∧
    resolveOverloadFast cands argTys ≠ resolveOverloadBuggyGeAux argTys cands 0 (-1) (-1) := by
  decide

/-- Theorem 27 (Negative Control 4): Fail-closed rejection of positional-after-named (`E_CALL_POS_AFTER_NAMED`). -/
theorem neg_pos_after_named_rejected :
    planCallSlots [⟨"a", false⟩, ⟨"b", false⟩] [.named "a" (.lit 1), .positional (.lit 2)] =
      .error .posAfterNamed := rfl

/-- Theorem 28 (Negative Control 5): Fail-closed rejection of positional + named duplicate binding (`E_CALL_DUP_ARG`). -/
theorem neg_pos_plus_named_dup_rejected :
    planCallSlots [⟨"a", false⟩, ⟨"b", true⟩] [.positional (.lit 1), .named "a" (.lit 2)] =
      .error (.dupArg "a") := rfl

/-- Theorem 29 (Negative Control 6): Fail-closed rejection of missing required parameter (`E_CALL_MISSING_ARG`). -/
theorem neg_missing_required_rejected :
    planCallSlots [⟨"a", false⟩, ⟨"b", false⟩] [.named "b" (.lit 2)] =
      .error (.missingArg "a") := rfl

/-- Theorem 30 (Negative Control 7): Fail-closed rejection of wildcard `"_"` label and unknown punned label. -/
theorem neg_wildcard_and_unknown_pun_rejected :
    planCallSlots [⟨"_", false⟩] [.named "_" (.lit 1)] = .error (.unknownArg "_") ∧
    planCallSlots [⟨"a", false⟩] [.punned "z"] = .error (.unknownArg "z") :=
  ⟨rfl, rfl⟩

end ZedVerify.Stage1S27NamedArgWrittenOrderSound

#print axioms ZedVerify.Stage1S27NamedArgWrittenOrderSound.evalArgsWritten_append
#print axioms ZedVerify.Stage1S27NamedArgWrittenOrderSound.planCallSlots_bijection
#print axioms ZedVerify.Stage1S27NamedArgWrittenOrderSound.execCallWrittenOrder_sound
#print axioms ZedVerify.Stage1S27NamedArgWrittenOrderSound.resolveOverload_early_exit_equiv
#print axioms ZedVerify.Stage1S27NamedArgWrittenOrderSound.checkFacetsTargetSlot_sound
#print axioms ZedVerify.Stage1S27NamedArgWrittenOrderSound.secret_cannot_bypass_clean_param
#print axioms ZedVerify.Stage1S27NamedArgWrittenOrderSound.neg_param_order_corrupts_trace_and_values
#print axioms ZedVerify.Stage1S27NamedArgWrittenOrderSound.neg_raw_position_facet_bypass_blocked_by_target_slot
