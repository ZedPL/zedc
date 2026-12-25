/-
  Wave 53 — Stage 1 S41 & S27 Default-Argument Expression Lowering &
  Named-Argument Permutation Bijection Soundness Proof
  `verify/lean/Stage1S41S27DefaultArgOrderSound.lean`

  Formally models and proves the unified Stage 1 frontend/lowering invariants for
  `CLAUDE_AUDIT` S41 and S27 across functions, methods (UFCS / receiver slot 0),
  and lambdas (captured lexical environments):

  1. **Arbitrary Default-Argument Expression Lowering (`S41`)**:
     - Models arbitrary default expressions (`DefExpr`): typed literals (`Int`,
       `Bool`, `F64`, `String`, typed empty arrays, structs), lexical/captured
       variables, parameter-dependent references (`paramRef idx`), unary/binary
       arithmetic, conditionals, side-effecting expressions, and helper calls.
     - Proves type preservation, evaluation progress, log-prefix monotonicity,
       clock monotonicity, environment irrelevance above `limit`, and the
       absence of legacy untyped `vInt 0` fallback corruption on non-`intTy`
       parameters.

  2. **Named-Argument Permutation Bijection & Slot Planning (`S27`)**:
     - Faithfully models `zed/selfhost/stage1_driver/call_arg_reorder.zed`
       (`find_param_index`, `plan_call_arg_slots`, `plan_method_call_arg_slots`,
       `validate_missing_slots`, `arg_to_param_index`, `slot_to_arg_index`).
     - Proves exact bidirectional inverse laws (`slotFromArg` and `argToSlot`
       form a bijection between written argument indices `{0 .. argc - 1}` and
       provided formal parameter slots), strict injectivity of both maps,
       cardinality conservation (`argc + defaultCount = nparams`), full-permutation
       totality when `defaultCount = 0`, identity fast-path characterization
       (`needsReorder = false`), and receiver slot-0 invariance for methods.
     - Proves fail-closed rejection completeness for positional-after-named,
       arity overflow, unknown/wildcard labels, duplicate bindings (named+named
       and positional+named), and missing required parameters.

  3. **Two-Phase Lexical Evaluation & Parameter-Dependent Defaults (`S41` + `S27`)**:
     - Phase 1 evaluates all explicit call-site arguments in strict written
       source order (`0 .. argc - 1`), recording observable side effects.
     - Phase 2 constructs the formal parameter frame in ascending lexical
       declaration order (`0 .. nparams - 1`), wiring provided slots from Phase 1
       and evaluating omitted defaults in the callable's lexical environment
       extended with all earlier bound parameters (`0 .. p - 1`).
     - Proves exact trace partitioning (`st0.log ++ writtenTrace ++ defaultTrace`),
       exact value delivery, parameter-dependent default progress & type
       preservation, pure permutation invariance, fast-path equivalence,
       lambda capture lexical scoping, method receiver-dependent defaults, and
       chained parameter-dependent defaults.

  4. **Static Facet-Check Pairing & Constructive Negative Controls**:
     - Proves `argToSlot`-indexed static facet checking (units, taint, ranges)
       implies every formal parameter slot satisfies its declared facet.
     - Provides constructive kernel-checked counterexamples refuting parameter-order
       evaluation, legacy zero-int defaults, forward parameter references,
       raw-position facet checking, missing `seenNamed`/`duplicate` guards,
       wildcard labels, and method receiver collisions.

  Standalone zero-trust Lean 4.36 proof (zero external dependencies, zero custom
  axioms, zero warnings under `--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.Stage1S41S27DefaultArgOrderSound

/-! ============================================================================
    SECTION 1: TYPES, VALUES, EFFECTS, AND ARBITRARY DEFAULT EXPRESSIONS (S41)
    ============================================================================ -/

/-- Core Zed types modeled for arbitrary default-argument lowering and call frames. -/
inductive ZedTy where
  | intTy
  | boolTy
  | f64Ty
  | strTy
  | arrTy (elem : ZedTy)
  | structTy (sid : Nat)
  | fnTy (arity : Nat)
  deriving DecidableEq, Repr

/-- Concrete runtime values tagged with their exact Zed representation. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vF64 (bits : Nat)
  | vStr (s : String)
  | vArr (elemTy : ZedTy) (elems : List Nat)
  | vStruct (sid : Nat) (fields : List Int)
  | vClosure (fid : Nat) (arity : Nat)
  deriving DecidableEq, Repr

/-- Exact runtime type of a value. -/
def Val.ty : Val → ZedTy
  | .vInt _          => .intTy
  | .vBool _         => .boolTy
  | .vF64 _          => .f64Ty
  | .vStr _          => .strTy
  | .vArr elemTy _   => .arrTy elemTy
  | .vStruct sid _   => .structTy sid
  | .vClosure _ ar   => .fnTy ar

/-- Observable side-effect events emitted during argument and default evaluation. -/
inductive EffectEvent where
  | evCallArg (argIdx : Nat) (tag : Nat)
  | evDefault (paramIdx : Nat) (tag : Nat)
  | evReadParam (paramIdx : Nat)
  | evHelperCall (calleeId : Nat) (argVal : Int)
  deriving DecidableEq, Repr

/-- Evaluation state carrying the chronological side-effect log and monotonic clock. -/
structure EvalState where
  log   : List EffectEvent
  clock : Nat
  deriving DecidableEq, Repr

/-- Append a single observable effect event and increment the clock. -/
def EvalState.emit (st : EvalState) (ev : EffectEvent) : EvalState :=
  { log := st.log ++ [ev], clock := st.clock + 1 }

/-- Lookup in a lexical environment (`captures ++ moduleConsts`), returning the first match. -/
def lookupLex (env : List (String × Val)) (name : String) : Option Val :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == name then some v else lookupLex rest name

/-- Lookup a bound formal parameter value by parameter index. -/
def lookupParam (env : List (Nat × Val)) (idx : Nat) : Option Val :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == idx then some v else lookupParam rest idx

/-- Lookup a lexical variable's static type. -/
def lookupLexTy (env : List (String × ZedTy)) (name : String) : Option ZedTy :=
  match env with
  | [] => none
  | (k, t) :: rest => if k == name then some t else lookupLexTy rest name

/-- Arbitrary default-argument expression AST (`S41`), including parameter-dependent
    defaults (`paramRef`), lexical/captured variables (`lexVar`), control flow,
    arithmetic, structured constructors, side-effect tags, and helper calls. -/
inductive DefExpr where
  | litInt (n : Int)
  | litBool (b : Bool)
  | litF64 (bits : Nat)
  | litStr (s : String)
  | emptyArr (elemTy : ZedTy)
  | mkStruct (sid : Nat) (fields : List Int)
  | lexVar (name : String)
  | paramRef (idx : Nat)
  | negInt (e : DefExpr)
  | addInt (lhs rhs : DefExpr)
  | subInt (lhs rhs : DefExpr)
  | mulInt (lhs rhs : DefExpr)
  | eqInt (lhs rhs : DefExpr)
  | ifElse (cond tBranch eBranch : DefExpr)
  | effectTag (paramIdx tag : Nat) (inner : DefExpr)
  | helperCall (calleeId : Nat) (arg : DefExpr) (retTy : ZedTy)
  deriving DecidableEq, Repr

/-- Well-scopedness: every `paramRef idx` must strictly precede `boundLimit`
    (no self-references or forward references to later parameters). -/
def DefExpr.wellScoped (boundLimit : Nat) : DefExpr → Bool
  | .litInt _              => true
  | .litBool _             => true
  | .litF64 _              => true
  | .litStr _              => true
  | .emptyArr _            => true
  | .mkStruct _ _          => true
  | .lexVar _              => true
  | .paramRef idx          => decide (idx < boundLimit)
  | .negInt e              => e.wellScoped boundLimit
  | .addInt l r            => l.wellScoped boundLimit && r.wellScoped boundLimit
  | .subInt l r            => l.wellScoped boundLimit && r.wellScoped boundLimit
  | .mulInt l r            => l.wellScoped boundLimit && r.wellScoped boundLimit
  | .eqInt l r             => l.wellScoped boundLimit && r.wellScoped boundLimit
  | .ifElse c t e          =>
      c.wellScoped boundLimit && t.wellScoped boundLimit && e.wellScoped boundLimit
  | .effectTag _ _ inner   => inner.wellScoped boundLimit
  | .helperCall _ arg _    => arg.wellScoped boundLimit

/-- Static type judgment for arbitrary default expressions. -/
def DefExpr.inferTy (lexTy : List (String × ZedTy)) (paramTys : List ZedTy) :
    DefExpr → Option ZedTy
  | .litInt _              => some .intTy
  | .litBool _             => some .boolTy
  | .litF64 _              => some .f64Ty
  | .litStr _              => some .strTy
  | .emptyArr elemTy       => some (.arrTy elemTy)
  | .mkStruct sid _        => some (.structTy sid)
  | .lexVar name           => lookupLexTy lexTy name
  | .paramRef idx          => paramTys[idx]?
  | .negInt e =>
      match e.inferTy lexTy paramTys with
      | some .intTy => some .intTy
      | _ => none
  | .addInt l r =>
      match l.inferTy lexTy paramTys, r.inferTy lexTy paramTys with
      | some .intTy, some .intTy => some .intTy
      | _, _ => none
  | .subInt l r =>
      match l.inferTy lexTy paramTys, r.inferTy lexTy paramTys with
      | some .intTy, some .intTy => some .intTy
      | _, _ => none
  | .mulInt l r =>
      match l.inferTy lexTy paramTys, r.inferTy lexTy paramTys with
      | some .intTy, some .intTy => some .intTy
      | _, _ => none
  | .eqInt l r =>
      match l.inferTy lexTy paramTys, r.inferTy lexTy paramTys with
      | some .intTy, some .intTy => some .boolTy
      | _, _ => none
  | .ifElse c t e =>
      match c.inferTy lexTy paramTys, t.inferTy lexTy paramTys, e.inferTy lexTy paramTys with
      | some .boolTy, some tt, some et => if tt == et then some tt else none
      | _, _, _ => none
  | .effectTag _ _ inner => inner.inferTy lexTy paramTys
  | .helperCall _ arg retTy =>
      match arg.inferTy lexTy paramTys with
      | some .intTy => some retTy
      | _ => none

/-- Deterministic helper-call return value synthesis preserving `retTy` without
    ever falling back to untyped `vInt 0` on non-`intTy` types. -/
def helperResultVal (calleeId : Nat) (argVal : Int) : ZedTy → Val
  | .intTy          => .vInt (argVal + Int.ofNat calleeId)
  | .boolTy         => .vBool (decide (argVal != 0))
  | .f64Ty          => .vF64 (calleeId + argVal.natAbs)
  | .strTy          => .vStr "helper"
  | .arrTy elemTy   => .vArr elemTy [calleeId]
  | .structTy sid   => .vStruct sid [argVal]
  | .fnTy ar        => .vClosure calleeId ar

theorem helperResultVal_ty (calleeId : Nat) (argVal : Int) (τ : ZedTy) :
    (helperResultVal calleeId argVal τ).ty = τ := by
  cases τ <;> rfl

/-- Big-step deterministic evaluator for arbitrary default expressions (`S41`). -/
def evalDefExpr
    (lexEnv : List (String × Val))
    (paramEnv : List (Nat × Val))
    (st : EvalState) : DefExpr → Option (Val × EvalState)
  | .litInt n              => some (.vInt n, st)
  | .litBool b             => some (.vBool b, st)
  | .litF64 bits           => some (.vF64 bits, st)
  | .litStr s              => some (.vStr s, st)
  | .emptyArr elemTy       => some (.vArr elemTy [], st)
  | .mkStruct sid fields   => some (.vStruct sid fields, st)
  | .lexVar name =>
      match lookupLex lexEnv name with
      | some v => some (v, st)
      | none   => none
  | .paramRef idx =>
      match lookupParam paramEnv idx with
      | some v => some (v, st.emit (.evReadParam idx))
      | none   => none
  | .negInt e =>
      match evalDefExpr lexEnv paramEnv st e with
      | some (.vInt n, st1) => some (.vInt (-n), st1)
      | _ => none
  | .addInt l r =>
      match evalDefExpr lexEnv paramEnv st l with
      | some (.vInt lv, st1) =>
          match evalDefExpr lexEnv paramEnv st1 r with
          | some (.vInt rv, st2) => some (.vInt (lv + rv), st2)
          | _ => none
      | _ => none
  | .subInt l r =>
      match evalDefExpr lexEnv paramEnv st l with
      | some (.vInt lv, st1) =>
          match evalDefExpr lexEnv paramEnv st1 r with
          | some (.vInt rv, st2) => some (.vInt (lv - rv), st2)
          | _ => none
      | _ => none
  | .mulInt l r =>
      match evalDefExpr lexEnv paramEnv st l with
      | some (.vInt lv, st1) =>
          match evalDefExpr lexEnv paramEnv st1 r with
          | some (.vInt rv, st2) => some (.vInt (lv * rv), st2)
          | _ => none
      | _ => none
  | .eqInt l r =>
      match evalDefExpr lexEnv paramEnv st l with
      | some (.vInt lv, st1) =>
          match evalDefExpr lexEnv paramEnv st1 r with
          | some (.vInt rv, st2) => some (.vBool (decide (lv = rv)), st2)
          | _ => none
      | _ => none
  | .ifElse c t e =>
      match evalDefExpr lexEnv paramEnv st c with
      | some (.vBool true, st1)  => evalDefExpr lexEnv paramEnv st1 t
      | some (.vBool false, st1) => evalDefExpr lexEnv paramEnv st1 e
      | _ => none
  | .effectTag paramIdx tag inner =>
      let st1 := st.emit (.evDefault paramIdx tag)
      evalDefExpr lexEnv paramEnv st1 inner
  | .helperCall calleeId arg retTy =>
      match evalDefExpr lexEnv paramEnv st arg with
      | some (.vInt av, st1) =>
          let st2 := st1.emit (.evHelperCall calleeId av)
          some (helperResultVal calleeId av retTy, st2)
      | _ => none

/-- Predicate asserting a lexical value environment matches a lexical type environment. -/
def LexEnvWellTyped (lexEnv : List (String × Val)) (lexTy : List (String × ZedTy)) : Prop :=
  ∀ name τ, lookupLexTy lexTy name = some τ →
    ∃ v, lookupLex lexEnv name = some v ∧ v.ty = τ

/-- Predicate asserting a parameter value environment is complete and well-typed for
    every earlier parameter index `idx < limit`. -/
def ParamEnvWellTyped
    (paramEnv : List (Nat × Val)) (paramTys : List ZedTy) (limit : Nat) : Prop :=
  ∀ idx τ, idx < limit → paramTys[idx]? = some τ →
    ∃ v, lookupParam paramEnv idx = some v ∧ v.ty = τ

/-- Predicate asserting every event in a list is a default-phase event (never `evCallArg`). -/
def IsDefaultEvent : EffectEvent → Prop
  | .evCallArg _ _     => False
  | .evDefault _ _     => True
  | .evReadParam _     => True
  | .evHelperCall _ _  => True

/-- Predicate asserting every event in a list satisfies `P`. -/
def AllEvents (P : EffectEvent → Prop) (evs : List EffectEvent) : Prop :=
  ∀ e, e ∈ evs → P e

theorem allEvents_nil (P : EffectEvent → Prop) : AllEvents P [] := by
  intro e he
  cases he

theorem allEvents_singleton {P : EffectEvent → Prop} {e : EffectEvent} (h : P e) :
    AllEvents P [e] := by
  intro x hx
  simp only [List.mem_singleton] at hx
  rw [hx]
  exact h

theorem allEvents_append {P : EffectEvent → Prop} {xs ys : List EffectEvent}
    (hx : AllEvents P xs) (hy : AllEvents P ys) : AllEvents P (xs ++ ys) := by
  intro e he
  rw [List.mem_append] at he
  cases he with
  | inl h => exact hx e h
  | inr h => exact hy e h

/-- Theorem 1: `evalDefExpr` only appends default-phase events to `st.log` and
    monotonically advances `st.clock`. -/
theorem evalDefExpr_log_and_clock
    (lexEnv : List (String × Val)) (paramEnv : List (Nat × Val))
    (e : DefExpr) (st st' : EvalState) (v : Val)
    (h : evalDefExpr lexEnv paramEnv st e = some (v, st')) :
    ∃ delta, st'.log = st.log ++ delta ∧ AllEvents IsDefaultEvent delta ∧ st.clock ≤ st'.clock := by
  induction e generalizing st st' v with
  | litInt _ | litBool _ | litF64 _ | litStr _ | emptyArr _ | mkStruct _ _ =>
      simp [evalDefExpr] at h
      rcases h with ⟨_, rfl⟩
      exact ⟨[], by simp, allEvents_nil _, Nat.le_refl _⟩
  | lexVar name =>
      simp only [evalDefExpr] at h
      cases hl : lookupLex lexEnv name with
      | none => simp [hl] at h
      | some val =>
          simp [hl] at h
          rcases h with ⟨_, rfl⟩
          exact ⟨[], by simp, allEvents_nil _, Nat.le_refl _⟩
  | paramRef idx =>
      simp only [evalDefExpr] at h
      cases hp : lookupParam paramEnv idx with
      | none => simp [hp] at h
      | some val =>
          simp [hp] at h
          rcases h with ⟨_, rfl⟩
          exact ⟨[.evReadParam idx], rfl, allEvents_singleton (P := IsDefaultEvent) trivial, Nat.le_succ _⟩
  | negInt inner ih =>
      simp only [evalDefExpr] at h
      cases h1 : evalDefExpr lexEnv paramEnv st inner with
      | none => simp [h1] at h
      | some p =>
          rcases p with ⟨val, st1⟩
          cases val with
          | vInt n =>
              simp [h1] at h
              rcases h with ⟨_, rfl⟩
              exact ih st st1 (.vInt n) h1
          | _ => simp [h1] at h
  | addInt l r ihl ihr =>
      simp only [evalDefExpr] at h
      cases h1 : evalDefExpr lexEnv paramEnv st l with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨v1, st1⟩
          cases v1 with
          | vInt lv =>
              simp only [h1] at h
              cases h2 : evalDefExpr lexEnv paramEnv st1 r with
              | none => simp [h2] at h
              | some p2 =>
                  rcases p2 with ⟨v2, st2⟩
                  cases v2 with
                  | vInt rv =>
                      simp [h2] at h
                      rcases h with ⟨_, rfl⟩
                      obtain ⟨d1, hl1, ha1, hc1⟩ := ihl st st1 (.vInt lv) h1
                      obtain ⟨d2, hl2, ha2, hc2⟩ := ihr st1 st2 (.vInt rv) h2
                      exact ⟨d1 ++ d2, by rw [hl2, hl1, List.append_assoc],
                        allEvents_append ha1 ha2, Nat.le_trans hc1 hc2⟩
                  | _ => simp [h2] at h
          | _ => simp [h1] at h
  | subInt l r ihl ihr =>
      simp only [evalDefExpr] at h
      cases h1 : evalDefExpr lexEnv paramEnv st l with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨v1, st1⟩
          cases v1 with
          | vInt lv =>
              simp only [h1] at h
              cases h2 : evalDefExpr lexEnv paramEnv st1 r with
              | none => simp [h2] at h
              | some p2 =>
                  rcases p2 with ⟨v2, st2⟩
                  cases v2 with
                  | vInt rv =>
                      simp [h2] at h
                      rcases h with ⟨_, rfl⟩
                      obtain ⟨d1, hl1, ha1, hc1⟩ := ihl st st1 (.vInt lv) h1
                      obtain ⟨d2, hl2, ha2, hc2⟩ := ihr st1 st2 (.vInt rv) h2
                      exact ⟨d1 ++ d2, by rw [hl2, hl1, List.append_assoc],
                        allEvents_append ha1 ha2, Nat.le_trans hc1 hc2⟩
                  | _ => simp [h2] at h
          | _ => simp [h1] at h
  | mulInt l r ihl ihr =>
      simp only [evalDefExpr] at h
      cases h1 : evalDefExpr lexEnv paramEnv st l with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨v1, st1⟩
          cases v1 with
          | vInt lv =>
              simp only [h1] at h
              cases h2 : evalDefExpr lexEnv paramEnv st1 r with
              | none => simp [h2] at h
              | some p2 =>
                  rcases p2 with ⟨v2, st2⟩
                  cases v2 with
                  | vInt rv =>
                      simp [h2] at h
                      rcases h with ⟨_, rfl⟩
                      obtain ⟨d1, hl1, ha1, hc1⟩ := ihl st st1 (.vInt lv) h1
                      obtain ⟨d2, hl2, ha2, hc2⟩ := ihr st1 st2 (.vInt rv) h2
                      exact ⟨d1 ++ d2, by rw [hl2, hl1, List.append_assoc],
                        allEvents_append ha1 ha2, Nat.le_trans hc1 hc2⟩
                  | _ => simp [h2] at h
          | _ => simp [h1] at h
  | eqInt l r ihl ihr =>
      simp only [evalDefExpr] at h
      cases h1 : evalDefExpr lexEnv paramEnv st l with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨v1, st1⟩
          cases v1 with
          | vInt lv =>
              simp only [h1] at h
              cases h2 : evalDefExpr lexEnv paramEnv st1 r with
              | none => simp [h2] at h
              | some p2 =>
                  rcases p2 with ⟨v2, st2⟩
                  cases v2 with
                  | vInt rv =>
                      simp [h2] at h
                      rcases h with ⟨_, rfl⟩
                      obtain ⟨d1, hl1, ha1, hc1⟩ := ihl st st1 (.vInt lv) h1
                      obtain ⟨d2, hl2, ha2, hc2⟩ := ihr st1 st2 (.vInt rv) h2
                      exact ⟨d1 ++ d2, by rw [hl2, hl1, List.append_assoc],
                        allEvents_append ha1 ha2, Nat.le_trans hc1 hc2⟩
                  | _ => simp [h2] at h
          | _ => simp [h1] at h
  | ifElse c t f ihc iht ihf =>
      simp only [evalDefExpr] at h
      cases h1 : evalDefExpr lexEnv paramEnv st c with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨vc, st1⟩
          cases vc with
          | vBool b =>
              cases b with
              | true =>
                  simp only [h1] at h
                  obtain ⟨d1, hl1, ha1, hc1⟩ := ihc st st1 (.vBool true) h1
                  obtain ⟨d2, hl2, ha2, hc2⟩ := iht st1 st' v h
                  exact ⟨d1 ++ d2, by rw [hl2, hl1, List.append_assoc],
                    allEvents_append ha1 ha2, Nat.le_trans hc1 hc2⟩
              | false =>
                  simp only [h1] at h
                  obtain ⟨d1, hl1, ha1, hc1⟩ := ihc st st1 (.vBool false) h1
                  obtain ⟨d2, hl2, ha2, hc2⟩ := ihf st1 st' v h
                  exact ⟨d1 ++ d2, by rw [hl2, hl1, List.append_assoc],
                    allEvents_append ha1 ha2, Nat.le_trans hc1 hc2⟩
          | _ => simp [h1] at h
  | effectTag pidx tag inner ih =>
      simp only [evalDefExpr] at h
      obtain ⟨d, hl, ha, hc⟩ := ih (st.emit (.evDefault pidx tag)) st' v h
      refine ⟨.evDefault pidx tag :: d, ?_, ?_, Nat.le_trans (Nat.le_succ _) hc⟩
      · simp [EvalState.emit] at hl
        simpa [List.append_assoc] using hl
      · intro ev hev
        cases hev with
        | head => trivial
        | tail _ hm => exact ha ev hm
  | helperCall cid arg retTy iha =>
      simp only [evalDefExpr] at h
      cases h1 : evalDefExpr lexEnv paramEnv st arg with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨va, st1⟩
          cases va with
          | vInt av =>
              simp [h1] at h
              rcases h with ⟨_, rfl⟩
              obtain ⟨d1, hl1, ha1, hc1⟩ := iha st st1 (.vInt av) h1
              refine ⟨d1 ++ [.evHelperCall cid av], ?_,
                allEvents_append ha1 (allEvents_singleton (P := IsDefaultEvent) (e := .evHelperCall cid av) trivial),
                Nat.le_trans hc1 (Nat.le_succ _)⟩
              simp [EvalState.emit, hl1, List.append_assoc]
          | _ => simp [h1] at h

/-- Theorem 2 (Progress + Type Preservation for `S41`):
    Every well-scoped, well-typed arbitrary default expression evaluates cleanly
    to a value of the exact declared parameter type `τ`. -/
theorem evalDefExpr_progress_and_preservation
    {lexEnv : List (String × Val)} {lexTy : List (String × ZedTy)}
    {paramEnv : List (Nat × Val)} {paramTys : List ZedTy} {limit : Nat}
    (hLex : LexEnvWellTyped lexEnv lexTy)
    (hParam : ParamEnvWellTyped paramEnv paramTys limit)
    (e : DefExpr) (τ : ZedTy) (st : EvalState)
    (hScope : e.wellScoped limit = true)
    (hTy : e.inferTy lexTy paramTys = some τ) :
    ∃ v st', evalDefExpr lexEnv paramEnv st e = some (v, st') ∧ v.ty = τ := by
  induction e generalizing τ st with
  | litInt n =>
      simp [DefExpr.inferTy] at hTy; subst hTy
      exact ⟨.vInt n, st, rfl, rfl⟩
  | litBool b =>
      simp [DefExpr.inferTy] at hTy; subst hTy
      exact ⟨.vBool b, st, rfl, rfl⟩
  | litF64 bits =>
      simp [DefExpr.inferTy] at hTy; subst hTy
      exact ⟨.vF64 bits, st, rfl, rfl⟩
  | litStr s =>
      simp [DefExpr.inferTy] at hTy; subst hTy
      exact ⟨.vStr s, st, rfl, rfl⟩
  | emptyArr ety =>
      simp [DefExpr.inferTy] at hTy; subst hTy
      exact ⟨.vArr ety [], st, rfl, rfl⟩
  | mkStruct sid fs =>
      simp [DefExpr.inferTy] at hTy; subst hTy
      exact ⟨.vStruct sid fs, st, rfl, rfl⟩
  | lexVar name =>
      simp [DefExpr.inferTy] at hTy
      obtain ⟨v, hv, hvt⟩ := hLex name τ hTy
      exact ⟨v, st, by simp [evalDefExpr, hv], hvt⟩
  | paramRef idx =>
      simp [DefExpr.wellScoped, DefExpr.inferTy] at hScope hTy
      obtain ⟨v, hv, hvt⟩ := hParam idx τ hScope hTy
      exact ⟨v, st.emit (.evReadParam idx), by simp [evalDefExpr, hv], hvt⟩
  | negInt inner ih =>
      simp [DefExpr.wellScoped] at hScope
      simp only [DefExpr.inferTy] at hTy
      cases ht : inner.inferTy lexTy paramTys with
      | none => simp [ht] at hTy
      | some it =>
          cases it with
          | intTy =>
              simp [ht] at hTy; subst hTy
              obtain ⟨v, st1, hev, hvty⟩ := ih .intTy st hScope ht
              cases v with
              | vInt n => exact ⟨.vInt (-n), st1, by simp [evalDefExpr, hev], rfl⟩
              | _ => cases hvty
          | _ => simp [ht] at hTy
  | addInt l r ihl ihr =>
      simp [DefExpr.wellScoped, Bool.and_eq_true] at hScope
      simp only [DefExpr.inferTy] at hTy
      cases htl : l.inferTy lexTy paramTys with
      | none => simp [htl] at hTy
      | some lt =>
          cases lt with
          | intTy =>
              cases htr : r.inferTy lexTy paramTys with
              | none => simp [htl, htr] at hTy
              | some rt =>
                  cases rt with
                  | intTy =>
                      simp [htl, htr] at hTy; subst hTy
                      obtain ⟨vl, st1, hevl, hvlty⟩ := ihl .intTy st hScope.1 htl
                      cases vl with
                      | vInt lv =>
                          obtain ⟨vr, st2, hevr, hvrty⟩ := ihr .intTy st1 hScope.2 htr
                          cases vr with
                          | vInt rv =>
                              exact ⟨.vInt (lv + rv), st2,
                                by simp [evalDefExpr, hevl, hevr], rfl⟩
                          | _ => cases hvrty
                      | _ => cases hvlty
                  | _ => simp [htl, htr] at hTy
          | _ => simp [htl] at hTy
  | subInt l r ihl ihr =>
      simp [DefExpr.wellScoped, Bool.and_eq_true] at hScope
      simp only [DefExpr.inferTy] at hTy
      cases htl : l.inferTy lexTy paramTys with
      | none => simp [htl] at hTy
      | some lt =>
          cases lt with
          | intTy =>
              cases htr : r.inferTy lexTy paramTys with
              | none => simp [htl, htr] at hTy
              | some rt =>
                  cases rt with
                  | intTy =>
                      simp [htl, htr] at hTy; subst hTy
                      obtain ⟨vl, st1, hevl, hvlty⟩ := ihl .intTy st hScope.1 htl
                      cases vl with
                      | vInt lv =>
                          obtain ⟨vr, st2, hevr, hvrty⟩ := ihr .intTy st1 hScope.2 htr
                          cases vr with
                          | vInt rv =>
                              exact ⟨.vInt (lv - rv), st2,
                                by simp [evalDefExpr, hevl, hevr], rfl⟩
                          | _ => cases hvrty
                      | _ => cases hvlty
                  | _ => simp [htl, htr] at hTy
          | _ => simp [htl] at hTy
  | mulInt l r ihl ihr =>
      simp [DefExpr.wellScoped, Bool.and_eq_true] at hScope
      simp only [DefExpr.inferTy] at hTy
      cases htl : l.inferTy lexTy paramTys with
      | none => simp [htl] at hTy
      | some lt =>
          cases lt with
          | intTy =>
              cases htr : r.inferTy lexTy paramTys with
              | none => simp [htl, htr] at hTy
              | some rt =>
                  cases rt with
                  | intTy =>
                      simp [htl, htr] at hTy; subst hTy
                      obtain ⟨vl, st1, hevl, hvlty⟩ := ihl .intTy st hScope.1 htl
                      cases vl with
                      | vInt lv =>
                          obtain ⟨vr, st2, hevr, hvrty⟩ := ihr .intTy st1 hScope.2 htr
                          cases vr with
                          | vInt rv =>
                              exact ⟨.vInt (lv * rv), st2,
                                by simp [evalDefExpr, hevl, hevr], rfl⟩
                          | _ => cases hvrty
                      | _ => cases hvlty
                  | _ => simp [htl, htr] at hTy
          | _ => simp [htl] at hTy
  | eqInt l r ihl ihr =>
      simp [DefExpr.wellScoped, Bool.and_eq_true] at hScope
      simp only [DefExpr.inferTy] at hTy
      cases htl : l.inferTy lexTy paramTys with
      | none => simp [htl] at hTy
      | some lt =>
          cases lt with
          | intTy =>
              cases htr : r.inferTy lexTy paramTys with
              | none => simp [htl, htr] at hTy
              | some rt =>
                  cases rt with
                  | intTy =>
                      simp [htl, htr] at hTy; subst hTy
                      obtain ⟨vl, st1, hevl, hvlty⟩ := ihl .intTy st hScope.1 htl
                      cases vl with
                      | vInt lv =>
                          obtain ⟨vr, st2, hevr, hvrty⟩ := ihr .intTy st1 hScope.2 htr
                          cases vr with
                          | vInt rv =>
                              exact ⟨.vBool (decide (lv = rv)), st2,
                                by simp [evalDefExpr, hevl, hevr], rfl⟩
                          | _ => cases hvrty
                      | _ => cases hvlty
                  | _ => simp [htl, htr] at hTy
          | _ => simp [htl] at hTy
  | ifElse c t f ihc iht ihf =>
      simp [DefExpr.wellScoped, Bool.and_eq_true] at hScope
      simp only [DefExpr.inferTy] at hTy
      cases htc : c.inferTy lexTy paramTys with
      | none => simp [htc] at hTy
      | some ct =>
          cases ct with
          | boolTy =>
              cases htt : t.inferTy lexTy paramTys with
              | none => simp [htc, htt] at hTy
              | some tt =>
                  cases htf : f.inferTy lexTy paramTys with
                  | none => simp [htc, htt, htf] at hTy
                  | some ft =>
                      simp only [htc, htt, htf] at hTy
                      split at hTy
                      · rename_i heq
                        simp at hTy; subst hTy
                        have hfeq : tt = ft := beq_iff_eq.mp heq
                        obtain ⟨vc, st1, hevc, hvcty⟩ := ihc .boolTy st hScope.1.1 htc
                        cases vc with
                        | vBool b =>
                            cases b with
                            | true =>
                                obtain ⟨vt, st2, hevt, hvtty⟩ := iht tt st1 hScope.1.2 htt
                                exact ⟨vt, st2, by simp [evalDefExpr, hevc, hevt], hvtty⟩
                            | false =>
                                obtain ⟨vf, st2, hevf, hvfty⟩ := ihf ft st1 hScope.2 htf
                                exact ⟨vf, st2, by simp [evalDefExpr, hevc, hevf],
                                  by rw [hvfty, ← hfeq]⟩
                        | _ => cases hvcty
                      · cases hTy
          | _ => simp [htc] at hTy
  | effectTag pidx tag inner ih =>
      simp [DefExpr.wellScoped] at hScope
      simp only [DefExpr.inferTy] at hTy
      exact ih τ (st.emit (.evDefault pidx tag)) hScope hTy
  | helperCall cid arg retTy iha =>
      simp [DefExpr.wellScoped] at hScope
      simp only [DefExpr.inferTy] at hTy
      cases hta : arg.inferTy lexTy paramTys with
      | none => simp [hta] at hTy
      | some aty =>
          cases aty with
          | intTy =>
              simp [hta] at hTy; subst hTy
              obtain ⟨va, st1, heva, hvaty⟩ := iha .intTy st hScope hta
              cases va with
              | vInt av =>
                  exact ⟨helperResultVal cid av retTy, st1.emit (.evHelperCall cid av),
                    by simp [evalDefExpr, heva], helperResultVal_ty cid av retTy⟩
              | _ => cases hvaty
          | _ => simp [hta] at hTy

/-- Theorem 3 (No Untyped Zero-Int Fallback Corruption — `S41`):
    A well-scoped, well-typed default expression of any non-`intTy` type NEVER
    evaluates to `vInt 0`. -/
theorem evalDefExpr_no_zero_int_corruption
    {lexEnv : List (String × Val)} {lexTy : List (String × ZedTy)}
    {paramEnv : List (Nat × Val)} {paramTys : List ZedTy} {limit : Nat}
    (hLex : LexEnvWellTyped lexEnv lexTy)
    (hParam : ParamEnvWellTyped paramEnv paramTys limit)
    (e : DefExpr) (τ : ZedTy) (st st' : EvalState) (v : Val)
    (hScope : e.wellScoped limit = true)
    (hTy : e.inferTy lexTy paramTys = some τ)
    (hNonInt : τ ≠ .intTy)
    (hEval : evalDefExpr lexEnv paramEnv st e = some (v, st')) :
    v ≠ .vInt 0 := by
  obtain ⟨v0, st0, hEval0, hTy0⟩ :=
    evalDefExpr_progress_and_preservation hLex hParam e τ st hScope hTy
  rw [hEval] at hEval0
  cases hEval0
  intro hZero
  rw [hZero] at hTy0
  exact hNonInt hTy0.symm

/-- Theorem 4 (Lexical Scope Independence Above `limit`):
    Two parameter environments agreeing on all indices `< limit` evaluate any
    `wellScoped limit` default expression to the exact same value and state. -/
theorem evalDefExpr_param_env_irrel
    (lexEnv : List (String × Val)) (env1 env2 : List (Nat × Val))
    (limit : Nat) (e : DefExpr) (st : EvalState)
    (hAgree : ∀ idx, idx < limit → lookupParam env1 idx = lookupParam env2 idx)
    (hScope : e.wellScoped limit = true) :
    evalDefExpr lexEnv env1 st e = evalDefExpr lexEnv env2 st e := by
  induction e generalizing st with
  | litInt _ | litBool _ | litF64 _ | litStr _ | emptyArr _ | mkStruct _ _ | lexVar _ => rfl
  | paramRef idx =>
      simp [DefExpr.wellScoped] at hScope
      simp [evalDefExpr, hAgree idx hScope]
  | negInt inner ih =>
      simp [DefExpr.wellScoped] at hScope
      simp [evalDefExpr, ih st hScope]
  | addInt l r ihl ihr =>
      simp [DefExpr.wellScoped, Bool.and_eq_true] at hScope
      simp only [evalDefExpr, ihl st hScope.1]
      cases evalDefExpr lexEnv env2 st l with
      | none => rfl
      | some p =>
          rcases p with ⟨v, st1⟩
          cases v with
          | vInt lv => simp [ihr st1 hScope.2]
          | _ => rfl
  | subInt l r ihl ihr =>
      simp [DefExpr.wellScoped, Bool.and_eq_true] at hScope
      simp only [evalDefExpr, ihl st hScope.1]
      cases evalDefExpr lexEnv env2 st l with
      | none => rfl
      | some p =>
          rcases p with ⟨v, st1⟩
          cases v with
          | vInt lv => simp [ihr st1 hScope.2]
          | _ => rfl
  | mulInt l r ihl ihr =>
      simp [DefExpr.wellScoped, Bool.and_eq_true] at hScope
      simp only [evalDefExpr, ihl st hScope.1]
      cases evalDefExpr lexEnv env2 st l with
      | none => rfl
      | some p =>
          rcases p with ⟨v, st1⟩
          cases v with
          | vInt lv => simp [ihr st1 hScope.2]
          | _ => rfl
  | eqInt l r ihl ihr =>
      simp [DefExpr.wellScoped, Bool.and_eq_true] at hScope
      simp only [evalDefExpr, ihl st hScope.1]
      cases evalDefExpr lexEnv env2 st l with
      | none => rfl
      | some p =>
          rcases p with ⟨v, st1⟩
          cases v with
          | vInt lv => simp [ihr st1 hScope.2]
          | _ => rfl
  | ifElse c t f ihc iht ihf =>
      simp [DefExpr.wellScoped, Bool.and_eq_true] at hScope
      simp only [evalDefExpr, ihc st hScope.1.1]
      cases evalDefExpr lexEnv env2 st c with
      | none => rfl
      | some p =>
          rcases p with ⟨v, st1⟩
          cases v with
          | vBool b =>
              cases b with
              | true  => exact iht st1 hScope.1.2
              | false => exact ihf st1 hScope.2
          | _ => rfl
  | effectTag pidx tag inner ih =>
      simp [DefExpr.wellScoped] at hScope
      exact ih (st.emit (.evDefault pidx tag)) hScope
  | helperCall cid arg retTy iha =>
      simp [DefExpr.wellScoped] at hScope
      simp only [evalDefExpr, iha st hScope]

/-! ============================================================================
    SECTION 2: NAMED-ARGUMENT SLOT PLANNING & BIJECTION INVARIANTS (S27)
    ============================================================================ -/

/-- Callable form distinguishing functions, methods (receiver at slot 0), and lambdas
    (carrying captured lexical bindings). -/
inductive CallableKind where
  | fnCall
  | methodCall
  | lambdaCall (captures : List (String × Val))
  deriving DecidableEq, Repr

/-- Formal parameter declaration with name, static type, and optional default expression. -/
structure ParamDecl where
  name        : String
  ty          : ZedTy
  defaultExpr : Option DefExpr
  deriving DecidableEq, Repr

/-- Complete callable signature across functions, methods, and lambdas. -/
structure CallableSig where
  kind   : CallableKind
  params : List ParamDecl
  deriving DecidableEq, Repr

/-- Fail-closed diagnostic errors matching `zed/selfhost/stage1_driver/call_arg_reorder.zed`. -/
inductive PlanError where
  | posAfterNamed
  | arityOverflow
  | unknownLabel (lbl : String)
  | duplicateArg (lbl : String)
  | missingRequired (paramName : String)
  deriving DecidableEq, Repr

/-- Validated call-argument permutation and default-fill plan (`ArgMapPlan`). -/
structure ArgMapPlan where
  slotFromArg  : List (Option Nat)
  argToSlot    : List Nat
  needsReorder : Bool
  defaultCount : Nat
  deriving DecidableEq, Repr

/-- Safe list update at index `idx`. -/
def setAt {α : Type} (xs : List α) (idx : Nat) (val : α) : List α :=
  match xs, idx with
  | [], _ => []
  | _ :: tl, 0 => val :: tl
  | hd :: tl, n + 1 => hd :: setAt tl n val

theorem setAt_length {α : Type} (xs : List α) (idx : Nat) (val : α) :
    (setAt xs idx val).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons hd tl ih =>
      cases idx with
      | zero => rfl
      | succ n => simp [setAt, ih n]

theorem setAt_getElem?_eq {α : Type} (xs : List α) (idx : Nat) (val : α)
    (h : idx < xs.length) :
    (setAt xs idx val)[idx]? = some val := by
  induction xs generalizing idx with
  | nil => cases h
  | cons hd tl ih =>
      cases idx with
      | zero => rfl
      | succ n =>
          simp only [setAt, List.getElem?_cons_succ]
          exact ih n (Nat.lt_of_succ_lt_succ h)

theorem setAt_getElem?_ne {α : Type} (xs : List α) (idx j : Nat) (val : α)
    (hne : j ≠ idx) :
    (setAt xs idx val)[j]? = xs[j]? := by
  induction xs generalizing idx j with
  | nil => rfl
  | cons hd tl ih =>
      cases idx with
      | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ m => rfl
      | succ n =>
          cases j with
          | zero => rfl
          | succ m =>
              simp only [setAt, List.getElem?_cons_succ]
              exact ih n m (fun h => hne (congrArg Nat.succ h))

/-- Count the number of `none` entries (omitted defaulted slots) in `slotFromArg`. -/
def countNone (slots : List (Option Nat)) : Nat :=
  match slots with
  | [] => 0
  | none :: tl => 1 + countNone tl
  | some _ :: tl => countNone tl

theorem countNone_replicate (n : Nat) :
    countNone (List.replicate n (none : Option Nat)) = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate, countNone, ih, Nat.add_comm]

theorem countNone_setAt_some (slots : List (Option Nat)) (p i : Nat)
    (hp : slots[p]? = some none) :
    countNone (setAt slots p (some i)) + 1 = countNone slots := by
  induction slots generalizing p with
  | nil => simp at hp
  | cons hd tl ih =>
      cases p with
      | zero =>
          simp at hp; subst hp
          simp [setAt, countNone, Nat.add_comm]
      | succ k =>
          simp only [List.getElem?_cons_succ] at hp
          have hsub := ih k hp
          cases hd with
          | none =>
              simp only [setAt, countNone]
              omega
          | some _ =>
              simp only [setAt, countNone]
              exact hsub

/-- Find the first formal parameter index matching `label`, rejecting `""` and `"_"`. -/
def findParamIndexAux (paramNames : List String) (label : String) (offset : Nat) : Option Nat :=
  match paramNames with
  | [] => none
  | nm :: rest =>
      if nm == label then some offset else findParamIndexAux rest label (offset + 1)

def findParamIndex (paramNames : List String) (label : String) : Option Nat :=
  if label == "" || label == "_" then none
  else findParamIndexAux paramNames label 0

theorem findParamIndex_empty (ps : List String) : findParamIndex ps "" = none := by
  rfl

theorem findParamIndex_wildcard (ps : List String) : findParamIndex ps "_" = none := by
  rfl

theorem findParamIndexAux_spec (ps : List String) (lbl : String) (off p : Nat)
    (h : findParamIndexAux ps lbl off = some p) :
    off ≤ p ∧ p - off < ps.length ∧ ps[p - off]? = some lbl := by
  induction ps generalizing off with
  | nil => simp [findParamIndexAux] at h
  | cons nm rest ih =>
      simp only [findParamIndexAux] at h
      split at h
      · rename_i heq
        simp at h; subst h
        have hnm : nm = lbl := beq_iff_eq.mp heq
        refine ⟨Nat.le_refl _, by simp, ?_⟩
        simp [hnm]
      · obtain ⟨hle, hlt, hget⟩ := ih (off + 1) h
        have hle' : off ≤ p := Nat.le_trans (Nat.le_succ off) hle
        have hsub : p - off = (p - (off + 1)) + 1 := by omega
        refine ⟨hle', by simp; omega, ?_⟩
        rw [hsub]
        simpa using hget

theorem findParamIndex_bounds (ps : List String) (lbl : String) (p : Nat)
    (h : findParamIndex ps lbl = some p) :
    p < ps.length ∧ ps[p]? = some lbl ∧ lbl ≠ "" ∧ lbl ≠ "_" := by
  unfold findParamIndex at h
  split at h
  · cases h
  · rename_i hne
    obtain ⟨_, hlt, hget⟩ := findParamIndexAux_spec ps lbl 0 p h
    simp only [Nat.sub_zero] at hlt hget
    have h1 : lbl ≠ "" := by
      intro heq; subst heq; simp at hne
    have h2 : lbl ≠ "_" := by
      intro heq; subst heq; simp at hne
    exact ⟨hlt, hget, h1, h2⟩

theorem findParamIndexAux_none_mem (ps : List String) (lbl : String) (off : Nat)
    (h : findParamIndexAux ps lbl off = none) :
    lbl ∉ ps := by
  induction ps generalizing off with
  | nil => intro hm; cases hm
  | cons nm rest ih =>
      simp only [findParamIndexAux] at h
      split at h
      · cases h
      · rename_i hne
        intro hm
        cases hm with
        | head =>
            have : (lbl == lbl) = true := beq_self_eq_true lbl
            exact hne this
        | tail _ hm' => exact ih (off + 1) h hm'

/-- Mutable-style accumulator for `planCallArgSlots` mirroring `call_arg_reorder.zed`. -/
structure PlanState where
  slots        : List (Option Nat)
  argMap       : List Nat
  nextPos      : Nat
  seenNamed    : Bool
  needsReorder : Bool
  deriving DecidableEq, Repr

/-- Single step of call-argument slot planning for written argument index `idx` with label `lbl`. -/
def planStep (paramNames : List String) (st : PlanState) (idx : Nat) (lbl : String) :
    Except PlanError PlanState :=
  if lbl == "" then
    if st.seenNamed then
      .error .posAfterNamed
    else if st.nextPos ≥ paramNames.length then
      .error .arityOverflow
    else
      .ok {
        slots        := setAt st.slots st.nextPos (some idx)
        argMap       := st.argMap ++ [st.nextPos]
        nextPos      := st.nextPos + 1
        seenNamed    := st.seenNamed
        needsReorder := st.needsReorder || decide (st.nextPos ≠ idx)
      }
  else
    match findParamIndex paramNames lbl with
    | none => .error (.unknownLabel lbl)
    | some p =>
        match st.slots[p]? with
        | some (some _) => .error (.duplicateArg lbl)
        | _ =>
            .ok {
              slots        := setAt st.slots p (some idx)
              argMap       := st.argMap ++ [p]
              nextPos      := st.nextPos
              seenNamed    := true
              needsReorder := st.needsReorder || decide (p ≠ idx)
            }

/-- Structurally recursive loop processing written argument labels starting at `idx`. -/
def planLoop (paramNames : List String) (st : PlanState) (idx : Nat) :
    List String → Except PlanError PlanState
  | [] => .ok st
  | lbl :: rest =>
      match planStep paramNames st idx lbl with
      | .error e => .error e
      | .ok st'  => planLoop paramNames st' (idx + 1) rest

/-- Check that every unbound parameter slot (`none`) has `hasDefault[p]? = some true`,
    counting the total number of defaulted slots. -/
def validateMissingSlotsAux
    (paramNames : List String) (hasDefault : List Bool)
    (slots : List (Option Nat)) (p : Nat) : Except PlanError Nat :=
  match slots with
  | [] => .ok 0
  | some _ :: rest => validateMissingSlotsAux paramNames hasDefault rest (p + 1)
  | none :: rest =>
      if hasDefault[p]? == some true then
        match validateMissingSlotsAux paramNames hasDefault rest (p + 1) with
        | .error e => .error e
        | .ok cnt  => .ok (cnt + 1)
      else
        .error (.missingRequired (paramNames[p]?.getD ""))

/-- Top-level call-argument slot planner mirroring `plan_call_arg_slots`. -/
def planCallArgSlots
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String) :
    Except PlanError ArgMapPlan :=
  let init : PlanState := {
    slots        := List.replicate paramNames.length none
    argMap       := []
    nextPos      := 0
    seenNamed    := false
    needsReorder := false
  }
  match planLoop paramNames init 0 argLabels with
  | .error e => .error e
  | .ok st =>
      match validateMissingSlotsAux paramNames hasDefault st.slots 0 with
      | .error e => .error e
      | .ok defCnt =>
          .ok {
            slotFromArg  := st.slots
            argToSlot    := st.argMap
            needsReorder := st.needsReorder
            defaultCount := defCnt
          }

/-- Method/UFCS call-argument slot planner prepending the implicit positional receiver `""`
    at argument index `0` (`plan_method_call_arg_slots`). -/
def planMethodCallArgSlots
    (paramNames : List String) (hasDefault : List Bool) (explicitLabels : List String) :
    Except PlanError ArgMapPlan :=
  planCallArgSlots paramNames hasDefault ("" :: explicitLabels)

/-- Unified planner dispatching over functions, methods, and lambdas. -/
def planForCallable (sig : CallableSig) (explicitLabels : List String) :
    Except PlanError ArgMapPlan :=
  let pnames := sig.params.map (·.name)
  let hdefs  := sig.params.map (fun p => p.defaultExpr.isSome)
  match sig.kind with
  | .fnCall       => planCallArgSlots pnames hdefs explicitLabels
  | .methodCall   => planMethodCallArgSlots pnames hdefs explicitLabels
  | .lambdaCall _ => planCallArgSlots pnames hdefs explicitLabels

/-- Inductive loop invariant for `planLoop`: captures exact bijection, positional prefix,
    cardinality conservation, and `needsReorder` equivalence at every step `idx`. -/
structure PlanInv (nparams idx : Nat) (st : PlanState) : Prop where
  slotsLen     : st.slots.length = nparams
  argMapLen    : st.argMap.length = idx
  leftInv      : ∀ i < idx, ∃ p < nparams,
                   st.argMap[i]? = some p ∧ st.slots[p]? = some (some i)
  rightInv     : ∀ p < nparams, ∀ i,
                   st.slots[p]? = some (some i) → i < idx ∧ st.argMap[i]? = some p
  posPrefix    : st.seenNamed = false →
                   st.nextPos = idx ∧
                   (∀ p < nparams, p < st.nextPos → st.slots[p]? = some (some p)) ∧
                   (∀ p < nparams, st.nextPos ≤ p → st.slots[p]? = some none)
  cardConserv  : idx + countNone st.slots = nparams
  noReorderId  : st.needsReorder = false → ∀ i < idx, st.argMap[i]? = some i

/-- Lemma 5: Initial `PlanState` satisfies `PlanInv nparams 0`. -/
theorem planInv_init (nparams : Nat) :
    PlanInv nparams 0 {
      slots        := List.replicate nparams none
      argMap       := []
      nextPos      := 0
      seenNamed    := false
      needsReorder := false
    } := by
  refine ⟨List.length_replicate, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; cases hi
  · intro p hp i hget
    rw [List.getElem?_replicate] at hget
    simp [hp] at hget
  · intro _
    refine ⟨rfl, ?_, ?_⟩
    · intro p _ hlt; cases hlt
    · intro p hp _
      rw [List.getElem?_replicate]
      simp [hp]
  · simp [countNone_replicate]
  · intro _ i hi; cases hi

/-- Lemma 6: Single-step preservation of `PlanInv` across `planStep`. -/
theorem planStep_preserves_inv
    (paramNames : List String) (st st' : PlanState) (idx : Nat) (lbl : String)
    (hInv : PlanInv paramNames.length idx st)
    (hStep : planStep paramNames st idx lbl = .ok st') :
    PlanInv paramNames.length (idx + 1) st' := by
  have hArgLen : st.argMap.length = idx := hInv.argMapLen
  unfold planStep at hStep
  by_cases hEmpty : (lbl == "") = true
  · simp only [hEmpty, ↓reduceIte] at hStep
    by_cases hSeen : st.seenNamed = true
    · simp [hSeen] at hStep
    · have hSeenF : st.seenNamed = false := Bool.eq_false_iff.mpr hSeen
      simp only [hSeenF, Bool.false_eq_true, ↓reduceIte] at hStep
      by_cases hOob : st.nextPos ≥ paramNames.length
      · simp [hOob] at hStep
      · have hLt : st.nextPos < paramNames.length := Nat.lt_of_not_le hOob
        simp only [hOob, ↓reduceIte] at hStep
        cases hStep
        obtain ⟨hPosEq, hPreBound, hPreNone⟩ := hInv.posPrefix hSeenF
        have hSlotNone : st.slots[st.nextPos]? = some none :=
          hPreNone st.nextPos hLt (Nat.le_refl _)
        have hCard : countNone (setAt st.slots st.nextPos (some idx)) + 1 = countNone st.slots :=
          countNone_setAt_some st.slots st.nextPos idx hSlotNone
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [setAt_length, hInv.slotsLen]
        · simp [hArgLen]
        · intro i hi
          by_cases heq : i = idx
          · rw [heq]
            refine ⟨st.nextPos, hLt, ?_, ?_⟩
            · simp only []
              rw [List.getElem?_append_right (by omega), hArgLen, Nat.sub_self]; rfl
            · exact setAt_getElem?_eq st.slots st.nextPos (some idx) (by rw [hInv.slotsLen]; exact hLt)
          · have hiLt : i < idx := by omega
            obtain ⟨p, hpLt, hMap, hSlot⟩ := hInv.leftInv i hiLt
            have hpNe : p ≠ st.nextPos := by
              intro hpeq
              rw [hpeq] at hSlot
              rw [hSlotNone] at hSlot
              cases hSlot
            refine ⟨p, hpLt, ?_, ?_⟩
            · simp only []
              rw [List.getElem?_append_left (by omega)]; exact hMap
            · exact (setAt_getElem?_ne st.slots st.nextPos p (some idx) hpNe).trans hSlot
        · intro p hp i hget
          by_cases hpeq : p = st.nextPos
          · subst hpeq
            simp only [] at hget
            rw [setAt_getElem?_eq st.slots st.nextPos (some idx) (by rw [hInv.slotsLen]; exact hLt)] at hget
            cases hget
            refine ⟨Nat.lt_succ_self idx, ?_⟩
            simp only []
            rw [List.getElem?_append_right (by omega), hArgLen, Nat.sub_self]; rfl
          · simp only [] at hget
            rw [setAt_getElem?_ne st.slots st.nextPos p (some idx) hpeq] at hget
            obtain ⟨hiLt, hMap⟩ := hInv.rightInv p hp i hget
            refine ⟨Nat.lt_succ_of_lt hiLt, ?_⟩
            simp only []
            rw [List.getElem?_append_left (by omega)]; exact hMap
        · intro _
          refine ⟨by simp only []; omega, ?_, ?_⟩
          · intro p hp hlt'
            simp only [] at hlt' ⊢
            by_cases hpeq : p = st.nextPos
            · subst hpeq
              rw [setAt_getElem?_eq st.slots st.nextPos (some idx) (by rw [hInv.slotsLen]; exact hLt)]
              rw [hPosEq]
            · rw [setAt_getElem?_ne st.slots st.nextPos p (some idx) hpeq]
              exact hPreBound p hp (by omega)
          · intro p hp hge'
            simp only [] at hge' ⊢
            have hpeq : p ≠ st.nextPos := by omega
            rw [setAt_getElem?_ne st.slots st.nextPos p (some idx) hpeq]
            exact hPreNone p hp (by omega)
        · simp only []
          have hc := hInv.cardConserv
          omega
        · intro hNr i hi
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Classical.not_not] at hNr
          by_cases heq : i = idx
          · rw [heq]
            simp only []
            rw [List.getElem?_append_right (by omega), hArgLen, Nat.sub_self]
            simp [hNr.2]
          · simp only []
            rw [List.getElem?_append_left (by omega)]
            exact hInv.noReorderId hNr.1 i (by omega)
  · simp only [hEmpty] at hStep
    cases hFind : findParamIndex paramNames lbl with
    | none => simp [hFind] at hStep
    | some p =>
        simp only [hFind] at hStep
        obtain ⟨hpLt, _, _, _⟩ := findParamIndex_bounds paramNames lbl p hFind
        have hpSlotsLt : p < st.slots.length := by rw [hInv.slotsLen]; exact hpLt
        cases hCur : st.slots[p]? with
        | none =>
            have hSome := List.getElem?_eq_getElem hpSlotsLt
            rw [hCur] at hSome; cases hSome
        | some opt =>
            cases opt with
            | some prev => simp [hCur] at hStep
            | none =>
                simp only [hCur] at hStep
                cases hStep
                have hCard : countNone (setAt st.slots p (some idx)) + 1 = countNone st.slots :=
                  countNone_setAt_some st.slots p idx hCur
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · rw [setAt_length, hInv.slotsLen]
                · simp [hArgLen]
                · intro i hi
                  by_cases heq : i = idx
                  · rw [heq]
                    refine ⟨p, hpLt, ?_, ?_⟩
                    · simp only []
                      rw [List.getElem?_append_right (by omega), hArgLen, Nat.sub_self]; rfl
                    · exact setAt_getElem?_eq st.slots p (some idx) hpSlotsLt
                  · have hiLt : i < idx := by omega
                    obtain ⟨q, hqLt, hMap, hSlot⟩ := hInv.leftInv i hiLt
                    have hqNe : q ≠ p := by
                      intro hqeq
                      rw [hqeq, hCur] at hSlot
                      cases hSlot
                    refine ⟨q, hqLt, ?_, ?_⟩
                    · simp only []
                      rw [List.getElem?_append_left (by omega)]; exact hMap
                    · exact (setAt_getElem?_ne st.slots p q (some idx) hqNe).trans hSlot
                · intro q hq i hget
                  by_cases hqeq : q = p
                  · subst hqeq
                    simp only [] at hget
                    rw [setAt_getElem?_eq st.slots q (some idx) hpSlotsLt] at hget
                    cases hget
                    refine ⟨Nat.lt_succ_self idx, ?_⟩
                    simp only []
                    rw [List.getElem?_append_right (by omega), hArgLen, Nat.sub_self]; rfl
                  · simp only [] at hget
                    rw [setAt_getElem?_ne st.slots p q (some idx) hqeq] at hget
                    obtain ⟨hiLt, hMap⟩ := hInv.rightInv q hq i hget
                    refine ⟨Nat.lt_succ_of_lt hiLt, ?_⟩
                    simp only []
                    rw [List.getElem?_append_left (by omega)]; exact hMap
                · intro hFalse; cases hFalse
                · simp only []
                  have hc := hInv.cardConserv
                  omega
                · intro hNr i hi
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Classical.not_not] at hNr
                  by_cases heq : i = idx
                  · rw [heq]
                    simp only []
                    rw [List.getElem?_append_right (by omega), hArgLen, Nat.sub_self]
                    simp [hNr.2]
                  · simp only []
                    rw [List.getElem?_append_left (by omega)]
                    exact hInv.noReorderId hNr.1 i (by omega)

/-- Theorem 7: `planLoop` preserves `PlanInv` over any list of written argument labels. -/
theorem planLoop_preserves_inv
    (paramNames : List String) (st st' : PlanState) (idx : Nat) (labels : List String)
    (hInv : PlanInv paramNames.length idx st)
    (hLoop : planLoop paramNames st idx labels = .ok st') :
    PlanInv paramNames.length (idx + labels.length) st' := by
  induction labels generalizing st idx with
  | nil =>
      simp [planLoop] at hLoop
      subst hLoop
      simpa using hInv
  | cons lbl rest ih =>
      simp only [planLoop] at hLoop
      cases hStep : planStep paramNames st idx lbl with
      | error e => simp [hStep] at hLoop
      | ok st1 =>
          simp only [hStep] at hLoop
          have hInv1 := planStep_preserves_inv paramNames st st1 idx lbl hInv hStep
          have hInvEnd := ih st1 (idx + 1) hInv1 hLoop
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hInvEnd

/-- Lemma 8: `validateMissingSlotsAux` verifies every `none` slot has `hasDefault = true`
    and computes `countNone` exactly. -/
theorem validateMissingSlotsAux_spec
    (paramNames : List String) (hasDefault : List Bool)
    (slots : List (Option Nat)) (off cnt : Nat)
    (h : validateMissingSlotsAux paramNames hasDefault slots off = .ok cnt) :
    cnt = countNone slots ∧
    ∀ k, slots[k]? = some none → hasDefault[off + k]? = some true := by
  induction slots generalizing off cnt with
  | nil =>
      simp [validateMissingSlotsAux] at h
      subst h
      exact ⟨rfl, fun k hk => by simp at hk⟩
  | cons hd tl ih =>
      cases hd with
      | some _ =>
          simp only [validateMissingSlotsAux] at h
          obtain ⟨hcnt, hall⟩ := ih (off + 1) cnt h
          refine ⟨by simpa [countNone] using hcnt, ?_⟩
          intro k hk
          cases k with
          | zero => simp at hk
          | succ m =>
              simp only [List.getElem?_cons_succ] at hk
              have hm := hall m hk
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm
      | none =>
          simp only [validateMissingSlotsAux] at h
          by_cases hdef : (hasDefault[off]? == some true) = true
          · simp only [hdef, ↓reduceIte] at h
            cases hrec : validateMissingSlotsAux paramNames hasDefault tl (off + 1) with
            | error e => simp [hrec] at h
            | ok c1 =>
                simp [hrec] at h; subst h
                obtain ⟨hcnt, hall⟩ := ih (off + 1) c1 hrec
                refine ⟨by simp [countNone, hcnt, Nat.add_comm], ?_⟩
                intro k hk
                cases k with
                | zero =>
                    simpa using (beq_iff_eq.mp hdef)
                | succ m =>
                    simp only [List.getElem?_cons_succ] at hk
                    have hm := hall m hk
                    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm
          · simp [hdef] at h

/-- Helper extracting `PlanState` and its invariant from `planCallArgSlots = .ok plan`. -/
theorem planCallArgSlots_extract
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (h : planCallArgSlots paramNames hasDefault argLabels = .ok plan) :
    ∃ st,
      PlanInv paramNames.length argLabels.length st ∧
      plan.slotFromArg = st.slots ∧
      plan.argToSlot = st.argMap ∧
      plan.needsReorder = st.needsReorder ∧
      plan.defaultCount = countNone st.slots ∧
      (∀ (p : Nat), st.slots[p]? = some none → hasDefault[p]? = some true) := by
  unfold planCallArgSlots at h
  cases hLoop : planLoop paramNames
      { slots := List.replicate paramNames.length none, argMap := [],
        nextPos := 0, seenNamed := false, needsReorder := false } 0 argLabels with
  | error e => simp [hLoop] at h
  | ok st =>
      simp only [hLoop] at h
      cases hVal : validateMissingSlotsAux paramNames hasDefault st.slots 0 with
      | error e => simp [hVal] at h
      | ok cnt =>
          simp [hVal] at h; subst h
          have hInv := planLoop_preserves_inv paramNames _ st 0 argLabels
            (planInv_init paramNames.length) hLoop
          simp only [Nat.zero_add] at hInv
          obtain ⟨hCnt, hDef⟩ := validateMissingSlotsAux_spec paramNames hasDefault st.slots 0 cnt hVal
          refine ⟨st, hInv, rfl, rfl, rfl, hCnt, ?_⟩
          intro p hp
          simpa using hDef p hp

/-- Theorem 9: Exact lengths of `slotFromArg` and `argToSlot`. -/
theorem planCallArgSlots_lengths
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (h : planCallArgSlots paramNames hasDefault argLabels = .ok plan) :
    plan.slotFromArg.length = paramNames.length ∧ plan.argToSlot.length = argLabels.length := by
  obtain ⟨st, hInv, hs, ha, _, _, _⟩ := planCallArgSlots_extract paramNames hasDefault argLabels plan h
  rw [hs, ha]
  exact ⟨hInv.slotsLen, hInv.argMapLen⟩

/-- Theorem 10 (Forward Bijection — Left Inverse):
    Every written argument `i < argc` binds a unique formal parameter `p < nparams`
    whose `slotFromArg[p]` points back to `i`. -/
theorem planCallArgSlots_left_inverse
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (h : planCallArgSlots paramNames hasDefault argLabels = .ok plan)
    (i : Nat) (hi : i < argLabels.length) :
    ∃ p < paramNames.length,
      plan.argToSlot[i]? = some p ∧ plan.slotFromArg[p]? = some (some i) := by
  obtain ⟨st, hInv, hs, ha, _, _, _⟩ := planCallArgSlots_extract paramNames hasDefault argLabels plan h
  rw [hs, ha]
  exact hInv.leftInv i hi

/-- Theorem 11 (Backward Bijection — Right Inverse):
    Every provided formal parameter `p < nparams` (`slotFromArg[p] = some (some i)`)
    corresponds to a valid written argument `i < argc` whose `argToSlot[i] = p`. -/
theorem planCallArgSlots_right_inverse
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (h : planCallArgSlots paramNames hasDefault argLabels = .ok plan)
    (p i : Nat) (hp : p < paramNames.length)
    (hSlot : plan.slotFromArg[p]? = some (some i)) :
    i < argLabels.length ∧ plan.argToSlot[i]? = some p := by
  obtain ⟨st, hInv, hs, ha, _, _, _⟩ := planCallArgSlots_extract paramNames hasDefault argLabels plan h
  rw [hs] at hSlot
  rw [ha]
  exact hInv.rightInv p hp i hSlot

/-- Theorem 12 (`argToSlot` Strict Injectivity):
    No two distinct written arguments can target the same formal parameter slot. -/
theorem planCallArgSlots_argToSlot_injective
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (h : planCallArgSlots paramNames hasDefault argLabels = .ok plan)
    (i j p : Nat) (hi : i < argLabels.length) (hj : j < argLabels.length)
    (hpi : plan.argToSlot[i]? = some p) (hpj : plan.argToSlot[j]? = some p) :
    i = j := by
  obtain ⟨pi, _, hmi, hsi⟩ := planCallArgSlots_left_inverse paramNames hasDefault argLabels plan h i hi
  obtain ⟨pj, _, hmj, hsj⟩ := planCallArgSlots_left_inverse paramNames hasDefault argLabels plan h j hj
  rw [hpi] at hmi; cases hmi
  rw [hpj] at hmj; cases hmj
  rw [hsi] at hsj; cases hsj
  rfl

/-- Theorem 13 (`slotFromArg` Strict Injectivity on Provided Slots):
    No two distinct formal parameters can read the same written argument index. -/
theorem planCallArgSlots_slotFromArg_injective
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (h : planCallArgSlots paramNames hasDefault argLabels = .ok plan)
    (p q i : Nat) (hp : p < paramNames.length) (hq : q < paramNames.length)
    (hsp : plan.slotFromArg[p]? = some (some i))
    (hsq : plan.slotFromArg[q]? = some (some i)) :
    p = q := by
  obtain ⟨_, hmp⟩ := planCallArgSlots_right_inverse paramNames hasDefault argLabels plan h p i hp hsp
  obtain ⟨_, hmq⟩ := planCallArgSlots_right_inverse paramNames hasDefault argLabels plan h q i hq hsq
  rw [hmp] at hmq; cases hmq
  rfl

/-- Theorem 14 (Omitted Slot Default Validity):
    Every omitted formal parameter slot has `hasDefault[p]? = some true`. -/
theorem planCallArgSlots_default_valid
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (h : planCallArgSlots paramNames hasDefault argLabels = .ok plan)
    (p : Nat) (hNone : plan.slotFromArg[p]? = some none) :
    hasDefault[p]? = some true := by
  obtain ⟨st, _, hs, _, _, _, hDef⟩ := planCallArgSlots_extract paramNames hasDefault argLabels plan h
  rw [hs] at hNone
  exact hDef p hNone

/-- Theorem 15 (Cardinality Conservation):
    `argc + defaultCount = nparams` (hence `argc ≤ nparams`). -/
theorem planCallArgSlots_cardinality
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (h : planCallArgSlots paramNames hasDefault argLabels = .ok plan) :
    argLabels.length + plan.defaultCount = paramNames.length := by
  obtain ⟨st, hInv, _, _, _, hCnt, _⟩ := planCallArgSlots_extract paramNames hasDefault argLabels plan h
  rw [hCnt]
  exact hInv.cardConserv

/-- Helper: `countNone slots = 0` implies no slot is `none`. -/
theorem countNone_zero_no_none (slots : List (Option Nat)) (h : countNone slots = 0) :
    ∀ p < slots.length, ∃ i, slots[p]? = some (some i) := by
  induction slots with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
      cases hd with
      | none => simp [countNone] at h
      | some i =>
          simp [countNone] at h
          intro p hp
          cases p with
          | zero => exact ⟨i, rfl⟩
          | succ k => exact ih h k (Nat.lt_of_succ_lt_succ hp)

/-- Theorem 16 (Full Permutation Bijection when `defaultCount = 0`):
    When no defaults are used, `argc = nparams` and every formal parameter `p < nparams`
    is bound by a unique written argument `i < argc`. -/
theorem planCallArgSlots_full_permutation
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (h : planCallArgSlots paramNames hasDefault argLabels = .ok plan)
    (hNoDef : plan.defaultCount = 0) :
    argLabels.length = paramNames.length ∧
    ∀ p < paramNames.length, ∃ i < argLabels.length,
      plan.slotFromArg[p]? = some (some i) ∧ plan.argToSlot[i]? = some p := by
  obtain ⟨st, hInv, hs, ha, _, hCnt, _⟩ := planCallArgSlots_extract paramNames hasDefault argLabels plan h
  have hZero : countNone st.slots = 0 := by omega
  have hLenEq : argLabels.length = paramNames.length := by
    have hc := hInv.cardConserv
    omega
  refine ⟨hLenEq, ?_⟩
  intro p hp
  obtain ⟨i, hSlot⟩ := countNone_zero_no_none st.slots hZero p (by rw [hInv.slotsLen]; exact hp)
  obtain ⟨hiLt, hMap⟩ := hInv.rightInv p hp i hSlot
  exact ⟨i, hiLt, by rw [hs]; exact hSlot, by rw [ha]; exact hMap⟩

/-- Theorem 17 (Identity Fast-Path Characterization):
    When `needsReorder = false`, every written argument `i < argc` binds slot `i` directly. -/
theorem planCallArgSlots_no_reorder_identity
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan)
    (h : planCallArgSlots paramNames hasDefault argLabels = .ok plan)
    (hNoRe : plan.needsReorder = false) :
    ∀ i < argLabels.length, plan.argToSlot[i]? = some i ∧ plan.slotFromArg[i]? = some (some i) := by
  obtain ⟨st, hInv, hs, ha, hnr, _, _⟩ := planCallArgSlots_extract paramNames hasDefault argLabels plan h
  rw [hnr] at hNoRe
  intro i hi
  have hMap := hInv.noReorderId hNoRe i hi
  obtain ⟨p, _, hmp, hsp⟩ := hInv.leftInv i hi
  rw [hMap] at hmp; cases hmp
  exact ⟨by rw [ha]; exact hMap, by rw [hs]; exact hsp⟩

/-- Theorem 18 (Method Receiver Slot-0 Protection):
    For any `methodCall` with `nparams > 0`, argument `0` (the implicit receiver)
    is ALWAYS bound to formal parameter slot `0`, and no explicit argument `k + 1`
    can bind slot `0`. -/
theorem planMethodCallArgSlots_receiver_slot0
    (paramNames : List String) (hasDefault : List Bool) (explicitLabels : List String)
    (plan : ArgMapPlan)
    (h : planMethodCallArgSlots paramNames hasDefault explicitLabels = .ok plan) :
    plan.argToSlot[0]? = some 0 ∧
    plan.slotFromArg[0]? = some (some 0) ∧
    ∀ k < explicitLabels.length, plan.argToSlot[k + 1]? ≠ some 0 := by
  unfold planMethodCallArgSlots at h
  have h0Lt : 0 < ("" :: explicitLabels).length := Nat.zero_lt_succ _
  obtain ⟨st, hInv, hs, ha, _, _, _⟩ :=
    planCallArgSlots_extract paramNames hasDefault ("" :: explicitLabels) plan h
  -- Analyze the first step on `""`
  unfold planCallArgSlots at h
  simp only [planLoop, planStep, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] at h
  by_cases hZero : 0 ≥ paramNames.length
  · simp [hZero] at h
  · have hPos : 0 < paramNames.length := Nat.lt_of_not_le hZero
    -- From `h`, argument 0 is placed at slot 0; since `argToSlot` is append-only in `planLoop`,
    -- verify directly via leftInv/injectivity by proving slot 0 holds some 0.
    -- Actually prove helper on `planLoop` preserving `argMap[0]? = some 0`.
    have hArg0 : plan.argToSlot[0]? = some 0 := by
      -- Prove directly that `planLoop` preserves any existing prefix of `argMap`.
      have hPref : ∀ (lbls : List String) (s0 s1 : PlanState) (ix : Nat),
          planLoop paramNames s0 ix lbls = .ok s1 →
          ∀ j < s0.argMap.length, s1.argMap[j]? = s0.argMap[j]? := by
        intro lbls
        induction lbls with
        | nil =>
            intro s0 s1 ix hl j hj
            simp [planLoop] at hl; subst hl; rfl
        | cons l ls ih =>
            intro s0 s1 ix hl j hj
            simp only [planLoop] at hl
            cases hst : planStep paramNames s0 ix l with
            | error e => simp [hst] at hl
            | ok sMid =>
                simp only [hst] at hl
                have hMidLen : sMid.argMap.length = s0.argMap.length + 1 ∧
                    sMid.argMap[j]? = s0.argMap[j]? := by
                  unfold planStep at hst
                  by_cases he : (l == "") = true
                  · simp only [he, ↓reduceIte] at hst
                    by_cases hs0 : s0.seenNamed = true
                    · simp [hs0] at hst
                    · have hsF : s0.seenNamed = false := Bool.eq_false_iff.mpr hs0
                      simp only [hsF, Bool.false_eq_true, ↓reduceIte] at hst
                      by_cases ho : s0.nextPos ≥ paramNames.length
                      · simp [ho] at hst
                      · simp only [ho, ↓reduceIte] at hst
                        cases hst
                        exact ⟨by simp, by rw [List.getElem?_append_left hj]⟩
                  · simp only [he] at hst
                    cases hf : findParamIndex paramNames l with
                    | none => simp [hf] at hst
                    | some pp =>
                        simp only [hf] at hst
                        cases hc : s0.slots[pp]? with
                        | none =>
                            simp only [hc] at hst
                            cases hst
                            exact ⟨by simp, by rw [List.getElem?_append_left hj]⟩
                        | some opt =>
                            cases opt with
                            | some _ => simp [hc] at hst
                            | none =>
                                simp only [hc] at hst
                                cases hst
                                exact ⟨by simp, by rw [List.getElem?_append_left hj]⟩
                have hRec := ih sMid s1 (ix + 1) hl j (by omega)
                rw [hRec, hMidLen.2]
      simp only [hZero, ↓reduceIte, List.nil_append, Bool.false_or, ne_eq, not_true_eq_false, decide_false] at h
      cases hL : planLoop paramNames
          { slots := setAt (List.replicate paramNames.length none) 0 (some 0),
            argMap := [0], nextPos := 1, seenNamed := false, needsReorder := false }
          1 explicitLabels with
      | error e => simp [hL] at h
      | ok sEnd =>
          simp only [hL] at h
          cases hV : validateMissingSlotsAux paramNames hasDefault sEnd.slots 0 with
          | error e => simp [hV] at h
          | ok cnt =>
              simp [hV] at h; subst h
              exact hPref explicitLabels _ sEnd 1 hL 0 (Nat.zero_lt_succ 0)
    obtain ⟨p0, _, hmp0, hsp0⟩ := hInv.leftInv 0 h0Lt
    rw [← ha, hArg0] at hmp0; cases hmp0
    refine ⟨hArg0, by rw [hs]; exact hsp0, ?_⟩
    intro k hk hCol
    have hkLt : k + 1 < ("" :: explicitLabels).length := Nat.succ_lt_succ hk
    have hEq := planCallArgSlots_argToSlot_injective paramNames hasDefault ("" :: explicitLabels)
      plan (by
        unfold planCallArgSlots
        simp only [planLoop, planStep, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        exact h) (k + 1) 0 0 hkLt h0Lt hCol hArg0
    cases hEq

/-- Helper computing the effective call-site argument count (including implicit receiver for methods). -/
def effectiveArgCount (kind : CallableKind) (explicitCount : Nat) : Nat :=
  match kind with
  | .methodCall => explicitCount + 1
  | _           => explicitCount

/-- Theorem 19 (Unified Bijection across Functions, Methods, and Lambdas):
    For every `CallableSig` (`fnCall`, `methodCall`, or `lambdaCall`), a successful
    `planForCallable` establishes an exact bijection between effective written arguments
    and provided formal parameter slots, plus cardinality conservation. -/
theorem planForCallable_bijection_unified
    (sig : CallableSig) (explicitLabels : List String) (plan : ArgMapPlan)
    (h : planForCallable sig explicitLabels = .ok plan) :
    plan.slotFromArg.length = sig.params.length ∧
    plan.argToSlot.length = effectiveArgCount sig.kind explicitLabels.length ∧
    effectiveArgCount sig.kind explicitLabels.length + plan.defaultCount = sig.params.length ∧
    (∀ i < effectiveArgCount sig.kind explicitLabels.length,
      ∃ p < sig.params.length,
        plan.argToSlot[i]? = some p ∧ plan.slotFromArg[p]? = some (some i)) ∧
    (∀ p < sig.params.length, ∀ i,
      plan.slotFromArg[p]? = some (some i) →
        i < effectiveArgCount sig.kind explicitLabels.length ∧ plan.argToSlot[i]? = some p) := by
  unfold planForCallable at h
  cases hk : sig.kind with
  | fnCall =>
      simp only [hk] at h
      obtain ⟨hl1, hl2⟩ := planCallArgSlots_lengths _ _ _ _ h
      have hcard := planCallArgSlots_cardinality _ _ _ _ h
      simp only [List.length_map] at hl1 hcard
      refine ⟨hl1, hl2, hcard, ?_, ?_⟩
      · intro i hi
        obtain ⟨p, hp, hm, hs⟩ := planCallArgSlots_left_inverse _ _ _ _ h i hi
        simp only [List.length_map] at hp
        exact ⟨p, hp, hm, hs⟩
      · intro p hp i hs
        exact planCallArgSlots_right_inverse _ _ _ _ h p i (by simpa using hp) hs
  | methodCall =>
      simp only [hk] at h
      unfold planMethodCallArgSlots at h
      obtain ⟨hl1, hl2⟩ := planCallArgSlots_lengths _ _ _ _ h
      have hcard := planCallArgSlots_cardinality _ _ _ _ h
      simp only [List.length_map, List.length_cons] at hl1 hl2 hcard
      refine ⟨hl1, hl2, hcard, ?_, ?_⟩
      · intro i hi
        obtain ⟨p, hp, hm, hs⟩ := planCallArgSlots_left_inverse _ _ _ _ h i hi
        simp only [List.length_map] at hp
        exact ⟨p, hp, hm, hs⟩
      · intro p hp i hs
        exact planCallArgSlots_right_inverse _ _ _ _ h p i (by simpa using hp) hs
  | lambdaCall caps =>
      simp only [hk] at h
      obtain ⟨hl1, hl2⟩ := planCallArgSlots_lengths _ _ _ _ h
      have hcard := planCallArgSlots_cardinality _ _ _ _ h
      simp only [List.length_map] at hl1 hcard
      refine ⟨hl1, hl2, hcard, ?_, ?_⟩
      · intro i hi
        obtain ⟨p, hp, hm, hs⟩ := planCallArgSlots_left_inverse _ _ _ _ h i hi
        simp only [List.length_map] at hp
        exact ⟨p, hp, hm, hs⟩
      · intro p hp i hs
        exact planCallArgSlots_right_inverse _ _ _ _ h p i (by simpa using hp) hs

/-! ============================================================================
    SECTION 3: FAIL-CLOSED REJECTION COMPLETENESS (S27)
    ============================================================================ -/

/-- Lemma 20: `seenNamed = true` is monotone across `planStep`. -/
theorem planStep_seenNamed_mono (paramNames : List String) (st st' : PlanState)
    (idx : Nat) (lbl : String)
    (hSeen : st.seenNamed = true)
    (hStep : planStep paramNames st idx lbl = .ok st') :
    st'.seenNamed = true := by
  unfold planStep at hStep
  by_cases he : (lbl == "") = true
  · simp [he, hSeen] at hStep
  · simp only [he] at hStep
    cases hf : findParamIndex paramNames lbl with
    | none => simp [hf] at hStep
    | some p =>
        simp only [hf] at hStep
        cases hc : st.slots[p]? with
        | none => simp only [hc] at hStep; cases hStep; rfl
        | some opt =>
            cases opt with
            | some _ => simp [hc] at hStep
            | none => simp only [hc] at hStep; cases hStep; rfl

/-- Theorem 21 (Fail-Closed Rejection: Positional After Named):
    Once `seenNamed = true`, any subsequent positional argument (`""`) is rejected
    with `.error .posAfterNamed` (or an earlier error). -/
theorem planLoop_reject_pos_after_named
    (paramNames : List String) (st : PlanState) (idx : Nat)
    (mid tail : List String) (hSeen : st.seenNamed = true) :
    ∃ e, planLoop paramNames st idx (mid ++ "" :: tail) = .error e := by
  induction mid generalizing st idx with
  | nil =>
      exact ⟨.posAfterNamed, by simp [planLoop, planStep, hSeen]⟩
  | cons l ls ih =>
      simp only [List.cons_append, planLoop]
      cases hs : planStep paramNames st idx l with
      | error e => exact ⟨e, rfl⟩
      | ok st1 =>
          have hSeen1 := planStep_seenNamed_mono paramNames st st1 idx l hSeen hs
          exact ih st1 (idx + 1) hSeen1

/-- Theorem 22 (Fail-Closed Rejection: Arity Overflow):
    Any call with more arguments than formal parameters (`argLabels.length > paramNames.length`)
    NEVER succeeds. -/
theorem planCallArgSlots_reject_arity_overflow
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (hOver : paramNames.length < argLabels.length) :
    ∀ plan, planCallArgSlots paramNames hasDefault argLabels ≠ .ok plan := by
  intro plan hOk
  have hCard := planCallArgSlots_cardinality paramNames hasDefault argLabels plan hOk
  omega

/-- Theorem 23 (Fail-Closed Rejection: Unknown or Wildcard Label):
    If a named argument label `lbl` is not found by `findParamIndex`, `planStep`
    rejects fail-closed with `.error (.unknownLabel lbl)`. -/
theorem planStep_reject_unknown_label
    (paramNames : List String) (st : PlanState) (idx : Nat) (lbl : String)
    (hNonEmpty : lbl ≠ "")
    (hNotFound : findParamIndex paramNames lbl = none) :
    planStep paramNames st idx lbl = .error (.unknownLabel lbl) := by
  unfold planStep
  have hne : (lbl == "") = false := beq_false_of_ne hNonEmpty
  simp [hne, hNotFound]

/-- Theorem 24 (Fail-Closed Rejection: Duplicate Parameter Binding):
    If formal parameter `p` matching `lbl` is already bound (`st.slots[p]? = some (some prev)`),
    `planStep` rejects fail-closed with `.error (.duplicateArg lbl)`. -/
theorem planStep_reject_duplicate_arg
    (paramNames : List String) (st : PlanState) (idx p prev : Nat) (lbl : String)
    (hNonEmpty : lbl ≠ "")
    (hFind : findParamIndex paramNames lbl = some p)
    (hBound : st.slots[p]? = some (some prev)) :
    planStep paramNames st idx lbl = .error (.duplicateArg lbl) := by
  unfold planStep
  have hne : (lbl == "") = false := beq_false_of_ne hNonEmpty
  simp [hne, hFind, hBound]

/-- Theorem 25 (Fail-Closed Rejection: Missing Required Parameter):
    If formal parameter `p` is unbound (`slots[p]? = some none`) and has no default
    (`hasDefault[p]? ≠ some true`), `validateMissingSlotsAux` rejects fail-closed. -/
theorem validateMissingSlotsAux_reject_missing_required
    (paramNames : List String) (hasDefault : List Bool)
    (slots : List (Option Nat)) (p : Nat)
    (hUnbound : slots[p]? = some none)
    (hNoDef : hasDefault[p]? ≠ some true) :
    ∀ cnt, validateMissingSlotsAux paramNames hasDefault slots 0 ≠ .ok cnt := by
  intro cnt hOk
  obtain ⟨_, hAll⟩ := validateMissingSlotsAux_spec paramNames hasDefault slots 0 cnt hOk
  have hTrue := hAll p hUnbound
  simp only [Nat.zero_add] at hTrue
  exact hNoDef hTrue

/-! ============================================================================
    SECTION 4: TWO-PHASE LEXICAL LOWERING & PARAMETER-DEPENDENT DEFAULTS (S41+S27)
    ============================================================================ -/

/-- A call-site explicit argument with its optional label, evaluated value, and
    observable side-effect tag. -/
structure CallArgEval where
  label : String
  val   : Val
  tag   : Nat
  deriving DecidableEq, Repr

/-- Phase 1: Evaluate all written call-site arguments strictly left-to-right (`0 .. argc - 1`),
    recording `[evCallArg idx arg.tag]` in written source order. -/
def evalWrittenArgsAux (idx : Nat) (st : EvalState) :
    List CallArgEval → List Val × EvalState
  | [] => ([], st)
  | a :: rest =>
      let st1 := st.emit (.evCallArg idx a.tag)
      let (vs, st2) := evalWrittenArgsAux (idx + 1) st1 rest
      (a.val :: vs, st2)

def evalWrittenArgs (st : EvalState) (args : List CallArgEval) : List Val × EvalState :=
  evalWrittenArgsAux 0 st args

/-- Expected written-order effect trace for a list of explicit call arguments. -/
def writtenArgTraceAux (idx : Nat) : List CallArgEval → List EffectEvent
  | [] => []
  | a :: rest => .evCallArg idx a.tag :: writtenArgTraceAux (idx + 1) rest

def writtenArgTrace (args : List CallArgEval) : List EffectEvent :=
  writtenArgTraceAux 0 args

/-- Lemma 26: `evalWrittenArgsAux` produces `vals = args.map (·.val)` and appends the exact
    written-order trace `writtenArgTraceAux idx args`. -/
theorem evalWrittenArgsAux_spec (idx : Nat) (st : EvalState) (args : List CallArgEval) :
    let res := evalWrittenArgsAux idx st args
    res.1 = args.map (·.val) ∧
    res.2.log = st.log ++ writtenArgTraceAux idx args ∧
    res.2.clock = st.clock + args.length := by
  induction args generalizing idx st with
  | nil => simp [evalWrittenArgsAux, writtenArgTraceAux]
  | cons a rest ih =>
      simp only [evalWrittenArgsAux, writtenArgTraceAux, List.map_cons, List.length_cons]
      have hRec := ih (idx + 1) (st.emit (.evCallArg idx a.tag))
      refine ⟨?_, ?_, ?_⟩
      · exact congrArg (a.val :: ·) hRec.1
      · rw [hRec.2.1]
        simp [EvalState.emit, List.append_assoc]
      · rw [hRec.2.2]
        simp [EvalState.emit]
        omega

/-- Theorem 27 (Phase 1 Written-Order Evaluation Exactness):
    `evalWrittenArgs` yields exact argument values, exact written-order trace, and
    `clock' = clock + args.length`. -/
theorem evalWrittenArgs_spec (st : EvalState) (args : List CallArgEval) :
    let res := evalWrittenArgs st args
    res.1 = args.map (·.val) ∧
    res.2.log = st.log ++ writtenArgTrace args ∧
    res.2.clock = st.clock + args.length :=
  evalWrittenArgsAux_spec 0 st args

/-- Effective lexical environment for a callable: for lambdas, captured variables
    shadow module globals (`captures ++ modLexEnv`). -/
def callableLexEnv (kind : CallableKind) (modLexEnv : List (String × Val)) :
    List (String × Val) :=
  match kind with
  | .lambdaCall captures => captures ++ modLexEnv
  | _                    => modLexEnv

/-- Phase 2: Build the formal parameter frame in strict ascending lexical declaration
    order `p = 0, 1, ..., nparams - 1`.
    - Provided slot (`some i`): reads `evalVals[i]` (zero new side effects) and binds `(p, v)`.
    - Omitted slot (`none`): evaluates `params[p].defaultExpr` in `(lexEnv, paramEnv)` where
      `paramEnv` already holds every earlier parameter `0 .. p - 1`, then binds `(p, dv)`. -/
def fillFormalFrameAux
    (lexEnv : List (String × Val))
    (evalVals : List Val)
    (p : Nat)
    (paramEnv : List (Nat × Val))
    (st : EvalState) :
    List ParamDecl → List (Option Nat) → Option (List Val × List (Nat × Val) × EvalState)
  | [], [] => some ([], paramEnv, st)
  | pd :: pRest, slot :: sRest =>
      match slot with
      | some argIdx =>
          match evalVals[argIdx]? with
          | none => none
          | some v =>
              let env1 := (p, v) :: paramEnv
              match fillFormalFrameAux lexEnv evalVals (p + 1) env1 st pRest sRest with
              | none => none
              | some (vs, envEnd, stEnd) => some (v :: vs, envEnd, stEnd)
      | none =>
          match pd.defaultExpr with
          | none => none
          | some defE =>
              match evalDefExpr lexEnv paramEnv st defE with
              | none => none
              | some (dv, st1) =>
                  let env1 := (p, dv) :: paramEnv
                  match fillFormalFrameAux lexEnv evalVals (p + 1) env1 st1 pRest sRest with
                  | none => none
                  | some (vs, envEnd, stEnd) => some (dv :: vs, envEnd, stEnd)
  | _, _ => none

/-- Full Stage 1 S41+S27 call lowering across functions, methods, and lambdas:
    1. Plan bijective argument-to-parameter slots (`planForCallable`).
    2. Evaluate all effective written arguments in strict written source order (`evalWrittenArgs`).
    3. Fill the formal parameter frame in lexical order, evaluating omitted parameter-dependent
       defaults in `(callableLexEnv, paramEnv)`. -/
def lowerCall
    (modLexEnv : List (String × Val))
    (sig : CallableSig)
    (receiverArg : Option CallArgEval)
    (explicitArgs : List CallArgEval)
    (st0 : EvalState) : Except PlanError (Option (List Val × EvalState)) :=
  let explicitLabels := explicitArgs.map (·.label)
  match planForCallable sig explicitLabels with
  | .error e => .error e
  | .ok plan =>
      let effectiveArgs :=
        match sig.kind, receiverArg with
        | .methodCall, some r => r :: explicitArgs
        | .methodCall, none   => explicitArgs
        | _, _                => explicitArgs
      let (evalVals, st1) := evalWrittenArgs st0 effectiveArgs
      let lexEnv := callableLexEnv sig.kind modLexEnv
      match fillFormalFrameAux lexEnv evalVals 0 [] st1 sig.params plan.slotFromArg with
      | none => .ok none
      | some (frame, _, st2) => .ok (some (frame, st2))

/-- All default expressions in `params` are well-scoped (only referencing strictly
    earlier parameters `< p`) and well-typed at their declared parameter type `pd.ty`. -/
def ParamsDefaultsWellFormed
    (lexTy : List (String × ZedTy)) (allParamTys : List ZedTy)
    (offset : Nat) : List ParamDecl → Prop
  | [] => True
  | pd :: rest =>
      (∀ de, pd.defaultExpr = some de →
        de.wellScoped offset = true ∧ de.inferTy lexTy allParamTys = some pd.ty) ∧
      ParamsDefaultsWellFormed lexTy allParamTys (offset + 1) rest

/-- Helper: extending `paramEnv` with `(p, v)` preserves `ParamEnvWellTyped` from `p` to `p + 1`. -/
theorem paramEnvWellTyped_cons
    {paramEnv : List (Nat × Val)} {paramTys : List ZedTy} {p : Nat} {v : Val} {τ : ZedTy}
    (hEnv : ParamEnvWellTyped paramEnv paramTys p)
    (hAtP : paramTys[p]? = some τ)
    (hVTy : v.ty = τ) :
    ParamEnvWellTyped ((p, v) :: paramEnv) paramTys (p + 1) := by
  intro idx t hlt ht
  by_cases heq : idx = p
  · subst heq
    rw [hAtP] at ht; cases ht
    exact ⟨v, by simp [lookupParam], hVTy⟩
  · have hlt' : idx < p := by omega
    obtain ⟨v0, hv0, hv0t⟩ := hEnv idx t hlt' ht
    have hne : (p == idx) = false := beq_false_of_ne (Ne.symm heq)
    exact ⟨v0, by simp [lookupParam, hne, hv0], hv0t⟩

/-- Helper: extending `paramEnv` with `(p, v)` agrees with `(p, v)` at `p` and with
    `paramEnv` at all `k < p`. -/
theorem lookupParam_cons_eq (paramEnv : List (Nat × Val)) (p : Nat) (v : Val) :
    lookupParam ((p, v) :: paramEnv) p = some v := by
  simp [lookupParam]

theorem lookupParam_cons_ne (paramEnv : List (Nat × Val)) (p k : Nat) (v : Val) (hne : k ≠ p) :
    lookupParam ((p, v) :: paramEnv) k = lookupParam paramEnv k := by
  have h : (p == k) = false := beq_false_of_ne (Ne.symm hne)
  simp [lookupParam, h]

/-- Theorem 28 (Phase 2 Progress, Type Preservation, Value Exactness & Default Trace):
    Under well-typed lexical environment, well-typed explicit values matching their
    target parameter slots, and well-scoped/well-typed default expressions,
    `fillFormalFrameAux` ALWAYS succeeds and produces a frame of exact length
    `params.length` where:
    - every slot `k` has exact type `params[k].ty`;
    - every provided slot `slots[k] = some i` receives exact value `evalVals[i]`;
    - only default-phase events are appended to `st.log`. -/
theorem fillFormalFrameAux_sound
    (lexEnv : List (String × Val)) (lexTy : List (String × ZedTy))
    (allParamTys : List ZedTy) (evalVals : List Val)
    (p : Nat) (paramEnv : List (Nat × Val)) (st : EvalState)
    (params : List ParamDecl) (slots : List (Option Nat))
    (hLen : slots.length = params.length)
    (hLex : LexEnvWellTyped lexEnv lexTy)
    (hEnv : ParamEnvWellTyped paramEnv allParamTys p)
    (hTysMatch : ∀ k, (hk : k < params.length) → allParamTys[p + k]? = some (params[k]'hk).ty)
    (hDefs : ParamsDefaultsWellFormed lexTy allParamTys p params)
    (hSlotsOk : ∀ k, (hk : k < params.length) →
      match slots[k]? with
      | some (some i) => ∃ v, evalVals[i]? = some v ∧ v.ty = (params[k]'hk).ty
      | some none     => (params[k]'hk).defaultExpr.isSome = true
      | none          => False) :
    ∃ frame envEnd stEnd delta,
      fillFormalFrameAux lexEnv evalVals p paramEnv st params slots =
        some (frame, envEnd, stEnd) ∧
      frame.length = params.length ∧
      stEnd.log = st.log ++ delta ∧
      AllEvents IsDefaultEvent delta ∧
      st.clock ≤ stEnd.clock ∧
      (∀ k, (hk : k < params.length) →
        ∃ v, frame[k]? = some v ∧ v.ty = (params[k]'hk).ty) ∧
      (∀ k i, k < params.length → slots[k]? = some (some i) →
        frame[k]? = evalVals[i]?) := by
  induction params generalizing p paramEnv st slots with
  | nil =>
      cases slots with
      | nil =>
          refine ⟨[], paramEnv, st, [], rfl, rfl, by simp, allEvents_nil _, Nat.le_refl _, ?_, ?_⟩
          · intro k hk; cases hk
          · intro k _ hk; cases hk
      | cons _ _ => simp at hLen
  | cons pd pRest ih =>
      cases slots with
      | nil => simp at hLen
      | cons sl sRest =>
          simp only [List.length_cons] at hLen
          have hLenRest : sRest.length = pRest.length := Nat.succ.inj hLen
          have hTysP : allParamTys[p]? = some pd.ty := by
            simpa using hTysMatch 0 (Nat.zero_lt_succ _)
          have hTysRest : ∀ k, (hk : k < pRest.length) →
              allParamTys[(p + 1) + k]? = some (pRest[k]'hk).ty := by
            intro k hk
            have hm := hTysMatch (k + 1) (Nat.succ_lt_succ hk)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm
          have hSlotsRest : ∀ k, (hk : k < pRest.length) →
              match sRest[k]? with
              | some (some i) => ∃ v, evalVals[i]? = some v ∧ v.ty = (pRest[k]'hk).ty
              | some none     => (pRest[k]'hk).defaultExpr.isSome = true
              | none          => False := by
            intro k hk
            exact hSlotsOk (k + 1) (Nat.succ_lt_succ hk)
          cases sl with
          | some argIdx =>
              have hSlot0 := hSlotsOk 0 (Nat.zero_lt_succ _)
              simp only [List.getElem?_cons_zero, List.getElem_cons_zero] at hSlot0
              obtain ⟨v, hvGet, hvTy⟩ := hSlot0
              have hEnv1 := paramEnvWellTyped_cons hEnv hTysP hvTy
              obtain ⟨vs, envEnd, stEnd, delta, hRec, hVsLen, hLog, hAllEv, hClk, hVsTy, hVsProv⟩ :=
                ih (p + 1) ((p, v) :: paramEnv) st sRest hLenRest hEnv1 hTysRest hDefs.2 hSlotsRest
              refine ⟨v :: vs, envEnd, stEnd, delta, ?_, ?_, hLog, hAllEv, hClk, ?_, ?_⟩
              · simp [fillFormalFrameAux, hvGet, hRec]
              · simp [hVsLen]
              · intro k hk
                cases k with
                | zero => exact ⟨v, rfl, hvTy⟩
                | succ m => exact hVsTy m (Nat.lt_of_succ_lt_succ hk)
              · intro k i hk hSk
                cases k with
                | zero =>
                    simp at hSk; subst hSk
                    simp [hvGet]
                | succ m =>
                    simp only [List.getElem?_cons_succ] at hSk ⊢
                    exact hVsProv m i (Nat.lt_of_succ_lt_succ hk) hSk
          | none =>
              have hSlot0 := hSlotsOk 0 (Nat.zero_lt_succ _)
              simp only [List.getElem?_cons_zero, List.getElem_cons_zero] at hSlot0
              cases hDefE : pd.defaultExpr with
              | none => simp [hDefE] at hSlot0
              | some de =>
                  obtain ⟨hScope, hInfTy⟩ := hDefs.1 de hDefE
                  obtain ⟨dv, st1, hEval, hDvTy⟩ :=
                    evalDefExpr_progress_and_preservation hLex hEnv de pd.ty st hScope hInfTy
                  obtain ⟨d0, hLog0, hAll0, hClk0⟩ :=
                    evalDefExpr_log_and_clock lexEnv paramEnv de st st1 dv hEval
                  have hEnv1 := paramEnvWellTyped_cons hEnv hTysP hDvTy
                  obtain ⟨vs, envEnd, stEnd, d1, hRec, hVsLen, hLog1, hAll1, hClk1, hVsTy, hVsProv⟩ :=
                    ih (p + 1) ((p, dv) :: paramEnv) st1 sRest hLenRest hEnv1 hTysRest hDefs.2 hSlotsRest
                  refine ⟨dv :: vs, envEnd, stEnd, d0 ++ d1, ?_, ?_, ?_,
                    allEvents_append hAll0 hAll1, Nat.le_trans hClk0 hClk1, ?_, ?_⟩
                  · simp [fillFormalFrameAux, hDefE, hEval, hRec]
                  · simp [hVsLen]
                  · rw [hLog1, hLog0, List.append_assoc]
                  · intro k hk
                    cases k with
                    | zero => exact ⟨dv, rfl, hDvTy⟩
                    | succ m => exact hVsTy m (Nat.lt_of_succ_lt_succ hk)
                  · intro k i hk hSk
                    cases k with
                    | zero => simp at hSk
                    | succ m =>
                        simp only [List.getElem?_cons_succ] at hSk ⊢
                        exact hVsProv m i (Nat.lt_of_succ_lt_succ hk) hSk

/-- Theorem 29 (No-Reorder / No-Default Fast-Path Equivalence):
    When `slots` is the identity `[some 0, some 1, ..., some (n-1)]` and `evalVals.length = n`,
    `fillFormalFrameAux` returns `evalVals` verbatim with ZERO default evaluations and
    unchanged state `st` (justifying `reorder_and_fill_call_args`'s fast path). -/
theorem fillFormalFrameAux_identity_fastpath
    (lexEnv : List (String × Val)) (evalVals : List Val)
    (p offset : Nat) (paramEnv : List (Nat × Val)) (st : EvalState)
    (params : List ParamDecl) (slots : List (Option Nat))
    (hLen : params.length = slots.length)
    (hEvalLen : offset + slots.length = evalVals.length)
    (hId : ∀ k < slots.length, slots[k]? = some (some (offset + k))) :
    ∃ envEnd,
      fillFormalFrameAux lexEnv evalVals p paramEnv st params slots =
        some (evalVals.drop offset, envEnd, st) := by
  induction params generalizing p offset paramEnv slots with
  | nil =>
      cases slots with
      | nil =>
          simp only [List.length_nil, Nat.add_zero] at hEvalLen
          exact ⟨paramEnv, by simp [fillFormalFrameAux, List.drop_eq_nil_of_le (Nat.le_of_eq hEvalLen.symm)]⟩
      | cons _ _ => simp at hLen
  | cons pd pRest ih =>
      cases slots with
      | nil => simp at hLen
      | cons sl sRest =>
          simp only [List.length_cons] at hLen hEvalLen
          have h0 := hId 0 (Nat.zero_lt_succ _)
          simp only [List.getElem?_cons_zero, Nat.add_zero] at h0
          cases h0
          have hoffLt : offset < evalVals.length := by omega
          have hGet : evalVals[offset]? = some (evalVals[offset]'hoffLt) :=
            List.getElem?_eq_getElem hoffLt
          have hIdRest : ∀ k < sRest.length, sRest[k]? = some (some ((offset + 1) + k)) := by
            intro k hk
            have hk' := hId (k + 1) (Nat.succ_lt_succ hk)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk'
          obtain ⟨envEnd, hRec⟩ := ih (p + 1) (offset + 1) ((p, evalVals[offset]'hoffLt) :: paramEnv)
            sRest (Nat.succ.inj hLen) (by omega) hIdRest
          refine ⟨envEnd, ?_⟩
          simp only [fillFormalFrameAux, hGet, hRec]
          have hDrop : evalVals.drop offset = (evalVals[offset]'hoffLt) :: evalVals.drop (offset + 1) :=
            List.drop_eq_getElem_cons hoffLt
          rw [hDrop]

/-- Theorem 30 (Pure Permutation Invariance for Parameter-Dependent Defaults):
    If two valid call-argument plans bind the EXACT SAME value `v` to every provided
    formal parameter `p` (i.e., `evalVals1[i1] = evalVals2[i2]` whenever slot `p` is provided
    by `i1` in plan 1 and `i2` in plan 2, and both plans omit the exact same set of
    defaulted slots), then Phase 2 produces the EXACT SAME formal parameter frame `frame`
    and identical default-evaluation log! -/
theorem fillFormalFrameAux_permutation_invariance
    (lexEnv : List (String × Val))
    (evalVals1 evalVals2 : List Val)
    (p : Nat) (paramEnv : List (Nat × Val)) (st : EvalState)
    (params : List ParamDecl) (slots1 slots2 : List (Option Nat))
    (hLen1 : slots1.length = params.length)
    (hLen2 : slots2.length = params.length)
    (hAgree : ∀ k < params.length,
      (slots1[k]? = some none ∧ slots2[k]? = some none) ∨
      (∃ i1 i2 v, slots1[k]? = some (some i1) ∧ slots2[k]? = some (some i2) ∧
        evalVals1[i1]? = some v ∧ evalVals2[i2]? = some v)) :
    fillFormalFrameAux lexEnv evalVals1 p paramEnv st params slots1 =
    fillFormalFrameAux lexEnv evalVals2 p paramEnv st params slots2 := by
  induction params generalizing p paramEnv st slots1 slots2 with
  | nil =>
      cases slots1 <;> cases slots2 <;> simp [fillFormalFrameAux] at hLen1 hLen2 ⊢
  | cons pd pRest ih =>
      cases slots1 with
      | nil => simp at hLen1
      | cons s1 sr1 =>
          cases slots2 with
          | nil => simp at hLen2
          | cons s2 sr2 =>
              simp only [List.length_cons] at hLen1 hLen2
              have h0 := hAgree 0 (Nat.zero_lt_succ _)
              have hRest : ∀ k < pRest.length,
                  (sr1[k]? = some none ∧ sr2[k]? = some none) ∨
                  (∃ i1 i2 v, sr1[k]? = some (some i1) ∧ sr2[k]? = some (some i2) ∧
                    evalVals1[i1]? = some v ∧ evalVals2[i2]? = some v) := by
                intro k hk
                exact hAgree (k + 1) (Nat.succ_lt_succ hk)
              cases h0 with
              | inl hNones =>
                  rcases hNones with ⟨h1, h2⟩
                  simp at h1 h2; subst h1; subst h2
                  simp only [fillFormalFrameAux]
                  cases hde : pd.defaultExpr with
                  | none => rfl
                  | some de =>
                      simp only []
                      cases hev : evalDefExpr lexEnv paramEnv st de with
                      | none => rfl
                      | some res =>
                          rcases res with ⟨dv, st1⟩
                          simp only []
                          rw [ih (p + 1) ((p, dv) :: paramEnv) st1 sr1 sr2
                            (Nat.succ.inj hLen1) (Nat.succ.inj hLen2) hRest]
              | inr hProvs =>
                  rcases hProvs with ⟨i1, i2, v, h1, h2, hv1, hv2⟩
                  simp at h1 h2; subst h1; subst h2
                  simp only [fillFormalFrameAux, hv1, hv2]
                  rw [ih (p + 1) ((p, v) :: paramEnv) st sr1 sr2
                    (Nat.succ.inj hLen1) (Nat.succ.inj hLen2) hRest]

/-- Theorem 31 (Lambda Capture Lexical Shadowing in Default Expressions):
    For `lambdaCall captures`, any default expression referencing a captured variable
    `name` bound to `v` in `captures` resolves to `v`, shadowing any module global. -/
theorem callableLexEnv_lambda_capture_shadows
    (captures modLexEnv : List (String × Val)) (name : String) (v : Val)
    (hCap : lookupLex captures name = some v) :
    lookupLex (callableLexEnv (.lambdaCall captures) modLexEnv) name = some v := by
  induction captures with
  | nil => simp [lookupLex] at hCap
  | cons kv rest ih =>
      rcases kv with ⟨k, val⟩
      simp only [callableLexEnv, List.cons_append, lookupLex] at hCap ⊢
      by_cases hEq : (k == name) = true
      · simp [hEq] at hCap ⊢; exact hCap
      · simp [hEq] at hCap ⊢; exact ih hCap

/-- Theorem 32 (Lambda Lexical Environment Well-Typedness Preservation):
    If `captures` matches `capTy` and `modLexEnv` matches `modTy`, then
    `callableLexEnv (.lambdaCall captures) modLexEnv` matches `capTy ++ modTy`. -/
theorem lexEnvWellTyped_append
    {e1 e2 : List (String × Val)} {t1 t2 : List (String × ZedTy)}
    (h1 : LexEnvWellTyped e1 t1) (h2 : LexEnvWellTyped e2 t2)
    (hDom : ∀ name, lookupLexTy t1 name = none → lookupLex e1 name = none) :
    LexEnvWellTyped (e1 ++ e2) (t1 ++ t2) := by
  have hAppLex : ∀ (a b : List (String × Val)) (nm : String),
      lookupLex (a ++ b) nm = match lookupLex a nm with | some v => some v | none => lookupLex b nm := by
    intro a b nm
    induction a with
    | nil => rfl
    | cons kv rest ih =>
        rcases kv with ⟨k, val⟩
        simp only [List.cons_append, lookupLex]
        split
        · rfl
        · exact ih
  have hAppTy : ∀ (a b : List (String × ZedTy)) (nm : String),
      lookupLexTy (a ++ b) nm = match lookupLexTy a nm with | some t => some t | none => lookupLexTy b nm := by
    intro a b nm
    induction a with
    | nil => rfl
    | cons kt rest ih =>
        rcases kt with ⟨k, ty⟩
        simp only [List.cons_append, lookupLexTy]
        split
        · rfl
        · exact ih
  intro name τ hTy
  rw [hAppTy] at hTy
  rw [hAppLex]
  cases ht1 : lookupLexTy t1 name with
  | some τ1 =>
      rw [ht1] at hTy; cases hTy
      obtain ⟨v, hv, hvt⟩ := h1 name τ ht1
      exact ⟨v, by simp [hv], hvt⟩
  | none =>
      rw [ht1] at hTy
      have he1 := hDom name ht1
      obtain ⟨v, hv, hvt⟩ := h2 name τ hTy
      exact ⟨v, by simp [he1, hv], hvt⟩

/-- Theorem 33 (Method Receiver-Dependent Default Soundness):
    For any `methodCall` where slot `0` is the receiver with value `rVal`, any omitted
    parameter `p ≥ 1` whose default expression is `paramRef 0` receives `rVal`. -/
theorem method_receiver_dependent_default_exact
    (lexEnv : List (String × Val)) (evalVals : List Val)
    (rVal : Val) (p0 p1 : ParamDecl) (st : EvalState)
    (hR : evalVals[0]? = some rVal)
    (hDef1 : p1.defaultExpr = some (.paramRef 0)) :
    fillFormalFrameAux lexEnv evalVals 0 [] st [p0, p1] [some 0, none] =
      some ([rVal, rVal], [(1, rVal), (0, rVal)], st.emit (.evReadParam 0)) := by
  simp [fillFormalFrameAux, hR, hDef1, evalDefExpr, lookupParam]

/-- Theorem 34 (Chained Parameter-Dependent Defaults with Out-of-Order Named Args):
    For `f(a: Int, b: Int = a + 10, c: Int = b * 2)`, calling `f(a: x)` evaluates
    `b = x + 10` and `c = (x + 10) * 2` in strict lexical order. -/
theorem chained_param_dependent_defaults_exact
    (lexEnv : List (String × Val)) (x : Int) (st : EvalState) :
    let p0 : ParamDecl := { name := "a", ty := .intTy, defaultExpr := none }
    let p1 : ParamDecl := { name := "b", ty := .intTy,
                            defaultExpr := some (.addInt (.paramRef 0) (.litInt 10)) }
    let p2 : ParamDecl := { name := "c", ty := .intTy,
                            defaultExpr := some (.mulInt (.paramRef 1) (.litInt 2)) }
    fillFormalFrameAux lexEnv [.vInt x] 0 [] st [p0, p1, p2] [some 0, none, none] =
      some ([.vInt x, .vInt (x + 10), .vInt ((x + 10) * 2)],
            [(2, .vInt ((x + 10) * 2)), (1, .vInt (x + 10)), (0, .vInt x)],
            (st.emit (.evReadParam 0)).emit (.evReadParam 1)) := by
  simp [fillFormalFrameAux, evalDefExpr, lookupParam]

/-! ============================================================================
    SECTION 5: STATIC FACET-CHECK PAIRING SOUNDNESS (S27 + S41)
    ============================================================================ -/

/-- Theorem 35 (Static Facet-Check Pairing Soundness):
    Suppose every formal parameter `p < nparams` has a static facet predicate
    `paramFacets p : Val → Prop` (modeling unit, taint, or integer range constraints).
    If:
    1. Every written argument `i < argc` satisfies `paramFacets (plan.argToSlot[i]) evalVals[i]`,
    2. Every omitted defaulted slot `p < nparams` (`plan.slotFromArg[p] = some none`) produces
       a frame value satisfying `paramFacets p`,
    then EVERY formal parameter `p < nparams` in the lowered call frame satisfies `paramFacets p`! -/
theorem static_facet_pairing_sound
    (paramNames : List String) (hasDefault : List Bool) (argLabels : List String)
    (plan : ArgMapPlan) (evalVals frame : List Val)
    (paramFacets : Nat → Val → Prop)
    (hPlan : planCallArgSlots paramNames hasDefault argLabels = .ok plan)
    (_hFrameLen : frame.length = paramNames.length)
    (hProvidedMatch : ∀ p i, p < paramNames.length →
      plan.slotFromArg[p]? = some (some i) → frame[p]? = evalVals[i]?)
    (hWrittenChecked : ∀ i p v, i < argLabels.length →
      plan.argToSlot[i]? = some p → evalVals[i]? = some v → paramFacets p v)
    (hDefaultsChecked : ∀ p v, p < paramNames.length →
      plan.slotFromArg[p]? = some none → frame[p]? = some v → paramFacets p v) :
    ∀ p v, p < paramNames.length → frame[p]? = some v → paramFacets p v := by
  intro p v hp hfv
  obtain ⟨hl1, _⟩ := planCallArgSlots_lengths paramNames hasDefault argLabels plan hPlan
  have hpSlot : p < plan.slotFromArg.length := by rw [hl1]; exact hp
  cases hSl : plan.slotFromArg[p]? with
  | none =>
      have hSome := List.getElem?_eq_getElem hpSlot
      rw [hSl] at hSome; cases hSome
  | some opt =>
      cases opt with
      | none => exact hDefaultsChecked p v hp hSl hfv
      | some i =>
          obtain ⟨hiLt, hMap⟩ := planCallArgSlots_right_inverse paramNames hasDefault argLabels plan hPlan p i hp hSl
          have hEq := hProvidedMatch p i hp hSl
          rw [hfv] at hEq
          exact hWrittenChecked i p v hiLt hMap hEq.symm

/-- Theorem 36 (Unified Static Facet-Check Pairing across Functions, Methods, and Lambdas):
    Extends `static_facet_pairing_sound` directly to `planForCallable` across all three
    callable kinds. -/
theorem static_facet_pairing_unified
    (sig : CallableSig) (explicitLabels : List String)
    (plan : ArgMapPlan) (evalVals frame : List Val)
    (paramFacets : Nat → Val → Prop)
    (hPlan : planForCallable sig explicitLabels = .ok plan)
    (hFrameLen : frame.length = sig.params.length)
    (hProvidedMatch : ∀ p i, p < sig.params.length →
      plan.slotFromArg[p]? = some (some i) → frame[p]? = evalVals[i]?)
    (hWrittenChecked : ∀ i p v, i < effectiveArgCount sig.kind explicitLabels.length →
      plan.argToSlot[i]? = some p → evalVals[i]? = some v → paramFacets p v)
    (hDefaultsChecked : ∀ p v, p < sig.params.length →
      plan.slotFromArg[p]? = some none → frame[p]? = some v → paramFacets p v) :
    ∀ p v, p < sig.params.length → frame[p]? = some v → paramFacets p v := by
  unfold planForCallable at hPlan
  intro p v hp hfv
  cases hk : sig.kind with
  | fnCall =>
      simp only [hk] at hPlan
      exact static_facet_pairing_sound _ _ _ _ evalVals frame paramFacets hPlan
        (by simpa using hFrameLen)
        (fun p i hp => hProvidedMatch p i (by simpa using hp))
        (fun i p v hi => hWrittenChecked i p v (by simpa [hk, effectiveArgCount] using hi))
        (fun p v hp => hDefaultsChecked p v (by simpa using hp))
        p v (by simpa using hp) hfv
  | methodCall =>
      simp only [hk] at hPlan
      unfold planMethodCallArgSlots at hPlan
      exact static_facet_pairing_sound _ _ _ _ evalVals frame paramFacets hPlan
        (by simpa using hFrameLen)
        (fun p i hp => hProvidedMatch p i (by simpa using hp))
        (fun i p v hi => hWrittenChecked i p v (by simpa [hk, effectiveArgCount] using hi))
        (fun p v hp => hDefaultsChecked p v (by simpa using hp))
        p v (by simpa using hp) hfv
  | lambdaCall caps =>
      simp only [hk] at hPlan
      exact static_facet_pairing_sound _ _ _ _ evalVals frame paramFacets hPlan
        (by simpa using hFrameLen)
        (fun p i hp => hProvidedMatch p i (by simpa using hp))
        (fun i p v hi => hWrittenChecked i p v (by simpa [hk, effectiveArgCount] using hi))
        (fun p v hp => hDefaultsChecked p v (by simpa using hp))
        p v (by simpa using hp) hfv

/-! ============================================================================
    SECTION 6: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES
    ============================================================================ -/

/-- Buggy variant 1: evaluating explicit call arguments in formal parameter order
    instead of written source order. -/
def buggyEvalParamOrder (st : EvalState) (a0 a1 : CallArgEval) : EvalState :=
  (st.emit (.evCallArg 1 a1.tag)).emit (.evCallArg 0 a0.tag)

/-- Theorem 37 (Counterexample 1): Evaluating arguments in formal parameter order
    corrupts the observable side-effect trace relative to written-order evaluation. -/
theorem counterexample_param_order_corrupts_trace :
    let st0 : EvalState := { log := [], clock := 0 }
    let a0 : CallArgEval := { label := "b", val := .vInt 10, tag := 100 }
    let a1 : CallArgEval := { label := "a", val := .vInt 20, tag := 200 }
    (evalWrittenArgs st0 [a0, a1]).2.log ≠ (buggyEvalParamOrder st0 a0 a1).log := by
  decide

/-- Buggy variant 2: legacy Stage 1 `eval_default_zero` fallback emitting `vInt 0`
    for any non-integer default expression. -/
def legacyBuggyDefaultZero : Val := .vInt 0

/-- Theorem 38 (Counterexample 2): Legacy `eval_default_zero` violates type preservation
    on `strTy`, `arrTy`, `f64Ty`, and `structTy`, whereas `evalDefExpr` preserves types. -/
theorem counterexample_legacy_zero_corrupts_non_int_defaults :
    legacyBuggyDefaultZero.ty ≠ .strTy ∧
    legacyBuggyDefaultZero.ty ≠ .arrTy .intTy ∧
    legacyBuggyDefaultZero.ty ≠ .f64Ty ∧
    legacyBuggyDefaultZero.ty ≠ .structTy 7 ∧
    (evalDefExpr [] [] { log := [], clock := 0 } (.litStr "hello") =
      some (.vStr "hello", { log := [], clock := 0 })) ∧
    (Val.vStr "hello").ty = .strTy := by
  decide

/-- Theorem 39 (Counterexample 3): Forward parameter reference in a default expression
    (`param 0` referencing `param 1`) is rejected by `wellScoped 0 = false`. -/
theorem counterexample_forward_param_ref_rejected :
    (DefExpr.paramRef 1).wellScoped 0 = false ∧
    (DefExpr.paramRef 0).wellScoped 0 = false ∧
    (DefExpr.paramRef 0).wellScoped 1 = true := by
  decide

/-- Theorem 40 (Counterexample 4): Checking static facets at raw call-site position `i`
    instead of `plan.argToSlot[i]` is unsound on swapped named calls (`f(b: secret, a: clean)`). -/
theorem counterexample_raw_position_facet_unsound :
    let pnames := ["a", "b"]
    let hdefs  := [false, false]
    let labels := ["b", "a"]
    -- Suppose parameter 0 ("a") requires even value (clean), parameter 1 ("b") allows any int.
    -- Call `f(b: 7, a: 4)`: raw position 0 has value 7 (odd -> fails if checked against slot 0,
    -- whereas slot 0 actually receives 4 which is even!).
    planCallArgSlots pnames hdefs labels =
      .ok { slotFromArg := [some 1, some 0], argToSlot := [1, 0],
            needsReorder := true, defaultCount := 0 } ∧
    (∀ plan, planCallArgSlots pnames hdefs labels = .ok plan →
      plan.argToSlot[0]? = some 1 ∧ plan.argToSlot[1]? = some 0 ∧
      plan.argToSlot[0]? ≠ some 0) := by
  constructor
  · rfl
  · intro plan h
    have hEq : plan = { slotFromArg := [some 1, some 0], argToSlot := [1, 0],
                        needsReorder := true, defaultCount := 0 } := by
      have hEval : planCallArgSlots ["a", "b"] [false, false] ["b", "a"] =
          .ok { slotFromArg := [some 1, some 0], argToSlot := [1, 0],
                needsReorder := true, defaultCount := 0 } := rfl
      rw [hEval] at h; cases h; rfl
    subst hEq
    decide

/-- Theorem 41 (Counterexample 5): Positional argument after named argument is rejected
    fail-closed with `.error .posAfterNamed`. -/
theorem counterexample_pos_after_named_rejected :
    planCallArgSlots ["a", "b"] [false, false] ["b", ""] = .error .posAfterNamed := rfl

/-- Theorem 42 (Counterexample 6): Duplicate binding (both positional+named and named+named)
    is rejected fail-closed with `.error (.duplicateArg "a")`. -/
theorem counterexample_duplicate_arg_rejected :
    planCallArgSlots ["a", "b"] [false, true] ["", "a"] = .error (.duplicateArg "a") ∧
    planCallArgSlots ["a", "b"] [false, true] ["a", "a"] = .error (.duplicateArg "a") := ⟨rfl, rfl⟩

/-- Theorem 43 (Counterexample 7): Wildcard `"_"` label and unknown label `"z"` are both
    rejected fail-closed with `.error (.unknownLabel _)`. -/
theorem counterexample_wildcard_and_unknown_rejected :
    planCallArgSlots ["_", "a"] [true, true] ["_"] = .error (.unknownLabel "_") ∧
    planCallArgSlots ["a", "b"] [true, true] ["z"] = .error (.unknownLabel "z") := ⟨rfl, rfl⟩

/-- Theorem 44 (Counterexample 8): Method receiver collision (`obj.m(this: 99)`) is
    rejected fail-closed with `.error (.duplicateArg "this")`. -/
theorem counterexample_method_receiver_collision_rejected :
    planMethodCallArgSlots ["this", "x"] [false, true] ["this"] =
      .error (.duplicateArg "this") := rfl

/-- Theorem 45 (Counterexample 9): Missing required parameter is rejected fail-closed
    with `.error (.missingRequired "b")`. -/
theorem counterexample_missing_required_rejected :
    planCallArgSlots ["a", "b"] [false, false] ["a"] = .error (.missingRequired "b") := rfl

/-- Theorem 46 (End-to-End Witness 1 — Named Reordering + Parameter-Dependent Default):
    Calling `f(a: Int, b: Int = a + 10, c: Int = b * 2)` as `f(c: 100, a: 5)` evaluates
    `c` then `a` in written order, then evaluates `b = a + 10 = 15` in lexical order,
    producing `[5, 15, 100]` and exact partitioned trace. -/
theorem witness_named_reorder_with_param_dependent_default :
    let sig : CallableSig := {
      kind := .fnCall
      params := [
        { name := "a", ty := .intTy, defaultExpr := none },
        { name := "b", ty := .intTy,
          defaultExpr := some (.effectTag 1 77 (.addInt (.paramRef 0) (.litInt 10))) },
        { name := "c", ty := .intTy,
          defaultExpr := some (.mulInt (.paramRef 1) (.litInt 2)) }
      ]
    }
    let args : List CallArgEval := [
      { label := "c", val := .vInt 100, tag := 1 },
      { label := "a", val := .vInt 5,   tag := 2 }
    ]
    lowerCall [] sig none args { log := [], clock := 0 } =
      .ok (some ([.vInt 5, .vInt 15, .vInt 100],
        { log := [.evCallArg 0 1, .evCallArg 1 2, .evDefault 1 77, .evReadParam 0],
          clock := 4 })) := rfl

/-- Theorem 47 (End-to-End Witness 2 — Lambda Capture + Named Reordering + Default):
    A lambda capturing `offset = 42` with params `(a: Int, b: Int = offset + a)` called
    as `lam(a: 8)` shadows module global `offset = 0` and yields `[8, 50]`. -/
theorem witness_lambda_capture_named_default :
    let modLex : List (String × Val) := [("offset", .vInt 0)]
    let sig : CallableSig := {
      kind := .lambdaCall [("offset", .vInt 42)]
      params := [
        { name := "a", ty := .intTy, defaultExpr := none },
        { name := "b", ty := .intTy,
          defaultExpr := some (.addInt (.lexVar "offset") (.paramRef 0)) }
      ]
    }
    let args : List CallArgEval := [{ label := "a", val := .vInt 8, tag := 9 }]
    lowerCall modLex sig none args { log := [], clock := 0 } =
      .ok (some ([.vInt 8, .vInt 50],
        { log := [.evCallArg 0 9, .evReadParam 0], clock := 2 })) := rfl

/-- Theorem 48 (End-to-End Witness 3 — Method Call with Receiver-Dependent Default):
    Method `m(this: Int, scale: Int = 3, bias: Int = this * scale)` called as
    `10.m(scale: 4)` yields `[10, 4, 40]` with written receiver+explicit trace
    strictly preceding default parameter reads. -/
theorem witness_method_receiver_dependent_default :
    let sig : CallableSig := {
      kind := .methodCall
      params := [
        { name := "this",  ty := .intTy, defaultExpr := none },
        { name := "scale", ty := .intTy, defaultExpr := some (.litInt 3) },
        { name := "bias",  ty := .intTy,
          defaultExpr := some (.mulInt (.paramRef 0) (.paramRef 1)) }
      ]
    }
    let recv : CallArgEval := { label := "", val := .vInt 10, tag := 1 }
    let args : List CallArgEval := [{ label := "scale", val := .vInt 4, tag := 2 }]
    lowerCall [] sig (some recv) args { log := [], clock := 0 } =
      .ok (some ([.vInt 10, .vInt 4, .vInt 40],
        { log := [.evCallArg 0 1, .evCallArg 1 2, .evReadParam 0, .evReadParam 1],
          clock := 4 })) := rfl

/-! ============================================================================
    SECTION 7: MASTER UNIFIED STAGE 1 S41 + S27 SOUNDNESS THEOREM
    ============================================================================ -/

/-- Helper relating `List.map` indexing. -/
theorem getElem?_map_eq {α β : Type} (f : α → β) (xs : List α) (k : Nat)
    (hk : k < xs.length) :
    (xs.map f)[k]? = some (f (xs[k]'hk)) := by
  simp [hk]

/-- Theorem 49 (Master Unified Stage 1 S41 + S27 Soundness Theorem):
    For ANY callable (`fnCall`, `methodCall`, or `lambdaCall`), any well-typed lexical
    environment, any valid call plan (`planForCallable sig explicitLabels = .ok plan`),
    any well-typed explicit/receiver arguments (matching their target formal parameter
    types via `plan.argToSlot`), and any well-scoped, well-typed arbitrary default
    expressions (`ParamsDefaultsWellFormed`):
    `lowerCall` succeeds and produces `(frame, stEnd)` satisfying ALL FIVE invariants:
    1. **Frame Completeness**: `frame.length = sig.params.length`;
    2. **Exact Two-Phase Trace Partition**: `stEnd.log = st0.log ++ writtenArgTrace effectiveArgs ++ defaultDelta`
       where every event in `defaultDelta` is a default-phase event (strictly after all
       written-order call-site argument effects);
    3. **Exact Bijective Value Delivery**: for every written argument `i` targeting
       formal parameter `p = plan.argToSlot[i]`, `frame[p] = effectiveArgs[i].val`;
    4. **Full Type Preservation & Zero-Int Non-Corruption**: every slot `p < nparams` has
       exact type `sig.params[p].ty` (hence no non-`intTy` slot ever receives `vInt 0`);
    5. **Cardinality & Clock Monotonicity**: `effectiveArgs.length + plan.defaultCount = nparams`
       and `st0.clock + effectiveArgs.length ≤ stEnd.clock`. -/
theorem stage1_s41_s27_unified_soundness
    (modLexEnv : List (String × Val)) (lexTy : List (String × ZedTy))
    (sig : CallableSig) (receiverArg : Option CallArgEval)
    (explicitArgs : List CallArgEval) (st0 : EvalState)
    (plan : ArgMapPlan)
    (hRecvPresent : sig.kind = .methodCall → receiverArg.isSome = true)
    (hPlan : planForCallable sig (explicitArgs.map (·.label)) = .ok plan)
    (hLex : LexEnvWellTyped (callableLexEnv sig.kind modLexEnv) lexTy)
    (hDefs : ParamsDefaultsWellFormed lexTy (sig.params.map (·.ty)) 0 sig.params)
    (hArgsTyped :
      let eff := match sig.kind, receiverArg with
        | .methodCall, some r => r :: explicitArgs
        | _, _                => explicitArgs
      ∀ i p, (hi : i < eff.length) → (hp : p < sig.params.length) →
        plan.argToSlot[i]? = some p → (eff[i]'hi).val.ty = (sig.params[p]'hp).ty) :
    let eff := match sig.kind, receiverArg with
      | .methodCall, some r => r :: explicitArgs
      | _, _                => explicitArgs
    ∃ frame stEnd defaultDelta,
      lowerCall modLexEnv sig receiverArg explicitArgs st0 = .ok (some (frame, stEnd)) ∧
      frame.length = sig.params.length ∧
      stEnd.log = st0.log ++ writtenArgTrace eff ++ defaultDelta ∧
      AllEvents IsDefaultEvent defaultDelta ∧
      eff.length + plan.defaultCount = sig.params.length ∧
      st0.clock + eff.length ≤ stEnd.clock ∧
      (∀ i p, (hi : i < eff.length) → p < sig.params.length →
        plan.argToSlot[i]? = some p → frame[p]? = some (eff[i]'hi).val) ∧
      (∀ p, (hp : p < sig.params.length) →
        ∃ v, frame[p]? = some v ∧ v.ty = (sig.params[p]'hp).ty ∧
          ((sig.params[p]'hp).ty ≠ .intTy → v ≠ .vInt 0)) := by
  -- Establish `eff.length = effectiveArgCount sig.kind (explicitArgs.map (·.label)).length`
  have hEffLen :
      (match sig.kind, receiverArg with
        | .methodCall, some r => r :: explicitArgs
        | _, _                => explicitArgs).length =
      effectiveArgCount sig.kind (explicitArgs.map (·.label)).length := by
    cases hk : sig.kind with
    | fnCall => simp [effectiveArgCount]
    | lambdaCall _ => simp [effectiveArgCount]
    | methodCall =>
        have hr := hRecvPresent hk
        cases receiverArg with
        | none => simp at hr
        | some r => simp [effectiveArgCount]
  obtain ⟨hSlotLen, hArgMapLen, hCard, hLeft, hRight⟩ :=
    planForCallable_bijection_unified sig (explicitArgs.map (·.label)) plan hPlan
  -- Extract default validity for omitted slots
  have hDefValid : ∀ (p : Nat), plan.slotFromArg[p]? = some none →
      (sig.params.map (fun pd => pd.defaultExpr.isSome))[p]? = some true := by
    intro p hp
    unfold planForCallable at hPlan
    cases hk : sig.kind with
    | fnCall =>
        simp only [hk] at hPlan
        exact planCallArgSlots_default_valid _ _ _ _ hPlan p hp
    | methodCall =>
        simp only [hk] at hPlan
        unfold planMethodCallArgSlots at hPlan
        exact planCallArgSlots_default_valid _ _ _ _ hPlan p hp
    | lambdaCall _ =>
        simp only [hk] at hPlan
        exact planCallArgSlots_default_valid _ _ _ _ hPlan p hp
  let eff := match sig.kind, receiverArg with
    | .methodCall, some r => r :: explicitArgs
    | _, _                => explicitArgs
  have hEffLen' : eff.length = effectiveArgCount sig.kind (explicitArgs.map (·.label)).length := hEffLen
  have hPhase1 := evalWrittenArgs_spec st0 eff
  let evalVals := (evalWrittenArgs st0 eff).1
  let st1 := (evalWrittenArgs st0 eff).2
  have hValsEq : evalVals = eff.map (·.val) := hPhase1.1
  have hLog1 : st1.log = st0.log ++ writtenArgTrace eff := hPhase1.2.1
  have hClk1 : st1.clock = st0.clock + eff.length := hPhase1.2.2
  have hEnv0 : ParamEnvWellTyped [] (sig.params.map (·.ty)) 0 := by
    intro idx _ hlt; cases hlt
  have hTysMatch : ∀ k, (hk : k < sig.params.length) →
      (sig.params.map (·.ty))[0 + k]? = some (sig.params[k]'hk).ty := by
    intro k hk
    simp only [Nat.zero_add]
    exact getElem?_map_eq (·.ty) sig.params k hk
  have hSlotsOk : ∀ k, (hk : k < sig.params.length) →
      match plan.slotFromArg[k]? with
      | some (some i) => ∃ v, evalVals[i]? = some v ∧ v.ty = (sig.params[k]'hk).ty
      | some none     => (sig.params[k]'hk).defaultExpr.isSome = true
      | none          => False := by
    intro k hk
    have hkSlot : k < plan.slotFromArg.length := by rw [hSlotLen]; exact hk
    cases hSl : plan.slotFromArg[k]? with
    | none =>
        have hSome := List.getElem?_eq_getElem hkSlot
        rw [hSl] at hSome; cases hSome
    | some opt =>
        cases opt with
        | none =>
            have hd := hDefValid k hSl
            rw [getElem?_map_eq (fun pd => pd.defaultExpr.isSome) sig.params k hk] at hd
            exact Option.some.inj hd
        | some i =>
            obtain ⟨hiEff, hMap⟩ := hRight k hk i hSl
            have hiLt : i < eff.length := by omega
            refine ⟨(eff[i]'hiLt).val, ?_, ?_⟩
            · rw [hValsEq]
              exact getElem?_map_eq (·.val) eff i hiLt
            · exact hArgsTyped i k hiLt hk hMap
  obtain ⟨frame, envEnd, stEnd, delta, hFill, hFrameLen, hLog2, hAllDef, hClk2, hFrameTy, hProvMatch⟩ :=
    fillFormalFrameAux_sound (callableLexEnv sig.kind modLexEnv) lexTy (sig.params.map (·.ty))
      evalVals 0 [] st1 sig.params plan.slotFromArg hSlotLen hLex hEnv0 hTysMatch hDefs hSlotsOk
  refine ⟨frame, stEnd, delta, ?_, hFrameLen, ?_, hAllDef, by omega, by omega, ?_, ?_⟩
  · -- `lowerCall` unfolds directly to `.ok (some (frame, stEnd))`
    unfold lowerCall
    simp only [hPlan]
    have hEffMatch :
        (match sig.kind, receiverArg with
         | .methodCall, some r => r :: explicitArgs
         | .methodCall, none   => explicitArgs
         | _, _                => explicitArgs) = eff := by
      dsimp only [eff]
      cases sig.kind <;> cases receiverArg <;> rfl
    rw [hEffMatch]
    simp [evalVals, st1, hFill]
  · rw [hLog2, hLog1, List.append_assoc]
  · intro i p hi hp hMap
    have hiEff : i < effectiveArgCount sig.kind (explicitArgs.map (·.label)).length := by omega
    obtain ⟨p', _, hMap', hSlot'⟩ := hLeft i hiEff
    rw [hMap] at hMap'; cases hMap'
    have hEq := hProvMatch p i hp hSlot'
    rw [hEq, hValsEq]
    exact getElem?_map_eq (·.val) eff i hi
  · intro p hp
    obtain ⟨v, hfv, hvty⟩ := hFrameTy p hp
    refine ⟨v, hfv, hvty, ?_⟩
    intro hNonInt hZero
    rw [hZero] at hvty
    exact hNonInt hvty.symm

end ZedVerify.Stage1S41S27DefaultArgOrderSound
