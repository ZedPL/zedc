/-
  Wave 65 — Stage 1 S76 Uniform Parameter-Range Checking Across Plain, Method,
  UFCS, and Infix Calls Preserving Array Bounds-Check Elimination (BCE) Safety
  (`verify/lean/Stage1S76MethodUfcsInfixParamRangeSound.lean`).

  SCOPE (`CLAUDE_AUDIT S76`):
  Zero-trust Lean 4.36.0 soundness proof that uniformly enforcing declared
  parameter ranges (`int[lo..=hi]`) across plain (`f(args)`), method
  (`recv.m(args)`), UFCS (`recv.f(args)`), and infix (`lhs \`op\` rhs`) calls
  preserves array bounds-check elimination (BCE) memory safety inside callees:
    1. Signed interval lattice (`IntRange`, `OptRange`), fail-closed range
       containment, and BCE index eligibility (`bceSafeIdx`).
    2. Inductive surface AST (`Expr`) with checked vs. BCE-elided array reads
       and all 4 call forms, plus canonical lowering binding receiver/LHS to slot `0`.
    3. Uniform static checker (`checkExprUniform`, `checkProgramUniform`) and
       fuel-indexed operational semantics (`evalExpr`) separating safe traps
       (`.oobTrap`) from unsound BCE faults (`.bceUbFault`).
    4. Master inductive soundness theorems proving no verified program ever
       triggers `.bceUbFault` or `.arityFault` across arbitrary call chains.
    5. Five executable counterexample refutations (`decide`) proving omitting
       any S76 invariant allows `.bceUbFault`, plus a 4-form positive control.

  Pure Lean 4 `Init`; zero `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/
  `extern`/`partial`/`native_decide`. Verified: `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.Stage1S76MethodUfcsInfixParamRangeSound

/-! ## 1. Signed Integer Interval Lattice & BCE Index Eligibility -/

structure IntRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def IntRange.contains (r : IntRange) (x : Int) : Bool := decide (r.lo ≤ x) && decide (x ≤ r.hi)
def IntRange.subrange (src tgt : IntRange) : Bool := decide (tgt.lo ≤ src.lo) && decide (src.hi ≤ tgt.hi)
abbrev OptRange := Option IntRange
def OptRange.contains : OptRange → Int → Bool | none, _ => true | some r, x => r.contains x
def OptRange.satisfiesBound (actual : OptRange) : Option IntRange → Bool
  | none => true | some b => match actual with | none => false | some a => a.subrange b
def valSatisfiesBound (x : Int) : Option IntRange → Bool | none => true | some b => b.contains x
def bceSafeIdx (r : OptRange) (arrLen : Nat) : Bool :=
  match r with | none => false | some iv => decide (0 ≤ iv.lo) && decide (iv.hi < (arrLen : Int))

theorem intRange_subrange_sound {src tgt : IntRange} {x : Int}
    (hSub : src.subrange tgt = true) (hIn : src.contains x = true) : tgt.contains x = true := by
  simp only [IntRange.subrange, IntRange.contains, Bool.and_eq_true, decide_eq_true_eq] at *; omega

theorem optRange_satisfiesBound_sound {actual : OptRange} {decl : Option IntRange} {x : Int}
    (hSat : actual.satisfiesBound decl = true) (hIn : OptRange.contains actual x = true) :
    valSatisfiesBound x decl = true := by
  cases decl with
  | none => rfl
  | some b =>
    cases actual with
    | none => simp [OptRange.satisfiesBound] at hSat
    | some a =>
      simp only [OptRange.satisfiesBound, OptRange.contains, valSatisfiesBound] at *
      exact intRange_subrange_sound hSat hIn

theorem optRange_none_fails_closed (b : IntRange) : OptRange.satisfiesBound none (some b) = false := rfl

theorem bceSafeIdx_sound {r : OptRange} {arrLen : Nat} {x : Int}
    (hSafe : bceSafeIdx r arrLen = true) (hIn : OptRange.contains r x = true) :
    0 ≤ x ∧ x < (arrLen : Int) := by
  cases r with
  | none => simp [bceSafeIdx] at hSafe
  | some iv =>
    simp only [bceSafeIdx, OptRange.contains, IntRange.contains,
      Bool.and_eq_true, decide_eq_true_eq] at *; omega

/-! ## 2. Surface Call AST, Callee Signatures & Canonical Lowering -/

abbrev FnId := Nat
inductive CallKind where | plain | method | ufcs | infix deriving DecidableEq, Repr

inductive Expr where
  | lit (v : Int)
  | var (slot : Nat)
  | arrRead (arrLen : Nat) (idx : Expr) (bceElided : Bool)
  | plainCall (fnId : FnId) (args : List Expr)
  | methodCall (recv : Expr) (methId : FnId) (args : List Expr)
  | ufcsCall (recv : Expr) (fnId : FnId) (args : List Expr)
  | infixCall (opId : FnId) (lhs : Expr) (rhs : Expr)

def canonicalArgs : CallKind → Option Expr → List Expr → List Expr
  | .plain, _, args => args
  | .method, some recv, args | .ufcs, some recv, args => recv :: args
  | .infix, some lhs, args => lhs :: args
  | _, none, args => args

structure CalleeDecl where
  id : FnId
  paramBounds : List (Option IntRange)
  body : Expr

abbrev Program := List CalleeDecl
def lookupCallee (prog : Program) (id : FnId) : Option CalleeDecl := prog.find? (fun d => d.id == id)

/-! ## 3. Static Range Environment & Uniform S76 Parameter-Range Checker -/

abbrev StaticEnv := Nat → OptRange
abbrev ConcreteEnv := Nat → Int
def paramStaticEnv (bounds : List (Option IntRange)) : StaticEnv := fun k => (bounds[k]?).join
def envAgrees (senv : StaticEnv) (cenv : ConcreteEnv) : Prop :=
  ∀ k, OptRange.contains (senv k) (cenv k) = true

def inferRange (senv : StaticEnv) : Expr → OptRange
  | .lit v => some ⟨v, v⟩ | .var k => senv k | _ => none

def checkArgsBounds (senv : StaticEnv) : List Expr → List (Option IntRange) → Bool
  | [], [] => true
  | e :: es, b :: bs => (inferRange senv e).satisfiesBound b && checkArgsBounds senv es bs
  | _, _ => false

def checkCallTarget (prog : Program) (senv : StaticEnv) (id : FnId) (cargs : List Expr) : Bool :=
  match lookupCallee prog id with | none => false | some d => checkArgsBounds senv cargs d.paramBounds

mutual
  def checkExprUniform (prog : Program) (senv : StaticEnv) : Expr → Bool
    | .lit _ | .var _ => true
    | .arrRead arrLen idx bceElided =>
      checkExprUniform prog senv idx && (!bceElided || bceSafeIdx (inferRange senv idx) arrLen)
    | .plainCall fnId args =>
      checkExprListUniform prog senv args &&
      checkCallTarget prog senv fnId (canonicalArgs .plain none args)
    | .methodCall recv methId args =>
      checkExprUniform prog senv recv && checkExprListUniform prog senv args &&
      checkCallTarget prog senv methId (canonicalArgs .method (some recv) args)
    | .ufcsCall recv fnId args =>
      checkExprUniform prog senv recv && checkExprListUniform prog senv args &&
      checkCallTarget prog senv fnId (canonicalArgs .ufcs (some recv) args)
    | .infixCall opId lhs rhs =>
      checkExprUniform prog senv lhs && checkExprUniform prog senv rhs &&
      checkCallTarget prog senv opId (canonicalArgs .infix (some lhs) [rhs])

  def checkExprListUniform (prog : Program) (senv : StaticEnv) : List Expr → Bool
    | [] => true
    | e :: es => checkExprUniform prog senv e && checkExprListUniform prog senv es
end

def checkProgramUniform (prog : Program) : Bool :=
  prog.all (fun d => checkExprUniform prog (paramStaticEnv d.paramBounds) d.body)

/-! ## 4. Concrete Operational Semantics with BCE Fault Detection -/

inductive EvalResult where | ok (v : Int) | oobTrap | bceUbFault | arityFault | fuelOut
  deriving DecidableEq, Repr
inductive ArgEvalResult where | ok (vals : List Int) | oobTrap | bceUbFault | arityFault | fuelOut
  deriving DecidableEq, Repr

def evalArgsWith (ev : Expr → EvalResult) : List Expr → ArgEvalResult
  | [] => .ok []
  | e :: es => match ev e with
    | .ok v => match evalArgsWith ev es with | .ok vs => .ok (v :: vs) | err => err
    | .oobTrap => .oobTrap | .bceUbFault => .bceUbFault
    | .arityFault => .arityFault | .fuelOut => .fuelOut

def argsConcreteEnv (vals : List Int) : ConcreteEnv := fun k => vals.getD k 0

def evalCallSite (prog : Program) (evNext : ConcreteEnv → Expr → EvalResult)
    (cenv : ConcreteEnv) (id : FnId) (cargs : List Expr) : EvalResult :=
  match evalArgsWith (evNext cenv) cargs with
  | .ok vals => match lookupCallee prog id with
    | none => .arityFault
    | some decl =>
      if vals.length == decl.paramBounds.length then evNext (argsConcreteEnv vals) decl.body
      else .arityFault
  | .oobTrap => .oobTrap | .bceUbFault => .bceUbFault
  | .arityFault => .arityFault | .fuelOut => .fuelOut

def evalExpr (prog : Program) : Nat → ConcreteEnv → Expr → EvalResult
  | 0, _, _ => .fuelOut
  | _ + 1, _, .lit v => .ok v
  | _ + 1, cenv, .var k => .ok (cenv k)
  | n + 1, cenv, .arrRead arrLen idx bceElided => match evalExpr prog n cenv idx with
    | .ok i =>
      if 0 ≤ i ∧ i < (arrLen : Int) then .ok i
      else if bceElided then .bceUbFault else .oobTrap
    | err => err
  | n + 1, cenv, .plainCall fnId args =>
    evalCallSite prog (evalExpr prog n) cenv fnId (canonicalArgs .plain none args)
  | n + 1, cenv, .methodCall recv methId args =>
    evalCallSite prog (evalExpr prog n) cenv methId (canonicalArgs .method (some recv) args)
  | n + 1, cenv, .ufcsCall recv fnId args =>
    evalCallSite prog (evalExpr prog n) cenv fnId (canonicalArgs .ufcs (some recv) args)
  | n + 1, cenv, .infixCall opId lhs rhs =>
    evalCallSite prog (evalExpr prog n) cenv opId (canonicalArgs .infix (some lhs) [rhs])

/-! ## 5. Core Soundness Lemmas & Master S76 BCE Safety Theorem -/

def isSafeResult (r : EvalResult) : Prop := r ≠ .bceUbFault ∧ r ≠ .arityFault

theorem inferRange_sound {prog : Program} {fuel : Nat} {senv : StaticEnv}
    {cenv : ConcreteEnv} {e : Expr} {v : Int}
    (hEnv : envAgrees senv cenv) (hEval : evalExpr prog fuel cenv e = .ok v) :
    OptRange.contains (inferRange senv e) v = true := by
  cases fuel with
  | zero => simp [evalExpr] at hEval
  | succ n =>
    cases e with
    | lit c =>
      simp only [evalExpr, EvalResult.ok.injEq] at hEval; subst hEval
      simp [inferRange, OptRange.contains, IntRange.contains]
    | var k => simp only [evalExpr, EvalResult.ok.injEq] at hEval; subst hEval; exact hEnv k
    | arrRead _ _ _ | plainCall _ _ | methodCall _ _ _ | ufcsCall _ _ _ | infixCall _ _ _ => rfl

theorem evalArgs_bounds_sound {prog : Program} {n : Nat} {senv : StaticEnv}
    {cenv : ConcreteEnv} :
    ∀ {args : List Expr} {bounds : List (Option IntRange)} {vals : List Int},
      envAgrees senv cenv → checkArgsBounds senv args bounds = true →
      evalArgsWith (evalExpr prog n cenv) args = .ok vals →
      vals.length = bounds.length ∧ envAgrees (paramStaticEnv bounds) (argsConcreteEnv vals)
  | [], [], vals, _, _, hEv => by
    simp only [evalArgsWith, ArgEvalResult.ok.injEq] at hEv; subst hEv
    exact ⟨rfl, fun k => by simp [paramStaticEnv, OptRange.contains]⟩
  | [], _ :: _, _, _, hChk, _ => by simp [checkArgsBounds] at hChk
  | _ :: _, [], _, _, hChk, _ => by simp [checkArgsBounds] at hChk
  | e :: es, b :: bs, vals, hEnv, hChk, hEv => by
    simp only [checkArgsBounds, Bool.and_eq_true] at hChk; simp only [evalArgsWith] at hEv
    cases hE : evalExpr prog n cenv e with
    | ok v =>
      rw [hE] at hEv
      cases hEs : evalArgsWith (evalExpr prog n cenv) es with
      | ok vs =>
        rw [hEs] at hEv; simp only [ArgEvalResult.ok.injEq] at hEv; subst hEv
        have ⟨hLen, hRest⟩ := evalArgs_bounds_sound hEnv hChk.2 hEs
        refine ⟨by simp [hLen], fun k => ?_⟩
        cases k with
        | zero =>
          have hSat := optRange_satisfiesBound_sound hChk.1 (inferRange_sound hEnv hE)
          cases b with
          | none => simp [paramStaticEnv, OptRange.contains]
          | some r =>
            simpa [paramStaticEnv, argsConcreteEnv, valSatisfiesBound, OptRange.contains] using hSat
        | succ k' => simpa [paramStaticEnv, argsConcreteEnv] using hRest k'
      | oobTrap | bceUbFault | arityFault | fuelOut => rw [hEs] at hEv; cases hEv
    | oobTrap | bceUbFault | arityFault | fuelOut => rw [hE] at hEv; cases hEv

theorem evalArgsWith_safe {ev : Expr → EvalResult} :
    ∀ {args : List Expr}, (∀ e ∈ args, isSafeResult (ev e)) →
      evalArgsWith ev args ≠ .bceUbFault ∧ evalArgsWith ev args ≠ .arityFault
  | [], _ => by simp [evalArgsWith]
  | e :: es, hSafe => by
    have hE := hSafe e List.mem_cons_self
    have hEs := evalArgsWith_safe (args := es) (fun x hx => hSafe x (List.mem_cons_of_mem e hx))
    simp only [evalArgsWith]
    cases hEv : ev e with
    | ok _ =>
      cases hList : evalArgsWith ev es with
      | ok _ | oobTrap | fuelOut => simp
      | bceUbFault => exact absurd hList hEs.1
      | arityFault => exact absurd hList hEs.2
    | oobTrap | fuelOut => simp
    | bceUbFault => exact absurd hEv hE.1
    | arityFault => exact absurd hEv hE.2

theorem checkExprListUniform_mem {prog : Program} {senv : StaticEnv} :
    ∀ {es : List Expr}, checkExprListUniform prog senv es = true →
      ∀ e ∈ es, checkExprUniform prog senv e = true
  | [], _, _, hMem => by simp at hMem
  | _ :: _, hChk, e, hMem => by
    simp only [checkExprListUniform, Bool.and_eq_true] at hChk
    rcases List.mem_cons.mp hMem with rfl | hTail
    · exact hChk.1
    · exact checkExprListUniform_mem hChk.2 e hTail

theorem evalCallSite_safe {prog : Program} {n : Nat} {senv : StaticEnv}
    {cenv : ConcreteEnv} {id : FnId} {cargs : List Expr}
    (hIH : ∀ senv' cenv' e', envAgrees senv' cenv' →
      checkExprUniform prog senv' e' = true → isSafeResult (evalExpr prog n cenv' e'))
    (hProg : checkProgramUniform prog = true) (hEnv : envAgrees senv cenv)
    (hArgsChk : ∀ e ∈ cargs, checkExprUniform prog senv e = true)
    (hTarget : checkCallTarget prog senv id cargs = true) :
    isSafeResult (evalCallSite prog (evalExpr prog n) cenv id cargs) := by
  have hArgsSafe := evalArgsWith_safe (ev := evalExpr prog n cenv)
    (fun e he => hIH senv cenv e hEnv (hArgsChk e he))
  simp only [evalCallSite]
  cases hEv : evalArgsWith (evalExpr prog n cenv) cargs with
  | ok vals =>
    simp only [checkCallTarget] at hTarget
    cases hDecl : lookupCallee prog id with
    | none => rw [hDecl] at hTarget; cases hTarget
    | some decl =>
      rw [hDecl] at hTarget
      have ⟨hLen, hBounds⟩ := evalArgs_bounds_sound hEnv hTarget hEv
      have hBody := (List.all_eq_true.mp hProg) decl (List.mem_of_find?_eq_some hDecl)
      simp only [hLen, beq_self_eq_true, ↓reduceIte]
      exact hIH (paramStaticEnv decl.paramBounds) (argsConcreteEnv vals) decl.body hBounds hBody
  | oobTrap | fuelOut => exact ⟨by simp, by simp⟩
  | bceUbFault => exact absurd hEv hArgsSafe.1
  | arityFault => exact absurd hEv hArgsSafe.2

/-- Main inductive soundness theorem: uniform S76 checking across plain, method,
    UFCS, and infix calls guarantees neither `.bceUbFault` nor `.arityFault`. -/
theorem evalExpr_uniform_bce_sound {prog : Program} (hProg : checkProgramUniform prog = true) :
    ∀ (fuel : Nat) (senv : StaticEnv) (cenv : ConcreteEnv) (e : Expr),
      envAgrees senv cenv → checkExprUniform prog senv e = true →
      isSafeResult (evalExpr prog fuel cenv e)
  | 0, _, _, _, _, _ => ⟨by simp [evalExpr], by simp [evalExpr]⟩
  | n + 1, senv, cenv, e, hEnv, hChk => by
    have hIH := evalExpr_uniform_bce_sound hProg n
    cases e with
    | lit _ | var _ => exact ⟨by simp [evalExpr], by simp [evalExpr]⟩
    | arrRead arrLen idx bceElided =>
      simp only [checkExprUniform, Bool.and_eq_true] at hChk
      have hIdxSafe := hIH senv cenv idx hEnv hChk.1; simp only [evalExpr]
      cases hEv : evalExpr prog n cenv idx with
      | ok i =>
        by_cases hIn : 0 ≤ i ∧ i < (arrLen : Int)
        · simp [hIn, isSafeResult]
        · cases bceElided with
          | false => simp [hIn, isSafeResult]
          | true =>
            have hBce : bceSafeIdx (inferRange senv idx) arrLen = true := by simpa using hChk.2
            exact absurd (bceSafeIdx_sound hBce (inferRange_sound hEnv hEv)) hIn
      | oobTrap | fuelOut => exact ⟨by simp, by simp⟩
      | bceUbFault => exact absurd hEv hIdxSafe.1
      | arityFault => exact absurd hEv hIdxSafe.2
    | plainCall fnId args =>
      simp only [checkExprUniform, Bool.and_eq_true] at hChk
      exact evalCallSite_safe hIH hProg hEnv (checkExprListUniform_mem hChk.1) hChk.2
    | methodCall recv methId args =>
      simp only [checkExprUniform, Bool.and_eq_true] at hChk
      refine evalCallSite_safe hIH hProg hEnv (fun x hx => ?_) hChk.2
      rcases List.mem_cons.mp hx with rfl | hTail
      · exact hChk.1.1
      · exact checkExprListUniform_mem hChk.1.2 x hTail
    | ufcsCall recv fnId args =>
      simp only [checkExprUniform, Bool.and_eq_true] at hChk
      refine evalCallSite_safe hIH hProg hEnv (fun x hx => ?_) hChk.2
      rcases List.mem_cons.mp hx with rfl | hTail
      · exact hChk.1.1
      · exact checkExprListUniform_mem hChk.1.2 x hTail
    | infixCall opId lhs rhs =>
      simp only [checkExprUniform, Bool.and_eq_true] at hChk
      refine evalCallSite_safe hIH hProg hEnv (fun x hx => ?_) hChk.2
      simp only [canonicalArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hChk.1.1
      · exact hChk.1.2

/-- Master S76 theorem: invoking any declared callee in a verified program with
    in-range arguments never hits `.bceUbFault` for any evaluation fuel. -/
theorem s76_uniform_param_range_preserves_bce_safety {prog : Program} {decl : CalleeDecl}
    (hProg : checkProgramUniform prog = true) (hDecl : decl ∈ prog)
    {cenv : ConcreteEnv} (hEntry : envAgrees (paramStaticEnv decl.paramBounds) cenv) (fuel : Nat) :
    evalExpr prog fuel cenv decl.body ≠ .bceUbFault :=
  (evalExpr_uniform_bce_sound hProg fuel _ cenv decl.body hEntry
    ((List.all_eq_true.mp hProg) decl hDecl)).1

/-! ## 6. Negative Controls & Concrete Executable Counterexample Refutations -/

inductive BugMode where | skipMethod | skipUfcs | skipInfix | skipReceiverSlot0 | failOpenUnknown
  deriving DecidableEq, Repr

def checkArgsBuggy (failOpen : Bool) (senv : StaticEnv) :
    List Expr → List (Option IntRange) → Bool
  | [], [] => true
  | e :: es, b :: bs =>
    let ok := match b with
      | none => true
      | some tgt => match inferRange senv e with | none => failOpen | some src => src.subrange tgt
    ok && checkArgsBuggy failOpen senv es bs
  | _, _ => false

def checkCallBuggy (mode : BugMode) (prog : Program) (senv : StaticEnv)
    (kind : CallKind) (id : FnId) (recv : Option Expr) (args : List Expr) : Bool :=
  match lookupCallee prog id with
  | none => false
  | some decl =>
    let cargs := canonicalArgs kind recv args
    match mode, kind with
    | .skipMethod, .method | .skipUfcs, .ufcs | .skipInfix, .infix => true
    | .skipReceiverSlot0, .method | .skipReceiverSlot0, .ufcs =>
      checkArgsBounds senv args decl.paramBounds.tail
    | .failOpenUnknown, _ => checkArgsBuggy true senv cargs decl.paramBounds
    | _, _ => checkArgsBounds senv cargs decl.paramBounds

def checkExprBuggy (mode : BugMode) (prog : Program) (senv : StaticEnv) : Expr → Bool
  | .plainCall fnId args => checkCallBuggy mode prog senv .plain fnId none args
  | .methodCall recv methId args => checkCallBuggy mode prog senv .method methId (some recv) args
  | .ufcsCall recv fnId args => checkCallBuggy mode prog senv .ufcs fnId (some recv) args
  | .infixCall opId lhs rhs => checkCallBuggy mode prog senv .infix opId (some lhs) [rhs]
  | e => checkExprUniform prog senv e

def idx03 : IntRange := ⟨0, 3⟩
def emptyStaticEnv : StaticEnv := fun _ => none
def zeroConcreteEnv : ConcreteEnv := fun _ => 0

def demoProg : Program :=
  [ { id := 0, paramBounds := [some idx03], body := .arrRead 4 (.var 0) true },
    { id := 1, paramBounds := [some idx03, some idx03], body := .arrRead 4 (.var 1) true },
    { id := 2, paramBounds := [some idx03], body := .arrRead 4 (.var 0) true },
    { id := 3, paramBounds := [some idx03, some idx03], body := .arrRead 4 (.var 1) true } ]

theorem cex_1_buggy_skip_method_triggers_bce_ub :
    let c := Expr.methodCall (.lit 0) 1 [.lit 99]
    checkProgramUniform demoProg = true ∧ checkExprBuggy .skipMethod demoProg emptyStaticEnv c = true
    ∧ checkExprUniform demoProg emptyStaticEnv c = false
    ∧ evalExpr demoProg 5 zeroConcreteEnv c = .bceUbFault := by decide

theorem cex_2_buggy_skip_ufcs_triggers_bce_ub :
    let c := Expr.ufcsCall (.lit 0) 1 [.lit 99]
    checkExprBuggy .skipUfcs demoProg emptyStaticEnv c = true ∧
    checkExprUniform demoProg emptyStaticEnv c = false ∧
    evalExpr demoProg 5 zeroConcreteEnv c = .bceUbFault := by decide

theorem cex_3_buggy_skip_infix_triggers_bce_ub :
    let c := Expr.infixCall 3 (.lit 0) (.lit 99)
    checkExprBuggy .skipInfix demoProg emptyStaticEnv c = true ∧
    checkExprUniform demoProg emptyStaticEnv c = false ∧
    evalExpr demoProg 5 zeroConcreteEnv c = .bceUbFault := by decide

theorem cex_4_buggy_skip_receiver_slot0_triggers_bce_ub :
    let c := Expr.methodCall (.lit (-1)) 2 []
    checkExprBuggy .skipReceiverSlot0 demoProg emptyStaticEnv c = true ∧
    checkExprUniform demoProg emptyStaticEnv c = false ∧
    evalExpr demoProg 5 zeroConcreteEnv c = .bceUbFault := by decide

theorem cex_5_buggy_fail_open_unknown_triggers_bce_ub :
    let c := Expr.plainCall 0 [.var 0]
    checkExprBuggy .failOpenUnknown demoProg emptyStaticEnv c = true ∧
    checkExprUniform demoProg emptyStaticEnv c = false ∧
    evalExpr demoProg 5 (fun _ => 10) c = .bceUbFault := by decide

theorem pos_all_four_call_forms_safe :
    checkProgramUniform demoProg = true ∧
    checkExprUniform demoProg emptyStaticEnv (.plainCall 0 [.lit 2]) = true ∧
    evalExpr demoProg 5 zeroConcreteEnv (.plainCall 0 [.lit 2]) = .ok 2 ∧
    checkExprUniform demoProg emptyStaticEnv (.methodCall (.lit 1) 1 [.lit 3]) = true ∧
    evalExpr demoProg 5 zeroConcreteEnv (.methodCall (.lit 1) 1 [.lit 3]) = .ok 3 ∧
    checkExprUniform demoProg emptyStaticEnv (.ufcsCall (.lit 0) 2 []) = true ∧
    evalExpr demoProg 5 zeroConcreteEnv (.ufcsCall (.lit 0) 2 []) = .ok 0 ∧
    checkExprUniform demoProg emptyStaticEnv (.infixCall 3 (.lit 1) (.lit 2)) = true ∧
    evalExpr demoProg 5 zeroConcreteEnv (.infixCall 3 (.lit 1) (.lit 2)) = .ok 2 := by decide

end ZedVerify.Stage1S76MethodUfcsInfixParamRangeSound
